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
v n3
= 11 26
imp 27 7
all 28
imp 29 7
imp 30 7
* 1 5
s 32
= 4 33
imp 34 7
all 35
imp 36 7
* 3 33
+ 38 1
= 12 39
imp 40 7
all 41
imp 42 7
imp 43 7
imp 37 44
imp 45 7
s 12
+ 47 3
v n11
= 48 49
imp 50 7
all 51
imp 52 7
s 5
+ 54 3
* 47 26
s 56
= 55 57
imp 58 7
all 59
imp 60 7
v n4
* 3 57
+ 63 5
= 62 64
imp 65 7
all 66
imp 67 7
imp 68 7
imp 61 69
imp 70 7
v n10
* 5 72
s 73
+ 74 3
s 47
* 76 26
s 77
= 75 78
imp 79 7
all 80
imp 81 7
* 3 78
+ 83 73
= 62 84
imp 85 7
all 86
imp 87 7
imp 88 7
imp 82 89
imp 90 7
imp 71 91
imp 53 92
all 93
all 94
v n7
s 96
+ 97 3
v n9
s 99
* 100 5
s 101
= 98 102
imp 103 7
all 104
imp 105 7
* 3 102
+ 107 96
= 12 108
imp 109 7
all 110
imp 111 7
imp 112 7
imp 106 113
imp 114 7
imp 115 7
imp 95 116
imp 117 7
imp 118 7
imp 46 119
imp 120 7
imp 121 7
all 122
imp 123 7
imp 124 7
all 125
imp 126 7
v n6
s 128
+ 129 3
= 130 102
imp 131 7
all 132
imp 133 7
+ 107 128
= 12 135
imp 136 7
all 137
imp 138 7
imp 139 7
imp 134 140
imp 141 7
imp 142 7
imp 95 143
imp 144 7
imp 145 7
imp 46 146
imp 147 7
imp 148 7
all 149
imp 150 7
imp 151 7
all 152
imp 153 7
= 4 128
imp 155 7
all 156
imp 157 7
= 11 96
imp 159 7
all 160
imp 161 7
= 3 128
imp 18 163
imp 162 164
all 165
imp 166 7
imp 158 167
imp 168 7
+ 96 3
= 170 1
imp 171 7
all 172
imp 173 7
= 26 0
imp 174 175
v n8
* 62 177
= 178 0
imp 179 175
= 48 99
imp 181 7
all 182
imp 183 7
v n12
* 5 185
s 186
+ 187 3
= 188 78
imp 189 7
all 190
imp 191 7
+ 83 186
= 62 193
imp 194 7
all 195
imp 196 7
imp 197 7
imp 192 198
imp 199 7
imp 71 200
imp 184 201
all 202
all 203
s 26
+ 205 3
* 97 5
s 207
= 206 208
imp 209 7
all 210
imp 211 7
* 3 208
+ 213 26
= 12 214
imp 215 7
all 216
imp 217 7
imp 218 7
imp 212 219
imp 220 7
imp 221 7
imp 204 222
imp 223 7
imp 224 7
imp 46 225
imp 226 7
imp 227 7
all 228
imp 229 7
imp 230 7
all 231
imp 232 7
* 3 5
v n5
* 235 99
= 234 236
imp 237 7
imp 233 238
imp 239 7
imp 240 7
all 241
imp 242 7
= 4 96
imp 244 7
all 245
imp 246 7
imp 179 7
* 96 3
= 249 5
imp 250 7
all 251
imp 252 7
imp 253 7
imp 248 254
imp 247 255
imp 256 7
imp 243 257
imp 258 7
imp 259 7
imp 180 260
imp 261 7
imp 262 7
imp 176 263
imp 264 7
imp 265 7
all 266
imp 267 7
imp 169 268
imp 169 7
= 12 0
imp 270 271
imp 272 7
imp 269 273
imp 274 7
= 48 96
imp 276 7
all 277
imp 278 7
imp 279 92
all 280
all 281
s 62
+ 283 3
s 235
* 285 5
s 286
= 284 287
imp 288 7
all 289
imp 290 7
* 3 287
+ 292 62
= 12 293
imp 294 7
all 295
imp 296 7
imp 297 7
imp 291 298
imp 299 7
imp 300 7
imp 282 301
imp 302 7
imp 303 7
imp 46 304
imp 305 7
imp 306 7
all 307
imp 308 7
imp 309 7
all 310
imp 311 7
= 5 0
= 3 0
imp 313 314
+ 1 3
= 316 12
imp 317 7
all 318
imp 319 7
= 55 26
imp 321 7
all 322
imp 323 7
* 12 5
+ 325 3
* 235 177
= 326 327
imp 328 7
imp 324 329
imp 330 7
imp 331 7
all 332
imp 333 7
imp 320 334
imp 335 7
imp 315 336
imp 337 7
= 3 96
imp 338 339
imp 312 340
imp 275 341
imp 154 342
imp 127 343
all 344
all 345
all 346
all 347
all 348
imp 31 349
imp 25 350
all 351
all 352
all 353"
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
+ 69 1
= 1128 127
imp 1129 89
imp 532 1130
imp 1131 89
imp 1132 89
all 1133
imp 1134 89
imp 1135 89
all 1136
imp 1137 89
imp 361 1138
all 1139
all 1140
= 7 142
imp 1142 89
all 1143
imp 1144 89
+ 462 1
= 1146 142
imp 1147 89
imp 1145 1148
imp 1149 89
imp 1150 89
all 1151
imp 1152 89
imp 602 1153
imp 1154 89
imp 943 1155
imp 1156 89
imp 1132 1157
all 1158
all 1159
all 1160
all 1161
imp 940 206
imp 332 1135
imp 1164 89
imp 1163 1165
imp 1166 89
imp 1167 89
all 1168
imp 1169 89
all 1170
all 1171
* 5 621
s 1173
+ 1174 1
= 1175 291
imp 1176 89
all 1177
imp 1178 89
+ 296 1173
= 142 1180
imp 1181 89
all 1182
imp 1183 89
imp 1184 89
imp 1179 1185
imp 1186 89
imp 284 1187
imp 269 1188
all 1189
all 1190
= 769 252
imp 1192 89
all 1193
imp 1194 89
+ 257 127
= 17 1196
imp 1197 89
all 1198
imp 1199 89
imp 1200 89
imp 1195 1201
imp 1202 89
imp 1203 89
imp 1191 1204
imp 1205 89
imp 1206 89
imp 265 1207
imp 1208 89
imp 1209 89
all 1210
imp 1211 89
imp 1212 89
all 1213
imp 1214 89
imp 1215 1035
all 1216
all 1217
= 769 906
imp 1219 89
all 1220
imp 1221 89
+ 911 127
= 17 1223
imp 1224 89
all 1225
imp 1226 89
imp 1227 89
imp 1222 1228
imp 1229 89
imp 1230 89
imp 900 1231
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
* 1 127
= 5 1243
imp 1244 89
imp 1080 1245
imp 1246 89
imp 1247 89
all 1248
imp 1249 89
imp 1242 1250
all 1251
all 1252
all 1253
imp 892 361
all 1255
all 1256
imp 361 1257
all 1258
= 1 127
imp 1036 1260
imp 606 1261
all 1262
imp 1263 89
imp 1091 1264
imp 1265 89
imp 939 942
= 142 0
imp 1268 942
= 184 794
imp 1270 89
all 1271
imp 1272 89
imp 1273 963
all 1274
all 1275
* 893 5
s 1277
= 769 1278
imp 1279 89
all 1280
imp 1281 89
* 1 1278
+ 1283 127
= 17 1284
imp 1285 89
all 1286
imp 1287 89
imp 1288 89
imp 1282 1289
imp 1290 89
imp 1291 89
imp 1276 1292
imp 1293 89
imp 1294 89
imp 265 1295
imp 1296 89
imp 1297 89
all 1298
imp 1299 89
imp 1300 89
all 1301
imp 1302 89
= 64 285
imp 1304 89
imp 1303 1305
imp 1306 89
imp 1307 89
all 1308
imp 1309 89
imp 1268 89
imp 1311 1011
imp 1004 1312
imp 1313 89
imp 1310 1314
imp 1315 89
imp 1316 89
imp 1269 1317
imp 1318 89
imp 1319 89
imp 1267 1320
imp 1321 89
imp 1322 89
all 1323
imp 1324 89
imp 1266 1325
imp 1266 89
imp 1327 940
imp 1328 89
imp 1326 1329
imp 1330 89
imp 1331 1255
all 1332
all 1333
all 1334
all 1335
= 323 968
imp 1337 89
all 1338
imp 1339 89
+ 973 142
= 17 1341
imp 1342 89
all 1343
imp 1344 89
imp 1345 89
imp 1340 1346
imp 1347 89
imp 1348 89
imp 1069 1349
imp 1350 89
imp 1351 89
imp 265 1352
imp 1353 89
imp 1354 89
all 1355
imp 1356 89
imp 1357 89
all 1358
imp 1359 89
imp 1080 119
imp 1360 1361
all 1362
all 1363
all 1364
all 1365
+ 285 1
= 1367 51
imp 1368 89
all 1369
imp 1370 89
imp 1371 942
imp 1049 942
v n10
* 5 1374
s 1375
+ 1376 1
= 1377 291
imp 1378 89
all 1379
imp 1380 89
+ 296 1375
= 142 1382
imp 1383 89
all 1384
imp 1385 89
imp 1386 89
imp 1381 1387
imp 1388 89
imp 284 1389
imp 1273 1390
all 1391
all 1392
imp 1393 1292
imp 1394 89
imp 1395 89
imp 265 1396
imp 1397 89
imp 1398 89
all 1399
imp 1400 89
imp 1401 89
all 1402
imp 1403 89
* 1 17
= 1405 142
imp 1406 89
imp 1404 1407
imp 1408 89
imp 1409 89
all 1410
imp 1411 89
= 250 285
imp 1413 89
all 1414
imp 1415 89
* 285 1
= 1417 17
imp 1418 89
all 1419
imp 1420 89
imp 1421 89
imp 1092 1422
imp 1416 1423
imp 1424 89
imp 1412 1425
imp 1426 89
imp 1427 89
imp 1373 1428
imp 1429 89
imp 1430 89
imp 1372 1431
imp 1432 89
imp 993 994
imp 1433 1434
all 1435
all 1436
all 1437
all 1438
all 1439
imp 892 606
imp 1331 1441
all 1442
all 1443
all 1444
all 1445
= 769 285
imp 1447 89
all 1448
imp 1449 89
* 142 127
+ 1451 17
= 1452 285
imp 1453 89
imp 1450 1454
imp 1455 89
= 7 285
imp 1457 89
all 1458
imp 1459 89
* 142 5
+ 1461 1
= 1462 285
imp 1463 89
imp 1460 1464
imp 1465 89
= 127 5
= 17 1
imp 1468 89
imp 1467 1469
imp 1470 89
imp 1466 1471
imp 1456 1472
all 1473
all 1474
all 1475
all 1476
all 1477
all 1478
imp 942 206
+ 163 1
= 1481 142
imp 1482 89
imp 1145 1483
imp 1484 89
imp 1485 89
all 1486
imp 1487 89
imp 602 1488
imp 1489 89
imp 1480 1490
imp 1491 89
imp 1492 119
imp 1157 1493
all 1494
all 1495
all 1496
all 1497
= 1 142
imp 1036 1499
imp 481 1500
all 1501
imp 1502 89
imp 1004 1503
imp 1504 89
imp 1371 1049
= 285 0
imp 1507 1049
= 184 827
imp 1509 89
all 1510
imp 1511 89
imp 1512 1390
all 1513
all 1514
s 628
* 1516 5
s 1517
= 769 1518
imp 1519 89
all 1520
imp 1521 89
* 1 1518
+ 1523 127
= 17 1524
imp 1525 89
all 1526
imp 1527 89
imp 1528 89
imp 1522 1529
imp 1530 89
imp 1531 89
imp 1515 1532
imp 1533 89
imp 1534 89
imp 265 1535
imp 1536 89
imp 1537 89
all 1538
imp 1539 89
imp 1540 89
all 1541
imp 1542 89
= 64 621
imp 1544 89
imp 1543 1545
imp 1546 89
imp 1547 89
all 1548
imp 1549 89
imp 1507 89
= 1417 5
imp 1552 89
all 1553
imp 1554 89
imp 1555 89
imp 1551 1556
imp 1416 1557
imp 1558 89
imp 1550 1559
imp 1560 89
imp 1561 89
imp 1508 1562
imp 1563 89
imp 1564 89
imp 1506 1565
imp 1566 89
imp 1567 89
all 1568
imp 1569 89
imp 1505 1570
imp 1505 89
imp 1572 942
imp 1573 89
imp 1571 1574
imp 1575 89
= 1128 285
imp 1577 89
imp 532 1578
imp 1579 89
imp 1580 89
all 1581
imp 1582 89
imp 332 1583
imp 1584 89
imp 1163 1585
imp 1586 89
imp 1587 603
imp 1360 1588
imp 1576 1589
all 1590
all 1591
all 1592
all 1593
all 1594
= 70 5
imp 1596 89
all 1597
imp 1598 89
imp 1599 1096
imp 374 1600
all 1601
all 1602
all 1603
imp 787 963
all 1605
all 1606
imp 1607 881
imp 1608 89
imp 1609 89
imp 265 1610
imp 1611 89
imp 1612 89
all 1613
imp 1614 89
imp 1615 89
all 1616
imp 1617 89
+ 794 621
= 184 1619
imp 1620 89
all 1621
imp 1622 89
imp 1623 963
all 1624
all 1625
* 285 127
s 1627
+ 1628 1
+ 621 142
s 1630
* 1631 5
s 1632
= 1629 1633
imp 1634 89
all 1635
imp 1636 89
* 1 1633
+ 1638 1627
= 17 1639
imp 1640 89
all 1641
imp 1642 89
imp 1643 89
imp 1637 1644
imp 1645 89
imp 1646 89
imp 1626 1647
imp 1648 89
imp 1649 89
imp 265 1650
imp 1651 89
imp 1652 89
all 1653
imp 1654 89
imp 1655 89
all 1656
imp 1657 89
imp 1618 1658
all 1659
all 1660
imp 892 1661
all 1662
all 1663
all 1664
= 323 1278
imp 1666 89
all 1667
imp 1668 89
+ 1283 142
= 17 1670
imp 1671 89
all 1672
imp 1673 89
imp 1674 89
imp 1669 1675
imp 1676 89
imp 1677 89
imp 1276 1678
imp 1679 89
imp 1680 89
imp 265 1681
imp 1682 89
imp 1683 89
all 1684
imp 1685 89
imp 1686 89
all 1687
imp 1688 89
imp 993 1599
imp 1689 1690
imp 147 1691
all 1692
all 1693
all 1694
all 1695
all 1696
* 462 1
= 1698 163
imp 1699 89
all 1700
imp 1701 89
imp 1702 1599
imp 1005 1703
all 1704
all 1705
all 1706
imp 947 1390
all 1708
all 1709
imp 1710 982
imp 1711 89
imp 1712 89
imp 265 1713
imp 1714 89
imp 1715 89
all 1716
imp 1717 89
imp 1718 89
all 1719
imp 1720 89
imp 1721 994
all 1722
imp 1543 606
all 1724
= 143 17
imp 1726 89
all 1727
imp 1728 89
imp 1725 1729
imp 1729 1725
imp 1731 89
imp 1730 1732
imp 1733 89
imp 1556 1734
imp 1723 1735
imp 1005 1736
imp 1416 1737
all 1738
all 1739
all 1740
all 1741
all 1742
all 1434
imp 1022 1744
all 1745
all 1746
all 1747
all 1748
imp 1022 1013
all 1750
all 1751
all 1752
all 1753
imp 993 606
all 1755
imp 1022 1756
all 1757
all 1758
all 1759
all 1760
= 0 0
imp 1762 940
= 64 0
imp 1764 89
imp 1080 1765
imp 1766 89
imp 1767 89
all 1768
imp 1769 89
imp 1762 89
imp 1771 1097
imp 1091 1772
imp 1773 89
imp 1770 1774
imp 1775 89
imp 1776 89
imp 1763 1777
imp 1778 89
imp 1779 89
imp 1048 1780
imp 1781 89
imp 1782 940
all 1783
all 1784
all 1785
imp 1022 941
all 1787
all 1788
all 1789
all 1790
+ 621 1
= 1792 51
imp 1793 89
all 1794
imp 1795 89
imp 1796 1049
imp 1268 1049
v n11
* 5 1799
s 1800
+ 1801 1
= 1802 291
imp 1803 89
all 1804
imp 1805 89
+ 296 1800
= 142 1807
imp 1808 89
all 1809
imp 1810 89
imp 1811 89
imp 1806 1812
imp 1813 89
imp 284 1814
imp 1512 1815
all 1816
all 1817
imp 1818 1532
imp 1819 89
imp 1820 89
imp 265 1821
imp 1822 89
imp 1823 89
all 1824
imp 1825 89
imp 1826 89
all 1827
imp 1828 89
= 1243 285
imp 1830 89
imp 1829 1831
imp 1832 89
imp 1833 89
all 1834
imp 1835 89
= 250 621
imp 1837 89
all 1838
imp 1839 89
* 621 1
= 1841 127
imp 1842 89
all 1843
imp 1844 89
imp 1845 89
imp 1311 1846
imp 1840 1847
imp 1848 89
imp 1836 1849
imp 1850 89
imp 1851 89
imp 1798 1852
imp 1853 89
imp 1854 89
imp 1797 1855
imp 1856 89
imp 1796 940
imp 1268 940
imp 947 1815
all 1860
all 1861
imp 1862 982
imp 1863 89
imp 1864 89
imp 265 1865
imp 1866 89
imp 1867 89
all 1868
imp 1869 89
imp 1870 89
all 1871
imp 1872 89
imp 1873 1305
imp 1874 89
imp 1875 89
all 1876
imp 1877 89
= 1841 5
imp 1879 89
all 1880
imp 1881 89
imp 1882 89
imp 1311 1883
imp 1840 1884
imp 1885 89
imp 1878 1886
imp 1887 89
imp 1888 89
imp 1859 1889
imp 1890 89
imp 1891 89
imp 1858 1892
imp 1893 89
imp 1894 1467
imp 1857 1895
all 1896
all 1897
all 1898
all 1899
all 1900
all 1901
imp 1894 89
all 1903
imp 1904 89
imp 1905 1037
all 1906
imp 1022 1907
all 1908
all 1909
all 1910
all 1911
imp 231 89
all 1913
imp 1914 89
imp 1915 206
all 1916
imp 397 397
imp 102 1918
all 1919
imp 1920 89
imp 92 1921
imp 1922 89
imp 1923 89
imp 102 1924
imp 1925 89
all 1926
imp 942 1260
+ 370 5
= 1929 142
imp 1930 89
all 1931
imp 1932 89
imp 1933 89
imp 532 1934
imp 1935 89
imp 602 1936
imp 1937 89
imp 1928 1938
imp 1939 89
imp 1132 1940
all 1941
all 1942
all 1943
all 1944
imp 940 1037
+ 70 5
= 1947 127
imp 1948 89
all 1949
imp 1950 89
imp 1951 89
imp 349 1952
imp 1953 89
imp 332 1954
imp 1955 89
imp 1946 1956
imp 1957 89
imp 1958 89
all 1959
imp 1960 89
all 1961
all 1962
imp 525 397
imp 606 1964
all 1965
imp 1966 89
imp 397 1967
imp 1968 89
imp 1969 89
imp 525 1970
imp 1971 89
imp 606 397
imp 525 1973
all 1974
imp 1975 89
imp 525 1976
imp 1977 89
imp 1978 89
imp 397 1979
imp 1980 89
imp 1972 1981
all 1982
all 1983
all 1984
= 370 18
imp 1986 89
all 1987
imp 1988 89
imp 1989 1096
imp 374 1990
all 1991
all 1992
all 1993
imp 1989 374
imp 1096 1995
all 1996
all 1997
all 1998
+ 17 163
+ 0 370
= 2000 2001
imp 2002 89
all 2003
imp 2004 89
imp 2005 89
all 2006
imp 2007 89
imp 2008 1599
all 2009
all 2010
* 285 5
+ 142 2012
+ 127 1417
= 2013 2014
imp 2015 89
all 2016
imp 2017 89
imp 2018 89
all 2019
imp 2020 89
+ 127 2012
+ 17 1417
= 2022 2023
imp 2024 89
all 2025
imp 2026 89
imp 2027 89
all 2028
imp 2029 89
= 2013 2023
imp 2031 89
all 2032
imp 2033 89
imp 2034 89
all 2035
imp 2036 89
imp 2030 2037
imp 2021 2038
all 2039
all 2040
all 2041
all 2042
+ 127 1461
+ 17 1006
= 2044 2045
imp 2046 89
all 2047
imp 2048 89
imp 2049 89
all 2050
imp 2051 89
+ 17 1461
+ 127 1006
= 2053 2054
imp 2055 89
all 2056
imp 2057 89
imp 2058 89
all 2059
imp 2060 89
imp 2052 2061
all 2062
all 2063
all 2064
= 1006 127
imp 2066 89
all 2067
imp 2068 89
imp 2052 2030
imp 2069 2070
all 2071
all 2072
all 2073
all 2074
imp 1599 2008
all 2076
all 2077
imp 481 397
imp 606 2079
all 2080
imp 2081 89
imp 606 2082
imp 2083 89
imp 2084 89
imp 525 2085
imp 2086 89
imp 525 2079
all 2088
imp 2089 89
imp 606 2090
imp 2091 89
imp 2092 89
imp 397 2093
imp 2094 89
imp 2087 2095
imp 2021 2096
all 2097
all 2098
all 2099
all 2100
imp 1940 1132
imp 1157 2102
imp 602 2103
all 2104
all 2105
all 2106
all 2107
imp 1940 1129
imp 1157 2109
all 2110
all 2111
all 2112
all 2113
+ 142 370
= 2000 2115
imp 2116 89
all 2117
imp 2118 89
imp 2119 89
all 2120
imp 2121 89
imp 1958 2122
all 2123
all 2124
all 2125
= 5 17
imp 1049 2127
= 184 142
imp 2129 89
all 2130
imp 2131 89
+ 1006 17
= 2133 127
imp 2134 89
all 2135
imp 2136 89
imp 2137 89
imp 2132 2138
imp 2139 89
imp 473 2140
imp 2141 89
imp 2128 2142
imp 2143 89
imp 481 1973
all 2145
imp 2146 89
imp 525 2147
imp 2148 89
imp 2149 89
imp 606 2150
imp 2151 89
imp 2095 2152
imp 2144 2153
all 2154
all 2155
all 2156
all 2157
imp 1972 89
all 2159
imp 2160 89
imp 488 2161
all 2162
all 2163
all 2164
all 2161
all 2166
imp 1599 1702
all 2168
all 2169
all 2170
= 370 285
imp 2172 89
all 2173
imp 2174 89
= 370 142
imp 2176 89
all 2177
imp 2178 89
= 59 621
imp 2180 89
all 2181
imp 2182 89
imp 481 606
imp 2183 2184
all 2185
imp 2186 89
imp 2179 2187
imp 2188 89
imp 2189 89
imp 2175 2190
imp 2191 89
* 17 285
= 59 2193
imp 2194 89
all 2195
imp 2196 89
* 17 142
= 59 2198
imp 2199 89
all 2200
imp 2201 89
* 17 127
= 59 2203
imp 2204 89
all 2205
imp 2206 89
imp 2202 2207
imp 2197 2208
imp 2192 2209
all 2210
all 2211
all 2212
all 2213
all 2214
imp 119 1599
all 2216
all 2217
imp 397 1035
imp 525 2219
all 2220
= 55 17
imp 2222 89
all 2223
imp 2224 89
= 59 51
imp 2226 89
all 2227
imp 2228 89
imp 397 2229
imp 525 2230
all 2231
imp 2232 89
imp 97 2233
imp 2234 89
imp 2235 89
imp 2225 2236
imp 2237 89
imp 2221 2238
all 2239
all 2240
imp 525 1035
imp 397 2242
all 2243
= 59 462
imp 2245 89
all 2246
imp 2247 89
imp 2248 525
imp 525 2248
imp 2250 89
imp 2249 2251
imp 2252 89
imp 2244 2253
all 2254
all 2255
all 2256
imp 606 1035
imp 397 2258
all 2259
imp 2248 397
imp 397 2248
imp 2262 89
imp 2261 2263
imp 2264 89
imp 2260 2265
all 2266
all 2267
all 2268
imp 374 89
imp 378 89
imp 1097 2271
imp 2270 2272
imp 1266 2273
all 2274
all 2275
all 2276
= 250 628
imp 2278 89
all 2279
imp 2280 89
= 59 794
imp 2282 89
all 2283
imp 2284 89
= 1 628
imp 1036 2286
imp 2285 2287
all 2288
imp 2289 89
imp 2281 2290
imp 2291 89
+ 628 1
= 2293 51
imp 2294 89
all 2295
imp 2296 89
imp 2297 1049
v n12
* 5 2299
s 2300
+ 2301 1
= 2302 291
imp 2303 89
all 2304
imp 2305 89
+ 296 2300
= 142 2307
imp 2308 89
all 2309
imp 2310 89
imp 2311 89
imp 2306 2312
imp 2313 89
imp 284 2314
imp 1512 2315
all 2316
all 2317
imp 2318 1532
imp 2319 89
imp 2320 89
imp 265 2321
imp 2322 89
imp 2323 89
all 2324
imp 2325 89
imp 2326 89
all 2327
imp 2328 89
= 1405 621
imp 2330 89
imp 2329 2331
imp 2332 89
imp 2333 89
all 2334
imp 2335 89
* 628 1
= 2337 17
imp 2338 89
all 2339
imp 2340 89
imp 2341 89
imp 1551 2342
imp 2281 2343
imp 2344 89
imp 2336 2345
imp 2346 89
imp 2347 89
imp 1508 2348
imp 2349 89
imp 2350 89
imp 2298 2351
imp 2352 89
imp 2297 942
imp 1273 2315
all 2355
all 2356
imp 2357 1292
imp 2358 89
imp 2359 89
imp 265 2360
imp 2361 89
imp 2362 89
all 2363
imp 2364 89
imp 2365 89
all 2366
imp 2367 89
imp 2368 1305
imp 2369 89
imp 2370 89
all 2371
imp 2372 89
= 2337 5
imp 2374 89
all 2375
imp 2376 89
imp 2377 89
imp 1311 2378
imp 2281 2379
imp 2380 89
imp 2373 2381
imp 2382 89
imp 2383 89
imp 1269 2384
imp 2385 89
imp 2386 89
imp 2354 2387
imp 2388 89
+ 127 17
= 2390 0
imp 2297 2391
* 285 142
= 2393 0
imp 2394 2391
+ 827 794
= 184 2396
imp 2397 89
all 2398
imp 2399 89
imp 2400 2315
all 2401
all 2402
+ 628 621
s 2404
* 2405 5
s 2406
= 769 2407
imp 2408 89
all 2409
imp 2410 89
* 1 2407
+ 2412 127
= 17 2413
imp 2414 89
all 2415
imp 2416 89
imp 2417 89
imp 2411 2418
imp 2419 89
imp 2420 89
imp 2403 2421
imp 2422 89
imp 2423 89
imp 265 2424
imp 2425 89
imp 2426 89
all 2427
imp 2428 89
imp 2429 89
all 2430
imp 2431 89
* 1 69
* 621 285
= 2433 2434
imp 2435 89
imp 2432 2436
imp 2437 89
imp 2438 89
all 2439
imp 2440 89
imp 2394 89
= 2337 69
imp 2443 89
all 2444
imp 2445 89
imp 2446 89
imp 2442 2447
imp 2281 2448
imp 2449 89
imp 2441 2450
imp 2451 89
imp 2452 89
imp 2395 2453
imp 2454 89
imp 2455 89
imp 2392 2456
imp 2457 89
imp 2389 2458
imp 2353 2459
imp 1311 2460
imp 1551 2461
imp 2292 2462
all 2463
all 2464
all 2465
all 2466
all 2467
all 2468
all 2469
imp 940 89
imp 2394 1049
= 64 2434
imp 2473 89
imp 2329 2474
imp 2475 89
imp 2476 89
all 2477
imp 2478 89
imp 2442 2378
imp 2281 2480
imp 2481 89
imp 2479 2482
imp 2483 89
imp 2484 89
imp 2472 2485
imp 2486 89
imp 2487 89
imp 2298 2488
imp 2489 89
imp 2490 89
all 2491
imp 2492 89
imp 1507 942
imp 2368 1545
imp 2495 89
imp 2496 89
all 2497
imp 2498 89
imp 1551 2378
imp 2281 2500
imp 2501 89
imp 2499 2502
imp 2503 89
imp 2504 89
imp 2494 2505
imp 2506 89
imp 2507 89
imp 2354 2508
imp 2509 89
imp 2510 89
all 2511
imp 2512 89
imp 2297 940
imp 947 2315
all 2515
all 2516
imp 2517 982
imp 2518 89
imp 2519 89
imp 265 2520
imp 2521 89
imp 2522 89
all 2523
imp 2524 89
imp 2525 89
all 2526
imp 2527 89
imp 2528 1305
imp 2529 89
imp 2530 89
all 2531
imp 2532 89
imp 2533 2381
imp 2534 89
imp 2535 89
imp 1859 2536
imp 2537 89
imp 2538 89
imp 2514 2539
imp 2540 89
imp 2541 89
all 2542
imp 2543 89
= 17 8
imp 2544 2545
imp 2513 2546
imp 2493 2547
all 2548
all 2549
all 2550
imp 207 2551
imp 2471 2552
imp 1266 2553
all 2554
all 2555
all 2556
= 59 628
imp 2558 89
all 2559
imp 2560 89
= 1 621
imp 1036 2562
imp 2561 2563
all 2564
imp 2565 89
imp 1840 2566
imp 2567 89
imp 2568 2493
imp 2568 89
imp 2570 942
imp 2571 89
imp 2569 2572
imp 2573 89
imp 2568 2513
imp 2570 940
imp 2576 89
imp 2575 2577
imp 2578 89
imp 2568 2544
imp 2570 206
imp 2581 89
imp 2580 2582
imp 2583 89
imp 2584 2545
imp 2579 2585
imp 2574 2586
all 2587
all 2588
all 2589
imp 207 2590
imp 2471 2591
all 2592
all 2593
all 2594
imp 1587 206
imp 1360 2596
imp 1576 2597
imp 1268 2598
all 2599
all 2600
all 2601
all 2602
all 2603
= 250 1374
imp 2605 89
all 2606
imp 2607 89
= 59 1799
imp 2609 89
all 2610
imp 2611 89
= 1 1374
imp 1036 2613
imp 2612 2614
all 2615
imp 2616 89
imp 2608 2617
imp 2618 89
+ 1799 1
= 2620 51
imp 2621 89
all 2622
imp 2623 89
= 827 0
imp 2624 2625
* 2299 1799
= 2627 0
imp 2628 2625
v n15
= 184 2630
imp 2631 89
all 2632
imp 2633 89
v n16
* 5 2635
s 2636
+ 2637 1
= 2638 291
imp 2639 89
all 2640
imp 2641 89
+ 296 2636
= 142 2643
imp 2644 89
all 2645
imp 2646 89
imp 2647 89
imp 2642 2648
imp 2649 89
imp 284 2650
imp 2634 2651
all 2652
all 2653
v n13
s 2655
* 2656 5
s 2657
= 769 2658
imp 2659 89
all 2660
imp 2661 89
* 1 2658
+ 2663 127
= 17 2664
imp 2665 89
all 2666
imp 2667 89
imp 2668 89
imp 2662 2669
imp 2670 89
imp 2671 89
imp 2654 2672
imp 2673 89
imp 2674 89
imp 265 2675
imp 2676 89
imp 2677 89
all 2678
imp 2679 89
imp 2680 89
all 2681
imp 2682 89
* 2655 2299
= 64 2684
imp 2685 89
imp 2683 2686
imp 2687 89
imp 2688 89
all 2689
imp 2690 89
= 250 1799
imp 2692 89
all 2693
imp 2694 89
imp 2628 89
* 1799 1
= 2697 5
imp 2698 89
all 2699
imp 2700 89
imp 2701 89
imp 2696 2702
imp 2695 2703
imp 2704 89
imp 2691 2705
imp 2706 89
imp 2707 89
imp 2629 2708
imp 2709 89
imp 2710 89
imp 2626 2711
imp 2712 89
imp 2713 89
all 2714
imp 2715 89
imp 2619 2716
imp 2619 89
= 794 0
imp 2718 2719
imp 2720 89
imp 2717 2721
imp 2722 89
= 184 2655
imp 2724 89
all 2725
imp 2726 89
v n14
* 5 2728
s 2729
+ 2730 1
= 2731 291
imp 2732 89
all 2733
imp 2734 89
+ 296 2729
= 142 2736
imp 2737 89
all 2738
imp 2739 89
imp 2740 89
imp 2735 2741
imp 2742 89
imp 284 2743
imp 2727 2744
all 2745
all 2746
s 1374
+ 2748 1
s 1799
* 2750 5
s 2751
= 2749 2752
imp 2753 89
all 2754
imp 2755 89
* 1 2752
+ 2757 1374
= 17 2758
imp 2759 89
all 2760
imp 2761 89
imp 2762 89
imp 2756 2763
imp 2764 89
imp 2765 89
imp 2747 2766
imp 2767 89
imp 2768 89
imp 265 2769
imp 2770 89
imp 2771 89
all 2772
imp 2773 89
imp 2774 89
all 2775
imp 2776 89
= 628 0
= 621 0
imp 2778 2779
= 328 794
imp 2781 89
all 2782
imp 2783 89
= 7 827
imp 2785 89
all 2786
imp 2787 89
* 794 628
+ 2789 1
= 2790 2627
imp 2791 89
imp 2788 2792
imp 2793 89
imp 2794 89
all 2795
imp 2796 89
imp 2784 2797
imp 2798 89
imp 2780 2799
imp 2800 89
imp 2624 2779
= 2299 0
imp 2803 2779
= 184 2299
imp 2805 89
all 2806
imp 2807 89
imp 2808 2651
all 2809
all 2810
* 2748 5
s 2812
= 769 2813
imp 2814 89
all 2815
imp 2816 89
* 1 2813
+ 2818 127
= 17 2819
imp 2820 89
all 2821
imp 2822 89
imp 2823 89
imp 2817 2824
imp 2825 89
imp 2826 89
imp 2811 2827
imp 2828 89
imp 2829 89
imp 265 2830
imp 2831 89
imp 2832 89
all 2833
imp 2834 89
imp 2835 89
all 2836
imp 2837 89
= 64 2655
imp 2839 89
imp 2838 2840
imp 2841 89
imp 2842 89
all 2843
imp 2844 89
imp 2803 89
imp 2846 2702
imp 2695 2847
imp 2848 89
imp 2845 2849
imp 2850 89
imp 2851 89
imp 2804 2852
imp 2853 89
imp 2854 89
imp 2802 2855
imp 2856 89
imp 2857 89
all 2858
imp 2859 89
imp 2619 2860
imp 2718 1507
imp 2862 89
imp 2861 2863
imp 2864 89
= 184 1374
imp 2866 89
all 2867
imp 2868 89
imp 2869 2744
all 2870
all 2871
+ 1516 1
s 794
* 2874 5
s 2875
= 2873 2876
imp 2877 89
all 2878
imp 2879 89
* 1 2876
+ 2881 628
= 17 2882
imp 2883 89
all 2884
imp 2885 89
imp 2886 89
imp 2880 2887
imp 2888 89
imp 2889 89
imp 2872 2890
imp 2891 89
imp 2892 89
imp 265 2893
imp 2894 89
imp 2895 89
all 2896
imp 2897 89
imp 2898 89
all 2899
imp 2900 89
= 328 285
imp 2902 89
all 2903
imp 2904 89
= 7 621
imp 2906 89
all 2907
imp 2908 89
+ 2393 1
= 2910 2299
imp 2911 89
imp 2909 2912
imp 2913 89
imp 2914 89
all 2915
imp 2916 89
imp 2905 2917
imp 2918 89
imp 1798 2919
imp 2920 89
imp 2624 1049
= 1799 0
imp 2923 1049
imp 1512 2651
all 2925
all 2926
imp 2927 1532
imp 2928 89
imp 2929 89
imp 265 2930
imp 2931 89
imp 2932 89
all 2933
imp 2934 89
imp 2935 89
all 2936
imp 2937 89
= 64 2299
imp 2939 89
imp 2938 2940
imp 2941 89
imp 2942 89
all 2943
imp 2944 89
imp 2923 89
imp 2946 2702
imp 2695 2947
imp 2948 89
imp 2945 2949
imp 2950 89
imp 2951 89
imp 2924 2952
imp 2953 89
imp 2954 89
imp 2922 2955
imp 2956 89
imp 2957 89
all 2958
imp 2959 89
imp 2619 2960
imp 2718 942
imp 2962 89
imp 2961 2963
imp 2964 89
imp 947 2744
all 2966
all 2967
imp 2968 1349
imp 2969 89
imp 2970 89
imp 265 2971
imp 2972 89
imp 2973 89
all 2974
imp 2975 89
imp 2976 89
all 2977
imp 2978 89
= 1128 1799
imp 2980 89
imp 532 2981
imp 2982 89
imp 2983 89
all 2984
imp 2985 89
imp 332 2986
imp 2987 89
imp 1163 2988
imp 2989 89
= 621 370
imp 2990 2991
imp 2979 2992
imp 2965 2993
imp 2921 2994
imp 2901 2995
imp 2865 2996
imp 2801 2997
imp 2777 2998
imp 2723 2999
all 3000
all 3001
all 3002
all 3003
all 3004
all 3005
all 3006
all 3007
all 3008
all 3009
all 3010
all 3011
imp 207 123
imp 1599 3013
all 3014
all 3015
= 48 5
imp 3017 89
all 3018
imp 3019 89
imp 3020 206
all 3021
imp 397 119
imp 1599 3023
all 3024
all 3025
imp 2229 1035
all 3027
imp 206 940
= 52 5
imp 3030 89
imp 1080 3031
imp 3032 89
imp 3033 89
all 3034
imp 3035 89
= 370 51
imp 3037 89
all 3038
imp 3039 89
imp 3040 89
imp 207 3041
imp 1091 3042
imp 3043 89
imp 3036 3044
imp 3045 89
imp 3046 89
imp 3029 3047
imp 3048 89
imp 3049 89
imp 1048 3050
imp 3051 89
imp 892 3052
imp 1091 3053
all 3054
all 3055
all 3056
imp 1371 940
imp 1721 995
imp 3059 89
imp 3060 89
all 3061
imp 3062 89
imp 1005 1556
imp 1416 3064
imp 3065 89
imp 3063 3066
imp 3067 89
imp 3068 89
imp 943 3069
imp 3070 89
imp 3071 89
imp 3058 3072
imp 3073 89
imp 3074 89
all 3075
imp 3076 89
imp 3077 1037
imp 1360 3078
all 3079
all 3080
imp 1034 3081
all 3082
all 3083
imp 1117 1111
imp 1043 3085
all 3086
all 3087
all 3088
imp 1505 3077
imp 1572 206
imp 3091 89
imp 3090 3092
imp 3093 89
imp 3094 1037
imp 1360 3095
all 3096
all 3097
imp 1043 3098
all 3099
all 3100
+ 893 1
= 3102 1518
imp 3103 89
all 3104
imp 3105 89
+ 1523 621
= 17 3107
imp 3108 89
all 3109
imp 3110 89
imp 3111 89
imp 3106 3112
imp 3113 89
imp 3114 89
imp 1515 3115
imp 3116 89
imp 3117 89
imp 265 3118
imp 3119 89
imp 3120 89
all 3121
imp 3122 89
imp 3123 89
all 3124
imp 3125 89
imp 2329 1305
imp 3127 89
imp 3128 89
all 3129
imp 3130 89
imp 3131 2381
imp 3132 89
imp 3133 89
imp 1798 3134
imp 3135 89
imp 3136 89
imp 2298 3137
imp 3138 89
imp 3139 89
all 3140
imp 3141 89
imp 2568 3142
imp 3143 2572
imp 3144 89
imp 1710 1349
imp 3146 89
imp 3147 89
imp 265 3148
imp 3149 89
imp 3150 89
all 3151
imp 3152 89
imp 3153 89
all 3154
imp 3155 89
= 1128 142
imp 3157 89
imp 532 3158
imp 3159 89
imp 3160 89
all 3161
imp 3162 89
imp 332 3163
imp 3164 89
imp 1163 3165
imp 3166 89
imp 3167 1035
imp 3156 3168
imp 3145 3169
imp 3126 3170
all 3171
all 3172
all 3173
all 3174
imp 1043 3175
all 3176
all 3177
= 250 5
imp 3179 89
all 3180
imp 3181 89
= 1 5
imp 1036 3183
imp 397 3184
all 3185
imp 3186 89
imp 3182 3187
imp 3188 89
imp 2727 2315
all 3190
all 3191
s 827
+ 3193 1
= 3194 2752
imp 3195 89
all 3196
imp 3197 89
+ 2757 827
= 17 3199
imp 3200 89
all 3201
imp 3202 89
imp 3203 89
imp 3198 3204
imp 3205 89
imp 3206 89
imp 3192 3207
imp 3208 89
imp 3209 89
imp 265 3210
imp 3211 89
imp 3212 89
all 3213
imp 3214 89
imp 3215 89
all 3216
imp 3217 89
= 250 794
imp 3219 89
all 3220
imp 3221 89
= 59 827
imp 3223 89
all 3224
imp 3225 89
= 1 794
imp 1036 3227
imp 3226 3228
all 3229
imp 3230 89
imp 3222 3231
imp 3232 89
+ 827 1
= 3234 51
imp 3235 89
all 3236
imp 3237 89
imp 3238 2779
* 628 1374
= 3240 0
imp 3241 2779
imp 2808 2744
all 3243
all 3244
imp 3245 2827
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
* 794 1799
= 64 3257
imp 3258 89
imp 3256 3259
imp 3260 89
imp 3261 89
all 3262
imp 3263 89
= 250 827
imp 3265 89
all 3266
imp 3267 89
imp 3241 89
* 827 1
= 3270 5
imp 3271 89
all 3272
imp 3273 89
imp 3274 89
imp 3269 3275
imp 3268 3276
imp 3277 89
imp 3264 3278
imp 3279 89
imp 3280 89
imp 3242 3281
imp 3282 89
imp 3283 89
imp 3239 3284
imp 3285 89
imp 3286 89
all 3287
imp 3288 89
imp 3233 3289
imp 3233 89
imp 3291 1507
imp 3292 89
imp 3290 3293
imp 3294 89
imp 2869 2315
all 3296
all 3297
imp 3298 2890
imp 3299 89
imp 3300 89
imp 265 3301
imp 3302 89
imp 3303 89
all 3304
imp 3305 89
imp 3306 89
all 3307
imp 3308 89
= 2910 3240
imp 3310 89
imp 2909 3311
imp 3312 89
imp 3313 89
all 3314
imp 3315 89
imp 2905 3316
imp 3317 89
imp 1798 3318
imp 3319 89
imp 3238 1049
= 1374 0
imp 3322 1049
imp 1512 2744
all 3324
all 3325
imp 3326 1532
imp 3327 89
imp 3328 89
imp 265 3329
imp 3330 89
imp 3331 89
all 3332
imp 3333 89
imp 3334 89
all 3335
imp 3336 89
= 64 1799
imp 3338 89
imp 3337 3339
imp 3340 89
imp 3341 89
all 3342
imp 3343 89
imp 3322 89
imp 3345 3275
imp 3268 3346
imp 3347 89
imp 3344 3348
imp 3349 89
imp 3350 89
imp 3323 3351
imp 3352 89
imp 3353 89
imp 3321 3354
imp 3355 89
imp 3356 89
all 3357
imp 3358 89
imp 3233 3359
imp 3291 942
imp 3361 89
imp 3360 3362
imp 3363 89
imp 2517 1349
imp 3365 89
imp 3366 89
imp 265 3367
imp 3368 89
imp 3369 89
all 3370
imp 3371 89
imp 3372 89
all 3373
imp 3374 89
= 1128 1374
imp 3376 89
imp 532 3377
imp 3378 89
imp 3379 89
all 3380
imp 3381 89
imp 332 3382
imp 3383 89
imp 1163 3384
imp 3385 89
= 127 1
imp 3386 3387
imp 3375 3388
imp 3364 3389
imp 3320 3390
imp 3309 3391
imp 3295 3392
imp 3218 3393
all 3394
all 3395
all 3396
all 3397
all 3398
all 3399
all 3400
imp 3189 3401
all 3402
all 3403
all 3404
imp 1599 89
imp 1025 206
all 3407
imp 3406 3408
all 3409
all 3410
imp 397 89
imp 1117 206
all 3413
imp 3412 3414
all 3415
all 3416
imp 1587 1499
imp 1360 3418
imp 1576 3419
all 3420
all 3421
all 3422
imp 3412 3423
all 3424
all 3425
imp 525 89
imp 2869 963
all 3428
all 3429
= 3102 2876
imp 3431 89
all 3432
imp 3433 89
+ 2881 621
= 17 3435
imp 3436 89
all 3437
imp 3438 89
imp 3439 89
imp 3434 3440
imp 3441 89
imp 3442 89
imp 3430 3443
imp 3444 89
imp 3445 89
imp 265 3446
imp 3447 89
imp 3448 89
all 3449
imp 3450 89
imp 3451 89
all 3452
imp 3453 89
= 1 285
imp 1036 3455
imp 2183 3456
all 3457
imp 3458 89
imp 1416 3459
imp 3460 89
* 142 628
= 3462 0
imp 3463 1049
* 285 794
= 64 3465
imp 3466 89
imp 1829 3467
imp 3468 89
imp 3469 89
all 3470
imp 3471 89
imp 3463 89
imp 3473 1883
imp 1840 3474
imp 3475 89
imp 3472 3476
imp 3477 89
imp 3478 89
imp 3464 3479
imp 3480 89
imp 3481 89
imp 1797 3482
imp 3483 89
imp 3484 89
all 3485
imp 3486 89
imp 3461 3487
imp 3461 89
imp 3489 942
imp 3490 89
imp 3488 3491
imp 3492 89
imp 966 1349
imp 3494 89
imp 3495 89
imp 265 3496
imp 3497 89
imp 3498 89
all 3499
imp 3500 89
imp 3501 89
all 3502
imp 3503 89
= 1128 3462
imp 3505 89
imp 532 3506
imp 3507 89
imp 3508 89
all 3509
imp 3510 89
imp 332 3511
imp 3512 89
imp 1163 3513
imp 3514 89
imp 3515 2562
imp 3504 3516
imp 3493 3517
imp 3454 3518
all 3519
all 3520
all 3521
all 3522
imp 3427 3523
imp 3189 3524
all 3525
all 3526
all 3527
* 142 794
= 1128 3529
imp 3530 89
imp 532 3531
imp 3532 89
imp 3533 89
all 3534
imp 3535 89
imp 332 3536
imp 3537 89
imp 1163 3538
imp 3539 89
= 3529 0
imp 3541 1049
* 285 827
= 64 3543
imp 3544 89
imp 2329 3545
imp 3546 89
imp 3547 89
all 3548
imp 3549 89
imp 3541 89
imp 3551 2378
imp 2281 3552
imp 3553 89
imp 3550 3554
imp 3555 89
imp 3556 89
imp 3542 3557
imp 3558 89
imp 3559 89
imp 2298 3560
imp 3561 89
imp 3562 89
all 3563
imp 3564 89
imp 2568 3565
imp 3566 2572
imp 3567 89
= 184 1799
imp 3569 89
all 3570
imp 3571 89
imp 3572 1390
all 3573
all 3574
* 3193 5
s 3576
= 3102 3577
imp 3578 89
all 3579
imp 3580 89
* 1 3577
+ 3582 621
= 17 3583
imp 3584 89
all 3585
imp 3586 89
imp 3587 89
imp 3581 3588
imp 3589 89
imp 3590 89
imp 3575 3591
imp 3592 89
imp 3593 89
imp 265 3594
imp 3595 89
imp 3596 89
all 3597
imp 3598 89
imp 3599 89
all 3600
imp 3601 89
imp 2808 1815
all 3603
all 3604
= 2873 2813
imp 3606 89
all 3607
imp 3608 89
+ 2818 628
= 17 3610
imp 3611 89
all 3612
imp 3613 89
imp 3614 89
imp 3609 3615
imp 3616 89
imp 3617 89
imp 3605 3618
imp 3619 89
imp 3620 89
imp 265 3621
imp 3622 89
imp 3623 89
all 3624
imp 3625 89
imp 3626 89
all 3627
imp 3628 89
+ 794 1
= 3630 51
imp 3631 89
all 3632
imp 3633 89
imp 3634 1268
= 3543 0
imp 3636 1268
* 5 2655
s 3638
+ 3639 1
= 3640 291
imp 3641 89
all 3642
imp 3643 89
+ 296 3638
= 142 3645
imp 3646 89
all 3647
imp 3648 89
imp 3649 89
imp 3644 3650
imp 3651 89
imp 284 3652
imp 2869 3653
all 3654
all 3655
= 769 2876
imp 3657 89
all 3658
imp 3659 89
+ 2881 127
= 17 3661
imp 3662 89
all 3663
imp 3664 89
imp 3665 89
imp 3660 3666
imp 3667 89
imp 3668 89
imp 3656 3669
imp 3670 89
imp 3671 89
imp 265 3672
imp 3673 89
imp 3674 89
all 3675
imp 3676 89
imp 3677 89
all 3678
imp 3679 89
* 621 1374
= 64 3681
imp 3682 89
imp 3680 3683
imp 3684 89
imp 3685 89
all 3686
imp 3687 89
imp 3636 89
* 794 1
= 3690 5
imp 3691 89
all 3692
imp 3693 89
imp 3694 89
imp 3689 3695
imp 3222 3696
imp 3697 89
imp 3688 3698
imp 3699 89
imp 3700 89
imp 3637 3701
imp 3702 89
imp 3703 89
imp 3635 3704
imp 3705 89
imp 3706 89
all 3707
imp 3708 89
imp 2292 3709
imp 2292 89
imp 3711 1049
imp 3712 89
imp 3710 3713
imp 3714 89
imp 1273 1815
all 3716
all 3717
+ 667 1
= 3719 1278
imp 3720 89
all 3721
imp 3722 89
+ 1283 285
= 17 3724
imp 3725 89
all 3726
imp 3727 89
imp 3728 89
imp 3723 3729
imp 3730 89
imp 3731 89
imp 3718 3732
imp 3733 89
imp 3734 89
imp 265 3735
imp 3736 89
imp 3737 89
all 3738
imp 3739 89
imp 3740 89
all 3741
imp 3742 89
= 1481 3543
imp 3744 89
imp 1145 3745
imp 3746 89
imp 3747 89
all 3748
imp 3749 89
imp 602 3750
imp 3751 89
imp 1480 3752
imp 3753 89
imp 3754 3227
imp 3743 3755
imp 3715 3756
imp 3629 3757
+ 2874 1
= 3759 2752
imp 3760 89
all 3761
imp 3762 89
+ 2757 794
= 17 3764
imp 3765 89
all 3766
imp 3767 89
imp 3768 89
imp 3763 3769
imp 3770 89
imp 3771 89
imp 3192 3772
imp 3773 89
imp 3774 89
imp 265 3775
imp 3776 89
imp 3777 89
all 3778
imp 3779 89
imp 3780 89
all 3781
imp 3782 89
imp 3238 1507
= 3681 0
imp 3785 1507
imp 3572 2744
all 3787
all 3788
= 769 3577
imp 3790 89
all 3791
imp 3792 89
+ 3582 127
= 17 3794
imp 3795 89
all 3796
imp 3797 89
imp 3798 89
imp 3793 3799
imp 3800 89
imp 3801 89
imp 3789 3802
imp 3803 89
imp 3804 89
imp 265 3805
imp 3806 89
imp 3807 89
all 3808
imp 3809 89
imp 3810 89
all 3811
imp 3812 89
* 628 1799
= 64 3814
imp 3815 89
imp 3813 3816
imp 3817 89
imp 3818 89
all 3819
imp 3820 89
imp 3785 89
imp 3822 3275
imp 3268 3823
imp 3824 89
imp 3821 3825
imp 3826 89
imp 3827 89
imp 3786 3828
imp 3829 89
imp 3830 89
imp 3784 3831
imp 3832 89
imp 3833 89
all 3834
imp 3835 89
imp 3233 3836
imp 3291 1268
imp 3838 89
imp 3837 3839
imp 3840 89
= 323 1518
imp 3842 89
all 3843
imp 3844 89
+ 1523 142
= 17 3846
imp 3847 89
all 3848
imp 3849 89
imp 3850 89
imp 3845 3851
imp 3852 89
imp 3853 89
imp 2318 3854
imp 3855 89
imp 3856 89
imp 265 3857
imp 3858 89
imp 3859 89
all 3860
imp 3861 89
imp 3862 89
all 3863
imp 3864 89
= 1128 3681
imp 3866 89
imp 532 3867
imp 3868 89
imp 3869 89
all 3870
imp 3871 89
imp 332 3872
imp 3873 89
imp 1163 3874
imp 3875 89
= 1 827
imp 3876 3877
imp 3865 3878
imp 3841 3879
imp 3783 3880
all 3881
= 184 2728
imp 3883 89
all 3884
imp 3885 89
imp 3886 3653
all 3887
all 3888
s 2299
* 3890 5
s 3891
= 3194 3892
imp 3893 89
all 3894
imp 3895 89
* 1 3892
+ 3897 827
= 17 3898
imp 3899 89
all 3900
imp 3901 89
imp 3902 89
imp 3896 3903
imp 3904 89
imp 3905 89
imp 3889 3906
imp 3907 89
imp 3908 89
imp 265 3909
imp 3910 89
imp 3911 89
all 3912
imp 3913 89
imp 3914 89
all 3915
imp 3916 89
= 59 1374
imp 3918 89
all 3919
imp 3920 89
imp 1036 3877
imp 3921 3922
all 3923
imp 3924 89
imp 3268 3925
imp 3926 89
+ 1374 1
= 3928 51
imp 3929 89
all 3930
imp 3931 89
imp 3932 1049
= 3814 0
imp 3934 1049
* 5 2630
s 3936
+ 3937 1
= 3938 291
imp 3939 89
all 3940
imp 3941 89
+ 296 3936
= 142 3943
imp 3944 89
all 3945
imp 3946 89
imp 3947 89
imp 3942 3948
imp 3949 89
imp 284 3950
imp 1512 3951
all 3952
all 3953
imp 3954 1532
imp 3955 89
imp 3956 89
imp 265 3957
imp 3958 89
imp 3959 89
all 3960
imp 3961 89
imp 3962 89
all 3963
imp 3964 89
* 794 2299
= 64 3966
imp 3967 89
imp 3965 3968
imp 3969 89
imp 3970 89
all 3971
imp 3972 89
imp 3934 89
* 1374 1
= 3975 5
imp 3976 89
all 3977
imp 3978 89
imp 3979 89
imp 3974 3980
imp 2608 3981
imp 3982 89
imp 3973 3983
imp 3984 89
imp 3985 89
imp 3935 3986
imp 3987 89
imp 3988 89
imp 3933 3989
imp 3990 89
imp 3991 89
all 3992
imp 3993 89
imp 3927 3994
imp 3927 89
imp 3996 942
imp 3997 89
imp 3995 3998
imp 3999 89
imp 947 3653
all 4001
all 4002
imp 4003 1349
imp 4004 89
imp 4005 89
imp 265 4006
imp 4007 89
imp 4008 89
all 4009
imp 4010 89
imp 4011 89
all 4012
imp 4013 89
= 1128 3814
imp 4015 89
imp 532 4016
imp 4017 89
imp 4018 89
all 4019
imp 4020 89
imp 332 4021
imp 4022 89
imp 1163 4023
imp 4024 89
imp 4025 2613
imp 4014 4026
imp 4000 4027
imp 3917 4028
all 4029
all 4030
imp 2634 2744
all 4032
all 4033
= 3102 2658
imp 4035 89
all 4036
imp 4037 89
+ 2663 621
= 17 4039
imp 4040 89
all 4041
imp 4042 89
imp 4043 89
imp 4038 4044
imp 4045 89
imp 4046 89
imp 4034 4047
imp 4048 89
imp 4049 89
imp 265 4050
imp 4051 89
imp 4052 89
all 4053
imp 4054 89
imp 4055 89
all 4056
imp 4057 89
* 142 2299
= 4059 0
imp 4060 1049
* 285 2655
= 64 4062
imp 4063 89
imp 2938 4064
imp 4065 89
imp 4066 89
all 4067
imp 4068 89
imp 4060 89
imp 4070 2702
imp 2695 4071
imp 4072 89
imp 4069 4073
imp 4074 89
imp 4075 89
imp 4061 4076
imp 4077 89
imp 4078 89
imp 2922 4079
imp 4080 89
imp 4081 89
all 4082
imp 4083 89
imp 2619 4084
imp 4085 2963
imp 4086 89
= 1128 4059
imp 4088 89
imp 532 4089
imp 4090 89
imp 4091 89
all 4092
imp 4093 89
imp 332 4094
imp 4095 89
imp 1163 4096
imp 4097 89
= 1 1799
imp 4098 4099
imp 2979 4100
imp 4087 4101
imp 4058 4102
all 4103
all 4104
all 4105
= 1841 794
imp 4107 89
all 4108
imp 4109 89
imp 4110 89
imp 3226 89
= 184 2635
imp 4113 89
all 4114
imp 4115 89
imp 4116 963
all 4117
all 4118
s 2728
* 4120 5
s 4121
= 3102 4122
imp 4123 89
all 4124
imp 4125 89
* 1 4122
+ 4127 621
= 17 4128
imp 4129 89
all 4130
imp 4131 89
imp 4132 89
imp 4126 4133
imp 4134 89
imp 4135 89
imp 4119 4136
imp 4137 89
imp 4138 89
imp 265 4139
imp 4140 89
imp 4141 89
all 4142
imp 4143 89
imp 4144 89
all 4145
imp 4146 89
* 142 2655
= 4148 0
imp 4149 1049
* 285 2728
= 64 4151
imp 4152 89
imp 1829 4153
imp 4154 89
imp 4155 89
all 4156
imp 4157 89
imp 4149 89
imp 4159 1883
imp 1840 4160
imp 4161 89
imp 4158 4162
imp 4163 89
imp 4164 89
imp 4150 4165
imp 4166 89
imp 4167 89
imp 1797 4168
imp 4169 89
imp 4170 89
all 4171
imp 4172 89
imp 3461 4173
imp 4174 3491
imp 4175 89
= 1128 4148
imp 4177 89
imp 532 4178
imp 4179 89
imp 4180 89
all 4181
imp 4182 89
imp 332 4183
imp 4184 89
imp 1163 4185
imp 4186 89
= 1 2299
imp 4187 4188
imp 3504 4189
imp 4176 4190
imp 4147 4191
all 4192
all 4193
all 4194
all 4195
imp 4112 4196
imp 3189 4197
imp 3921 89
* 142 2728
= 4200 0
imp 4201 1049
* 285 2630
= 64 4203
imp 4204 89
imp 1829 4205
imp 4206 89
imp 4207 89
all 4208
imp 4209 89
imp 4201 89
imp 4211 1883
imp 1840 4212
imp 4213 89
imp 4210 4214
imp 4215 89
imp 4216 89
imp 4202 4217
imp 4218 89
imp 4219 89
imp 1797 4220
imp 4221 89
imp 4222 89
all 4223
imp 4224 89
imp 3461 4225
imp 4226 3491
imp 4227 89
= 1128 4200
imp 4229 89
imp 532 4230
imp 4231 89
imp 4232 89
all 4233
imp 4234 89
imp 332 4235
imp 4236 89
imp 1163 4237
imp 4238 89
= 1 2655
imp 4239 4240
imp 3504 4241
imp 4228 4242
imp 3454 4243
all 4244
all 4245
all 4246
all 4247
imp 4199 4248
imp 3189 4249
all 4250
hyp
spec 3527 628 4252
spec 4251 621 4253
spec 4198 285 4254
mp 2568 4255 4252
mp 4111 4256 4252
spec 4106 127 4257
spec 4031 17 4258
spec 3882 5 4259
spec 3758 1 4260
mp 3602 4261 4252
mp 3568 4262 4252
mp 3156 4263 4252
= 1146 5
imp 4265 89
imp 1145 4266
imp 4267 89
imp 4268 89
all 4269
imp 4270 89
imp 602 4271
imp 4272 89
imp 943 4273
imp 4274 89
* 127 628
* 1 794
= 3465 4277
= 2873 3577
imp 4279 89
all 4280
imp 4281 89
+ 3582 628
= 17 4283
imp 4284 89
all 4285
imp 4286 89
imp 4287 89
imp 4282 4288
imp 4289 89
imp 4290 89
imp 3575 4291
imp 4292 89
imp 4293 89
imp 265 4294
imp 4295 89
imp 4296 89
all 4297
imp 4298 89
imp 4299 89
all 4300
imp 4301 89
= 3759 2813
imp 4303 89
all 4304
imp 4305 89
+ 2818 794
= 17 4307
imp 4308 89
all 4309
imp 4310 89
imp 4311 89
imp 4306 4312
imp 4313 89
imp 4314 89
imp 3605 4315
imp 4316 89
imp 4317 89
imp 265 4318
imp 4319 89
imp 4320 89
all 4321
imp 4322 89
imp 4323 89
all 4324
imp 4325 89
imp 3605 2827
imp 4327 89
imp 4328 89
imp 265 4329
imp 4330 89
imp 4331 89
all 4332
imp 4333 89
imp 4334 89
all 4335
imp 4336 89
= 285 1
imp 4337 4338
imp 4326 4339
= 323 2752
imp 4341 89
all 4342
imp 4343 89
+ 2757 142
= 17 4345
imp 4346 89
all 4347
imp 4348 89
imp 4349 89
imp 4344 4350
imp 4351 89
imp 4352 89
imp 3192 4353
imp 4354 89
imp 4355 89
imp 265 4356
imp 4357 89
imp 4358 89
all 4359
imp 4360 89
imp 4361 89
all 4362
imp 4363 89
= 769 2752
imp 4365 89
all 4366
imp 4367 89
+ 2757 127
= 17 4369
imp 4370 89
all 4371
imp 4372 89
imp 4373 89
imp 4368 4374
imp 4375 89
imp 4376 89
imp 3192 4377
imp 4378 89
imp 4379 89
imp 265 4380
imp 4381 89
imp 4382 89
all 4383
imp 4384 89
imp 4385 89
all 4386
imp 4387 89
imp 4388 119
imp 4364 4389
all 4390
imp 4003 982
imp 4392 89
imp 4393 89
imp 265 4394
imp 4395 89
imp 4396 89
all 4397
imp 4398 89
imp 4399 89
all 4400
imp 4401 89
imp 4402 119
imp 4014 4403
all 4404
all 4405
spec 1365 285 4252
spec 4406 621 4407
spec 4391 142 4408
spec 4340 127 4409
mp 4302 4410 4252
mp 3602 4411 4252
refl 3462
law 4413
subst 4278 142 127 4412 4414
subst 4275 3462 4276 4415 4252
mp 3540 4264 4416
intro 4417
intro 4418
intro 4419
intro 4420
intro 4421
gen 4422
gen 4423
gen 4424
gen 4425
gen 4426
intro 4427
intro 4428
gen 4429
gen 4430
gen 4431
intro 4432
imp 2719 940
= 64 827
imp 4435 89
imp 2528 4436
imp 4437 89
imp 4438 89
all 4439
imp 4440 89
imp 2719 89
imp 4442 2378
imp 2281 4443
imp 4444 89
imp 4441 4445
imp 4446 89
imp 4447 89
imp 4434 4448
imp 4449 89
imp 4450 89
imp 2514 4451
imp 4452 89
imp 4453 89
all 4454
imp 4455 89
imp 2568 4456
imp 4457 2582
imp 4458 89
imp 4459 89
all 4460
imp 2625 940
= 64 1374
imp 4463 89
imp 1080 4464
imp 4465 89
imp 4466 89
all 4467
imp 4468 89
imp 2625 89
imp 4470 1097
imp 1091 4471
imp 4472 89
imp 4469 4473
imp 4474 89
imp 4475 89
imp 4462 4476
imp 4477 89
imp 4478 89
imp 1048 4479
imp 4480 89
imp 4481 89
all 4482
imp 4483 89
imp 1043 4484
imp 4485 1115
imp 4486 89
imp 4487 89
all 4488
imp 4489 89
spec 1121 621 4252
spec 4490 142 4491
= 5 628
imp 787 1815
all 4494
all 4495
imp 4496 881
imp 4497 89
imp 4498 89
imp 265 4499
imp 4500 89
imp 4501 89
all 4502
imp 4503 89
imp 4504 89
all 4505
imp 4506 89
imp 4507 89
all 4508
imp 787 2315
all 4510
all 4511
imp 4512 881
imp 4513 89
imp 4514 89
imp 265 4515
imp 4516 89
imp 4517 89
all 4518
imp 4519 89
imp 4520 89
all 4521
imp 4522 89
imp 4523 89
all 4524
imp 4525 89
spec 1126 285 4252
spec 4526 1 4527
= 17 794
imp 3386 89
all 4530
imp 2990 89
all 4532
imp 4533 89
spec 1171 794 4252
spec 4534 1 4535
= 127 827
= 142 1
imp 3932 1268
imp 2923 1268
imp 2869 3951
all 4541
all 4542
imp 4543 3669
imp 4544 89
imp 4545 89
imp 265 4546
imp 4547 89
imp 4548 89
all 4549
imp 4550 89
imp 4551 89
all 4552
imp 4553 89
imp 4554 2940
imp 4555 89
imp 4556 89
all 4557
imp 4558 89
imp 2946 3980
imp 2608 4560
imp 4561 89
imp 4559 4562
imp 4563 89
imp 4564 89
imp 4540 4565
imp 4566 89
imp 4567 89
imp 4539 4568
imp 4569 89
imp 4570 89
all 4571
imp 4572 89
imp 3927 4573
imp 3996 1049
imp 4575 89
imp 4574 4576
imp 4577 89
imp 1273 3653
all 4579
all 4580
imp 4581 3732
imp 4582 89
imp 4583 89
imp 265 4584
imp 4585 89
imp 4586 89
all 4587
imp 4588 89
imp 4589 89
all 4590
imp 4591 89
= 1481 1799
imp 4593 89
imp 1145 4594
imp 4595 89
imp 4596 89
all 4597
imp 4598 89
imp 602 4599
imp 4600 89
imp 1480 4601
imp 4602 89
imp 4603 2613
imp 4592 4604
imp 4578 4605
imp 2624 1507
imp 2803 1507
imp 3572 2651
all 4609
all 4610
imp 4611 3802
imp 4612 89
imp 4613 89
imp 265 4614
imp 4615 89
imp 4616 89
all 4617
imp 4618 89
imp 4619 89
all 4620
imp 4621 89
imp 4622 2840
imp 4623 89
imp 4624 89
all 4625
imp 4626 89
imp 4627 2849
imp 4628 89
imp 4629 89
imp 4608 4630
imp 4631 89
imp 4632 89
imp 4607 4633
imp 4634 89
imp 4635 89
all 4636
imp 4637 89
imp 2619 4638
imp 2718 1268
imp 4640 89
imp 4639 4641
imp 4642 89
imp 3326 3854
imp 4644 89
imp 4645 89
imp 265 4646
imp 4647 89
imp 4648 89
all 4649
imp 4650 89
imp 4651 89
all 4652
imp 4653 89
= 1128 2299
imp 4655 89
imp 532 4656
imp 4657 89
imp 4658 89
all 4659
imp 4660 89
imp 332 4661
imp 4662 89
imp 1163 4663
imp 4664 89
imp 4665 4099
imp 4654 4666
imp 4643 4667
all 4668
= 59 2299
imp 4670 89
all 4671
imp 4672 89
imp 1036 4099
imp 4673 4674
all 4675
imp 4676 89
imp 2695 4677
imp 4678 89
+ 2299 1
= 4680 51
imp 4681 89
all 4682
imp 4683 89
imp 4684 1049
= 2655 0
imp 4686 1049
v n17
* 5 4688
s 4689
+ 4690 1
= 4691 291
imp 4692 89
all 4693
imp 4694 89
+ 296 4689
= 142 4696
imp 4697 89
all 4698
imp 4699 89
imp 4700 89
imp 4695 4701
imp 4702 89
imp 284 4703
imp 1512 4704
all 4705
all 4706
imp 4707 1532
imp 4708 89
imp 4709 89
imp 265 4710
imp 4711 89
imp 4712 89
all 4713
imp 4714 89
imp 4715 89
all 4716
imp 4717 89
= 64 2728
imp 4719 89
imp 4718 4720
imp 4721 89
imp 4722 89
all 4723
imp 4724 89
= 250 2299
imp 4726 89
all 4727
imp 4728 89
imp 4686 89
* 2299 1
= 4731 5
imp 4732 89
all 4733
imp 4734 89
imp 4735 89
imp 4730 4736
imp 4729 4737
imp 4738 89
imp 4725 4739
imp 4740 89
imp 4741 89
imp 4687 4742
imp 4743 89
imp 4744 89
imp 4685 4745
imp 4746 89
imp 4747 89
all 4748
imp 4749 89
imp 4679 4750
imp 4679 89
imp 4752 942
imp 4753 89
imp 4751 4754
imp 4755 89
imp 947 3951
all 4757
all 4758
imp 4759 1349
imp 4760 89
imp 4761 89
imp 265 4762
imp 4763 89
imp 4764 89
all 4765
imp 4766 89
imp 4767 89
all 4768
imp 4769 89
= 1128 2655
imp 4771 89
imp 532 4772
imp 4773 89
imp 4774 89
all 4775
imp 4776 89
imp 332 4777
imp 4778 89
imp 1163 4779
imp 4780 89
imp 4781 4188
imp 4770 4782
imp 4756 4783
all 4784
all 4785
= 3690 1374
imp 4787 89
all 4788
imp 4789 89
imp 4790 89
imp 2612 89
= 2728 0
imp 4793 1049
= 64 2630
imp 4795 89
imp 1543 4796
imp 4797 89
imp 4798 89
all 4799
imp 4800 89
imp 4793 89
imp 4802 1556
imp 1416 4803
imp 4804 89
imp 4801 4805
imp 4806 89
imp 4807 89
imp 4794 4808
imp 4809 89
imp 4810 89
imp 1506 4811
imp 4812 89
imp 4813 89
all 4814
imp 4815 89
imp 1505 4816
imp 4817 1574
imp 4818 89
= 1128 2728
imp 4820 89
imp 532 4821
imp 4822 89
imp 4823 89
all 4824
imp 4825 89
imp 332 4826
imp 4827 89
imp 1163 4828
imp 4829 89
imp 4830 4240
imp 1360 4831
imp 4819 4832
all 4833
all 4834
all 4835
imp 4792 4836
spec 3425 827 4252
spec 4837 628 4838
mp 4791 4839 4252
spec 4786 17 4840
spec 4669 5 4841
spec 4606 1 4842
mp 3364 4843 4252
mp 3375 4844 4252
mp 3386 4845 4252
= 2749 3892
imp 4847 89
all 4848
imp 4849 89
+ 3897 1374
= 17 4851
imp 4852 89
all 4853
imp 4854 89
imp 4855 89
imp 4850 4856
imp 4857 89
imp 4858 89
imp 3889 4859
imp 4860 89
imp 4861 89
imp 265 4862
imp 4863 89
imp 4864 89
all 4865
imp 4866 89
imp 4867 89
all 4868
imp 4869 89
imp 3932 2778
= 3257 0
imp 4872 2778
imp 2727 3951
all 4874
all 4875
imp 4876 4377
imp 4877 89
imp 4878 89
imp 265 4879
imp 4880 89
imp 4881 89
all 4882
imp 4883 89
imp 4884 89
all 4885
imp 4886 89
* 827 2299
= 64 4888
imp 4889 89
imp 4887 4890
imp 4891 89
imp 4892 89
all 4893
imp 4894 89
imp 4872 89
imp 4896 3980
imp 2608 4897
imp 4898 89
imp 4895 4899
imp 4900 89
imp 4901 89
imp 4873 4902
imp 4903 89
imp 4904 89
imp 4871 4905
imp 4906 89
imp 4907 89
all 4908
imp 4909 89
imp 3927 4910
imp 3996 2779
imp 4912 89
imp 4911 4913
imp 4914 89
imp 3572 3653
all 4916
all 4917
= 3759 3577
imp 4919 89
all 4920
imp 4921 89
+ 3582 794
= 17 4923
imp 4924 89
all 4925
imp 4926 89
imp 4927 89
imp 4922 4928
imp 4929 89
imp 4930 89
imp 4918 4931
imp 4932 89
imp 4933 89
imp 265 4934
imp 4935 89
imp 4936 89
all 4937
imp 4938 89
imp 4939 89
all 4940
imp 4941 89
imp 1507 1268
= 328 621
imp 4944 89
all 4945
imp 4946 89
= 7 628
imp 4948 89
all 4949
imp 4950 89
+ 2434 1
= 4952 3257
imp 4953 89
imp 4951 4954
imp 4955 89
imp 4956 89
all 4957
imp 4958 89
imp 4947 4959
imp 4960 89
imp 4943 4961
imp 4962 89
imp 4603 4538
imp 4592 4964
imp 4578 4965
imp 4963 4966
imp 4942 4967
imp 4915 4968
imp 4870 4969
+ 2750 1
= 4971 2658
imp 4972 89
all 4973
imp 4974 89
+ 2663 1799
= 17 4976
imp 4977 89
all 4978
imp 4979 89
imp 4980 89
imp 4975 4981
imp 4982 89
imp 4983 89
imp 4034 4984
imp 4985 89
imp 4986 89
imp 265 4987
imp 4988 89
imp 4989 89
all 4990
imp 4991 89
imp 4992 89
all 4993
imp 4994 89
imp 2624 2719
= 4888 0
imp 4997 2719
imp 3886 2651
all 4999
all 5000
= 769 3892
imp 5002 89
all 5003
imp 5004 89
+ 3897 127
= 17 5006
imp 5007 89
all 5008
imp 5009 89
imp 5010 89
imp 5005 5011
imp 5012 89
imp 5013 89
imp 5001 5014
imp 5015 89
imp 5016 89
imp 265 5017
imp 5018 89
imp 5019 89
all 5020
imp 5021 89
imp 5022 89
all 5023
imp 5024 89
* 1374 2655
= 64 5026
imp 5027 89
imp 5025 5028
imp 5029 89
imp 5030 89
all 5031
imp 5032 89
imp 4997 89
imp 5034 2702
imp 2695 5035
imp 5036 89
imp 5033 5037
imp 5038 89
imp 5039 89
imp 4998 5040
imp 5041 89
imp 5042 89
imp 4996 5043
imp 5044 89
imp 5045 89
all 5046
imp 5047 89
imp 2619 5048
imp 2718 2778
imp 5050 89
imp 5049 5051
imp 5052 89
= 3194 2813
imp 5054 89
all 5055
imp 5056 89
+ 2818 827
= 17 5058
imp 5059 89
all 5060
imp 5061 89
imp 5062 89
imp 5057 5063
imp 5064 89
imp 5065 89
imp 3245 5066
imp 5067 89
imp 5068 89
imp 265 5069
imp 5070 89
imp 5071 89
all 5072
imp 5073 89
imp 5074 89
all 5075
imp 5076 89
imp 2779 1507
= 328 628
imp 5079 89
all 5080
imp 5081 89
= 7 794
imp 5083 89
all 5084
imp 5085 89
* 628 621
+ 5087 1
= 5088 4888
imp 5089 89
imp 5086 5090
imp 5091 89
imp 5092 89
all 5093
imp 5094 89
imp 5082 5095
imp 5096 89
imp 5078 5097
imp 5098 89
imp 4665 4338
imp 4654 5100
imp 4643 5101
imp 5099 5102
imp 5077 5103
imp 5053 5104
imp 4995 5105
all 5106
imp 4116 3951
all 5108
all 5109
+ 3890 1
= 5111 4122
imp 5112 89
all 5113
imp 5114 89
+ 4127 2299
= 17 5116
imp 5117 89
all 5118
imp 5119 89
imp 5120 89
imp 5115 5121
imp 5122 89
imp 5123 89
imp 5110 5124
imp 5125 89
imp 5126 89
imp 265 5127
imp 5128 89
imp 5129 89
all 5130
imp 5131 89
imp 5132 89
all 5133
imp 5134 89
imp 4684 2625
= 5026 0
imp 5137 2625
imp 2634 4704
all 5139
all 5140
imp 5141 2672
imp 5142 89
imp 5143 89
imp 265 5144
imp 5145 89
imp 5146 89
all 5147
imp 5148 89
imp 5149 89
all 5150
imp 5151 89
* 1799 2728
= 64 5153
imp 5154 89
imp 5152 5155
imp 5156 89
imp 5157 89
all 5158
imp 5159 89
imp 5137 89
imp 5161 4736
imp 4729 5162
imp 5163 89
imp 5160 5164
imp 5165 89
imp 5166 89
imp 5138 5167
imp 5168 89
imp 5169 89
imp 5136 5170
imp 5171 89
imp 5172 89
all 5173
imp 5174 89
imp 4679 5175
imp 4752 2719
imp 5177 89
imp 5176 5178
imp 5179 89
imp 4876 2766
imp 5181 89
imp 5182 89
imp 265 5183
imp 5184 89
imp 5185 89
all 5186
imp 5187 89
imp 5188 89
all 5189
imp 5190 89
= 2790 5026
imp 5192 89
imp 2788 5193
imp 5194 89
imp 5195 89
all 5196
imp 5197 89
imp 2784 5198
imp 5199 89
imp 2780 5200
imp 5201 89
= 621 1
imp 4781 5203
imp 4770 5204
imp 4756 5205
imp 5202 5206
imp 5191 5207
imp 5180 5208
imp 5135 5209
all 5210
all 5211
= 184 4688
imp 5213 89
all 5214
imp 5215 89
imp 5216 2651
all 5217
all 5218
+ 2656 1
s 2630
* 5221 5
s 5222
= 5220 5223
imp 5224 89
all 5225
imp 5226 89
* 1 5223
+ 5228 2655
= 17 5229
imp 5230 89
all 5231
imp 5232 89
imp 5233 89
imp 5227 5234
imp 5235 89
imp 5236 89
imp 5219 5237
imp 5238 89
imp 5239 89
imp 265 5240
imp 5241 89
imp 5242 89
all 5243
imp 5244 89
imp 5245 89
all 5246
imp 5247 89
= 59 2655
imp 5249 89
all 5250
imp 5251 89
imp 1036 4188
imp 5252 5253
all 5254
imp 5255 89
imp 4729 5256
imp 5257 89
+ 2655 1
= 5259 51
imp 5260 89
all 5261
imp 5262 89
imp 5263 3322
= 5153 0
imp 5265 3322
v n18
* 5 5267
s 5268
+ 5269 1
= 5270 291
imp 5271 89
all 5272
imp 5273 89
+ 296 5268
= 142 5275
imp 5276 89
all 5277
imp 5278 89
imp 5279 89
imp 5274 5280
imp 5281 89
imp 284 5282
imp 4116 5283
all 5284
all 5285
= 769 4122
imp 5287 89
all 5288
imp 5289 89
+ 4127 127
= 17 5291
imp 5292 89
all 5293
imp 5294 89
imp 5295 89
imp 5290 5296
imp 5297 89
imp 5298 89
imp 5286 5299
imp 5300 89
imp 5301 89
imp 265 5302
imp 5303 89
imp 5304 89
all 5305
imp 5306 89
imp 5307 89
all 5308
imp 5309 89
* 2299 2630
= 64 5311
imp 5312 89
imp 5310 5313
imp 5314 89
imp 5315 89
all 5316
imp 5317 89
= 250 2655
imp 5319 89
all 5320
imp 5321 89
imp 5265 89
* 2655 1
= 5324 5
imp 5325 89
all 5326
imp 5327 89
imp 5328 89
imp 5323 5329
imp 5322 5330
imp 5331 89
imp 5318 5332
imp 5333 89
imp 5334 89
imp 5266 5335
imp 5336 89
imp 5337 89
imp 5264 5338
imp 5339 89
imp 5340 89
all 5341
imp 5342 89
imp 5258 5343
imp 5258 89
imp 5345 2625
imp 5346 89
imp 5344 5347
imp 5348 89
= 4971 3892
imp 5350 89
all 5351
imp 5352 89
+ 3897 1799
= 17 5354
imp 5355 89
all 5356
imp 5357 89
imp 5358 89
imp 5353 5359
imp 5360 89
imp 5361 89
imp 5001 5362
imp 5363 89
imp 5364 89
imp 265 5365
imp 5366 89
imp 5367 89
all 5368
imp 5369 89
imp 5370 89
all 5371
imp 5372 89
imp 2719 1049
= 328 827
imp 5375 89
all 5376
imp 5377 89
= 7 1374
imp 5379 89
all 5380
imp 5381 89
* 827 142
+ 5383 1
= 5384 5153
imp 5385 89
imp 5382 5386
imp 5387 89
imp 5388 89
all 5389
imp 5390 89
imp 5378 5391
imp 5392 89
imp 5374 5393
imp 5394 89
imp 5263 1049
imp 1512 5283
all 5397
all 5398
imp 5399 1532
imp 5400 89
imp 5401 89
imp 265 5402
imp 5403 89
imp 5404 89
all 5405
imp 5406 89
imp 5407 89
all 5408
imp 5409 89
imp 5410 4796
imp 5411 89
imp 5412 89
all 5413
imp 5414 89
imp 4802 5329
imp 5322 5416
imp 5417 89
imp 5415 5418
imp 5419 89
imp 5420 89
imp 4794 5421
imp 5422 89
imp 5423 89
imp 5396 5424
imp 5425 89
imp 5426 89
all 5427
imp 5428 89
imp 5258 5429
imp 5345 942
imp 5431 89
imp 5430 5432
imp 5433 89
imp 947 2651
all 5435
all 5436
imp 5437 1349
imp 5438 89
imp 5439 89
imp 265 5440
imp 5441 89
imp 5442 89
all 5443
imp 5444 89
imp 5445 89
all 5446
imp 5447 89
imp 4830 3387
imp 5448 5449
imp 5434 5450
imp 5395 5451
imp 5373 5452
imp 5349 5453
imp 5248 5454
all 5455
all 5456
all 5457
= 184 5267
imp 5459 89
all 5460
imp 5461 89
imp 5462 4704
all 5463
all 5464
+ 4120 1
s 2635
* 5467 5
s 5468
= 5466 5469
imp 5470 89
all 5471
imp 5472 89
* 1 5469
+ 5474 2728
= 17 5475
imp 5476 89
all 5477
imp 5478 89
imp 5479 89
imp 5473 5480
imp 5481 89
imp 5482 89
imp 5465 5483
imp 5484 89
imp 5485 89
imp 265 5486
imp 5487 89
imp 5488 89
all 5489
imp 5490 89
imp 5491 89
all 5492
imp 5493 89
= 59 2728
imp 5495 89
all 5496
imp 5497 89
imp 1036 4240
imp 5498 5499
all 5500
imp 5501 89
imp 5322 5502
imp 5503 89
+ 2728 1
= 5505 51
imp 5506 89
all 5507
imp 5508 89
imp 5509 2923
= 5311 0
imp 5511 2923
v n19
* 5 5513
s 5514
+ 5515 1
= 5516 291
imp 5517 89
all 5518
imp 5519 89
+ 296 5514
= 142 5521
imp 5522 89
all 5523
imp 5524 89
imp 5525 89
imp 5520 5526
imp 5527 89
imp 284 5528
imp 5216 5529
all 5530
all 5531
= 769 5223
imp 5533 89
all 5534
imp 5535 89
+ 5228 127
= 17 5537
imp 5538 89
all 5539
imp 5540 89
imp 5541 89
imp 5536 5542
imp 5543 89
imp 5544 89
imp 5532 5545
imp 5546 89
imp 5547 89
imp 265 5548
imp 5549 89
imp 5550 89
all 5551
imp 5552 89
imp 5553 89
all 5554
imp 5555 89
* 2655 2635
= 64 5557
imp 5558 89
imp 5556 5559
imp 5560 89
imp 5561 89
all 5562
imp 5563 89
= 250 2728
imp 5565 89
all 5566
imp 5567 89
imp 5511 89
* 2728 1
= 5570 5
imp 5571 89
all 5572
imp 5573 89
imp 5574 89
imp 5569 5575
imp 5568 5576
imp 5577 89
imp 5564 5578
imp 5579 89
imp 5580 89
imp 5512 5581
imp 5582 89
imp 5583 89
imp 5510 5584
imp 5585 89
imp 5586 89
all 5587
imp 5588 89
imp 5504 5589
imp 5504 89
imp 5591 3322
imp 5592 89
imp 5590 5593
imp 5594 89
= 2873 2658
imp 5596 89
all 5597
imp 5598 89
+ 2663 628
= 17 5600
imp 5601 89
all 5602
imp 5603 89
imp 5604 89
imp 5599 5605
imp 5606 89
imp 5607 89
imp 5141 5608
imp 5609 89
imp 5610 89
imp 265 5611
imp 5612 89
imp 5613 89
all 5614
imp 5615 89
imp 5616 89
all 5617
imp 5618 89
= 2910 5311
imp 5620 89
imp 2909 5621
imp 5622 89
imp 5623 89
all 5624
imp 5625 89
imp 2905 5626
imp 5627 89
imp 1798 5628
imp 5629 89
imp 5509 1049
= 2630 0
imp 5632 1049
imp 1512 5529
all 5634
all 5635
imp 5636 1532
imp 5637 89
imp 5638 89
imp 265 5639
imp 5640 89
imp 5641 89
all 5642
imp 5643 89
imp 5644 89
all 5645
imp 5646 89
= 64 2635
imp 5648 89
imp 5647 5649
imp 5650 89
imp 5651 89
all 5652
imp 5653 89
imp 5632 89
imp 5655 5575
imp 5568 5656
imp 5657 89
imp 5654 5658
imp 5659 89
imp 5660 89
imp 5633 5661
imp 5662 89
imp 5663 89
imp 5631 5664
imp 5665 89
imp 5666 89
all 5667
imp 5668 89
imp 5504 5669
imp 5591 942
imp 5671 89
imp 5670 5672
imp 5673 89
imp 947 4704
all 5675
all 5676
imp 5677 1349
imp 5678 89
imp 5679 89
imp 265 5680
imp 5681 89
imp 5682 89
all 5683
imp 5684 89
imp 5685 89
all 5686
imp 5687 89
= 1128 2630
imp 5689 89
imp 532 5690
imp 5691 89
imp 5692 89
all 5693
imp 5694 89
imp 332 5695
imp 5696 89
imp 1163 5697
imp 5698 89
imp 5699 3387
imp 5688 5700
imp 5674 5701
imp 5630 5702
imp 5619 5703
imp 5595 5704
imp 5494 5705
all 5706
all 5707
all 5708
all 5709
= 184 5513
imp 5711 89
all 5712
imp 5713 89
imp 5714 5283
all 5715
all 5716
+ 5221 1
s 4688
* 5719 5
s 5720
= 5718 5721
imp 5722 89
all 5723
imp 5724 89
* 1 5721
+ 5726 2630
= 17 5727
imp 5728 89
all 5729
imp 5730 89
imp 5731 89
imp 5725 5732
imp 5733 89
imp 5734 89
imp 5717 5735
imp 5736 89
imp 5737 89
imp 265 5738
imp 5739 89
imp 5740 89
all 5741
imp 5742 89
imp 5743 89
all 5744
imp 5745 89
= 59 2630
imp 5747 89
all 5748
imp 5749 89
= 1 2728
imp 1036 5751
imp 5750 5752
all 5753
imp 5754 89
imp 5568 5755
imp 5756 89
+ 2630 1
= 5758 51
imp 5759 89
all 5760
imp 5761 89
imp 5762 2779
= 5557 0
imp 5764 2779
v n20
* 5 5766
s 5767
+ 5768 1
= 5769 291
imp 5770 89
all 5771
imp 5772 89
+ 296 5767
= 142 5774
imp 5775 89
all 5776
imp 5777 89
imp 5778 89
imp 5773 5779
imp 5780 89
imp 284 5781
imp 2808 5782
all 5783
all 5784
imp 5785 2827
imp 5786 89
imp 5787 89
imp 265 5788
imp 5789 89
imp 5790 89
all 5791
imp 5792 89
imp 5793 89
all 5794
imp 5795 89
* 2728 4688
= 64 5797
imp 5798 89
imp 5796 5799
imp 5800 89
imp 5801 89
all 5802
imp 5803 89
= 250 2630
imp 5805 89
all 5806
imp 5807 89
imp 5764 89
* 2630 1
= 5810 5
imp 5811 89
all 5812
imp 5813 89
imp 5814 89
imp 5809 5815
imp 5808 5816
imp 5817 89
imp 5804 5818
imp 5819 89
imp 5820 89
imp 5765 5821
imp 5822 89
imp 5823 89
imp 5763 5824
imp 5825 89
imp 5826 89
all 5827
imp 5828 89
imp 5757 5829
imp 5757 89
imp 5831 1507
imp 5832 89
imp 5830 5833
imp 5834 89
imp 2869 5283
all 5836
all 5837
imp 5838 2890
imp 5839 89
imp 5840 89
imp 265 5841
imp 5842 89
imp 5843 89
all 5844
imp 5845 89
imp 5846 89
all 5847
imp 5848 89
= 2910 5557
imp 5850 89
imp 2909 5851
imp 5852 89
imp 5853 89
all 5854
imp 5855 89
imp 2905 5856
imp 5857 89
imp 1798 5858
imp 5859 89
imp 5762 1049
= 2635 0
imp 5862 1049
imp 1512 5782
all 5864
all 5865
imp 5866 1532
imp 5867 89
imp 5868 89
imp 265 5869
imp 5870 89
imp 5871 89
all 5872
imp 5873 89
imp 5874 89
all 5875
imp 5876 89
= 64 4688
imp 5878 89
imp 5877 5879
imp 5880 89
imp 5881 89
all 5882
imp 5883 89
imp 5862 89
imp 5885 5815
imp 5808 5886
imp 5887 89
imp 5884 5888
imp 5889 89
imp 5890 89
imp 5863 5891
imp 5892 89
imp 5893 89
imp 5861 5894
imp 5895 89
imp 5896 89
all 5897
imp 5898 89
imp 5757 5899
imp 5831 942
imp 5901 89
imp 5900 5902
imp 5903 89
imp 947 5283
all 5905
all 5906
imp 5907 1349
imp 5908 89
imp 5909 89
imp 265 5910
imp 5911 89
imp 5912 89
all 5913
imp 5914 89
imp 5915 89
all 5916
imp 5917 89
= 1128 2635
imp 5919 89
imp 532 5920
imp 5921 89
imp 5922 89
all 5923
imp 5924 89
imp 332 5925
imp 5926 89
imp 1163 5927
imp 5928 89
imp 5929 3387
imp 5918 5930
imp 5904 5931
imp 5860 5932
imp 5849 5933
imp 5835 5934
imp 5746 5935
all 5936
all 5937
all 5938
all 5939
all 5940
= 184 5766
imp 5942 89
all 5943
imp 5944 89
imp 5945 5529
all 5946
all 5947
s 5267
* 5949 5
s 5950
= 3194 5951
imp 5952 89
all 5953
imp 5954 89
* 1 5951
+ 5956 827
= 17 5957
imp 5958 89
all 5959
imp 5960 89
imp 5961 89
imp 5955 5962
imp 5963 89
imp 5964 89
imp 5948 5965
imp 5966 89
imp 5967 89
imp 265 5968
imp 5969 89
imp 5970 89
all 5971
imp 5972 89
imp 5973 89
all 5974
imp 5975 89
= 59 2635
imp 5977 89
all 5978
imp 5979 89
= 1 2630
imp 1036 5981
imp 5980 5982
all 5983
imp 5984 89
imp 5808 5985
imp 5986 89
+ 2635 1
= 5988 51
imp 5989 89
all 5990
imp 5991 89
imp 5992 2779
* 628 4688
= 5994 0
imp 5995 2779
v n21
* 5 5997
s 5998
+ 5999 1
= 6000 291
imp 6001 89
all 6002
imp 6003 89
+ 296 5998
= 142 6005
imp 6006 89
all 6007
imp 6008 89
imp 6009 89
imp 6004 6010
imp 6011 89
imp 284 6012
imp 2808 6013
all 6014
all 6015
imp 6016 2827
imp 6017 89
imp 6018 89
imp 265 6019
imp 6020 89
imp 6021 89
all 6022
imp 6023 89
imp 6024 89
all 6025
imp 6026 89
* 794 5267
= 64 6028
imp 6029 89
imp 6027 6030
imp 6031 89
imp 6032 89
all 6033
imp 6034 89
= 250 2635
imp 6036 89
all 6037
imp 6038 89
imp 5995 89
* 2635 1
= 6041 5
imp 6042 89
all 6043
imp 6044 89
imp 6045 89
imp 6040 6046
imp 6039 6047
imp 6048 89
imp 6035 6049
imp 6050 89
imp 6051 89
imp 5996 6052
imp 6053 89
imp 6054 89
imp 5993 6055
imp 6056 89
imp 6057 89
all 6058
imp 6059 89
imp 5987 6060
imp 5987 89
imp 6062 1507
imp 6063 89
imp 6061 6064
imp 6065 89
imp 2869 5529
all 6067
all 6068
imp 6069 2890
imp 6070 89
imp 6071 89
imp 265 6072
imp 6073 89
imp 6074 89
all 6075
imp 6076 89
imp 6077 89
all 6078
imp 6079 89
= 2910 5994
imp 6081 89
imp 2909 6082
imp 6083 89
imp 6084 89
all 6085
imp 6086 89
imp 2905 6087
imp 6088 89
imp 1798 6089
imp 6090 89
imp 5992 1049
= 4688 0
imp 6093 1049
imp 1512 6013
all 6095
all 6096
imp 6097 1532
imp 6098 89
imp 6099 89
imp 265 6100
imp 6101 89
imp 6102 89
all 6103
imp 6104 89
imp 6105 89
all 6106
imp 6107 89
= 64 5267
imp 6109 89
imp 6108 6110
imp 6111 89
imp 6112 89
all 6113
imp 6114 89
imp 6093 89
imp 6116 6046
imp 6039 6117
imp 6118 89
imp 6115 6119
imp 6120 89
imp 6121 89
imp 6094 6122
imp 6123 89
imp 6124 89
imp 6092 6125
imp 6126 89
imp 6127 89
all 6128
imp 6129 89
imp 5987 6130
imp 6062 942
imp 6132 89
imp 6131 6133
imp 6134 89
imp 947 5529
all 6136
all 6137
imp 6138 1349
imp 6139 89
imp 6140 89
imp 265 6141
imp 6142 89
imp 6143 89
all 6144
imp 6145 89
imp 6146 89
all 6147
imp 6148 89
= 1128 4688
imp 6150 89
imp 532 6151
imp 6152 89
imp 6153 89
all 6154
imp 6155 89
imp 332 6156
imp 6157 89
imp 1163 6158
imp 6159 89
imp 6160 3387
imp 6149 6161
imp 6135 6162
imp 6091 6163
imp 6080 6164
imp 6066 6165
imp 5976 6166
all 6167
all 6168
all 6169
all 6170
all 6171
all 6172
= 184 5997
imp 6174 89
all 6175
imp 6176 89
imp 6177 2315
all 6178
all 6179
s 5513
* 6181 5
s 6182
= 3194 6183
imp 6184 89
all 6185
imp 6186 89
* 1 6183
+ 6188 827
= 17 6189
imp 6190 89
all 6191
imp 6192 89
imp 6193 89
imp 6187 6194
imp 6195 89
imp 6196 89
imp 6180 6197
imp 6198 89
imp 6199 89
imp 265 6200
imp 6201 89
imp 6202 89
all 6203
imp 6204 89
imp 6205 89
all 6206
imp 6207 89
* 628 5267
= 6209 0
imp 6210 2779
* 794 5513
= 64 6212
imp 6213 89
imp 3256 6214
imp 6215 89
imp 6216 89
all 6217
imp 6218 89
imp 6210 89
imp 6220 3275
imp 3268 6221
imp 6222 89
imp 6219 6223
imp 6224 89
imp 6225 89
imp 6211 6226
imp 6227 89
imp 6228 89
imp 3239 6229
imp 6230 89
imp 6231 89
all 6232
imp 6233 89
imp 3233 6234
imp 6235 3293
imp 6236 89
= 2910 6209
imp 6238 89
imp 2909 6239
imp 6240 89
imp 6241 89
all 6242
imp 6243 89
imp 2905 6244
imp 6245 89
imp 1798 6246
imp 6247 89
= 5267 0
imp 6249 1049
= 64 5513
imp 6251 89
imp 3337 6252
imp 6253 89
imp 6254 89
all 6255
imp 6256 89
imp 6249 89
imp 6258 3275
imp 3268 6259
imp 6260 89
imp 6257 6261
imp 6262 89
imp 6263 89
imp 6250 6264
imp 6265 89
imp 6266 89
imp 3321 6267
imp 6268 89
imp 6269 89
all 6270
imp 6271 89
imp 3233 6272
imp 6273 3362
imp 6274 89
= 1128 5267
imp 6276 89
imp 532 6277
imp 6278 89
imp 6279 89
all 6280
imp 6281 89
imp 332 6282
imp 6283 89
imp 1163 6284
imp 6285 89
imp 6286 3387
imp 3375 6287
imp 6275 6288
imp 6248 6289
imp 3309 6290
imp 6237 6291
imp 6208 6292
all 6293
all 6294
all 6295
all 6296
all 6297
all 6298
all 6299
imp 3189 6300
* 628 5513
= 6302 0
imp 6303 2779
* 794 5766
= 64 6305
imp 6306 89
imp 3256 6307
imp 6308 89
imp 6309 89
all 6310
imp 6311 89
imp 6303 89
imp 6313 3275
imp 3268 6314
imp 6315 89
imp 6312 6316
imp 6317 89
imp 6318 89
imp 6304 6319
imp 6320 89
imp 6321 89
imp 3239 6322
imp 6323 89
imp 6324 89
all 6325
imp 6326 89
imp 3233 6327
imp 6328 3293
imp 6329 89
= 2910 6302
imp 6331 89
imp 2909 6332
imp 6333 89
imp 6334 89
all 6335
imp 6336 89
imp 2905 6337
imp 6338 89
imp 1798 6339
imp 6340 89
= 5513 0
imp 6342 1049
= 64 5766
imp 6344 89
imp 3337 6345
imp 6346 89
imp 6347 89
all 6348
imp 6349 89
imp 6342 89
imp 6351 3275
imp 3268 6352
imp 6353 89
imp 6350 6354
imp 6355 89
imp 6356 89
imp 6343 6357
imp 6358 89
imp 6359 89
imp 3321 6360
imp 6361 89
imp 6362 89
all 6363
imp 6364 89
imp 3233 6365
imp 6366 3362
imp 6367 89
= 1128 5513
imp 6369 89
imp 532 6370
imp 6371 89
imp 6372 89
all 6373
imp 6374 89
imp 332 6375
imp 6376 89
imp 1163 6377
imp 6378 89
imp 6379 3387
imp 3375 6380
imp 6368 6381
imp 6341 6382
imp 3309 6383
imp 6330 6384
imp 3218 6385
all 6386
all 6387
all 6388
all 6389
all 6390
all 6391
all 6392
imp 3189 6393
all 6394
spec 3404 827 4252
spec 6395 794 6396
spec 6301 628 6397
mp 3233 6398 4252
spec 6173 621 6399
spec 5941 285 6400
spec 5710 142 6401
spec 5458 127 6402
spec 5212 17 6403
spec 5107 5 6404
spec 4970 1 6405
mp 3218 6406 4252
mp 3295 6407 4252
mp 3309 6408 4252
mp 3320 6409 4252
mp 3364 6410 4252
mp 3375 6411 4252
mp 3386 6412 4252
subst 4538 1 827 4846 6413
mp 4537 4252 6414
intro 6415
gen 6416
mp 4531 4536 6417
intro 6418
dne 6419
mp 4529 4252 6420
intro 6421
gen 6422
mp 4509 4528 6423
intro 6424
dne 6425
mp 4493 4252 6426
intro 6427
gen 6428
mp 4461 4492 6429
intro 6430
dne 6431
intro 6432
intro 6433
intro 6434
intro 6435
gen 6436
gen 6437
gen 6438
gen 6439
intro 6440
intro 6441
gen 6442
gen 6443
gen 6444
mp 3528 4433 6445
intro 6446
= 251 1
imp 1796 1268
imp 2779 1268
imp 2869 1815
all 6451
all 6452
imp 6453 3669
imp 6454 89
imp 6455 89
imp 265 6456
imp 6457 89
imp 6458 89
all 6459
imp 6460 89
imp 6461 89
all 6462
imp 6463 89
= 64 628
imp 6465 89
imp 6464 6466
imp 6467 89
imp 6468 89
all 6469
imp 6470 89
imp 2779 89
imp 6472 1883
imp 1840 6473
imp 6474 89
imp 6471 6475
imp 6476 89
imp 6477 89
imp 6450 6478
imp 6479 89
imp 6480 89
imp 6449 6481
imp 6482 89
imp 6483 89
all 6484
imp 6485 89
imp 3461 6486
imp 3489 1049
imp 6488 89
imp 6487 6489
imp 6490 89
imp 1276 3732
imp 6492 89
imp 6493 89
imp 265 6494
imp 6495 89
imp 6496 89
all 6497
imp 6498 89
imp 6499 89
all 6500
imp 6501 89
= 1481 621
imp 6503 89
imp 1145 6504
imp 6505 89
imp 6506 89
all 6507
imp 6508 89
imp 602 6509
imp 6510 89
imp 1480 6511
imp 6512 89
= 70 285
imp 6513 6514
imp 6502 6515
imp 6491 6516
imp 2297 1507
imp 2778 1507
imp 3572 2315
all 6520
all 6521
imp 6522 3802
imp 6523 89
imp 6524 89
imp 265 6525
imp 6526 89
imp 6527 89
all 6528
imp 6529 89
imp 6530 89
all 6531
imp 6532 89
= 64 794
imp 6534 89
imp 6533 6535
imp 6536 89
imp 6537 89
all 6538
imp 6539 89
imp 2778 89
imp 6541 2378
imp 2281 6542
imp 6543 89
imp 6540 6544
imp 6545 89
imp 6546 89
imp 6519 6547
imp 6548 89
imp 6549 89
imp 6518 6550
imp 6551 89
imp 6552 89
all 6553
imp 6554 89
imp 2568 6555
imp 2570 1268
imp 6557 89
imp 6556 6558
imp 6559 89
imp 1515 3854
imp 6561 89
imp 6562 89
imp 265 6563
imp 6564 89
imp 6565 89
all 6566
imp 6567 89
imp 6568 89
all 6569
imp 6570 89
= 1128 628
imp 6572 89
imp 532 6573
imp 6574 89
imp 6575 89
all 6576
imp 6577 89
imp 332 6578
imp 6579 89
imp 1163 6580
imp 6581 89
imp 6582 2180
imp 6571 6583
imp 6560 6584
all 6585
imp 3634 1049
imp 1512 3653
all 6588
all 6589
imp 6590 1532
imp 6591 89
imp 6592 89
imp 265 6593
imp 6594 89
imp 6595 89
all 6596
imp 6597 89
imp 6598 89
all 6599
imp 6600 89
imp 6601 4436
imp 6602 89
imp 6603 89
all 6604
imp 6605 89
imp 4442 3695
imp 3222 6607
imp 6608 89
imp 6606 6609
imp 6610 89
imp 6611 89
imp 5374 6612
imp 6613 89
imp 6614 89
imp 6587 6615
imp 6616 89
imp 6617 89
all 6618
imp 6619 89
imp 2292 6620
imp 3711 942
imp 6622 89
imp 6621 6623
imp 6624 89
imp 1862 1349
imp 6626 89
imp 6627 89
imp 265 6628
imp 6629 89
imp 6630 89
all 6631
imp 6632 89
imp 6633 89
all 6634
imp 6635 89
= 1128 794
imp 6637 89
imp 532 6638
imp 6639 89
imp 6640 89
all 6641
imp 6642 89
imp 332 6643
imp 6644 89
imp 1163 6645
imp 6646 89
imp 6647 2558
imp 6636 6648
imp 6625 6649
all 6650
all 6651
imp 2625 1049
imp 1543 4464
imp 6654 89
imp 6655 89
all 6656
imp 6657 89
imp 4470 1556
imp 1416 6659
imp 6660 89
imp 6658 6661
imp 6662 89
imp 6663 89
imp 6653 6664
imp 6665 89
imp 6666 89
imp 1506 6667
imp 6668 89
imp 6669 89
all 6670
imp 6671 89
imp 1505 6672
imp 6673 1574
imp 6674 89
= 1128 827
imp 6676 89
imp 532 6677
imp 6678 89
imp 6679 89
all 6680
imp 6681 89
imp 332 6682
imp 6683 89
imp 1163 6684
imp 6685 89
imp 6686 2282
imp 1360 6687
imp 6675 6688
all 6689
all 6690
all 6691
spec 1594 142 4252
spec 6692 127 6693
spec 6652 17 6694
spec 6586 5 6695
spec 6517 1 6696
mp 1576 6697 4252
mp 1360 6698 4252
mp 1587 6699 4252
= 251 64
imp 269 1066
all 6702
all 6703
= 323 252
imp 6705 89
all 6706
imp 6707 89
+ 257 142
= 17 6709
imp 6710 89
all 6711
imp 6712 89
imp 6713 89
imp 6708 6714
imp 6715 89
imp 6716 89
imp 6704 6717
imp 6718 89
imp 6719 89
imp 265 6720
imp 6721 89
imp 6722 89
all 6723
imp 6724 89
imp 6725 89
all 6726
imp 6727 89
imp 269 963
all 6729
all 6730
imp 6731 1204
imp 6732 89
imp 6733 89
imp 265 6734
imp 6735 89
imp 6736 89
all 6737
imp 6738 89
imp 6739 89
all 6740
imp 6741 89
imp 6742 1035
spec 1217 127 4252
spec 6743 5 6744
imp 620 963
all 6746
all 6747
* 412 5
s 6749
= 3719 6750
imp 6751 89
all 6752
imp 6753 89
* 1 6750
+ 6755 285
= 17 6756
imp 6757 89
all 6758
imp 6759 89
imp 6760 89
imp 6754 6761
imp 6762 89
imp 6763 89
imp 6748 6764
imp 6765 89
imp 6766 89
imp 265 6767
imp 6768 89
imp 6769 89
all 6770
imp 6771 89
imp 6772 89
all 6773
imp 6774 89
imp 2779 940
imp 1873 6466
imp 6777 89
imp 6778 89
all 6779
imp 6780 89
imp 6781 6475
imp 6782 89
imp 6783 89
imp 6776 6784
imp 6785 89
imp 6786 89
imp 1858 6787
imp 6788 89
imp 6789 89
all 6790
imp 6791 89
imp 3461 6792
imp 3489 206
imp 6794 89
imp 6793 6795
imp 6796 89
imp 6797 206
= 1006 285
imp 6799 89
all 6800
imp 6801 89
imp 6802 89
imp 2183 89
imp 2778 940
imp 1080 6535
imp 6806 89
imp 6807 89
all 6808
imp 6809 89
imp 6541 1097
imp 1091 6811
imp 6812 89
imp 6810 6813
imp 6814 89
imp 6815 89
imp 6805 6816
imp 6817 89
imp 6818 89
imp 1048 6819
imp 6820 89
imp 6821 89
all 6822
imp 6823 89
imp 1043 6824
imp 6825 1115
imp 6826 89
imp 6827 206
all 6828
imp 6804 6829
spec 3416 142 4252
spec 6830 127 6831
mp 6803 6832 4252
spec 6798 17 6833
mp 1576 6834 4252
subst 6775 17 0 6835 4252
mp 6728 6745 6836
refl 5
law 6838
subst 1037 5 51 6837 6839
refl 55
law 6841
subst 6701 51 5 6840 6842
subst 6448 59 142 6700 6843
= 1 251
spec 56 1 4252
subst 6845 55 1 6846 6842
subst 119 55 142 6844 6847
intro 6848
intro 6849
intro 6850
gen 6851
gen 6852
gen 6853
intro 6854
gen 6855
gen 6856
mp 3426 6447 6857
intro 6858
mp 1114 4252 4252
intro 6860
intro 6861
mp 1116 4252 6862
intro 6863
dne 6864
mp 1113 6865 4252
mp 206 4252 6866
intro 6867
imp 993 1305
imp 6869 89
imp 6870 89
all 6871
imp 6872 89
imp 6873 1314
imp 6874 89
imp 6875 89
imp 1859 6876
imp 6877 89
imp 6878 89
imp 941 6879
imp 6880 89
imp 6881 89
all 6882
imp 6883 89
imp 6884 206
= 70 127
imp 6886 89
all 6887
imp 6888 89
imp 6889 89
imp 3077 206
all 6891
imp 1097 6892
spec 3410 5 4252
spec 6893 17 6894
mp 6890 6895 4252
spec 6885 1 6896
mp 1112 4252 4252
intro 6898
intro 6899
mp 1116 4252 6900
intro 6901
dne 6902
mp 1043 6903 4252
mp 1111 6897 6904
mp 206 4252 6905
intro 6906
mp 1113 6868 6907
intro 6908
dne 6909
intro 6910
gen 6911
intro 6912
gen 6913
gen 6914
mp 3417 6859 6915
intro 6916
imp 939 1762
imp 942 1762
= 1243 127
imp 6920 89
imp 6742 6921
imp 6922 89
imp 6923 89
all 6924
imp 6925 89
imp 2069 89
imp 1005 6927
imp 1004 6928
imp 6929 89
imp 6926 6930
imp 6931 89
imp 6932 89
imp 6919 6933
imp 6934 89
imp 6935 89
imp 6918 6936
imp 6937 89
imp 1371 1762
imp 1049 1762
imp 269 1390
all 6941
all 6942
imp 6943 1204
imp 6944 89
imp 6945 89
imp 265 6946
imp 6947 89
imp 6948 89
all 6949
imp 6950 89
imp 6951 89
all 6952
imp 6953 89
imp 6954 1082
imp 6955 89
imp 6956 89
all 6957
imp 6958 89
imp 1092 1556
imp 1416 6960
imp 6961 89
imp 6959 6962
imp 6963 89
imp 6964 89
imp 6940 6965
imp 6966 89
imp 6967 89
imp 6939 6968
imp 6969 89
imp 6970 942
imp 1433 6971
imp 2297 1268
imp 3298 3669
imp 6974 89
imp 6975 89
imp 265 6976
imp 6977 89
imp 6978 89
all 6979
imp 6980 89
imp 6981 89
all 6982
imp 6983 89
= 1243 621
imp 6985 89
imp 6984 6986
imp 6987 89
imp 6988 89
all 6989
imp 6990 89
= 2337 127
imp 6992 89
all 6993
imp 6994 89
imp 6995 89
imp 1551 6996
imp 2281 6997
imp 6998 89
imp 6991 6999
imp 7000 89
imp 7001 89
imp 4943 7002
imp 7003 89
imp 7004 89
imp 6973 7005
imp 7006 89
imp 1507 940
imp 2528 1545
imp 7009 89
imp 7010 89
all 7011
imp 7012 89
imp 7013 2502
imp 7014 89
imp 7015 89
imp 7008 7016
imp 7017 89
imp 7018 89
imp 2514 7019
imp 7020 89
= 142 5
imp 7021 7022
imp 7007 7023
all 7024
all 7025
imp 2779 1049
= 1243 628
imp 7028 89
imp 6601 7029
imp 7030 89
imp 7031 89
all 7032
imp 7033 89
= 3690 127
imp 7035 89
all 7036
imp 7037 89
imp 7038 89
imp 6472 7039
imp 3222 7040
imp 7041 89
imp 7034 7042
imp 7043 89
imp 7044 89
imp 7027 7045
imp 7046 89
imp 7047 89
imp 6587 7048
imp 7049 89
imp 3634 940
imp 4402 6466
imp 7052 89
imp 7053 89
all 7054
imp 7055 89
imp 6472 3695
imp 3222 7057
imp 7058 89
imp 7056 7059
imp 7060 89
imp 7061 89
imp 6776 7062
imp 7063 89
imp 7064 89
imp 7051 7065
imp 7066 89
imp 7067 1467
imp 7050 7068
all 7069
all 7070
all 7071
imp 3337 1831
imp 7073 89
imp 7074 89
all 7075
imp 7076 89
= 3270 127
imp 7078 89
all 7079
imp 7080 89
imp 7081 89
imp 1311 7082
imp 3268 7083
imp 7084 89
imp 7077 7085
imp 7086 89
imp 7087 89
imp 1798 7088
imp 7089 89
imp 7090 89
imp 3321 7091
imp 7092 89
imp 3238 940
imp 2968 982
imp 7095 89
imp 7096 89
imp 265 7097
imp 7098 89
imp 7099 89
all 7100
imp 7101 89
imp 7102 89
all 7103
imp 7104 89
imp 7105 1305
imp 7106 89
imp 7107 89
all 7108
imp 7109 89
imp 1311 3275
imp 3268 7111
imp 7112 89
imp 7110 7113
imp 7114 89
imp 7115 89
imp 1859 7116
imp 7117 89
imp 7118 89
imp 7094 7119
imp 7120 89
imp 7121 1467
imp 7093 7122
all 7123
all 7124
all 7125
all 7126
spec 1901 127 4252
spec 7127 17 7128
spec 7072 5 7129
spec 7026 1 7130
spec 1897 0 7131
spec 6972 17 7132
mp 1022 7133 4252
refl 0
law 7135
intro 7136
mp 6918 4252 7137
mp 6919 4252 7137
imp 6704 309
imp 7140 89
imp 7141 89
imp 265 7142
imp 7143 89
imp 7144 89
all 7145
imp 7146 89
imp 7147 89
all 7148
imp 7149 89
* 51 17
= 7151 17
imp 7152 89
imp 7150 7153
imp 7154 89
spec 6924 51 4252
spec 320 127 4252
mp 7150 4252 7157
spec 56 17 4252
mp 7152 7158 7159
intro 7160
mp 7155 7156 7161
intro 7162
mp 6926 4252 7163
intro 4252
intro 7165
mp 6929 7164 7166
intro 7167
mp 6932 7139 7168
intro 7169
mp 6935 7138 7170
intro 7171
mp 6938 7134 7172
mp 940 4252 7173
intro 7174
gen 7175
mp 1024 4252 7176
intro 7177
dne 7178
intro 7179
gen 7180
intro 7181
gen 7182
gen 7183
mp 3411 6917 7184
intro 7185
imp 3932 940
imp 4759 982
imp 7188 89
imp 7189 89
imp 265 7190
imp 7191 89
imp 7192 89
all 7193
imp 7194 89
imp 7195 89
all 7196
imp 7197 89
imp 7198 4436
imp 7199 89
imp 7200 89
all 7201
imp 7202 89
imp 4442 3980
imp 2608 7204
imp 7205 89
imp 7203 7206
imp 7207 89
imp 7208 89
imp 4434 7209
imp 7210 89
imp 7211 89
imp 7187 7212
imp 7213 89
imp 7214 89
all 7215
imp 7216 89
imp 3927 7217
imp 3996 206
imp 7219 89
imp 7218 7220
imp 7221 89
imp 7222 89
all 7223
spec 4490 628 4491
imp 787 2744
all 7226
all 7227
imp 7228 881
imp 7229 89
imp 7230 89
imp 265 7231
imp 7232 89
imp 7233 89
all 7234
imp 7235 89
imp 7236 89
all 7237
imp 7238 89
imp 7239 89
all 7240
imp 787 3951
all 7242
all 7243
imp 7244 881
imp 7245 89
imp 7246 89
imp 265 7247
imp 7248 89
imp 7249 89
all 7250
imp 7251 89
imp 7252 89
all 7253
imp 7254 89
imp 7255 89
all 7256
imp 7257 89
spec 1126 794 4252
spec 7258 1 7259
= 285 17
= 621 127
= 628 1
* 1 142
= 7264 142
imp 4718 3339
imp 7266 89
imp 7267 89
all 7268
imp 7269 89
imp 3345 4736
imp 4729 7271
imp 7272 89
imp 7270 7273
imp 7274 89
imp 7275 89
imp 3323 7276
imp 7277 89
imp 7278 89
imp 4685 7279
imp 7280 89
imp 7281 89
all 7282
imp 7283 89
imp 4679 7284
imp 7285 4754
imp 7286 89
imp 5263 1268
imp 5838 3669
imp 7289 89
imp 7290 89
imp 265 7291
imp 7292 89
imp 7293 89
all 7294
imp 7295 89
imp 7296 89
all 7297
imp 7298 89
imp 7299 2940
imp 7300 89
imp 7301 89
all 7302
imp 7303 89
imp 2946 5329
imp 5322 7305
imp 7306 89
imp 7304 7307
imp 7308 89
imp 7309 89
imp 4540 7310
imp 7311 89
imp 7312 89
imp 7288 7313
imp 7314 89
imp 7315 89
all 7316
imp 7317 89
imp 5258 7318
imp 5345 1049
imp 7320 89
imp 7319 7321
imp 7322 89
imp 1273 2651
all 7324
all 7325
imp 7326 3732
imp 7327 89
imp 7328 89
imp 265 7329
imp 7330 89
imp 7331 89
all 7332
imp 7333 89
imp 7334 89
all 7335
imp 7336 89
imp 4603 1035
imp 7337 7338
imp 7323 7339
imp 5248 7340
imp 5509 1507
imp 3572 5529
all 7343
all 7344
imp 7345 3802
imp 7346 89
imp 7347 89
imp 265 7348
imp 7349 89
imp 7350 89
all 7351
imp 7352 89
imp 7353 89
all 7354
imp 7355 89
imp 7356 2840
imp 7357 89
imp 7358 89
all 7359
imp 7360 89
imp 2846 5575
imp 5568 7362
imp 7363 89
imp 7361 7364
imp 7365 89
imp 7366 89
imp 4608 7367
imp 7368 89
imp 7369 89
imp 7342 7370
imp 7371 89
imp 7372 89
all 7373
imp 7374 89
imp 5504 7375
imp 5591 1268
imp 7377 89
imp 7376 7378
imp 7379 89
imp 4707 3854
imp 7381 89
imp 7382 89
imp 265 7383
imp 7384 89
imp 7385 89
all 7386
imp 7387 89
imp 7388 89
all 7389
imp 7390 89
imp 4665 1035
imp 7391 7392
imp 7380 7393
imp 5494 7394
all 7395
imp 5877 4720
imp 7397 89
imp 7398 89
all 7399
imp 7400 89
imp 4730 5815
imp 5808 7402
imp 7403 89
imp 7401 7404
imp 7405 89
imp 7406 89
imp 4687 7407
imp 7408 89
imp 7409 89
imp 5861 7410
imp 7411 89
imp 7412 89
all 7413
imp 7414 89
imp 5757 7415
imp 7416 5902
imp 7417 89
imp 4781 1035
imp 5918 7419
imp 7418 7420
imp 5746 7421
all 7422
all 7423
= 3102 5951
imp 7425 89
all 7426
imp 7427 89
+ 5956 621
= 17 7429
imp 7430 89
all 7431
imp 7432 89
imp 7433 89
imp 7428 7434
imp 7435 89
imp 7436 89
imp 5948 7437
imp 7438 89
imp 7439 89
imp 265 7440
imp 7441 89
imp 7442 89
all 7443
imp 7444 89
imp 7445 89
all 7446
imp 7447 89
imp 6108 1305
imp 7449 89
imp 7450 89
all 7451
imp 7452 89
imp 1311 6046
imp 6039 7454
imp 7455 89
imp 7453 7456
imp 7457 89
imp 7458 89
imp 1798 7459
imp 7460 89
imp 7461 89
imp 6092 7462
imp 7463 89
imp 7464 89
all 7465
imp 7466 89
imp 5987 7467
imp 7468 6133
imp 7469 89
imp 6149 3168
imp 7470 7471
imp 7448 7472
all 7473
all 7474
all 7475
imp 5866 3115
imp 7477 89
imp 7478 89
imp 265 7479
imp 7480 89
imp 7481 89
all 7482
imp 7483 89
imp 7484 89
all 7485
imp 7486 89
= 59 4688
imp 7488 89
all 7489
imp 7490 89
= 1 2635
imp 1036 7492
imp 7491 7493
all 7494
imp 7495 89
imp 6039 7496
imp 7497 89
+ 4688 1
= 7499 51
imp 7500 89
all 7501
imp 7502 89
imp 7503 1049
v n22
* 5 7505
s 7506
+ 7507 1
= 7508 291
imp 7509 89
all 7510
imp 7511 89
+ 296 7506
= 142 7513
imp 7514 89
all 7515
imp 7516 89
imp 7517 89
imp 7512 7518
imp 7519 89
imp 284 7520
imp 1512 7521
all 7522
all 7523
imp 7524 1532
imp 7525 89
imp 7526 89
imp 265 7527
imp 7528 89
imp 7529 89
all 7530
imp 7531 89
imp 7532 89
all 7533
imp 7534 89
imp 7535 1305
imp 7536 89
imp 7537 89
all 7538
imp 7539 89
= 250 4688
imp 7541 89
all 7542
imp 7543 89
* 4688 1
= 7545 5
imp 7546 89
all 7547
imp 7548 89
imp 7549 89
imp 1311 7550
imp 7544 7551
imp 7552 89
imp 7540 7553
imp 7554 89
imp 7555 89
imp 1798 7556
imp 7557 89
imp 7558 89
imp 7504 7559
imp 7560 89
imp 7561 89
all 7562
imp 7563 89
imp 7498 7564
imp 7498 89
imp 7566 942
imp 7567 89
imp 7565 7568
imp 7569 89
imp 947 5782
all 7571
all 7572
imp 7573 1349
imp 7574 89
imp 7575 89
imp 265 7576
imp 7577 89
imp 7578 89
all 7579
imp 7580 89
imp 7581 89
all 7582
imp 7583 89
imp 7584 3168
imp 7570 7585
imp 7487 7586
all 7587
all 7588
all 7589
all 7590
imp 5258 7591
spec 3177 1374 4252
spec 7592 1799 7593
mp 4679 7594 4252
spec 7476 827 7595
spec 7424 17 7596
spec 7396 5 7597
spec 7341 1 7598
mp 5135 7599 4252
mp 7287 7600 4252
mp 4770 7601 4252
mp 3386 7602 4252
refl 1
law 7604
subst 3183 1 51 7603 7605
spec 56 127 4252
subst 7265 51 1 7606 7607
= 2910 2655
imp 7609 89
imp 2909 7610
imp 7611 89
imp 7612 89
all 7613
imp 7614 89
imp 2905 7615
imp 7616 89
imp 1798 7617
imp 7618 89
imp 4543 2890
imp 7620 89
imp 7621 89
imp 265 7622
imp 7623 89
imp 7624 89
all 7625
imp 7626 89
imp 7627 89
all 7628
imp 7629 89
imp 4684 2779
imp 4686 2779
imp 2808 4704
all 7633
all 7634
imp 7635 2827
imp 7636 89
imp 7637 89
imp 265 7638
imp 7639 89
imp 7640 89
all 7641
imp 7642 89
imp 7643 89
all 7644
imp 7645 89
imp 7646 4720
imp 7647 89
imp 7648 89
all 7649
imp 7650 89
imp 7651 4739
imp 7652 89
imp 7653 89
imp 7632 7654
imp 7655 89
imp 7656 89
imp 7631 7657
imp 7658 89
imp 7659 89
all 7660
imp 7661 89
imp 4679 7662
imp 4752 1507
imp 7664 89
imp 7663 7665
imp 7666 89
imp 2719 2778
* 827 794
+ 7669 1
= 7670 5153
imp 7671 89
imp 5382 7672
imp 7673 89
imp 7674 89
all 7675
imp 7676 89
imp 5378 7677
imp 7678 89
imp 7668 7679
imp 7680 89
= 1146 1799
imp 7682 89
imp 1145 7683
imp 7684 89
imp 7685 89
all 7686
imp 7687 89
imp 602 7688
imp 7689 89
imp 943 7690
imp 7691 89
imp 5263 2778
imp 4793 2778
imp 2727 5283
all 7695
all 7696
imp 7697 4377
imp 7698 89
imp 7699 89
imp 265 7700
imp 7701 89
imp 7702 89
all 7703
imp 7704 89
imp 7705 89
all 7706
imp 7707 89
imp 7708 4796
imp 7709 89
imp 7710 89
all 7711
imp 7712 89
imp 7713 5418
imp 7714 89
imp 7715 89
imp 7694 7716
imp 7717 89
imp 7718 89
imp 7693 7719
imp 7720 89
imp 7721 89
all 7722
imp 7723 89
imp 5258 7724
imp 5345 2779
imp 7726 89
imp 7725 7727
imp 7728 89
imp 4611 4931
imp 7730 89
imp 7731 89
imp 265 7732
imp 7733 89
imp 7734 89
all 7735
imp 7736 89
imp 7737 89
all 7738
imp 7739 89
imp 1507 206
* 621 5
+ 7742 1
= 7743 2728
imp 7744 89
imp 4951 7745
imp 7746 89
imp 7747 89
all 7748
imp 7749 89
imp 4947 7750
imp 7751 89
imp 7741 7752
imp 7753 89
= 628 59
imp 7754 7755
imp 7740 7756
imp 7729 7757
imp 7692 7758
imp 7337 7759
imp 7323 7760
imp 7681 7761
imp 5373 7762
imp 5349 7763
= 5111 2658
imp 7765 89
all 7766
imp 7767 89
+ 2663 2299
= 17 7769
imp 7770 89
all 7771
imp 7772 89
imp 7773 89
imp 7768 7774
imp 7775 89
imp 7776 89
imp 5141 7777
imp 7778 89
imp 7779 89
imp 265 7780
imp 7781 89
imp 7782 89
all 7783
imp 7784 89
imp 7785 89
all 7786
imp 7787 89
imp 2625 2719
= 328 1374
imp 7790 89
all 7791
imp 7792 89
= 7 1799
imp 7794 89
all 7795
imp 7796 89
* 1374 827
+ 7798 1
= 7799 5311
imp 7800 89
imp 7797 7801
imp 7802 89
imp 7803 89
all 7804
imp 7805 89
imp 7793 7806
imp 7807 89
imp 7789 7808
imp 7809 89
imp 4707 3115
imp 7811 89
imp 7812 89
imp 265 7813
imp 7814 89
imp 7815 89
all 7816
imp 7817 89
imp 7818 89
all 7819
imp 7820 89
+ 1451 1
= 7822 2299
imp 7823 89
imp 1460 7824
imp 7825 89
imp 7826 89
all 7827
imp 7828 89
imp 473 7829
imp 7830 89
imp 1373 7831
imp 7832 89
imp 5509 2719
imp 5632 2719
imp 3886 5529
all 7836
all 7837
imp 7838 5014
imp 7839 89
imp 7840 89
imp 265 7841
imp 7842 89
imp 7843 89
all 7844
imp 7845 89
imp 7846 89
all 7847
imp 7848 89
imp 7849 5649
imp 7850 89
imp 7851 89
all 7852
imp 7853 89
imp 7854 5658
imp 7855 89
imp 7856 89
imp 7835 7857
imp 7858 89
imp 7859 89
imp 7834 7860
imp 7861 89
imp 7862 89
all 7863
imp 7864 89
imp 5504 7865
imp 5591 2778
imp 7867 89
imp 7866 7868
imp 7869 89
= 323 2813
imp 7871 89
all 7872
imp 7873 89
+ 2818 142
= 17 7875
imp 7876 89
all 7877
imp 7878 89
imp 7879 89
imp 7874 7880
imp 7881 89
imp 7882 89
imp 7635 7883
imp 7884 89
imp 7885 89
imp 265 7886
imp 7887 89
imp 7888 89
all 7889
imp 7890 89
imp 7891 89
all 7892
imp 7893 89
= 794 70
imp 5699 7895
imp 7894 7896
imp 7870 7897
imp 7833 7898
imp 7821 7899
imp 7380 7900
imp 7810 7901
imp 7788 7902
imp 5595 7903
all 7904
imp 5762 2803
imp 5764 2803
imp 5462 5782
all 7908
all 7909
= 769 5469
imp 7911 89
all 7912
imp 7913 89
+ 5474 127
= 17 7915
imp 7916 89
all 7917
imp 7918 89
imp 7919 89
imp 7914 7920
imp 7921 89
imp 7922 89
imp 7910 7923
imp 7924 89
imp 7925 89
imp 265 7926
imp 7927 89
imp 7928 89
all 7929
imp 7930 89
imp 7931 89
all 7932
imp 7933 89
imp 7934 5799
imp 7935 89
imp 7936 89
all 7937
imp 7938 89
imp 7939 5818
imp 7940 89
imp 7941 89
imp 7907 7942
imp 7943 89
imp 7944 89
imp 7906 7945
imp 7946 89
imp 7947 89
all 7948
imp 7949 89
imp 5757 7950
imp 5831 2923
imp 7952 89
imp 7951 7953
imp 7954 89
= 5220 4122
imp 7956 89
all 7957
imp 7958 89
+ 4127 2655
= 17 7960
imp 7961 89
all 7962
imp 7963 89
imp 7964 89
imp 7959 7965
imp 7966 89
imp 7967 89
imp 5286 7968
imp 7969 89
imp 7970 89
imp 265 7971
imp 7972 89
imp 7973 89
all 7974
imp 7975 89
imp 7976 89
all 7977
imp 7978 89
imp 3322 2625
= 328 1799
imp 7981 89
all 7982
imp 7983 89
= 7 2299
imp 7985 89
all 7986
imp 7987 89
* 1799 1374
+ 7989 1
= 7990 5557
imp 7991 89
imp 7988 7992
imp 7993 89
imp 7994 89
all 7995
imp 7996 89
imp 7984 7997
imp 7998 89
imp 7980 7999
imp 8000 89
imp 5796 4720
imp 8002 89
imp 8003 89
all 8004
imp 8005 89
imp 8006 7404
imp 8007 89
imp 8008 89
imp 7632 8009
imp 8010 89
imp 8011 89
imp 5763 8012
imp 8013 89
imp 8014 89
all 8015
imp 8016 89
imp 5757 8017
imp 8018 5833
imp 8019 89
= 827 370
imp 5929 8021
imp 5918 8022
imp 5904 8023
imp 7619 8024
imp 5849 8025
imp 8020 8026
imp 8001 8027
imp 7979 8028
imp 7955 8029
all 8030
all 8031
imp 5992 4686
= 5797 0
imp 8034 4686
imp 5714 6013
all 8036
all 8037
= 769 5721
imp 8039 89
all 8040
imp 8041 89
+ 5726 127
= 17 8043
imp 8044 89
all 8045
imp 8046 89
imp 8047 89
imp 8042 8048
imp 8049 89
imp 8050 89
imp 8038 8051
imp 8052 89
imp 8053 89
imp 265 8054
imp 8055 89
imp 8056 89
all 8057
imp 8058 89
imp 8059 89
all 8060
imp 8061 89
* 2630 5267
= 64 8063
imp 8064 89
imp 8062 8065
imp 8066 89
imp 8067 89
all 8068
imp 8069 89
imp 8034 89
imp 8071 6046
imp 6039 8072
imp 8073 89
imp 8070 8074
imp 8075 89
imp 8076 89
imp 8035 8077
imp 8078 89
imp 8079 89
imp 8033 8080
imp 8081 89
imp 8082 89
all 8083
imp 8084 89
imp 5987 8085
imp 6062 2803
imp 8087 89
imp 8086 8088
imp 8089 89
= 5466 5223
imp 8091 89
all 8092
imp 8093 89
+ 5228 2728
= 17 8095
imp 8096 89
all 8097
imp 8098 89
imp 8099 89
imp 8094 8100
imp 8101 89
imp 8102 89
imp 5532 8103
imp 8104 89
imp 8105 89
imp 265 8106
imp 8107 89
imp 8108 89
all 8109
imp 8110 89
imp 8111 89
all 8112
imp 8113 89
imp 2923 3322
= 328 2299
imp 8116 89
all 8117
imp 8118 89
= 7 2655
imp 8120 89
all 8121
imp 8122 89
+ 2627 1
= 8124 5797
imp 8125 89
imp 8123 8126
imp 8127 89
imp 8128 89
all 8129
imp 8130 89
imp 8119 8131
imp 8132 89
imp 8115 8133
imp 8134 89
imp 5992 2778
imp 2727 6013
all 8137
all 8138
imp 8139 4377
imp 8140 89
imp 8141 89
imp 265 8142
imp 8143 89
imp 8144 89
all 8145
imp 8146 89
imp 8147 89
all 8148
imp 8149 89
imp 8150 4796
imp 8151 89
imp 8152 89
all 8153
imp 8154 89
imp 4802 6046
imp 6039 8156
imp 8157 89
imp 8155 8158
imp 8159 89
imp 8160 89
imp 7694 8161
imp 8162 89
imp 8163 89
imp 8136 8164
imp 8165 89
imp 8166 89
all 8167
imp 8168 89
imp 5987 8169
imp 6062 2779
imp 8171 89
imp 8170 8172
imp 8173 89
imp 7345 4931
imp 8175 89
imp 8176 89
imp 265 8177
imp 8178 89
imp 8179 89
all 8180
imp 8181 89
imp 8182 89
all 8183
imp 8184 89
* 621 142
+ 8186 1
= 8187 2728
imp 8188 89
imp 4951 8189
imp 8190 89
imp 8191 89
all 8192
imp 8193 89
imp 4947 8194
imp 8195 89
imp 1508 8196
imp 8197 89
= 1374 370
imp 6160 8199
imp 6149 8200
imp 6135 8201
imp 8198 8202
imp 8185 8203
imp 8174 8204
imp 8135 8205
imp 8114 8206
imp 8090 8207
all 8208
all 8209
all 8210
imp 7503 4793
= 8063 0
imp 8213 4793
imp 5945 7521
all 8215
all 8216
= 769 5951
imp 8218 89
all 8219
imp 8220 89
+ 5956 127
= 17 8222
imp 8223 89
all 8224
imp 8225 89
imp 8226 89
imp 8221 8227
imp 8228 89
imp 8229 89
imp 8217 8230
imp 8231 89
imp 8232 89
imp 265 8233
imp 8234 89
imp 8235 89
all 8236
imp 8237 89
imp 8238 89
all 8239
imp 8240 89
* 2635 5513
= 64 8242
imp 8243 89
imp 8241 8244
imp 8245 89
imp 8246 89
all 8247
imp 8248 89
imp 8213 89
imp 8250 7550
imp 7544 8251
imp 8252 89
imp 8249 8253
imp 8254 89
imp 8255 89
imp 8214 8256
imp 8257 89
imp 8258 89
imp 8212 8259
imp 8260 89
imp 8261 89
all 8262
imp 8263 89
imp 7498 8264
imp 7566 4686
imp 8266 89
imp 8265 8267
imp 8268 89
= 5718 5469
imp 8270 89
all 8271
imp 8272 89
+ 5474 2630
= 17 8274
imp 8275 89
all 8276
imp 8277 89
imp 8278 89
imp 8273 8279
imp 8280 89
imp 8281 89
imp 7910 8282
imp 8283 89
imp 8284 89
imp 265 8285
imp 8286 89
imp 8287 89
all 8288
imp 8289 89
imp 8290 89
all 8291
imp 8292 89
imp 2803 2923
= 328 2655
imp 8295 89
all 8296
imp 8297 89
= 7 2728
imp 8299 89
all 8300
imp 8301 89
+ 2684 1
= 8303 8063
imp 8304 89
imp 8302 8305
imp 8306 89
imp 8307 89
all 8308
imp 8309 89
imp 8298 8310
imp 8311 89
imp 8294 8312
imp 8313 89
imp 7503 2719
imp 3886 7521
all 8316
all 8317
imp 8318 5014
imp 8319 89
imp 8320 89
imp 265 8321
imp 8322 89
imp 8323 89
all 8324
imp 8325 89
imp 8326 89
all 8327
imp 8328 89
imp 8329 5649
imp 8330 89
imp 8331 89
all 8332
imp 8333 89
imp 5655 7550
imp 7544 8335
imp 8336 89
imp 8334 8337
imp 8338 89
imp 8339 89
imp 7835 8340
imp 8341 89
imp 8342 89
imp 8315 8343
imp 8344 89
imp 8345 89
all 8346
imp 8347 89
imp 7498 8348
imp 7566 2778
imp 8350 89
imp 8349 8351
imp 8352 89
imp 5785 3618
imp 8354 89
imp 8355 89
imp 265 8356
imp 8357 89
imp 8358 89
all 8359
imp 8360 89
imp 8361 89
all 8362
imp 8363 89
= 2910 2630
imp 8365 89
imp 2909 8366
imp 8367 89
imp 8368 89
all 8369
imp 8370 89
imp 2905 8371
imp 8372 89
imp 1798 8373
imp 8374 89
imp 7535 6252
imp 8376 89
imp 8377 89
all 8378
imp 8379 89
imp 6258 7550
imp 7544 8381
imp 8382 89
imp 8380 8383
imp 8384 89
imp 8385 89
imp 6250 8386
imp 8387 89
imp 8388 89
imp 7504 8389
imp 8390 89
imp 8391 89
all 8392
imp 8393 89
imp 7498 8394
imp 8395 7568
imp 8396 89
= 1799 370
imp 6286 8398
imp 7584 8399
imp 8397 8400
imp 8375 8401
imp 8364 8402
imp 8353 8403
imp 8314 8404
imp 8293 8405
imp 8269 8406
all 8407
all 8408
all 8409
all 8410
= 59 5267
imp 8412 89
all 8413
imp 8414 89
= 1 4688
imp 1036 8416
imp 8415 8417
all 8418
imp 8419 89
imp 7544 8420
imp 8421 89
+ 5267 1
= 8423 51
imp 8424 89
all 8425
imp 8426 89
imp 8427 5632
= 8242 0
imp 8429 5632
v n23
* 5 8431
s 8432
+ 8433 1
= 8434 291
imp 8435 89
all 8436
imp 8437 89
+ 296 8432
= 142 8439
imp 8440 89
all 8441
imp 8442 89
imp 8443 89
imp 8438 8444
imp 8445 89
imp 284 8446
imp 6177 8447
all 8448
all 8449
= 769 6183
imp 8451 89
all 8452
imp 8453 89
+ 6188 127
= 17 8455
imp 8456 89
all 8457
imp 8458 89
imp 8459 89
imp 8454 8460
imp 8461 89
imp 8462 89
imp 8450 8463
imp 8464 89
imp 8465 89
imp 265 8466
imp 8467 89
imp 8468 89
all 8469
imp 8470 89
imp 8471 89
all 8472
imp 8473 89
* 4688 5766
= 64 8475
imp 8476 89
imp 8474 8477
imp 8478 89
imp 8479 89
all 8480
imp 8481 89
= 250 5267
imp 8483 89
all 8484
imp 8485 89
imp 8429 89
* 5267 1
= 8488 5
imp 8489 89
all 8490
imp 8491 89
imp 8492 89
imp 8487 8493
imp 8486 8494
imp 8495 89
imp 8482 8496
imp 8497 89
imp 8498 89
imp 8430 8499
imp 8500 89
imp 8501 89
imp 8428 8502
imp 8503 89
imp 8504 89
all 8505
imp 8506 89
imp 8422 8507
imp 8422 89
imp 8509 4793
imp 8510 89
imp 8508 8511
imp 8512 89
+ 5467 1
= 8514 5721
imp 8515 89
all 8516
imp 8517 89
+ 5726 2635
= 17 8519
imp 8520 89
all 8521
imp 8522 89
imp 8523 89
imp 8518 8524
imp 8525 89
imp 8526 89
imp 8038 8527
imp 8528 89
imp 8529 89
imp 265 8530
imp 8531 89
imp 8532 89
all 8533
imp 8534 89
imp 8535 89
all 8536
imp 8537 89
imp 4686 2803
= 328 2728
imp 8540 89
all 8541
imp 8542 89
= 7 2630
imp 8544 89
all 8545
imp 8546 89
* 2728 2655
+ 8548 1
= 8549 8242
imp 8550 89
imp 8547 8551
imp 8552 89
imp 8553 89
all 8554
imp 8555 89
imp 8543 8556
imp 8557 89
imp 8539 8558
imp 8559 89
imp 8427 2779
imp 5862 2779
imp 2808 8447
all 8563
all 8564
imp 8565 2827
imp 8566 89
imp 8567 89
imp 265 8568
imp 8569 89
imp 8570 89
all 8571
imp 8572 89
imp 8573 89
all 8574
imp 8575 89
imp 8576 5879
imp 8577 89
imp 8578 89
all 8579
imp 8580 89
imp 5885 8493
imp 8486 8582
imp 8583 89
imp 8581 8584
imp 8585 89
imp 8586 89
imp 8562 8587
imp 8588 89
imp 8589 89
imp 8561 8590
imp 8591 89
imp 8592 89
all 8593
imp 8594 89
imp 8422 8595
imp 8509 1507
imp 8597 89
imp 8596 8598
imp 8599 89
imp 2869 6013
all 8601
all 8602
imp 8603 2890
imp 8604 89
imp 8605 89
imp 265 8606
imp 8607 89
imp 8608 89
all 8609
imp 8610 89
imp 8611 89
all 8612
imp 8613 89
= 2910 2635
imp 8615 89
imp 2909 8616
imp 8617 89
imp 8618 89
all 8619
imp 8620 89
imp 2905 8621
imp 8622 89
imp 1798 8623
imp 8624 89
imp 8427 1049
imp 1512 8447
all 8627
all 8628
imp 8629 1532
imp 8630 89
imp 8631 89
imp 265 8632
imp 8633 89
imp 8634 89
all 8635
imp 8636 89
imp 8637 89
all 8638
imp 8639 89
imp 8640 6345
imp 8641 89
imp 8642 89
all 8643
imp 8644 89
imp 6351 8493
imp 8486 8646
imp 8647 89
imp 8645 8648
imp 8649 89
imp 8650 89
imp 6343 8651
imp 8652 89
imp 8653 89
imp 8626 8654
imp 8655 89
imp 8656 89
all 8657
imp 8658 89
imp 8422 8659
imp 8509 942
imp 8661 89
imp 8660 8662
imp 8663 89
imp 947 6013
all 8665
all 8666
imp 8667 1349
imp 8668 89
imp 8669 89
imp 265 8670
imp 8671 89
imp 8672 89
all 8673
imp 8674 89
imp 8675 89
all 8676
imp 8677 89
= 2299 370
imp 6379 8679
imp 8678 8680
imp 8664 8681
imp 8625 8682
imp 8614 8683
imp 8600 8684
imp 8560 8685
imp 8538 8686
imp 8513 8687
all 8688
all 8689
all 8690
all 8691
all 8692
= 59 5513
imp 8694 89
all 8695
imp 8696 89
= 1 5267
imp 1036 8698
imp 8697 8699
all 8700
imp 8701 89
imp 8486 8702
imp 8703 89
+ 5513 1
= 8705 51
imp 8706 89
all 8707
imp 8708 89
imp 8709 5862
= 8475 0
imp 8711 5862
= 184 7505
imp 8713 89
all 8714
imp 8715 89
v n24
* 5 8717
s 8718
+ 8719 1
= 8720 291
imp 8721 89
all 8722
imp 8723 89
+ 296 8718
= 142 8725
imp 8726 89
all 8727
imp 8728 89
imp 8729 89
imp 8724 8730
imp 8731 89
imp 284 8732
imp 8716 8733
all 8734
all 8735
s 5766
* 8737 5
s 8738
= 769 8739
imp 8740 89
all 8741
imp 8742 89
* 1 8739
+ 8744 127
= 17 8745
imp 8746 89
all 8747
imp 8748 89
imp 8749 89
imp 8743 8750
imp 8751 89
imp 8752 89
imp 8736 8753
imp 8754 89
imp 8755 89
imp 265 8756
imp 8757 89
imp 8758 89
all 8759
imp 8760 89
imp 8761 89
all 8762
imp 8763 89
* 5267 5997
= 64 8765
imp 8766 89
imp 8764 8767
imp 8768 89
imp 8769 89
all 8770
imp 8771 89
= 250 5513
imp 8773 89
all 8774
imp 8775 89
imp 8711 89
* 5513 1
= 8778 5
imp 8779 89
all 8780
imp 8781 89
imp 8782 89
imp 8777 8783
imp 8776 8784
imp 8785 89
imp 8772 8786
imp 8787 89
imp 8788 89
imp 8712 8789
imp 8790 89
imp 8791 89
imp 8710 8792
imp 8793 89
imp 8794 89
all 8795
imp 8796 89
imp 8704 8797
imp 8704 89
imp 8799 5632
imp 8800 89
imp 8798 8801
imp 8802 89
+ 5719 1
= 8804 5951
imp 8805 89
all 8806
imp 8807 89
+ 5956 4688
= 17 8809
imp 8810 89
all 8811
imp 8812 89
imp 8813 89
imp 8808 8814
imp 8815 89
imp 8816 89
imp 8217 8817
imp 8818 89
imp 8819 89
imp 265 8820
imp 8821 89
imp 8822 89
all 8823
imp 8824 89
imp 8825 89
all 8826
imp 8827 89
imp 4793 2779
= 328 2630
imp 8830 89
all 8831
imp 8832 89
= 7 2635
imp 8834 89
all 8835
imp 8836 89
* 2630 628
+ 8838 1
= 8839 8475
imp 8840 89
imp 8837 8841
imp 8842 89
imp 8843 89
all 8844
imp 8845 89
imp 8833 8846
imp 8847 89
imp 8829 8848
imp 8849 89
imp 8709 2779
imp 6093 2779
imp 2808 8733
all 8853
all 8854
imp 8855 2827
imp 8856 89
imp 8857 89
imp 265 8858
imp 8859 89
imp 8860 89
all 8861
imp 8862 89
imp 8863 89
all 8864
imp 8865 89
imp 8866 6110
imp 8867 89
imp 8868 89
all 8869
imp 8870 89
imp 6116 8783
imp 8776 8872
imp 8873 89
imp 8871 8874
imp 8875 89
imp 8876 89
imp 8852 8877
imp 8878 89
imp 8879 89
imp 8851 8880
imp 8881 89
imp 8882 89
all 8883
imp 8884 89
imp 8704 8885
imp 8799 1507
imp 8887 89
imp 8886 8888
imp 8889 89
imp 2869 7521
all 8891
all 8892
imp 8893 2890
imp 8894 89
imp 8895 89
imp 265 8896
imp 8897 89
imp 8898 89
all 8899
imp 8900 89
imp 8901 89
all 8902
imp 8903 89
= 2910 4688
imp 8905 89
imp 2909 8906
imp 8907 89
imp 8908 89
all 8909
imp 8910 89
imp 2905 8911
imp 8912 89
imp 1798 8913
imp 8914 89
imp 8709 1049
= 5766 0
imp 8917 1049
imp 1512 8733
all 8919
all 8920
imp 8921 1532
imp 8922 89
imp 8923 89
imp 265 8924
imp 8925 89
imp 8926 89
all 8927
imp 8928 89
imp 8929 89
all 8930
imp 8931 89
= 64 5997
imp 8933 89
imp 8932 8934
imp 8935 89
imp 8936 89
all 8937
imp 8938 89
imp 8917 89
imp 8940 8783
imp 8776 8941
imp 8942 89
imp 8939 8943
imp 8944 89
imp 8945 89
imp 8918 8946
imp 8947 89
imp 8948 89
imp 8916 8949
imp 8950 89
imp 8951 89
all 8952
imp 8953 89
imp 8704 8954
imp 8799 942
imp 8956 89
imp 8955 8957
imp 8958 89
imp 947 7521
all 8960
all 8961
imp 8962 1349
imp 8963 89
imp 8964 89
imp 265 8965
imp 8966 89
imp 8967 89
all 8968
imp 8969 89
imp 8970 89
all 8971
imp 8972 89
= 1128 5766
imp 8974 89
imp 532 8975
imp 8976 89
imp 8977 89
all 8978
imp 8979 89
imp 332 8980
imp 8981 89
imp 1163 8982
imp 8983 89
imp 8984 2991
imp 8973 8985
imp 8959 8986
imp 8915 8987
imp 8904 8988
imp 8890 8989
imp 8850 8990
imp 8828 8991
imp 8803 8992
all 8993
all 8994
all 8995
all 8996
all 8997
all 8998
= 59 5766
imp 9000 89
all 9001
imp 9002 89
= 1 5513
imp 1036 9004
imp 9003 9005
all 9006
imp 9007 89
imp 8776 9008
imp 9009 89
+ 5766 1
= 9011 51
imp 9012 89
all 9013
imp 9014 89
imp 9015 6093
= 8765 0
imp 9017 6093
= 184 8431
imp 9019 89
all 9020
imp 9021 89
v n25
* 5 9023
s 9024
+ 9025 1
= 9026 291
imp 9027 89
all 9028
imp 9029 89
+ 296 9024
= 142 9031
imp 9032 89
all 9033
imp 9034 89
imp 9035 89
imp 9030 9036
imp 9037 89
imp 284 9038
imp 9022 9039
all 9040
all 9041
s 5997
* 9043 5
s 9044
= 769 9045
imp 9046 89
all 9047
imp 9048 89
* 1 9045
+ 9050 127
= 17 9051
imp 9052 89
all 9053
imp 9054 89
imp 9055 89
imp 9049 9056
imp 9057 89
imp 9058 89
imp 9042 9059
imp 9060 89
imp 9061 89
imp 265 9062
imp 9063 89
imp 9064 89
all 9065
imp 9066 89
imp 9067 89
all 9068
imp 9069 89
* 5513 7505
= 64 9071
imp 9072 89
imp 9070 9073
imp 9074 89
imp 9075 89
all 9076
imp 9077 89
= 250 5766
imp 9079 89
all 9080
imp 9081 89
imp 9017 89
* 5766 1
= 9084 5
imp 9085 89
all 9086
imp 9087 89
imp 9088 89
imp 9083 9089
imp 9082 9090
imp 9091 89
imp 9078 9092
imp 9093 89
imp 9094 89
imp 9018 9095
imp 9096 89
imp 9097 89
imp 9016 9098
imp 9099 89
imp 9100 89
all 9101
imp 9102 89
imp 9010 9103
imp 9010 89
imp 9105 5862
imp 9106 89
imp 9104 9107
imp 9108 89
= 2749 6183
imp 9110 89
all 9111
imp 9112 89
+ 6188 1374
= 17 9114
imp 9115 89
all 9116
imp 9117 89
imp 9118 89
imp 9113 9119
imp 9120 89
imp 9121 89
imp 8450 9122
imp 9123 89
imp 9124 89
imp 265 9125
imp 9126 89
imp 9127 89
all 9128
imp 9129 89
imp 9130 89
all 9131
imp 9132 89
= 2790 8765
imp 9134 89
imp 2788 9135
imp 9136 89
imp 9137 89
all 9138
imp 9139 89
imp 2784 9140
imp 9141 89
imp 2780 9142
imp 9143 89
imp 9015 2779
imp 6249 2779
imp 2808 9039
all 9147
all 9148
imp 9149 2827
imp 9150 89
imp 9151 89
imp 265 9152
imp 9153 89
imp 9154 89
all 9155
imp 9156 89
imp 9157 89
all 9158
imp 9159 89
imp 9160 6252
imp 9161 89
imp 9162 89
all 9163
imp 9164 89
imp 6258 9089
imp 9082 9166
imp 9167 89
imp 9165 9168
imp 9169 89
imp 9170 89
imp 9146 9171
imp 9172 89
imp 9173 89
imp 9145 9174
imp 9175 89
imp 9176 89
all 9177
imp 9178 89
imp 9010 9179
imp 9105 1507
imp 9181 89
imp 9180 9182
imp 9183 89
imp 2869 8447
all 9185
all 9186
imp 9187 2890
imp 9188 89
imp 9189 89
imp 265 9190
imp 9191 89
imp 9192 89
all 9193
imp 9194 89
imp 9195 89
all 9196
imp 9197 89
= 2910 5267
imp 9199 89
imp 2909 9200
imp 9201 89
imp 9202 89
all 9203
imp 9204 89
imp 2905 9205
imp 9206 89
imp 1798 9207
imp 9208 89
imp 9015 1049
= 5997 0
imp 9211 1049
imp 1512 9039
all 9213
all 9214
imp 9215 1532
imp 9216 89
imp 9217 89
imp 265 9218
imp 9219 89
imp 9220 89
all 9221
imp 9222 89
imp 9223 89
all 9224
imp 9225 89
= 64 7505
imp 9227 89
imp 9226 9228
imp 9229 89
imp 9230 89
all 9231
imp 9232 89
imp 9211 89
imp 9234 9089
imp 9082 9235
imp 9236 89
imp 9233 9237
imp 9238 89
imp 9239 89
imp 9212 9240
imp 9241 89
imp 9242 89
imp 9210 9243
imp 9244 89
imp 9245 89
all 9246
imp 9247 89
imp 9010 9248
imp 9105 942
imp 9250 89
imp 9249 9251
imp 9252 89
imp 947 8447
all 9254
all 9255
imp 9256 1349
imp 9257 89
imp 9258 89
imp 265 9259
imp 9260 89
imp 9261 89
all 9262
imp 9263 89
imp 9264 89
all 9265
imp 9266 89
= 1128 5997
imp 9268 89
imp 532 9269
imp 9270 89
imp 9271 89
all 9272
imp 9273 89
imp 332 9274
imp 9275 89
imp 1163 9276
imp 9277 89
imp 9278 2991
imp 9267 9279
imp 9253 9280
imp 9209 9281
imp 9198 9282
imp 9184 9283
imp 9144 9284
imp 9133 9285
imp 9109 9286
all 9287
all 9288
all 9289
all 9290
all 9291
all 9292
all 9293
= 59 5997
imp 9295 89
all 9296
imp 9297 89
= 1 5766
imp 1036 9299
imp 9298 9300
all 9301
imp 9302 89
imp 9082 9303
imp 9304 89
+ 5997 1
= 9306 51
imp 9307 89
all 9308
imp 9309 89
imp 9310 2625
= 9071 0
imp 9312 2625
v n26
* 5 9314
s 9315
+ 9316 1
= 9317 291
imp 9318 89
all 9319
imp 9320 89
+ 296 9315
= 142 9322
imp 9323 89
all 9324
imp 9325 89
imp 9326 89
imp 9321 9327
imp 9328 89
imp 284 9329
imp 2634 9330
all 9331
all 9332
imp 9333 2672
imp 9334 89
imp 9335 89
imp 265 9336
imp 9337 89
imp 9338 89
all 9339
imp 9340 89
imp 9341 89
all 9342
imp 9343 89
* 5766 8431
= 64 9345
imp 9346 89
imp 9344 9347
imp 9348 89
imp 9349 89
all 9350
imp 9351 89
= 250 5997
imp 9353 89
all 9354
imp 9355 89
imp 9312 89
* 5997 1
= 9358 5
imp 9359 89
all 9360
imp 9361 89
imp 9362 89
imp 9357 9363
imp 9356 9364
imp 9365 89
imp 9352 9366
imp 9367 89
imp 9368 89
imp 9313 9369
imp 9370 89
imp 9371 89
imp 9311 9372
imp 9373 89
imp 9374 89
all 9375
imp 9376 89
imp 9305 9377
imp 9305 89
imp 9379 2719
imp 9380 89
imp 9378 9381
imp 9382 89
imp 2727 8733
all 9384
all 9385
imp 9386 2766
imp 9387 89
imp 9388 89
imp 265 9389
imp 9390 89
imp 9391 89
all 9392
imp 9393 89
imp 9394 89
all 9395
imp 9396 89
= 2790 9071
imp 9398 89
imp 2788 9399
imp 9400 89
imp 9401 89
all 9402
imp 9403 89
imp 2784 9404
imp 9405 89
imp 2780 9406
imp 9407 89
imp 9310 2779
imp 6342 2779
imp 2808 9330
all 9411
all 9412
imp 9413 2827
imp 9414 89
imp 9415 89
imp 265 9416
imp 9417 89
imp 9418 89
all 9419
imp 9420 89
imp 9421 89
all 9422
imp 9423 89
imp 9424 6345
imp 9425 89
imp 9426 89
all 9427
imp 9428 89
imp 6351 9363
imp 9356 9430
imp 9431 89
imp 9429 9432
imp 9433 89
imp 9434 89
imp 9410 9435
imp 9436 89
imp 9437 89
imp 9409 9438
imp 9439 89
imp 9440 89
all 9441
imp 9442 89
imp 9305 9443
imp 9379 1507
imp 9445 89
imp 9444 9446
imp 9447 89
imp 2869 8733
all 9449
all 9450
imp 9451 2890
imp 9452 89
imp 9453 89
imp 265 9454
imp 9455 89
imp 9456 89
all 9457
imp 9458 89
imp 9459 89
all 9460
imp 9461 89
= 2910 5513
imp 9463 89
imp 2909 9464
imp 9465 89
imp 9466 89
all 9467
imp 9468 89
imp 2905 9469
imp 9470 89
imp 1798 9471
imp 9472 89
imp 9310 1049
= 7505 0
imp 9475 1049
imp 1512 9330
all 9477
all 9478
imp 9479 1532
imp 9480 89
imp 9481 89
imp 265 9482
imp 9483 89
imp 9484 89
all 9485
imp 9486 89
imp 9487 89
all 9488
imp 9489 89
= 64 8431
imp 9491 89
imp 9490 9492
imp 9493 89
imp 9494 89
all 9495
imp 9496 89
imp 9475 89
imp 9498 9363
imp 9356 9499
imp 9500 89
imp 9497 9501
imp 9502 89
imp 9503 89
imp 9476 9504
imp 9505 89
imp 9506 89
imp 9474 9507
imp 9508 89
imp 9509 89
all 9510
imp 9511 89
imp 9305 9512
imp 9379 942
imp 9514 89
imp 9513 9515
imp 9516 89
imp 947 8733
all 9518
all 9519
imp 9520 1349
imp 9521 89
imp 9522 89
imp 265 9523
imp 9524 89
imp 9525 89
all 9526
imp 9527 89
imp 9528 89
all 9529
imp 9530 89
= 1128 7505
imp 9532 89
imp 532 9533
imp 9534 89
imp 9535 89
all 9536
imp 9537 89
imp 332 9538
imp 9539 89
imp 1163 9540
imp 9541 89
imp 9542 2991
imp 9531 9543
imp 9517 9544
imp 9473 9545
imp 9462 9546
imp 9448 9547
imp 9408 9548
imp 9397 9549
imp 9383 9550
all 9551
all 9552
all 9553
all 9554
all 9555
all 9556
all 9557
all 9558
= 9345 0
imp 9560 2625
* 5997 8717
= 64 9562
imp 9563 89
imp 2683 9564
imp 9565 89
imp 9566 89
all 9567
imp 9568 89
imp 9560 89
imp 9570 2702
imp 2695 9571
imp 9572 89
imp 9569 9573
imp 9574 89
imp 9575 89
imp 9561 9576
imp 9577 89
imp 9578 89
imp 2626 9579
imp 9580 89
imp 9581 89
all 9582
imp 9583 89
imp 2619 9584
imp 9585 2721
imp 9586 89
= 2790 9345
imp 9588 89
imp 2788 9589
imp 9590 89
imp 9591 89
all 9592
imp 9593 89
imp 2784 9594
imp 9595 89
imp 2780 9596
imp 9597 89
imp 8917 2779
imp 2838 8934
imp 9600 89
imp 9601 89
all 9602
imp 9603 89
imp 8940 2702
imp 2695 9605
imp 9606 89
imp 9604 9607
imp 9608 89
imp 9609 89
imp 9599 9610
imp 9611 89
imp 9612 89
imp 2802 9613
imp 9614 89
imp 9615 89
all 9616
imp 9617 89
imp 2619 9618
imp 9619 2863
imp 9620 89
= 2910 5766
imp 9622 89
imp 2909 9623
imp 9624 89
imp 9625 89
all 9626
imp 9627 89
imp 2905 9628
imp 9629 89
imp 1798 9630
imp 9631 89
= 8431 0
imp 9633 1049
= 64 8717
imp 9635 89
imp 2938 9636
imp 9637 89
imp 9638 89
all 9639
imp 9640 89
imp 9633 89
imp 9642 2702
imp 2695 9643
imp 9644 89
imp 9641 9645
imp 9646 89
imp 9647 89
imp 9634 9648
imp 9649 89
imp 9650 89
imp 2922 9651
imp 9652 89
imp 9653 89
all 9654
imp 9655 89
imp 2619 9656
imp 9657 2963
imp 9658 89
= 1128 8431
imp 9660 89
imp 532 9661
imp 9662 89
imp 9663 89
all 9664
imp 9665 89
imp 332 9666
imp 9667 89
imp 1163 9668
imp 9669 89
imp 9670 2991
imp 2979 9671
imp 9659 9672
imp 9632 9673
imp 2901 9674
imp 9621 9675
imp 9598 9676
imp 2777 9677
imp 9587 9678
all 9679
all 9680
all 9681
all 9682
all 9683
all 9684
all 9685
all 9686
all 9687
* 5997 1799
= 9689 0
imp 9690 2625
* 7505 2299
= 64 9692
imp 9693 89
imp 2683 9694
imp 9695 89
imp 9696 89
all 9697
imp 9698 89
imp 9690 89
imp 9700 2702
imp 2695 9701
imp 9702 89
imp 9699 9703
imp 9704 89
imp 9705 89
imp 9691 9706
imp 9707 89
imp 9708 89
imp 2626 9709
imp 9710 89
imp 9711 89
all 9712
imp 9713 89
imp 2619 9714
imp 9715 2721
imp 9716 89
= 2790 9689
imp 9718 89
imp 2788 9719
imp 9720 89
imp 9721 89
all 9722
imp 9723 89
imp 2784 9724
imp 9725 89
imp 2780 9726
imp 9727 89
imp 9211 2779
imp 2838 9228
imp 9730 89
imp 9731 89
all 9732
imp 9733 89
imp 9234 2702
imp 2695 9735
imp 9736 89
imp 9734 9737
imp 9738 89
imp 9739 89
imp 9729 9740
imp 9741 89
imp 9742 89
imp 2802 9743
imp 9744 89
imp 9745 89
all 9746
imp 9747 89
imp 2619 9748
imp 9749 2863
imp 9750 89
= 2910 5997
imp 9752 89
imp 2909 9753
imp 9754 89
imp 9755 89
all 9756
imp 9757 89
imp 2905 9758
imp 9759 89
imp 1798 9760
imp 9761 89
imp 9762 2994
imp 2901 9763
imp 9751 9764
imp 9728 9765
imp 2777 9766
imp 9717 9767
all 9768
all 9769
all 9770
all 9771
all 9772
all 9773
all 9774
all 9775
all 9776
all 9777
spec 3011 827 4252
spec 9778 2299 9779
spec 9688 1374 9780
spec 9559 794 9781
spec 9294 628 9782
spec 8999 621 9783
spec 8693 17 9784
spec 8411 5 9785
spec 8211 1 9786
spec 8032 285 9787
spec 7905 142 9788
spec 7764 127 9789
mp 5180 9790 4252
mp 5191 9791 4252
mp 5202 9792 4252
mp 7287 9793 4252
mp 4770 9794 4252
mp 3386 9795 4252
mp 7667 9796 4252
mp 7630 9797 4252
mp 7619 9798 4252
subst 7263 1243 127 7608 9799
mp 7262 4252 9800
intro 9801
gen 9802
mp 4531 4536 9803
intro 9804
dne 9805
mp 7261 4252 9806
intro 9807
gen 9808
mp 7241 7260 9809
intro 9810
dne 9811
mp 7022 4252 9812
intro 9813
gen 9814
mp 7224 7225 9815
intro 9816
dne 9817
intro 9818
intro 9819
intro 9820
intro 9821
intro 9822
intro 9823
intro 9824
gen 9825
gen 9826
gen 9827
gen 9828
gen 9829
gen 9830
gen 9831
intro 9832
gen 9833
gen 9834
gen 9835
mp 3405 7186 9836
intro 9837
= 17 208
imp 9839 89
all 9840
spec 213 5 4252
= 0 5
= 0 1
imp 9844 89
imp 361 9845
spec 204 0 4252
spec 9846 5 9847
imp 3680 1545
imp 9849 89
imp 9850 89
all 9851
imp 9852 89
imp 1551 3695
imp 3222 9854
imp 9855 89
imp 9853 9856
imp 9857 89
imp 9858 89
imp 4943 9859
imp 9860 89
imp 9861 89
imp 3635 9862
imp 9863 89
imp 9864 89
all 9865
imp 9866 89
imp 2292 9867
imp 9868 3713
imp 9869 89
imp 3718 1292
imp 9871 89
imp 9872 89
imp 265 9873
imp 9874 89
imp 9875 89
all 9876
imp 9877 89
imp 9878 89
all 9879
imp 9880 89
imp 9881 361
imp 9870 9882
imp 3238 942
imp 2779 942
imp 1273 2744
all 9886
all 9887
imp 9888 1292
imp 9889 89
imp 9890 89
imp 265 9891
imp 9892 89
imp 9893 89
all 9894
imp 9895 89
imp 9896 89
all 9897
imp 9898 89
imp 9899 6466
imp 9900 89
imp 9901 89
all 9902
imp 9903 89
imp 6472 3275
imp 3268 9905
imp 9906 89
imp 9904 9907
imp 9908 89
imp 9909 89
imp 9885 9910
imp 9911 89
imp 9912 89
imp 9884 9913
imp 9914 89
imp 9915 89
all 9916
imp 9917 89
imp 3233 9918
imp 3291 940
imp 9920 89
imp 9919 9921
imp 9922 89
imp 4523 361
imp 9923 9924
all 9925
imp 2778 942
imp 1303 6535
imp 9928 89
imp 9929 89
all 9930
imp 9931 89
imp 6541 1011
imp 1004 9933
imp 9934 89
imp 9932 9935
imp 9936 89
imp 9937 89
imp 9927 9938
imp 9939 89
imp 9940 89
imp 1267 9941
imp 9942 89
imp 9943 89
all 9944
imp 9945 89
imp 1266 9946
imp 9947 1329
imp 9948 89
imp 9949 1255
all 9950
all 9951
spec 1335 127 4252
spec 9952 285 9953
spec 9926 17 9954
spec 9883 5 9955
mp 3145 9956 4252
mp 3156 9957 4252
mp 332 9848 9958
subst 1037 5 0 4252 6839
mp 9843 9959 9960
intro 9961
mp 2471 9842 9962
= 5 51
* 51 208
= 236 9965
= 235 9965
= 17 51
imp 9967 9968
* 127 208
= 9970 236
imp 9971 1467
all 9972
spec 244 5 4252
spec 9973 51 9974
spec 9969 1 9975
= 70 55
= 2203 1
= 462 1
* 51 127
= 1 9980
refl 7151
law 9982
subst 9981 7151 17 7159 9983
imp 6453 2890
imp 9985 89
imp 9986 89
imp 265 9987
imp 9988 89
imp 9989 89
all 9990
imp 9991 89
imp 9992 89
all 9993
imp 9994 89
= 3719 2876
imp 9996 89
all 9997
imp 9998 89
+ 2881 285
= 17 10000
imp 10001 89
all 10002
imp 10003 89
imp 10004 89
imp 9999 10005
imp 10006 89
imp 10007 89
imp 6453 10008
imp 10009 89
imp 10010 89
imp 265 10011
imp 10012 89
imp 10013 89
all 10014
imp 10015 89
imp 10016 89
all 10017
imp 10018 89
imp 6522 3591
imp 10020 89
imp 10021 89
imp 265 10022
imp 10023 89
imp 10024 89
all 10025
imp 10026 89
imp 10027 89
all 10028
imp 10029 89
imp 6533 3387
imp 10030 10031
imp 2808 3653
all 10033
all 10034
imp 10035 7883
imp 10036 89
imp 10037 89
imp 265 10038
imp 10039 89
imp 10040 89
all 10041
imp 10042 89
imp 10043 89
all 10044
imp 10045 89
imp 10035 2827
imp 10047 89
imp 10048 89
imp 265 10049
imp 10050 89
imp 10051 89
all 10052
imp 10053 89
imp 10054 89
all 10055
imp 10056 89
imp 10057 119
imp 10046 10058
all 10059
imp 7105 119
imp 2979 10061
all 10062
all 10063
spec 1365 621 4252
spec 10064 285 10065
spec 10060 17 10066
spec 10032 142 10067
imp 620 2315
all 10069
all 10070
= 3102 6750
imp 10072 89
all 10073
imp 10074 89
+ 6755 621
= 17 10076
imp 10077 89
all 10078
imp 10079 89
imp 10080 89
imp 10075 10081
imp 10082 89
imp 10083 89
imp 10071 10084
imp 10085 89
imp 10086 89
imp 265 10087
imp 10088 89
imp 10089 89
all 10090
imp 10091 89
imp 10092 89
all 10093
imp 10094 89
imp 6522 4931
imp 10096 89
imp 10097 89
imp 265 10098
imp 10099 89
imp 10100 89
all 10101
imp 10102 89
imp 10103 89
all 10104
imp 10105 89
imp 7105 6466
imp 10107 89
imp 10108 89
all 10109
imp 10110 89
imp 10111 9907
imp 10112 89
imp 10113 89
imp 6776 10114
imp 10115 89
imp 10116 89
imp 7094 10117
imp 10118 89
imp 10119 89
all 10120
imp 10121 89
imp 3233 10122
imp 3291 206
imp 10124 89
imp 10123 10125
imp 10126 89
imp 10127 2562
imp 10106 10128
imp 7198 995
imp 10130 89
imp 10131 89
all 10132
imp 10133 89
imp 1005 3980
imp 2608 10135
imp 10136 89
imp 10134 10137
imp 10138 89
imp 10139 89
imp 943 10140
imp 10141 89
imp 10142 89
imp 7187 10143
imp 10144 89
imp 10145 89
all 10146
imp 10147 89
imp 3927 10148
imp 10149 7220
imp 10150 89
imp 10151 2286
imp 10046 10152
all 10153
imp 2624 940
imp 5437 982
imp 10156 89
imp 10157 89
imp 265 10158
imp 10159 89
imp 10160 89
all 10161
imp 10162 89
imp 10163 89
all 10164
imp 10165 89
imp 10166 995
imp 10167 89
imp 10168 89
all 10169
imp 10170 89
imp 1005 2702
imp 2695 10172
imp 10173 89
imp 10171 10174
imp 10175 89
imp 10176 89
imp 943 10177
imp 10178 89
imp 10179 89
imp 10155 10180
imp 10181 89
imp 10182 89
all 10183
imp 10184 89
imp 2619 10185
imp 2718 206
imp 10187 89
imp 10186 10188
imp 10189 89
imp 10190 1037
imp 2979 10191
all 10192
all 10193
imp 3233 10194
spec 3100 621 4252
spec 10195 285 10196
mp 2292 10197 4252
spec 10154 142 10198
spec 10129 127 10199
mp 9995 10200 4252
mp 9870 10201 4252
subst 10095 127 285 10202 4252
mp 10019 10068 10203
mp 9995 10204 4252
refl 17
law 10206
subst 1260 17 142 10205 10207
subst 4338 17 7151 9984 10208
= 1146 285
imp 10210 89
imp 1145 10211
imp 10212 89
imp 10213 89
all 10214
imp 10215 89
imp 602 10216
imp 10217 89
imp 943 10218
imp 10219 89
imp 3813 6466
imp 10221 89
imp 10222 89
all 10223
imp 10224 89
imp 10225 9907
imp 10226 89
imp 10227 89
imp 5078 10228
imp 10229 89
imp 10230 89
imp 3784 10231
imp 10232 89
imp 10233 89
all 10234
imp 10235 89
imp 3233 10236
imp 10237 3839
imp 10238 89
imp 2318 3115
imp 10240 89
imp 10241 89
imp 265 10242
imp 10243 89
imp 10244 89
all 10245
imp 10246 89
imp 10247 89
all 10248
imp 10249 89
imp 1049 206
= 1462 621
imp 10252 89
imp 1460 10253
imp 10254 89
imp 10255 89
all 10256
imp 10257 89
imp 473 10258
imp 10259 89
imp 10251 10260
imp 10261 89
imp 10262 2172
imp 10250 10263
imp 10239 10264
imp 3932 2779
imp 2808 3951
all 10267
all 10268
imp 10269 2827
imp 10270 89
imp 10271 89
imp 265 10272
imp 10273 89
imp 10274 89
all 10275
imp 10276 89
imp 10277 89
all 10278
imp 10279 89
imp 10280 6535
imp 10281 89
imp 10282 89
all 10283
imp 10284 89
imp 6541 3980
imp 2608 10286
imp 10287 89
imp 10285 10288
imp 10289 89
imp 10290 89
imp 2780 10291
imp 10292 89
imp 10293 89
imp 10266 10294
imp 10295 89
imp 10296 89
all 10297
imp 10298 89
imp 3927 10299
imp 3996 1507
imp 10301 89
imp 10300 10302
imp 10303 89
= 323 2876
imp 10305 89
all 10306
imp 10307 89
+ 2881 142
= 17 10309
imp 10310 89
all 10311
imp 10312 89
imp 10313 89
imp 10308 10314
imp 10315 89
imp 10316 89
imp 3656 10317
imp 10318 89
imp 10319 89
imp 265 10320
imp 10321 89
imp 10322 89
all 10323
imp 10324 89
imp 10325 89
all 10326
imp 10327 89
imp 10328 6583
imp 10304 10329
all 10330
imp 2938 4436
imp 10332 89
imp 10333 89
all 10334
imp 10335 89
imp 4442 2702
imp 2695 10337
imp 10338 89
imp 10336 10339
imp 10340 89
imp 10341 89
imp 5374 10342
imp 10343 89
imp 10344 89
imp 2922 10345
imp 10346 89
imp 10347 89
all 10348
imp 10349 89
imp 2619 10350
imp 10351 2963
imp 10352 89
imp 2979 6648
imp 10353 10354
all 10355
all 10356
spec 6692 621 6693
spec 10357 127 10358
spec 10331 17 10359
spec 10265 5 10360
mp 9870 10361 4252
mp 3743 10362 4252
mp 10220 10363 4252
subst 9979 142 7151 10209 10364
= 1 462
* 5 17
= 370 1243
spec 66 17 4252
spec 10368 5 10369
refl 69
law 10371
subst 10366 69 10367 10370 10372
subst 9978 69 7151 10365 10373
subst 9977 17 208 4252 10374
mp 9966 9976 10375
mp 9964 4252 10376
intro 10377
gen 10378
mp 9841 9963 10379
intro 10380
dne 10381
intro 10382
intro 10383
intro 10384
intro 10385
gen 10386
gen 10387
gen 10388
gen 10389
intro 10390
gen 10391
gen 10392
mp 3178 9838 10393
intro 10394
imp 1873 1082
imp 10396 89
imp 10397 89
all 10398
imp 10399 89
imp 1092 1883
imp 1840 10401
imp 10402 89
imp 10400 10403
imp 10404 89
imp 10405 89
imp 1050 10406
imp 10407 89
imp 10408 89
imp 1858 10409
imp 10410 89
imp 10411 89
all 10412
imp 10413 89
imp 10414 1260
imp 6502 10415
imp 2528 995
imp 10417 89
imp 10418 89
all 10419
imp 10420 89
imp 1005 2378
imp 2281 10422
imp 10423 89
imp 10421 10424
imp 10425 89
imp 10426 89
imp 943 10427
imp 10428 89
imp 10429 89
imp 2514 10430
imp 10431 89
imp 10432 89
all 10433
imp 10434 89
imp 10435 1499
imp 6571 10436
all 10437
imp 4402 995
imp 10439 89
imp 10440 89
all 10441
imp 10442 89
imp 1005 3695
imp 3222 10444
imp 10445 89
imp 10443 10446
imp 10447 89
imp 10448 89
imp 943 10449
imp 10450 89
imp 10451 89
imp 7051 10452
imp 10453 89
imp 10454 89
all 10455
imp 10456 89
imp 10457 1037
imp 6636 10458
all 10459
all 10460
imp 1416 10461
spec 3083 127 4252
spec 10462 17 10463
mp 1004 4252 4252
intro 10465
intro 10466
mp 1504 4252 10467
intro 10468
dne 10469
mp 1004 10464 10470
spec 10438 5 10471
spec 10416 1 10472
mp 1360 10473 4252
imp 3461 10414
imp 10475 6795
imp 10476 89
imp 10477 10414
imp 3461 10478
imp 1080 1305
imp 10480 89
imp 10481 89
all 10482
imp 10483 89
imp 1311 1097
imp 1091 10485
imp 10486 89
imp 10484 10487
imp 10488 89
imp 10489 89
imp 1859 10490
imp 10491 89
imp 10492 89
imp 1048 10493
imp 10494 89
imp 10495 89
all 10496
imp 10497 89
imp 1043 10498
imp 10499 1115
imp 10500 89
imp 10501 10498
imp 1043 10502
all 10503
spec 3088 5 4252
spec 10504 127 10505
spec 10479 1 10506
mp 1505 10507 4252
mp 3094 10508 4252
mp 3077 10474 10509
intro 10510
intro 10511
gen 10512
gen 10513
intro 10514
gen 10515
gen 10516
mp 3101 10395 10517
intro 10518
intro 6904
intro 10520
gen 10521
gen 10522
gen 10523
mp 3089 10519 10524
intro 10525
imp 940 942
= 52 17
imp 10528 89
imp 1303 10529
imp 10530 89
imp 10531 89
all 10532
imp 10533 89
= 1006 51
imp 10535 89
all 10536
imp 10537 89
imp 10538 89
imp 2471 10539
imp 1004 10540
imp 10541 89
imp 10534 10542
imp 10543 89
imp 10544 89
imp 10527 10545
imp 10546 89
imp 10547 89
imp 1267 10548
imp 10549 89
imp 942 1049
imp 1543 995
imp 10552 89
imp 10553 89
all 10554
imp 10555 89
imp 10556 3066
imp 10557 89
imp 10558 89
imp 10551 10559
imp 10560 89
imp 10561 89
imp 1506 10562
imp 10563 89
imp 2544 1499
all 10565
imp 10564 10566
imp 4402 1545
imp 10568 89
imp 10569 89
all 10570
imp 10571 89
imp 10572 9856
imp 10573 89
imp 10574 89
imp 7008 10575
imp 10576 89
imp 10577 89
imp 7051 10578
imp 10579 89
imp 10580 89
all 10581
imp 10582 89
imp 10583 1037
all 10584
imp 10411 10585
all 10586
imp 7121 89
all 10588
imp 10589 89
imp 10590 1037
all 10591
imp 10432 10592
all 10593
all 10594
spec 1911 127 4252
spec 10595 5 10596
spec 10587 17 10597
spec 10567 51 10598
imp 206 1049
imp 1543 3031
imp 10601 89
imp 10602 89
all 10603
imp 10604 89
= 1417 51
imp 10606 89
all 10607
imp 10608 89
imp 10609 89
imp 207 10610
imp 1416 10611
imp 10612 89
imp 10605 10613
imp 10614 89
imp 10615 89
imp 10600 10616
imp 10617 89
imp 10618 89
imp 1506 10619
imp 10620 89
imp 1303 10621
imp 1416 10622
imp 787 1390
all 10624
all 10625
imp 10626 881
imp 10627 89
imp 10628 89
imp 265 10629
imp 10630 89
imp 10631 89
all 10632
imp 10633 89
imp 10634 89
all 10635
imp 10636 89
imp 1873 3031
imp 10638 89
imp 10639 89
all 10640
imp 10641 89
= 1841 51
imp 10643 89
all 10644
imp 10645 89
imp 10646 89
imp 207 10647
imp 1840 10648
imp 10649 89
imp 10642 10650
imp 10651 89
imp 10652 89
imp 3029 10653
imp 10654 89
imp 10655 89
imp 1858 10656
imp 10657 89
imp 10637 10658
imp 1840 10659
all 10660
spec 3056 127 4252
spec 10661 17 10662
spec 10623 5 10663
mp 1004 10664 4252
mp 1360 10665 4252
mp 10550 10599 10666
spec 10415 1 10667
mp 3077 10668 4252
intro 10669
intro 10670
gen 10671
gen 10672
intro 10673
gen 10674
gen 10675
mp 3084 10526 10676
intro 10677
= 250 51
imp 10679 89
all 10680
imp 10681 89
spec 196 51 4252
imp 739 3182
imp 1004 10684
imp 123 3182
imp 1034 10686
all 10687
spec 140 249 4252
spec 10688 17 10689
spec 10685 51 10690
mp 1091 10691 4252
mp 1047 10692 4252
mp 10682 10683 10693
intro 10694
dne 10695
intro 10696
mp 1048 4252 10697
spec 9846 1 9847
imp 1080 361
imp 1618 361
all 10701
spec 1258 17 4252
= 328 249
imp 10704 89
all 10705
imp 10706 89
imp 3182 361
imp 10707 10708
imp 123 361
imp 332 10710
all 10711
spec 140 51 4252
spec 10712 249 10713
spec 10709 17 10714
spec 117 51 4252
mp 10707 10715 10716
mp 1091 10717 4252
mp 602 10703 10718
spec 10702 5 10719
spec 10700 1 10720
mp 892 10721 4252
mp 361 10699 10722
subst 3183 1 0 4252 7605
mp 9844 10723 10724
intro 10725
mp 206 10726 4252
intro 10727
dne 10728
intro 10729
mp 3029 4252 10730
imp 53 89
imp 892 10732
imp 10733 89
spec 3034 1 4252
mp 892 4252 4252
spec 53 1 4252
mp 53 10736 10737
intro 10738
mp 10734 10735 10739
intro 10740
mp 3036 4252 10741
= 51 17
= 51 1
imp 10744 89
imp 3182 10745
spec 204 51 4252
spec 10746 17 10747
mp 1091 10748 4252
subst 1260 17 51 4252 10207
mp 10743 10749 10750
intro 10751
spec 3027 17 4252
mp 3040 10753 4252
mp 9968 10752 10754
intro 10755
intro 10756
intro 10757
mp 3043 10742 10758
intro 10759
mp 3046 10731 10760
intro 10761
mp 3049 10698 10762
intro 10763
intro 10764
intro 10765
gen 10766
gen 10767
gen 10768
mp 3057 10678 10769
intro 10770
spec 3025 1 4252
spec 3024 51 10772
mp 2229 10773 4252
spec 97 1 4252
mp 97 10774 10775
intro 10776
gen 10777
mp 3028 10771 10778
intro 10779
imp 393 1468
imp 136 10781
spec 229 5 4252
spec 10782 1 10783
imp 207 136
imp 1096 10785
spec 3015 5 4252
spec 10786 1 10787
mp 1599 10788 4252
mp 207 10789 4252
mp 123 10784 10790
spec 3015 1 4252
spec 3014 5 10792
mp 397 10793 4252
mp 2471 10794 4252
mp 219 10791 10795
mp 119 4252 10796
intro 10797
subst 119 0 5 9960 4252
intro 10799
= 48 17
imp 10801 89
all 10802
imp 10803 89
spec 3021 5 4252
subst 525 1 0 4252 4252
mp 10804 10805 10806
mp 940 10800 10807
subst 3183 1 5 10808 7605
mp 119 4252 10809
intro 10810
mp 207 10798 10811
intro 10812
dne 10813
mp 119 4252 10814
intro 10815
subst 1468 0 1 10724 4252
intro 10817
spec 3021 1 4252
subst 397 5 0 4252 4252
mp 3020 10819 10820
mp 206 10818 10821
mp 119 4252 10822
intro 10823
mp 2471 10816 10824
intro 10825
dne 10826
intro 10827
intro 10828
gen 10829
gen 10830
mp 3026 10780 10831
intro 10832
spec 49 1 4252
* 0 5
= 1 10835
refl 48
law 10837
subst 10836 48 5 4252 10838
subst 1468 48 0 10834 10839
mp 940 4252 10840
intro 10841
gen 10842
mp 3019 4252 10843
intro 10844
dne 10845
intro 10846
gen 10847
mp 3022 10833 10848
intro 10849
= 1481 17
imp 10851 89
all 10852
imp 10853 89
= 128 163
imp 10855 89
all 10856
imp 10857 89
= 143 161
imp 10859 89
all 10860
imp 10861 89
= 162 5
imp 10863 89
all 10864
imp 10865 89
imp 10866 739
imp 10862 10867
= 1367 17
imp 10869 89
all 10870
imp 10871 89
= 1367 5
imp 10873 89
all 10874
imp 10875 89
imp 123 10876
imp 10872 10877
all 10878
spec 140 17 4252
spec 10879 70 10880
spec 10868 5 10881
= 143 1461
imp 10883 89
all 10884
imp 10885 89
imp 361 10886
spec 388 17 4252
spec 10887 1 10888
imp 9845 361
imp 112 10890
spec 225 0 4252
spec 10891 1 10892
spec 112 1 4252
mp 112 10893 10894
subst 206 0 1 4252 7136
mp 206 4252 10896
intro 10897
mp 9845 10895 10898
mp 361 10889 10899
mp 10858 10882 10900
= 163 1
imp 10902 10866
spec 125 70 4252
spec 10903 5 10904
mp 1596 10905 4252
mp 10854 10901 10906
intro 10907
* 17 0
mul0 17
law 10910
= 163 370
refl 70
law 10913
subst 10912 1 0 4252 10914
subst 10902 10909 0 10911 10915
= 1 163
subst 10917 70 5 4252 10914
subst 1468 70 0 10916 10918
mp 940 4252 10919
intro 10920
mp 207 10908 10921
mp 132 4252 10922
intro 10923
gen 10924
mp 1598 4252 10925
intro 10926
dne 10927
intro 10928
intro 10929
gen 10930
gen 10931
mp 3016 10850 10932
intro 10933
= 794 208
imp 10935 89
all 10936
spec 213 628 4252
= 0 628
spec 9846 628 9847
imp 4684 3322
= 2684 0
imp 10942 3322
imp 4116 4704
all 10944
all 10945
imp 10946 5299
imp 10947 89
imp 10948 89
imp 265 10949
imp 10950 89
imp 10951 89
all 10952
imp 10953 89
imp 10954 89
all 10955
imp 10956 89
= 64 8548
imp 10958 89
imp 10957 10959
imp 10960 89
imp 10961 89
all 10962
imp 10963 89
imp 10942 89
imp 10965 4736
imp 4729 10966
imp 10967 89
imp 10964 10968
imp 10969 89
imp 10970 89
imp 10943 10971
imp 10972 89
imp 10973 89
imp 10941 10974
imp 10975 89
imp 10976 89
all 10977
imp 10978 89
imp 4679 10979
imp 4752 2625
imp 10981 89
imp 10980 10982
imp 10983 89
imp 3886 3951
all 10985
all 10986
imp 10987 5014
imp 10988 89
imp 10989 89
imp 265 10990
imp 10991 89
imp 10992 89
all 10993
imp 10994 89
imp 10995 89
all 10996
imp 10997 89
imp 10998 361
imp 10984 10999
imp 5263 942
= 8548 0
imp 11002 942
imp 1273 5283
all 11004
all 11005
imp 11006 1292
imp 11007 89
imp 11008 89
imp 265 11009
imp 11010 89
imp 11011 89
all 11012
imp 11013 89
imp 11014 89
all 11015
imp 11016 89
* 2630 2728
= 64 11018
imp 11019 89
imp 11017 11020
imp 11021 89
imp 11022 89
all 11023
imp 11024 89
imp 11002 89
imp 11026 5329
imp 5322 11027
imp 11028 89
imp 11025 11029
imp 11030 89
imp 11031 89
imp 11003 11032
imp 11033 89
imp 11034 89
imp 11001 11035
imp 11036 89
imp 11037 89
all 11038
imp 11039 89
imp 5258 11040
imp 5345 940
imp 11042 89
imp 11041 11043
imp 11044 89
imp 787 2651
all 11046
all 11047
imp 11048 881
imp 11049 89
imp 11050 89
imp 265 11051
imp 11052 89
imp 11053 89
all 11054
imp 11055 89
imp 11056 89
all 11057
imp 11058 89
imp 11059 361
imp 11045 11060
all 11061
= 11018 0
imp 11063 942
* 2635 2630
= 64 11065
imp 11066 89
imp 1303 11067
imp 11068 89
imp 11069 89
all 11070
imp 11071 89
imp 11063 89
imp 11073 1011
imp 1004 11074
imp 11075 89
imp 11072 11076
imp 11077 89
imp 11078 89
imp 11064 11079
imp 11080 89
imp 11081 89
imp 1267 11082
imp 11083 89
imp 11084 89
all 11085
imp 11086 89
imp 1266 11087
imp 11088 1329
imp 11089 89
imp 11090 1255
all 11091
all 11092
spec 1335 7989 4252
spec 11093 827 11094
spec 11062 794 11095
spec 11000 628 11096
mp 2723 11097 4252
mp 2777 11098 4252
mp 2784 10940 11099
refl 628
law 11101
subst 3227 628 0 4252 11102
mp 10939 11100 11103
intro 11104
mp 6541 10938 11105
= 628 1461
* 628 208
* 1461 208
= 11108 11109
* 794 208
* 285 17
* 11112 208
= 11111 11113
= 794 11112
imp 11114 11115
* 827 208
= 11117 236
= 827 5
imp 11118 11119
all 11120
spec 244 628 4252
spec 11121 1461 11122
spec 11116 1 11123
* 11112 1
= 3690 11125
* 794 827
= 11127 1
* 1461 794
= 7669 1
= 2684 1
* 2393 69
* 2434 462
= 11133 1
* 11112 1461
* 621 127
* 11136 11112
= 11137 1
* 794 1461
* 827 11112
= 11140 1
* 5 3529
* 11112 827
= 1 11143
= 11143 1
* 5 142
* 11146 794
* 2193 1
* 17 1417
= 11148 11149
* 163 1
* 127 59
= 11151 11152
all 11153
spec 86 5 4252
spec 11154 142 11155
spec 11150 794 11156
* 1 827
= 11143 11158
* 1 285
= 1417 11160
spec 66 142 4252
spec 11161 5 11162
refl 11129
law 11164
subst 11159 1461 11146 11163 11165
subst 11145 11147 11142 11157 11166
subst 11144 11129 11142 11167 11165
* 794 11146
* 827 2193
= 11170 1
* 794 142
* 5 11172
* 827 285
* 17 11174
= 11175 70
= 3270 11158
spec 66 794 4252
spec 11177 142 11178
refl 11173
law 11180
subst 11176 11172 3529 11179 11181
* 1051 142
* 17 827
* 11184 1
* 17 3270
= 11185 11186
spec 11154 794 11155
spec 11187 142 11188
* 794 5
* 11190 142
* 827 17
* 11192 285
= 11193 11160
spec 11177 5 11178
refl 11191
law 11196
subst 11194 11190 1051 11195 11197
= 1 11193
* 11192 1
* 827 70
= 11200 11201
* 1374 5
* 11203 1
* 1374 59
= 11204 11205
all 11206
spec 86 794 4252
spec 11207 5 11208
spec 11202 142 11209
subst 11199 11191 11169 11210 11197
subst 11171 11191 11183 11198 11211
subst 11171 11183 11173 11189 11212
subst 11171 11173 11142 11182 11213
= 11140 3270
refl 11139
law 11216
subst 11215 1461 11146 11163 11217
subst 11141 11169 11142 11214 11218
subst 11141 11142 11129 11168 11219
* 1 11112
= 11137 11221
+ 1799 794
= 184 11223
imp 11224 89
all 11225
imp 11226 89
imp 11227 3951
all 11228
all 11229
* 794 285
s 11231
+ 11232 1
+ 827 621
s 11234
* 11235 5
s 11236
= 11233 11237
imp 11238 89
all 11239
imp 11240 89
* 1 11237
+ 11242 11231
= 17 11243
imp 11244 89
all 11245
imp 11246 89
imp 11247 89
imp 11241 11248
imp 11249 89
imp 11250 89
imp 11230 11251
imp 11252 89
imp 11253 89
imp 265 11254
imp 11255 89
imp 11256 89
all 11257
imp 11258 89
imp 11259 89
all 11260
imp 11261 89
= 4971 11237
imp 11263 89
all 11264
imp 11265 89
+ 11242 1799
= 17 11267
imp 11268 89
all 11269
imp 11270 89
imp 11271 89
imp 11266 11272
imp 11273 89
imp 11274 89
imp 11230 11275
imp 11276 89
imp 11277 89
imp 265 11278
imp 11279 89
imp 11280 89
all 11281
imp 11282 89
imp 11283 89
all 11284
imp 11285 89
+ 2299 827
= 184 11287
imp 11288 89
all 11289
imp 11290 89
imp 11291 2651
all 11292
all 11293
+ 1374 628
s 11295
* 11296 5
s 11297
= 5111 11298
imp 11299 89
all 11300
imp 11301 89
* 1 11298
+ 11303 2299
= 17 11304
imp 11305 89
all 11306
imp 11307 89
imp 11308 89
imp 11302 11309
imp 11310 89
imp 11311 89
imp 11294 11312
imp 11313 89
imp 11314 89
imp 265 11315
imp 11316 89
imp 11317 89
all 11318
imp 11319 89
imp 11320 89
all 11321
imp 11322 89
= 769 11298
imp 11324 89
all 11325
imp 11326 89
+ 11303 127
= 17 11328
imp 11329 89
all 11330
imp 11331 89
imp 11332 89
imp 11327 11333
imp 11334 89
imp 11335 89
imp 11294 11336
imp 11337 89
imp 11338 89
imp 265 11339
imp 11340 89
imp 11341 89
all 11342
imp 11343 89
imp 11344 89
all 11345
imp 11346 89
= 827 1
imp 11347 11348
imp 11323 11349
+ 2655 1374
= 184 11351
imp 11352 89
all 11353
imp 11354 89
imp 11355 4704
all 11356
all 11357
s 11223
* 11359 5
s 11360
= 323 11361
imp 11362 89
all 11363
imp 11364 89
* 1 11361
+ 11366 142
= 17 11367
imp 11368 89
all 11369
imp 11370 89
imp 11371 89
imp 11365 11372
imp 11373 89
imp 11374 89
imp 11358 11375
imp 11376 89
imp 11377 89
imp 265 11378
imp 11379 89
imp 11380 89
all 11381
imp 11382 89
imp 11383 89
all 11384
imp 11385 89
= 769 11361
imp 11387 89
all 11388
imp 11389 89
+ 11366 127
= 17 11391
imp 11392 89
all 11393
imp 11394 89
imp 11395 89
imp 11390 11396
imp 11397 89
imp 11398 89
imp 11358 11399
imp 11400 89
imp 11401 89
imp 265 11402
imp 11403 89
imp 11404 89
all 11405
imp 11406 89
imp 11407 89
all 11408
imp 11409 89
imp 11410 119
imp 11386 11411
all 11412
imp 5907 982
imp 11414 89
imp 11415 89
imp 265 11416
imp 11417 89
imp 11418 89
all 11419
imp 11420 89
imp 11421 89
all 11422
imp 11423 89
imp 11424 119
imp 5918 11425
all 11426
all 11427
+ 621 127
spec 1365 1374 4252
spec 11428 11429 11430
spec 11413 794 11431
spec 11350 11112 11432
imp 620 2651
all 11434
all 11435
= 5111 6750
imp 11437 89
all 11438
imp 11439 89
+ 6755 2299
= 17 11441
imp 11442 89
all 11443
imp 11444 89
imp 11445 89
imp 11440 11446
imp 11447 89
imp 11448 89
imp 11436 11449
imp 11450 89
imp 11451 89
imp 265 11452
imp 11453 89
imp 11454 89
all 11455
imp 11456 89
imp 11457 89
all 11458
imp 11459 89
imp 4684 1268
imp 2803 1268
imp 2869 4704
all 11463
all 11464
imp 11465 3669
imp 11466 89
imp 11467 89
imp 265 11468
imp 11469 89
imp 11470 89
all 11471
imp 11472 89
imp 11473 89
all 11474
imp 11475 89
imp 11476 2840
imp 11477 89
imp 11478 89
all 11479
imp 11480 89
imp 2846 4736
imp 4729 11482
imp 11483 89
imp 11481 11484
imp 11485 89
imp 11486 89
imp 11462 11487
imp 11488 89
imp 11489 89
imp 11461 11490
imp 11491 89
imp 11492 89
all 11493
imp 11494 89
imp 4679 11495
imp 4752 1049
imp 11497 89
imp 11496 11498
imp 11499 89
imp 4684 2778
imp 4686 2778
imp 2727 4704
all 11503
all 11504
imp 11505 4377
imp 11506 89
imp 11507 89
imp 265 11508
imp 11509 89
imp 11510 89
all 11511
imp 11512 89
imp 11513 89
all 11514
imp 11515 89
imp 11516 4720
imp 11517 89
imp 11518 89
all 11519
imp 11520 89
imp 11521 4739
imp 11522 89
imp 11523 89
imp 11502 11524
imp 11525 89
imp 11526 89
imp 11501 11527
imp 11528 89
imp 11529 89
all 11530
imp 11531 89
imp 4679 11532
imp 4752 2779
imp 11534 89
imp 11533 11535
imp 11536 89
imp 5263 2923
imp 11002 2923
imp 5216 5283
all 11540
all 11541
imp 11542 5545
imp 11543 89
imp 11544 89
imp 265 11545
imp 11546 89
imp 11547 89
all 11548
imp 11549 89
imp 11550 89
all 11551
imp 11552 89
imp 11553 11020
imp 11554 89
imp 11555 89
all 11556
imp 11557 89
imp 11558 11029
imp 11559 89
imp 11560 89
imp 11539 11561
imp 11562 89
imp 11563 89
imp 11538 11564
imp 11565 89
imp 11566 89
all 11567
imp 11568 89
imp 5258 11569
imp 5345 3322
imp 11571 89
imp 11570 11572
imp 11573 89
imp 5263 2719
imp 4793 2719
imp 3886 5283
all 11577
all 11578
imp 11579 5014
imp 11580 89
imp 11581 89
imp 265 11582
imp 11583 89
imp 11584 89
all 11585
imp 11586 89
imp 11587 89
all 11588
imp 11589 89
imp 11590 4796
imp 11591 89
imp 11592 89
all 11593
imp 11594 89
imp 11595 5418
imp 11596 89
imp 11597 89
imp 11576 11598
imp 11599 89
imp 11600 89
imp 11575 11601
imp 11602 89
imp 11603 89
all 11604
imp 11605 89
imp 5258 11606
imp 5345 2778
imp 11608 89
imp 11607 11609
imp 11610 89
imp 5263 940
imp 4686 940
imp 11424 4720
imp 11614 89
imp 11615 89
all 11616
imp 11617 89
imp 4730 5329
imp 5322 11619
imp 11620 89
imp 11618 11621
imp 11622 89
imp 11623 89
imp 11613 11624
imp 11625 89
imp 11626 89
imp 11612 11627
imp 11628 89
imp 11629 89
all 11630
imp 11631 89
imp 5258 11632
imp 5345 206
imp 11634 89
imp 11633 11635
imp 11636 89
= 1374 2293
imp 11637 11638
imp 11611 11639
imp 11574 11640
imp 5509 2803
imp 11063 2803
imp 5462 5529
all 11644
all 11645
imp 11646 7923
imp 11647 89
imp 11648 89
imp 265 11649
imp 11650 89
imp 11651 89
all 11652
imp 11653 89
imp 11654 89
all 11655
imp 11656 89
imp 11657 11067
imp 11658 89
imp 11659 89
all 11660
imp 11661 89
imp 11073 5575
imp 5568 11663
imp 11664 89
imp 11662 11665
imp 11666 89
imp 11667 89
imp 11643 11668
imp 11669 89
imp 11670 89
imp 11642 11671
imp 11672 89
imp 11673 89
all 11674
imp 11675 89
imp 5504 11676
imp 5591 2923
imp 11678 89
imp 11677 11679
imp 11680 89
imp 5509 942
imp 5632 942
imp 1273 5529
all 11684
all 11685
imp 11686 1292
imp 11687 89
imp 11688 89
imp 265 11689
imp 11690 89
imp 11691 89
all 11692
imp 11693 89
imp 11694 89
all 11695
imp 11696 89
imp 11697 5649
imp 11698 89
imp 11699 89
all 11700
imp 11701 89
imp 11702 5658
imp 11703 89
imp 11704 89
imp 11683 11705
imp 11706 89
imp 11707 89
imp 11682 11708
imp 11709 89
imp 11710 89
all 11711
imp 11712 89
imp 5504 11713
imp 5591 940
imp 11715 89
imp 11714 11716
imp 11717 89
imp 5509 940
imp 4793 940
imp 6138 982
imp 11721 89
imp 11722 89
imp 265 11723
imp 11724 89
imp 11725 89
all 11726
imp 11727 89
imp 11728 89
all 11729
imp 11730 89
imp 11731 4796
imp 11732 89
imp 11733 89
all 11734
imp 11735 89
imp 4802 5575
imp 5568 11737
imp 11738 89
imp 11736 11739
imp 11740 89
imp 11741 89
imp 11720 11742
imp 11743 89
imp 11744 89
imp 11719 11745
imp 11746 89
imp 11747 89
all 11748
imp 11749 89
imp 5504 11750
imp 5591 206
imp 11752 89
imp 11751 11753
imp 11754 89
= 1799 8
imp 11755 11756
imp 11718 11757
imp 11681 11758
all 11759
= 11065 0
imp 11761 1049
* 4688 2635
= 64 11763
imp 11764 89
imp 5877 11765
imp 11766 89
imp 11767 89
all 11768
imp 11769 89
imp 11761 89
imp 11771 5815
imp 5808 11772
imp 11773 89
imp 11770 11774
imp 11775 89
imp 11776 89
imp 11762 11777
imp 11778 89
imp 11779 89
imp 5861 11780
imp 11781 89
imp 11782 89
all 11783
imp 11784 89
imp 5757 11785
imp 11786 5902
imp 11787 89
imp 5762 942
imp 5862 942
imp 1273 5782
all 11791
all 11792
imp 11793 1292
imp 11794 89
imp 11795 89
imp 265 11796
imp 11797 89
imp 11798 89
all 11799
imp 11800 89
imp 11801 89
all 11802
imp 11803 89
imp 11804 5879
imp 11805 89
imp 11806 89
all 11807
imp 11808 89
imp 11809 5888
imp 11810 89
imp 11811 89
imp 11790 11812
imp 11813 89
imp 11814 89
imp 11789 11815
imp 11816 89
imp 11817 89
all 11818
imp 11819 89
imp 5757 11820
imp 5831 940
imp 11822 89
imp 11821 11823
imp 11824 89
imp 5762 940
imp 5632 940
imp 7573 982
imp 11828 89
imp 11829 89
imp 265 11830
imp 11831 89
imp 11832 89
all 11833
imp 11834 89
imp 11835 89
all 11836
imp 11837 89
imp 11838 5649
imp 11839 89
imp 11840 89
all 11841
imp 11842 89
imp 5655 5815
imp 5808 11844
imp 11845 89
imp 11843 11846
imp 11847 89
imp 11848 89
imp 11827 11849
imp 11850 89
imp 11851 89
imp 11826 11852
imp 11853 89
imp 11854 89
all 11855
imp 11856 89
imp 5757 11857
imp 5831 206
imp 11859 89
imp 11858 11860
imp 11861 89
imp 11862 2545
imp 11825 11863
imp 11788 11864
all 11865
all 11866
* 4688 142
= 11868 0
imp 11869 1049
* 5267 285
= 64 11871
imp 11872 89
imp 6108 11873
imp 11874 89
imp 11875 89
all 11876
imp 11877 89
imp 11869 89
imp 11879 6046
imp 6039 11880
imp 11881 89
imp 11878 11882
imp 11883 89
imp 11884 89
imp 11870 11885
imp 11886 89
imp 11887 89
imp 6092 11888
imp 11889 89
imp 11890 89
all 11891
imp 11892 89
imp 5987 11893
imp 11894 6133
imp 11895 89
imp 5992 942
imp 6093 942
imp 1273 6013
all 11899
all 11900
imp 11901 1292
imp 11902 89
imp 11903 89
imp 265 11904
imp 11905 89
imp 11906 89
all 11907
imp 11908 89
imp 11909 89
all 11910
imp 11911 89
imp 11912 6110
imp 11913 89
imp 11914 89
all 11915
imp 11916 89
imp 11917 6119
imp 11918 89
imp 11919 89
imp 11898 11920
imp 11921 89
imp 11922 89
imp 11897 11923
imp 11924 89
imp 11925 89
all 11926
imp 11927 89
imp 5987 11928
imp 6062 940
imp 11930 89
imp 11929 11931
imp 11932 89
imp 5992 940
imp 8667 982
imp 11935 89
imp 11936 89
imp 265 11937
imp 11938 89
imp 11939 89
all 11940
imp 11941 89
imp 11942 89
all 11943
imp 11944 89
imp 11945 1305
imp 11946 89
imp 11947 89
all 11948
imp 11949 89
imp 11950 7456
imp 11951 89
imp 11952 89
imp 1859 11953
imp 11954 89
imp 11955 89
imp 11934 11956
imp 11957 89
imp 11958 89
all 11959
imp 11960 89
imp 5987 11961
imp 6062 206
imp 11963 89
imp 11962 11964
imp 11965 89
imp 11966 2545
imp 11933 11967
imp 11896 11968
all 11969
all 11970
all 11971
imp 207 11972
imp 4730 11973
imp 7535 2474
imp 11975 89
imp 11976 89
all 11977
imp 11978 89
imp 2442 7550
imp 7544 11980
imp 11981 89
imp 11979 11982
imp 11983 89
imp 11984 89
imp 2472 11985
imp 11986 89
imp 11987 89
imp 7504 11988
imp 11989 89
imp 11990 89
all 11991
imp 11992 89
imp 7498 11993
imp 11994 7568
imp 11995 89
imp 7503 942
imp 1273 7521
all 11998
all 11999
imp 12000 1292
imp 12001 89
imp 12002 89
imp 265 12003
imp 12004 89
imp 12005 89
all 12006
imp 12007 89
imp 12008 89
all 12009
imp 12010 89
imp 12011 1545
imp 12012 89
imp 12013 89
all 12014
imp 12015 89
imp 1551 7550
imp 7544 12017
imp 12018 89
imp 12016 12019
imp 12020 89
imp 12021 89
imp 2494 12022
imp 12023 89
imp 12024 89
imp 11997 12025
imp 12026 89
imp 12027 89
all 12028
imp 12029 89
imp 7498 12030
imp 7566 940
imp 12032 89
imp 12031 12033
imp 12034 89
imp 7503 940
imp 8962 982
imp 12037 89
imp 12038 89
imp 265 12039
imp 12040 89
imp 12041 89
all 12042
imp 12043 89
imp 12044 89
all 12045
imp 12046 89
imp 12047 1305
imp 12048 89
imp 12049 89
all 12050
imp 12051 89
imp 12052 7553
imp 12053 89
imp 12054 89
imp 1859 12055
imp 12056 89
imp 12057 89
imp 12036 12058
imp 12059 89
imp 12060 89
all 12061
imp 12062 89
imp 7498 12063
imp 7566 206
imp 12065 89
imp 12064 12066
imp 12067 89
imp 12068 2545
imp 12035 12069
imp 11996 12070
all 12071
all 12072
all 12073
imp 207 12074
imp 2471 12075
all 12076
spec 2594 1374 4252
spec 12077 2299 12078
spec 11974 1799 12079
mp 2846 12080 4252
mp 2946 12081 4252
spec 11867 827 12082
spec 11760 621 12083
spec 11641 127 12084
mp 10984 12085 4252
mp 11537 12086 4252
mp 11500 12087 4252
subst 11460 827 11429 12088 4252
mp 11286 11433 12089
imp 1273 3951
all 12091
all 12092
imp 12093 3732
imp 12094 89
imp 12095 89
imp 265 12096
imp 12097 89
imp 12098 89
all 12099
imp 12100 89
imp 12101 89
all 12102
imp 12103 89
* 827 127
s 12105
+ 12106 1
= 12107 11298
imp 12108 89
all 12109
imp 12110 89
+ 11303 12105
= 17 12112
imp 12113 89
all 12114
imp 12115 89
imp 12116 89
imp 12111 12117
imp 12118 89
imp 12119 89
imp 11294 12120
imp 12121 89
imp 12122 89
imp 265 12123
imp 12124 89
imp 12125 89
all 12126
imp 12127 89
imp 12128 89
all 12129
imp 12130 89
imp 2938 12131
imp 787 4704
all 12133
all 12134
imp 12135 881
imp 12136 89
imp 12137 89
imp 265 12138
imp 12139 89
imp 12140 89
all 12141
imp 12142 89
imp 12143 89
all 12144
imp 12145 89
+ 2655 621
= 184 12147
imp 12148 89
all 12149
imp 12150 89
imp 12151 4704
all 12152
all 12153
* 1374 127
s 12155
+ 12156 1
+ 1799 142
s 12158
* 12159 5
s 12160
= 12157 12161
imp 12162 89
all 12163
imp 12164 89
* 1 12161
+ 12166 12155
= 17 12167
imp 12168 89
all 12169
imp 12170 89
imp 12171 89
imp 12165 12172
imp 12173 89
imp 12174 89
imp 12154 12175
imp 12176 89
imp 12177 89
imp 265 12178
imp 12179 89
imp 12180 89
all 12181
imp 12182 89
imp 12183 89
all 12184
imp 12185 89
imp 12146 12186
all 12187
imp 3572 3951
all 12189
all 12190
imp 12191 4931
imp 12192 89
imp 12193 89
imp 265 12194
imp 12195 89
imp 12196 89
all 12197
imp 12198 89
imp 12199 89
all 12200
imp 12201 89
imp 787 5283
all 12203
all 12204
imp 12205 881
imp 12206 89
imp 12207 89
imp 265 12208
imp 12209 89
imp 12210 89
all 12211
imp 12212 89
imp 12213 89
all 12214
imp 12215 89
+ 2728 621
= 184 12217
imp 12218 89
all 12219
imp 12220 89
imp 12221 5283
all 12222
all 12223
+ 2299 142
s 12225
* 12226 5
s 12227
= 1629 12228
imp 12229 89
all 12230
imp 12231 89
* 1 12228
+ 12233 1627
= 17 12234
imp 12235 89
all 12236
imp 12237 89
imp 12238 89
imp 12232 12239
imp 12240 89
imp 12241 89
imp 12224 12242
imp 12243 89
imp 12244 89
imp 265 12245
imp 12246 89
imp 12247 89
all 12248
imp 12249 89
imp 12250 89
all 12251
imp 12252 89
imp 12216 12253
all 12254
all 12255
imp 2838 12256
imp 787 5529
all 12258
all 12259
imp 12260 881
imp 12261 89
imp 12262 89
imp 265 12263
imp 12264 89
imp 12265 89
all 12266
imp 12267 89
imp 12268 89
all 12269
imp 12270 89
imp 1623 5529
all 12272
all 12273
imp 12274 1647
imp 12275 89
imp 12276 89
imp 265 12277
imp 12278 89
imp 12279 89
all 12280
imp 12281 89
imp 12282 89
all 12283
imp 12284 89
imp 12271 12285
all 12286
all 12287
imp 12146 12288
all 12289
spec 1664 1374 4252
spec 12290 621 12291
spec 12257 285 12292
mp 12202 12293 4252
spec 12188 127 12294
spec 12132 17 12295
mp 12104 12296 4252
mp 11262 12090 12297
refl 794
law 12299
subst 3877 794 11112 12298 12300
refl 11135
law 12302
subst 11222 11112 794 12301 12303
subst 11138 11139 11129 11220 12304
* 142 285
* 17 12306
* 5 12307
= 1 11137
* 2193 11146
* 127 621
* 12311 2193
= 12312 1
* 5 12306
* 17 12314
* 285 621
* 17 12316
* 127 12317
= 12318 1
* 10367 12306
* 2203 1
* 17 370
= 12321 12322
spec 11154 17 11155
spec 12323 12306 12324
* 69 12306
* 462 12316
* 1 12316
= 12327 12328
refl 12326
law 12330
subst 12329 69 10367 10370 12331
= 1 12327
* 127 70
= 1698 12334
* 1461 1
* 142 59
= 12336 12337
all 12338
spec 86 17 4252
spec 12339 5 12340
spec 12335 12306 12341
subst 12333 12326 12315 12342 12331
subst 12319 12326 12320 12332 12343
subst 12319 12320 12308 12325 12344
* 285 11146
* 17 12346
* 621 2193
* 127 12348
= 12349 370
= 12348 1
* 5 2393
* 17 2434
= 12353 70
* 1 621
= 1841 12355
spec 66 285 4252
spec 12356 142 12357
refl 12352
law 12359
subst 12354 2393 12306 12358 12360
* 286 142
* 17 621
* 12363 1
* 17 1841
= 12364 12365
spec 11154 285 11155
spec 12366 142 12367
* 2012 142
* 621 17
* 12370 285
= 12371 11160
spec 12356 5 12357
refl 12369
law 12374
subst 12372 2012 286 12373 12375
= 1 12371
* 12370 1
* 621 70
= 12378 12379
* 628 5
* 12381 1
* 628 59
= 12382 12383
all 12384
spec 86 285 4252
spec 12385 5 12386
spec 12380 142 12387
subst 12377 12369 12346 12388 12375
subst 12351 12369 12362 12376 12389
subst 12351 12362 12352 12368 12390
subst 12351 12352 12314 12361 12391
refl 12347
law 12393
subst 12350 12346 12314 12392 12394
* 12311 1
* 127 1841
= 12396 12397
spec 12339 285 12340
spec 12398 11146 12399
subst 12313 12347 12315 12395 12400
subst 12313 12315 12308 12345 12401
* 2193 1461
* 12311 11112
= 12404 12396
refl 12403
law 12406
subst 12405 1461 11146 11163 12407
spec 12356 17 12357
subst 11222 11112 2193 12409 12303
subst 11138 12403 12310 12408 12410
subst 11138 12310 12308 12402 12411
subst 12309 11135 12308 12412 12303
* 12306 10367
* 12316 2203
= 12415 1
* 5 2193
* 142 12417
* 17 12311
* 285 12419
= 12420 1
* 142 2193
* 5 12422
* 285 12311
* 17 12424
= 12425 70
= 12424 1
* 2198 285
* 901 1
* 127 1417
= 12429 12430
spec 12339 142 12340
spec 12431 285 12432
* 161 285
* 1627 621
= 12435 12355
spec 11161 17 11162
refl 12434
law 12438
subst 12436 161 2198 12437 12439
= 1 12435
* 1627 1
* 285 370
= 12442 12443
* 7742 1
* 621 59
= 12445 12446
all 12447
spec 86 142 4252
spec 12448 17 12449
spec 12444 285 12450
subst 12441 12434 12422 12451 12439
subst 12427 12434 12428 12440 12452
subst 12427 12428 12307 12433 12453
refl 12423
law 12455
subst 12426 12422 12307 12454 12456
* 11146 2193
spec 11150 2193 11156
* 1461 2193
* 11112 12311
* 1 12311
= 12461 12462
refl 12460
law 12464
subst 12463 1461 11146 11163 12465
= 1 12461
* 285 70
= 11125 12468
spec 12448 5 12449
spec 12469 2193 12470
subst 12467 12460 12418 12471 12465
subst 12421 12460 12458 12466 12472
subst 12421 12458 12423 12459 12473
subst 12421 12423 12308 12457 12474
* 285 10367
* 142 12476
* 621 2203
* 285 12478
= 12479 1417
= 12478 1
* 5 11112
* 17 11136
= 12483 70
refl 12482
law 12485
subst 12484 11112 2193 12409 12486
* 286 17
spec 12366 17 12367
* 2012 17
* 12370 127
= 12491 1243
refl 12490
law 12493
subst 12492 2012 286 12373 12494
= 1 12491
spec 12380 17 12387
subst 12496 12490 12476 12497 12494
subst 12481 12490 12488 12495 12498
subst 12481 12488 12482 12489 12499
subst 12481 12482 12417 12487 12500
refl 12477
law 12502
subst 12480 12476 12417 12501 12503
* 12316 1
* 285 1841
= 12505 12506
spec 12448 285 12449
spec 12507 10367 12508
subst 12416 12477 12418 12504 12509
subst 12416 12418 12308 12475 12510
* 12306 69
* 12316 462
= 12513 12505
refl 12512
law 12515
subst 12514 69 10367 10370 12516
* 1 462
= 11133 12518
refl 11132
law 12520
subst 12519 2393 12306 12358 12521
subst 11134 12512 12414 12517 12522
subst 11134 12414 12308 12511 12523
subst 11134 12308 11135 12413 12524
subst 11134 11135 11129 12305 12525
= 2684 12518
= 1 2434
= 4952 2655
imp 12529 89
imp 4951 12530
imp 12531 89
imp 12532 89
all 12533
imp 12534 89
imp 4947 12535
imp 12536 89
imp 4943 12537
imp 12538 89
imp 2811 5066
imp 12540 89
imp 12541 89
imp 265 12542
imp 12543 89
imp 12544 89
all 12545
imp 12546 89
imp 12547 89
all 12548
imp 12549 89
imp 2779 206
+ 12381 1
= 12552 2728
imp 12553 89
imp 5086 12554
imp 12555 89
imp 12556 89
all 12557
imp 12558 89
imp 5082 12559
imp 12560 89
imp 12551 12561
imp 12562 89
= 1841 2655
imp 12563 12564
imp 12550 12565
imp 11611 12566
imp 5509 2625
imp 5632 2625
imp 2634 5529
all 12570
all 12571
imp 12572 2672
imp 12573 89
imp 12574 89
imp 265 12575
imp 12576 89
imp 12577 89
all 12578
imp 12579 89
imp 12580 89
all 12581
imp 12582 89
imp 12583 5649
imp 12584 89
imp 12585 89
all 12586
imp 12587 89
imp 12588 5658
imp 12589 89
imp 12590 89
imp 12569 12591
imp 12592 89
imp 12593 89
imp 12568 12594
imp 12595 89
imp 12596 89
all 12597
imp 12598 89
imp 5504 12599
imp 5591 2719
imp 12601 89
imp 12600 12602
imp 12603 89
imp 11505 4353
imp 12605 89
imp 12606 89
imp 265 12607
imp 12608 89
imp 12609 89
all 12610
imp 12611 89
imp 12612 89
all 12613
imp 12614 89
imp 5699 5495
imp 12615 12616
imp 12604 12617
all 12618
imp 5929 5747
imp 5918 12620
imp 5904 12621
all 12622
all 12623
imp 1543 6110
imp 12625 89
imp 12626 89
all 12627
imp 12628 89
imp 6116 1556
imp 1416 12630
imp 12631 89
imp 12629 12632
imp 12633 89
imp 12634 89
imp 6094 12635
imp 12636 89
imp 12637 89
imp 1506 12638
imp 12639 89
imp 12640 89
all 12641
imp 12642 89
imp 1505 12643
imp 12644 1574
imp 12645 89
imp 6160 5977
imp 1360 12647
imp 12646 12648
all 12649
all 12650
all 12651
spec 1594 2299 4252
spec 12652 1374 12653
spec 12624 621 12654
spec 12619 285 12655
spec 12567 142 12656
mp 11537 12657 4252
mp 12202 12658 4252
mp 12539 12659 4252
refl 2393
law 12661
subst 12528 2393 2299 12660 12662
= 2684 5324
= 1146 2299
imp 12665 89
imp 1145 12666
imp 12667 89
imp 12668 89
all 12669
imp 12670 89
imp 602 12671
imp 12672 89
imp 943 12673
imp 12674 89
imp 5263 1507
imp 4686 1507
imp 3572 5283
all 12678
all 12679
imp 12680 3802
imp 12681 89
imp 12682 89
imp 265 12683
imp 12684 89
imp 12685 89
all 12686
imp 12687 89
imp 12688 89
all 12689
imp 12690 89
imp 12691 4720
imp 12692 89
imp 12693 89
all 12694
imp 12695 89
imp 12696 11621
imp 12697 89
imp 12698 89
imp 12677 12699
imp 12700 89
imp 12701 89
imp 12676 12702
imp 12703 89
imp 12704 89
all 12705
imp 12706 89
imp 5258 12707
imp 5345 1268
imp 12709 89
imp 12708 12710
imp 12711 89
imp 2927 3115
imp 12713 89
imp 12714 89
imp 265 12715
imp 12716 89
imp 12717 89
all 12718
imp 12719 89
imp 12720 89
all 12721
imp 12722 89
= 1462 2655
imp 12724 89
imp 1460 12725
imp 12726 89
imp 12727 89
all 12728
imp 12729 89
imp 473 12730
imp 12731 89
imp 10251 12732
imp 12733 89
= 370 2299
imp 12734 12735
imp 12723 12736
imp 12712 12737
imp 5509 2779
imp 2808 5529
all 12740
all 12741
imp 12742 2827
imp 12743 89
imp 12744 89
imp 265 12745
imp 12746 89
imp 12747 89
all 12748
imp 12749 89
imp 12750 89
all 12751
imp 12752 89
imp 12753 4796
imp 12754 89
imp 12755 89
all 12756
imp 12757 89
imp 12758 11739
imp 12759 89
imp 12760 89
imp 8829 12761
imp 12762 89
imp 12763 89
imp 12739 12764
imp 12765 89
imp 12766 89
all 12767
imp 12768 89
imp 5504 12769
imp 5591 1507
imp 12771 89
imp 12770 12772
imp 12773 89
imp 11465 10317
imp 12775 89
imp 12776 89
imp 265 12777
imp 12778 89
imp 12779 89
all 12780
imp 12781 89
imp 12782 89
all 12783
imp 12784 89
imp 4830 5249
imp 12785 12786
imp 12774 12787
all 12788
imp 5877 5649
imp 12790 89
imp 12791 89
all 12792
imp 12793 89
imp 12794 11846
imp 12795 89
imp 12796 89
imp 5633 12797
imp 12798 89
imp 12799 89
imp 5861 12800
imp 12801 89
imp 12802 89
all 12803
imp 12804 89
imp 5757 12805
imp 12806 5902
imp 12807 89
imp 5918 12616
imp 12808 12809
all 12810
all 12811
imp 1543 5879
imp 12813 89
imp 12814 89
all 12815
imp 12816 89
imp 5885 1556
imp 1416 12818
imp 12819 89
imp 12817 12820
imp 12821 89
imp 12822 89
imp 5863 12823
imp 12824 89
imp 12825 89
imp 1506 12826
imp 12827 89
imp 12828 89
all 12829
imp 12830 89
imp 1505 12831
imp 12832 1574
imp 12833 89
imp 1360 12620
imp 12834 12835
all 12836
all 12837
all 12838
spec 1594 1799 4252
spec 12839 1374 12840
spec 12812 127 12841
spec 12789 17 12842
spec 12738 5 12843
mp 11500 12844 4252
mp 12104 12845 4252
mp 12675 12846 4252
subst 10366 69 1799 12847 10372
refl 2627
law 12849
subst 12664 1799 69 12848 12850
subst 12527 2299 2393 12663 12851
subst 11131 11132 11129 12526 12852
= 7670 2684
imp 12854 89
imp 5382 12855
imp 12856 89
imp 12857 89
all 12858
imp 12859 89
imp 5378 12860
imp 12861 89
imp 7668 12862
imp 12863 89
imp 10987 5362
imp 12865 89
imp 12866 89
imp 265 12867
imp 12868 89
imp 12869 89
all 12870
imp 12871 89
imp 12872 89
all 12873
imp 12874 89
imp 2654 7777
imp 12876 89
imp 12877 89
imp 265 12878
imp 12879 89
imp 12880 89
all 12881
imp 12882 89
imp 12883 89
all 12884
imp 12885 89
imp 2625 206
+ 11203 1
= 12888 8548
imp 12889 89
imp 7797 12890
imp 12891 89
imp 12892 89
all 12893
imp 12894 89
imp 7793 12895
imp 12896 89
imp 12887 12897
imp 12898 89
= 3270 2684
imp 12899 12900
imp 12886 12901
imp 11574 12902
= 323 4122
imp 12904 89
all 12905
imp 12906 89
+ 4127 142
= 17 12908
imp 12909 89
all 12910
imp 12911 89
imp 12912 89
imp 12907 12913
imp 12914 89
imp 12915 89
imp 10946 12916
imp 12917 89
imp 12918 89
imp 265 12919
imp 12920 89
imp 12921 89
all 12922
imp 12923 89
imp 12924 89
all 12925
imp 12926 89
= 1128 11018
imp 12928 89
imp 532 12929
imp 12930 89
imp 12931 89
all 12932
imp 12933 89
imp 332 12934
imp 12935 89
imp 1163 12936
imp 12937 89
= 59 8548
imp 12938 12939
imp 12927 12940
imp 11681 12941
all 12942
= 1128 11065
imp 12944 89
imp 532 12945
imp 12946 89
imp 12947 89
all 12948
imp 12949 89
imp 332 12950
imp 12951 89
imp 1163 12952
imp 12953 89
= 59 11018
imp 12954 12955
imp 5918 12956
imp 11788 12957
all 12958
all 12959
= 11763 0
imp 12961 1049
* 5267 4688
= 64 12963
imp 12964 89
imp 1543 12965
imp 12966 89
imp 12967 89
all 12968
imp 12969 89
imp 12961 89
imp 12971 1556
imp 1416 12972
imp 12973 89
imp 12970 12974
imp 12975 89
imp 12976 89
imp 12962 12977
imp 12978 89
imp 12979 89
imp 1506 12980
imp 12981 89
imp 12982 89
all 12983
imp 12984 89
imp 1505 12985
imp 12986 1574
imp 12987 89
= 1128 11763
imp 12989 89
imp 532 12990
imp 12991 89
imp 12992 89
all 12993
imp 12994 89
imp 332 12995
imp 12996 89
imp 1163 12997
imp 12998 89
= 59 11065
imp 12999 13000
imp 1360 13001
imp 12988 13002
all 13003
all 13004
all 13005
spec 1594 2627 4252
spec 13006 1374 13007
spec 12960 827 13008
spec 12943 794 13009
spec 12903 628 13010
mp 10984 13011 4252
mp 12875 13012 4252
mp 12864 13013 4252
subst 11130 2627 11129 12853 13014
= 1 7669
* 628 794
spec 11177 628 11178
refl 2789
law 13019
subst 13016 2789 13017 13018 13020
subst 11128 2789 11129 13015 13021
subst 11126 794 208 4252 13022
mp 11110 11124 13023
mp 11107 4252 13024
intro 13025
gen 13026
mp 10937 11106 13027
intro 13028
dne 13029
mp 2991 4252 13030
intro 13031
= 1 1461
= 1006 0
= 1481 2299
imp 13035 89
imp 1145 13036
imp 13037 89
imp 13038 89
all 13039
imp 13040 89
imp 602 13041
imp 13042 89
imp 1480 13043
imp 13044 89
imp 13045 206
imp 12104 13046
imp 11500 13047
imp 2923 13048
imp 2927 3854
imp 13050 89
imp 13051 89
imp 265 13052
imp 13053 89
imp 13054 89
all 13055
imp 13056 89
imp 13057 89
all 13058
imp 13059 89
imp 4781 206
imp 13060 13061
imp 12712 13062
imp 2803 13063
all 13064
imp 5647 4796
imp 13066 89
imp 13067 89
all 13068
imp 13069 89
imp 13070 11739
imp 13071 89
imp 13072 89
imp 4794 13073
imp 13074 89
imp 13075 89
imp 5631 13076
imp 13077 89
imp 13078 89
all 13079
imp 13080 89
imp 5504 13081
imp 13082 5672
imp 13083 89
imp 4830 206
imp 5688 13085
imp 13084 13086
imp 4686 13087
all 13088
all 13089
imp 1543 5649
imp 13091 89
imp 13092 89
all 13093
imp 13094 89
imp 5655 1556
imp 1416 13096
imp 13097 89
imp 13095 13098
imp 13099 89
imp 13100 89
imp 5633 13101
imp 13102 89
imp 13103 89
imp 1506 13104
imp 13105 89
imp 13106 89
all 13107
imp 13108 89
imp 1505 13109
imp 13110 1574
imp 13111 89
imp 5699 206
imp 1360 13113
imp 13112 13114
imp 4793 13115
all 13116
all 13117
all 13118
spec 2603 1374 4252
spec 13119 827 13120
spec 13090 17 13121
spec 13065 5 13122
spec 13049 1 13123
mp 3322 13124 4252
mp 2965 13125 4252
mp 2979 13126 4252
mp 2990 13127 4252
subst 3183 1 0 13128 7605
mul0 127
law 13130
subst 13034 0 1 13129 13131
refl 370
law 13133
subst 13033 370 0 13132 13134
= 7989 0
imp 2719 206
* 827 5
+ 13138 1
= 13139 2684
imp 13140 89
imp 5382 13141
imp 13142 89
imp 13143 89
all 13144
imp 13145 89
imp 5378 13146
imp 13147 89
imp 13137 13148
imp 13149 89
imp 13150 206
imp 12875 13151
imp 10984 13152
imp 2628 13153
= 323 2658
imp 13155 89
all 13156
imp 13157 89
+ 2663 142
= 17 13159
imp 13160 89
all 13161
imp 13162 89
imp 13163 89
imp 13158 13164
imp 13165 89
imp 13166 89
imp 2654 13167
imp 13168 89
imp 13169 89
imp 265 13170
imp 13171 89
imp 13172 89
all 13173
imp 13174 89
imp 13175 89
all 13176
imp 13177 89
= 1128 8548
imp 13179 89
imp 532 13180
imp 13181 89
imp 13182 89
all 13183
imp 13184 89
imp 332 13185
imp 13186 89
imp 1163 13187
imp 13188 89
imp 13189 206
imp 13178 13190
imp 11574 13191
imp 10942 13192
all 13193
imp 11063 1049
imp 5647 11067
imp 13196 89
imp 13197 89
all 13198
imp 13199 89
imp 13200 11665
imp 13201 89
imp 13202 89
imp 13195 13203
imp 13204 89
imp 13205 89
imp 5631 13206
imp 13207 89
imp 13208 89
all 13209
imp 13210 89
imp 5504 13211
imp 13212 5672
imp 13213 89
imp 12938 206
imp 5688 13215
imp 13214 13216
imp 11002 13217
all 13218
all 13219
imp 1543 11765
imp 13221 89
imp 13222 89
all 13223
imp 13224 89
imp 11771 1556
imp 1416 13226
imp 13227 89
imp 13225 13228
imp 13229 89
imp 13230 89
imp 11762 13231
imp 13232 89
imp 13233 89
imp 1506 13234
imp 13235 89
imp 13236 89
all 13237
imp 13238 89
imp 1505 13239
imp 13240 1574
imp 13241 89
imp 12954 206
imp 1360 13243
imp 13242 13244
imp 11063 13245
all 13246
all 13247
all 13248
spec 2603 7989 4252
spec 13249 827 13250
spec 13220 794 13251
spec 13194 628 13252
spec 13154 621 13253
= 4731 0
refl 1374
law 13256
subst 4099 1374 0 4252 13257
mul0 1799
law 13259
subst 13255 0 1374 13258 13260
mp 13136 13254 13261
mp 2723 13262 4252
mp 2777 13263 4252
mp 2801 13264 4252
subst 7263 0 370 13135 13265
mp 2991 4252 13266
intro 13267
mp 3345 13032 13268
intro 13269
dne 13270
mp 2991 4252 13271
intro 13272
= 7743 2655
imp 13274 89
imp 4951 13275
imp 13276 89
imp 13277 89
all 13278
imp 13279 89
imp 4947 13280
imp 13281 89
imp 7741 13282
imp 13283 89
imp 13284 206
imp 12202 13285
imp 11537 13286
imp 2803 13287
imp 2811 7883
imp 13289 89
imp 13290 89
imp 265 13291
imp 13292 89
imp 13293 89
all 13294
imp 13295 89
imp 13296 89
all 13297
imp 13298 89
imp 13299 13085
imp 11611 13300
imp 4686 13301
all 13302
imp 5688 13113
imp 5674 13304
imp 4793 13305
all 13306
all 13307
imp 5929 206
imp 1360 13309
imp 12834 13310
imp 5632 13311
all 13312
all 13313
all 13314
spec 2603 1799 4252
spec 13315 827 13316
spec 13308 285 13317
spec 13303 142 13318
spec 13288 127 13319
mp 2923 13320 4252
mp 2865 13321 4252
mp 2901 13322 4252
mp 2921 13323 4252
refl 127
law 13325
subst 1499 127 0 13324 13326
subst 1764 0 127 13327 10834
subst 13033 370 0 13328 13134
* 1 1799
= 13330 0
refl 1799
law 13332
subst 4188 1799 0 4252 13333
spec 49 1374 4252
subst 13331 0 1799 13334 13335
mp 13136 13254 13336
mp 2723 13337 4252
mp 2777 13338 4252
mp 2801 13339 4252
subst 7263 0 370 13329 13340
mp 2991 4252 13341
intro 13342
mp 2946 13273 13343
intro 13344
dne 13345
intro 13346
intro 13347
intro 13348
intro 13349
intro 13350
intro 13351
intro 13352
intro 13353
intro 13354
gen 13355
gen 13356
gen 13357
gen 13358
gen 13359
gen 13360
gen 13361
gen 13362
gen 13363
gen 13364
gen 13365
gen 13366
mp 3012 10934 13367
intro 13368
imp 1303 361
imp 6491 13370
imp 2368 6535
imp 13372 89
imp 13373 89
all 13374
imp 13375 89
imp 13376 6544
imp 13377 89
imp 13378 89
imp 9927 13379
imp 13380 89
imp 13381 89
imp 2354 13382
imp 13383 89
imp 13384 89
all 13385
imp 13386 89
imp 2568 13387
imp 13388 2577
imp 13389 89
imp 10637 361
imp 13390 13391
all 13392
imp 2719 942
imp 1303 4436
imp 13395 89
imp 13396 89
all 13397
imp 13398 89
imp 4442 1011
imp 1004 13400
imp 13401 89
imp 13399 13402
imp 13403 89
imp 13404 89
imp 13394 13405
imp 13406 89
imp 13407 89
imp 1267 13408
imp 13409 89
imp 13410 89
all 13411
imp 13412 89
imp 1266 13413
imp 13414 1329
imp 13415 89
imp 13416 1255
all 13417
all 13418
spec 1335 142 4252
spec 13419 127 13420
spec 13393 17 13421
spec 13371 5 13422
mp 1576 13423 4252
mp 1360 13424 4252
mp 332 9848 13425
mp 9843 13426 9960
intro 13427
mp 2471 9842 13428
* 0 208
= 236 13430
= 235 13430
imp 13432 942
spec 9973 0 9974
spec 13433 1 13434
= 70 48
* 0 17
* 0 127
= 1 13438
spec 49 17 4252
refl 13437
law 13441
subst 13439 13437 0 13440 13442
subst 5203 0 13437 13443 4252
= 1146 621
imp 13445 89
imp 1145 13446
imp 13447 89
imp 13448 89
all 13449
imp 13450 89
imp 602 13451
imp 13452 89
imp 943 13453
imp 13454 89
= 1462 628
imp 13456 89
imp 1460 13457
imp 13458 89
imp 13459 89
all 13460
imp 13461 89
imp 473 13462
imp 13463 89
imp 10251 13464
imp 13465 89
= 370 621
imp 13466 13467
imp 3126 13468
imp 6560 13469
imp 3634 2779
imp 2719 2779
imp 10057 4436
imp 13473 89
imp 13474 89
all 13475
imp 13476 89
imp 13477 6609
imp 13478 89
imp 13479 89
imp 13472 13480
imp 13481 89
imp 13482 89
imp 13471 13483
imp 13484 89
imp 13485 89
all 13486
imp 13487 89
imp 2292 13488
imp 3711 1507
imp 13490 89
imp 13489 13491
imp 13492 89
imp 6453 10317
imp 13494 89
imp 13495 89
imp 265 13496
imp 13497 89
imp 13498 89
all 13499
imp 13500 89
imp 13501 89
all 13502
imp 13503 89
imp 13504 6648
imp 13493 13505
all 13506
imp 3337 4464
imp 13508 89
imp 13509 89
all 13510
imp 13511 89
imp 4470 3275
imp 3268 13513
imp 13514 89
imp 13512 13515
imp 13516 89
imp 13517 89
imp 6653 13518
imp 13519 89
imp 13520 89
imp 3321 13521
imp 13522 89
imp 13523 89
all 13524
imp 13525 89
imp 3233 13526
imp 13527 3362
imp 13528 89
imp 3375 6687
imp 13529 13530
all 13531
all 13532
imp 1543 3339
imp 13534 89
imp 13535 89
all 13536
imp 13537 89
imp 3345 1556
imp 1416 13539
imp 13540 89
imp 13538 13541
imp 13542 89
imp 13543 89
imp 3323 13544
imp 13545 89
imp 13546 89
imp 1506 13547
imp 13548 89
imp 13549 89
all 13550
imp 13551 89
imp 1505 13552
imp 13553 1574
imp 13554 89
imp 3386 3223
imp 1360 13556
imp 13555 13557
all 13558
all 13559
all 13560
spec 1594 285 4252
spec 13561 142 13562
spec 13533 127 13563
spec 13507 17 13564
spec 13470 5 13565
mp 6491 13566 4252
mp 6502 13567 4252
mp 13455 13568 4252
subst 9979 285 13437 13444 13569
subst 9978 69 13437 13570 10373
subst 13436 17 208 4252 13571
mp 13431 13435 13572
mp 940 4252 13573
intro 13574
gen 13575
mp 9841 13429 13576
intro 13577
dne 13578
intro 13579
intro 13580
intro 13581
intro 13582
gen 13583
gen 13584
gen 13585
gen 13586
gen 13587
mp 2604 13369 13588
intro 13589
= 1 18
= 13 0
mp 2576 4252 4252
intro 13593
intro 13594
mp 2578 4252 13595
intro 13596
dne 13597
mp 2570 13598 4252
subst 1037 5 0 13599 6839
= 2 0
mp 2581 4252 4252
intro 13602
intro 13603
mp 2583 4252 13604
intro 13605
dne 13606
mp 2570 13607 4252
subst 3183 1 0 13608 7605
add0 0
law 13610
subst 13601 0 1 13609 13611
subst 13592 0 5 13600 13612
refl 8
law 13614
subst 13591 8 0 13613 13615
mp 2571 4252 4252
intro 13617
intro 13618
mp 2573 4252 13619
intro 13620
dne 13621
mp 2570 13622 4252
subst 3387 0 8 13616 13623
mp 2545 4252 13624
intro 13625
= 2434 0
imp 13627 1268
= 64 5087
imp 13629 89
imp 3680 13630
imp 13631 89
imp 13632 89
all 13633
imp 13634 89
imp 13627 89
imp 13636 3695
imp 3222 13637
imp 13638 89
imp 13635 13639
imp 13640 89
imp 13641 89
imp 13628 13642
imp 13643 89
imp 13644 89
imp 3635 13645
imp 13646 89
imp 13647 89
all 13648
imp 13649 89
imp 6601 6466
imp 13651 89
imp 13652 89
all 13653
imp 13654 89
imp 13655 7059
imp 13656 89
imp 13657 89
imp 7027 13658
imp 13659 89
imp 13660 89
imp 6587 13661
imp 13662 89
imp 13663 89
all 13664
imp 13665 89
= 127 25
imp 10583 13667
imp 13666 13668
imp 13650 13669
= 5087 0
imp 13671 1507
= 64 2789
imp 13673 89
imp 3813 13674
imp 13675 89
imp 13676 89
all 13677
imp 13678 89
imp 13671 89
imp 13680 3275
imp 3268 13681
imp 13682 89
imp 13679 13683
imp 13684 89
imp 13685 89
imp 13672 13686
imp 13687 89
imp 13688 89
imp 3784 13689
imp 13690 89
imp 13691 89
all 13692
imp 13693 89
imp 9899 6535
imp 13695 89
imp 13696 89
all 13697
imp 13698 89
imp 6541 3275
imp 3268 13700
imp 13701 89
imp 13699 13702
imp 13703 89
imp 13704 89
imp 9927 13705
imp 13706 89
imp 13707 89
imp 9884 13708
imp 13709 89
imp 13710 89
all 13711
imp 13712 89
= 142 8
imp 10122 13714
imp 13713 13715
imp 13694 13716
all 13717
= 2789 0
imp 13719 1049
= 64 7669
imp 13721 89
imp 3965 13722
imp 13723 89
imp 13724 89
all 13725
imp 13726 89
imp 13719 89
imp 13728 3980
imp 2608 13729
imp 13730 89
imp 13727 13731
imp 13732 89
imp 13733 89
imp 13720 13734
imp 13735 89
imp 13736 89
imp 3933 13737
imp 13738 89
imp 13739 89
all 13740
imp 13741 89
imp 3932 942
imp 12093 1292
imp 13744 89
imp 13745 89
imp 265 13746
imp 13747 89
imp 13748 89
all 13749
imp 13750 89
imp 13751 89
all 13752
imp 13753 89
imp 13754 4436
imp 13755 89
imp 13756 89
all 13757
imp 13758 89
imp 13759 7206
imp 13760 89
imp 13761 89
imp 13394 13762
imp 13763 89
imp 13764 89
imp 13743 13765
imp 13766 89
imp 13767 89
all 13768
imp 13769 89
imp 7198 6535
imp 13771 89
imp 13772 89
all 13773
imp 13774 89
imp 13775 10288
imp 13776 89
imp 13777 89
imp 6805 13778
imp 13779 89
imp 13780 89
imp 7187 13781
imp 13782 89
imp 13783 89
all 13784
imp 13785 89
imp 13786 2545
imp 13770 13787
imp 13742 13788
all 13789
all 13790
= 5383 0
imp 13792 1049
* 1374 285
= 64 13794
imp 13795 89
imp 2938 13796
imp 13797 89
imp 13798 89
all 13799
imp 13800 89
imp 13792 89
imp 13802 2702
imp 2695 13803
imp 13804 89
imp 13801 13805
imp 13806 89
imp 13807 89
imp 13793 13808
imp 13809 89
imp 13810 89
imp 2922 13811
imp 13812 89
imp 13813 89
all 13814
imp 13815 89
imp 2624 942
imp 2625 942
imp 7326 1292
imp 13819 89
imp 13820 89
imp 265 13821
imp 13822 89
imp 13823 89
all 13824
imp 13825 89
imp 13826 89
all 13827
imp 13828 89
imp 13829 4464
imp 13830 89
imp 13831 89
all 13832
imp 13833 89
imp 4470 2702
imp 2695 13835
imp 13836 89
imp 13834 13837
imp 13838 89
imp 13839 89
imp 13818 13840
imp 13841 89
imp 13842 89
imp 13817 13843
imp 13844 89
imp 13845 89
all 13846
imp 13847 89
imp 10166 1305
imp 13849 89
imp 13850 89
all 13851
imp 13852 89
imp 1311 2702
imp 2695 13854
imp 13855 89
imp 13853 13856
imp 13857 89
imp 13858 89
imp 1859 13859
imp 13860 89
imp 13861 89
imp 10155 13862
imp 13863 89
imp 13864 89
all 13865
imp 13866 89
imp 13867 2545
imp 13848 13868
imp 13816 13869
all 13870
all 13871
all 13872
imp 207 13873
imp 1551 13874
imp 2292 13875
imp 4718 2474
imp 13877 89
imp 13878 89
all 13879
imp 13880 89
imp 2442 4736
imp 4729 13882
imp 13883 89
imp 13881 13884
imp 13885 89
imp 13886 89
imp 2472 13887
imp 13888 89
imp 13889 89
imp 4685 13890
imp 13891 89
imp 13892 89
all 13893
imp 13894 89
imp 4684 942
imp 1273 4704
all 13897
all 13898
imp 13899 1292
imp 13900 89
imp 13901 89
imp 265 13902
imp 13903 89
imp 13904 89
all 13905
imp 13906 89
imp 13907 89
all 13908
imp 13909 89
imp 13910 1545
imp 13911 89
imp 13912 89
all 13913
imp 13914 89
imp 1551 4736
imp 4729 13916
imp 13917 89
imp 13915 13918
imp 13919 89
imp 13920 89
imp 2494 13921
imp 13922 89
imp 13923 89
imp 13896 13924
imp 13925 89
imp 13926 89
all 13927
imp 13928 89
imp 4684 940
imp 5677 982
imp 13931 89
imp 13932 89
imp 265 13933
imp 13934 89
imp 13935 89
all 13936
imp 13937 89
imp 13938 89
all 13939
imp 13940 89
imp 13941 1305
imp 13942 89
imp 13943 89
all 13944
imp 13945 89
imp 1311 4736
imp 4729 13947
imp 13948 89
imp 13946 13949
imp 13950 89
imp 13951 89
imp 1859 13952
imp 13953 89
imp 13954 89
imp 13930 13955
imp 13956 89
imp 13957 89
all 13958
imp 13959 89
imp 13960 2545
imp 13929 13961
imp 13895 13962
all 13963
all 13964
all 13965
imp 207 13966
imp 2471 13967
imp 3233 13968
all 13969
spec 2556 285 4252
spec 13970 142 13971
spec 13876 127 13972
mp 2568 13973 4252
mp 1311 13974 4252
mp 1092 13975 4252
spec 13791 17 13976
spec 13718 5 13977
spec 13670 1 13978
mp 2569 4252 4252
intro 13980
intro 13981
mp 2573 4252 13982
intro 13983
dne 13984
mp 2568 13985 4252
mp 2493 13979 13986
mp 2575 4252 4252
intro 13988
intro 13989
mp 2578 4252 13990
intro 13991
dne 13992
mp 2568 13993 4252
mp 2513 13987 13994
mp 2580 4252 4252
intro 13996
intro 13997
mp 2583 4252 13998
intro 13999
dne 14000
mp 2568 14001 4252
mp 2544 13995 14002
mp 2545 4252 14003
intro 14004
mp 2570 13626 14005
intro 14006
dne 14007
intro 14008
intro 14009
intro 14010
gen 14011
gen 14012
gen 14013
intro 14014
intro 14015
gen 14016
gen 14017
gen 14018
mp 2595 13590 14019
intro 14020
= 127 18
imp 3634 942
imp 4581 1292
imp 14024 89
imp 14025 89
imp 265 14026
imp 14027 89
imp 14028 89
all 14029
imp 14030 89
imp 14031 89
all 14032
imp 14033 89
imp 14034 1545
imp 14035 89
imp 14036 89
all 14037
imp 14038 89
imp 14039 9856
imp 14040 89
imp 14041 89
imp 2494 14042
imp 14043 89
imp 14044 89
imp 14023 14045
imp 14046 89
imp 14047 89
all 14048
= 142 2390
imp 13719 940
imp 7198 13722
imp 14052 89
imp 14053 89
all 14054
imp 14055 89
imp 14056 13731
imp 14057 89
imp 14058 89
imp 14051 14059
imp 14060 89
imp 14061 89
imp 7187 14062
imp 14063 89
imp 14064 89
all 14065
imp 14066 89
+ 142 127
= 1 14068
imp 14067 14069
imp 3634 2391
imp 13627 2391
imp 2400 3653
all 14073
all 14074
imp 14075 2421
imp 14076 89
imp 14077 89
imp 265 14078
imp 14079 89
imp 14080 89
all 14081
imp 14082 89
imp 14083 89
all 14084
imp 14085 89
= 2433 5087
imp 14087 89
imp 14086 14088
imp 14089 89
imp 14090 89
all 14091
imp 14092 89
= 3690 69
imp 14094 89
all 14095
imp 14096 89
imp 14097 89
imp 13636 14098
imp 3222 14099
imp 14100 89
imp 14093 14101
imp 14102 89
imp 14103 89
imp 14072 14104
imp 14105 89
imp 14106 89
imp 14071 14107
imp 14108 89
= 14068 0
imp 3238 14110
imp 13671 14110
+ 1374 827
= 184 14113
imp 14114 89
all 14115
imp 14116 89
imp 14117 2744
all 14118
all 14119
+ 794 628
s 14121
* 14122 5
s 14123
= 769 14124
imp 14125 89
all 14126
imp 14127 89
* 1 14124
+ 14129 127
= 17 14130
imp 14131 89
all 14132
imp 14133 89
imp 14134 89
imp 14128 14135
imp 14136 89
imp 14137 89
imp 14120 14138
imp 14139 89
imp 14140 89
imp 265 14141
imp 14142 89
imp 14143 89
all 14144
imp 14145 89
imp 14146 89
all 14147
imp 14148 89
imp 14149 13674
imp 14150 89
imp 14151 89
all 14152
imp 14153 89
imp 14154 13683
imp 14155 89
imp 14156 89
imp 14112 14157
imp 14158 89
imp 14159 89
imp 14111 14160
imp 14161 89
= 7669 0
imp 14163 940
= 64 7798
imp 14165 89
imp 10166 14166
imp 14167 89
imp 14168 89
all 14169
imp 14170 89
imp 14163 89
imp 14172 2702
imp 2695 14173
imp 14174 89
imp 14171 14175
imp 14176 89
imp 14177 89
imp 14164 14178
imp 14179 89
imp 14180 89
imp 10155 14181
imp 14182 89
imp 14183 89
all 14184
imp 14185 89
+ 285 142
= 1 14187
imp 14186 14188
all 14189
imp 14162 14190
= 7798 0
imp 14192 940
= 64 7989
imp 14194 89
imp 13941 14195
imp 14196 89
imp 14197 89
all 14198
imp 14199 89
imp 14192 89
imp 14201 4736
imp 4729 14202
imp 14203 89
imp 14200 14204
imp 14205 89
imp 14206 89
imp 14193 14207
imp 14208 89
imp 14209 89
imp 13930 14210
imp 14211 89
imp 14212 89
all 14213
imp 14214 89
imp 14215 1037
all 14216
imp 14064 14217
all 14218
imp 11424 1305
imp 14220 89
imp 14221 89
all 14222
imp 14223 89
imp 1311 5329
imp 5322 14225
imp 14226 89
imp 14224 14227
imp 14228 89
imp 14229 89
imp 1859 14230
imp 14231 89
imp 14232 89
imp 11612 14233
imp 14234 89
imp 14235 89
all 14236
imp 14237 89
imp 14238 1037
all 14239
imp 10182 14240
all 14241
all 14242
spec 1911 628 4252
spec 14243 2434 14244
spec 14219 2390 14245
spec 14191 59 14246
= 1405 628
imp 14248 89
imp 6601 14249
imp 14250 89
imp 14251 89
all 14252
imp 14253 89
= 3690 17
imp 14255 89
all 14256
imp 14257 89
imp 14258 89
imp 6472 14259
imp 3222 14260
imp 14261 89
imp 14254 14262
imp 14263 89
imp 14264 89
imp 7027 14265
imp 14266 89
imp 14267 89
imp 6587 14268
imp 14269 89
imp 3238 1268
imp 2778 1268
imp 2872 3669
imp 14273 89
imp 14274 89
imp 265 14275
imp 14276 89
imp 14277 89
all 14278
imp 14279 89
imp 14280 89
all 14281
imp 14282 89
= 1243 794
imp 14284 89
imp 14283 14285
imp 14286 89
imp 14287 89
all 14288
imp 14289 89
imp 6541 7082
imp 3268 14291
imp 14292 89
imp 14290 14293
imp 14294 89
imp 14295 89
imp 14272 14296
imp 14297 89
imp 14298 89
imp 14271 14299
imp 14300 89
imp 3337 6466
imp 14302 89
imp 14303 89
all 14304
imp 14305 89
imp 14306 9907
imp 14307 89
imp 14308 89
imp 7027 14309
imp 14310 89
imp 14311 89
imp 3321 14312
imp 14313 89
* 1 163
= 14315 2789
imp 14316 89
imp 14149 14317
imp 14318 89
imp 14319 89
all 14320
imp 14321 89
= 3270 163
imp 14323 89
all 14324
imp 14325 89
imp 14326 89
imp 13680 14327
imp 3268 14328
imp 14329 89
imp 14322 14330
imp 14331 89
imp 14332 89
imp 14112 14333
imp 14334 89
imp 14335 89
imp 14111 14336
imp 14337 89
imp 14314 14338
imp 14301 14339
imp 6472 14340
imp 6541 14341
imp 3927 14342
imp 3932 1507
imp 2719 1507
imp 12191 3802
imp 14346 89
imp 14347 89
imp 265 14348
imp 14349 89
imp 14350 89
all 14351
imp 14352 89
imp 14353 89
all 14354
imp 14355 89
= 1405 827
imp 14357 89
imp 14356 14358
imp 14359 89
imp 14360 89
all 14361
imp 14362 89
= 3975 17
imp 14364 89
all 14365
imp 14366 89
imp 14367 89
imp 4442 14368
imp 2608 14369
imp 14370 89
imp 14363 14371
imp 14372 89
imp 14373 89
imp 14345 14374
imp 14375 89
imp 14376 89
imp 14344 14377
imp 14378 89
imp 4554 6535
imp 14380 89
imp 14381 89
all 14382
imp 14383 89
imp 14384 10288
imp 14385 89
imp 14386 89
imp 14272 14387
imp 14388 89
imp 14389 89
imp 4539 14390
imp 14391 89
= 14187 0
imp 3932 14393
imp 13719 14393
+ 1799 1374
= 184 14396
imp 14397 89
all 14398
imp 14399 89
imp 14400 3951
all 14401
all 14402
s 2396
* 14404 5
s 14405
= 769 14406
imp 14407 89
all 14408
imp 14409 89
* 1 14406
+ 14411 127
= 17 14412
imp 14413 89
all 14414
imp 14415 89
imp 14416 89
imp 14410 14417
imp 14418 89
imp 14419 89
imp 14403 14420
imp 14421 89
imp 14422 89
imp 265 14423
imp 14424 89
imp 14425 89
all 14426
imp 14427 89
imp 14428 89
all 14429
imp 14430 89
= 2433 7669
imp 14432 89
imp 14431 14433
imp 14434 89
imp 14435 89
all 14436
imp 14437 89
= 3975 69
imp 14439 89
all 14440
imp 14441 89
imp 14442 89
imp 13728 14443
imp 2608 14444
imp 14445 89
imp 14438 14446
imp 14447 89
imp 14448 89
imp 14395 14449
imp 14450 89
imp 14451 89
imp 14394 14452
imp 14453 89
imp 14392 14454
imp 14379 14455
imp 6541 14456
imp 4442 14457
imp 2619 14458
all 14459
imp 2625 2779
= 1405 1374
imp 14462 89
imp 2838 14463
imp 14464 89
imp 14465 89
all 14466
imp 14467 89
= 2697 17
imp 14469 89
all 14470
imp 14471 89
imp 14472 89
imp 4470 14473
imp 2695 14474
imp 14475 89
imp 14468 14476
imp 14477 89
imp 14478 89
imp 14461 14479
imp 14480 89
imp 14481 89
imp 2802 14482
imp 14483 89
imp 13829 4436
imp 14485 89
imp 14486 89
all 14487
imp 14488 89
imp 14489 10339
imp 14490 89
imp 14491 89
imp 13394 14492
imp 14493 89
imp 14494 89
imp 13817 14495
imp 14496 89
+ 621 17
= 14498 0
imp 2624 14499
imp 14163 14499
+ 2299 794
= 184 14502
imp 14503 89
all 14504
imp 14505 89
imp 14506 2651
all 14507
all 14508
+ 1374 621
s 14510
* 14511 5
s 14512
= 769 14513
imp 14514 89
all 14515
imp 14516 89
* 1 14513
+ 14518 127
= 17 14519
imp 14520 89
all 14521
imp 14522 89
imp 14523 89
imp 14517 14524
imp 14525 89
imp 14526 89
imp 14509 14527
imp 14528 89
imp 14529 89
imp 265 14530
imp 14531 89
imp 14532 89
all 14533
imp 14534 89
imp 14535 89
all 14536
imp 14537 89
= 2433 7798
imp 14539 89
imp 14538 14540
imp 14541 89
imp 14542 89
all 14543
imp 14544 89
= 2697 69
imp 14546 89
all 14547
imp 14548 89
imp 14549 89
imp 14172 14550
imp 2695 14551
imp 14552 89
imp 14545 14553
imp 14554 89
imp 14555 89
imp 14501 14556
imp 14557 89
imp 14558 89
imp 14500 14559
imp 14560 89
imp 14497 14561
imp 14484 14562
imp 4442 14563
imp 4470 14564
imp 4679 14565
all 14566
all 14567
= 1405 1799
imp 14569 89
imp 4718 14570
imp 14571 89
imp 14572 89
all 14573
imp 14574 89
= 4731 17
imp 14576 89
all 14577
imp 14578 89
imp 14579 89
imp 3345 14580
imp 4729 14581
imp 14582 89
imp 14575 14583
imp 14584 89
imp 14585 89
imp 3323 14586
imp 14587 89
imp 14588 89
imp 4685 14589
imp 14590 89
imp 13910 4464
imp 14592 89
imp 14593 89
all 14594
imp 14595 89
imp 4470 4736
imp 4729 14597
imp 14598 89
imp 14596 14599
imp 14600 89
imp 14601 89
imp 13818 14602
imp 14603 89
imp 14604 89
imp 13896 14605
imp 14606 89
imp 4684 2391
imp 14192 2391
imp 2400 4704
all 14610
all 14611
imp 14612 2421
imp 14613 89
imp 14614 89
imp 265 14615
imp 14616 89
imp 14617 89
all 14618
imp 14619 89
imp 14620 89
all 14621
imp 14622 89
= 2433 7989
imp 14624 89
imp 14623 14625
imp 14626 89
imp 14627 89
all 14628
imp 14629 89
= 4731 69
imp 14631 89
all 14632
imp 14633 89
imp 14634 89
imp 14201 14635
imp 4729 14636
imp 14637 89
imp 14630 14638
imp 14639 89
imp 14640 89
imp 14609 14641
imp 14642 89
imp 14643 89
imp 14608 14644
imp 14645 89
imp 14607 14646
imp 14591 14647
imp 4470 14648
imp 3345 14649
imp 5258 14650
all 14651
all 14652
all 14653
= 1405 2299
imp 14655 89
imp 5410 14656
imp 14657 89
imp 14658 89
all 14659
imp 14660 89
= 5324 17
imp 14662 89
all 14663
imp 14664 89
imp 14665 89
imp 2946 14666
imp 5322 14667
imp 14668 89
imp 14661 14669
imp 14670 89
imp 14671 89
imp 2924 14672
imp 14673 89
imp 14674 89
imp 5396 14675
imp 14676 89
imp 11017 1305
imp 14678 89
imp 14679 89
all 14680
imp 14681 89
imp 14682 14227
imp 14683 89
imp 14684 89
imp 1269 14685
imp 14686 89
imp 14687 89
imp 11001 14688
imp 14689 89
imp 5263 2391
* 1799 142
= 14692 0
imp 14693 2391
imp 2400 5283
all 14695
all 14696
imp 14697 2421
imp 14698 89
imp 14699 89
imp 265 14700
imp 14701 89
imp 14702 89
all 14703
imp 14704 89
imp 14705 89
all 14706
imp 14707 89
* 2299 285
= 2433 14709
imp 14710 89
imp 14708 14711
imp 14712 89
imp 14713 89
all 14714
imp 14715 89
imp 14693 89
= 5324 69
imp 14718 89
all 14719
imp 14720 89
imp 14721 89
imp 14717 14722
imp 5322 14723
imp 14724 89
imp 14716 14725
imp 14726 89
imp 14727 89
imp 14694 14728
imp 14729 89
imp 14730 89
imp 14691 14731
imp 14732 89
imp 14690 14733
imp 14677 14734
imp 1311 14735
imp 2946 14736
imp 5504 14737
all 14738
all 14739
all 14740
all 14741
imp 5647 2331
imp 14743 89
imp 14744 89
all 14745
imp 14746 89
= 5570 17
imp 14748 89
all 14749
imp 14750 89
imp 14751 89
imp 1551 14752
imp 5568 14753
imp 14754 89
imp 14747 14755
imp 14756 89
imp 14757 89
imp 1508 14758
imp 14759 89
imp 14760 89
imp 5631 14761
imp 14762 89
imp 11697 1305
imp 14764 89
imp 14765 89
all 14766
imp 14767 89
imp 1311 5575
imp 5568 14769
imp 14770 89
imp 14768 14771
imp 14772 89
imp 14773 89
imp 1269 14774
imp 14775 89
imp 14776 89
imp 11682 14777
imp 14778 89
imp 5509 2391
imp 2400 5529
all 14781
all 14782
imp 14783 2421
imp 14784 89
imp 14785 89
imp 265 14786
imp 14787 89
imp 14788 89
all 14789
imp 14790 89
imp 14791 89
all 14792
imp 14793 89
imp 14794 2436
imp 14795 89
imp 14796 89
all 14797
imp 14798 89
= 5570 69
imp 14800 89
all 14801
imp 14802 89
imp 14803 89
imp 2442 14804
imp 5568 14805
imp 14806 89
imp 14799 14807
imp 14808 89
imp 14809 89
imp 2395 14810
imp 14811 89
imp 14812 89
imp 14780 14813
imp 14814 89
imp 14779 14815
imp 14763 14816
imp 1311 14817
imp 1551 14818
imp 5757 14819
all 14820
all 14821
all 14822
all 14823
all 14824
spec 2469 628 4252
spec 14825 621 14826
spec 14742 285 14827
spec 14654 127 14828
spec 14568 17 14829
spec 14460 5 14830
spec 14343 1 14831
mp 3233 14832 4252
mp 6472 14833 4252
mp 1551 14834 4252
mp 14270 14835 4252
mp 14047 14836 4252
mp 14109 14247 14837
spec 14070 142 14838
mp 13694 14839 4252
mp 14050 4252 14840
intro 14841
gen 14842
mp 14049 4252 14843
intro 14844
dne 14845
mp 14022 4252 14846
intro 14847
gen 14848
mp 2512 4252 14849
intro 14850
dne 14851
intro 14852
intro 14853
intro 14854
gen 14855
gen 14856
gen 14857
intro 14858
intro 14859
intro 14860
gen 14861
gen 14862
gen 14863
mp 2557 14021 14864
intro 14865
imp 3634 14110
imp 13627 14110
imp 14117 3653
all 14869
all 14870
imp 14871 14138
imp 14872 89
imp 14873 89
imp 265 14874
imp 14875 89
imp 14876 89
all 14877
imp 14878 89
imp 14879 89
all 14880
imp 14881 89
= 12518 5087
imp 14883 89
imp 14882 14884
imp 14885 89
imp 14886 89
all 14887
imp 14888 89
= 3690 462
imp 14890 89
all 14891
imp 14892 89
imp 14893 89
imp 13636 14894
imp 3222 14895
imp 14896 89
imp 14889 14897
imp 14898 89
imp 14899 89
imp 14868 14900
imp 14901 89
imp 14902 89
imp 14867 14903
imp 14904 89
imp 6601 2331
imp 14906 89
imp 14907 89
all 14908
imp 14909 89
imp 1551 14259
imp 3222 14911
imp 14912 89
imp 14910 14913
imp 14914 89
imp 14915 89
imp 1508 14916
imp 14917 89
imp 14918 89
imp 6587 14919
imp 14920 89
imp 3238 14393
imp 13671 14393
imp 14400 2744
all 14924
all 14925
imp 14926 14420
imp 14927 89
imp 14928 89
imp 265 14929
imp 14930 89
imp 14931 89
all 14932
imp 14933 89
imp 14934 89
all 14935
imp 14936 89
* 1 1451
= 14938 2789
imp 14939 89
imp 14937 14940
imp 14941 89
imp 14942 89
all 14943
imp 14944 89
= 3270 1451
imp 14946 89
all 14947
imp 14948 89
imp 14949 89
imp 13680 14950
imp 3268 14951
imp 14952 89
imp 14945 14953
imp 14954 89
imp 14955 89
imp 14923 14956
imp 14957 89
imp 14958 89
imp 14922 14959
imp 14960 89
= 3928 5
imp 14962 89
all 14963
imp 14964 89
imp 14965 3182
imp 2608 14966
spec 10688 794 10689
spec 14967 51 14968
mp 3268 4252 4252
intro 14970
intro 14971
mp 3926 4252 14972
intro 14973
dne 14974
mp 3268 14969 14975
mp 3238 14976 4252
mp 10682 10683 14977
intro 14978
dne 14979
intro 14980
mp 14922 4252 14981
= 0 5087
= 328 2789
imp 14984 89
all 14985
imp 14986 89
spec 9846 5087 9847
= 328 13138
imp 14989 89
all 14990
imp 14991 89
imp 361 14992
imp 5378 14993
spec 368 628 4252
spec 14994 621 14995
imp 10939 89
= 2 794
imp 14998 89
all 14999
imp 15000 89
spec 10891 628 10892
spec 112 628 4252
mp 15001 15002 15003
subst 206 0 628 4252 7136
mp 2778 4252 15005
intro 15006
mp 14997 15004 15007
mp 2784 14996 15008
= 0 621
imp 15010 89
= 2 628
imp 15012 89
all 15013
imp 15014 89
spec 10891 621 10892
spec 112 621 4252
mp 15015 15016 15017
subst 206 0 621 4252 7136
mp 2779 4252 15019
intro 15020
mp 15011 15018 15021
mp 5082 15009 15022
mp 14987 14988 15023
= 1 2789
refl 5087
law 15026
subst 15025 5087 0 4252 15027
mp 14983 15024 15028
intro 15029
mp 13671 15030 4252
intro 15031
dne 15032
intro 15033
mp 14923 4252 15034
s 1451
+ 15036 1
= 15037 14124
imp 15038 89
all 15039
imp 15040 89
+ 14129 1451
= 17 15042
imp 15043 89
all 15044
imp 15045 89
imp 15046 89
imp 15041 15047
imp 15048 89
imp 15049 89
imp 14871 15050
imp 15051 89
imp 15052 89
imp 265 15053
imp 15054 89
imp 15055 89
all 15056
imp 15057 89
imp 15058 89
all 15059
imp 15060 89
* 59 462
= 15062 5087
imp 15063 89
imp 15061 15064
imp 15065 89
spec 14943 59 4252
= 1629 14406
imp 15068 89
all 15069
imp 15070 89
+ 14411 1627
= 17 15072
imp 15073 89
all 15074
imp 15075 89
imp 15076 89
imp 15071 15077
imp 15078 89
imp 15079 89
imp 14926 15080
imp 15081 89
imp 15082 89
imp 265 15083
imp 15084 89
imp 15085 89
all 15086
imp 15087 89
imp 15088 89
all 15089
imp 15090 89
imp 14283 15091
+ 2299 621
= 184 15093
imp 15094 89
all 15095
imp 15096 89
imp 15097 3951
all 15098
all 15099
s 11136
+ 15101 1
+ 1374 142
s 15103
* 15104 5
s 15105
= 15102 15106
imp 15107 89
all 15108
imp 15109 89
* 1 15106
+ 15111 11136
= 17 15112
imp 15113 89
all 15114
imp 15115 89
imp 15116 89
imp 15110 15117
imp 15118 89
imp 15119 89
imp 15100 15120
imp 15121 89
imp 15122 89
imp 265 15123
imp 15124 89
imp 15125 89
all 15126
imp 15127 89
imp 15128 89
all 15129
imp 15130 89
imp 7255 15131
all 15132
imp 12151 2651
all 15134
all 15135
= 1629 12161
imp 15137 89
all 15138
imp 15139 89
+ 12166 1627
= 17 15141
imp 15142 89
all 15143
imp 15144 89
imp 15145 89
imp 15140 15146
imp 15147 89
imp 15148 89
imp 15136 15149
imp 15150 89
imp 15151 89
imp 265 15152
imp 15153 89
imp 15154 89
all 15155
imp 15156 89
imp 15157 89
all 15158
imp 15159 89
imp 11059 15160
all 15161
all 15162
imp 3813 15163
imp 1623 4704
all 15165
all 15166
imp 15167 1647
imp 15168 89
imp 15169 89
imp 265 15170
imp 15171 89
imp 15172 89
all 15173
imp 15174 89
imp 15175 89
all 15176
imp 15177 89
imp 12146 15178
all 15179
all 15180
imp 7255 15181
all 15182
spec 1664 794 4252
spec 15183 285 15184
spec 15164 5 15185
mp 10328 15186 4252
spec 15133 142 15187
spec 15092 1 15188
mp 6601 15189 4252
mp 15061 4252 15190
* 69 1451
= 15192 1
* 5 127
* 15194 1405
* 2198 15194
= 15196 1
* 628 1405
* 794 15194
= 15199 3690
refl 15198
law 15201
subst 15200 1405 621 4252 15202
* 1 15194
= 15196 15204
refl 15195
law 15206
subst 15205 15194 628 4252 15207
subst 15197 15198 5087 15203 15208
* 5 2203
* 1 15210
= 1 15196
* 1 2203
* 5 15213
* 127 142
* 5 15215
* 17 15216
= 15217 1
* 64 2203
* 10367 1
* 5 70
= 15220 15221
spec 86 1 4252
spec 85 5 15223
spec 15222 2203 15224
* 59 2203
* 69 15215
* 1 15215
= 15227 15228
= 70 1405
spec 66 5 4252
spec 15230 1 15231
refl 15226
law 15233
subst 15229 59 64 15232 15234
= 1 15227
spec 11154 1 11155
spec 84 2203 15237
subst 15236 15226 15214 15238 15234
subst 15218 15226 15219 15235 15239
subst 15218 15219 15211 15225 15240
* 127 1405
* 5 15242
* 142 15194
* 17 15244
= 15245 70
= 15244 1
* 5 1451
= 15248 59
= 1006 7264
spec 66 127 4252
spec 15250 17 15251
refl 12518
law 15253
subst 15249 462 2203 15252 15254
* 1243 17
* 11146 1
* 5 1006
= 15257 15258
spec 85 127 15223
spec 15259 17 15260
* 370 17
* 1461 127
= 15263 1243
spec 15250 1 15251
refl 15262
law 15266
subst 15264 370 1243 15265 15267
= 1 15263
* 2012 1
* 285 59
= 15270 15271
all 15272
spec 86 127 4252
spec 15273 1 15274
spec 12338 17 15275
subst 15269 15262 15242 15276 15267
subst 15247 15262 15256 15268 15277
subst 15247 15256 12518 15261 15278
subst 15247 12518 15213 15255 15279
refl 15243
law 15281
subst 15246 15242 15213 15280 15282
* 2198 1
* 17 1006
= 15284 15285
spec 11154 127 11155
spec 15286 1405 15287
subst 15197 15243 15214 15283 15288
subst 15197 15214 15211 15241 15289
subst 15212 15195 15211 15290 15207
* 64 462
* 10367 1451
= 15293 15220
refl 15292
law 15295
subst 15294 462 2203 15252 15296
= 15192 14938
refl 15062
law 15299
subst 15298 59 64 15232 15300
subst 15193 15292 15219 15297 15301
subst 15193 15219 15211 15225 15302
subst 15193 15211 15195 15291 15303
subst 15193 15195 5087 15209 15304
mp 15063 15191 15305
intro 15306
mp 15066 15067 15307
intro 15308
mp 14945 4252 15309
= 3270 142
imp 15311 89
all 15312
imp 15313 89
imp 15314 89
= 3975 285
imp 15316 89
all 15317
imp 15318 89
imp 15319 89
= 3975 2012
imp 15321 89
all 15322
imp 15323 89
imp 15324 89
imp 3980 15325
imp 15320 15326
imp 2619 15327
imp 2702 14550
imp 14473 15329
imp 4679 15330
all 15331
spec 2276 794 4252
spec 15332 127 15333
spec 15328 17 15334
mp 3927 15335 4252
= 7264 794
imp 15337 89
imp 3813 15338
imp 15339 89
imp 15340 89
all 15341
imp 15342 89
imp 6541 15315
imp 3268 15344
imp 15345 89
imp 15343 15346
imp 15347 89
imp 15348 89
imp 6519 15349
imp 15350 89
imp 15351 89
imp 3784 15352
imp 15353 89
imp 10280 4436
imp 15355 89
imp 15356 89
all 15357
imp 15358 89
imp 15359 7206
imp 15360 89
imp 15361 89
imp 13472 15362
imp 15363 89
imp 15364 89
imp 10266 15365
imp 15366 89
imp 15367 7205
imp 10166 4464
imp 15369 89
imp 15370 89
all 15371
imp 15372 89
imp 15373 13837
imp 15374 89
imp 15375 89
imp 4462 15376
imp 15377 89
imp 15378 89
imp 10155 15379
imp 15380 89
imp 15381 13836
all 15382
imp 13941 995
imp 15384 89
imp 15385 89
all 15386
imp 15387 89
imp 1005 4736
imp 4729 15389
imp 15390 89
imp 15388 15391
imp 15392 89
imp 15393 89
imp 943 15394
imp 15395 89
imp 15396 89
imp 13930 15397
imp 15398 89
imp 15399 15390
all 15400
all 15401
spec 1753 794 4252
spec 15402 628 15403
spec 15383 285 15404
spec 15368 127 15405
mp 15354 15406 4252
mp 3268 15407 14975
mp 6541 15408 4252
mp 15315 15336 15409
imp 14283 7029
imp 15411 89
imp 15412 89
all 15413
imp 15414 89
imp 6472 7082
imp 3268 15416
imp 15417 89
imp 15415 15418
imp 15419 89
imp 15420 89
imp 6450 15421
imp 15422 89
imp 15423 89
imp 14271 15424
imp 15425 89
imp 14356 6535
imp 15427 89
imp 15428 89
all 15429
imp 15430 89
imp 15431 10288
imp 15432 89
imp 15433 89
imp 6519 15434
imp 15435 89
imp 15436 89
imp 14344 15437
imp 15438 89
imp 15439 10287
imp 10166 4436
imp 15441 89
imp 15442 89
all 15443
imp 15444 89
imp 15445 10339
imp 15446 89
imp 15447 89
imp 4434 15448
imp 15449 89
imp 15450 89
imp 10155 15451
imp 15452 89
imp 15453 10338
all 15454
spec 15402 621 15403
spec 15455 142 15456
spec 15440 17 15457
mp 15426 15458 4252
mp 3268 15459 14975
mp 6472 15460 4252
mp 7082 15410 15461
intro 15462
intro 15463
mp 14952 15310 15464
intro 15465
mp 14955 15035 15466
intro 15467
mp 14958 14982 15468
intro 15469
intro 15470
mp 2330 4252 4252
intro 15472
intro 15473
mp 14906 4252 15474
intro 15475
dne 15476
mp 2330 15471 15477
intro 15478
mp 6601 4252 4252
intro 15480
intro 15481
mp 14906 4252 15482
intro 15483
dne 15484
mp 6601 15479 15485
intro 15486
mp 14907 15487 4252
mp 14961 4252 15488
intro 15489
gen 15490
mp 14909 4252 15491
intro 15492
dne 15493
intro 15494
mp 14912 4252 4252
intro 15496
intro 15497
mp 14914 4252 15498
intro 15499
dne 15500
mp 14912 15495 15501
intro 15502
mp 14910 4252 4252
intro 15504
intro 15505
mp 14914 4252 15506
intro 15507
dne 15508
mp 14910 15503 15509
intro 15510
mp 14915 4252 4252
intro 15512
intro 15513
mp 14917 4252 15514
intro 15515
dne 15516
mp 14915 15511 15517
intro 15518
mp 1508 4252 4252
intro 15520
intro 15521
mp 14917 4252 15522
intro 15523
dne 15524
mp 1508 15519 15525
intro 15526
mp 14918 4252 4252
intro 15528
intro 15529
mp 14920 4252 15530
intro 15531
dne 15532
mp 14918 15527 15533
intro 15534
mp 6587 4252 4252
intro 15536
intro 15537
mp 14920 4252 15538
intro 15539
dne 15540
mp 6587 15535 15541
intro 15542
mp 14921 15543 4252
intro 15544
mp 2332 4252 15474
intro 15546
dne 15547
mp 2330 15545 15548
intro 15549
mp 2329 4252 4252
intro 15551
intro 15552
mp 2332 4252 15553
intro 15554
dne 15555
mp 2329 15550 15556
intro 15557
mp 2333 15558 4252
mp 14905 4252 15559
intro 15560
gen 15561
mp 2335 4252 15562
intro 15563
dne 15564
intro 15565
mp 2344 4252 4252
intro 15567
intro 15568
mp 2346 4252 15569
intro 15570
dne 15571
mp 2344 15566 15572
intro 15573
mp 2336 4252 4252
intro 15575
intro 15576
mp 2346 4252 15577
intro 15578
dne 15579
mp 2336 15574 15580
intro 15581
mp 2347 4252 4252
intro 15583
intro 15584
mp 2349 4252 15585
intro 15586
dne 15587
mp 2347 15582 15588
intro 15589
mp 2349 4252 15522
intro 15591
dne 15592
mp 1508 15590 15593
intro 15594
mp 2350 4252 4252
intro 15596
intro 15597
mp 2352 4252 15598
intro 15599
dne 15600
mp 2350 15595 15601
intro 15602
mp 2298 4252 4252
intro 15604
intro 15605
mp 2352 4252 15606
intro 15607
dne 15608
mp 2298 15603 15609
intro 15610
mp 2353 15611 4252
intro 15612
intro 15613
intro 15614
intro 15615
intro 15616
gen 15617
gen 15618
gen 15619
gen 15620
gen 15621
gen 15622
gen 15623
mp 2470 14866 15624
intro 15625
imp 378 1096
imp 1096 378
imp 15628 89
imp 15627 15629
imp 606 2242
all 15631
imp 481 1035
imp 397 15633
all 15634
= 59 161
imp 15636 89
all 15637
imp 15638 89
imp 15639 397
imp 397 15639
imp 15641 89
imp 15640 15642
imp 15643 89
imp 15635 15644
all 15645
spec 2268 5 4252
spec 15646 1 15647
spec 2266 17 15648
mp 1502 4252 4252
intro 15650
intro 15651
mp 1504 4252 15652
intro 15653
dne 15654
spec 1501 1 15655
mp 606 15656 4252
mp 1036 15657 4252
subst 606 1 127 15658 4252
mp 2069 4252 15659
intro 15660
dne 15661
intro 15662
intro 15663
gen 15664
mp 15632 15649 15665
mp 15627 4252 4252
intro 15667
intro 15668
mp 15630 15666 15669
intro 15670
dne 15671
mp 378 15672 4252
mp 1096 4252 15673
intro 15674
intro 15675
intro 15676
intro 15677
gen 15678
gen 15679
gen 15680
mp 2277 15626 15681
intro 15682
imp 2207 397
imp 397 2207
imp 15685 89
imp 15684 15686
= 59 15215
imp 15688 89
all 15689
imp 15690 89
imp 15691 525
imp 525 15691
imp 15693 89
imp 15692 15694
imp 15695 89
imp 15635 15696
imp 15639 606
imp 606 15639
imp 15699 89
imp 15698 15700
imp 15701 89
imp 2244 15702
all 15703
spec 2256 5 4252
spec 15704 17 15705
spec 15697 1 15706
mp 2260 15707 4252
mp 15684 4252 4252
intro 15709
intro 15710
mp 15687 15708 15711
intro 15712
dne 15713
subst 1599 69 10367 10370 4252
mp 2207 15714 15715
intro 15716
mp 2261 4252 15717
= 70 163
imp 15719 89
all 15720
imp 15721 89
imp 6889 15722
spec 381 1 4252
spec 380 5 15724
spec 15723 17 15725
mp 397 15726 4252
subst 1599 10367 69 10373 15727
intro 15728
mp 2262 15718 15729
intro 15730
intro 15731
gen 15732
gen 15733
gen 15734
mp 2269 15683 15735
intro 15736
* 17 51
spec 53 17 4252
= 59 163
imp 15740 89
all 15741
imp 15742 89
imp 525 2229
imp 397 15744
all 15745
imp 15746 89
imp 2225 15747
imp 15748 89
imp 15749 89
imp 97 15750
imp 15751 89
= 55 127
imp 15753 89
all 15754
imp 15755 89
imp 606 2229
imp 525 15757
all 15758
imp 15759 89
imp 15756 15760
imp 15761 89
imp 15762 89
imp 2225 15763
imp 15764 89
= 59 1451
imp 15766 89
all 15767
imp 15768 89
* 142 51
= 59 15770
imp 15771 89
all 15772
imp 15773 89
imp 15769 15774
imp 15639 15775
imp 15765 15776
= 55 142
imp 15778 89
all 15779
imp 15780 89
imp 481 2229
imp 606 15782
all 15783
imp 15784 89
imp 15781 15785
imp 15786 89
imp 15787 89
imp 15756 15788
imp 15789 89
= 59 15738
imp 15791 89
all 15792
imp 15793 89
imp 2202 15794
imp 2207 15795
imp 15790 15796
all 15797
imp 2183 606
imp 481 15799
all 15800
imp 15801 89
imp 2175 15802
imp 15803 89
imp 15804 89
imp 2179 15805
imp 15806 89
imp 2197 2207
imp 2202 15808
imp 15807 15809
all 15810
all 15811
spec 2214 1 4252
spec 2213 5 15813
spec 15812 51 15814
spec 15798 17 15815
spec 15777 1 15816
spec 2240 1 4252
spec 2239 5 15818
mp 2244 15819 4252
mp 15752 15817 15820
= 1405 70
spec 15741 17 4252
spec 10368 1 10369
subst 10917 70 1405 15824 10914
mp 15822 15823 15825
intro 15826
mp 15743 15821 15827
mp 2248 15828 4252
subst 1599 15738 17 15739 15829
intro 15830
mp 2249 4252 15831
= 70 142
imp 15833 89
all 15834
imp 15835 89
= 70 1461
imp 15837 89
all 15838
imp 15839 89
imp 15836 15840
spec 380 17 15724
spec 15841 5 15842
mp 525 15843 4252
intro 15844
mp 2250 15832 15845
intro 15846
intro 15847
gen 15848
gen 15849
gen 15850
mp 2257 15737 15851
intro 15852
spec 97 5 4252
mp 2225 4252 15854
mp 97 4252 10775
spec 2217 1 4252
spec 2216 51 15857
spec 15631 1 4252
mp 525 15859 4252
mp 397 15860 4252
mp 1035 15858 15861
intro 15862
intro 15863
gen 15864
mp 2232 15856 15865
intro 15866
mp 2235 15855 15867
intro 15868
intro 15869
gen 15870
gen 15871
mp 2241 15853 15872
intro 15873
spec 92 5 4252
subst 1096 5 1 4252 15875
intro 15876
gen 15877
gen 15878
mp 2218 15874 15879
intro 15880
= 59 12311
imp 15882 89
all 15883
imp 15884 89
= 59 901
imp 15886 89
all 15887
imp 15888 89
= 59 3462
imp 15890 89
all 15891
imp 15892 89
* 142 621
= 59 15894
imp 15895 89
all 15896
imp 15897 89
imp 15898 397
imp 15893 15899
all 15900
imp 15901 89
imp 15889 15902
imp 15903 89
imp 15904 89
imp 15885 15905
imp 15906 89
imp 15907 89
all 15908
= 59 3465
imp 15910 89
all 15911
imp 15912 89
imp 15913 1964
all 15914
imp 15915 89
imp 397 15916
imp 15917 89
imp 15918 89
imp 15893 15919
imp 15920 89
imp 15921 89
all 15922
imp 15923 89
spec 2166 11146 4252
spec 15924 15194 15925
= 70 15215
imp 15927 89
all 15928
imp 15929 89
= 370 901
imp 15931 89
all 15932
imp 15933 89
= 370 12311
imp 15935 89
all 15936
imp 15937 89
mp 15904 4252 4252
intro 15939
intro 15940
mp 15906 4252 15941
intro 15942
dne 15943
mp 15901 4252 4252
intro 15945
intro 15946
mp 15903 15944 15947
intro 15948
dne 15949
spec 15900 17 15950
= 2193 2193
spec 15936 285 4252
refl 2193
law 15954
mp 15952 15953 15955
intro 15956
mp 15938 15951 15957
= 2198 2198
spec 15932 142 4252
refl 2198
law 15961
mp 15959 15960 15962
intro 15963
mp 15934 15958 15964
= 370 12306
imp 15966 89
all 15967
imp 15968 89
= 70 12306
imp 15970 89
all 15971
imp 15972 89
imp 1096 1010
imp 2069 15974
imp 1599 1555
imp 1421 15976
all 15977
spec 1603 17 4252
spec 15978 5 15979
spec 15975 15215 15980
= 370 15894
imp 15982 89
all 15983
imp 15984 89
= 370 3462
imp 15986 89
all 15987
imp 15988 89
* 285 628
= 59 15990
imp 15991 89
all 15992
imp 15993 89
imp 15994 525
imp 15913 15995
= 70 15894
imp 15997 89
all 15998
imp 15999 89
all 15996
imp 16001 89
imp 16000 16002
= 70 3462
imp 16004 89
all 16005
imp 16006 89
imp 16003 89
imp 16008 89
imp 16007 16009
mp 16008 4252 4252
intro 16011
intro 16012
mp 16010 4252 16013
intro 16014
dne 16015
mp 16001 4252 4252
intro 16017
intro 16018
mp 16003 16016 16019
intro 16020
dne 16021
spec 15996 17 16022
mp 15989 16023 4252
mp 15985 16024 4252
mp 374 15981 16025
= 59 12316
imp 16027 89
all 16028
imp 16029 89
= 11125 2012
imp 16031 89
all 16032
imp 16033 89
imp 1599 16034
= 12378 7742
imp 16036 89
all 16037
imp 16038 89
imp 1599 16039
all 16040
spec 2170 127 4252
spec 16041 1 16042
spec 16035 142 16043
imp 2561 2183
imp 2285 16045
= 1417 621
imp 16047 89
all 16048
imp 16049 89
all 16046
imp 16051 89
imp 16050 16052
= 1417 628
imp 16054 89
all 16055
imp 16056 89
imp 16053 89
imp 16058 89
imp 16057 16059
mp 16058 4252 4252
intro 16061
intro 16062
mp 16060 4252 16063
intro 16064
dne 16065
mp 16051 4252 4252
intro 16067
intro 16068
mp 16053 16066 16069
intro 16070
dne 16071
spec 16046 1 16072
= 12336 3462
imp 16074 89
all 16075
imp 16076 89
imp 16034 1599
imp 1311 16078
imp 16039 1599
imp 1551 16080
all 16081
spec 1706 127 4252
spec 16082 1 16083
spec 16079 621 16084
mp 1092 16085 4252
subst 13033 370 5 4252 13134
mp 16007 4252 4252
intro 16088
intro 16089
mp 16010 4252 16090
intro 16091
dne 16092
subst 15913 5 370 16087 16093
mp 16077 16086 16094
mp 2561 16073 16095
= 12336 15894
imp 16097 89
all 16098
imp 16099 89
spec 16079 285 16084
mp 1092 16101 4252
mp 16000 4252 4252
intro 16103
intro 16104
mp 16003 16016 16105
intro 16106
dne 16107
subst 15994 5 370 16087 16108
mp 16100 16102 16109
mp 2183 16096 16110
mp 481 16044 16111
subst 16030 370 5 4252 16112
mp 15973 16026 16113
mp 15969 4252 16114
intro 16115
gen 16116
mp 1095 15965 16117
intro 16118
dne 16119
mp 15930 4252 16120
intro 16121
gen 16122
mp 15909 15926 16123
intro 16124
dne 16125
mp 2207 4252 16126
intro 16127
= 1 2203
= 1243 0
subst 16130 0 5 9960 13440
refl 10367
law 16132
subst 16129 10367 0 16131 16133
spec 102 1 4252
subst 1599 0 10367 16134 16135
mp 2207 4252 16136
intro 16137
mp 2471 16128 16138
intro 16139
dne 16140
intro 16141
intro 16142
intro 16143
gen 16144
gen 16145
gen 16146
gen 16147
gen 16148
mp 2215 15881 16149
intro 16150
* 1451 1
= 16152 161
imp 16153 89
all 16154
imp 16155 89
spec 16154 1 4252
* 1451 5
= 16158 1
* 142 163
= 16160 1006
refl 12334
law 16162
subst 16161 70 5 4252 16163
= 1 16160
= 16160 1
subst 16161 70 1405 15824 16163
subst 16166 15242 15213 15280 16167
subst 16165 12334 15213 16168 16163
* 15215 5
= 16170 1
* 17 1243
* 127 11146
= 16173 1
* 1405 127
* 15194 1
* 5 370
= 16176 16177
spec 85 17 15223
spec 16178 127 16179
* 70 127
* 163 142
= 16182 7264
refl 16181
law 16184
subst 16183 70 1405 15824 16185
= 1 16182
spec 12339 1 12340
spec 11153 127 16188
subst 16187 16181 16172 16189 16185
subst 16174 16181 16175 16186 16190
subst 16174 16175 15213 16180 16191
* 127 1461
= 16193 370
refl 12322
law 16195
subst 16194 370 1243 15265 16196
* 15215 1
* 127 1006
= 16198 16199
spec 12339 127 12340
spec 16200 1 16201
subst 16171 12322 16172 16197 16202
subst 16171 16172 15213 16192 16203
= 16158 64
refl 1698
law 16206
subst 16205 462 2203 15252 16207
subst 16159 12321 15213 16204 16208
subst 16159 15213 12334 16169 16209
subst 16159 12334 163 16164 16210
mp 1699 16157 16211
intro 16212
mp 16156 4252 16213
intro 16214
gen 16215
mp 1598 4252 16216
intro 16217
dne 16218
intro 16219
gen 16220
gen 16221
gen 16222
mp 2171 16151 16223
intro 16224
= 25 17
imp 16226 89
all 16227
imp 16228 89
= 128 127
imp 16230 89
all 16231
imp 16232 89
imp 481 1964
all 16234
imp 16235 89
imp 397 16236
imp 16237 89
imp 16238 89
imp 606 16239
imp 16240 89
imp 16241 89
all 16242
imp 16243 89
imp 16233 16244
= 25 142
imp 16246 89
all 16247
imp 16248 89
imp 16249 2161
all 16250
spec 2164 5 4252
spec 16251 5 16252
spec 16245 1 16253
spec 107 5 4252
mp 16229 16254 16255
gen 16256
gen 16257
mp 2167 16225 16258
intro 16259
= 25 412
imp 16261 89
all 16262
imp 16263 89
imp 16264 2161
all 16265
all 16266
imp 2164 16267
all 16268
= 25 0
imp 16270 89
all 16271
imp 16272 89
imp 16273 2161
all 16274
all 16275
ind 2164
imp 525 1918
all 16278
imp 16279 89
imp 92 16280
imp 16281 89
imp 16282 89
imp 397 16283
imp 16284 89
spec 2159 1 4252
= 70 17
imp 16287 89
all 16288
imp 16289 89
imp 525 525
imp 397 16291
all 16292
imp 16293 89
imp 16290 16294
imp 16295 89
imp 16296 89
imp 1599 16297
imp 16298 89
spec 1916 5 4252
mp 16273 16300 4252
subst 1037 5 0 16301 6839
spec 1926 1 4252
subst 16299 0 5 16302 16303
mp 16285 16286 16304
intro 16305
intro 16306
gen 16307
gen 16308
mp 16276 16277 16309
imp 942 3183
= 1929 17
imp 16312 89
all 16313
imp 16314 89
imp 16315 89
imp 532 16316
imp 16317 89
imp 602 16318
imp 16319 89
imp 16311 16320
imp 16321 89
imp 16322 89
all 16323
spec 1962 1 4252
spec 1961 5 16325
imp 2152 89
all 16327
imp 16328 89
imp 2095 89
all 16330
= 25 285
imp 16332 89
all 16333
imp 16334 89
imp 16335 2161
= 25 621
imp 16337 89
all 16338
imp 16339 89
imp 16340 2161
all 16341
spec 16342 1 4252
spec 16336 17 16343
= 7 322
imp 16345 89
all 16346
imp 16347 89
spec 247 1 4252
spec 246 127 16349
= 128 322
imp 16351 89
all 16352
imp 16353 89
imp 739 201
imp 2132 16355
= 769 17
imp 16357 89
all 16358
imp 16359 89
= 769 5
imp 16361 89
all 16362
imp 16363 89
imp 123 16364
imp 16360 16365
all 16366
spec 140 208 4252
spec 16367 17 16368
spec 16356 412 16369
mp 16319 4252 4252
intro 16371
intro 16372
mp 16321 4252 16373
intro 16374
dne 16375
= 0 17
imp 16377 89
= 2 127
imp 16379 89
all 16380
imp 16381 89
spec 10891 17 10892
spec 112 17 4252
mp 16382 16383 16384
subst 206 0 17 4252 7136
mp 942 4252 16386
intro 16387
mp 16378 16385 16388
mp 602 16376 16389
mp 532 4252 4252
intro 16391
intro 16392
mp 16317 16390 16393
intro 16394
dne 16395
mp 532 16370 16396
mp 16354 16397 4252
mp 16348 16350 16398
mp 477 16344 16399
imp 2183 2079
all 16401
imp 16402 89
imp 606 16403
imp 16404 89
imp 16405 89
imp 481 16406
imp 16407 89
imp 16408 89
all 16409
imp 16410 89
spec 16409 1 4252
= 17 127
imp 1268 16413
+ 1417 127
= 16415 142
imp 16416 89
all 16417
imp 16418 89
imp 16419 89
imp 1450 16420
imp 16421 89
imp 2905 16422
imp 16423 89
imp 16414 16424
imp 16425 89
imp 2183 397
imp 606 16427
all 16428
imp 16429 89
imp 481 16430
imp 16431 89
imp 16432 89
imp 525 16433
imp 16434 89
imp 16435 16408
imp 16426 16436
= 5 142
imp 1507 16438
+ 1841 17
= 16440 285
imp 16441 89
all 16442
imp 16443 89
imp 16444 89
imp 787 16445
imp 16446 89
imp 4947 16447
imp 16448 89
imp 16439 16449
imp 16450 89
imp 2561 397
imp 525 16452
all 16453
imp 16454 89
imp 2183 16455
imp 16456 89
imp 16457 89
imp 397 16458
imp 16459 89
imp 2561 16427
all 16461
imp 16462 89
imp 481 16463
imp 16464 89
imp 16465 89
imp 2183 16466
imp 16467 89
imp 16460 16468
imp 16451 16469
all 16470
imp 2779 2127
+ 2337 17
= 16473 127
imp 16474 89
all 16475
imp 16476 89
imp 16477 89
imp 947 16478
imp 16479 89
imp 5082 16480
imp 16481 89
imp 16472 16482
imp 16483 89
imp 2285 397
imp 525 16485
all 16486
imp 16487 89
imp 2561 16488
imp 16489 89
imp 16490 89
imp 397 16491
imp 16492 89
imp 2285 1973
all 16494
imp 16495 89
imp 525 16496
imp 16497 89
imp 16498 89
imp 2561 16499
imp 16500 89
imp 16493 16501
imp 16484 16502
all 16503
all 16504
spec 2157 127 4252
spec 16505 17 16506
spec 16471 5 16507
spec 16437 1 16508
mp 2144 16509 4252
mp 2095 16510 4252
mp 2152 16412 16511
intro 16512
mp 16411 4252 16513
intro 16514
gen 16515
mp 16331 16400 16516
intro 16517
dne 16518
mp 16329 4252 16519
intro 16520
gen 16521
mp 16324 16326 16522
intro 16523
dne 16524
mp 2161 4252 16525
intro 16526
subst 16299 0 5 9960 16303
mp 16285 16286 16528
intro 16529
mp 2161 4252 16530
intro 16531
mp 2471 16527 16532
intro 16533
dne 16534
intro 16535
gen 16536
gen 16537
intro 16538
gen 16539
mp 16269 16310 16540
mp 2165 16260 16541
intro 16542
imp 481 16427
all 16544
imp 16545 89
imp 481 16546
imp 16547 89
imp 16548 89
imp 606 16549
imp 16550 89
imp 16551 16408
imp 2183 1964
all 16553
imp 16554 89
imp 397 16555
imp 16556 89
imp 16557 89
imp 481 16558
imp 16559 89
imp 525 16427
all 16561
imp 16562 89
imp 481 16563
imp 16564 89
imp 16565 89
imp 397 16566
imp 16567 89
imp 16560 16568
all 16569
spec 1984 17 4252
spec 16570 127 16571
spec 16552 1 16572
+ 142 1417
= 2022 16574
imp 16575 89
all 16576
imp 16577 89
imp 16578 89
all 16579
imp 16580 89
+ 142 7742
+ 285 1841
= 16582 16583
imp 16584 89
all 16585
imp 16586 89
imp 16587 89
all 16588
imp 16589 89
imp 16435 16551
imp 16590 16591
+ 285 12381
+ 127 2337
= 16593 16594
imp 16595 89
all 16596
imp 16597 89
imp 16598 89
all 16599
imp 16600 89
imp 481 16452
all 16602
imp 16603 89
imp 2183 16604
imp 16605 89
imp 16606 89
imp 606 16607
imp 16608 89
imp 16609 16460
imp 16601 16610
all 16611
+ 142 11190
+ 127 3690
= 16613 16614
imp 16615 89
all 16616
imp 16617 89
imp 16618 89
all 16619
imp 16620 89
imp 606 16485
all 16622
imp 16623 89
imp 2561 16624
imp 16625 89
imp 16626 89
imp 525 16627
imp 16628 89
imp 16629 16493
imp 16621 16630
all 16631
all 16632
spec 2100 127 4252
spec 16633 5 16634
spec 16612 17 16635
spec 16592 1 16636
imp 1268 1260
+ 1417 5
= 16639 142
imp 16640 89
all 16641
imp 16642 89
imp 16643 89
imp 1460 16644
imp 16645 89
imp 2905 16646
imp 16647 89
imp 16638 16648
imp 16649 89
+ 17 7742
= 16651 16583
imp 16652 89
all 16653
imp 16654 89
imp 16655 89
all 16656
imp 16657 89
imp 16650 16658
imp 940 1499
= 1947 285
imp 16661 89
all 16662
imp 16663 89
imp 16664 89
imp 349 16665
imp 16666 89
imp 332 16667
imp 16668 89
imp 16660 16669
imp 16670 89
+ 621 370
= 2000 16672
imp 16673 89
all 16674
imp 16675 89
imp 16676 89
all 16677
imp 16678 89
imp 16671 16679
all 16680
spec 2125 17 4252
spec 16681 127 16682
spec 16659 5 16683
mp 2144 16684 4252
mp 16581 16637 16685
mp 2095 16686 4252
mp 2087 16573 16687
intro 16688
intro 16689
gen 16690
gen 16691
gen 16692
gen 16693
mp 2158 16543 16694
intro 16695
imp 1492 89
all 16697
imp 1587 89
all 16699
imp 16700 89
spec 1171 17 4252
spec 16701 5 16702
+ 285 1006
= 2044 16704
imp 16705 89
all 16706
imp 16707 89
imp 16708 89
all 16709
imp 16710 89
spec 16709 1 4252
+ 5 70
+ 127 10909
= 16713 16714
spec 2117 0 4252
= 2000 1
+ 163 17
= 16718 1
* 127 0
+ 142 16720
= 1 16721
= 16721 1
+ 127 0
add0 127
law 16725
= 16721 143
refl 16714
law 16728
subst 16727 10909 0 10911 16729
subst 16723 16724 127 16726 16730
subst 16722 16714 127 16731 16729
= 5 127
imp 942 16733
+ 370 17
= 16735 142
imp 16736 89
all 16737
imp 16738 89
imp 16739 89
imp 844 16740
imp 16741 89
imp 602 16742
imp 16743 89
imp 16734 16744
imp 16745 89
= 162 285
imp 16747 89
imp 1460 16748
imp 16749 89
imp 16750 89
all 16751
imp 16752 89
imp 473 16753
imp 16754 89
imp 1050 16755
imp 16756 89
imp 1049 1499
+ 1006 5
= 16759 285
imp 16760 89
all 16761
imp 16762 89
imp 16763 89
imp 1145 16764
imp 16765 89
imp 473 16766
imp 16767 89
imp 16758 16768
imp 16769 89
imp 16770 1482
imp 16757 16771
+ 11112 1
= 16773 621
imp 16774 89
imp 2909 16775
imp 16776 89
imp 16777 89
all 16778
imp 16779 89
imp 2905 16780
imp 16781 89
imp 1859 16782
imp 16783 89
imp 1268 3455
= 16639 621
imp 16786 89
all 16787
imp 16788 89
imp 16789 89
imp 1460 16790
imp 16791 89
imp 2905 16792
imp 16793 89
imp 16785 16794
imp 16795 89
imp 16796 1463
imp 16784 16797
all 16798
= 1146 628
imp 16800 89
imp 1145 16801
imp 16802 89
imp 16803 89
all 16804
imp 16805 89
imp 602 16806
imp 16807 89
imp 943 16808
imp 16809 89
imp 942 2562
= 1929 628
imp 16812 89
all 16813
imp 16814 89
imp 16815 89
imp 532 16816
imp 16817 89
imp 602 16818
imp 16819 89
imp 16811 16820
imp 16821 89
= 1128 621
imp 16822 16823
imp 16810 16824
all 16825
all 16826
spec 2113 127 4252
spec 16827 17 16828
spec 16799 1 16829
spec 16772 5 16830
mp 1492 16831 4252
mp 16746 16832 4252
subst 16719 127 16714 16732 16833
+ 1405 5
= 1 16718
= 16718 42
refl 1947
law 16838
subst 16837 70 1405 15824 16839
subst 16836 1947 16835 16840 16839
+ 5 1405
= 25 42
spec 15 5 4252
spec 16843 1405 16844
= 2000 25
refl 16713
law 16847
subst 16846 70 1405 15824 16848
subst 16717 16842 16835 16845 16849
subst 16717 16835 1947 16841 16850
subst 16717 1947 16714 16834 16851
mp 16715 16716 16852
intro 16853
mp 2119 16712 16854
intro 16855
mp 16711 4252 16856
intro 16857
gen 16858
mp 16698 16703 16859
intro 16860
dne 16861
intro 16862
gen 16863
gen 16864
gen 16865
mp 2126 16696 16866
intro 16867
= 7822 285
imp 16869 89
imp 1460 16870
imp 16871 89
imp 16872 89
all 16873
imp 16874 89
imp 473 16875
imp 16876 89
imp 1373 16877
imp 16878 89
imp 16770 1150
imp 16879 16880
imp 473 16881
imp 16796 1466
imp 16784 16883
imp 2905 16884
all 16885
imp 16823 89
imp 532 16887
imp 16888 89
imp 16822 16889
imp 16810 16890
imp 602 16891
all 16892
all 16893
spec 2107 127 4252
spec 16894 17 16895
spec 16886 5 16896
spec 16882 1 16897
mp 602 16898 16389
mp 1157 16899 4252
mp 1940 16900 4252
mp 1129 4252 4252
intro 16902
intro 16903
mp 1131 16901 16904
intro 16905
dne 16906
mp 1129 4252 16907
intro 16908
= 554 1
mp 1928 4252 4252
intro 16911
intro 16912
mp 1939 4252 16913
intro 16914
dne 16915
mp 942 16916 4252
spec 3 1 4252
= 554 13
spec 49 5 4252
= 462 1405
subst 16921 17 0 4252 10372
subst 9979 10835 0 16920 16922
refl 1128
law 16924
subst 16919 69 0 16923 16925
subst 16910 2 1 16918 16926
subst 16910 1 127 16917 16927
mp 1129 4252 16928
intro 16929
mp 1005 16909 16930
intro 16931
dne 16932
intro 16933
intro 16934
gen 16935
gen 16936
gen 16937
gen 16938
mp 2114 16868 16939
intro 16940
mp 1154 4252 4252
intro 16942
intro 16943
mp 1156 4252 16944
intro 16945
dne 16946
mp 602 16947 4252
= 554 142
imp 16949 89
imp 2132 16950
imp 16951 89
= 2133 285
imp 16953 89
all 16954
imp 16955 89
imp 16956 89
imp 2132 16957
imp 16958 89
imp 1450 16954
imp 16960 89
= 2910 621
imp 16962 89
imp 2909 16963
imp 16964 89
imp 2127 89
imp 3387 16966
+ 1451 5
= 16968 285
imp 16969 89
imp 620 16970
imp 16971 89
= 769 621
imp 16973 89
all 16974
imp 16975 89
+ 2393 17
= 16977 621
imp 16978 89
imp 16976 16979
imp 16980 89
+ 2012 1
= 16982 621
imp 16983 89
imp 2909 16984
imp 16985 89
imp 7022 1469
imp 16987 89
imp 16986 16988
imp 16981 16989
= 323 628
imp 16991 89
all 16992
imp 16993 89
+ 2434 127
= 16995 628
imp 16996 89
imp 16994 16997
imp 16998 89
= 7743 628
imp 17000 89
imp 4951 17001
imp 17002 89
= 285 5
imp 3387 89
imp 17004 17005
imp 17006 89
imp 17003 17007
imp 16999 17008
all 17009
= 769 794
imp 17011 89
all 17012
imp 17013 89
+ 5087 17
= 17015 794
imp 17016 89
imp 17014 17017
imp 17018 89
= 12552 794
imp 17020 89
imp 5086 17021
imp 17022 89
= 621 5
imp 17024 1469
imp 17025 89
imp 17023 17026
imp 17019 17027
all 17028
all 17029
= 769 827
imp 17031 89
all 17032
imp 17033 89
* 794 127
+ 17035 17
= 17036 827
imp 17037 89
imp 17034 17038
imp 17039 89
+ 11190 1
= 17041 827
imp 17042 89
imp 2788 17043
imp 17044 89
imp 17045 1471
imp 17040 17046
all 17047
all 17048
all 17049
= 1452 1374
imp 17051 89
imp 1450 17052
imp 17053 89
= 1462 1374
imp 17055 89
imp 1460 17056
imp 17057 89
imp 17058 1471
imp 17054 17059
all 17060
all 17061
all 17062
all 17063
spec 1478 285 4252
spec 17064 142 17065
spec 17050 127 17066
spec 17030 5 17067
spec 17010 1 17068
spec 16990 17 17069
mp 16972 17070 4252
mp 16961 17071 4252
mp 2127 4252 4252
intro 17073
intro 17074
mp 16967 17072 17075
intro 17076
dne 17077
subst 16965 5 17 17078 4252
intro 17079
mp 1450 4252 4252
mp 16953 17081 4252
intro 17082
mp 16961 17080 17083
mp 1456 4252 17084
intro 17085
gen 17086
mp 16955 4252 17087
intro 17088
dne 17089
intro 17090
mp 16956 4252 4252
intro 17092
intro 17093
mp 16958 4252 17094
intro 17095
dne 17096
mp 16956 17091 17097
intro 17098
mp 2132 4252 4252
intro 17100
intro 17101
mp 16958 4252 17102
intro 17103
dne 17104
mp 2132 17099 17105
intro 17106
imp 1049 16438
imp 473 16959
imp 17109 89
imp 17108 17110
mp 17109 4252 4252
intro 17112
intro 17113
mp 17111 4252 17114
intro 17115
dne 17116
mp 473 17117 4252
mp 16959 17107 17118
intro 17119
mp 1147 4252 4252
intro 17121
intro 17122
mp 1149 4252 17123
intro 17124
dne 17125
mp 1147 17120 17126
intro 17127
mp 1145 4252 4252
intro 17129
intro 17130
mp 1149 4252 17131
intro 17132
dne 17133
mp 1145 17128 17134
intro 17135
mp 1150 17136 4252
mp 16952 4252 17137
intro 17138
gen 17139
mp 1152 16948 17140
intro 17141
dne 17142
intro 17143
intro 17144
intro 17145
gen 17146
gen 17147
gen 17148
gen 17149
mp 2108 16941 17150
intro 17151
+ 127 69
+ 0 70
= 17153 17154
imp 17155 89
all 17156
imp 17157 89
imp 17158 89
all 17159
imp 17160 89
spec 2010 1 4252
spec 2009 5 17162
+ 142 69
= 17164 17154
imp 17165 89
all 17166
imp 17167 89
imp 17168 89
all 17169
imp 17170 89
+ 142 70
= 17153 17172
imp 17173 89
all 17174
imp 17175 89
imp 17176 89
all 17177
imp 17178 89
+ 142 163
+ 285 370
= 17180 17181
imp 17182 89
all 17183
imp 17184 89
imp 17185 89
all 17186
imp 17187 89
+ 285 163
+ 17 370
= 17189 17190
imp 17191 89
all 17192
imp 17193 89
imp 17194 89
all 17195
imp 17196 89
= 17180 17190
imp 17198 89
all 17199
imp 17200 89
imp 17201 89
all 17202
imp 17203 89
imp 17197 17204
imp 17188 17205
+ 285 1461
= 17207 2054
imp 17208 89
all 17209
imp 17210 89
imp 17211 89
all 17212
imp 17213 89
= 17207 2045
imp 17215 89
all 17216
imp 17217 89
imp 17218 89
all 17219
imp 17220 89
imp 2052 17221
imp 17214 17222
all 17223
spec 2042 1 4252
spec 2041 5 17225
spec 17224 17 17226
spec 17206 0 17227
+ 127 70
= 17164 17229
imp 17230 89
all 17231
imp 17232 89
imp 17233 89
all 17234
imp 17235 89
= 2000 17181
imp 17237 89
all 17238
imp 17239 89
imp 17240 89
all 17241
imp 17242 89
imp 17197 17243
spec 2064 1 4252
spec 2063 17 17245
spec 17244 5 17246
imp 6514 89
all 17248
imp 17249 89
+ 285 7742
+ 17 1841
= 17251 17252
imp 17253 89
all 17254
imp 17255 89
imp 17256 89
all 17257
imp 17258 89
imp 17259 17197
imp 17250 17260
imp 13467 89
all 17262
imp 17263 89
+ 127 12381
+ 17 2337
= 17265 17266
imp 17267 89
all 17268
imp 17269 89
imp 17270 89
all 17271
imp 17272 89
imp 17273 2052
imp 17264 17274
all 17275
spec 2074 1 4252
spec 2073 127 17277
spec 17276 17 17278
spec 17261 5 17279
mp 2084 4252 4252
intro 17281
intro 17282
mp 2086 4252 17283
intro 17284
dne 17285
mp 606 4252 4252
intro 17287
intro 17288
mp 2083 17286 17289
intro 17290
dne 17291
mp 606 17280 17292
mp 2021 17293 4252
mp 17236 17247 17294
mp 17179 17228 17295
spec 2077 1 4252
spec 2076 17 17297
mp 525 4252 4252
intro 17299
intro 17300
mp 2086 4252 17301
intro 17302
dne 17303
mp 525 17298 17304
mp 17171 17296 17305
mp 17161 17163 17306
mp 397 4252 17307
mp 606 4252 17292
imp 2183 525
imp 481 17310
all 17311
imp 17312 89
imp 17250 17313
imp 17314 89
imp 17315 89
imp 15836 17316
mp 17315 4252 4252
intro 17318
intro 17319
mp 17317 4252 17320
intro 17321
dne 17322
mp 17312 4252 4252
intro 17324
intro 17325
mp 17314 17323 17326
intro 17327
dne 17328
spec 17311 1 17329
+ 285 69
= 17331 17154
imp 17332 89
all 17333
imp 17334 89
imp 17335 89
all 17336
imp 17337 89
spec 2009 127 17162
= 17331 17172
imp 17340 89
all 17341
imp 17342 89
imp 17343 89
all 17344
imp 17345 89
+ 621 163
= 17347 17181
imp 17348 89
all 17349
imp 17350 89
imp 17351 89
all 17352
imp 17353 89
= 17347 17190
imp 17355 89
all 17356
imp 17357 89
imp 17358 89
all 17359
imp 17360 89
imp 17197 17361
imp 17354 17362
+ 628 1461
= 17364 2054
imp 17365 89
all 17366
imp 17367 89
imp 17368 89
all 17369
imp 17370 89
= 17364 2045
imp 17372 89
all 17373
imp 17374 89
imp 17375 89
all 17376
imp 17377 89
imp 2052 17378
imp 17371 17379
all 17380
spec 2041 127 17225
spec 17381 17 17382
spec 17363 0 17383
+ 285 70
= 17164 17385
imp 17386 89
all 17387
imp 17388 89
imp 17389 89
all 17390
imp 17391 89
spec 17244 127 17246
= 70 621
imp 17394 89
all 17395
imp 17396 89
= 16593 17266
imp 17398 89
all 17399
imp 17400 89
imp 17401 89
all 17402
imp 17403 89
imp 17404 17197
imp 17397 17405
= 370 628
imp 17407 89
all 17408
imp 17409 89
+ 127 11190
+ 17 3690
= 17411 17412
imp 17413 89
all 17414
imp 17415 89
imp 17416 89
all 17417
imp 17418 89
imp 17419 2052
imp 17410 17420
all 17421
spec 2073 142 17277
spec 17422 17 17423
spec 17406 127 17424
mp 481 17425 4252
+ 142 1841
= 17251 17427
imp 17428 89
all 17429
imp 17430 89
imp 17431 89
all 17432
imp 17433 89
+ 621 12381
= 17435 17266
imp 17436 89
all 17437
imp 17438 89
imp 17439 89
all 17440
imp 17441 89
+ 17 12381
+ 621 2337
= 17443 17444
imp 17445 89
all 17446
imp 17447 89
imp 17448 89
all 17449
imp 17450 89
imp 17442 17451
+ 17 11190
= 17453 16614
imp 17454 89
all 17455
imp 17456 89
imp 17457 89
all 17458
imp 17459 89
imp 17419 17460
all 17461
spec 2064 142 4252
spec 17462 127 17463
spec 17452 17 17464
mp 17434 17465 4252
mp 16590 17426 17466
mp 17392 17393 17467
mp 17346 17384 17468
mp 525 17298 4252
mp 17171 17469 17470
mp 17338 17339 17471
mp 606 17330 17472
mp 481 17473 4252
intro 17474
intro 17475
gen 17476
mp 2089 17309 17477
intro 17478
mp 2092 17308 17479
intro 17480
intro 17481
intro 17482
gen 17483
gen 17484
gen 17485
gen 17486
mp 2101 17152 17487
intro 17488
+ 0 1006
= 2044 17490
imp 17491 89
all 17492
imp 17493 89
imp 17494 89
all 17495
imp 17496 89
+ 17 16720
= 17498 2001
imp 17499 89
all 17500
imp 17501 89
spec 17495 0 4252
+ 5 10909
= 17504 17154
spec 17500 1 4252
= 17498 1
+ 0 163
= 1 17508
= 17508 1
+ 0 1405
spec 3 1405 4252
= 17508 2
refl 17154
law 17514
subst 17513 70 1405 15824 17515
subst 17510 17511 1405 17512 17516
subst 17509 17154 1405 17517 17515
subst 10902 1405 17154 17518 15824
subst 1468 70 17154 17519 10918
+ 5 0
add0 5
law 17522
= 17498 25
refl 17504
law 17525
subst 17524 10909 0 10911 17526
subst 17507 17521 5 17523 17527
subst 17507 5 17154 17520 17528
mp 17505 17506 17529
intro 17530
mp 17502 17503 17531
intro 17532
mp 17497 4252 17533
intro 17534
gen 17535
mp 1598 4252 17536
intro 17537
dne 17538
intro 17539
gen 17540
gen 17541
mp 2078 17489 17542
intro 17543
+ 127 1841
= 16582 17545
imp 17546 89
all 17547
imp 17548 89
imp 17549 89
all 17550
imp 17551 89
+ 142 2337
= 16593 17553
imp 17554 89
all 17555
imp 17556 89
imp 17557 89
all 17558
imp 17559 89
+ 621 11190
+ 285 3690
= 17561 17562
imp 17563 89
all 17564
imp 17565 89
imp 17566 89
all 17567
imp 17568 89
* 628 462
+ 285 17570
= 17571 17553
imp 17572 89
all 17573
imp 17574 89
spec 17567 69 4252
* 621 69
+ 142 17577
+ 127 12379
= 17578 17579
spec 17573 70 4252
= 17571 1
* 12370 5
+ 142 17583
* 628 127
* 17585 17
+ 285 17586
= 17587 1
+ 285 12370
= 17589 1
= 16582 1
+ 127 12378
* 17585 5
+ 142 17593
= 17594 1
* 1 12363
+ 17596 127
* 628 163
+ 142 17598
= 1 17599
= 17599 1
+ 127 17596
+ 1 142
= 143 17603
spec 15 127 4252
spec 17604 17596 17605
= 17599 143
= 17598 1
* 621 1405
* 628 15194
= 17610 1
* 1 12370
* 5 17585
= 17613 59
* 1 628
= 2337 17615
spec 66 621 4252
spec 17616 17 17617
refl 17612
law 17619
subst 17614 12370 12363 17618 17620
* 12355 17
* 862 1
* 5 2337
= 17623 17624
spec 85 621 15223
spec 17625 17 17626
* 1841 17
* 12381 127
= 17629 1243
spec 17616 1 17617
refl 17628
law 17632
subst 17630 1841 12355 17631 17633
= 1 17629
* 11190 1
* 794 59
= 17636 17637
all 17638
spec 86 621 4252
spec 17639 1 17640
spec 12384 17 17641
subst 17635 17628 17609 17642 17633
subst 17611 17628 17622 17634 17643
subst 17611 17622 17612 17627 17644
subst 17611 17612 17596 17621 17645
= 17598 2337
refl 12379
law 17648
subst 17647 70 1405 15824 17649
subst 17608 17609 17596 17646 17650
refl 17579
law 17652
subst 17607 12379 17596 17651 17653
subst 17601 17602 17597 17606 17654
subst 17600 17579 17597 17655 17653
= 17594 143
= 17593 1
* 4276 5
= 17659 1
* 17 12355
* 127 862
= 17662 1
* 1405 621
spec 16178 621 16179
* 70 621
* 163 628
= 17667 17615
refl 17666
law 17669
subst 17668 70 1405 15824 17670
= 1 17667
spec 11153 621 16188
subst 17672 17666 17661 17673 17670
subst 17663 17666 17664 17671 17674
subst 17663 17664 17596 17665 17675
* 127 12381
= 17677 370
refl 12365
law 17679
subst 17678 1841 12355 17631 17680
* 4276 1
* 127 2337
= 17682 17683
spec 12339 621 12340
spec 17684 1 17685
subst 17660 12365 17661 17681 17686
subst 17660 17661 17596 17676 17687
= 17593 64
refl 12378
law 17690
subst 17689 12370 12363 17618 17691
subst 17658 12364 17596 17688 17692
refl 17592
law 17694
subst 17657 12378 17596 17693 17695
subst 17595 17602 17597 17606 17696
subst 17595 17597 17579 17656 17697
+ 142 64
= 16582 17699
= 1 17585
refl 12370
law 17702
subst 17701 12370 285 4252 17703
refl 2014
law 17705
subst 17700 285 12370 17704 17706
subst 17591 17592 17579 17698 17707
subst 17590 2014 17579 17708 4252
+ 285 1405
= 17587 17710
refl 17584
law 17712
subst 17711 12370 285 4252 17713
subst 17588 2013 17579 17709 17714
* 5 12363
+ 17716 142
= 1 17587
+ 142 17716
+ 1 285
= 1367 17720
spec 15 142 4252
spec 17721 17716 17722
= 17587 1367
= 17586 1
* 12363 5
* 4276 17
= 17727 1
* 17 1173
* 17 628
* 127 17730
= 17731 1
* 10367 621
spec 12323 621 12324
* 69 621
* 462 628
= 17736 17615
refl 17735
law 17738
subst 17737 69 10367 10370 17739
= 1 17736
spec 12335 621 12341
subst 17741 17735 17729 17742 17739
subst 17732 17735 17733 17740 17743
subst 17732 17733 17716 17734 17744
* 17 7742
* 628 17
* 127 17747
= 17748 370
spec 17616 5 17617
refl 17746
law 17751
subst 17749 7742 1173 17750 17752
spec 17684 5 17685
subst 17728 17746 17729 17753 17754
subst 17728 17729 17716 17745 17755
= 17586 1405
refl 17583
law 17758
subst 17757 12370 12363 17618 17759
subst 17725 17726 17716 17756 17760
subst 17724 17583 17716 17761 17713
subst 17588 17719 17717 17723 17762
subst 17718 17584 17717 17763 17713
= 17571 1367
= 17570 1
* 621 10367
* 628 2203
= 17768 1
* 5 12370
* 17 17585
= 17771 70
refl 17770
law 17773
subst 17772 12370 12363 17618 17774
* 1173 17
* 17730 1
* 17 2337
= 17777 17778
spec 11154 621 11155
spec 17779 17 17780
* 7742 17
* 17747 127
= 17783 1243
refl 17782
law 17785
subst 17784 7742 1173 17750 17786
= 1 17783
* 17747 1
* 628 70
= 17789 17790
spec 17639 5 17640
spec 17791 17 17792
subst 17788 17782 17767 17793 17786
subst 17769 17782 17776 17787 17794
subst 17769 17776 17770 17781 17795
subst 17769 17770 17716 17775 17796
= 17570 2337
refl 17577
law 17799
subst 17798 69 10367 10370 17800
subst 17766 17767 17716 17797 17801
refl 17578
law 17803
subst 17765 17577 17716 17802 17804
subst 17582 17719 17717 17723 17805
subst 17582 17717 17584 17764 17806
subst 17582 17584 17579 17715 17807
mp 17580 17581 17808
intro 17809
mp 17575 17576 17810
intro 17811
mp 17569 4252 17812
intro 17813
gen 17814
mp 2017 4252 17815
intro 17816
dne 17817
mp 17560 4252 17818
intro 17819
gen 17820
mp 2020 4252 17821
intro 17822
dne 17823
mp 17552 4252 17824
intro 17825
gen 17826
mp 2068 4252 17827
intro 17828
dne 17829
intro 17830
intro 17831
gen 17832
gen 17833
gen 17834
gen 17835
mp 2075 17544 17836
intro 17837
spec 16588 1 4252
= 2045 2044
spec 16576 5 4252
+ 142 11112
= 1 17842
refl 2044
law 17844
subst 17843 2044 2045 4252 17845
mp 17840 17841 17846
intro 17847
mp 16578 17839 17848
intro 17849
mp 16590 4252 17850
intro 17851
gen 17852
mp 2048 4252 17853
intro 17854
dne 17855
mp 16581 4252 17856
intro 17857
gen 17858
mp 2051 4252 17859
intro 17860
dne 17861
intro 17862
gen 17863
gen 17864
gen 17865
mp 2065 17838 17866
intro 17867
= 17251 17545
imp 17869 89
all 17870
imp 17871 89
imp 17872 89
all 17873
imp 17874 89
= 17435 17553
imp 17876 89
all 17877
imp 17878 89
imp 17879 89
all 17880
imp 17881 89
+ 628 11190
= 17883 17562
imp 17884 89
all 17885
imp 17886 89
imp 17887 89
all 17888
imp 17889 89
+ 794 13138
+ 621 3270
= 17891 17892
imp 17893 89
all 17894
imp 17895 89
imp 17896 89
all 17897
imp 17898 89
* 794 148
+ 628 17900
= 17901 17562
imp 17902 89
all 17903
imp 17904 89
spec 17897 150 4252
* 628 150
+ 621 17907
* 628 25
+ 142 17909
= 17908 17910
spec 17903 25 4252
= 17901 1
+ 621 17585
+ 17914 12381
+ 628 11172
* 794 17
+ 17916 17917
= 17918 1
+ 285 17747
+ 17920 12381
+ 621 17035
+ 17922 17917
= 17923 1
+ 16593 17747
+ 621 17917
+ 17926 17035
= 17927 1
+ 17553 17747
+ 285 11190
+ 17930 17035
= 17931 1
+ 17730 142
+ 17615 17933
* 794 150
+ 285 17935
= 1 17936
= 17936 1
+ 17615 17730
+ 142 17939
* 127 794
+ 1051 17941
+ 285 17942
= 17943 1
+ 142 17730
+ 17615 17945
+ 285 17941
+ 1051 17947
+ 1051 1
= 17948 17949
spec 17721 17730 17722
refl 17946
law 17952
subst 17950 17945 17933 17951 17953
+ 285 17949
+ 1051 1367
= 17955 17956
+ 621 8
+ 5 1792
= 17958 17959
all 17960
spec 34 142 4252
spec 17961 17615 17962
spec 17957 17730 17963
subst 17944 17946 17934 17954 17964
= 17936 1367
= 17935 1
* 628 42
+ 5 127
* 794 17969
= 17970 1
+ 2337 17747
+ 11190 17035
= 17973 1
+ 17615 17747
+ 1051 17035
= 17976 17949
= 3690 4277
spec 66 628 4252
spec 17978 17 17979
refl 17975
law 17981
subst 17977 17747 17730 17980 17982
+ 1 17035
= 17973 17984
spec 17978 1 17979
refl 17972
law 17987
subst 17985 2337 17615 17986 17988
subst 17974 17975 17939 17983 17989
* 794 8
+ 11190 3690
= 17991 17992
* 827 8
+ 13138 3270
= 17994 17995
all 17996
spec 74 628 4252
spec 17997 1 17998
spec 17993 17 17999
subst 17971 17972 17939 17990 18000
= 17935 3690
+ 1 127
= 128 18003
spec 15 17 4252
spec 18004 1 18005
refl 17909
law 18007
subst 18002 25 42 18006 18008
subst 17967 17968 17939 18001 18009
refl 17910
law 18011
subst 17966 17909 17939 18010 18012
subst 17938 17940 17934 17965 18013
subst 17937 17910 17934 18014 18012
+ 17615 142
+ 18016 17730
+ 1051 285
+ 18018 17941
= 18019 1
+ 18018 1
= 18021 17956
+ 11184 5
+ 18023 1
+ 11184 8
= 18024 18025
all 18026
spec 23 17615 4252
spec 18027 142 18028
spec 18022 17730 18029
subst 18020 17946 17934 17954 18030
+ 18016 17747
+ 18018 17035
= 18033 18021
refl 18032
law 18035
subst 18034 17747 17730 17980 18036
= 17931 17984
= 17930 1
+ 142 17615
spec 17721 17615 17722
= 17930 1367
refl 17553
law 18043
subst 18042 2337 17615 17986 18044
subst 18039 18040 18016 18041 18045
refl 17929
law 18047
subst 18038 17553 18016 18046 18048
subst 17932 18032 18017 18037 18049
subst 17932 18017 17934 18031 18050
subst 17932 17934 17910 18015 18051
= 17927 17984
refl 17925
law 18054
subst 18053 16593 17553 4252 18055
subst 17928 17929 17910 18052 18056
+ 17730 285
+ 862 18058
= 1 17927
+ 862 285
+ 18061 17730
* 17 794
+ 18063 621
+ 18064 17941
= 18065 1
+ 285 17730
+ 862 18067
+ 621 17941
+ 18063 18069
+ 18063 1
= 18070 18071
+ 1 621
= 1792 18073
spec 15 285 4252
spec 18074 17730 18075
refl 18068
law 18077
subst 18072 18067 18058 18076 18078
+ 18064 1
+ 18063 1792
= 18080 18081
* 127 827
+ 18083 5
+ 18084 1
+ 18083 8
= 18085 18086
all 18087
spec 23 862 4252
spec 18088 285 18089
spec 18082 17730 18090
subst 18066 18068 18059 18079 18091
+ 18061 17747
+ 18064 17035
= 18094 18080
refl 18093
law 18096
subst 18095 17747 17730 17980 18097
= 17926 1
+ 285 862
spec 18074 862 18075
= 17926 1792
spec 17978 5 17979
refl 16593
law 18104
subst 18102 12381 862 18103 18105
subst 18099 18100 18061 18101 18106
subst 18053 16593 18061 18107 18055
subst 17928 18093 18062 18098 18108
subst 17928 18062 18059 18092 18109
subst 18060 17925 18059 18110 18055
+ 18058 862
+ 17941 621
+ 18113 18063
= 18114 1
+ 17730 18061
+ 17941 18071
+ 17941 1
+ 18063 18118
= 18117 18119
* 142 827
+ 18121 8
+ 18121 1
+ 5 18123
= 18122 18124
all 18125
spec 34 17730 4252
spec 18126 862 18127
spec 18120 285 18128
+ 17730 18100
+ 621 18063
+ 17941 18131
= 18132 18118
refl 18130
law 18134
subst 18133 18100 18061 18101 18135
+ 18113 1
+ 17941 1792
= 18137 18138
+ 18121 5
+ 18140 1
= 18141 18122
all 18142
spec 23 17730 4252
spec 18143 285 18144
spec 18139 862 18145
subst 18115 18130 18116 18136 18146
subst 18115 18116 18059 18129 18147
+ 18058 12381
+ 18113 17917
= 18150 18137
refl 18149
law 18152
subst 18151 12381 862 18103 18153
+ 1 17917
= 17923 18155
= 17922 1
= 17922 1792
refl 17920
law 18159
subst 18158 17747 17730 17980 18160
subst 18157 18067 18058 18076 18161
refl 17921
law 18163
subst 18156 17920 18058 18162 18164
subst 17924 18149 18112 18154 18165
subst 17924 18112 18059 18148 18166
subst 17924 18059 17925 18111 18167
subst 17924 17925 17910 18057 18168
= 17918 18155
refl 17915
law 18171
subst 18170 17914 17920 4252 18172
subst 17919 17921 17910 18169 18173
+ 4276 621
+ 862 18175
= 1 17918
+ 18175 862
+ 3529 628
+ 18179 18063
= 18180 1
+ 862 621
+ 4276 18182
+ 3529 18071
+ 3529 1
+ 18063 18185
= 18184 18186
+ 3543 8
+ 3543 1
+ 5 18189
= 18188 18190
all 18191
spec 34 4276 4252
spec 18192 862 18193
spec 18187 621 18194
+ 621 862
+ 4276 18196
+ 628 18063
+ 3529 18198
= 18199 18185
+ 1 628
= 2293 18201
spec 15 621 4252
spec 18202 862 18203
refl 18197
law 18205
subst 18200 18196 18182 18204 18206
+ 18179 1
+ 3529 2293
= 18208 18209
+ 3543 5
+ 18211 1
= 18212 18188
all 18213
spec 23 4276 4252
spec 18214 621 18215
spec 18210 862 18216
subst 18181 18197 18183 18207 18217
subst 18181 18183 18176 18195 18218
+ 18175 12381
+ 18179 17917
= 18221 18208
refl 18220
law 18223
subst 18222 12381 862 18103 18224
= 17916 1
+ 621 4276
spec 18202 4276 18203
= 17916 2293
spec 17978 127 17979
refl 17914
law 18231
subst 18229 17585 4276 18230 18232
subst 18226 18227 18175 18228 18233
subst 18170 17914 18175 18234 18172
subst 17919 18220 18178 18225 18235
subst 17919 18178 18176 18219 18236
subst 18177 17915 18176 18237 18172
+ 862 4276
+ 621 18239
+ 18063 3529
+ 628 18241
= 18242 1
+ 862 18227
+ 628 3529
+ 18063 18245
= 18246 18071
refl 18244
law 18248
subst 18247 18227 18175 18228 18249
+ 628 18071
+ 18063 2293
= 18251 18252
+ 794 8
+ 5 3630
= 18254 18255
all 18256
spec 34 621 4252
spec 18257 862 18258
spec 18253 4276 18259
subst 18243 18244 18176 18250 18260
= 17901 2293
= 17900 1
* 628 17969
+ 17 142
* 794 18265
= 18266 1
+ 12381 17585
+ 17917 11172
= 18269 1
+ 862 17585
+ 18063 11172
= 18272 18071
refl 18271
law 18274
subst 18273 17585 4276 18230 18275
+ 1 11172
= 18269 18277
refl 18268
law 18279
subst 18278 12381 862 18103 18280
subst 18270 18271 18239 18276 18281
* 794 25
+ 17917 3690
= 18283 18284
spec 17997 5 17998
spec 18285 127 18286
subst 18267 18268 18239 18282 18287
= 17900 3690
spec 17604 5 17605
refl 17907
law 18291
subst 18289 150 17969 18290 18292
subst 18263 18264 18239 18288 18293
refl 17908
law 18295
subst 18262 17907 18239 18294 18296
subst 17913 18240 18176 18261 18297
subst 17913 18176 17915 18238 18298
subst 17913 17915 17910 18174 18299
mp 17911 17912 18300
intro 18301
mp 17905 17906 18302
intro 18303
mp 17899 4252 18304
intro 18305
gen 18306
mp 17556 4252 18307
intro 18308
dne 18309
mp 17890 4252 18310
intro 18311
gen 18312
mp 17559 4252 18313
intro 18314
dne 18315
mp 17882 4252 18316
intro 18317
gen 18318
mp 2017 4252 18319
intro 18320
dne 18321
mp 17875 4252 18322
intro 18323
gen 18324
mp 2020 4252 18325
intro 18326
dne 18327
intro 18328
intro 18329
gen 18330
gen 18331
gen 18332
gen 18333
mp 2043 17868 18334
intro 18335
+ 127 161
= 1006 18337
imp 18338 89
all 18339
imp 18340 89
= 1006 161
imp 18342 89
all 18343
imp 18344 89
+ 142 5
= 1417 18346
imp 18347 89
all 18348
imp 18349 89
= 1417 142
imp 18351 89
all 18352
imp 18353 89
imp 18350 18354
imp 1555 18355
= 1841 18
imp 18357 89
all 18358
imp 18359 89
= 1841 17
imp 18361 89
all 18362
imp 18363 89
imp 18360 18364
imp 1882 18365
all 18366
spec 1998 127 4252
spec 18367 17 18368
spec 18356 163 18369
= 163 163
spec 18343 5 4252
refl 163
law 18373
mp 18371 18372 18374
intro 18375
mp 18345 18370 18376
= 370 2000
spec 18339 1 4252
= 1461 1
= 1 18337
refl 2000
law 18382
subst 18381 2000 2001 4252 18383
+ 0 1461
= 1 18385
= 18385 1
+ 0 1243
spec 3 1243 4252
= 18385 2
refl 2001
law 18391
subst 18390 370 1243 15265 18392
subst 18387 18388 1243 18389 18393
subst 18386 2001 1243 18394 18392
subst 18380 1243 2001 18395 15265
subst 18380 2001 2000 18384 18396
mp 18378 18379 18397
intro 18398
mp 18341 18377 18399
mp 2069 4252 18400
intro 18401
gen 18402
mp 2004 4252 18403
intro 18404
dne 18405
mp 374 4252 18406
intro 18407
gen 18408
mp 2007 4252 18409
intro 18410
dne 18411
intro 18412
gen 18413
gen 18414
mp 2011 18336 18415
intro 18416
+ 5 17
= 370 18418
imp 18419 89
all 18420
imp 18421 89
= 1006 17
imp 18423 89
all 18424
imp 18425 89
= 1006 18
imp 18427 89
all 18428
imp 18429 89
imp 18430 1010
imp 18426 18431
= 1417 18
imp 18433 89
all 18434
imp 18435 89
imp 18436 1555
imp 1421 18437
all 18438
spec 1993 17 4252
spec 18439 1 18440
spec 18432 5 18441
mp 1096 18442 4252
spec 16843 1 16844
subst 1010 8 13 18444 4252
mp 18422 18443 18445
intro 18446
intro 18447
gen 18448
gen 18449
gen 18450
mp 1999 18417 18451
intro 18452
= 1006 2390
imp 18454 89
all 18455
= 1417 127
imp 18457 89
all 18458
imp 18459 89
+ 14068 1
= 18461 142
imp 18462 89
all 18463
imp 18464 89
subst 1260 17 0 4252 10207
spec 102 142 4252
subst 1882 0 17 18466 18467
intro 18468
= 128 0
imp 18470 89
all 18471
imp 18472 89
spec 1916 17 4252
+ 127 142
+ 18475 1
+ 0 142
= 18476 18477
imp 18478 89
all 18479
imp 18480 89
+ 18346 1
+ 0 5
= 18482 18483
imp 18484 89
all 18485
imp 18486 89
= 143 0
imp 18488 89
all 18489
imp 18490 89
imp 18487 18491
+ 584 1
= 18493 18
imp 18494 89
all 18495
imp 18496 89
imp 18497 10872
all 18498
spec 181 17 4252
spec 18499 0 18500
spec 18492 127 18501
= 18461 18477
imp 18503 89
all 18504
imp 18505 89
= 18476 14068
imp 18507 89
all 18508
imp 18509 89
+ 142 285
+ 18511 1
= 18512 14187
imp 18513 89
all 18514
imp 18515 89
+ 14187 1
= 18517 5
imp 18518 89
all 18519
imp 18520 89
= 18512 5
imp 18522 89
all 18523
imp 18524 89
imp 18521 18525
imp 18516 18526
+ 0 127
+ 285 621
+ 18529 1
= 18530 17
imp 18531 89
all 18532
imp 18533 89
= 18530 5
imp 18535 89
all 18536
imp 18537 89
imp 123 18538
imp 18534 18539
all 18540
+ 17 127
spec 140 18542 4252
spec 18541 2390 18543
spec 18527 18528 18544
= 18542 2390
= 18475 1
imp 18547 18525
spec 125 18542 4252
spec 18548 2390 18549
spec 17604 17 17605
refl 2390
law 18552
subst 14069 2390 18542 18551 18553
mp 18546 18550 18554
mp 18510 18545 18555
= 143 18477
imp 18557 89
all 18558
imp 18559 89
= 18517 285
imp 18561 89
all 18562
imp 18563 89
imp 10876 18521
imp 18564 18565
+ 621 285
+ 18567 1
= 18568 17
imp 18569 89
all 18570
imp 18571 89
= 18568 5
imp 18573 89
all 18574
imp 18575 89
imp 123 18576
imp 18572 18577
all 18578
spec 140 2390 4252
spec 18579 127 18580
spec 18566 18528 18581
mp 18465 18582 4252
= 127 18528
imp 4538 10876
spec 125 127 4252
spec 18585 18528 18586
= 1 18477
spec 3 127 4252
refl 18528
law 18590
subst 18588 18528 127 18589 18591
mp 18584 18587 18592
mp 18560 18583 18593
mp 18506 18556 18594
mp 18481 18502 18595
mp 18473 18474 18596
mp 942 18469 18597
intro 18598
= 16982 142
imp 18600 89
all 18601
imp 18602 89
= 18461 2012
imp 18604 89
all 18605
imp 18606 89
= 18517 12370
imp 18608 89
all 18609
imp 18610 89
+ 12370 1
= 18612 5
imp 18613 89
all 18614
imp 18615 89
imp 18616 18521
imp 18611 18617
spec 18579 1006 18580
spec 18618 127 18619
= 2390 1006
= 14068 1
imp 18622 18521
spec 125 2390 4252
spec 18623 1006 18624
= 1 2012
refl 1006
law 18627
subst 18626 1006 2390 4252 18628
mp 18621 18625 18629
mp 18607 18620 18630
= 16773 142
imp 18632 89
all 18633
imp 18634 89
= 16982 11112
imp 18636 89
all 18637
imp 18638 89
= 18612 11136
imp 18640 89
all 18641
imp 18642 89
+ 11136 1
= 18644 5
imp 18645 89
all 18646
imp 18647 89
imp 18648 18616
imp 18643 18649
+ 17585 1
= 18651 17
imp 18652 89
all 18653
imp 18654 89
= 18651 5
imp 18656 89
all 18657
imp 18658 89
imp 123 18659
imp 18655 18660
all 18661
spec 140 1006 4252
spec 18662 1461 18663
spec 18650 127 18664
= 1367 285
imp 18666 89
all 18667
imp 18668 89
= 1792 621
imp 18670 89
all 18671
imp 18672 89
= 18612 7742
imp 18674 89
all 18675
imp 18676 89
imp 123 18677
imp 18673 18678
= 2293 628
imp 18680 89
all 18681
imp 18682 89
+ 17747 1
= 18684 12381
imp 18685 89
all 18686
imp 18687 89
imp 123 18688
imp 18683 18689
all 18690
= 3630 127
imp 18692 89
all 18693
imp 18694 89
+ 17917 1
= 18696 163
imp 18697 89
all 18698
imp 18699 89
imp 123 18700
imp 18695 18701
all 18702
all 18703
spec 172 142 4252
spec 18704 142 18705
spec 18691 1 18706
spec 18679 5 18707
spec 107 142 4252
mp 18669 18708 18709
imp 401 393
spec 221 5 4252
spec 18711 1 18712
mp 215 18713 4252
mp 219 18710 18714
mp 18639 18665 18715
= 1461 127
= 11112 1
imp 18718 18648
spec 125 1461 4252
spec 18719 127 18720
mp 18717 18721 4252
mp 18635 18716 18722
mp 18603 18631 18723
mp 18465 18599 18724
mp 18460 4252 18725
intro 18726
= 1841 142
imp 18728 89
all 18729
imp 18730 89
spec 18729 1 4252
= 16574 14068
+ 1 7742
= 18734 17603
= 7742 142
imp 18735 18736
+ 1 17747
= 18738 13
= 17747 5
imp 18739 18740
all 18741
spec 46 1417 4252
spec 18742 127 18743
spec 18737 142 18744
= 17251 1
+ 11112 1417
+ 11136 7742
= 18748 1
* 285 25
* 621 150
= 18751 1
= 18751 1841
refl 18750
law 18754
subst 18753 25 5 4252 18755
subst 18752 2012 14068 4252 18756
= 1 18751
* 621 128
+ 11136 1841
= 18759 18760
* 628 8
+ 12381 2337
= 18762 18763
all 18764
spec 74 285 4252
spec 18765 17 18766
spec 18761 1 18767
subst 18758 18750 18747 18768 18755
subst 18749 18750 14068 18757 18769
= 17251 18734
= 1 11136
refl 11112
law 18773
subst 18772 11112 142 4252 18774
refl 16574
law 18776
subst 18771 142 11112 18775 18777
subst 18746 18747 14068 18770 18778
mp 18733 18745 18779
mp 18457 18732 18780
intro 18781
mp 18731 4252 18782
intro 18783
gen 18784
mp 122 4252 18785
intro 18786
dne 18787
mp 18460 4252 18788
intro 18789
mp 215 18727 18790
intro 18791
dne 18792
mp 18460 4252 18793
intro 18794
gen 18795
mp 18456 4252 18796
intro 18797
dne 18798
mp 18426 4252 18799
intro 18800
gen 18801
mp 373 4252 18802
intro 18803
dne 18804
intro 18805
intro 18806
gen 18807
gen 18808
gen 18809
mp 1994 18453 18810
intro 18811
mp 1969 4252 4252
intro 18813
intro 18814
mp 1971 4252 18815
intro 18816
dne 18817
mp 397 4252 4252
intro 18819
intro 18820
mp 1968 18818 18821
intro 18822
dne 18823
mp 397 4252 18824
mp 1971 4252 17301
intro 18826
dne 18827
mp 525 4252 18828
imp 606 525
imp 481 18830
all 18831
imp 18832 89
imp 6889 18833
imp 18834 89
imp 18835 89
imp 15836 18836
mp 18835 4252 4252
intro 18838
intro 18839
mp 18837 4252 18840
intro 18841
dne 18842
mp 18832 4252 4252
intro 18844
intro 18845
mp 18834 18843 18846
intro 18847
dne 18848
spec 18831 1 18849
mp 606 18850 4252
mp 525 18851 4252
intro 18852
intro 18853
gen 18854
mp 1975 18829 18855
intro 18856
mp 1978 18825 18857
intro 18858
intro 18859
gen 18860
gen 18861
gen 18862
mp 1985 18812 18863
intro 18864
imp 3163 89
all 18866
imp 18867 89
imp 361 18868
spec 1140 5 4252
spec 18869 1 18870
mp 361 18871 10899
imp 1940 89
all 18873
imp 18874 89
imp 16770 89
all 18876
imp 18877 89
spec 18876 1 4252
imp 1150 16770
imp 1466 16796
all 18881
imp 16889 16822
all 18883
all 18884
spec 1944 127 4252
spec 18885 17 18886
spec 18882 5 18887
spec 18880 1 18888
mp 1132 18889 4252
mp 1940 18879 18890
intro 18891
mp 18878 4252 18892
intro 18893
gen 18894
mp 1134 4252 18895
intro 18896
dne 18897
mp 18875 4252 18898
intro 18899
gen 18900
mp 1137 18872 18901
intro 18902
dne 18903
mp 1961 4252 18904
intro 18905
= 5 5
imp 206 18907
+ 59 17
= 18909 17
imp 18910 89
all 18911
imp 18912 89
imp 18913 89
imp 201 18914
imp 18915 89
imp 361 18916
imp 18917 89
imp 18908 18918
imp 18919 89
spec 1959 5 4252
intro 6839
mp 18908 4252 18922
mp 361 10699 4252
mp 9844 18924 10724
intro 18925
dne 18926
intro 18927
mp 18917 18923 18928
intro 18929
mp 18920 18921 18930
intro 18931
mp 1961 4252 18932
intro 18933
mp 207 18906 18934
intro 18935
dne 18936
gen 18937
gen 18938
mp 1963 18865 18939
intro 18940
spec 9846 17 9847
= 328 183
imp 18943 89
all 18944
imp 18945 89
imp 201 361
imp 18946 18947
spec 10712 208 10713
spec 18948 17 18949
imp 112 356
spec 190 0 4252
spec 18951 1 18952
mp 112 18953 10894
mp 356 18950 18954
mp 1131 4252 16393
intro 18956
dne 18957
mp 532 18955 18958
mp 602 18942 18959
mp 16377 18960 18466
intro 18961
dne 18962
intro 18963
mp 1928 4252 18964
mp 532 4252 18958
spec 1931 5 4252
mp 1131 4252 16904
intro 18968
dne 18969
mp 1129 18967 18970
intro 18971
mp 1933 18966 18972
intro 18973
intro 18974
mp 1937 18965 18975
intro 18976
intro 18977
gen 18978
gen 18979
gen 18980
gen 18981
mp 1945 18941 18982
intro 18983
mp 102 4252 16135
spec 92 1 4252
mp 92 4252 18986
gen 7166
mp 1920 18987 18988
intro 18989
mp 1923 18985 18990
intro 18991
gen 18992
mp 1927 18984 18993
intro 18994
spec 229 1 4252
spec 228 0 18996
mp 1915 18997 4252
mp 112 18998 10894
intro 18999
gen 19000
mp 1917 18995 19001
intro 19002
imp 2368 2331
imp 19004 89
imp 19005 89
all 19006
imp 19007 89
imp 19008 2345
imp 19009 89
imp 19010 89
imp 2494 19011
imp 19012 89
imp 19013 89
imp 2354 19014
imp 19015 89
imp 6984 1545
imp 19017 89
imp 19018 89
all 19019
imp 19020 89
imp 19021 2502
imp 19022 89
imp 19023 89
imp 4943 19024
imp 19025 89
imp 19026 89
imp 6973 19027
imp 19028 89
= 17 142
imp 19029 19030
imp 19016 19031
imp 7105 6535
imp 19033 89
imp 19034 89
all 19035
imp 19036 89
imp 19037 13702
imp 19038 89
imp 19039 89
imp 6805 19040
imp 19041 89
imp 19042 89
imp 7094 19043
imp 19044 89
imp 19045 7022
imp 14301 19046
all 19047
all 19048
= 1243 827
imp 19050 89
imp 3965 19051
imp 19052 89
imp 19053 89
all 19054
imp 19055 89
= 3975 127
imp 19057 89
all 19058
imp 19059 89
imp 19060 89
imp 4442 19061
imp 2608 19062
imp 19063 89
imp 19056 19064
imp 19065 89
imp 19066 89
imp 5374 19067
imp 19068 89
imp 19069 89
imp 3933 19070
imp 19071 89
imp 7214 1467
imp 19072 19073
all 19074
all 19075
all 19076
imp 2938 1831
imp 19078 89
imp 19079 89
all 19080
imp 19081 89
= 2697 127
imp 19083 89
all 19084
imp 19085 89
imp 19086 89
imp 1311 19087
imp 2695 19088
imp 19089 89
imp 19082 19090
imp 19091 89
imp 19092 89
imp 1798 19093
imp 19094 89
imp 19095 89
imp 2922 19096
imp 19097 89
imp 13864 1467
imp 19098 19099
all 19100
all 19101
all 19102
all 19103
spec 1901 285 4252
spec 19104 142 19105
spec 19077 5 19106
spec 19049 1 19107
spec 7070 127 19108
spec 19032 17 19109
mp 1894 19110 4252
mp 1857 19111 4252
mp 16733 4252 19112
intro 19113
gen 19114
mp 1904 4252 19115
intro 19116
dne 19117
intro 19118
gen 19119
intro 19120
gen 19121
gen 19122
gen 19123
gen 19124
mp 1912 19003 19125
intro 19126
imp 1796 89
= 8 285
imp 19129 89
all 19130
imp 19131 89
imp 19132 4538
imp 10876 19133
spec 229 127 4252
spec 19134 5 19135
imp 1829 2183
all 19137
imp 19138 1729
imp 1729 19138
imp 19140 89
imp 19139 19141
imp 1873 1304
all 19143
imp 2368 1544
all 19145
imp 6984 2561
all 19147
= 1367 127
imp 19149 89
all 19150
imp 19151 89
imp 19148 19152
imp 19152 19148
imp 19154 89
imp 19153 19155
imp 19156 89
imp 2378 19157
imp 19146 19158
imp 1551 19159
imp 2281 19160
imp 4402 6465
all 19162
imp 4918 3802
imp 19164 89
imp 19165 89
imp 265 19166
imp 19167 89
imp 19168 89
all 19169
imp 19170 89
imp 19171 89
all 19172
imp 19173 89
imp 19174 2285
all 19175
= 1792 17
imp 19177 89
all 19178
imp 19179 89
imp 19176 19180
imp 19180 19176
imp 19182 89
imp 19181 19183
imp 19184 89
imp 3695 19185
imp 19163 19186
imp 6472 19187
imp 3222 19188
all 19189
imp 7105 994
all 19191
imp 3256 606
all 19193
= 2293 17
imp 19195 89
all 19196
imp 19197 89
imp 19194 19198
imp 19198 19194
imp 19200 89
imp 19199 19201
imp 19202 89
imp 3275 19203
imp 19192 19204
imp 1005 19205
imp 3268 19206
all 19207
all 19208
imp 7198 994
all 19210
imp 3965 606
all 19212
imp 19213 1729
imp 1729 19213
imp 19215 89
imp 19214 19216
imp 19217 89
imp 3980 19218
imp 19211 19219
imp 1005 19220
imp 2608 19221
all 19222
all 19223
all 19224
spec 1742 285 4252
spec 19225 127 19226
spec 19209 142 19227
spec 19190 5 19228
spec 19161 1 19229
= 2293 5
imp 19231 89
all 19232
imp 19233 89
imp 19234 89
imp 19235 4951
spec 351 285 4252
spec 19236 51 19237
mp 19128 19238 4252
mp 1840 19230 19239
mp 1311 19240 4252
imp 2510 19146
imp 7067 19163
all 19243
imp 7105 995
imp 19245 89
imp 19246 89
all 19247
imp 19248 89
imp 1005 3275
imp 3268 19250
imp 19251 89
imp 19249 19252
imp 19253 89
imp 19254 89
imp 943 19255
imp 19256 89
imp 19257 89
imp 7094 19258
imp 19259 89
imp 19260 19192
all 19261
all 19262
spec 1748 285 4252
spec 19263 142 19264
spec 19244 5 19265
spec 19242 1 19266
mp 1894 19267 4252
mp 19144 19241 19268
imp 2510 2501
imp 7067 7058
all 19271
imp 19260 19251
all 19273
all 19274
spec 1753 285 4252
spec 19275 142 19276
spec 19272 5 19277
spec 19270 1 19278
mp 1894 19279 4252
mp 1840 19280 19239
mp 1311 19281 4252
mp 1883 19269 19282
mp 19139 4252 4252
intro 19284
intro 19285
mp 19142 19283 19286
intro 19287
dne 19288
imp 19029 19148
imp 4402 2285
all 19291
imp 7067 19292
all 19293
imp 7105 606
all 19295
imp 19260 19296
all 19297
all 19298
spec 1760 285 4252
spec 19299 142 19300
spec 19294 127 19301
spec 19290 17 19302
mp 1857 19303 4252
mp 19138 19289 19304
mp 1729 19136 19305
imp 1873 2183
all 19307
imp 19308 16249
imp 16249 19308
imp 19310 89
imp 19309 19311
imp 1829 1830
all 19313
imp 6984 1544
all 19315
imp 2368 2561
all 19317
= 128 285
imp 19319 89
all 19320
imp 19321 89
imp 19318 19322
imp 19322 19318
imp 19324 89
imp 19323 19325
imp 19326 89
imp 2378 19327
imp 19316 19328
imp 1551 19329
imp 2281 19330
imp 6601 2285
all 19332
imp 19333 1729
imp 1729 19333
imp 19335 89
imp 19334 19336
imp 19337 89
imp 3695 19338
imp 19163 19339
imp 6472 19340
imp 3222 19341
all 19342
imp 14283 606
all 19344
imp 19345 10872
imp 10872 19345
imp 19347 89
imp 19346 19348
imp 19349 89
imp 3275 19350
imp 19192 19351
imp 1005 19352
imp 3268 19353
all 19354
all 19355
spec 19225 5 19226
spec 19356 142 19357
spec 19343 127 19358
spec 19331 17 19359
mp 1840 19360 19239
mp 1311 19361 4252
imp 19029 19316
spec 19244 127 19265
spec 19363 17 19364
mp 1857 19365 4252
mp 19314 19362 19366
imp 19029 2501
spec 19272 127 19277
spec 19368 17 19369
mp 1857 19370 4252
mp 1840 19371 19239
mp 1311 19372 4252
mp 1846 19367 19373
mp 19309 4252 4252
intro 19375
intro 19376
mp 19312 19374 19377
intro 19378
dne 19379
imp 2510 19318
spec 19294 5 19301
spec 19381 1 19382
mp 1894 19383 4252
mp 19308 19380 19384
mp 16249 19306 19385
mp 1467 4252 19386
intro 19387
imp 1873 1765
imp 19389 89
imp 19390 89
all 19391
imp 19392 89
imp 1771 1883
imp 1840 19394
imp 19395 89
imp 19393 19396
imp 19397 89
imp 19398 89
imp 1763 19399
imp 19400 89
imp 19401 89
imp 1858 19402
imp 19403 89
imp 1762 942
imp 2368 1765
imp 19406 89
imp 19407 89
all 19408
imp 19409 89
imp 1771 2378
imp 2281 19411
imp 19412 89
imp 19410 19413
imp 19414 89
imp 19415 89
imp 19405 19416
imp 19417 89
imp 19418 89
imp 2354 19419
imp 19420 89
imp 19421 942
imp 4402 1765
imp 19423 89
imp 19424 89
all 19425
imp 19426 89
imp 1771 3695
imp 3222 19428
imp 19429 89
imp 19427 19430
imp 19431 89
imp 19432 89
imp 1763 19433
imp 19434 89
imp 19435 89
imp 7051 19436
imp 19437 89
imp 19438 940
all 19439
spec 1785 285 4252
spec 19440 5 19441
spec 19422 1 19442
imp 206 942
= 1405 5
imp 19445 89
imp 2368 19446
imp 19447 89
imp 19448 89
all 19449
imp 19450 89
imp 207 2342
imp 2281 19452
imp 19453 89
imp 19451 19454
imp 19455 89
imp 19456 89
imp 19444 19457
imp 19458 89
imp 19459 89
imp 2354 19460
imp 19461 89
subst 19462 142 0 4252 4252
mp 19404 19443 19463
subst 1037 5 0 19464 6839
imp 1762 1049
imp 16130 89
imp 1829 19467
imp 19468 89
imp 19469 89
all 19470
imp 19471 89
imp 1771 1846
imp 1840 19473
imp 19474 89
imp 19472 19475
imp 19476 89
imp 19477 89
imp 19466 19478
imp 19479 89
imp 19480 89
imp 1797 19481
imp 19482 89
imp 1762 1268
imp 6984 1765
imp 19485 89
imp 19486 89
all 19487
imp 19488 89
imp 19489 19413
imp 19490 89
imp 19491 89
imp 19484 19492
imp 19493 89
imp 19494 89
imp 6973 19495
imp 19496 89
imp 19497 1268
spec 19440 127 19441
spec 19498 17 19499
imp 206 1268
= 7264 5
imp 19502 89
imp 6984 19503
imp 19504 89
imp 19505 89
all 19506
imp 19507 89
= 2337 142
imp 19509 89
all 19510
imp 19511 89
imp 19512 89
imp 207 19513
imp 2281 19514
imp 19515 89
imp 19508 19516
imp 19517 89
imp 19518 89
imp 19501 19519
imp 19520 89
imp 19521 89
imp 6973 19522
imp 19523 89
subst 19524 142 0 4252 4252
mp 19483 19500 19525
subst 4538 0 5 19465 19526
mp 1467 4252 19527
intro 19528
mp 1311 19388 19529
intro 19530
dne 19531
mp 1467 4252 19532
intro 19533
imp 2510 2354
imp 7067 7051
all 19536
imp 19260 7094
all 19538
all 19539
spec 1790 285 4252
spec 19540 142 19541
spec 19537 5 19542
spec 19535 1 19543
mp 1894 19544 4252
mp 1796 19545 4252
subst 1037 5 0 19546 6839
imp 19029 6973
spec 19537 127 19542
spec 19548 17 19549
mp 1857 19550 4252
mp 1796 19551 4252
subst 4538 0 5 19547 19552
mp 1467 4252 19553
intro 19554
mp 19128 19534 19555
intro 19556
dne 19557
intro 19558
intro 19559
gen 19560
gen 19561
gen 19562
gen 19563
gen 19564
gen 19565
mp 1902 19127 19566
intro 19567
mp 939 4252 4252
intro 19569
mp 1013 4252 4252
intro 19571
intro 19572
mp 1015 4252 19573
intro 19574
dne 19575
mp 1013 19570 19576
intro 19577
mp 1000 4252 4252
intro 19579
intro 19580
mp 1015 4252 19581
intro 19582
dne 19583
mp 1000 19578 19584
intro 19585
mp 1016 4252 4252
intro 19587
intro 19588
mp 1018 4252 19589
intro 19590
dne 19591
mp 1016 19586 19592
intro 19593
mp 943 4252 4252
intro 19595
intro 19596
mp 1018 4252 19597
intro 19598
dne 19599
mp 943 19594 19600
intro 19601
mp 1019 4252 4252
intro 19603
intro 19604
mp 1021 4252 19605
intro 19606
dne 19607
mp 1019 19602 19608
intro 19609
mp 941 4252 4252
intro 19611
intro 19612
mp 1021 4252 19613
intro 19614
dne 19615
mp 941 19610 19616
intro 19617
mp 1022 19618 4252
intro 19619
intro 19620
gen 19621
gen 19622
gen 19623
gen 19624
mp 1791 19568 19625
intro 19626
mp 1762 4252 7136
intro 19628
mp 1773 4252 4252
intro 19630
intro 19631
mp 1775 4252 19632
intro 19633
dne 19634
mp 1773 19629 19635
intro 19636
mp 1770 4252 4252
intro 19638
intro 19639
mp 1775 4252 19640
intro 19641
dne 19642
mp 1770 19637 19643
intro 19644
mp 1776 4252 4252
intro 19646
intro 19647
mp 1778 4252 19648
intro 19649
dne 19650
mp 1776 19645 19651
intro 19652
mp 1763 4252 4252
intro 19654
intro 19655
mp 1778 4252 19656
intro 19657
dne 19658
mp 1763 19653 19659
intro 19660
mp 1779 4252 4252
intro 19662
intro 19663
mp 1781 4252 19664
intro 19665
dne 19666
mp 1779 19661 19667
intro 19668
mp 1048 4252 4252
intro 19670
intro 19671
mp 1781 4252 19672
intro 19673
dne 19674
mp 1048 19669 19675
intro 19676
mp 1782 19677 4252
intro 19678
gen 19679
gen 19680
gen 19681
mp 1786 19627 19682
intro 19683
spec 604 5 4252
imp 1404 1406
imp 1857 19686
imp 6984 2331
imp 19688 89
imp 19689 89
all 19690
imp 19691 89
imp 19692 2345
imp 19693 89
imp 19694 89
imp 4943 19695
imp 19696 89
imp 19697 89
imp 6973 19698
imp 19699 89
imp 1829 1304
imp 19700 19701
all 19702
imp 14034 14249
imp 19704 89
imp 19705 89
all 19706
imp 19707 89
imp 19708 14262
imp 19709 89
imp 19710 89
imp 9885 19711
imp 19712 89
imp 19713 89
imp 14023 19714
imp 19715 89
imp 2528 1544
imp 19716 19717
all 19718
all 19719
imp 9899 1407
imp 19721 89
imp 19722 89
all 19723
imp 19724 89
= 3270 17
imp 19726 89
all 19727
imp 19728 89
imp 19729 89
imp 1092 19730
imp 3268 19731
imp 19732 89
imp 19725 19733
imp 19734 89
imp 19735 89
imp 1373 19736
imp 19737 89
imp 19738 89
imp 9884 19739
imp 19740 89
imp 4402 994
imp 19741 19742
all 19743
all 19744
all 19745
spec 1439 142 4252
spec 19746 127 19747
spec 19720 17 19748
spec 19703 5 19749
spec 19687 1 19750
mp 1433 19751 4252
mp 993 19752 4252
mp 994 19685 19753
intro 19754
intro 19755
gen 19756
intro 19757
gen 19758
gen 19759
gen 19760
gen 19761
mp 1761 19684 19762
intro 19763
mp 1005 10465 4252
intro 19765
mp 1013 19766 19576
intro 19767
mp 1000 19768 19584
intro 19769
mp 1016 19770 19592
intro 19771
mp 943 19772 19600
intro 19773
mp 1019 19774 19608
intro 19775
mp 941 19776 19616
intro 19777
mp 1022 19778 4252
intro 19779
intro 19780
intro 19781
gen 19782
gen 19783
gen 19784
gen 19785
mp 1754 19764 19786
intro 19787
intro 19753
gen 19789
intro 19790
gen 19791
gen 19792
gen 19793
gen 19794
mp 1749 19788 19795
intro 19796
imp 1721 89
all 19798
imp 4509 89
spec 1126 142 4252
spec 19800 5 19801
imp 6464 89
all 19803
spec 4526 142 4527
= 10367 142
= 17777 285
imp 19807 89
all 19808
imp 19809 89
= 17777 2203
imp 19811 89
all 19812
imp 19813 89
* 17941 1
= 19815 163
imp 19816 89
all 19817
imp 19818 89
imp 19819 3694
imp 1005 19820
* 161 1
= 19822 1461
imp 19823 89
all 19824
imp 19825 89
imp 19826 1599
imp 1092 19827
all 19828
spec 1706 5 4252
spec 19829 621 19830
spec 19821 17 19831
subst 16129 10367 142 4252 16133
subst 4338 10367 0 16131 19833
mp 1268 4252 19834
intro 19835
mp 2471 19832 19836
= 19815 5
imp 19838 89
all 19839
imp 19840 89
subst 19841 142 10367 19833 4252
mp 19814 19837 19842
mp 6995 4252 19843
intro 19844
= 17777 5
imp 19846 89
all 19847
imp 19848 89
= 19815 17
imp 19850 89
all 19851
imp 19852 89
imp 1599 19841
imp 19853 19854
* 18121 1
= 19856 17
imp 19857 89
all 19858
imp 19859 89
= 19856 5
imp 19861 89
all 19862
imp 19863 89
imp 1599 19864
imp 19860 19865
all 19866
spec 1603 1173 4252
spec 19867 1 19868
spec 19855 142 19869
= 184 2874
imp 19871 89
all 19872
imp 19873 89
imp 19874 1815
all 19875
all 19876
s 18121
+ 19878 1
s 893
* 19880 5
s 19881
= 19879 19882
imp 19883 89
all 19884
imp 19885 89
* 1 19882
+ 19887 18121
= 17 19888
imp 19889 89
all 19890
imp 19891 89
imp 19892 89
imp 19886 19893
imp 19894 89
imp 19895 89
imp 19877 19896
imp 19897 89
imp 19898 89
imp 265 19899
imp 19900 89
imp 19901 89
all 19902
imp 19903 89
imp 19904 89
all 19905
imp 19906 89
= 323 621
imp 19908 89
all 19909
imp 19910 89
= 3719 628
imp 19912 89
all 19913
imp 19914 89
= 184 3193
imp 19916 89
all 19917
imp 19918 89
imp 19919 2315
all 19920
all 19921
* 285 1374
s 19923
+ 19924 1
s 1516
* 19926 5
s 19927
= 19925 19928
imp 19929 89
all 19930
imp 19931 89
* 1 19928
+ 19933 19923
= 17 19934
imp 19935 89
all 19936
imp 19937 89
imp 19938 89
imp 19932 19939
imp 19940 89
imp 19941 89
imp 19922 19942
imp 19943 89
imp 19944 89
imp 265 19945
imp 19946 89
imp 19947 89
all 19948
imp 19949 89
imp 19950 89
all 19951
imp 19952 89
imp 6533 19841
imp 19953 19954
imp 19915 19955
= 3102 794
imp 19957 89
all 19958
imp 19959 89
= 184 2748
imp 19961 89
all 19962
imp 19963 89
imp 19964 3653
all 19965
all 19966
s 2874
* 19968 5
s 19969
= 323 19970
imp 19971 89
all 19972
imp 19973 89
* 1 19970
+ 19975 142
= 17 19976
imp 19977 89
all 19978
imp 19979 89
imp 19980 89
imp 19974 19981
imp 19982 89
imp 19983 89
imp 19967 19984
imp 19985 89
imp 19986 89
imp 265 19987
imp 19988 89
imp 19989 89
all 19990
imp 19991 89
imp 19992 89
all 19993
imp 19994 89
imp 10057 1599
imp 19995 19996
imp 19960 19997
all 19998
= 2873 127
imp 20000 89
all 20001
imp 20002 89
= 184 2750
imp 20004 89
all 20005
imp 20006 89
imp 20007 2744
all 20008
all 20009
s 3193
* 20011 5
s 20012
= 323 20013
imp 20014 89
all 20015
imp 20016 89
* 1 20013
+ 20018 142
= 17 20019
imp 20020 89
all 20021
imp 20022 89
imp 20023 89
imp 20017 20024
imp 20025 89
imp 20026 89
imp 20010 20027
imp 20028 89
imp 20029 89
imp 265 20030
imp 20031 89
imp 20032 89
all 20033
imp 20034 89
imp 20035 89
all 20036
imp 20037 89
imp 7105 1599
imp 20038 20039
imp 20003 20040
all 20041
all 20042
imp 12093 1678
imp 20044 89
imp 20045 89
imp 265 20046
imp 20047 89
imp 20048 89
all 20049
imp 20050 89
imp 20051 89
all 20052
imp 20053 89
imp 7198 1599
imp 20054 20055
imp 147 20056
all 20057
all 20058
all 20059
spec 1696 621 4252
spec 20060 412 20061
spec 20043 285 20062
spec 19999 1173 20063
spec 19956 1 20064
= 1792 142
imp 20066 89
all 20067
imp 20068 89
imp 20069 89
spec 19236 127 19237
mp 20070 20071 4252
mp 19911 20065 20072
imp 3718 1678
imp 20074 89
imp 20075 89
imp 265 20076
imp 20077 89
imp 20078 89
all 20079
imp 20080 89
imp 20081 89
all 20082
imp 20083 89
* 127 1374
s 20085
+ 20086 1
= 20087 19928
imp 20088 89
all 20089
imp 20090 89
+ 19933 20085
= 17 20092
imp 20093 89
all 20094
imp 20095 89
imp 20096 89
imp 20091 20097
imp 20098 89
imp 20099 89
imp 19922 20100
imp 20101 89
imp 20102 89
imp 265 20103
imp 20104 89
imp 20105 89
all 20106
imp 20107 89
imp 20108 89
all 20109
imp 20110 89
imp 2329 20111
imp 787 3653
all 20113
all 20114
imp 20115 881
imp 20116 89
imp 20117 89
imp 265 20118
imp 20119 89
imp 20120 89
all 20121
imp 20122 89
imp 20123 89
all 20124
imp 20125 89
imp 897 3653
all 20127
all 20128
* 127 1799
s 20130
+ 20131 1
= 20132 906
imp 20133 89
all 20134
imp 20135 89
+ 911 20130
= 17 20137
imp 20138 89
all 20139
imp 20140 89
imp 20141 89
imp 20136 20142
imp 20143 89
imp 20144 89
imp 20129 20145
imp 20146 89
imp 20147 89
imp 265 20148
imp 20149 89
imp 20150 89
all 20151
imp 20152 89
imp 20153 89
all 20154
imp 20155 89
imp 20126 20156
all 20157
spec 934 621 4252
spec 20158 127 20159
spec 20112 5 20160
mp 20084 20161 4252
mp 19907 20073 20162
mp 6464 20163 4252
mp 19849 19870 20164
imp 6533 2183
spec 20166 1 4252
mp 6464 20167 4252
mp 481 20165 20168
mp 19810 19845 20169
intro 20170
imp 2329 1830
spec 20172 5 4252
mp 20084 20173 4252
mp 19806 20171 20174
mp 89 4252 20175
intro 20176
gen 20177
mp 19804 19805 20178
intro 20179
dne 20180
mp 89 4252 20181
intro 20182
gen 20183
mp 19799 19802 20184
intro 20185
dne 20186
intro 20187
dne 20188
intro 20189
mp 1730 4252 20190
imp 9881 89
all 20192
spec 4526 17 4527
imp 1599 1010
imp 18426 20195
all 20196
spec 1603 5 4252
spec 20197 1 20198
spec 1601 142 20199
= 2293 285
imp 20201 89
all 20202
imp 20203 89
= 3719 3577
imp 20205 89
all 20206
imp 20207 89
+ 3582 285
= 17 20209
imp 20210 89
all 20211
imp 20212 89
imp 20213 89
imp 20208 20214
imp 20215 89
imp 20216 89
imp 6522 20217
imp 20218 89
imp 20219 89
imp 265 20220
imp 20221 89
imp 20222 89
all 20223
imp 20224 89
imp 20225 89
all 20226
imp 20227 89
imp 2329 1096
imp 20228 20229
imp 20204 20230
= 3630 621
imp 20232 89
all 20233
imp 20234 89
imp 3680 1599
imp 10046 20236
imp 20235 20237
all 20238
= 3234 127
imp 20240 89
all 20241
imp 20242 89
imp 2747 4353
imp 20244 89
imp 20245 89
imp 265 20246
imp 20247 89
imp 20248 89
all 20249
imp 20250 89
imp 20251 89
all 20252
imp 20253 89
imp 20254 20039
imp 20243 20255
all 20256
all 20257
spec 20060 285 20061
spec 20258 127 20259
spec 20239 5 20260
spec 20231 1 20261
mp 20069 20262 4252
mp 13504 20263 4252
mp 9881 20264 4252
mp 1599 20200 20265
spec 479 17 4252
spec 20172 1 4252
mp 9881 20268 4252
mp 1406 20267 20269
intro 20270
mp 481 20266 20271
mp 17250 4252 20272
intro 20273
gen 20274
mp 20193 20194 20275
intro 20276
dne 20277
intro 20278
gen 20279
intro 20280
mp 1731 20191 20281
intro 20282
intro 20283
intro 20284
intro 20285
intro 20286
gen 20287
gen 20288
gen 20289
gen 20290
gen 20291
mp 1743 19797 20292
intro 20293
spec 372 1 4252
= 142 208
imp 20296 89
all 20297
spec 213 127 4252
mp 1092 20299 4252
= 163 17
* 163 208
= 20302 235
* 161 208
= 20304 9970
= 161 127
imp 20305 20306
* 1627 208
= 20308 236
= 1627 5
imp 20309 20310
all 20311
spec 244 163 4252
spec 20312 17 20313
spec 20307 1 20314
= 19822 370
= 12434 1
* 2393 17
= 20318 1
subst 20319 161 2198 12437 4252
= 1 20318
* 12306 17
= 20322 1
= 12422 1
* 15194 142
spec 15286 142 15287
= 12434 11160
spec 15250 5 15251
refl 16182
law 20329
subst 20327 163 15194 20328 20330
= 1 12434
* 142 70
= 19822 20333
spec 15273 5 15274
spec 20334 142 20335
subst 20332 16182 16173 20336 20330
subst 20324 16182 20325 20331 20337
subst 20324 20325 15216 20326 20338
* 142 11112
= 20340 1006
refl 16193
law 20342
subst 20341 1461 11146 11163 20343
* 12306 1
* 142 1417
= 20345 20346
spec 15273 142 15274
spec 20347 5 20348
subst 20323 16193 16173 20344 20349
subst 20323 16173 15216 20339 20350
= 20318 1405
spec 11161 127 11162
refl 16158
law 20354
subst 20352 1451 15215 20353 20355
subst 20319 16170 15216 20351 20356
subst 20321 16158 15216 20357 20355
subst 20317 20325 15216 20326 20331
subst 20317 15216 16158 20358 20359
subst 20317 16158 2198 20320 20360
subst 20316 142 208 4252 20361
mp 20303 20315 20362
mp 20301 4252 20363
intro 20364
gen 20365
mp 20298 20300 20366
intro 20367
dne 20368
mp 1596 20295 20369
intro 20370
mp 374 4252 20371
intro 20372
gen 20373
mp 1701 4252 20374
intro 20375
dne 20376
intro 20377
intro 20378
gen 20379
gen 20380
gen 20381
mp 1707 20294 20382
intro 20383
= 3719 1518
imp 20385 89
all 20386
imp 20387 89
+ 1523 285
= 17 20389
imp 20390 89
all 20391
imp 20392 89
imp 20393 89
imp 20388 20394
imp 20395 89
imp 20396 89
imp 1818 20397
imp 20398 89
imp 20399 89
imp 265 20400
imp 20401 89
imp 20402 89
all 20403
imp 20404 89
imp 20405 89
all 20406
imp 20407 89
= 15102 1518
imp 20409 89
all 20410
imp 20411 89
+ 1523 11136
= 17 20413
imp 20414 89
all 20415
imp 20416 89
imp 20417 89
imp 20412 20418
imp 20419 89
imp 20420 89
imp 1818 20421
imp 20422 89
imp 20423 89
imp 265 20424
imp 20425 89
imp 20426 89
all 20427
imp 20428 89
imp 20429 89
all 20430
imp 20431 89
* 628 142
s 20433
+ 20434 1
= 20435 2876
imp 20436 89
all 20437
imp 20438 89
+ 2881 20433
= 17 20440
imp 20441 89
all 20442
imp 20443 89
imp 20444 89
imp 20439 20445
imp 20446 89
imp 20447 89
imp 3298 20448
imp 20449 89
imp 20450 89
imp 265 20451
imp 20452 89
imp 20453 89
all 20454
imp 20455 89
imp 20456 89
all 20457
imp 20458 89
imp 6984 18380
imp 20459 20460
= 323 3577
imp 20462 89
all 20463
imp 20464 89
+ 3582 142
= 17 20466
imp 20467 89
all 20468
imp 20469 89
imp 20470 89
imp 20465 20471
imp 20472 89
imp 20473 89
imp 4918 20474
imp 20475 89
imp 20476 89
imp 265 20477
imp 20478 89
imp 20479 89
all 20480
imp 20481 89
imp 20482 89
all 20483
imp 20484 89
imp 19174 119
imp 20485 20486
all 20487
spec 10064 142 10065
spec 20488 370 20489
spec 20461 17 20490
= 20435 6750
imp 20492 89
all 20493
imp 20494 89
+ 6755 20433
= 17 20496
imp 20497 89
all 20498
imp 20499 89
imp 20500 89
imp 20495 20501
imp 20502 89
imp 20503 89
imp 10071 20504
imp 20505 89
imp 20506 89
imp 265 20507
imp 20508 89
imp 20509 89
all 20510
imp 20511 89
imp 20512 89
all 20513
imp 20514 89
+ 1799 628
= 184 20516
imp 20517 89
all 20518
imp 20519 89
imp 20520 2315
all 20521
all 20522
s 17585
+ 20524 1
+ 827 285
s 20526
* 20527 5
s 20528
= 20525 20529
imp 20530 89
all 20531
imp 20532 89
* 1 20529
+ 20534 17585
= 17 20535
imp 20536 89
all 20537
imp 20538 89
imp 20539 89
imp 20533 20540
imp 20541 89
imp 20542 89
imp 20523 20543
imp 20544 89
imp 20545 89
imp 265 20546
imp 20547 89
imp 20548 89
all 20549
imp 20550 89
imp 20551 89
all 20552
imp 20553 89
imp 2528 20554
imp 15097 3653
all 20556
all 20557
s 17035
+ 20559 1
= 20560 15106
imp 20561 89
all 20562
imp 20563 89
+ 15111 17035
= 17 20565
imp 20566 89
all 20567
imp 20568 89
imp 20569 89
imp 20564 20570
imp 20571 89
imp 20572 89
imp 20558 20573
imp 20574 89
imp 20575 89
imp 265 20576
imp 20577 89
imp 20578 89
all 20579
imp 20580 89
imp 20581 89
all 20582
imp 20583 89
imp 20126 20584
all 20585
imp 6453 3443
imp 20587 89
imp 20588 89
imp 265 20589
imp 20590 89
imp 20591 89
all 20592
imp 20593 89
imp 20594 89
all 20595
imp 20596 89
imp 12151 2744
all 20598
all 20599
imp 20600 15149
imp 20601 89
imp 20602 89
imp 265 20603
imp 20604 89
imp 20605 89
all 20606
imp 20607 89
imp 20608 89
all 20609
imp 20610 89
imp 7239 20611
all 20612
all 20613
imp 6533 20614
imp 1623 3951
all 20616
all 20617
imp 20618 1647
imp 20619 89
imp 20620 89
imp 265 20621
imp 20622 89
imp 20623 89
all 20624
imp 20625 89
imp 20626 89
all 20627
imp 20628 89
imp 7255 20629
all 20630
all 20631
imp 20126 20632
all 20633
spec 1664 621 4252
spec 20634 285 20635
spec 20615 127 20636
mp 20597 20637 4252
spec 20586 5 20638
spec 20555 1 20639
mp 4507 20640 4252
subst 20515 584 142 4252 20641
mp 20432 20491 20642
mp 20408 20643 4252
= 370 370
= 1006 1461
imp 20646 89
spec 20647 1 4252
mp 20645 20648 13134
intro 20649
subst 1555 370 17 20644 20650
mp 2069 4252 20651
intro 20652
gen 20653
mp 4509 4528 20654
intro 20655
dne 20656
mp 374 4252 20657
intro 20658
gen 20659
mp 146 4252 20660
intro 20661
dne 20662
intro 20663
intro 20664
intro 20665
gen 20666
gen 20667
gen 20668
gen 20669
gen 20670
mp 1697 20384 20671
intro 20672
imp 897 963
all 20674
all 20675
imp 20676 1231
imp 20677 89
imp 20678 89
imp 265 20679
imp 20680 89
imp 20681 89
all 20682
imp 20683 89
imp 20684 89
all 20685
imp 20686 89
+ 794 893
= 184 20688
imp 20689 89
all 20690
imp 20691 89
imp 20692 963
all 20693
all 20694
+ 621 322
s 20696
* 20697 5
s 20698
= 1629 20699
imp 20700 89
all 20701
imp 20702 89
* 1 20699
+ 20704 1627
= 17 20705
imp 20706 89
all 20707
imp 20708 89
imp 20709 89
imp 20703 20710
imp 20711 89
imp 20712 89
imp 20695 20713
imp 20714 89
imp 20715 89
imp 265 20716
imp 20717 89
imp 20718 89
all 20719
imp 20720 89
imp 20721 89
all 20722
imp 20723 89
imp 20687 20724
all 20725
imp 1660 20726
all 20727
imp 6704 1204
imp 20729 89
imp 20730 89
imp 265 20731
imp 20732 89
imp 20733 89
all 20734
imp 20735 89
imp 20736 89
all 20737
imp 20738 89
+ 628 0
= 184 20740
imp 20741 89
all 20742
imp 20743 89
imp 20744 1066
all 20745
all 20746
+ 285 0
s 20748
* 20749 5
s 20750
= 15037 20751
imp 20752 89
all 20753
imp 20754 89
* 1 20751
+ 20756 1451
= 17 20757
imp 20758 89
all 20759
imp 20760 89
imp 20761 89
imp 20755 20762
imp 20763 89
imp 20764 89
imp 20747 20765
imp 20766 89
imp 20767 89
imp 265 20768
imp 20769 89
imp 20770 89
all 20771
imp 20772 89
imp 20773 89
all 20774
imp 20775 89
imp 20739 20776
all 20777
ind 1660
+ 794 0
= 184 20780
imp 20781 89
all 20782
imp 20783 89
imp 20784 963
all 20785
all 20786
+ 621 0
s 20788
* 20789 5
s 20790
= 769 20791
imp 20792 89
all 20793
imp 20794 89
* 1 20791
+ 20796 127
= 17 20797
imp 20798 89
all 20799
imp 20800 89
imp 20801 89
imp 20795 20802
imp 20803 89
imp 20804 89
imp 20787 20805
imp 20806 89
imp 20807 89
imp 265 20808
imp 20809 89
imp 20810 89
all 20811
imp 20812 89
imp 20813 89
all 20814
imp 20815 89
= 1 69
spec 6743 1 6744
mp 20739 20818 4252
subst 3183 1 51 20819 7605
spec 53 5 4252
subst 16287 51 1 20820 20821
refl 59
law 20823
subst 20817 59 5 20822 20824
+ 17 0
= 1 16724
add0 17
law 20828
refl 20826
law 20830
subst 20827 20826 17 20829 20831
subst 6775 17 20826 20832 4252
subst 20816 5 59 20825 20833
intro 20834
gen 20835
mp 20778 20779 20836
= 5 11160
imp 20838 89
imp 1721 20839
imp 20840 89
imp 20841 89
all 20842
= 184 1516
imp 20844 89
all 20845
imp 20846 89
imp 20847 1390
all 20848
all 20849
s 667
* 20851 5
s 20852
= 769 20853
imp 20854 89
all 20855
imp 20856 89
* 1 20853
+ 20858 127
= 17 20859
imp 20860 89
all 20861
imp 20862 89
imp 20863 89
imp 20857 20864
imp 20865 89
imp 20866 89
imp 20850 20867
imp 20868 89
imp 20869 89
imp 265 20870
imp 20871 89
imp 20872 89
all 20873
imp 20874 89
imp 20875 89
all 20876
imp 20877 89
= 5 12355
imp 20879 89
imp 9881 20880
imp 20881 89
imp 20882 89
all 20883
imp 20884 89
imp 20878 20885
imp 897 1815
all 20887
all 20888
imp 20889 1231
imp 20890 89
imp 20891 89
imp 265 20892
imp 20893 89
imp 20894 89
all 20895
imp 20896 89
imp 20897 89
all 20898
imp 20899 89
= 5 17615
imp 20901 89
imp 2528 20902
imp 20903 89
imp 20904 89
all 20905
imp 20906 89
imp 20900 20907
all 20908
spec 1253 142 4252
spec 20909 5 20910
spec 20886 1 20911
mp 20687 20912 4252
+ 827 1516
= 184 20914
imp 20915 89
all 20916
imp 20917 89
imp 20918 1390
all 20919
all 20920
s 8186
+ 20922 1
+ 628 667
s 20924
* 20925 5
s 20926
= 20923 20927
imp 20928 89
all 20929
imp 20930 89
* 1 20927
+ 20932 8186
= 17 20933
imp 20934 89
all 20935
imp 20936 89
imp 20937 89
imp 20931 20938
imp 20939 89
imp 20940 89
imp 20921 20941
imp 20942 89
imp 20943 89
imp 265 20944
imp 20945 89
imp 20946 89
all 20947
imp 20948 89
imp 20949 89
all 20950
imp 20951 89
+ 1374 2874
= 184 20953
imp 20954 89
all 20955
imp 20956 89
imp 20957 1815
all 20958
all 20959
s 20688
* 20961 5
s 20962
= 769 20963
imp 20964 89
all 20965
imp 20966 89
* 1 20963
+ 20968 127
= 17 20969
imp 20970 89
all 20971
imp 20972 89
imp 20973 89
imp 20967 20974
imp 20975 89
imp 20976 89
imp 20960 20977
imp 20978 89
imp 20979 89
imp 265 20980
imp 20981 89
imp 20982 89
all 20983
imp 20984 89
imp 20985 89
all 20986
imp 20987 89
* 370 285
* 1461 621
= 20990 1
* 127 11160
* 142 1173
= 20993 1006
subst 1037 5 11160 4252 6839
refl 20992
law 20996
subst 20994 11160 5 20995 20997
* 1 901
= 1 20993
= 20993 1
* 1243 285
spec 15259 285 15260
= 20990 12355
refl 20989
law 21005
subst 21004 370 1243 15265 21006
= 1 20990
spec 12338 285 15275
subst 21008 20989 20992 21009 21006
subst 21001 20989 21002 21007 21010
subst 21001 21002 20999 21003 21011
subst 21000 20992 20999 21012 20997
subst 20991 21002 20999 21003 21007
subst 20991 20999 20992 21013 21014
subst 20991 20992 163 20998 21015
imp 620 1815
all 21017
all 21018
* 20433 827
s 21020
+ 21021 1
= 21022 6750
imp 21023 89
all 21024
imp 21025 89
+ 6755 21020
= 17 21027
imp 21028 89
all 21029
imp 21030 89
imp 21031 89
imp 21026 21032
imp 21033 89
imp 21034 89
imp 21019 21035
imp 21036 89
imp 21037 89
imp 265 21038
imp 21039 89
imp 21040 89
all 21041
imp 21042 89
imp 21043 89
all 21044
imp 21045 89
s 148
+ 142 183
+ 285 127
s 21049
= 21050 1
+ 51 18265
+ 285 412
= 1 21053
= 21053 1
+ 51 17
+ 142 21056
+ 51 127
+ 285 21058
= 21059 1
+ 51 148
+ 51 21049
= 21062 328
spec 17721 17 17722
refl 21061
law 21065
subst 21063 148 18265 21064 21066
+ 285 328
+ 51 1367
= 21068 21069
spec 17961 51 17962
spec 21070 17 21071
subst 21060 21061 21052 21067 21072
= 21053 1367
= 412 1
+ 17 51
spec 18004 51 18005
+ 127 51
= 1 21078
= 21078 1
s 20826
s 16724
= 21082 208
refl 21081
law 21084
subst 21083 20826 17 20829 21085
addS 17 0
law 21087
subst 21080 21081 183 21086 21088
refl 21076
law 21090
subst 21079 21076 183 21089 21091
subst 21075 21076 21056 21077 21092
refl 21048
law 21094
subst 21074 183 21056 21093 21095
subst 21055 21057 21052 21073 21096
subst 21054 21048 21052 21097 21095
+ 18265 51
+ 127 285
+ 21100 51
= 21101 1
+ 51 142
+ 17 21103
+ 127 328
+ 51 128
= 21105 21106
+ 142 8
+ 5 143
= 21108 21109
all 21110
spec 34 17 4252
spec 21111 51 21112
spec 21107 142 21113
+ 142 51
+ 17 21115
+ 285 51
+ 127 21117
= 21118 128
spec 17721 51 17722
refl 21116
law 21121
subst 21119 21115 21103 21120 21122
+ 21100 1
+ 127 1367
= 21124 21125
= 18482 21108
all 21127
spec 23 17 4252
spec 21128 142 21129
spec 21126 51 21130
subst 21102 21116 21104 21123 21131
subst 21102 21104 21052 21114 21132
s 18265
= 1 21101
+ 18265 0
s 21136
+ 21100 0
s 21138
= 21139 208
add0 18265
law 21141
refl 21137
law 21143
subst 21140 21136 18265 21142 21144
addS 18265 0
law 21146
subst 21102 21137 21134 21145 21147
refl 21099
law 21149
subst 21135 21099 21134 21148 21150
= 21050 208
refl 21047
law 21153
subst 21152 148 18265 21064 21154
subst 21051 21134 21099 21151 21155
subst 21051 21099 21052 21133 21156
subst 21051 21052 21048 21098 21157
+ 827 628
= 184 21159
imp 21160 89
all 21161
imp 21162 89
imp 21163 1390
all 21164
all 21165
+ 628 285
s 21167
* 21168 5
s 21169
= 15102 21170
imp 21171 89
all 21172
imp 21173 89
* 1 21170
+ 21175 11136
= 17 21176
imp 21177 89
all 21178
imp 21179 89
imp 21180 89
imp 21174 21181
imp 21182 89
imp 21183 89
imp 21166 21184
imp 21185 89
imp 21186 89
imp 265 21187
imp 21188 89
imp 21189 89
all 21190
imp 21191 89
imp 21192 89
all 21193
imp 21194 89
+ 1374 794
= 184 21196
imp 21197 89
all 21198
imp 21199 89
imp 21200 1815
all 21201
all 21202
s 1619
* 21204 5
s 21205
= 769 21206
imp 21207 89
all 21208
imp 21209 89
* 1 21206
+ 21211 127
= 17 21212
imp 21213 89
all 21214
imp 21215 89
imp 21216 89
imp 21210 21217
imp 21218 89
imp 21219 89
imp 21203 21220
imp 21221 89
imp 21222 89
imp 265 21223
imp 21224 89
imp 21225 89
all 21226
imp 21227 89
imp 21228 89
all 21229
imp 21230 89
s 21196
= 184 21232
imp 21233 89
all 21234
imp 21235 89
imp 21236 1815
all 21237
all 21238
s 18083
+ 21240 1
s 21204
* 21242 5
s 21243
= 21241 21244
imp 21245 89
all 21246
imp 21247 89
* 1 21244
+ 21249 18083
= 17 21250
imp 21251 89
all 21252
imp 21253 89
imp 21254 89
imp 21248 21255
imp 21256 89
imp 21257 89
imp 21239 21258
imp 21259 89
imp 21260 89
imp 265 21261
imp 21262 89
imp 21263 89
all 21264
imp 21265 89
imp 21266 89
all 21267
imp 21268 89
imp 21231 21269
imp 897 2315
all 21271
all 21272
= 20087 906
imp 21274 89
all 21275
imp 21276 89
+ 911 20085
= 17 21278
imp 21279 89
all 21280
imp 21281 89
imp 21282 89
imp 21277 21283
imp 21284 89
imp 21285 89
imp 21273 21286
imp 21287 89
imp 21288 89
imp 265 21289
imp 21290 89
imp 21291 89
all 21292
imp 21293 89
imp 21294 89
all 21295
imp 21296 89
imp 4523 21297
all 21298
spec 934 285 4252
spec 21299 148 21300
spec 21270 370 21301
= 20525 21206
imp 21303 89
all 21304
imp 21305 89
+ 21211 17585
= 17 21307
imp 21308 89
all 21309
imp 21310 89
imp 21311 89
imp 21306 21312
imp 21313 89
imp 21314 89
imp 21203 21315
imp 21316 89
imp 21317 89
imp 265 21318
imp 21319 89
imp 21320 89
all 21321
imp 21322 89
imp 21323 89
all 21324
imp 21325 89
imp 9881 21326
spec 21327 1 4252
mp 1721 21328 4252
mp 21195 21302 21329
subst 21046 21047 21048 21158 21330
subst 20988 20989 163 21016 21331
intro 21332
mp 20838 4252 4252
intro 21334
intro 21335
mp 20840 4252 21336
intro 21337
dne 21338
mp 20838 21333 21339
intro 21340
mp 1721 4252 4252
intro 21342
intro 21343
mp 20840 4252 21344
intro 21345
dne 21346
mp 1721 21341 21347
intro 21348
mp 20841 21349 4252
mp 20952 4252 21350
intro 21351
gen 21352
mp 20843 20913 21353
intro 21354
dne 21355
intro 21356
gen 21357
intro 21358
gen 21359
mp 20728 20837 21360
intro 21361
gen 21362
gen 21363
gen 21364
mp 1665 20673 21365
intro 21366
= 12337 17
spec 18458 59 4252
* 285 69
= 21370 1
* 11112 5
= 21372 1
= 21372 64
refl 12336
law 21375
subst 21374 1461 127 4252 21376
subst 21373 370 17 4252 21377
= 1 21372
spec 12469 1 12470
subst 21379 12336 12337 21380 21376
subst 21371 12336 17 21378 21381
mp 21368 21369 21382
intro 21383
mp 18460 4252 21384
intro 21385
gen 21386
mp 373 4252 21387
intro 21388
dne 21389
mp 18426 4252 21390
intro 21391
gen 21392
mp 373 4252 21393
intro 21394
dne 21395
intro 21396
intro 21397
gen 21398
gen 21399
gen 21400
mp 1604 21367 21401
intro 21402
imp 1303 2183
imp 6491 21404
imp 10637 2561
imp 13390 21406
all 21407
imp 892 2285
imp 13416 21409
all 21410
all 21411
spec 1445 142 4252
spec 21412 127 21413
spec 21408 17 21414
spec 21405 5 21415
mp 1576 21416 4252
mp 1360 21417 4252
= 69 285
= 7822 628
imp 21420 89
imp 1460 21421
imp 21422 89
imp 21423 89
all 21424
imp 21425 89
imp 473 21426
imp 21427 89
imp 1373 21428
imp 21429 89
imp 13466 1468
imp 21430 21431
= 16773 794
imp 21433 89
imp 2909 21434
imp 21435 89
imp 21436 89
all 21437
imp 21438 89
imp 2905 21439
imp 21440 89
imp 1859 21441
imp 21442 89
imp 1268 206
= 16982 794
imp 21445 89
imp 2909 21446
imp 21447 89
imp 21448 89
all 21449
imp 21450 89
imp 2905 21451
imp 21452 89
imp 21444 21453
imp 21454 89
imp 21455 119
imp 21443 21456
all 21457
= 1146 827
imp 21459 89
imp 1145 21460
imp 21461 89
imp 21462 89
all 21463
imp 21464 89
imp 602 21465
imp 21466 89
imp 943 21467
imp 21468 89
= 1481 827
imp 21470 89
imp 1145 21471
imp 21472 89
imp 21473 89
all 21474
imp 21475 89
imp 602 21476
imp 21477 89
imp 1480 21478
imp 21479 89
imp 21480 119
imp 21469 21481
all 21482
all 21483
spec 1497 285 4252
spec 21484 17 21485
spec 21458 5 21486
spec 21432 1 21487
mp 13455 21488 4252
+ 70 0
= 21490 285
imp 21491 89
imp 602 21492
imp 21493 89
= 162 628
imp 21495 89
imp 1460 21496
imp 21497 89
imp 21498 89
all 21499
imp 21500 89
imp 473 21501
imp 21502 89
imp 1050 21503
imp 21504 89
imp 6506 21505
imp 13459 21443
all 21507
imp 6640 21469
all 21509
all 21510
spec 1161 285 4252
spec 21511 17 21512
spec 21508 1 21513
spec 21506 0 21514
imp 1543 361
imp 6560 21516
imp 14034 4436
imp 21518 89
imp 21519 89
all 21520
imp 21521 89
imp 21522 6609
imp 21523 89
imp 21524 89
imp 13394 21525
imp 21526 89
imp 21527 89
imp 14023 21528
imp 21529 89
imp 21530 89
all 21531
imp 21532 89
imp 2292 21533
imp 3711 940
imp 21535 89
imp 21534 21536
imp 21537 89
imp 4507 361
imp 21538 21539
all 21540
imp 1303 4464
imp 21542 89
imp 21543 89
all 21544
imp 21545 89
imp 4470 1011
imp 1004 21547
imp 21548 89
imp 21546 21549
imp 21550 89
imp 21551 89
imp 13818 21552
imp 21553 89
imp 21554 89
imp 1267 21555
imp 21556 89
imp 21557 89
all 21558
imp 21559 89
imp 1266 21560
imp 21561 1329
imp 21562 89
imp 21563 1255
all 21564
all 21565
spec 1335 285 4252
spec 21566 142 21567
spec 21541 127 21568
spec 21517 17 21569
mp 6491 21570 4252
mp 6502 21571 4252
mp 602 4252 21572
+ 163 0
= 21574 1
+ 1405 0
add0 1405
law 21577
+ 1 0
= 21574 21579
refl 21490
law 21581
subst 21580 70 1405 15824 21582
subst 21575 21576 1405 21578 21583
subst 21575 1405 70 15825 21584
subst 21575 70 285 4252 21585
mp 21491 21573 21586
intro 21587
mp 21494 21515 21588
mp 6513 21489 21589
subst 1037 5 1 21590 6839
subst 13467 1 5 21591 4252
mp 21419 4252 21592
intro 21593
gen 21594
mp 17249 21418 21595
intro 21596
dne 21597
intro 21598
intro 21599
intro 21600
gen 21601
gen 21602
gen 21603
gen 21604
gen 21605
mp 1595 21403 21606
intro 21607
mp 602 16947 16389
mp 16754 4252 4252
intro 21610
intro 21611
mp 16756 4252 21612
intro 21613
dne 21614
= 0 127
imp 21616 89
= 2 142
imp 21618 89
all 21619
imp 21620 89
spec 10891 127 10892
spec 112 127 4252
mp 21621 21622 21623
subst 206 0 127 4252 7136
mp 1049 4252 21625
intro 21626
mp 21617 21624 21627
mp 473 21615 21628
= 127 17
imp 21630 202
+ 1627 1
= 21632 621
imp 21633 89
imp 2909 21634
imp 21635 89
= 142 127
imp 21637 1469
imp 21638 89
imp 21636 21639
imp 16981 21640
spec 17010 17 17068
spec 21641 1 21642
mp 16972 21643 4252
mp 16750 21644 4252
mp 21630 4252 4252
intro 21646
intro 21647
mp 21631 21645 21648
intro 21649
dne 21650
intro 21651
mp 16747 4252 4252
intro 21653
intro 21654
mp 16749 4252 21655
intro 21656
dne 21657
mp 16747 21652 21658
intro 21659
mp 1460 4252 4252
intro 21661
intro 21662
mp 16749 4252 21663
intro 21664
dne 21665
mp 1460 21660 21666
intro 21667
mp 16750 21668 4252
mp 21630 4252 21669
intro 21670
gen 21671
mp 16752 21629 21672
intro 21673
dne 21674
intro 21675
mp 1147 21676 17126
intro 21677
mp 1145 21678 17134
intro 21679
mp 1150 21680 4252
mp 37 4252 21681
intro 21682
gen 21683
mp 1152 21609 21684
intro 21685
dne 21686
mp 119 4252 21687
intro 21688
mp 1480 4252 4252
intro 21690
intro 21691
mp 1491 4252 21692
intro 21693
dne 21694
mp 942 21695 4252
subst 3183 1 0 21696 7605
mp 1156 4252 19597
intro 21698
dne 21699
mp 942 21700 4252
subst 1468 0 1 21697 21701
mp 119 4252 21702
intro 21703
mp 1005 21689 21704
intro 21705
dne 21706
intro 21707
intro 21708
gen 21709
gen 21710
gen 21711
gen 21712
mp 1498 21608 21713
intro 21714
= 285 208
imp 21716 89
all 21717
spec 451 142 4252
= 328 412
imp 21720 89
all 21721
imp 21722 89
= 328 322
imp 21724 89
all 21725
imp 21726 89
= 323 5
imp 21728 89
all 21729
imp 21730 89
imp 21731 361
imp 21727 21732
spec 10712 183 10713
spec 21733 142 21734
spec 18951 17 18952
mp 16382 21736 16384
mp 21723 21735 21737
intro 17081
intro 21739
mp 1455 4252 21740
intro 21741
dne 21742
mp 1450 21738 21743
mp 2905 21719 21744
= 142 17
imp 1467 89
imp 21746 21747
imp 21748 89
= 323 6
imp 21750 89
all 21751
imp 21752 89
* 208 142
+ 21754 127
= 21755 621
imp 21756 89
imp 21753 21757
imp 21758 89
* 208 17
+ 21760 5
= 21761 621
imp 21762 89
imp 188 21763
imp 21764 89
= 1792 5
imp 21766 89
all 21767
imp 21768 89
= 8 621
imp 21770 89
all 21771
imp 21772 89
imp 21773 4338
imp 21769 21774
spec 229 142 4252
spec 21775 17 21776
= 769 183
imp 21778 89
all 21779
imp 21780 89
* 6 127
+ 21782 17
= 21783 628
+ 58 142
= 21785 628
imp 21786 477
imp 21784 21787
imp 21781 21788
= 323 412
imp 21790 89
all 21791
imp 21792 89
* 183 5
+ 21794 127
= 21795 794
* 183 1
+ 21797 285
= 21798 794
imp 21799 219
imp 21796 21800
imp 21793 21801
all 21802
= 3719 322
imp 21804 89
all 21805
imp 21806 89
+ 6749 142
= 21808 827
= 691 827
imp 21810 219
imp 21809 21811
imp 21807 21812
all 21813
all 21814
= 673 1374
= 676 1374
imp 21817 219
imp 21816 21818
imp 671 21819
all 21820
all 21821
all 21822
= 673 1799
= 676 1799
imp 21825 219
imp 21824 21826
imp 671 21827
all 21828
all 21829
all 21830
all 21831
spec 685 621 4252
spec 21832 1 21833
spec 21823 5 21834
spec 21815 127 21835
spec 21803 17 21836
spec 21789 142 21837
mp 188 21838 4252
mp 21762 21839 4252
mp 21756 21840 4252
mp 19152 21777 21841
= 3719 183
imp 21843 89
all 21844
imp 21845 89
* 6 285
+ 21847 142
= 21848 628
+ 58 17
= 21850 628
imp 21851 21773
imp 21849 21852
imp 21846 21853
= 3102 412
imp 21855 89
all 21856
imp 21857 89
+ 21794 285
= 21859 794
+ 21797 127
= 21861 794
imp 21862 219
imp 21860 21863
imp 21858 21864
all 21865
= 2873 322
imp 21867 89
all 21868
imp 21869 89
+ 6749 621
= 21871 827
imp 21872 21811
imp 21870 21873
all 21874
all 21875
spec 21823 127 21834
spec 21876 5 21877
spec 21866 142 21878
spec 21854 17 21879
mp 21753 21880 4252
mp 21756 21881 4252
mp 21762 21882 4252
mp 19322 21842 21883
mp 21746 4252 21884
+ 21754 5
= 21755 21886
= 17603 42
imp 21888 21746
= 17720 13
imp 21890 17004
all 21891
spec 46 127 4252
spec 21892 5 21893
spec 21889 21754 21894
= 21848 1
= 21783 21850
refl 142
law 21898
subst 3455 142 17 21884 21899
refl 21761
law 21901
subst 21897 17 142 21900 21902
= 1 21783
subst 21904 21761 621 4252 21902
subst 7263 21761 21886 21903 21905
subst 21896 621 21886 21906 4252
mp 21887 21895 21907
mp 1467 21885 21908
intro 21909
intro 21910
mp 21762 4252 4252
intro 21912
intro 21913
mp 21764 4252 21914
intro 21915
dne 21916
mp 21762 21911 21917
intro 21918
mp 188 4252 4252
intro 21920
intro 21921
mp 21764 4252 21922
intro 21923
dne 21924
mp 188 21919 21925
intro 21926
+ 1243 17
= 21928 628
imp 21929 89
imp 16364 21930
imp 21931 89
subst 21932 285 208 4252 4252
mp 21765 21927 21933
intro 21934
mp 21756 4252 4252
intro 21936
intro 21937
mp 21758 4252 21938
intro 21939
dne 21940
mp 21756 21935 21941
intro 21942
mp 21753 4252 4252
intro 21944
intro 21945
mp 21758 4252 21946
intro 21947
dne 21948
mp 21753 21943 21949
intro 21950
= 3719 5
imp 21952 89
all 21953
imp 21954 89
+ 11160 142
= 21956 628
imp 21957 89
imp 21955 21958
imp 21959 89
subst 21960 285 208 4252 4252
mp 21759 21951 21961
mp 21749 4252 21962
intro 21963
gen 21964
mp 21718 21745 21965
intro 21966
dne 21967
intro 21968
intro 21969
gen 21970
gen 21971
gen 21972
gen 21973
gen 21974
gen 21975
mp 1479 21715 21976
intro 21977
imp 269 877
all 21979
all 21980
imp 21981 1204
imp 21982 89
imp 21983 89
imp 265 21984
imp 21985 89
imp 21986 89
all 21987
imp 21988 89
imp 21989 89
all 21990
imp 21991 89
imp 20739 1035
spec 1217 17 4252
spec 21993 1 21994
imp 620 1066
all 21996
all 21997
= 323 6750
imp 21999 89
all 22000
imp 22001 89
+ 6755 142
= 17 22003
imp 22004 89
all 22005
imp 22006 89
imp 22007 89
imp 22002 22008
imp 22009 89
imp 22010 89
imp 21998 22011
imp 22012 89
imp 22013 89
imp 265 22014
imp 22015 89
imp 22016 89
all 22017
imp 22018 89
imp 22019 89
all 22020
imp 22021 89
mp 1328 4252 4252
intro 22023
intro 22024
mp 1330 4252 22025
intro 22026
dne 22027
mp 1327 22028 4252
subst 22022 5 0 22029 4252
mp 21992 21995 22030
subst 3183 1 51 22031 7605
spec 97 127 4252
subst 481 51 1 22032 22033
mp 606 4252 22034
intro 22035
mp 1326 4252 4252
intro 22037
intro 22038
mp 1330 4252 22039
intro 22040
dne 22041
mp 1266 22042 4252
spec 17248 1 4252
imp 1543 2331
imp 22045 89
imp 22046 89
all 22047
imp 22048 89
imp 1551 1422
imp 1416 22050
imp 22051 89
imp 22049 22052
imp 22053 89
imp 22054 89
imp 1508 22055
imp 22056 89
imp 22057 89
imp 1506 22058
imp 22059 89
imp 1303 1304
imp 22060 22061
imp 6464 14249
imp 22063 89
imp 22064 89
all 22065
imp 22066 89
imp 18364 89
imp 6472 22068
imp 1840 22069
imp 22070 89
imp 22067 22071
imp 22072 89
imp 22073 89
imp 6450 22074
imp 22075 89
imp 22076 89
imp 6449 22077
imp 22078 89
imp 1543 1544
imp 22079 22080
all 22081
= 1405 794
imp 22083 89
imp 2368 22084
imp 22085 89
imp 22086 89
all 22087
imp 22088 89
imp 6541 2342
imp 2281 22090
imp 22091 89
imp 22089 22092
imp 22093 89
imp 22094 89
imp 9927 22095
imp 22096 89
imp 22097 89
imp 2354 22098
imp 22099 89
imp 1873 6465
imp 22100 22101
all 22102
all 22103
imp 14034 1407
imp 22105 89
imp 22106 89
all 22107
imp 22108 89
imp 1092 14259
imp 3222 22110
imp 22111 89
imp 22109 22112
imp 22113 89
imp 22114 89
imp 1373 22115
imp 22116 89
imp 22117 89
imp 14023 22118
imp 22119 89
imp 2528 994
imp 22120 22121
all 22122
all 22123
all 22124
spec 1439 127 4252
spec 22125 142 22126
spec 22104 17 22127
spec 22082 1 22128
spec 22062 5 22129
mp 1322 22130 4252
mp 1360 22131 4252
mp 603 22044 22132
intro 22133
mp 17250 4252 22134
intro 22135
gen 22136
mp 1324 22043 22137
intro 22138
dne 22139
mp 606 4252 22140
intro 22141
mp 1327 22036 22142
intro 22143
dne 22144
intro 22145
intro 22146
gen 22147
gen 22148
gen 22149
gen 22150
mp 1446 21978 22151
intro 22152
imp 1393 1678
imp 22154 89
imp 22155 89
imp 265 22156
imp 22157 89
imp 22158 89
all 22159
imp 22160 89
imp 22161 89
all 22162
imp 22163 89
imp 1818 3854
imp 22165 89
imp 22166 89
imp 265 22167
imp 22168 89
imp 22169 89
all 22170
imp 22171 89
imp 22172 89
all 22173
imp 22174 89
imp 1829 119
imp 22175 22176
imp 3298 10317
imp 22178 89
imp 22179 89
imp 265 22180
imp 22181 89
imp 22182 89
all 22183
imp 22184 89
imp 22185 89
all 22186
imp 22187 89
imp 6984 119
imp 22188 22189
all 22190
spec 4406 127 4407
spec 22191 1 22192
spec 22177 5 22193
mp 1404 22194 4252
mp 22164 22195 4252
subst 1830 1 5 22196 4252
intro 22197
mp 1406 4252 4252
intro 22199
intro 22200
mp 1408 4252 22201
intro 22202
dne 22203
mp 1406 22198 22204
intro 22205
mp 1404 4252 4252
intro 22207
intro 22208
mp 1408 4252 22209
intro 22210
dne 22211
mp 1404 22206 22212
intro 22213
mp 1409 22214 4252
mp 19806 4252 22215
intro 22216
gen 22217
mp 1411 4252 22218
intro 22219
dne 22220
intro 22221
mp 1424 4252 4252
intro 22223
intro 22224
mp 1426 4252 22225
intro 22226
dne 22227
mp 1424 22222 22228
intro 22229
mp 1412 4252 4252
intro 22231
intro 22232
mp 1426 4252 22233
intro 22234
dne 22235
mp 1412 22230 22236
intro 22237
mp 1427 4252 4252
intro 22239
intro 22240
mp 1429 4252 22241
intro 22242
dne 22243
mp 1427 22238 22244
intro 22245
mp 1373 4252 4252
intro 22247
intro 22248
mp 1429 4252 22249
intro 22250
dne 22251
mp 1373 22246 22252
intro 22253
mp 1430 4252 4252
intro 22255
intro 22256
mp 1432 4252 22257
intro 22258
dne 22259
mp 1430 22254 22260
intro 22261
mp 1372 4252 4252
intro 22263
intro 22264
mp 1432 4252 22265
intro 22266
dne 22267
mp 1372 22262 22268
intro 22269
mp 1433 22270 4252
intro 22271
intro 22272
gen 22273
gen 22274
gen 22275
gen 22276
gen 22277
mp 1440 22153 22278
intro 22279
imp 20847 1066
all 22281
all 22282
= 323 20853
imp 22284 89
all 22285
imp 22286 89
+ 20858 142
= 17 22288
imp 22289 89
all 22290
imp 22291 89
imp 22292 89
imp 22287 22293
imp 22294 89
imp 22295 89
imp 22283 22296
imp 22297 89
imp 22298 89
imp 265 22299
imp 22300 89
imp 22301 89
all 22302
imp 22303 89
imp 22304 89
all 22305
imp 22306 89
imp 22283 20867
imp 22308 89
imp 22309 89
imp 265 22310
imp 22311 89
imp 22312 89
all 22313
imp 22314 89
imp 22315 89
all 22316
imp 22317 89
imp 22318 119
imp 22307 22319
all 22320
all 22321
imp 1364 22322
all 22323
imp 21981 6717
imp 22325 89
imp 22326 89
imp 265 22327
imp 22328 89
imp 22329 89
all 22330
imp 22331 89
imp 22332 89
all 22333
imp 22334 89
imp 21992 119
imp 22335 22336
all 22337
all 22338
ind 1364
mp 21992 21995 4252
subst 3183 1 51 22341 7605
spec 21993 5 21994
mp 22335 22343 4252
subst 1468 51 1 22342 22344
intro 22345
intro 22346
gen 22347
gen 22348
mp 22339 22340 22349
= 17 7264
imp 22351 89
imp 1303 22352
imp 22353 89
imp 22354 89
all 22355
imp 19874 963
all 22357
all 22358
= 769 19882
imp 22360 89
all 22361
imp 22362 89
+ 19887 127
= 17 22364
imp 22365 89
all 22366
imp 22367 89
imp 22368 89
imp 22363 22369
imp 22370 89
imp 22371 89
imp 22359 22372
imp 22373 89
imp 22374 89
imp 265 22375
imp 22376 89
imp 22377 89
all 22378
imp 22379 89
imp 22380 89
all 22381
imp 22382 89
imp 1543 20839
imp 22384 89
imp 22385 89
all 22386
imp 22387 89
imp 22383 22388
imp 897 1390
all 22390
all 22391
imp 22392 1231
imp 22393 89
imp 22394 89
imp 265 22395
imp 22396 89
imp 22397 89
all 22398
imp 22399 89
imp 22400 89
all 22401
imp 22402 89
imp 1873 20880
imp 22404 89
imp 22405 89
all 22406
imp 22407 89
imp 22403 22408
all 22409
spec 1253 127 4252
spec 22410 17 22411
spec 22389 5 22412
mp 22307 22413 4252
= 17 11160
imp 22415 89
imp 1543 22416
imp 22417 89
imp 22418 89
all 22419
= 323 19882
imp 22421 89
all 22422
imp 22423 89
+ 19887 142
= 17 22425
imp 22426 89
all 22427
imp 22428 89
imp 22429 89
imp 22424 22430
imp 22431 89
imp 22432 89
imp 22359 22433
imp 22434 89
imp 22435 89
imp 265 22436
imp 22437 89
imp 22438 89
all 22439
imp 22440 89
imp 22441 89
all 22442
imp 22443 89
imp 19919 1390
all 22445
all 22446
= 769 19928
imp 22448 89
all 22449
imp 22450 89
+ 19933 127
= 17 22452
imp 22453 89
all 22454
imp 22455 89
imp 22456 89
imp 22451 22457
imp 22458 89
imp 22459 89
imp 22447 22460
imp 22461 89
imp 22462 89
imp 265 22463
imp 22464 89
imp 22465 89
all 22466
imp 22467 89
imp 22468 89
all 22469
imp 22470 89
imp 6464 20880
imp 22472 89
imp 22473 89
all 22474
imp 22475 89
imp 22471 22476
spec 20909 127 20910
spec 22477 5 22478
mp 22444 22479 4252
= 12363 1
mp 22415 4252 4252
intro 22482
intro 22483
mp 22417 4252 22484
intro 22485
dne 22486
subst 1260 17 11160 22487 10207
= 12363 12355
imp 6464 1468
imp 10019 22490
imp 6522 20474
imp 22492 89
imp 22493 89
imp 265 22494
imp 22495 89
imp 22496 89
all 22497
imp 22498 89
imp 22499 89
all 22500
imp 22501 89
imp 6533 119
imp 22502 22503
all 22504
spec 22505 5 4252
spec 22491 1 22506
= 127 286
imp 22508 89
imp 6571 22509
mp 6571 4252 4252
intro 22511
intro 22512
mp 22510 4252 22513
intro 22514
dne 22515
mp 6571 22507 22516
mp 1543 4252 4252
intro 22518
intro 22519
mp 22417 4252 22520
intro 22521
dne 22522
mp 1543 22517 22523
refl 286
law 22525
subst 22489 5 1 22524 22526
subst 22481 11160 17 22488 22527
mp 22508 4252 4252
intro 22529
intro 22530
mp 22510 4252 22531
intro 22532
dne 22533
subst 4538 286 17 22528 22534
mp 21630 4252 22535
intro 22536
gen 22537
mp 22420 22480 22538
intro 22539
dne 22540
mp 37 4252 22541
intro 22542
gen 22543
mp 22356 22414 22544
intro 22545
dne 22546
intro 22547
intro 22548
gen 22549
gen 22550
intro 22551
gen 22552
mp 22324 22350 22553
gen 22554
mp 1366 22280 22555
intro 22556
spec 356 0 4252
subst 361 51 1 22032 22558
mp 361 4252 22559
intro 22560
mp 1091 4252 4252
intro 22562
intro 22563
mp 1265 4252 22564
intro 22565
dne 22566
mp 1091 10717 22567
mp 602 10703 22568
spec 10702 5 22569
spec 10700 1 22570
mp 892 22571 4252
mp 361 4252 22572
intro 22573
mp 1327 22561 22574
intro 22575
dne 22576
intro 22577
intro 22578
gen 22579
gen 22580
gen 22581
gen 22582
mp 1336 22557 22583
intro 22584
imp 1242 361
all 22586
imp 1256 22587
all 22588
imp 1215 361
all 22590
ind 1256
imp 21992 1035
spec 1217 5 4252
spec 22593 1 22594
mp 1215 22595 4252
subst 3183 1 51 22596 7605
spec 107 51 4252
subst 361 51 1 22597 22598
intro 22599
gen 22600
mp 22591 22592 22601
= 5 7264
imp 22603 89
imp 1303 22604
imp 22605 89
imp 22606 89
all 22607
imp 22608 89
imp 22318 22609
imp 20843 89
imp 20687 22611
all 22612
spec 1253 17 4252
spec 22613 5 22614
spec 22610 1 22615
mp 1242 22616 4252
mp 1244 4252 4252
intro 22618
intro 22619
mp 1246 4252 22620
intro 22621
dne 22622
subst 1037 5 1243 22623 6839
spec 368 1 4252
spec 367 127 22625
spec 13370 1 4252
mp 1080 4252 4252
intro 22628
intro 22629
mp 1246 4252 22630
intro 22631
dne 22632
mp 1080 22627 22633
mp 361 22626 22634
mp 473 22635 4252
subst 361 1243 5 22624 22636
mp 332 4252 22637
intro 22638
gen 22639
mp 1249 22617 22640
intro 22641
dne 22642
intro 22643
gen 22644
intro 22645
gen 22646
mp 22589 22602 22647
intro 22648
gen 22649
mp 1259 22585 22650
intro 22651
imp 22356 89
= 127 11160
imp 22654 89
imp 1543 22655
imp 22656 89
imp 22657 89
all 22658
imp 22659 89
* 667 17
s 22661
= 7 22662
imp 22663 89
all 22664
imp 22665 89
* 1 22662
+ 22667 5
= 127 22668
imp 22669 89
all 22670
imp 22671 89
imp 22672 89
imp 22666 22673
imp 22674 89
imp 22675 89
all 22676
= 285 277
imp 22678 89
all 22679
imp 22680 89
imp 22681 89
imp 275 22682
imp 22683 89
imp 22684 89
all 22685
imp 22686 89
all 22687
spec 449 5 4252
spec 22688 1 22689
spec 447 127 22690
= 142 12355
imp 22692 89
imp 6464 22693
imp 22694 89
imp 22695 89
all 22696
imp 22697 89
spec 22696 1 4252
= 142 258
imp 22700 89
all 22701
imp 22702 89
imp 22703 89
imp 256 22704
imp 22705 89
= 621 277
imp 22707 89
all 22708
imp 22709 89
imp 22710 89
imp 275 22711
imp 22712 89
= 621 955
imp 22714 89
all 22715
imp 22716 89
imp 22717 89
imp 954 22718
imp 22719 89
imp 22713 22720
imp 1273 22721
all 22722
all 22723
= 184 1278
imp 22725 89
all 22726
imp 22727 89
+ 1283 17
= 142 22729
imp 22730 89
all 22731
imp 22732 89
imp 22733 89
imp 22728 22734
imp 22735 89
imp 22736 89
imp 22724 22737
imp 22738 89
imp 22739 89
imp 22706 22740
imp 22741 89
imp 22742 89
all 22743
imp 22744 89
spec 1541 17 4252
s 7151
= 250 22747
imp 22748 89
all 22749
imp 22750 89
* 1 22747
+ 22752 51
= 127 22753
imp 22754 89
all 22755
imp 22756 89
imp 22757 89
imp 22751 22758
imp 22759 89
* 289 142
s 22761
= 1053 22762
imp 22763 89
all 22764
imp 22765 89
* 1 22762
+ 22767 1051
= 285 22768
imp 22769 89
all 22770
imp 22771 89
imp 22772 89
imp 22766 22773
imp 22774 89
imp 851 22775
imp 947 22776
all 22777
all 22778
imp 22779 22676
imp 22780 89
imp 22781 89
imp 22760 22782
imp 22783 89
spec 22743 5 4252
mp 22760 4252 4252
= 769 2874
imp 22787 89
all 22788
imp 22789 89
= 7 493
imp 22791 89
all 22792
imp 22793 89
* 1 493
+ 22795 5
= 621 22796
imp 22797 89
all 22798
imp 22799 89
imp 22800 89
imp 22794 22801
imp 22802 89
s 412
* 22804 285
s 22805
= 950 22806
imp 22807 89
all 22808
imp 22809 89
* 1 22806
+ 22811 948
= 621 22812
imp 22813 89
all 22814
imp 22815 89
imp 22816 89
imp 22810 22817
imp 22818 89
imp 22803 22819
imp 22790 22820
* 289 621
s 22822
= 1377 22823
imp 22824 89
all 22825
imp 22826 89
* 1 22823
+ 22828 1375
= 628 22829
imp 22830 89
all 22831
imp 22832 89
imp 22833 89
imp 22827 22834
imp 22835 89
imp 637 22836
imp 19919 22837
all 22838
spec 22839 5 4252
spec 22821 1 22840
= 2293 1516
imp 22842 89
all 22843
imp 22844 89
= 3630 5
imp 22846 89
all 22847
imp 22848 89
imp 22849 16364
imp 17014 22850
= 323 17
imp 22852 89
all 22853
imp 22854 89
imp 123 21731
imp 22855 22856
all 22857
spec 140 6 4252
spec 22858 621 22859
spec 22851 893 22860
mp 947 22861 4252
spec 117 621 4252
mp 22845 22862 22863
mp 20847 22841 22864
mp 851 22865 4252
intro 22866
intro 22867
gen 22868
gen 22869
mp 22779 4252 22870
mp 22675 22871 4252
intro 22872
mp 22781 22786 22873
intro 22874
mp 22784 22785 22875
intro 22876
mp 22745 22746 22877
intro 22878
mp 1543 4252 22879
* 20851 17
s 22881
= 1175 22882
imp 22883 89
all 22884
imp 22885 89
* 1 22882
+ 22887 1173
= 127 22888
imp 22889 89
all 22890
imp 22891 89
imp 22892 89
imp 22886 22893
imp 22894 89
= 323 22882
imp 22896 89
all 22897
imp 22898 89
+ 22887 142
= 127 22900
imp 22901 89
all 22902
imp 22903 89
imp 22904 89
imp 22899 22905
imp 22906 89
* 19880 127
s 22908
= 3719 22909
imp 22910 89
all 22911
imp 22912 89
* 1 22909
+ 22914 285
= 142 22915
imp 22916 89
all 22917
imp 22918 89
imp 22919 89
imp 22913 22920
imp 22921 89
= 7 22909
imp 22923 89
all 22924
imp 22925 89
+ 22914 5
= 142 22927
imp 22928 89
all 22929
imp 22930 89
imp 22931 89
imp 22926 22932
imp 22933 89
imp 22934 4538
imp 22922 22935
* 19926 142
s 22937
= 184 22938
imp 22939 89
all 22940
imp 22941 89
* 1 22938
+ 22943 17
= 285 22944
imp 22945 89
all 22946
imp 22947 89
imp 22948 89
imp 22942 22949
imp 22950 89
= 7 22938
imp 22952 89
all 22953
imp 22954 89
+ 22943 5
= 285 22956
imp 22957 89
all 22958
imp 22959 89
imp 22960 89
imp 22955 22961
imp 22962 89
imp 22963 119
imp 22951 22964
all 22965
= 184 493
imp 22967 89
all 22968
imp 22969 89
+ 22795 17
= 621 22971
imp 22972 89
all 22973
imp 22974 89
imp 22975 89
imp 22970 22976
imp 22977 89
imp 22803 119
imp 22978 22979
all 22980
all 22981
= 628 571
imp 22983 89
all 22984
imp 22985 89
imp 22986 89
imp 569 22987
imp 22988 89
= 628 721
imp 22990 89
all 22991
imp 22992 89
imp 22993 89
imp 720 22994
imp 22995 89
imp 22996 119
imp 22989 22997
all 22998
all 22999
all 23000
spec 734 17 4252
spec 23001 5 23002
spec 22982 322 23003
spec 22966 127 23004
spec 22936 11160 23005
mp 22907 23006 4252
= 3719 667
imp 23008 89
all 23009
imp 23010 89
= 3102 893
imp 23012 89
all 23013
imp 23014 89
* 893 127
s 23016
= 7 23017
imp 23018 89
all 23019
imp 23020 89
* 1 23017
+ 23022 5
= 142 23023
imp 23024 89
all 23025
imp 23026 89
imp 23027 89
imp 23021 23028
imp 23029 89
= 864 22909
imp 23031 89
all 23032
imp 23033 89
+ 22914 862
= 142 23035
imp 23036 89
all 23037
imp 23038 89
imp 23039 89
imp 23034 23040
imp 23041 89
imp 23030 23042
imp 23015 23043
imp 20847 22776
all 23045
spec 23046 142 4252
spec 23044 1 23047
spec 107 322 4252
mp 23011 23048 23049
mp 22675 23050 4252
mp 22895 23007 23051
mp 22654 22880 23052
intro 23053
mp 22657 22699 23054
intro 23055
mp 22698 4252 23056
intro 23057
gen 23058
mp 22677 22691 23059
intro 23060
dne 23061
intro 23062
mp 1230 4252 4252
intro 23064
intro 23065
mp 1232 4252 23066
intro 23067
dne 23068
mp 1230 23063 23069
intro 23070
mp 900 4252 4252
intro 23072
intro 23073
mp 1232 4252 23074
intro 23075
dne 23076
mp 900 23071 23077
intro 23078
mp 1233 4252 4252
intro 23080
intro 23081
mp 1235 4252 23082
intro 23083
dne 23084
mp 1233 23079 23085
intro 23086
mp 265 4252 4252
intro 23088
intro 23089
mp 1235 4252 23090
intro 23091
dne 23092
mp 265 23087 23093
intro 23094
mp 1236 23095 4252
mp 22660 4252 23096
intro 23097
gen 23098
mp 1238 4252 23099
intro 23100
dne 23101
mp 22653 4252 23102
intro 23103
gen 23104
mp 1241 4252 23105
intro 23106
dne 23107
intro 23108
gen 23109
gen 23110
gen 23111
mp 1254 22652 23112
intro 23113
= 323 22747
imp 23115 89
all 23116
imp 23117 89
+ 22752 142
= 127 23119
imp 23120 89
all 23121
imp 23122 89
imp 23123 89
imp 23118 23124
imp 23125 89
= 7 22747
imp 23127 89
all 23128
imp 23129 89
+ 22752 5
= 127 23131
imp 23132 89
all 23133
imp 23134 89
imp 23135 89
imp 23130 23136
imp 23137 89
imp 23138 3387
imp 23126 23139
s 9980
= 184 23141
imp 23142 89
all 23143
imp 23144 89
* 1 23141
+ 23146 17
= 142 23147
imp 23148 89
all 23149
imp 23150 89
imp 23151 89
imp 23145 23152
imp 23153 89
= 7 23141
imp 23155 89
all 23156
imp 23157 89
+ 23146 5
= 142 23159
imp 23160 89
all 23161
imp 23162 89
imp 23163 89
imp 23158 23164
imp 23165 89
imp 23166 119
imp 23154 23167
all 23168
= 621 571
imp 23170 89
all 23171
imp 23172 89
imp 23173 89
imp 569 23174
imp 23175 89
= 621 721
imp 23177 89
all 23178
imp 23179 89
imp 23180 89
imp 720 23181
imp 23182 89
imp 23183 119
imp 23176 23184
all 23185
all 23186
all 23187
spec 734 5 4252
spec 23188 1 23189
spec 732 0 23190
spec 23169 17 23191
spec 23140 51 23192
mp 1203 23193 4252
mp 265 23194 4252
intro 23195
mp 1203 4252 4252
intro 23197
intro 23198
mp 1205 4252 23199
intro 23200
dne 23201
mp 1203 23196 23202
intro 23203
mp 1191 4252 4252
intro 23205
intro 23206
mp 1205 4252 23207
intro 23208
dne 23209
mp 1191 23204 23210
intro 23211
mp 1206 4252 4252
intro 23213
intro 23214
mp 1208 4252 23215
intro 23216
dne 23217
mp 1206 23212 23218
intro 23219
mp 1208 4252 23090
intro 23221
dne 23222
mp 265 23220 23223
intro 23224
mp 1209 23225 4252
mp 9968 4252 23226
intro 23227
gen 23228
mp 1211 4252 23229
intro 23230
dne 23231
mp 9964 4252 23232
intro 23233
gen 23234
mp 1214 4252 23235
intro 23236
dne 23237
intro 23238
gen 23239
gen 23240
mp 1218 23114 23241
intro 23242
imp 16698 89
imp 1466 89
all 23245
imp 23246 89
imp 473 23247
imp 23248 89
imp 10251 23249
imp 23250 89
imp 23251 89
all 23252
imp 23253 89
spec 23252 5 4252
imp 1150 16879
imp 1466 16784
all 23257
imp 16889 16810
all 23259
all 23260
spec 1161 127 4252
spec 23261 17 23262
spec 23258 5 23263
spec 23256 1 23264
mp 1132 23265 4252
mp 1157 23255 23266
intro 23267
mp 23254 4252 23268
intro 23269
gen 23270
mp 1134 4252 23271
intro 23272
dne 23273
mp 23244 4252 23274
intro 23275
gen 23276
mp 1137 18872 23277
intro 23278
dne 23279
mp 1170 4252 23280
intro 23281
imp 206 1762
* 5 0
+ 23284 1
= 23285 17
imp 23286 89
imp 349 23287
imp 23288 89
imp 23289 89
all 23290
imp 23291 89
imp 361 23292
imp 23293 89
imp 23283 23294
imp 23295 89
spec 1168 0 4252
mp 23283 4252 7137
mp 23293 23298 18928
intro 23299
mp 23296 23297 23300
intro 23301
mp 1170 4252 23302
intro 23303
mp 207 23282 23304
intro 23305
dne 23306
gen 23307
gen 23308
mp 1172 23243 23309
intro 23310
mp 943 4252 18964
spec 1151 1 4252
mp 1132 23313 4252
intro 23314
intro 23315
mp 1154 23312 23316
intro 23317
intro 23318
gen 23319
gen 23320
gen 23321
gen 23322
mp 1162 23311 23323
intro 23324
spec 451 1 4252
mp 361 23326 4252
imp 1488 89
all 23328
imp 23329 89
imp 1583 89
all 23331
imp 23332 89
subst 1037 5 208 4252 6839
= 7 183
imp 23335 89
all 23336
imp 23337 89
+ 21797 5
= 23339 142
imp 23340 89
all 23341
imp 23342 89
imp 23343 89
imp 23338 23344
imp 23345 89
imp 23346 89
all 23347
spec 429 1 4252
spec 428 17 23349
+ 6749 1
= 23351 285
imp 23352 89
imp 16348 23353
imp 23354 89
imp 23355 89
all 23356
imp 23357 89
imp 23358 89
all 23359
imp 23360 89
= 7 667
imp 23362 89
all 23363
imp 23364 89
+ 672 1
= 23366 621
imp 23367 89
imp 23365 23368
imp 23369 89
imp 23370 89
all 23371
imp 23372 89
imp 23373 89
all 23374
imp 23375 89
spec 23374 1 4252
imp 690 23341
imp 23378 89
spec 23356 5 4252
mp 690 4252 4252
mp 23340 23381 4252
intro 23382
mp 23379 23380 23383
intro 23384
mp 23358 23377 23385
intro 23386
mp 23376 4252 23387
intro 23388
gen 23389
mp 23342 4252 23390
intro 23391
dne 23392
intro 23393
mp 23343 4252 4252
intro 23395
intro 23396
mp 23345 4252 23397
intro 23398
dne 23399
mp 23343 23394 23400
intro 23401
mp 23338 4252 4252
intro 23403
intro 23404
mp 23345 4252 23405
intro 23406
dne 23407
mp 23338 23402 23408
intro 23409
mp 23346 23410 4252
mp 23361 4252 23411
intro 23412
gen 23413
mp 23348 23350 23414
intro 23415
dne 23416
subst 23333 208 5 23334 23417
mp 23330 4252 23418
intro 23419
gen 23420
mp 211 23327 23421
intro 23422
dne 23423
intro 23424
gen 23425
gen 23426
mp 1141 23325 23427
intro 23428
imp 1242 89
all 23430
imp 23431 89
imp 1125 23432
all 23433
imp 1215 89
all 23435
imp 23436 89
ind 1125
spec 23435 51 4252
spec 320 1 4252
mp 320 23439 23440
intro 23441
mp 23437 23438 23442
imp 22318 89
all 23444
imp 23445 89
spec 23444 1405 4252
s 12311
+ 23448 1
= 23449 20853
imp 23450 89
all 23451
imp 23452 89
+ 20858 12311
= 17 23454
imp 23455 89
all 23456
imp 23457 89
imp 23458 89
imp 23453 23459
imp 23460 89
imp 23461 89
imp 22283 23462
imp 23463 89
imp 23464 89
imp 265 23465
imp 23466 89
imp 23467 89
all 23468
imp 23469 89
imp 23470 89
all 23471
imp 23472 89
imp 1080 23473
s 4276
+ 23475 1
= 23476 906
imp 23477 89
all 23478
imp 23479 89
+ 911 4276
= 17 23481
imp 23482 89
all 23483
imp 23484 89
imp 23485 89
imp 23480 23486
imp 23487 89
imp 23488 89
imp 20676 23489
imp 23490 89
imp 23491 89
imp 265 23492
imp 23493 89
imp 23494 89
all 23495
imp 23496 89
imp 23497 89
all 23498
imp 23499 89
imp 1618 23500
all 23501
spec 934 17 4252
spec 23502 5 23503
spec 23474 1 23504
mp 892 23505 4252
mp 931 23447 23506
intro 23507
mp 23446 4252 23508
intro 23509
gen 23510
mp 1124 4252 23511
intro 23512
dne 23513
intro 23514
gen 23515
mp 23434 23443 23516
gen 23517
mp 1127 23429 23518
intro 23519
imp 3189 89
= 25 51
imp 23522 89
all 23523
imp 23524 89
imp 23525 1762
imp 21992 995
imp 23527 89
imp 23528 89
all 23529
imp 23530 89
imp 1005 3406
imp 1034 23532
imp 23533 89
imp 23531 23534
imp 23535 89
imp 23536 89
imp 6919 23537
imp 23538 89
imp 23539 89
imp 23526 23540
imp 23541 89
imp 23542 89
all 23543
imp 23544 89
imp 3189 23545
imp 23521 1762
imp 23547 89
imp 23546 23548
imp 23549 89
spec 1118 0 4252
mp 3189 4252 4252
intro 23552
dne 23553
intro 23554
mp 23546 4252 23555
mp 23547 23556 7137
intro 23557
mp 23550 23551 23558
intro 23559
mp 1120 4252 23560
intro 23561
imp 1111 89
all 23563
spec 1029 1 4252
spec 1028 5 23565
imp 1266 6884
imp 1327 206
imp 23568 89
imp 23567 23569
imp 23570 89
imp 23571 89
all 23572
imp 23573 89
spec 23572 1 4252
mp 1112 4252 7165
mp 1043 4252 4252
intro 23577
dne 23578
intro 23579
mp 1114 23576 23580
intro 23581
mp 1117 23575 23582
intro 23583
mp 23574 4252 23584
intro 23585
gen 23586
mp 23564 23566 23587
intro 23588
dne 23589
mp 1120 4252 23590
intro 23591
mp 23521 23562 23592
intro 23593
dne 23594
gen 23595
gen 23596
mp 1122 23520 23597
intro 23598
imp 3077 89
all 23600
imp 23601 89
spec 1029 5 4252
spec 23602 1 23603
imp 1721 1082
imp 23605 89
imp 23606 89
all 23607
imp 23608 89
imp 23609 6962
imp 23610 89
imp 23611 89
imp 1050 23612
imp 23613 89
imp 23614 89
imp 3058 23615
imp 23616 89
imp 23617 89
all 23618
imp 23619 89
imp 23620 89
all 23621
imp 23622 89
imp 1905 89
all 23624
imp 23625 89
imp 1404 1082
imp 23627 89
imp 23628 89
all 23629
imp 23630 89
imp 23631 6962
imp 23632 89
imp 23633 89
imp 1373 23634
imp 23635 89
imp 23636 89
imp 1372 23637
imp 23638 89
imp 23639 89
all 23640
imp 23641 89
spec 23624 5 4252
spec 23640 1 4252
mp 1022 23644 4252
intro 23645
mp 23642 23643 23646
intro 23647
mp 23626 4252 23648
intro 23649
gen 23650
mp 1024 4252 23651
intro 23652
dne 23653
mp 23623 4252 23654
intro 23655
gen 23656
mp 1027 23604 23657
intro 23658
dne 23659
gen 23660
gen 23661
mp 1030 23599 23662
intro 23663
imp 349 23602
all 23665
all 23666
= 7 6
imp 23668 89
all 23669
imp 23670 89
imp 23338 23602
imp 1873 995
imp 23673 89
imp 23674 89
all 23675
imp 23676 89
imp 1005 1883
imp 1840 23678
imp 23679 89
imp 23677 23680
imp 23681 89
imp 23682 89
imp 943 23683
imp 23684 89
imp 23685 89
imp 1858 23686
imp 23687 89
imp 23688 89
all 23689
imp 23690 89
imp 23691 89
all 23692
imp 23693 89
imp 349 23694
all 23695
spec 23696 208 4252
spec 23672 1 23697
spec 107 208 4252
mp 23671 23698 23699
gen 23700
intro 23701
all 23672
imp 23666 23703
all 23704
= 7 0
imp 23706 89
all 23707
imp 23708 89
imp 23709 1028
all 23710
ind 23666
spec 196 1 4252
imp 112 201
imp 269 23714
spec 16367 0 16368
spec 23715 1 23716
mp 23709 23717 4252
mp 112 23718 10894
mp 195 23713 23719
intro 23720
dne 23721
intro 23722
gen 23723
mp 23711 23712 23724
imp 1047 89
imp 940 1762
= 64 17
imp 23728 89
imp 6742 23729
imp 23730 89
imp 23731 89
all 23732
imp 23733 89
imp 2471 1011
imp 1004 23735
imp 23736 89
imp 23734 23737
imp 23738 89
imp 23739 89
imp 23727 23740
imp 23741 89
imp 23742 89
imp 6918 23743
imp 23744 89
imp 23745 89
all 23746
imp 23747 89
spec 23600 0 4252
imp 1047 1762
= 64 5
imp 23751 89
imp 20739 23752
imp 23753 89
imp 23754 89
all 23755
imp 23756 89
imp 207 1097
imp 1091 23758
imp 23759 89
imp 23757 23760
imp 23761 89
imp 23762 89
imp 23283 23763
imp 23764 89
imp 23765 89
imp 23750 23766
imp 23767 89
spec 23746 1 4252
mp 23750 4252 7137
imp 21981 309
imp 23771 89
imp 23772 89
imp 265 23773
imp 23774 89
imp 23775 89
all 23776
imp 23777 89
imp 23778 89
all 23779
imp 23780 89
imp 56 89
imp 23781 23782
imp 23783 89
spec 23755 51 4252
spec 320 17 4252
mp 23781 4252 23786
mp 56 23787 6846
intro 23788
mp 23784 23785 23789
intro 23790
mp 23757 4252 23791
mp 23759 23792 7166
intro 23793
mp 23762 23298 23794
intro 23795
mp 23765 23770 23796
intro 23797
mp 23768 23769 23798
intro 23799
mp 23748 23749 23800
intro 23801
mp 23602 4252 23802
intro 23803
imp 10414 89
all 23805
imp 23806 89
imp 10435 89
all 23808
imp 23809 89
imp 532 23810
spec 23811 1 4252
+ 252 1
= 23813 17
imp 23814 89
all 23815
imp 23816 89
= 7 252
imp 23818 89
all 23819
imp 23820 89
= 184 22747
imp 23822 89
all 23823
imp 23824 89
+ 22747 1
= 23826 5
imp 23827 89
all 23828
imp 23829 89
imp 23830 201
imp 23825 23831
s 55
spec 16367 23833 16368
spec 23832 5 23834
= 208 23833
= 6 1
imp 23837 201
spec 125 208 4252
spec 23838 23833 23839
= 1 252
= 252 1
+ 1 51
spec 15 1 4252
spec 14 51 23844
+ 5 51
= 1 23846
= 23846 1
s 21579
s 17521
= 23850 208
add0 1
law 23852
refl 23849
law 23854
subst 23851 21579 1 23853 23855
addS 1 0
law 23857
subst 23848 23849 208 23856 23858
refl 23843
law 23860
subst 23847 23843 208 23859 23861
= 252 208
refl 23833
law 23864
subst 23863 55 1 6846 23865
subst 23842 208 23843 23862 23866
subst 23842 23843 328 23845 23867
subst 23841 23833 328 23868 23865
subst 23837 23843 328 23845 23862
subst 23837 328 23833 23869 23870
mp 23836 23840 23871
mp 23821 23835 23872
= 1462 17
imp 23874 89
all 23875
imp 23876 89
= 23813 1461
imp 23878 89
all 23879
imp 23880 89
= 23826 11112
imp 23882 89
all 23883
imp 23884 89
= 16773 5
imp 23886 89
all 23887
imp 23888 89
imp 23889 23830
imp 23885 23890
+ 23141 1
= 23892 17
imp 23893 89
all 23894
imp 23895 89
= 23892 5
imp 23897 89
all 23898
imp 23899 89
imp 123 23900
imp 23896 23901
all 23902
spec 140 23833 4252
spec 23903 370 23904
spec 23891 5 23905
= 23826 2012
imp 23907 89
all 23908
imp 23909 89
imp 123 23910
imp 332 23911
imp 1416 23912
= 23826 7742
imp 23914 89
all 23915
imp 23916 89
imp 123 23917
imp 332 23918
imp 1840 23919
all 23920
= 23826 163
imp 23922 89
all 23923
imp 23924 89
imp 123 23925
imp 332 23926
imp 1091 23927
all 23928
all 23929
spec 344 51 4252
spec 23930 127 23931
spec 23921 1 23932
spec 23913 1 23933
imp 939 89
imp 10876 89
imp 23936 1460
spec 351 127 4252
spec 23937 51 23938
mp 23935 23939 4252
mp 1004 23934 23940
subst 13034 0 1 10724 13131
subst 1468 370 0 23942 16087
mp 940 4252 23943
intro 23944
mp 206 23945 10896
intro 23946
mp 9845 10895 23947
mp 361 23941 23948
spec 107 1 4252
mp 107 23949 23950
mp 23881 23906 23951
imp 18380 23889
spec 125 370 4252
spec 23953 5 23954
mp 1093 23955 4252
mp 23877 23952 23956
mp 23817 23873 23957
mp 349 23812 23958
imp 2544 89
all 23960
imp 23961 89
imp 10583 89
all 23963
imp 23964 89
imp 10122 89
all 23966
imp 23967 89
= 412 0
imp 3634 23969
imp 1507 23969
imp 19919 3653
all 23972
all 23973
imp 23974 22460
imp 23975 89
imp 23976 89
imp 265 23977
imp 23978 89
imp 23979 89
all 23980
imp 23981 89
imp 23982 89
all 23983
imp 23984 89
imp 23985 1545
imp 23986 89
imp 23987 89
all 23988
imp 23989 89
imp 23990 9856
imp 23991 89
imp 23992 89
imp 23971 23993
imp 23994 89
imp 23995 89
imp 23970 23996
imp 23997 89
imp 23998 89
all 23999
imp 24000 89
spec 23966 183 4252
= 183 0
imp 2297 24003
imp 1268 24003
imp 19874 2315
all 24006
all 24007
imp 24008 22372
imp 24009 89
imp 24010 89
imp 265 24011
imp 24012 89
imp 24013 89
all 24014
imp 24015 89
imp 24016 89
all 24017
imp 24018 89
= 1405 285
imp 24020 89
imp 24019 24021
imp 24022 89
imp 24023 89
all 24024
imp 24025 89
imp 1311 2342
imp 2281 24027
imp 24028 89
imp 24026 24029
imp 24030 89
imp 24031 89
imp 24005 24032
imp 24033 89
imp 24034 89
imp 24004 24035
imp 24036 89
spec 23999 5 4252
mp 2297 4252 4252
intro 24039
dne 24040
intro 24041
mp 24004 4252 24042
mp 1268 4252 4252
intro 24044
dne 24045
intro 24046
mp 24005 4252 24047
imp 20847 1815
all 24049
all 24050
= 21241 20853
imp 24052 89
all 24053
imp 24054 89
+ 20858 18083
= 17 24056
imp 24057 89
all 24058
imp 24059 89
imp 24060 89
imp 24055 24061
imp 24062 89
imp 24063 89
imp 24051 24064
imp 24065 89
imp 24066 89
imp 265 24067
imp 24068 89
imp 24069 89
all 24070
imp 24071 89
imp 24072 89
all 24073
imp 24074 89
* 12355 5
= 24076 142
imp 24077 89
imp 24075 24078
imp 24079 89
spec 24024 12355 4252
= 20087 19882
imp 24082 89
all 24083
imp 24084 89
+ 19887 20085
= 17 24086
imp 24087 89
all 24088
imp 24089 89
imp 24090 89
imp 24085 24091
imp 24092 89
imp 24093 89
imp 24008 24094
imp 24095 89
imp 24096 89
imp 265 24097
imp 24098 89
imp 24099 89
all 24100
imp 24101 89
imp 24102 89
all 24103
imp 24104 89
imp 2368 24105
spec 20158 17 20159
spec 24106 1 24107
mp 1873 24108 4252
mp 24075 4252 24109
* 862 17
= 24111 1
* 621 64
* 628 10367
= 24114 1
= 24114 2337
refl 24113
law 24117
subst 24116 64 127 4252 24118
subst 24115 11136 142 4252 24119
* 1 1173
= 1 24114
* 1 7742
* 5 17747
= 24124 59
refl 24123
law 24126
subst 24125 7742 1173 17750 24127
spec 17625 5 17626
* 1841 5
* 12381 17
= 24131 1405
refl 24130
law 24133
subst 24132 1841 12355 17631 24134
= 1 24131
spec 12384 5 17641
subst 24136 24130 24113 24137 24134
subst 24115 24130 24076 24135 24138
subst 24115 24076 24123 24129 24139
subst 24115 24123 24121 24128 24140
subst 24122 24113 24121 24141 24118
subst 24112 24123 24121 24128 24129
subst 24112 24121 24113 24142 24143
subst 24112 24113 142 24120 24144
mp 24077 24110 24145
intro 24146
mp 24080 24081 24147
intro 24148
mp 24026 4252 24149
mp 2281 4252 4252
= 2337 0
subst 1499 127 0 4252 13326
mul0 621
law 24154
subst 24152 0 127 24153 24155
= 1 20433
refl 11136
law 24158
subst 24157 11136 142 4252 24159
subst 4338 11136 0 24156 24160
mp 1268 4252 24161
intro 24162
mp 1092 24151 24163
intro 24164
intro 24165
mp 24028 24150 24166
intro 24167
mp 24031 24048 24168
intro 24169
mp 24034 24043 24170
intro 24171
mp 24037 24038 24172
intro 24173
mp 24001 24002 24174
intro 24175
intro 24176
mp 994 4252 4252
intro 24178
intro 24179
mp 23673 4252 24180
intro 24181
dne 24182
mp 994 24177 24183
intro 24184
mp 1873 4252 4252
intro 24186
intro 24187
mp 23673 4252 24188
intro 24189
dne 24190
mp 1873 24185 24191
intro 24192
mp 23674 24193 4252
mp 23968 4252 24194
intro 24195
gen 24196
mp 23676 4252 24197
intro 24198
dne 24199
intro 24200
mp 23679 4252 4252
intro 24202
intro 24203
mp 23681 4252 24204
intro 24205
dne 24206
mp 23679 24201 24207
intro 24208
mp 23677 4252 4252
intro 24210
intro 24211
mp 23681 4252 24212
intro 24213
dne 24214
mp 23677 24209 24215
intro 24216
mp 23682 4252 4252
intro 24218
intro 24219
mp 23684 4252 24220
intro 24221
dne 24222
mp 23682 24217 24223
intro 24224
mp 23684 4252 19597
intro 24226
dne 24227
mp 943 24225 24228
intro 24229
mp 23685 4252 4252
intro 24231
intro 24232
mp 23687 4252 24233
intro 24234
dne 24235
mp 23685 24230 24236
intro 24237
mp 1858 4252 4252
intro 24239
intro 24240
mp 23687 4252 24241
intro 24242
dne 24243
mp 1858 24238 24244
intro 24245
mp 23688 24246 4252
mp 23965 4252 24247
intro 24248
gen 24249
mp 23690 4252 24250
intro 24251
dne 24252
mp 23962 4252 24253
intro 24254
gen 24255
mp 23693 23959 24256
intro 24257
dne 24258
mp 23807 4252 24259
intro 24260
gen 24261
mp 1095 4252 24262
intro 24263
dne 24264
mp 23602 4252 24265
intro 24266
mp 1097 23804 24267
intro 24268
dne 24269
mp 23602 4252 24270
intro 24271
mp 206 4252 4252
intro 24273
dne 24274
intro 24275
intro 24276
mp 23759 23792 24277
intro 24278
mp 23762 23298 24279
intro 24280
mp 23765 23770 24281
intro 24282
mp 23768 23769 24283
intro 24284
mp 23748 23749 24285
intro 24286
mp 23602 4252 24287
intro 24288
mp 207 24272 24289
intro 24290
dne 24291
mp 23602 4252 24292
intro 24293
intro 10697
mp 23759 23792 24295
intro 24296
mp 23762 23298 24297
intro 24298
mp 23765 23770 24299
intro 24300
mp 23768 23769 24301
intro 24302
mp 23748 23749 24303
intro 24304
mp 23602 4252 24305
intro 24306
mp 23726 24294 24307
intro 24308
dne 24309
intro 24310
imp 1145 23810
spec 24312 1 4252
imp 136 201
imp 844 24314
spec 16367 5 16368
spec 24315 17 24316
mp 349 24317 4252
= 769 6
imp 24319 89
all 24320
imp 24321 89
imp 24322 136
spec 247 5 4252
spec 24323 17 24324
mp 690 24325 4252
mp 488 24318 24326
mp 532 24313 24327
intro 24328
gen 24329
mp 23696 24311 24330
intro 24331
gen 24332
intro 24333
gen 24334
mp 23705 23725 24335
mp 23667 23702 24336
gen 24337
mp 1030 23664 24338
intro 24339
s 15894
+ 24341 1
= 24342 20853
imp 24343 89
all 24344
imp 24345 89
+ 20858 15894
= 17 24347
imp 24348 89
all 24349
imp 24350 89
imp 24351 89
imp 24346 24352
imp 24353 89
imp 24354 89
imp 22283 24355
imp 24356 89
imp 24357 89
imp 265 24358
imp 24359 89
imp 24360 89
all 24361
imp 24362 89
imp 24363 89
all 24364
imp 24365 89
s 15990
+ 24367 1
= 24368 19882
imp 24369 89
all 24370
imp 24371 89
+ 19887 15990
= 17 24373
imp 24374 89
all 24375
imp 24376 89
imp 24377 89
imp 24372 24378
imp 24379 89
imp 24380 89
imp 22359 24381
imp 24382 89
imp 24383 89
imp 265 24384
imp 24385 89
imp 24386 89
all 24387
imp 24388 89
imp 24389 89
all 24390
imp 24391 89
= 7 490
imp 24393 89
all 24394
imp 24395 89
* 1 490
+ 24397 5
= 621 24398
imp 24399 89
all 24400
imp 24401 89
imp 24402 89
imp 24396 24403
imp 24404 89
imp 24405 284
imp 19874 24406
all 24407
all 24408
imp 24409 89
imp 24380 24410
imp 24411 89
imp 24412 89
all 24413
imp 24414 89
imp 24415 89
all 24416
imp 637 284
imp 19919 24418
all 24419
all 24420
imp 24421 89
imp 22459 24422
imp 24423 89
imp 24424 89
all 24425
imp 24426 89
imp 24427 89
all 24428
imp 24429 89
= 827 796
imp 24431 89
all 24432
imp 24433 89
imp 24434 89
imp 793 24435
imp 24436 89
imp 24437 284
imp 787 24438
all 24439
all 24440
imp 24441 89
imp 783 24442
imp 24443 89
imp 24444 89
all 24445
imp 24446 89
imp 24447 89
all 24448
imp 24449 89
all 24450
all 24451
spec 819 5 4252
spec 24452 1 24453
spec 817 412 24454
spec 24430 2198 24455
* 621 794
s 24457
+ 24458 1
= 24459 19928
imp 24460 89
all 24461
imp 24462 89
+ 19933 24457
= 17 24464
imp 24465 89
all 24466
imp 24467 89
imp 24468 89
imp 24463 24469
imp 24470 89
imp 24471 89
imp 22447 24472
imp 24473 89
imp 24474 89
imp 265 24475
imp 24476 89
imp 24477 89
all 24478
imp 24479 89
imp 24480 89
all 24481
imp 24482 89
imp 19964 1815
all 24484
all 24485
* 628 827
s 24487
+ 24488 1
= 24489 19970
imp 24490 89
all 24491
imp 24492 89
+ 19975 24487
= 17 24494
imp 24495 89
all 24496
imp 24497 89
imp 24498 89
imp 24493 24499
imp 24500 89
imp 24501 89
imp 24486 24502
imp 24503 89
imp 24504 89
imp 265 24505
imp 24506 89
imp 24507 89
all 24508
imp 24509 89
imp 24510 89
all 24511
imp 24512 89
= 127 258
imp 24514 89
all 24515
imp 24516 89
imp 24517 89
imp 256 24518
imp 24519 89
= 285 1382
imp 24521 89
all 24522
imp 24523 89
imp 24524 89
imp 1381 24525
imp 24526 89
imp 22684 24527
imp 19919 24528
all 24529
all 24530
= 127 24464
imp 24532 89
all 24533
imp 24534 89
imp 24535 89
imp 24463 24536
imp 24537 89
imp 24538 89
imp 24531 24539
imp 24540 89
imp 24541 89
imp 24520 24542
imp 24543 89
imp 24544 89
all 24545
imp 24546 89
spec 24511 5 4252
spec 24545 1 4252
= 250 23141
imp 24550 89
all 24551
imp 24552 89
+ 23146 51
= 142 24554
imp 24555 89
all 24556
imp 24557 89
imp 24558 89
imp 24553 24559
imp 24560 89
= 328 893
imp 24562 89
all 24563
imp 24564 89
= 328 1516
imp 24566 89
all 24567
imp 24568 89
* 51 142
s 24570
= 7 24571
imp 24572 89
all 24573
imp 24574 89
* 1 24571
+ 24576 5
= 285 24577
imp 24578 89
all 24579
imp 24580 89
imp 24581 89
imp 24575 24582
imp 24583 89
imp 24584 23138
imp 24569 24585
spec 24408 0 4252
spec 24586 51 24587
spec 356 285 4252
mp 24565 24588 24589
mp 24561 24590 4252
mp 265 4252 24591
imp 4493 89
* 289 285
s 24594
= 950 24595
imp 24596 89
all 24597
imp 24598 89
* 1 24595
+ 24600 948
= 621 24601
imp 24602 89
all 24603
imp 24604 89
imp 24605 89
imp 24599 24606
imp 24607 89
+ 289 1
= 24609 2874
imp 24610 89
all 24611
imp 24612 89
+ 22804 1
= 24614 3193
imp 24615 89
all 24616
imp 24617 89
* 22804 621
s 24619
= 7 24620
imp 24621 89
all 24622
imp 24623 89
* 1 24620
+ 24625 5
= 628 24626
imp 24627 89
all 24628
imp 24629 89
imp 24630 89
imp 24624 24631
imp 24632 89
* 22804 142
s 24634
= 7 24635
imp 24636 89
all 24637
imp 24638 89
* 1 24635
+ 24640 5
= 285 24641
imp 24642 89
all 24643
imp 24644 89
imp 24645 89
imp 24639 24646
imp 24647 89
imp 24633 24648
imp 24618 24649
imp 803 24405
imp 19964 24651
all 24652
spec 24653 6 4252
spec 24650 4277 24654
= 24614 6
imp 24656 89
all 24657
imp 24658 89
imp 16364 24659
spec 190 6 4252
spec 24660 628 24661
mp 1273 24662 4252
mp 24613 24655 24663
* 412 621
s 24665
= 7 24666
imp 24667 89
all 24668
imp 24669 89
* 1 24666
+ 24671 5
= 628 24672
imp 24673 89
all 24674
imp 24675 89
imp 24676 89
imp 24670 24677
imp 24678 89
= 1377 24620
imp 24680 89
all 24681
imp 24682 89
+ 24625 1375
= 628 24684
imp 24685 89
all 24686
imp 24687 89
imp 24688 89
imp 24683 24689
imp 24690 89
imp 24679 24691
imp 17034 24692
* 289 628
s 24694
= 1802 24695
imp 24696 89
all 24697
imp 24698 89
* 1 24695
+ 24700 1800
= 794 24701
imp 24702 89
all 24703
imp 24704 89
imp 24705 89
imp 24699 24706
imp 24707 89
imp 803 24708
imp 2869 24709
all 24710
spec 24711 5 4252
spec 24693 1 24712
mp 1273 24713 4252
all 24653
imp 20007 837
all 24716
all 24717
= 769 3193
imp 24719 89
all 24720
imp 24721 89
imp 728 24679
imp 24722 24723
imp 24718 24724
= 184 3890
imp 24726 89
all 24727
imp 24728 89
* 183 827
s 24730
= 7 24731
imp 24732 89
all 24733
imp 24734 89
* 1 24731
+ 24736 5
= 1374 24737
imp 24738 89
all 24739
imp 24740 89
imp 24741 89
imp 24735 24742
imp 24743 89
imp 24744 803
imp 24729 24745
all 24746
all 24747
imp 24405 803
imp 19964 24749
imp 24748 24750
all 24751
* 183 1374
s 24753
= 7 24754
imp 24755 89
all 24756
imp 24757 89
* 1 24754
+ 24759 5
= 1799 24760
imp 24761 89
all 24762
imp 24763 89
imp 24764 89
imp 24758 24765
imp 24766 89
imp 24767 836
imp 620 24768
all 24769
all 24770
imp 637 836
imp 844 24772
imp 24771 24773
all 24774
all 24775
* 183 1799
s 24777
= 7 24778
imp 24779 89
all 24780
imp 24781 89
* 1 24778
+ 24783 5
= 2299 24784
imp 24785 89
all 24786
imp 24787 89
imp 24788 89
imp 24782 24789
imp 24790 89
= 1374 630
imp 24792 89
all 24793
imp 24794 89
imp 24795 89
imp 627 24796
imp 24797 89
imp 24791 24798
imp 620 24799
all 24800
all 24801
= 794 747
imp 24803 89
all 24804
imp 24805 89
imp 24806 89
imp 745 24807
imp 24808 89
imp 24809 24744
imp 844 24810
imp 24802 24811
all 24812
all 24813
all 24814
* 183 2299
s 24816
= 7 24817
imp 24818 89
all 24819
imp 24820 89
* 1 24817
+ 24822 5
= 2655 24823
imp 24824 89
all 24825
imp 24826 89
imp 24827 89
imp 24821 24828
imp 24829 89
imp 24830 637
imp 620 24831
all 24832
all 24833
imp 851 24767
imp 844 24835
imp 24834 24836
all 24837
all 24838
all 24839
all 24840
= 2728 829
imp 24842 89
all 24843
imp 24844 89
imp 24845 89
imp 826 24846
imp 24847 89
imp 24848 637
imp 620 24849
all 24850
all 24851
= 2299 630
imp 24853 89
all 24854
imp 24855 89
imp 24856 89
imp 627 24857
imp 24858 89
imp 851 24859
imp 844 24860
imp 24852 24861
all 24862
all 24863
all 24864
all 24865
all 24866
spec 860 285 4252
spec 24867 142 24868
spec 24841 127 24869
spec 24815 17 24870
spec 24776 1516 24871
spec 24752 5 24872
spec 24725 1 24873
mp 24715 24874 4252
mp 19874 24875 4252
mp 284 24876 4252
mp 24405 24714 24877
mp 24608 24664 24878
intro 24879
= 25 794
imp 24881 89
all 24882
imp 24883 89
imp 1469 16364
imp 136 24885
spec 225 5 4252
spec 24886 628 24887
spec 24323 628 24324
mp 19874 24889 4252
mp 24884 24888 24890
mp 24593 24891 4252
mp 1273 24880 24892
mp 962 4252 24893
intro 24894
* 17 1374
s 24896
+ 24897 1
s 6
* 24899 142
s 24900
= 24898 24901
imp 24902 89
all 24903
imp 24904 89
* 1 24901
+ 24906 24896
= 285 24907
imp 24908 89
all 24909
imp 24910 89
imp 24911 89
imp 24905 24912
imp 24913 89
subst 1037 5 628 4252 6839
* 20011 142
s 24916
= 1377 24917
imp 24918 89
all 24919
imp 24920 89
* 1 24917
+ 24922 1375
= 285 24923
imp 24924 89
all 24925
imp 24926 89
imp 24927 89
imp 24921 24928
imp 24929 89
* 2874 127
s 24931
= 7 24932
imp 24933 89
all 24934
imp 24935 89
* 1 24932
+ 24937 5
= 142 24938
imp 24939 89
all 24940
imp 24941 89
imp 24942 89
imp 24936 24943
imp 24944 89
= 2873 24932
imp 24946 89
all 24947
imp 24948 89
+ 24937 628
= 142 24950
imp 24951 89
all 24952
imp 24953 89
imp 24954 89
imp 24949 24955
imp 24956 89
* 3193 142
s 24958
= 3759 24959
imp 24960 89
all 24961
imp 24962 89
* 1 24959
+ 24964 794
= 285 24965
imp 24966 89
all 24967
imp 24968 89
imp 24969 89
imp 24963 24970
imp 24971 89
= 7 24959
imp 24973 89
all 24974
imp 24975 89
+ 24964 5
= 285 24977
imp 24978 89
all 24979
imp 24980 89
imp 24981 89
imp 24976 24982
imp 24983 89
imp 24984 7263
imp 24972 24985
* 2748 285
s 24987
= 184 24988
imp 24989 89
all 24990
imp 24991 89
* 1 24988
+ 24993 17
= 621 24994
imp 24995 89
all 24996
imp 24997 89
imp 24998 89
imp 24992 24999
imp 25000 89
= 7 24988
imp 25002 89
all 25003
imp 25004 89
+ 24993 5
= 621 25006
imp 25007 89
all 25008
imp 25009 89
imp 25010 89
imp 25005 25011
imp 25012 89
imp 25013 119
imp 25001 25014
all 25015
= 184 24666
imp 25017 89
all 25018
imp 25019 89
+ 24671 17
= 628 25021
imp 25022 89
all 25023
imp 25024 89
imp 25025 89
imp 25020 25026
imp 25027 89
imp 24679 119
imp 25028 25029
all 25030
all 25031
= 794 571
imp 25033 89
all 25034
imp 25035 89
imp 25036 89
imp 569 25037
imp 25038 89
= 794 721
imp 25040 89
all 25041
imp 25042 89
imp 25043 89
imp 720 25044
imp 25045 89
imp 25046 119
imp 25039 25047
all 25048
all 25049
all 25050
spec 734 127 4252
spec 25051 17 25052
spec 25032 628 25053
spec 25016 621 25054
spec 24986 1 25055
* 2874 285
s 25057
= 2873 25058
imp 25059 89
all 25060
imp 25061 89
* 1 25058
+ 25063 628
= 621 25064
imp 25065 89
all 25066
imp 25067 89
imp 25068 89
imp 25062 25069
imp 25070 89
= 3759 2874
imp 25072 89
all 25073
imp 25074 89
= 3194 3193
imp 25076 89
all 25077
imp 25078 89
* 3193 621
s 25080
= 7 25081
imp 25082 89
all 25083
imp 25084 89
* 1 25081
+ 25086 5
= 628 25087
imp 25088 89
all 25089
imp 25090 89
imp 25091 89
imp 25085 25092
imp 25093 89
imp 25094 24984
imp 25079 25095
spec 24653 628 4252
spec 25096 621 25097
spec 107 1516 4252
mp 25075 25098 25099
mp 25071 25100 4252
mp 24957 25056 25101
= 184 534
imp 25103 89
all 25104
imp 25105 89
* 1 534
+ 25107 17
= 285 25108
imp 25109 89
all 25110
imp 25111 89
imp 25112 89
imp 25106 25113
imp 25114 89
subst 25115 5 628 4252 4252
mp 24945 25102 25116
subst 24930 621 1 25117 4252
subst 24914 628 5 24915 25118
mp 962 4252 25119
intro 25120
mp 24593 24895 25121
intro 25122
dne 25123
intro 25124
intro 25125
gen 25126
gen 25127
mp 22359 4252 25128
mp 24380 25129 4252
intro 25130
mp 24383 24592 25131
intro 25132
mp 24386 24549 25133
intro 25134
mp 24547 24548 25135
intro 25136
intro 25137
mp 24409 4252 4252
intro 25139
intro 25140
mp 24411 4252 25141
intro 25142
dne 25143
mp 24409 25138 25144
intro 25145
mp 24380 4252 4252
intro 25147
intro 25148
mp 24411 4252 25149
intro 25150
dne 25151
mp 24380 25146 25152
intro 25153
mp 24412 25154 4252
mp 24513 4252 25155
intro 25156
gen 25157
mp 24414 4252 25158
intro 25159
dne 25160
mp 24483 4252 25161
intro 25162
gen 25163
mp 24417 24456 25164
intro 25165
dne 25166
intro 25167
mp 783 4252 4252
intro 25169
intro 25170
mp 882 4252 25171
intro 25172
dne 25173
mp 783 25168 25174
intro 25175
mp 880 4252 4252
intro 25177
intro 25178
mp 882 4252 25179
intro 25180
dne 25181
mp 880 25176 25182
intro 25183
mp 883 4252 4252
intro 25185
intro 25186
mp 885 4252 25187
intro 25188
dne 25189
mp 883 25184 25190
intro 25191
mp 885 4252 23090
intro 25193
dne 25194
mp 265 25192 25195
intro 25196
mp 886 25197 4252
mp 24392 4252 25198
intro 25199
gen 25200
mp 888 4252 25201
intro 25202
dne 25203
mp 24366 4252 25204
intro 25205
gen 25206
mp 891 4252 25207
intro 25208
dne 25209
intro 25210
gen 25211
gen 25212
gen 25213
mp 935 24340 25214
intro 25215
* 412 628
s 25217
= 7 25218
imp 25219 89
all 25220
imp 25221 89
* 1 25218
+ 25223 5
= 794 25224
imp 25225 89
all 25226
imp 25227 89
imp 25228 89
imp 25222 25229
imp 25230 89
imp 25231 89
all 25232
imp 836 89
all 25234
imp 25235 89
= 1374 277
imp 25237 89
all 25238
imp 25239 89
imp 25240 89
imp 275 25241
imp 25242 89
imp 25243 89
all 25244
imp 25245 89
all 25246
spec 449 621 4252
spec 25247 285 25248
spec 25236 5 25249
= 184 25218
imp 25251 89
all 25252
imp 25253 89
+ 25223 17
= 794 25255
imp 25256 89
all 25257
imp 25258 89
imp 25259 89
imp 25254 25260
imp 25261 89
* 322 794
s 25263
= 7 25264
imp 25265 89
all 25266
imp 25267 89
* 1 25264
+ 25269 5
= 827 25270
imp 25271 89
all 25272
imp 25273 89
imp 25274 89
imp 25268 25275
imp 25276 89
* 322 621
s 25278
= 184 25279
imp 25280 89
all 25281
imp 25282 89
* 1 25279
+ 25284 17
= 628 25285
imp 25286 89
all 25287
imp 25288 89
imp 25289 89
imp 25283 25290
imp 25291 89
= 7 25279
imp 25293 89
all 25294
imp 25295 89
+ 25284 5
= 628 25297
imp 25298 89
all 25299
imp 25300 89
imp 25301 89
imp 25296 25302
imp 25303 89
imp 25304 119
imp 25292 25305
* 667 628
s 25307
= 184 25308
imp 25309 89
all 25310
imp 25311 89
* 1 25308
+ 25313 17
= 794 25314
imp 25315 89
all 25316
imp 25317 89
imp 25318 89
imp 25312 25319
imp 25320 89
= 7 25308
imp 25322 89
all 25323
imp 25324 89
+ 25313 5
= 794 25326
imp 25327 89
all 25328
imp 25329 89
imp 25330 89
imp 25325 25331
imp 25332 89
imp 25333 119
imp 25321 25334
all 25335
* 412 794
s 25337
= 184 25338
imp 25339 89
all 25340
imp 25341 89
* 1 25338
+ 25343 17
= 827 25344
imp 25345 89
all 25346
imp 25347 89
imp 25348 89
imp 25342 25349
imp 25350 89
= 7 25338
imp 25352 89
all 25353
imp 25354 89
+ 25343 5
= 827 25356
imp 25357 89
all 25358
imp 25359 89
imp 25360 89
imp 25355 25361
imp 25362 89
imp 25363 119
imp 25351 25364
all 25365
all 25366
= 1374 571
imp 25368 89
all 25369
imp 25370 89
imp 25371 89
imp 569 25372
imp 25373 89
= 1374 721
imp 25375 89
all 25376
imp 25377 89
imp 25378 89
imp 720 25379
imp 25380 89
imp 25381 119
imp 25374 25382
all 25383
all 25384
all 25385
spec 734 285 4252
spec 25386 142 25387
spec 25367 17 25388
spec 25336 1 25389
spec 25306 5 25390
= 769 142
imp 25392 89
all 25393
imp 25394 89
= 323 285
imp 25396 89
all 25397
imp 25398 89
imp 25277 25304
imp 25399 25400
imp 787 24745
all 25402
spec 25403 17 4252
spec 25401 1 25404
mp 25395 25405 4252
mp 25231 25406 4252
mp 22803 25391 25407
mp 22978 25408 4252
subst 25277 1 5 25409 4252
mp 25262 4252 25410
intro 25411
gen 25412
mp 25233 25250 25413
intro 25414
dne 25415
intro 25416
intro 25417
intro 25418
gen 25419
gen 25420
gen 25421
gen 25422
gen 25423
gen 25424
gen 25425
mp 861 25216 25426
intro 25427
imp 477 397
imp 361 25429
all 25430
+ 285 17
+ 25432 1
= 25433 5
imp 25434 89
all 25435
imp 25436 89
imp 25437 89
imp 25431 25438
imp 25439 89
imp 25440 89
imp 361 25441
imp 25442 89
imp 25443 89
all 25444
+ 11429 1
= 25446 5
imp 25447 89
all 25448
imp 25449 89
imp 25450 89
imp 400 25451
imp 25452 89
imp 25453 89
imp 361 25454
imp 25455 89
imp 25456 89
all 25457
imp 25458 89
spec 410 128 4252
spec 25459 5 25460
imp 836 284
imp 947 25462
all 25463
all 25464
imp 25465 89
imp 1348 25466
imp 25467 89
imp 25468 89
all 25469
imp 25470 89
imp 25471 89
all 25472
imp 25473 89
imp 803 754
imp 787 25475
all 25476
all 25477
imp 25478 89
all 25479
imp 19132 397
imp 361 25481
all 25482
imp 836 754
imp 947 25484
all 25485
all 25486
imp 25487 89
all 25488
imp 25489 89
imp 21769 25490
imp 25483 25491
imp 361 25492
imp 24744 754
imp 620 25494
all 25495
all 25496
imp 25497 89
all 25498
imp 25499 89
imp 19234 25500
imp 400 25501
imp 361 25502
all 25503
= 1799 630
imp 25505 89
all 25506
imp 25507 89
imp 25508 89
imp 627 25509
imp 25510 89
imp 25511 754
imp 620 25512
all 25513
all 25514
imp 25515 89
all 25516
imp 25517 89
imp 22849 25518
imp 400 25519
imp 361 25520
all 25521
all 25522
spec 767 142 4252
spec 25523 127 25524
spec 25504 17 25525
spec 25493 1 25526
mp 361 25527 4252
mp 25431 25528 4252
= 1367 25432
imp 25530 89
all 25531
imp 25532 89
= 1792 11429
imp 25534 89
all 25535
imp 25536 89
imp 25450 21769
imp 25537 25538
imp 123 19234
imp 19198 25540
all 25541
spec 140 142 4252
spec 25542 18346 25543
spec 25539 1 25544
= 18346 18346
spec 25531 5 4252
refl 18346
law 25548
mp 25546 25547 25549
intro 25550
mp 25533 25545 25551
mp 25437 25552 4252
mp 10876 25529 25553
imp 24744 284
imp 1273 25555
all 25556
all 25557
imp 25558 89
imp 3731 25559
imp 25560 89
imp 25561 89
all 25562
imp 25563 89
imp 25564 89
all 25565
imp 25566 89
* 667 127
s 25568
= 323 25569
imp 25570 89
all 25571
imp 25572 89
* 1 25569
+ 25574 142
= 5 25575
imp 25576 89
all 25577
imp 25578 89
imp 25579 89
imp 25573 25580
imp 25581 89
= 142 24398
imp 25583 89
all 25584
imp 25585 89
imp 25586 89
imp 24396 25587
imp 25588 89
= 127 24398
imp 25590 89
all 25591
imp 25592 89
imp 25593 89
imp 24396 25594
imp 25595 89
imp 25589 25596
imp 947 25597
all 25598
all 25599
imp 25600 89
imp 25582 25601
imp 25602 89
imp 25603 89
all 25604
imp 19132 525
imp 361 25606
all 25607
imp 21773 606
imp 361 25609
all 25610
* 893 142
s 25612
= 184 25613
imp 25614 89
all 25615
imp 25616 89
* 1 25613
+ 25618 17
= 5 25619
imp 25620 89
all 25621
imp 25622 89
imp 25623 89
imp 25617 25624
imp 25625 89
= 285 630
imp 25627 89
all 25628
imp 25629 89
imp 25630 89
imp 627 25631
imp 25632 89
imp 25633 644
imp 1273 25634
all 25635
all 25636
imp 25637 89
imp 25626 25638
imp 25639 89
imp 25640 89
all 25641
imp 25642 89
imp 393 25643
imp 25611 25644
imp 602 25645
imp 393 481
imp 361 25647
all 25648
= 5 22971
imp 25650 89
all 25651
imp 25652 89
imp 25653 89
imp 22970 25654
imp 25655 89
= 621 796
imp 25657 89
all 25658
imp 25659 89
imp 25660 89
imp 793 25661
imp 25662 89
= 127 796
imp 25664 89
all 25665
imp 25666 89
imp 25667 89
imp 793 25668
imp 25669 89
imp 25663 25670
imp 620 25671
all 25672
all 25673
imp 25674 89
imp 25656 25675
imp 25676 89
imp 25677 89
all 25678
imp 25679 89
imp 477 25680
imp 25649 25681
imp 473 25682
all 25683
spec 660 1 4252
spec 659 5 25685
spec 25684 127 25686
spec 25646 17 25687
mp 332 25688 4252
mp 25608 25689 4252
= 25446 17
imp 25691 89
all 25692
imp 25693 89
= 128 11429
imp 25695 89
all 25696
imp 25697 89
+ 628 142
= 143 25699
imp 25700 89
all 25701
imp 25702 89
+ 25699 1
= 25704 5
imp 25705 89
all 25706
imp 25707 89
imp 25708 739
imp 25703 25709
spec 10879 25432 10880
spec 25710 5 25711
+ 17 285
= 25713 25432
spec 25696 285 4252
spec 18004 285 18005
mp 25714 25715 25716
intro 25717
mp 25698 25712 25718
mp 25694 25719 4252
mp 132 25690 25720
imp 24767 284
imp 1512 25722
all 25723
all 25724
imp 25725 89
imp 3114 25726
imp 25727 89
imp 25728 89
all 25729
imp 25730 89
imp 25731 89
all 25732
imp 25733 89
spec 25732 1 4252
imp 836 25596
imp 947 25736
all 25737
all 25738
imp 25739 89
imp 25582 25740
imp 25741 89
spec 25562 17 4252
mp 25582 4252 4252
= 285 24672
imp 25745 89
all 25746
imp 25747 89
imp 25748 89
imp 24670 25749
imp 25750 89
= 142 24672
imp 25752 89
all 25753
imp 25754 89
imp 25755 89
imp 24670 25756
imp 25757 89
imp 25751 25758
imp 17014 25759
= 285 796
imp 25761 89
all 25762
imp 25763 89
imp 25764 89
imp 793 25765
imp 25766 89
imp 25663 25767
imp 1512 25768
all 25769
spec 25770 5 4252
spec 25760 1 25771
mp 947 25772 4252
* 412 827
s 25774
= 7 25775
imp 25776 89
all 25777
imp 25778 89
* 1 25775
+ 25780 5
= 1374 25781
imp 25782 89
all 25783
imp 25784 89
imp 25785 89
imp 25779 25786
imp 25787 89
imp 25788 25751
imp 17014 25789
imp 24767 25663
imp 1512 25791
all 25792
spec 25793 5 4252
spec 25790 1 25794
mp 947 25795 4252
mp 836 25796 4252
mp 25589 25773 25797
intro 25798
intro 25799
gen 25800
gen 25801
mp 25739 25744 25802
intro 25803
mp 25742 25743 25804
intro 25805
mp 25564 25735 25806
intro 25807
intro 25808
mp 25600 4252 4252
intro 25810
intro 25811
mp 25602 4252 25812
intro 25813
dne 25814
mp 25600 25809 25815
intro 25816
intro 25744
intro 25818
mp 25602 4252 25819
intro 25820
dne 25821
mp 25582 25817 25822
intro 25823
mp 25603 25824 4252
mp 25734 4252 25825
intro 25826
gen 25827
mp 25605 25721 25828
intro 25829
dne 25830
mp 25567 4252 25831
intro 25832
gen 25833
mp 25480 25554 25834
intro 25835
dne 25836
intro 25837
mp 25437 4252 4252
intro 25839
intro 25840
mp 25439 4252 25841
intro 25842
dne 25843
mp 25437 25838 25844
intro 25845
mp 25431 4252 4252
intro 25847
intro 25848
mp 25439 4252 25849
intro 25850
dne 25851
mp 25431 25846 25852
intro 25853
mp 25440 4252 4252
intro 25855
intro 25856
mp 25442 4252 25857
intro 25858
dne 25859
mp 25440 25854 25860
intro 25861
mp 361 4252 4252
intro 25863
intro 25864
mp 25442 4252 25865
intro 25866
dne 25867
mp 361 25862 25868
intro 25869
mp 25443 25870 4252
mp 25474 4252 25871
intro 25872
gen 25873
mp 25445 25461 25874
intro 25875
dne 25876
gen 25877
gen 25878
gen 25879
gen 25880
mp 820 25428 25881
intro 25882
imp 803 25596
imp 2132 25884
all 25885
all 25886
imp 25887 89
all 25888
imp 25889 89
imp 393 25890
all 25891
spec 25891 5 4252
mp 16229 25893 16255
intro 25894
= 184 322
imp 25896 89
all 25897
imp 25898 89
imp 25899 25884
all 25900
all 25901
imp 25902 89
all 25903
imp 25904 89
imp 532 25905
imp 25891 25906
all 25907
= 2 17
imp 25909 89
all 25910
imp 25911 89
imp 269 755
all 25913
all 25914
imp 25915 89
all 25916
imp 25917 89
imp 25912 25918
ind 25891
= 0 277
imp 25921 89
all 25922
imp 25923 89
imp 25924 89
imp 275 25925
imp 25926 89
imp 24405 25927
imp 269 25928
all 25929
all 25930
spec 25916 0 4252
= 184 17
imp 25933 89
all 25934
imp 25935 89
spec 196 5 4252
= 769 0
imp 25938 89
all 25939
imp 25940 89
imp 112 16364
imp 25941 25942
spec 22858 0 22859
spec 25943 5 25944
mp 269 25945 4252
spec 112 5 4252
mp 25912 25946 25947
mp 25936 25937 25948
intro 25949
dne 25950
intro 25951
intro 25952
gen 25953
gen 25954
mp 25931 25932 25955
intro 25956
intro 25957
mp 25919 25920 25958
mp 393 4252 4252
= 184 667
imp 25961 89
all 25962
imp 25963 89
imp 836 644
imp 25964 25965
all 25966
all 25967
imp 25968 89
all 25969
imp 25970 89
imp 24679 89
all 25972
imp 803 89
all 25974
imp 25975 89
= 827 277
imp 25977 89
all 25978
imp 25979 89
imp 25980 89
imp 275 25981
imp 25982 89
imp 25983 89
all 25984
imp 25985 89
all 25986
spec 449 285 4252
spec 25987 142 25988
spec 25976 5 25989
imp 24744 25670
imp 897 25991
all 25992
all 25993
imp 25994 89
all 25995
imp 25996 89
* 322 285
s 25998
= 184 25999
imp 26000 89
all 26001
imp 26002 89
* 1 25999
+ 26004 17
= 5 26005
imp 26006 89
all 26007
imp 26008 89
imp 26009 89
imp 26003 26010
imp 26011 89
imp 25767 25670
imp 787 26013
all 26014
all 26015
imp 26016 89
imp 26012 26017
imp 26018 89
imp 26019 89
all 26020
imp 19132 2183
imp 361 26022
all 26023
* 667 621
s 26025
= 184 26026
imp 26027 89
all 26028
imp 26029 89
* 1 26026
+ 26031 17
= 5 26032
imp 26033 89
all 26034
imp 26035 89
imp 26036 89
imp 26030 26037
imp 26038 89
= 621 829
imp 26040 89
all 26041
imp 26042 89
imp 26043 89
imp 826 26044
imp 26045 89
= 127 829
imp 26047 89
all 26048
imp 26049 89
imp 26050 89
imp 826 26051
imp 26052 89
imp 26046 26053
imp 947 26054
all 26055
all 26056
imp 26057 89
imp 26039 26058
imp 26059 89
imp 26060 89
all 26061
imp 26062 89
imp 19132 26063
imp 26024 26064
imp 2905 26065
imp 393 2561
imp 361 26067
all 26068
= 5 25255
imp 26070 89
all 26071
imp 26072 89
imp 26073 89
imp 25254 26074
imp 26075 89
= 628 24737
imp 26077 89
all 26078
imp 26079 89
imp 26080 89
imp 24735 26081
imp 26082 89
= 127 24737
imp 26084 89
all 26085
imp 26086 89
imp 26087 89
imp 24735 26088
imp 26089 89
imp 26083 26090
imp 620 26091
all 26092
all 26093
imp 26094 89
imp 26076 26095
imp 26096 89
imp 26097 89
all 26098
imp 26099 89
imp 21773 26100
imp 26069 26101
imp 4947 26102
all 26103
= 794 630
imp 26105 89
all 26106
imp 26107 89
imp 26108 89
imp 627 26109
imp 26110 89
imp 26111 644
imp 620 26112
all 26113
all 26114
imp 26115 89
imp 616 26116
imp 26117 89
imp 26118 89
all 26119
imp 26120 89
imp 393 26121
imp 609 26122
imp 602 26123
all 26124
all 26125
spec 660 5 4252
spec 26126 127 26127
spec 26104 17 26128
spec 26066 1 26129
mp 473 26130 4252
= 8 628
imp 26132 89
all 26133
imp 26134 89
imp 26135 2183
imp 361 26136
spec 26137 1 4252
mp 361 26138 4252
= 143 621
imp 26140 89
all 26141
imp 26142 89
imp 10876 123
imp 16335 26144
spec 140 1 4252
spec 139 127 26146
spec 26145 285 26147
mp 477 26148 4252
mp 26143 26149 4252
mp 21773 26139 26150
intro 26151
intro 26152
gen 26153
mp 484 26131 26154
= 2293 142
imp 26156 89
all 26157
imp 26158 89
imp 22849 123
imp 24884 26160
spec 139 621 26146
spec 26161 127 26162
* 322 628
s 26164
= 7 26165
imp 26166 89
all 26167
imp 26168 89
* 1 26165
+ 26170 5
= 794 26171
imp 26172 89
all 26173
imp 26174 89
imp 26175 89
imp 26169 26176
imp 26177 89
= 8 794
imp 26179 89
all 26180
imp 26181 89
imp 26178 26182
= 8 827
imp 26184 89
all 26185
imp 26186 89
imp 836 26187
all 26188
= 8 1374
imp 26190 89
all 26191
imp 26192 89
imp 25243 26193
all 26194
all 26195
spec 665 621 4252
spec 26196 285 26197
spec 26189 17 26198
spec 26183 1 26199
mp 24679 26200 4252
mp 26135 26163 26201
mp 26159 26202 4252
mp 477 26155 26203
imp 24767 26053
imp 20847 26205
all 26206
all 26207
imp 26208 89
all 26209
imp 26210 89
spec 26209 1 4252
= 5 285
imp 26213 89
= 769 628
imp 26215 89
all 26216
imp 26217 89
= 621 25356
imp 26219 89
all 26220
imp 26221 89
imp 26222 89
imp 25355 26223
imp 26224 89
= 142 25356
imp 26226 89
all 26227
imp 26228 89
imp 26229 89
imp 25355 26230
imp 26231 89
imp 26225 26232
imp 26218 26233
= 285 24737
imp 26235 89
all 26236
imp 26237 89
imp 26238 89
imp 24735 26239
imp 26240 89
imp 26083 26241
imp 1273 26242
all 26243
spec 26244 5 4252
spec 26234 1 26245
mp 787 26246 4252
* 412 1374
s 26248
= 7 26249
imp 26250 89
all 26251
imp 26252 89
* 1 26249
+ 26254 5
= 1799 26255
imp 26256 89
all 26257
imp 26258 89
imp 26259 89
imp 26253 26260
imp 26261 89
imp 26262 26225
imp 26218 26263
imp 24791 26083
imp 1273 26265
all 26266
spec 26267 5 4252
spec 26264 1 26268
mp 787 26269 4252
mp 24744 26270 4252
mp 25767 26247 26271
intro 26272
spec 24886 285 24887
spec 24323 285 24324
mp 897 26275 4252
mp 16340 26274 26276
mp 26214 26277 4252
mp 787 26273 26278
mp 25670 4252 26279
intro 26280
* 6 794
s 26282
= 184 26283
imp 26284 89
all 26285
imp 26286 89
* 1 26283
+ 26288 17
= 142 26289
imp 26290 89
all 26291
imp 26292 89
imp 26293 89
imp 26287 26294
imp 26295 89
subst 1037 5 285 4252 6839
* 893 827
s 26298
= 7 26299
imp 26300 89
all 26301
imp 26302 89
* 1 26299
+ 26304 5
= 1374 26305
imp 26306 89
all 26307
imp 26308 89
imp 26309 89
imp 26303 26310
imp 26311 89
* 1516 794
s 26313
= 7 26314
imp 26315 89
all 26316
imp 26317 89
* 1 26314
+ 26319 5
= 142 26320
imp 26321 89
all 26322
imp 26323 89
imp 26324 89
imp 26318 26325
imp 26326 89
= 323 26299
imp 26328 89
all 26329
imp 26330 89
+ 26304 142
= 1374 26332
imp 26333 89
all 26334
imp 26335 89
imp 26336 89
imp 26331 26337
imp 26338 89
* 1516 1374
s 26340
= 3719 26341
imp 26342 89
all 26343
imp 26344 89
* 1 26341
+ 26346 285
= 1799 26347
imp 26348 89
all 26349
imp 26350 89
imp 26351 89
imp 26345 26352
imp 26353 89
= 7 26341
imp 26355 89
all 26356
imp 26357 89
+ 26346 5
= 1799 26359
imp 26360 89
all 26361
imp 26362 89
imp 26363 89
imp 26358 26364
imp 26365 89
imp 26366 4538
imp 26354 26367
* 2874 1799
s 26369
= 184 26370
imp 26371 89
all 26372
imp 26373 89
* 1 26370
+ 26375 17
= 2299 26376
imp 26377 89
all 26378
imp 26379 89
imp 26380 89
imp 26374 26381
imp 26382 89
= 7 26370
imp 26384 89
all 26385
imp 26386 89
+ 26375 5
= 2299 26388
imp 26389 89
all 26390
imp 26391 89
imp 26392 89
imp 26387 26393
imp 26394 89
imp 26395 119
imp 26383 26396
all 26397
* 412 2299
s 26399
= 184 26400
imp 26401 89
all 26402
imp 26403 89
* 1 26400
+ 26405 17
= 2655 26406
imp 26407 89
all 26408
imp 26409 89
imp 26410 89
imp 26404 26411
imp 26412 89
= 7 26400
imp 26414 89
all 26415
imp 26416 89
+ 26405 5
= 2655 26418
imp 26419 89
all 26420
imp 26421 89
imp 26422 89
imp 26417 26423
imp 26424 89
imp 26425 119
imp 26413 26426
all 26427
all 26428
= 2728 571
imp 26430 89
all 26431
imp 26432 89
imp 26433 89
imp 569 26434
imp 26435 89
= 2728 721
imp 26437 89
all 26438
imp 26439 89
imp 26440 89
imp 720 26441
imp 26442 89
imp 26443 119
imp 26436 26444
all 26445
all 26446
all 26447
spec 734 827 4252
spec 26448 794 26449
spec 26429 285 26450
spec 26398 127 26451
spec 26368 1 26452
mp 26339 26453 4252
mp 26312 26454 4252
subst 26327 127 1 26455 4252
intro 26456
* 6 1374
s 26458
= 184 26459
imp 26460 89
all 26461
imp 26462 89
* 1 26459
+ 26464 17
= 1799 26465
imp 26466 89
all 26467
imp 26468 89
imp 26469 89
imp 26463 26470
imp 26471 89
refl 285
law 26473
subst 2562 285 5 26297 26474
subst 26472 5 285 26475 4252
mp 26312 26457 26476
subst 26296 285 5 26297 26477
mp 25670 4252 26478
intro 26479
mp 26214 26281 26480
intro 26481
dne 26482
intro 26483
intro 26484
gen 26485
gen 26486
mp 25994 26212 26487
intro 26488
intro 26489
mp 26016 4252 4252
intro 26491
intro 26492
mp 26018 4252 26493
intro 26494
dne 26495
mp 26016 26490 26496
intro 26497
mp 26012 4252 4252
intro 26499
intro 26500
mp 26018 4252 26501
intro 26502
dne 26503
mp 26012 26498 26504
intro 26505
mp 26019 26506 4252
mp 26211 4252 26507
intro 26508
gen 26509
mp 26021 26204 26510
intro 26511
dne 26512
mp 25997 4252 26513
intro 26514
gen 26515
mp 25973 25990 26516
intro 26517
dne 26518
mp 25971 4252 26519
intro 26520
gen 26521
mp 25889 25960 26522
intro 26523
dne 26524
intro 26525
= 25 183
imp 26527 89
all 26528
imp 26529 89
imp 201 123
imp 26530 26531
spec 139 208 26146
spec 26532 17 26533
spec 117 1 4252
mp 117 26534 26535
mp 532 26536 4252
mp 393 26526 26537
intro 26538
intro 26539
gen 26540
mp 25908 25959 26541
mp 25892 25895 26542
intro 26543
intro 26544
intro 26545
gen 26546
gen 26547
gen 26548
gen 26549
mp 768 25883 26550
intro 26551
+ 579 5
= 26553 285
imp 26554 89
all 26555
imp 26556 89
imp 26557 89
imp 720 26558
imp 26559 89
+ 579 17
= 26561 285
imp 26562 89
all 26563
imp 26564 89
imp 26565 89
imp 569 26566
imp 26567 89
= 769 25999
imp 26569 89
all 26570
imp 26571 89
* 25999 1
+ 26573 127
= 26574 621
imp 26575 89
all 26576
imp 26577 89
imp 26578 89
imp 26572 26579
imp 26580 89
= 7 25999
imp 26582 89
all 26583
imp 26584 89
+ 26573 5
= 26586 621
imp 26587 89
all 26588
imp 26589 89
imp 26590 89
imp 26585 26591
imp 26592 89
imp 26593 1468
imp 26581 26594
* 26026 1
+ 26596 17
= 26597 628
imp 26598 89
all 26599
imp 26600 89
imp 26601 89
imp 26030 26602
imp 26603 89
= 7 26026
imp 26605 89
all 26606
imp 26607 89
+ 26596 5
= 26609 628
imp 26610 89
all 26611
imp 26612 89
imp 26613 89
imp 26608 26614
imp 26615 89
imp 26616 119
imp 26604 26617
all 26618
= 691 794
imp 26620 89
all 26621
imp 26622 89
imp 26623 89
imp 690 26624
imp 26625 89
= 418 794
imp 26627 89
all 26628
imp 26629 89
imp 26630 89
imp 416 26631
imp 26632 89
imp 26633 119
imp 26626 26634
all 26635
all 26636
spec 710 142 4252
spec 26637 270 26638
spec 26619 5 26639
spec 26595 1 26640
+ 26004 5
= 621 26642
imp 26643 89
all 26644
imp 26645 89
imp 26646 89
imp 26585 26647
imp 26648 89
imp 26649 26593
* 623 1
+ 26651 5
= 26652 628
imp 26653 89
all 26654
imp 26655 89
imp 26656 89
imp 627 26657
imp 26658 89
imp 637 26659
all 26660
= 794 277
imp 26662 89
all 26663
imp 26664 89
imp 26665 89
imp 275 26666
imp 26667 89
= 432 794
imp 26669 89
all 26670
imp 26671 89
imp 26672 89
imp 275 26673
imp 26674 89
imp 26668 26675
all 26676
all 26677
spec 715 142 4252
spec 26678 127 26679
spec 26661 17 26680
spec 26650 5 26681
mp 578 26682 4252
mp 26568 26641 26683
spec 26650 1 26681
mp 728 26685 4252
mp 26560 26684 26686
intro 26687
intro 26688
gen 26689
gen 26690
gen 26691
gen 26692
gen 26693
mp 735 26552 26694
intro 26695
mp 275 4252 4252
intro 26697
intro 26698
mp 283 4252 26699
intro 26700
dne 26701
mp 275 4252 26702
mp 281 4252 4252
intro 26704
intro 26705
mp 283 4252 26706
intro 26707
dne 26708
spec 26563 1 4252
* 537 5
+ 26711 17
= 26712 1
subst 3455 142 277 4252 21899
= 26712 42
= 579 570
spec 66 271 4252
spec 26716 1 26717
refl 432
law 26719
subst 26715 431 276 26718 26720
subst 26713 277 142 26714 26721
mp 433 26710 26722
intro 26723
mp 26565 4252 26724
intro 26725
gen 26726
mp 280 26709 26727
intro 26728
dne 26729
mp 436 26703 26730
intro 26731
intro 26732
gen 26733
gen 26734
gen 26735
gen 26736
mp 716 26696 26737
intro 26738
imp 677 89
all 26740
+ 672 17
= 673 26742
= 17603 18003
imp 26744 21637
spec 21892 17 21893
spec 26745 672 26746
+ 22661 142
= 26748 1
* 667 1
+ 26750 127
+ 22661 127
= 26751 26752
= 769 667
imp 26754 89
all 26755
imp 26756 89
= 323 893
imp 26758 89
all 26759
imp 26760 89
+ 967 127
= 26762 621
+ 26750 142
= 26764 621
imp 26765 219
imp 26763 26766
imp 26761 26767
= 3719 1516
imp 26769 89
all 26770
imp 26771 89
+ 1277 142
= 26773 628
* 893 1
+ 26775 285
= 26776 628
imp 26777 219
imp 26774 26778
imp 26772 26779
all 26780
= 3102 2874
imp 26782 89
all 26783
imp 26784 89
+ 1517 285
= 26786 794
* 1516 1
+ 26788 17
= 26789 794
imp 26790 219
imp 26787 26791
imp 26785 26792
all 26793
all 26794
= 323 3193
imp 26796 89
all 26797
imp 26798 89
+ 2875 127
= 26800 827
* 2874 1
+ 26802 17
= 26803 827
imp 26804 219
imp 26801 26805
imp 26799 26806
all 26807
all 26808
all 26809
all 21823
spec 685 285 4252
spec 26811 142 26812
spec 26810 17 26813
spec 26795 127 26814
spec 26781 1 26815
spec 26768 5 26816
mp 26757 26817 4252
mp 677 26818 4252
mp 674 26819 4252
mp 123 10784 26820
= 3719 893
imp 26822 89
all 26823
imp 26824 89
= 26748 621
= 26751 621
imp 26827 393
imp 26826 26828
imp 26825 26829
= 3102 1516
imp 26831 89
all 26832
imp 26833 89
+ 1277 285
= 26835 628
+ 26775 142
= 26837 628
imp 26838 219
imp 26836 26839
imp 26834 26840
all 26841
= 2873 2874
imp 26843 89
all 26844
imp 26845 89
+ 1517 621
= 26847 794
imp 26848 26791
imp 26846 26849
all 26850
all 26851
spec 26810 127 26813
spec 26852 17 26853
spec 26842 5 26854
spec 26830 1 26855
mp 671 26856 4252
mp 674 26857 4252
mp 677 26858 4252
mp 219 26821 26859
subst 1037 5 1 26860 6839
subst 3183 1 5 26861 7605
refl 26742
law 26863
subst 26753 5 1 26862 26864
= 1 26762
refl 676
law 26867
subst 26866 676 285 4252 26868
subst 5203 676 26742 26865 26869
subst 26749 285 26742 26870 4252
mp 26743 26747 26871
mp 21630 4252 26872
intro 26873
gen 26874
mp 26741 4252 26875
intro 26876
dne 26877
mp 37 4252 26878
intro 26879
gen 26880
mp 694 4252 26881
intro 26882
dne 26883
intro 26884
mp 702 4252 4252
intro 26886
intro 26887
mp 704 4252 26888
intro 26889
dne 26890
mp 702 26885 26891
intro 26892
mp 416 4252 4252
intro 26894
intro 26895
mp 704 4252 26896
intro 26897
dne 26898
mp 416 26893 26899
intro 26900
mp 705 26901 4252
intro 26902
mp 695 4252 4252
intro 26904
intro 26905
mp 697 4252 26906
intro 26907
dne 26908
mp 695 26903 26909
intro 26910
intro 23381
intro 26912
mp 697 4252 26913
intro 26914
dne 26915
mp 690 26911 26916
intro 26917
mp 698 26918 4252
intro 26919
intro 26920
gen 26921
gen 26922
gen 26923
gen 26924
mp 711 26739 26925
intro 26926
s 26748
+ 26928 1
= 26929 26748
imp 26930 89
all 26931
imp 26932 89
spec 196 673 4252
+ 26762 1
= 26935 26748
imp 26936 89
all 26937
imp 26938 89
= 26929 26762
imp 26940 89
all 26941
imp 26942 89
+ 23016 285
s 26944
+ 26945 1
* 893 17
+ 26947 142
= 26946 26948
imp 26949 89
all 26950
imp 26951 89
+ 26948 1
= 26953 5
imp 26954 89
all 26955
imp 26956 89
= 26946 5
imp 26958 89
all 26959
imp 26960 89
imp 26957 26961
imp 26952 26962
* 1516 142
+ 26964 621
s 26965
+ 26966 1
= 26967 17
imp 26968 89
all 26969
imp 26970 89
= 26967 5
imp 26972 89
all 26973
imp 26974 89
imp 123 26975
imp 26971 26976
all 26977
s 673
spec 140 26979 4252
spec 26978 676 26980
spec 26963 673 26981
+ 22661 667
+ 26983 1
= 26984 26762
imp 26985 89
all 26986
imp 26987 89
= 26929 26983
imp 26989 89
all 26990
imp 26991 89
+ 23016 893
= 26946 26993
imp 26994 89
all 26995
imp 26996 89
+ 26993 1
= 26998 5
imp 26999 89
all 27000
imp 27001 89
imp 27002 26961
imp 26997 27003
+ 672 322
spec 26978 27005 26980
spec 27004 676 27006
+ 22661 322
+ 27008 1
= 27009 26983
imp 27010 89
all 27011
imp 27012 89
= 26929 27008
imp 27014 89
all 27015
imp 27016 89
+ 23016 667
= 26946 27018
imp 27019 89
all 27020
imp 27021 89
+ 27018 1
= 27023 5
imp 27024 89
all 27025
imp 27026 89
imp 27027 26961
imp 27022 27028
+ 672 412
spec 26978 27030 26980
spec 27029 27005 27031
= 26979 27030
= 26928 1
imp 27034 26961
spec 125 26979 4252
spec 27035 27030 27036
= 1 27008
addS 672 127
law 27039
refl 27030
law 27041
subst 27038 27030 26979 27040 27042
mp 27033 27037 27043
mp 27017 27032 27044
+ 22661 1
= 27046 22661
imp 27047 89
all 27048
imp 27049 89
+ 23016 1
= 27051 23016
imp 27052 89
all 27053
imp 27054 89
+ 23016 5
= 27023 27056
imp 27057 89
all 27058
imp 27059 89
imp 21955 27060
imp 27055 27061
+ 26964 1
= 27063 26964
imp 27064 89
all 27065
imp 27066 89
+ 26964 17
+ 27068 1
+ 26964 5
= 27069 27070
imp 27071 89
all 27072
imp 27073 89
imp 123 27074
imp 27067 27075
all 27076
+ 25057 1
= 27078 127
imp 27079 89
all 27080
imp 27081 89
+ 25057 17
+ 27083 1
= 27084 150
imp 27085 89
all 27086
imp 27087 89
imp 123 27088
imp 27082 27089
all 27090
all 27091
spec 159 672 4252
spec 27092 672 27093
spec 27077 412 27094
spec 27062 322 27095
spec 107 672 4252
mp 27050 27096 27097
mp 671 27098 4252
mp 27013 27045 27099
mp 26992 27007 27100
+ 967 1
= 27102 26762
imp 27103 89
all 27104
imp 27105 89
= 26984 967
imp 27107 89
all 27108
imp 27109 89
= 26998 26947
imp 27111 89
all 27112
imp 27113 89
+ 26947 1
= 27115 5
imp 27116 89
all 27117
imp 27118 89
imp 27119 27002
imp 27114 27120
+ 26964 1516
+ 27122 1
= 27123 17
imp 27124 89
all 27125
imp 27126 89
= 27123 5
imp 27128 89
all 27129
imp 27130 89
imp 123 27131
imp 27127 27132
all 27133
spec 140 27005 4252
spec 27134 675 27135
spec 27121 676 27136
* 667 183
+ 27138 1
= 27139 967
imp 27140 89
all 27141
imp 27142 89
= 26984 27138
imp 27144 89
all 27145
imp 27146 89
* 893 412
= 26998 27148
imp 27149 89
all 27150
imp 27151 89
+ 27148 1
= 27153 5
imp 27154 89
all 27155
imp 27156 89
imp 27157 27002
imp 27152 27158
* 322 6
spec 27134 27160 27135
spec 27159 675 27161
= 27005 27160
= 26983 1
imp 27164 27002
spec 125 27005 4252
spec 27165 27160 27166
= 1 27138
mulS 322 5
law 27169
refl 27160
law 27171
subst 27168 27160 27005 27170 27172
mp 27163 27167 27173
mp 27147 27162 27174
= 27153 1277
imp 27176 89
all 27177
imp 27178 89
imp 16364 27179
imp 23015 27180
= 2873 1516
imp 27182 89
all 27183
imp 27184 89
* 1516 17
+ 27186 1
= 27187 1517
imp 27188 89
all 27189
imp 27190 89
imp 123 27191
imp 27185 27192
all 27193
= 3759 127
imp 27195 89
all 27196
imp 27197 89
* 2874 17
+ 27199 1
= 27200 163
imp 27201 89
all 27202
imp 27203 89
imp 123 27204
imp 27198 27205
all 27206
all 27207
spec 172 322 4252
spec 27208 322 27209
spec 27194 6 27210
spec 27181 1 27211
mp 23011 27212 23049
mp 201 27213 4252
mp 27143 27175 27214
mp 27110 27137 27215
= 676 676
spec 27104 17 4252
mp 27217 27218 26868
intro 27219
mp 27106 27216 27220
mp 26988 27101 27221
mp 26943 26982 27222
= 676 673
= 26762 1
imp 27225 26957
spec 125 676 4252
spec 27226 673 27227
= 1 26748
refl 673
law 27230
subst 27229 673 285 4252 27231
subst 27225 285 673 27232 4252
mp 27224 27228 27233
mp 26939 27223 27234
mp 26933 26934 27235
intro 27236
imp 219 89
spec 351 1 4252
spec 350 5 27239
mp 27238 27240 4252
mp 201 27237 27241
intro 27242
dne 27243
intro 27244
intro 27245
intro 27246
gen 27247
gen 27248
gen 27249
gen 27250
gen 27251
gen 27252
mp 686 26927 27253
intro 27254
+ 5 276
= 27256 142
spec 16333 276 4252
* 5 537
+ 17 27259
= 27260 1
spec 16843 276 16844
subst 27261 277 142 26714 27262
mp 27257 27258 27263
intro 27264
mp 16335 4252 27265
intro 27266
gen 27267
mp 280 26709 27268
intro 27269
dne 27270
intro 27271
gen 27272
gen 27273
gen 27274
gen 27275
mp 666 27255 27276
intro 27277
s 21847
* 27279 1
* 25999 17
s 27281
= 27280 27282
imp 27283 89
all 27284
imp 27285 89
imp 1145 27286
all 27287
imp 27288 89
all 27289
imp 219 481
imp 361 27291
all 27292
* 6 621
s 27294
* 27295 1
* 24666 17
s 27297
= 27296 27298
imp 27299 89
all 27300
imp 27301 89
imp 532 27302
all 27303
imp 27304 89
all 27305
imp 27306 89
imp 27293 27307
imp 473 27308
spec 551 17 4252
spec 27309 5 27310
mp 602 27311 4252
mp 609 27312 4252
+ 26004 127
= 5 27314
imp 27315 89
all 27316
imp 27317 89
imp 27318 89
imp 26572 27319
imp 27320 89
imp 803 25670
imp 787 27322
all 27323
all 27324
imp 27325 89
imp 27321 27326
imp 27327 89
imp 27328 89
all 27329
imp 27330 89
s 26711
* 536 285
+ 27333 17
* 27332 27334
+ 285 27335
= 27336 571
imp 27337 89
all 27338
imp 27339 89
imp 27340 89
imp 569 27341
imp 27342 89
* 26026 127
s 27344
* 26025 628
+ 27346 142
* 27345 27347
+ 628 27348
= 27349 630
imp 27350 89
all 27351
imp 27352 89
imp 27353 89
imp 627 27354
imp 27355 89
imp 637 27356
imp 620 27357
all 27358
all 27359
imp 27360 89
imp 27343 27361
imp 27362 89
s 431
* 270 142
+ 27365 5
* 27364 27366
+ 142 27367
spec 27329 27368 4252
= 25 536
imp 27370 89
all 27371
imp 27372 89
imp 136 24322
spec 190 5 4252
spec 27374 270 27375
= 143 536
imp 27377 89
all 27378
imp 27379 89
imp 10876 136
imp 19322 27381
imp 123 739
imp 1729 27383
all 27384
spec 140 5 4252
spec 27385 127 27386
spec 27382 270 27387
mp 16249 27388 4252
+ 24570 1
= 27390 536
imp 27391 89
all 27392
imp 27393 89
= 143 24570
imp 27395 89
all 27396
imp 27397 89
* 51 285
= 1367 27399
imp 27400 89
all 27401
imp 27402 89
+ 27399 1
= 27404 5
imp 27405 89
all 27406
imp 27407 89
imp 27408 10876
imp 27403 27409
imp 123 21769
imp 19180 27411
all 27412
spec 140 127 4252
spec 27413 9980 27414
spec 27410 270 27415
= 127 9980
spec 18585 9980 18586
= 1 24570
refl 9980
law 27420
subst 27419 9980 127 7607 27421
mp 27417 27418 27422
mp 27398 27416 27423
= 143 142
imp 27425 89
all 27426
imp 27427 89
= 27404 672
imp 27429 89
all 27430
imp 27431 89
imp 10876 27432
imp 21727 27433
= 328 667
imp 27435 89
all 27436
imp 27437 89
+ 7151 1
= 27439 967
imp 27440 89
all 27441
imp 27442 89
imp 123 27443
imp 27438 27444
all 27445
= 27439 163
imp 27447 89
all 27448
imp 27449 89
imp 123 27450
imp 602 27451
all 27452
all 27453
spec 172 51 4252
spec 27454 183 27455
spec 27446 127 27456
spec 27434 127 27457
spec 356 17 4252
mp 21723 27458 27459
spec 107 127 4252
mp 27428 27460 27461
mp 27394 27424 27462
mp 27380 27389 27463
mp 27373 27376 27464
mp 569 4252 27465
* 1 27366
+ 27467 142
* 27468 271
+ 27469 5
= 27368 27470
spec 27338 27468 4252
s 579
* 27473 27334
+ 285 27474
* 1 27334
+ 27476 285
* 27477 537
+ 27478 17
= 27475 27479
s 26573
* 25998 621
+ 27482 5
* 27481 27483
+ 621 27484
* 1 27483
+ 27486 621
* 27487 25999
+ 27488 5
= 27485 27489
all 27490
s 26596
* 26025 17
+ 27493 5
* 27492 27494
+ 17 27495
* 1 27494
+ 27497 17
* 27498 26026
+ 27499 5
= 27496 27500
all 27501
all 27502
spec 564 270 4252
spec 27503 142 27504
spec 27491 5 27505
spec 27480 1 27506
mp 27471 27472 27507
intro 27508
mp 27340 27466 27509
intro 27510
mp 27343 4252 27511
= 26651 27348
imp 27513 89
all 27514
imp 27515 89
* 25218 1
= 27517 5
imp 27518 89
all 27519
imp 27520 89
+ 794 5
= 27522 25255
imp 27523 89
all 27524
imp 27525 89
imp 27526 89
imp 25254 27527
imp 27528 89
imp 27521 27529
imp 25262 27530
+ 27482 127
* 27282 27532
= 184 25264
imp 27534 89
all 27535
imp 27536 89
+ 25269 17
= 827 27538
imp 27539 89
all 27540
imp 27541 89
imp 27542 89
imp 27537 27543
imp 27544 89
* 25264 1
= 27546 5
imp 27547 89
all 27548
imp 27549 89
+ 827 5
= 27551 27538
imp 27552 89
all 27553
imp 27554 89
imp 27555 89
imp 27537 27556
imp 27557 89
imp 27550 27558
imp 27545 27559
all 27560
= 184 25775
imp 27562 89
all 27563
imp 27564 89
+ 25780 17
= 1374 27566
imp 27567 89
all 27568
imp 27569 89
imp 27570 89
imp 27565 27571
imp 27572 89
* 25775 1
= 27574 5
imp 27575 89
all 27576
imp 27577 89
+ 1374 5
= 27579 27566
imp 27580 89
all 27581
imp 27582 89
imp 27583 89
imp 27565 27584
imp 27585 89
imp 27578 27586
imp 27573 27587
all 27588
all 27589
= 1799 571
imp 27591 89
all 27592
imp 27593 89
imp 27594 89
imp 569 27595
imp 27596 89
+ 1799 5
= 27598 571
imp 27599 89
all 27600
imp 27601 89
imp 27602 89
imp 569 27603
imp 27604 89
imp 583 27605
imp 27597 27606
all 27607
all 27608
all 27609
spec 597 621 4252
spec 27610 285 27611
spec 27590 5 27612
spec 27561 1 27613
spec 27531 27533 27614
mp 637 27615 4252
= 26651 27345
imp 27617 89
all 27618
imp 27619 89
* 893 628
s 27621
* 27622 142
s 27623
= 27517 27624
imp 27625 89
all 27626
imp 27627 89
* 27624 5
= 27517 27629
imp 27630 89
all 27631
imp 27632 89
imp 27628 27633
= 27546 17
imp 27635 89
all 27636
imp 27637 89
= 27546 69
imp 27639 89
all 27640
imp 27641 89
imp 27638 27642
all 27643
spec 381 27279 4252
spec 27644 27282 27645
spec 27634 27532 27646
* 6 628
s 27648
* 27649 1
= 27650 27624
imp 27651 89
all 27652
imp 27653 89
imp 2909 27654
spec 27655 5 4252
mp 620 27656 4252
mp 27620 27647 27657
mp 27516 27616 27658
intro 27659
intro 27660
gen 27661
gen 27662
mp 27360 27512 27663
intro 27664
mp 27363 27369 27665
intro 27666
mp 27331 4252 27667
intro 27668
gen 27669
mp 27290 27313 27670
intro 27671
dne 27672
intro 27673
intro 27674
intro 27675
gen 27676
gen 27677
gen 27678
gen 27679
mp 661 27278 27680
intro 27681
mp 569 4252 4252
intro 27683
intro 27684
mp 577 4252 27685
intro 27686
dne 27687
mp 569 4252 27688
mp 575 4252 4252
intro 27690
intro 27691
mp 577 4252 27692
intro 27693
dne 27694
= 14498 27314
imp 27696 89
all 27697
imp 27698 89
= 26573 17
imp 27700 89
all 27701
+ 628 127
+ 26031 142
= 27703 27704
imp 27705 89
all 27706
imp 27707 89
* 8 25999
+ 27709 127
= 14498 27710
spec 27706 8 4252
* 18 26026
+ 27713 142
= 18003 27714
* 5 25999
+ 27716 127
refl 621
law 27718
subst 2286 621 27717 4252 27719
* 17 26026
+ 27721 142
+ 27722 1
= 27723 27714
* 26026 5
= 1 27725
refl 26573
law 27727
subst 27726 26573 17 4252 27728
subst 1260 17 26573 27729 10207
+ 27722 27725
= 27731 1
* 1 12306
+ 286 127
+ 12314 27734
+ 5 27735
+ 11160 27736
+ 27733 27737
+ 1 27738
= 1 27714
= 27714 1
+ 12314 286
+ 5 27742
+ 11160 27743
+ 27733 27744
+ 1 27745
+ 27746 127
* 5 12316
+ 12317 12363
+ 17 27749
+ 1173 27750
+ 27748 27751
+ 5 27752
+ 27753 142
= 27754 1
+ 27745 127
+ 1 27756
+ 27752 142
+ 5 27758
= 27759 8
= 27758 1
+ 27744 127
+ 27733 27762
+ 27751 142
+ 27748 27764
+ 27748 1
= 27765 27766
= 27764 1
+ 27743 127
+ 11160 27769
+ 27750 142
+ 1173 27771
+ 1173 1
= 27772 27773
= 27771 1
+ 27742 127
+ 5 27776
+ 27749 142
+ 17 27778
= 27779 25
+ 27749 1
+ 12363 1
+ 12317 27782
= 27781 27783
* 621 628
* 127 27785
+ 27786 5
+ 27787 1
+ 27786 8
= 27788 27789
all 27790
spec 23 12314 4252
spec 27791 286 27792
spec 27784 127 27793
refl 27777
law 27795
subst 27780 27776 27735 27794 27796
+ 27750 1
+ 17 27781
= 27798 27799
+ 127 8
= 174 27801
all 27802
spec 23 5 4252
spec 27803 27742 27804
spec 27800 127 27805
subst 27775 27777 27736 27797 27806
refl 27770
law 27808
subst 27774 27769 27736 27807 27809
+ 27751 1
+ 1173 27798
= 27811 27812
+ 17730 5
+ 27814 1
+ 17730 8
= 27815 27816
all 27817
spec 23 11160 4252
spec 27818 27743 27819
spec 27813 127 27820
subst 27768 27770 27737 27810 27821
refl 27763
law 27823
subst 27767 27762 27737 27822 27824
+ 27752 1
+ 27748 27811
= 27826 27827
* 17 27785
+ 27829 5
+ 27830 1
+ 27829 8
= 27831 27832
all 27833
spec 23 27733 4252
spec 27834 27744 27835
spec 27828 127 27836
subst 27761 27763 27738 27825 27837
refl 27757
law 27839
subst 27760 27756 27738 27838 27840
+ 27753 1
+ 5 27826
= 27842 27843
spec 23 1 4252
spec 22 27745 27845
spec 27844 127 27846
subst 27755 27757 27739 27841 27847
= 27714 17603
= 27713 1
+ 12306 285
+ 51 27851
* 13 27852
+ 12316 621
+ 51 27854
* 18418 27855
= 27856 1
+ 27733 11160
+ 1 27858
+ 27859 27743
+ 27748 1173
+ 5 27861
+ 27862 27750
= 27863 1
+ 27858 27743
+ 1 27865
+ 27861 27750
+ 5 27867
= 27868 8
+ 27861 1
+ 27748 27773
= 27870 27871
spec 27834 11160 27835
spec 27872 27743 27873
refl 27866
law 27875
subst 27869 27865 27745 27874 27876
+ 27862 1
+ 5 27870
= 27878 27879
spec 22 27858 27845
spec 27880 27743 27881
subst 27864 27866 27746 27877 27882
* 1 27852
* 5 27852
+ 27884 27885
* 5 27855
* 17 27855
+ 27887 27888
= 27889 1
+ 27859 27885
+ 27862 27888
= 27892 27878
= 27888 1
* 5 51
* 5 27851
+ 27895 27896
* 17 27854
+ 15738 27898
= 27899 1
+ 5 27896
+ 17 27898
= 27902 25
+ 12316 1
* 17 27904
+ 12317 70
= 27905 27906
* 127 8
+ 163 370
= 27908 27909
all 27910
spec 74 5 4252
spec 27911 12306 27912
spec 27907 285 27913
refl 27901
law 27915
subst 27903 27896 27742 27914 27916
+ 1 27898
= 27899 27918
refl 27897
law 27920
subst 27919 27895 5 20821 27921
subst 27900 27901 27743 27917 27922
* 17 328
+ 15738 70
= 27924 27925
spec 27911 51 27912
spec 27926 27851 27927
subst 27894 27897 27743 27923 27928
refl 27891
law 27930
subst 27893 27885 27743 27929 27931
+ 1 27888
= 27889 27933
= 27887 1
* 1 27851
+ 52 27936
* 5 27854
+ 27895 27938
= 27939 1
+ 1 27936
+ 5 27938
= 27942 8
* 5 27904
+ 27748 59
= 27944 27945
spec 74 1 4252
spec 73 12306 27947
spec 27946 285 27948
refl 27941
law 27950
subst 27943 27936 27858 27949 27951
+ 1 27938
= 27939 27953
refl 27937
law 27955
subst 27954 52 1 10737 27956
subst 27940 27941 27859 27952 27957
* 5 328
+ 27895 59
= 27959 27960
spec 73 51 27947
spec 27961 27851 27962
subst 27935 27937 27859 27958 27963
refl 27886
law 27965
subst 27934 27884 27859 27964 27966
subst 27890 27891 27860 27932 27967
* 18418 1
+ 59 70
= 27969 27970
spec 80 1 4252
spec 79 5 27972
spec 27971 27852 27973
subst 27857 27886 27860 27968 27974
subst 27857 27860 27746 27883 27975
* 13 25999
* 18418 26026
= 27978 27969
= 26026 1
+ 27851 51
+ 27854 51
= 27982 1
+ 51 285
+ 12306 27984
+ 12316 328
+ 51 27904
= 27986 27987
+ 27785 8
+ 27785 1
+ 5 27990
= 27989 27991
all 27992
spec 34 12306 4252
spec 27993 51 27994
spec 27988 285 27995
+ 12306 21117
+ 621 51
+ 12316 27998
= 27999 27904
spec 18074 51 18075
refl 27997
law 28002
subst 28000 21117 27984 28001 28003
+ 27854 1
+ 12316 1792
= 28005 28006
+ 27785 5
+ 28008 1
= 28009 27989
all 28010
spec 23 12306 4252
spec 28011 285 28012
spec 28007 51 28013
subst 27983 27997 27985 28004 28014
subst 27983 27985 27852 27996 28015
s 27851
= 1 27982
+ 27851 0
s 28019
+ 27854 0
s 28021
= 28022 208
add0 27851
law 28024
refl 28020
law 28026
subst 28023 28019 27851 28025 28027
addS 27851 0
law 28029
subst 27983 28020 28017 28028 28030
refl 27981
law 28032
subst 28018 27981 28017 28031 28033
= 26026 208
= 26025 1
* 21103 285
* 27984 621
= 28038 1
+ 285 12306
spec 18074 12306 18075
+ 27399 12306
* 51 621
+ 28043 12316
+ 1 12316
= 28044 28045
spec 56 285 4252
refl 28042
law 28048
subst 28046 27399 285 28047 28049
* 27984 1
+ 55 1417
= 28051 28052
+ 51 5
* 28054 1
+ 55 59
= 28055 28056
all 28057
spec 80 51 4252
spec 28058 142 28059
spec 28053 285 28060
subst 28039 28042 28040 28050 28061
subst 28039 28040 27851 28041 28062
= 26025 12355
= 667 1
= 1 21117
= 21117 1
+ 142 0
s 28068
= 20749 208
add0 142
law 28071
refl 28069
law 28073
subst 28070 28068 142 28072 28074
addS 142 0
law 28076
subst 28067 28069 322 28075 28077
refl 21115
law 28079
subst 28066 21115 322 28078 28080
subst 28065 21115 21103 21120 28081
refl 25998
law 28083
subst 28064 322 21103 28082 28084
subst 28036 28037 27851 28063 28085
refl 25999
law 28087
subst 28035 25998 27851 28086 28088
subst 27980 28017 27981 28034 28089
subst 27980 27981 27852 28016 28090
refl 27977
law 28092
subst 27979 25999 27852 28091 28093
= 27713 26031
refl 27709
law 28096
subst 28095 8 13 18444 28097
subst 27850 27977 27853 28094 28098
subst 27850 27853 27746 27976 28099
refl 27710
law 28101
subst 27849 27709 27746 28100 28102
subst 27741 27747 27739 27848 28103
subst 27740 27710 27739 28104 28102
+ 27736 27859
+ 12363 142
+ 12317 28107
+ 17 28108
+ 28109 27862
= 28110 1
+ 11160 27735
+ 27733 28112
+ 1 28113
+ 5 28114
+ 1173 28108
+ 27748 28116
+ 5 28117
+ 17 28118
= 28119 1
+ 5 28113
+ 1 28121
+ 17 28117
+ 5 28123
= 28124 8
= 28123 1
+ 5 28112
+ 27733 28127
+ 17 28116
+ 27748 28129
= 28130 27766
+ 17 27773
+ 1173 25
= 28132 28133
+ 5 128
= 27801 28135
all 28136
spec 34 5 4252
spec 28137 11160 28138
spec 28134 27735 28139
refl 28128
law 28141
subst 28131 28127 27737 28140 28142
+ 17 27766
+ 27748 25
= 28144 28145
spec 28137 27733 28138
spec 28146 28112 28147
subst 28126 28128 27738 28143 28148
refl 28122
law 28150
subst 28125 28121 27738 28149 28151
spec 28137 1 28138
spec 32 28113 28153
subst 28120 28122 27739 28152 28154
+ 27735 27859
+ 5 28156
+ 28108 27862
+ 17 28158
= 28159 25
= 28158 1
+ 11160 27734
+ 27733 28162
+ 1 28163
+ 12314 28164
+ 1173 28107
+ 27748 28166
+ 5 28167
+ 12317 28168
= 28169 1
+ 12314 28163
+ 1 28171
+ 12317 28167
+ 5 28173
= 28174 8
= 28173 1
+ 12314 28162
+ 27733 28177
+ 12317 28166
+ 27748 28179
= 28180 27766
+ 12317 27773
+ 12317 1
+ 1173 28183
= 28182 28184
+ 27786 1
+ 5 28186
= 27789 28187
all 28188
spec 34 12314 4252
spec 28189 11160 28190
spec 28185 27734 28191
refl 28178
law 28193
subst 28181 28177 28112 28192 28194
+ 12317 27766
+ 27748 28183
= 28196 28197
spec 28189 27733 28190
spec 28198 28162 28199
subst 28176 28178 28113 28195 28200
refl 28172
law 28202
subst 28175 28171 28113 28201 28203
+ 12317 8
+ 5 28183
= 28205 28206
spec 28189 1 28190
spec 28207 28163 28208
subst 28170 28172 28114 28204 28209
+ 27734 27859
+ 12314 28211
+ 28107 27862
+ 12317 28213
= 28214 28183
= 28213 1
+ 11160 127
+ 27733 28217
+ 1 28218
+ 286 28219
+ 1173 142
+ 27748 28221
+ 5 28222
+ 12363 28223
= 28224 1
+ 286 28218
+ 1 28226
+ 12363 28222
+ 5 28228
= 28229 8
= 28228 1
+ 286 28217
+ 27733 28232
+ 12363 28221
+ 27748 28234
= 28235 27766
+ 12363 27773
+ 1173 27782
= 28237 28238
+ 4276 8
+ 4276 1
+ 5 28241
= 28240 28242
all 28243
spec 34 286 4252
spec 28244 11160 28245
spec 28239 127 28246
refl 28233
law 28248
subst 28236 28232 28162 28247 28249
+ 12363 27766
+ 27748 27782
= 28251 28252
spec 28244 27733 28245
spec 28253 28217 28254
subst 28231 28233 28163 28250 28255
refl 28227
law 28257
subst 28230 28226 28163 28256 28258
+ 12363 8
+ 5 27782
= 28260 28261
spec 28244 1 28245
spec 28262 28218 28263
subst 28225 28227 28164 28259 28264
+ 127 27859
+ 286 28266
+ 142 27862
+ 12363 28268
= 28269 27782
= 28268 1
+ 127 27858
+ 1 28272
+ 142 27861
+ 5 28274
= 28275 8
= 28274 1
+ 127 11160
+ 27733 28278
+ 142 1173
+ 27748 28280
= 28281 27766
spec 17604 11160 17605
refl 28279
law 28284
subst 28282 28278 28217 28283 28285
+ 142 27766
+ 27748 143
= 28287 28288
+ 285 8
+ 5 1367
= 28290 28291
all 28292
spec 34 127 4252
spec 28293 27733 28294
spec 28289 11160 28295
subst 28277 28279 28218 28286 28296
refl 28273
law 28298
subst 28276 28272 28218 28297 28299
spec 28293 1 28294
spec 21110 27858 28301
subst 28271 28273 28219 28300 28302
refl 28267
law 28304
subst 28270 28266 28219 28303 28305
+ 28107 1
+ 12363 143
= 28307 28308
+ 4276 5
+ 28310 1
= 28311 28240
all 28312
spec 23 286 4252
spec 28313 127 28314
spec 28309 27859 28315
subst 28216 28267 28220 28306 28316
subst 28216 28220 28164 28265 28317
refl 28212
law 28319
subst 28215 28211 28164 28318 28320
+ 28108 1
+ 12317 28307
= 28322 28323
spec 27791 27734 27792
spec 28324 27859 28325
subst 28161 28212 28165 28321 28326
subst 28161 28165 28114 28210 28327
refl 28157
law 28329
subst 28160 28156 28114 28328 28330
+ 28109 1
+ 17 28322
= 28332 28333
spec 27803 27735 27804
spec 28334 27859 28335
subst 28111 28157 28115 28331 28336
subst 28111 28115 27739 28155 28337
+ 27736 26573
+ 28109 27725
= 28340 28332
= 27725 1
* 27852 1
* 27855 5
= 28344 1
* 27851 1
+ 55 28346
* 27854 5
+ 251 28348
= 28349 1
+ 1 28346
+ 5 28348
= 28352 8
= 28348 1
+ 20345 1417
* 12316 5
+ 28356 7742
= 28357 1
+ 27733 1417
+ 27748 7742
= 28360 27766
spec 12356 1 12357
refl 28359
law 28363
subst 28361 1417 11160 28362 28364
= 28357 18734
= 28356 1
* 142 11160
* 285 1173
= 28369 1
* 7264 285
* 286 1
* 5 1417
= 28372 28373
spec 85 142 15223
spec 28374 285 28375
* 1006 285
* 2012 621
= 28378 12355
spec 11161 1 11162
refl 28377
law 28381
subst 28379 1006 7264 28380 28382
= 1 28378
spec 12448 1 12449
spec 15272 285 28385
subst 28384 28377 28368 28386 28382
subst 28370 28377 28371 28383 28387
subst 28370 28371 27733 28376 28388
* 285 7742
= 28390 1417
refl 20346
law 28392
subst 28391 1417 11160 28362 28393
spec 12507 1 12508
subst 28367 20346 28368 28394 28395
subst 28367 28368 27733 28389 28396
refl 28355
law 28398
subst 28366 20345 27733 28397 28399
subst 28358 28359 27858 28365 28400
* 27854 1
+ 12505 1841
= 28402 28403
* 28008 1
* 27785 1
+ 28406 59
= 28405 28407
all 28408
spec 80 12306 4252
spec 28409 285 28410
spec 28404 1 28411
subst 28354 28355 27858 28401 28412
refl 28351
law 28414
subst 28353 28346 27858 28413 28415
+ 1 28348
= 28349 28417
refl 28347
law 28419
subst 28418 55 1 6846 28420
subst 28350 28351 27859 28416 28421
* 27855 1
+ 55 28402
= 28423 28424
spec 28058 27851 28059
spec 28425 1 28426
subst 28345 28347 27859 28422 28427
= 27725 64
subst 28429 25999 27852 28091 27728
subst 28342 28343 27859 28428 28430
refl 28339
law 28432
subst 28341 26573 27859 28431 28433
+ 1 27725
= 27731 28435
= 27722 1
= 27722 17603
= 27721 1
= 27721 70
refl 27716
law 28441
subst 28440 25999 27852 28091 28442
subst 28439 27885 27743 27929 28443
refl 27717
law 28445
subst 28438 27716 27743 28444 28446
subst 28437 27769 27736 27807 28447
+ 27717 26573
refl 28449
law 28450
subst 28436 27717 27736 28448 28451
subst 27732 28339 28106 28434 28452
subst 27732 28106 27739 28338 28453
subst 27732 27739 27710 28105 28454
subst 27724 26573 17 27730 28455
subst 27715 27717 621 27720 28456
mp 27711 27712 28457
intro 28458
mp 27708 4252 28459
intro 28460
gen 28461
mp 27702 4252 28462
intro 28463
dne 28464
mp 27699 4252 28465
intro 28466
gen 28467
mp 574 27695 28468
intro 28469
dne 28470
mp 588 27689 28471
intro 28472
intro 28473
intro 28474
gen 28475
gen 28476
gen 28477
gen 28478
gen 28479
mp 598 27682 28480
intro 28481
* 770 1452
+ 127 28483
= 28484 1
* 127 127
* 17 28486
* 1 28487
+ 17 2203
+ 5 28489
+ 28488 28490
+ 15213 28491
+ 15204 28492
+ 64 28493
* 5 1452
+ 28495 127
* 28496 322
+ 28497 17
= 1 28498
= 28498 1
+ 28488 28489
+ 15213 28501
+ 15204 28502
+ 64 28503
+ 28504 5
* 5 2198
* 142 142
* 127 28507
* 5 28508
+ 127 15215
+ 28509 28510
+ 15216 28511
+ 28506 28512
+ 10367 28513
+ 28514 17
= 28515 1
+ 28503 5
+ 64 28517
+ 28513 17
+ 10367 28519
+ 10367 1
= 28520 28521
= 28519 1
+ 28502 5
+ 15204 28524
+ 28512 17
+ 28506 28526
+ 28506 1
= 28527 28528
= 28526 1
+ 28501 5
+ 15213 28531
+ 28511 17
+ 15216 28533
+ 15216 1
= 28534 28535
= 28533 1
+ 28489 5
+ 28488 28538
+ 28510 17
+ 28509 28540
+ 28509 1
= 28541 28542
= 28540 1
+ 5 2203
+ 17 28545
+ 127 25
+ 17 128
= 28547 28548
spec 21111 5 21112
spec 28549 2203 28550
+ 2203 5
+ 17 28552
+ 15215 17
+ 127 28554
= 28555 128
+ 15215 1
+ 1 15215
= 28557 28558
spec 15 2203 4252
spec 28559 5 28560
refl 28553
law 28562
subst 28556 28552 28545 28561 28563
+ 28510 1
+ 127 28557
= 28565 28566
spec 21128 2203 21129
spec 28567 5 28568
subst 28544 28553 28546 28564 28569
subst 28544 28546 28490 28551 28570
refl 28539
law 28572
subst 28543 28538 28490 28571 28573
+ 28511 1
+ 28509 28565
= 28575 28576
* 285 285
* 142 28578
* 17 28579
+ 28580 5
+ 28581 1
+ 28580 8
= 28582 28583
all 28584
spec 23 28488 4252
spec 28585 28489 28586
spec 28577 5 28587
subst 28537 28539 28491 28574 28588
refl 28532
law 28590
subst 28536 28531 28491 28589 28591
+ 28512 1
+ 15216 28575
= 28593 28594
+ 12307 5
+ 28596 1
+ 12307 8
= 28597 28598
all 28599
spec 23 15213 4252
spec 28600 28501 28601
spec 28595 5 28602
subst 28530 28532 28492 28592 28603
refl 28525
law 28605
subst 28529 28524 28492 28604 28606
+ 28513 1
+ 28506 28593
= 28608 28609
* 17 901
+ 28611 5
+ 28612 1
+ 28611 8
= 28613 28614
all 28615
spec 23 15204 4252
spec 28616 28502 28617
spec 28610 5 28618
subst 28523 28525 28493 28607 28619
refl 28518
law 28621
subst 28522 28517 28493 28620 28622
+ 28514 1
+ 10367 28608
= 28624 28625
+ 28552 1
+ 2203 8
= 28627 28628
all 28629
spec 23 64 4252
spec 28630 28503 28631
spec 28626 5 28632
subst 28516 28518 28494 28623 28633
= 28498 42
= 28497 1
+ 15213 17
+ 64 28637
* 28638 21058
+ 15216 127
+ 10367 28640
* 28641 21103
= 28642 1
+ 64 15204
+ 28644 28502
+ 10367 28506
+ 28646 1
+ 10367 28528
= 28647 28648
spec 28630 15204 28631
spec 28649 28502 28650
* 64 21058
* 28637 21058
+ 28652 28653
* 10367 21103
* 28640 21103
+ 28655 28656
= 28657 1
+ 28644 28653
+ 28646 28656
= 28660 28647
= 28656 1
+ 15213 28488
+ 28663 28489
+ 15216 28509
+ 28665 1
+ 15216 28542
= 28666 28667
spec 28600 28488 28601
spec 28668 28489 28669
* 15213 21058
* 17 21058
+ 28671 28672
* 15216 21103
* 127 21103
+ 28674 28675
= 28676 1
+ 28663 28672
+ 28665 28675
= 28679 28666
= 28675 1
+ 15738 2203
* 127 51
+ 28683 15215
= 28684 28558
refl 28682
law 28686
subst 28685 15738 17 15739 28687
* 127 328
+ 28683 370
= 28689 28690
* 142 8
+ 1461 1006
= 28692 28693
all 28694
spec 74 17 4252
spec 28695 51 28696
spec 28691 127 28697
subst 28681 28682 28489 28688 28698
refl 28678
law 28700
subst 28680 28672 28489 28699 28701
+ 1 28675
= 28676 28703
= 28674 1
* 15213 51
* 15213 127
+ 28706 28707
* 15216 51
* 15216 142
+ 28709 28710
= 28711 1
+ 15213 28707
+ 15216 28710
= 28714 28535
= 28710 1
* 2203 127
* 1 28717
* 15215 142
* 5 28719
= 28720 59
spec 16200 127 16201
refl 28718
law 28723
subst 28721 28717 28487 28722 28724
* 15216 1
* 5 16198
= 28726 28727
spec 85 2203 15223
spec 28728 127 28729
subst 28716 28718 28488 28725 28730
refl 28713
law 28732
subst 28715 28707 28488 28731 28733
+ 1 28710
= 28711 28735
spec 53 15213 4252
refl 28708
law 28738
subst 28736 28706 15213 28737 28739
subst 28712 28713 28663 28734 28740
* 15216 328
+ 28709 28726
= 28742 28743
* 12307 8
* 12307 5
* 12307 1
+ 28746 28747
= 28745 28748
all 28749
spec 74 15213 4252
spec 28750 51 28751
spec 28744 127 28752
subst 28705 28708 28663 28741 28753
refl 28673
law 28755
subst 28704 28671 28663 28754 28756
subst 28677 28678 28664 28702 28757
* 28640 1
+ 28726 370
= 28759 28760
* 28596 1
+ 28747 59
= 28762 28763
all 28764
spec 80 15213 4252
spec 28765 17 28766
spec 28761 21058 28767
subst 28662 28673 28664 28758 28768
subst 28662 28664 28502 28670 28769
refl 28659
law 28771
subst 28661 28653 28502 28770 28772
+ 1 28656
= 28657 28774
= 28655 1
* 64 51
* 64 127
+ 28777 28778
* 10367 51
* 10367 142
+ 28780 28781
= 28782 1
+ 64 28778
+ 10367 28781
= 28785 28521
spec 15222 127 15224
refl 28784
law 28788
subst 28786 28778 15204 28787 28789
+ 1 28781
= 28782 28791
spec 53 64 4252
refl 28779
law 28794
subst 28792 28777 64 28793 28795
subst 28783 28784 28644 28790 28796
* 10367 328
+ 28780 15220
= 28798 28799
* 2203 8
* 2203 5
+ 28802 12321
= 28801 28803
all 28804
spec 74 64 4252
spec 28805 51 28806
spec 28800 127 28807
subst 28776 28779 28644 28797 28808
refl 28654
law 28810
subst 28775 28652 28644 28809 28811
subst 28658 28659 28645 28773 28812
* 28641 1
+ 15220 28759
= 28814 28815
* 28552 1
+ 12321 59
= 28817 28818
all 28819
spec 80 64 4252
spec 28820 28637 28821
spec 28816 21058 28822
subst 28643 28654 28645 28813 28823
subst 28643 28645 28504 28651 28824
* 28638 412
* 28641 322
= 28827 28814
= 322 1
spec 17604 51 17605
= 1 21115
= 21115 1
= 28069 208
refl 21082
law 28834
subst 28833 16724 127 16726 28835
addS 127 0
law 28837
subst 28832 21082 412 28836 28838
refl 21078
law 28840
subst 28831 21078 412 28839 28841
subst 28829 21078 21058 28830 28842
refl 28826
law 28844
subst 28828 412 21058 28843 28845
* 1 322
= 28497 28847
= 28496 1
+ 64 15213
+ 28850 17
+ 10367 15216
+ 28852 1
+ 10367 28535
= 28853 28854
spec 28630 15213 28631
spec 28855 17 28856
= 28496 18003
= 28495 1
* 1 28545
* 5 25
+ 10367 59
= 28861 28862
spec 73 5 27947
spec 28863 2203 28864
= 28495 59
= 1452 1
= 1452 42
refl 554
law 28869
subst 28868 462 2203 15252 28870
subst 28867 28552 28545 28561 28871
refl 557
law 28873
subst 28866 554 28545 28872 28874
subst 28859 28860 28850 28865 28875
refl 558
law 28877
subst 28858 557 28850 28876 28878
subst 28849 28851 28638 28857 28879
refl 559
law 28881
subst 28848 558 28638 28880 28882
subst 28636 28826 28639 28846 28883
subst 28636 28639 28504 28825 28884
refl 560
law 28886
subst 28635 559 28504 28885 28887
subst 28500 28505 28494 28634 28888
subst 28499 560 28494 28889 28887
+ 28488 28545
+ 15213 28891
+ 15204 28892
+ 64 28893
+ 17 28894
+ 17 15215
+ 28509 28896
+ 15216 28897
+ 28506 28898
+ 10367 28899
+ 127 28900
= 28901 1
+ 17 28893
+ 64 28903
+ 127 28899
+ 10367 28905
= 28906 28521
= 28905 1
+ 17 28892
+ 15204 28909
+ 127 28898
+ 28506 28911
= 28912 28528
= 28911 1
+ 17 28891
+ 15213 28915
+ 127 28897
+ 15216 28917
= 28918 28535
= 28917 1
+ 28488 28546
+ 127 28896
+ 28509 28922
= 28923 28542
refl 28921
law 28925
subst 28924 28546 28490 28551 28926
+ 127 28542
+ 28509 128
= 28928 28929
spec 21111 28488 21112
spec 28930 28545 28931
subst 28920 28921 28491 28927 28932
refl 28916
law 28934
subst 28919 28915 28491 28933 28935
+ 127 28535
+ 15216 128
= 28937 28938
spec 21111 15213 21112
spec 28939 28891 28940
subst 28914 28916 28492 28936 28941
refl 28910
law 28943
subst 28913 28909 28492 28942 28944
+ 127 28528
+ 28506 128
= 28946 28947
spec 21111 15204 21112
spec 28948 28892 28949
subst 28908 28910 28493 28945 28950
refl 28904
law 28952
subst 28907 28903 28493 28951 28953
+ 127 28521
+ 10367 128
= 28955 28956
spec 21111 64 21112
spec 28957 28893 28958
subst 28902 28904 28494 28954 28959
= 28484 128
= 28483 1
+ 1 1243
+ 51 28963
* 28964 28545
+ 5 11146
+ 51 28966
* 28967 28896
= 28968 1
+ 15204 28663
+ 64 28970
+ 28545 28971
+ 28506 28665
+ 10367 28973
+ 28896 28974
= 28975 1
+ 28488 2203
+ 15213 28977
+ 15204 28978
+ 64 28979
+ 5 28980
+ 28509 15215
+ 15216 28982
+ 28506 28983
+ 10367 28984
+ 17 28985
= 28986 1
+ 5 28979
+ 64 28988
+ 17 28984
+ 10367 28990
= 28991 28521
= 28990 1
+ 5 28978
+ 15204 28994
+ 17 28983
+ 28506 28996
= 28997 28528
= 28996 1
+ 5 28977
+ 15213 29000
+ 17 28982
+ 15216 29002
= 29003 28535
+ 17 28542
+ 28509 25
= 29005 29006
spec 28137 28488 28138
spec 29007 2203 29008
refl 29001
law 29010
subst 29004 29000 28891 29009 29011
+ 17 28535
+ 15216 25
= 29013 29014
spec 28137 15213 28138
spec 29015 28977 29016
subst 28999 29001 28892 29012 29017
refl 28995
law 29019
subst 28998 28994 28892 29018 29020
+ 17 28528
+ 28506 25
= 29022 29023
spec 28137 15204 28138
spec 29024 28978 29025
subst 28993 28995 28893 29021 29026
refl 28989
law 29028
subst 28992 28988 28893 29027 29029
+ 17 28521
+ 10367 25
= 29031 29032
spec 28137 64 28138
spec 29033 28979 29034
subst 28987 28989 28894 29030 29035
+ 2203 28971
+ 5 29037
+ 15215 28974
+ 17 29039
= 29040 25
= 29039 1
+ 2203 28970
+ 64 29043
+ 15215 28973
+ 10367 29045
= 29046 28521
= 29045 1
+ 2203 28663
+ 15204 29049
+ 15215 28665
+ 28506 29051
= 29052 28528
= 29051 1
+ 2203 28488
+ 15213 29055
+ 15215 28509
+ 15216 29057
= 29058 28535
spec 28559 28488 28560
refl 29056
law 29061
subst 29059 29055 28977 29060 29062
+ 15215 28535
+ 15216 28557
= 29064 29065
+ 12306 8
+ 12306 1
+ 5 29068
= 29067 29069
all 29070
spec 34 2203 4252
spec 29071 15213 29072
spec 29066 28488 29073
subst 29054 29056 28978 29063 29074
refl 29050
law 29076
subst 29053 29049 28978 29075 29077
+ 15215 28528
+ 28506 28557
= 29079 29080
spec 29071 15204 29072
spec 29081 28663 29082
subst 29048 29050 28979 29078 29083
refl 29044
law 29085
subst 29047 29043 28979 29084 29086
+ 15215 28521
+ 10367 28557
= 29088 29089
spec 29071 64 29072
spec 29090 28970 29091
subst 29042 29044 28980 29087 29092
refl 29038
law 29094
subst 29041 29037 28980 29093 29095
+ 28896 1
+ 17 28557
= 29097 29098
spec 27803 2203 27804
spec 29099 28971 29100
subst 28976 29038 28981 29096 29101
subst 28976 28981 28894 29036 29102
* 51 28545
* 28963 28545
+ 29104 29105
* 51 28896
* 28966 28896
+ 29107 29108
= 29109 1
+ 28545 29105
+ 28896 29108
= 29112 29097
= 29108 1
+ 15204 28488
+ 28850 29115
+ 28506 28509
+ 28852 29117
= 29118 1
+ 15213 29115
+ 64 29120
+ 15216 29117
+ 10367 29122
= 29123 28521
+ 15216 28528
+ 28506 28535
= 29125 29126
+ 12307 1
+ 5 29128
= 28598 29129
all 29130
spec 34 15213 4252
spec 29131 15204 29132
spec 29127 28488 29133
refl 29121
law 29135
subst 29124 29120 28970 29134 29136
spec 28855 29115 28856
subst 29119 29121 28971 29137 29138
* 1243 28545
+ 28860 29140
* 5 28896
* 11146 28896
+ 29142 29143
= 29144 1
+ 28850 29140
+ 28852 29143
= 29147 28853
= 29143 1
* 1243 5
* 1243 2203
+ 29150 29151
* 11146 17
* 11146 15215
+ 29153 29154
= 29155 1
+ 15204 29151
+ 28506 29154
= 29158 28528
= 29154 1
* 127 2203
* 1 29161
* 142 15215
* 5 29163
= 29164 59
= 29163 1
* 462 127
* 1451 142
= 29168 7264
refl 29167
law 29170
subst 29169 462 2203 15252 29171
= 1 29168
* 142 370
= 16152 29174
spec 15273 17 15274
spec 29175 127 29176
subst 29173 29167 29161 29177 29171
subst 29166 29167 28717 29172 29178
subst 29166 28717 28487 28722 29179
refl 29162
law 29181
subst 29165 29161 28487 29180 29182
spec 15259 2203 15260
subst 29160 29162 28488 29183 29184
refl 29157
law 29186
subst 29159 29151 28488 29185 29187
+ 1 29154
= 29155 29189
= 29153 1
* 5 161
= 29192 59
refl 14315
law 29194
subst 29193 163 15194 20328 29195
spec 15259 5 15260
subst 29191 14315 15204 29196 29197
refl 29152
law 29199
subst 29190 29150 15204 29198 29200
subst 29156 29157 29115 29188 29201
* 11146 25
+ 29153 15257
= 29203 29204
* 2193 8
* 2193 5
+ 29207 11148
= 29206 29208
all 29209
spec 74 1243 4252
spec 29210 5 29211
spec 29205 2203 29212
subst 29149 29152 29115 29202 29213
refl 29146
law 29215
subst 29148 29140 29115 29214 29216
+ 1 29143
= 29144 29218
refl 29141
law 29220
subst 29219 28860 28850 28865 29221
subst 29145 29146 29116 29217 29222
* 28966 1
+ 59 15257
= 29224 29225
spec 79 1243 27972
spec 29226 28545 29227
subst 29114 29141 29116 29223 29228
subst 29114 29116 28971 29139 29229
refl 29111
law 29231
subst 29113 29105 28971 29230 29232
+ 1 29108
= 29109 29234
= 29107 1
* 51 2203
+ 251 29237
* 51 15215
+ 7151 29239
= 29240 1
+ 5 29237
+ 17 29239
= 29243 25
spec 56 2203 4252
refl 29242
law 29246
subst 29244 29237 2203 29245 29247
+ 1 29239
= 29240 29249
spec 56 5 4252
refl 29238
law 29252
subst 29250 251 5 29251 29253
subst 29241 29242 28545 29248 29254
* 51 25
+ 7151 55
= 29256 29257
* 51 8
+ 251 55
= 29259 29260
all 29261
spec 74 51 4252
spec 29262 5 29263
spec 29258 2203 29264
subst 29236 29238 28545 29255 29265
refl 29106
law 29267
subst 29235 29104 28545 29266 29268
subst 29110 29111 28972 29233 29269
* 28967 1
+ 55 29224
= 29271 29272
spec 28058 28963 28059
spec 29273 28545 29274
subst 28969 29106 28972 29270 29275
subst 28969 28972 28894 29103 29276
* 28964 554
* 28967 1452
= 29279 29271
refl 29278
law 29281
subst 29280 554 28545 28872 29282
* 1 1452
= 28483 29284
= 770 1
+ 28963 51
+ 28966 51
= 29288 1
+ 51 1243
+ 1 29290
+ 5 328
+ 51 8
= 29292 29293
spec 34 1 4252
spec 33 51 29295
spec 29294 1243 29296
+ 1243 51
+ 1 29298
+ 11146 51
+ 5 29300
= 29301 8
+ 11146 1
+ 1 11146
= 29303 29304
spec 15 1243 4252
spec 29305 51 29306
refl 29299
law 29308
subst 29302 29298 29290 29307 29309
+ 28966 1
+ 5 29303
= 29311 29312
spec 22 1243 27845
spec 29313 51 29314
subst 29289 29299 29291 29310 29315
subst 29289 29291 28964 29297 29316
s 28963
= 1 29288
+ 28963 0
s 29320
+ 28966 0
s 29322
= 29323 208
add0 28963
law 29325
refl 29321
law 29327
subst 29324 29320 28963 29326 29328
addS 28963 0
law 29330
subst 29289 29321 29318 29329 29331
refl 29287
law 29333
subst 29319 29287 29318 29332 29334
= 770 208
= 672 1
* 21058 1
* 21103 5
= 29339 1
+ 55 370
+ 251 1461
= 29342 1
+ 1 370
+ 5 1461
= 29345 8
refl 29344
law 29347
subst 29346 370 1243 15265 29348
+ 1 1461
= 29342 29350
refl 29341
law 29352
subst 29351 55 1 6846 29353
subst 29343 29344 28963 29349 29354
* 21103 1
+ 55 1006
= 29356 29357
spec 28058 127 28059
spec 29358 1 29359
subst 29340 29341 28963 29355 29360
= 672 64
refl 417
law 29363
subst 29362 412 21058 28843 29364
subst 29337 29338 28963 29361 29365
refl 553
law 29367
subst 29336 417 28963 29366 29368
subst 29286 29318 29287 29335 29369
subst 29286 29287 28964 29317 29370
refl 555
law 29372
subst 29285 553 28964 29371 29373
subst 28962 29278 28965 29283 29374
subst 28962 28965 28894 29277 29375
refl 556
law 29377
subst 28961 555 28894 29376 29378
subst 28485 28895 28494 28960 29379
subst 28485 28494 560 28890 29380
gen 29381
gen 29382
gen 29383
gen 29384
mp 565 28482 29385
intro 29386
imp 532 27286
all 29388
imp 29389 89
all 29390
imp 29391 89
imp 219 29392
all 29393
spec 29393 1 4252
mp 107 29395 23950
intro 29396
imp 416 27286
all 29398
imp 29399 89
all 29400
imp 29401 89
imp 349 29402
imp 29393 29403
all 29404
imp 23709 543
all 29406
imp 29407 89
all 29408
imp 29409 89
imp 112 29410
ind 29393
s 21782
* 29413 1
* 271 0
s 29415
= 29414 29416
imp 29417 89
all 29418
imp 29419 89
imp 23709 29420
all 29421
spec 29408 0 4252
mp 29422 29423 23724
intro 29424
intro 29425
mp 29411 29412 29426
spec 26532 5 26533
mp 117 29428 26535
mp 349 29429 4252
mp 219 4252 29430
* 26026 17
s 29432
= 27296 29433
imp 29434 89
all 29435
imp 29436 89
imp 16348 29437
all 29438
imp 29439 89
all 29440
imp 29441 89
* 493 5
= 29443 27481
imp 29444 89
all 29445
imp 29446 89
imp 29447 89
all 29448
* 623 5
= 29450 27492
imp 29451 89
all 29452
imp 29453 89
imp 29454 89
all 29455
imp 29456 89
imp 1145 29457
imp 27428 29458
imp 26024 29459
imp 2905 29460
imp 21773 2561
imp 361 29462
all 29463
* 789 5
s 27517
= 29465 29466
imp 29467 89
all 29468
imp 29469 89
imp 29470 89
all 29471
imp 29472 89
imp 349 29473
imp 16335 29474
imp 29464 29475
imp 4947 29476
all 29477
imp 477 2285
imp 361 29479
all 29480
* 822 5
* 25338 1
s 29483
= 29482 29484
imp 29485 89
all 29486
imp 29487 89
imp 29488 89
all 29489
imp 29490 89
imp 349 29491
imp 488 29492
imp 29481 29493
imp 5082 29494
all 29495
all 29496
spec 509 127 4252
spec 29497 17 29498
spec 29478 17 29499
spec 29461 5 29500
mp 473 29501 4252
mp 484 29502 4252
spec 107 17 4252
mp 16233 29503 29504
mp 844 29505 4252
* 27622 17
s 29507
= 27650 29508
imp 29509 89
all 29510
imp 29511 89
imp 23365 29512
all 29513
imp 29514 89
all 29515
imp 29516 89
= 7 893
imp 29518 89
all 29519
imp 29520 89
* 26283 1
* 26314 17
s 29523
= 29522 29524
imp 29525 89
all 29526
imp 29527 89
imp 29521 29528
all 29529
imp 29530 89
all 29531
imp 29532 89
* 142 29508
+ 29534 17
* 27622 29535
s 29536
= 27650 29537
imp 29538 89
all 29539
imp 29540 89
imp 23365 29541
all 29542
* 17 27481
+ 29544 1
spec 29531 29545 4252
* 822 1
= 29547 5
imp 29548 89
all 29549
imp 29550 89
s 27725
* 27345 29552
* 127 29552
+ 29554 5
* 26026 29555
s 29556
= 1 29537
* 27622 1
s 29559
* 142 29560
+ 29561 1
* 27622 29562
s 29563
* 27624 29560
= 29564 29565
* 26314 1
s 29567
* 5 29568
+ 29569 1
* 26314 29570
s 29571
* 26314 5
s 29573
* 29574 29568
= 29572 29575
all 29576
spec 520 26026 4252
spec 29577 127 29578
spec 29566 5 29579
refl 29557
law 29581
subst 29558 29557 29553 29580 29582
imp 1499 89
* 27624 29508
= 27650 29585
imp 29586 89
all 29587
imp 29588 89
* 26314 285
s 29590
= 29547 29591
imp 29592 89
all 29593
imp 29594 89
* 29591 5
= 29547 29596
imp 29597 89
all 29598
imp 29599 89
imp 29595 29600
= 27574 17
imp 29602 89
all 29603
imp 29604 89
= 27574 69
imp 29606 89
all 29607
imp 29608 89
imp 29605 29609
all 29610
* 208 621
s 29612
spec 381 29613 4252
spec 29611 27345 29614
spec 29601 29552 29615
= 29522 29591
imp 29617 89
all 29618
imp 29619 89
imp 2909 29620
spec 29621 1 4252
spec 225 1 4252
spec 224 142 29623
spec 246 142 16349
mp 23365 29625 4252
mp 19132 29624 29626
mp 29584 29627 4252
mp 1460 29622 29628
mp 27654 29616 29629
mp 29589 4252 29630
intro 29631
* 26314 127
s 29633
* 29591 29634
= 29522 29635
imp 29636 89
all 29637
imp 29638 89
subst 3183 1 142 4252 7605
* 893 794
s 29641
* 29642 1
= 29643 5
imp 29644 89
all 29645
imp 29646 89
* 29552 27345
= 1 29585
* 27624 1
* 1 27624
= 29650 29651
spec 66 27345 4252
spec 29652 29552 29653
refl 29553
law 29655
subst 29649 29553 29648 29654 29656
* 25308 1
= 29658 29508
imp 29659 89
all 29660
imp 29661 89
= 29643 29634
imp 29663 89
all 29664
imp 29665 89
* 29634 5
= 29643 29667
imp 29668 89
all 29669
imp 29670 89
imp 29666 29671
* 1516 827
s 29673
* 29674 1
= 29675 17
imp 29676 89
all 29677
imp 29678 89
= 29675 69
imp 29680 89
all 29681
imp 29682 89
imp 29679 29683
all 29684
spec 381 25279 4252
spec 29685 29552 29686
spec 29672 27345 29687
* 25279 17
= 29689 29552
spec 29660 17 4252
mp 29690 29691 4252
intro 29692
mp 29662 29688 29693
subst 29647 29648 29553 29657 29694
subst 29639 142 1 29640 29695
mp 29589 4252 29696
intro 29697
mp 29584 29632 29698
intro 29699
dne 29700
subst 29551 29553 29557 29583 29701
intro 29702
gen 29703
mp 29543 29546 29704
intro 29705
mp 29533 4252 29706
intro 29707
gen 29708
mp 29446 4252 29709
intro 29710
dne 29711
mp 29517 4252 29712
intro 29713
gen 29714
mp 29449 29506 29715
intro 29716
dne 29717
mp 29442 4252 29718
intro 29719
gen 29720
mp 29391 29431 29721
intro 29722
dne 29723
intro 29724
intro 29725
gen 29726
mp 29405 29427 29727
mp 29394 29397 29728
intro 29729
intro 29730
gen 29731
gen 29732
mp 552 29387 29733
intro 29734
s 163
* 17 29736
+ 29737 5
* 127 29738
s 29739
= 29740 1
* 17 17
* 5 29742
* 1 29743
+ 1405 10367
+ 29744 29745
+ 51 29746
s 462
* 29748 29736
= 1 29749
= 29749 1
+ 51 10367
+ 51 1405
* 29752 29753
+ 51 2203
+ 51 15194
* 29755 29756
= 29757 1
+ 29744 10367
+ 29753 29759
* 5 28487
+ 29761 2203
+ 29756 29762
= 29763 1
+ 1405 29759
+ 51 29765
+ 15194 29762
+ 51 29767
= 29768 328
+ 29761 1
+ 15194 29770
+ 15194 1
+ 29761 29772
= 29771 29773
+ 2198 8
+ 2198 1
+ 5 29776
= 29775 29777
all 29778
spec 34 1405 4252
spec 29779 29744 29780
spec 29774 10367 29781
refl 29766
law 29783
subst 29769 29765 29746 29782 29784
+ 29756 1
+ 51 29772
= 29786 29787
+ 28054 1
= 29789 29293
all 29790
spec 23 51 4252
spec 29791 1405 29792
spec 29788 29759 29793
subst 29764 29766 29747 29785 29794
* 51 29753
* 10367 29753
+ 29796 29797
* 51 29756
* 2203 29756
+ 29799 29800
= 29801 1
+ 29753 29797
+ 29756 29800
= 29804 29786
= 29800 1
+ 10367 29744
+ 2203 1
+ 1 2203
= 29808 29809
spec 15 10367 4252
spec 29810 29744 29811
* 10367 1405
+ 28780 29813
* 2203 51
* 2203 15194
+ 29815 29816
= 29817 1
+ 10367 29813
+ 2203 29816
= 29820 29808
= 29816 1
* 1 29742
* 5 29823
* 5 28486
* 17 29825
= 29826 1
* 64 29742
spec 15222 29742 15224
* 59 29742
* 69 28486
* 1 28486
= 29831 29832
refl 29830
law 29834
subst 29833 59 64 15232 29835
= 1 29831
spec 84 29742 15237
subst 29837 29830 29824 29838 29835
subst 29827 29830 29828 29836 29839
subst 29827 29828 29744 29829 29840
* 17 1405
* 5 29842
* 127 15194
* 17 29844
= 29845 70
= 29844 1
* 1405 17
spec 16178 17 16179
* 70 17
* 163 127
= 29851 1243
refl 29850
law 29853
subst 29852 70 1405 15824 29854
= 1 29851
spec 11153 17 16188
subst 29856 29850 29842 29857 29854
subst 29847 29850 29848 29855 29858
subst 29847 29848 29823 29849 29859
refl 29843
law 29861
subst 29846 29842 29823 29860 29862
spec 12323 1405 12324
subst 29822 29843 29824 29863 29864
subst 29822 29824 29744 29841 29865
refl 29819
law 29867
subst 29821 29813 29744 29866 29868
+ 1 29816
= 29817 29870
spec 53 10367 4252
refl 29814
law 29873
subst 29871 28780 10367 29872 29874
subst 29818 29819 29807 29869 29875
* 2203 328
+ 29815 12321
= 29877 29878
* 15215 8
+ 16170 16198
= 29880 29881
all 29882
spec 74 10367 4252
spec 29883 51 29884
spec 29879 1405 29885
subst 29806 29814 29807 29876 29886
subst 29806 29807 29759 29812 29887
refl 29803
law 29889
subst 29805 29797 29759 29888 29890
+ 1 29800
= 29801 29892
= 29799 1
* 51 51
* 51 1405
+ 29895 29896
* 51 15194
+ 29895 29898
= 29899 1
+ 51 29896
+ 51 29898
= 29902 328
spec 56 1405 4252
refl 29901
law 29905
subst 29903 29896 1405 29904 29906
+ 1 29898
= 29899 29908
spec 56 51 4252
refl 29897
law 29911
subst 29909 29895 51 29910 29912
subst 29900 29901 29753 29907 29913
* 51 328
+ 29895 55
= 29915 29916
spec 29262 51 29263
spec 29917 1405 29918
subst 29894 29897 29753 29914 29919
refl 29798
law 29921
subst 29893 29796 29753 29920 29922
subst 29802 29803 29760 29891 29923
* 29755 1
+ 55 12321
= 29925 29926
spec 28058 10367 28059
spec 29927 29753 29928
subst 29758 29798 29760 29924 29929
subst 29758 29760 29747 29795 29930
* 29752 511
* 29755 29736
= 29933 29925
= 29736 1
+ 1405 51
+ 1 15194
= 29772 29937
spec 15 1405 4252
spec 29938 51 29939
s 1405
+ 15194 51
= 1 29942
= 29942 1
s 21576
+ 15194 0
s 29946
= 29947 208
refl 29945
law 29949
subst 29948 21576 1405 21578 29950
addS 1405 0
law 29952
subst 29944 29945 29941 29951 29953
refl 29936
law 29955
subst 29943 29936 29941 29954 29956
= 29736 208
refl 511
law 29959
subst 29958 70 1405 15824 29960
subst 29935 29941 29936 29957 29961
subst 29935 29936 29753 29940 29962
refl 29932
law 29964
subst 29934 511 29753 29963 29965
* 1 29736
= 29749 29967
= 29748 1
+ 10367 51
spec 29810 51 29811
s 10367
+ 2203 51
= 1 29973
= 29973 1
+ 10367 0
s 29976
+ 2203 0
s 29978
= 29979 208
add0 10367
law 29981
refl 29977
law 29983
subst 29980 29976 10367 29982 29984
addS 10367 0
law 29986
subst 29975 29977 29972 29985 29987
refl 29970
law 29989
subst 29974 29970 29972 29988 29990
= 29748 208
refl 516
law 29993
subst 29992 69 10367 10370 29994
subst 29969 29972 29970 29991 29995
subst 29969 29970 29752 29971 29996
refl 517
law 29998
subst 29968 516 29752 29997 29999
subst 29751 29932 29754 29966 30000
subst 29751 29754 29747 29931 30001
subst 29750 517 29747 30002 29999
+ 29746 51
+ 15194 2203
+ 29761 30005
+ 30006 51
= 30007 1
+ 51 29745
+ 29744 30009
+ 29761 328
+ 51 29770
= 30011 30012
* 17 28508
+ 30014 8
+ 30014 1
+ 5 30016
= 30015 30017
all 30018
spec 34 29744 4252
spec 30019 51 30020
spec 30013 29745 30021
+ 29745 51
+ 29744 30023
+ 30005 51
+ 29761 30025
= 30026 29770
= 30025 1
+ 1405 29752
+ 15194 328
= 30030 29787
spec 29779 51 29780
spec 30031 10367 30032
+ 1405 29970
+ 15194 29973
= 30035 29772
refl 30034
law 30037
subst 30036 29970 29752 29971 30038
+ 30005 1
+ 15194 29808
= 30040 30041
+ 2198 5
+ 30043 1
= 30044 29775
all 30045
spec 23 1405 4252
spec 30046 10367 30047
spec 30042 51 30048
subst 30028 30034 30029 30039 30049
subst 30028 30029 30009 30033 30050
refl 30024
law 30052
subst 30027 30023 30009 30051 30053
+ 30006 1
+ 29761 30040
= 30055 30056
+ 30014 5
+ 30058 1
= 30059 30015
all 30060
spec 23 29744 4252
spec 30061 29745 30062
spec 30057 51 30063
subst 30008 30024 30010 30054 30064
subst 30008 30010 29747 30022 30065
s 29746
= 1 30007
+ 29746 0
s 30069
+ 30006 0
s 30071
= 30072 208
add0 29746
law 30074
refl 30070
law 30076
subst 30073 30069 29746 30075 30077
addS 29746 0
law 30079
subst 30008 30070 30067 30078 30080
refl 30004
law 30082
subst 30068 30004 30067 30081 30083
= 29740 208
= 29739 1
* 1 10367
+ 30087 5
+ 1 30088
* 17 30089
+ 15210 17
+ 5 30091
* 127 30092
= 30093 1
* 17 30088
+ 70 30095
* 127 30091
+ 163 30097
= 30098 1
+ 1405 30095
+ 15194 30097
= 30101 29772
= 30097 1
* 17 30087
+ 30104 69
* 127 15210
+ 30106 462
= 30107 1
+ 29744 69
+ 29761 462
= 30110 29770
refl 30109
law 30112
subst 30111 69 10367 10370 30113
+ 1 462
= 30107 30115
= 30106 1
* 17 10367
* 1 30118
* 5 29161
= 30120 59
= 29161 1
* 10367 17
spec 12323 17 12324
* 69 17
= 29167 1243
refl 30125
law 30127
subst 30126 69 10367 10370 30128
= 1 29167
spec 12335 17 12341
subst 30130 30125 30118 30131 30128
subst 30122 30125 30123 30129 30132
subst 30122 30123 29743 30124 30133
refl 30119
law 30135
subst 30121 30118 29743 30134 30136
* 1405 10367
spec 16178 10367 16179
* 70 10367
* 163 2203
= 30141 15213
refl 30140
law 30143
subst 30142 70 1405 15824 30144
= 1 30141
spec 11153 10367 16188
subst 30146 30140 30104 30147 30144
subst 30117 30140 30138 30145 30148
subst 30117 30138 30119 30139 30149
subst 30117 30119 29744 30137 30150
refl 30105
law 30152
subst 30116 30104 29744 30151 30153
subst 30108 30109 29759 30114 30154
+ 15210 1
* 127 30156
+ 30106 370
= 30157 30158
spec 28695 30087 28696
spec 30159 5 30160
subst 30103 30105 29759 30155 30161
refl 30100
law 30163
subst 30102 30095 29759 30162 30164
+ 1 30097
= 30098 30166
refl 30096
law 30168
subst 30167 70 1405 15824 30169
subst 30099 30100 29765 30165 30170
spec 28695 1 28696
spec 27910 30088 30172
subst 30094 30096 29765 30171 30173
subst 30094 29765 29746 29782 30174
= 29739 370
= 29738 1
+ 30088 1
+ 30091 5
= 30179 1
+ 30087 13
+ 15210 8
+ 5 30156
= 30182 30183
* 17 15215
+ 30185 8
+ 30185 1
+ 5 30187
= 30186 30188
all 30189
spec 34 30087 4252
spec 30190 1 30191
spec 30184 5 30192
+ 30087 8
+ 15210 18
= 30195 30156
refl 30194
law 30197
subst 30196 8 13 18444 30198
+ 30091 1
+ 15210 25
= 30200 30201
+ 30185 5
+ 30203 1
= 30204 30186
all 30205
spec 23 30087 4252
spec 30206 5 30207
spec 30202 1 30208
subst 30180 30194 30181 30199 30209
subst 30180 30181 30089 30193 30210
= 29738 13
= 29737 1
* 5 29753
* 17 29756
= 30215 1
+ 5 30087
spec 16843 30087 16844
* 5 1405
+ 27895 30219
* 17 15194
+ 15738 30221
= 30222 1
+ 5 30219
+ 17 30221
= 30225 25
= 30221 1
* 64 17
spec 15222 17 15224
* 59 17
* 69 127
= 30231 1243
refl 30230
law 30233
subst 30232 59 64 15232 30234
= 1 30231
spec 84 17 15237
subst 30236 30230 30219 30237 30234
subst 30227 30230 30228 30235 30238
subst 30227 30228 30087 30229 30239
refl 30224
law 30241
subst 30226 30219 30087 30240 30242
+ 1 30221
= 30222 30244
refl 30220
law 30246
subst 30245 27895 5 20821 30247
subst 30223 30224 30217 30243 30248
spec 27926 1405 27927
subst 30216 30220 30217 30249 30250
subst 30216 30217 30088 30218 30251
= 29737 70
refl 512
law 30254
subst 30253 511 29753 29963 30255
subst 30213 30214 30088 30252 30256
refl 513
law 30258
subst 30212 512 30088 30257 30259
subst 30177 30178 30089 30211 30260
refl 514
law 30262
subst 30176 513 30089 30261 30263
subst 30086 30090 29746 30175 30264
refl 515
law 30266
subst 30085 514 29746 30265 30267
subst 29741 30067 30004 30084 30268
subst 29741 30004 29747 30066 30269
subst 29741 29747 517 30003 30270
gen 30271
gen 30272
gen 30273
mp 521 29735 30274
intro 30275
* 24666 5
* 25279 1
s 30278
= 30277 30279
imp 30280 89
all 30281
imp 30282 89
imp 30283 89
all 30284
imp 30285 89
= 58 285
imp 30287 89
all 30288
spec 26023 208 4252
spec 356 1 4252
mp 356 30290 30291
= 128 142
imp 30293 89
all 30294
imp 30295 89
spec 16356 127 16369
+ 208 5
= 30298 17
spec 530 5 4252
+ 6 17
= 30301 1
+ 51 13
+ 183 5
= 1 30304
= 30304 1
+ 21056 5
= 30307 1
+ 51 18
= 30309 328
refl 29293
law 30311
subst 30310 8 13 18444 30312
+ 21056 1
+ 51 25
= 30314 30315
spec 29791 5 29792
spec 30316 1 30317
subst 30308 29293 30303 30313 30318
= 30304 13
= 183 1
spec 16843 51 16844
= 1 21076
= 21076 1
= 21081 208
refl 23850
law 30326
subst 30325 17521 5 17523 30327
addS 5 0
law 30329
subst 30324 23850 6 30328 30330
refl 23846
law 30332
subst 30323 23846 6 30331 30333
subst 30321 23846 28054 30322 30334
refl 7
law 30336
subst 30320 6 28054 30335 30337
subst 30306 29789 30303 30319 30338
subst 30305 7 30303 30339 30337
+ 328 5
spec 29791 1 29792
spec 29790 5 30342
= 30301 42
refl 30298
law 30345
subst 30344 208 328 23870 30346
subst 30302 30341 30303 30343 30347
subst 30302 30303 7 30340 30348
subst 30302 7 17 4252 30349
mp 30299 30300 30350
intro 30351
mp 532 30297 30352
mp 30296 30353 4252
mp 1145 30292 30354
* 26165 5
s 29658
= 30356 30357
imp 30358 89
all 30359
imp 30360 89
imp 30361 89
all 30362
imp 30363 89
* 24666 1
* 24665 24665
* 24665 30366
s 30367
= 30365 30368
imp 30369 89
all 30370
= 328 24665
imp 30372 89
all 30373
imp 30374 89
spec 460 489 4252
= 328 672
imp 30377 89
all 30378
imp 30379 89
imp 361 30380
imp 21727 30381
spec 368 183 4252
spec 30382 285 30383
mp 21723 30384 27459
mp 4947 30385 4252
mp 30375 30376 30386
* 667 794
s 30388
* 30389 5
s 29643
= 30390 30391
imp 30392 89
all 30393
imp 30394 89
imp 30395 89
all 30396
imp 30397 89
* 322 17
* 322 26164
* 30399 30400
+ 30401 5
* 26165 30402
= 30403 30357
imp 30404 89
all 30405
imp 30406 89
* 412 24665
* 6749 30408
+ 30409 1
spec 30396 30410 4252
* 24666 30410
* 25279 30409
s 30413
= 30412 30414
spec 30405 30409 4252
= 30403 1
* 24666 30409
+ 30418 30365
* 26165 30401
+ 30420 30356
= 30421 1
+ 30418 30368
* 26164 26164
* 26164 30424
s 30425
+ 30420 30426
= 30427 1
* 622 30409
s 30429
+ 30418 30430
* 25217 30401
s 30432
+ 30420 30433
= 30434 1
+ 24666 622
* 30436 30409
s 30437
+ 26165 25217
* 30439 30401
s 30440
* 1 30401
s 30442
= 30441 30443
= 1 25308
= 25308 1
+ 412 183
* 30447 621
s 30448
+ 322 412
* 30450 628
s 30451
= 30452 1
+ 24665 622
s 30454
= 1 30439
+ 26165 1
+ 26164 1
s 30458
= 30457 30459
spec 11 24665 4252
spec 30460 622 30461
refl 30436
law 30463
subst 30456 30436 30455 30462 30464
= 30452 208
* 30450 1
+ 675 417
= 30467 30468
+ 667 5
* 30470 1
+ 26750 59
= 30471 30472
all 30473
spec 80 412 4252
spec 30474 183 30475
spec 30469 621 30476
refl 30449
law 30478
subst 30466 30448 30454 30477 30479
subst 30453 30455 30436 30465 30480
s 17615
= 25308 30482
+ 412 17
s 30484
= 1 30450
addS 412 17
law 30487
refl 30447
law 30489
subst 30486 30447 30485 30488 30490
= 667 208
+ 322 127
= 1 30493
refl 30484
law 30495
subst 30494 30484 142 4252 30496
refl 322
law 30498
subst 30492 142 30484 30497 30499
subst 28065 30485 30447 30491 30500
refl 25279
law 30502
subst 30483 322 30447 30501 30503
subst 30446 30449 30436 30481 30504
subst 30445 25279 30436 30505 30503
refl 30438
law 30507
subst 30444 30436 25279 30506 30508
+ 30418 30429
s 30510
+ 30420 30432
s 30512
= 30513 208
= 1 30440
* 30439 1
* 26165 1
* 25217 1
+ 30517 30518
= 30516 30519
+ 30389 5
* 30521 1
* 30389 1
+ 30523 59
= 30522 30524
all 30525
spec 80 24666 4252
spec 30526 622 30527
spec 30520 30409 30528
refl 30437
law 30530
subst 30515 30437 30510 30529 30531
refl 30511
law 30533
subst 30514 30510 30437 30532 30534
addS 30418 30429
law 30536
subst 30435 30511 30438 30535 30537
subst 30435 30438 30414 30509 30538
+ 30420 208
= 30427 30540
= 1 30432
= 30432 1
* 183 6749
* 621 30408
* 30544 30545
* 628 30400
* 1 30547
= 30548 30425
* 412 30399
= 1 30550
= 30550 1
* 412 21794
* 412 17
* 322 30554
= 30555 675
refl 30553
law 30557
subst 30556 21794 621 4252 30558
+ 15210 15194
+ 10367 30560
+ 5 30561
= 1 30555
= 30555 1
+ 5 10367
* 21058 30565
* 21103 28489
= 30567 1
+ 30565 30560
+ 28489 1
+ 17 29808
= 30570 30571
spec 27803 10367 27804
spec 30572 30560 30573
* 51 30565
* 127 30565
+ 30575 30576
* 51 28489
* 142 28489
+ 30578 30579
= 30580 1
+ 30565 30576
+ 28489 30579
= 30583 30570
= 30579 1
+ 15194 15210
+ 1 2198
= 29776 30587
spec 15 15194 4252
spec 30588 15210 30589
* 127 10367
+ 163 30591
* 142 2203
+ 161 30593
= 30594 1
+ 15194 30591
+ 2198 30593
= 30597 29776
= 30593 1
* 5 462
* 17 1451
= 30601 70
refl 30600
law 30603
subst 30602 462 2203 15252 30604
* 15194 17
spec 15286 17 15287
* 163 17
* 161 127
= 30609 1243
refl 30608
law 30611
subst 30610 163 15194 20328 30612
= 1 30609
spec 20334 17 20335
subst 30614 30608 30591 30615 30612
subst 30599 30608 30606 30613 30616
subst 30599 30606 30600 30607 30617
subst 30599 30600 15210 30605 30618
refl 30596
law 30620
subst 30598 30591 15210 30619 30621
+ 1 30593
= 30594 30623
refl 30592
law 30625
subst 30624 163 15194 20328 30626
subst 30595 30596 30586 30622 30627
* 142 25
+ 161 1006
= 30629 30630
* 285 8
+ 2012 1417
= 30632 30633
all 30634
spec 74 127 4252
spec 30635 5 30636
spec 30631 10367 30637
subst 30585 30592 30586 30628 30638
subst 30585 30586 30560 30590 30639
refl 30582
law 30641
subst 30584 30576 30560 30640 30642
+ 1 30579
= 30580 30644
= 30578 1
* 51 10367
+ 251 30647
+ 7151 29237
= 30649 1
+ 5 30647
+ 17 29237
= 30652 25
spec 56 10367 4252
refl 30651
law 30655
subst 30653 30647 10367 30654 30656
+ 1 29237
= 30649 30658
refl 30648
law 30660
subst 30659 251 5 29251 30661
subst 30650 30651 30565 30657 30662
spec 29258 10367 29264
subst 30646 30648 30565 30663 30664
refl 30577
law 30666
subst 30645 30575 30565 30665 30667
subst 30581 30582 30569 30643 30668
spec 29358 30565 29359
subst 30568 30577 30569 30669 30670
subst 30568 30569 30562 30574 30671
* 21058 21794
* 21103 30554
= 30674 29356
= 30554 1
* 21056 5
* 21058 17
= 30678 1
+ 251 69
+ 7151 462
= 30681 1
+ 5 69
+ 17 462
= 30684 25
refl 30683
law 30686
subst 30685 69 10367 10370 30687
= 30681 30115
refl 30680
law 30690
subst 30689 251 5 29251 30691
subst 30682 30683 30565 30688 30692
= 29338 29341
spec 28058 17 28059
spec 30694 5 30695
subst 30679 30680 30565 30693 30696
= 30554 1405
refl 21794
law 30699
subst 30698 183 21056 21093 30700
subst 30676 30677 30565 30697 30701
refl 30673
law 30703
subst 30675 21794 30565 30702 30704
* 1 30554
= 30555 30706
subst 30707 412 21058 28843 30558
subst 30564 30673 30566 30705 30708
subst 30564 30566 30562 30672 30709
subst 30563 30553 30562 30710 30558
+ 5 15194
* 21056 30712
+ 17 2198
* 21058 30714
= 30715 1
+ 10367 15210
+ 30712 30717
+ 2203 30185
+ 30714 30719
= 30720 1
+ 15194 30717
+ 5 30722
+ 2198 30719
+ 17 30724
= 30725 25
= 30724 1
+ 10367 30586
+ 2198 30185
+ 2203 30729
= 30730 29808
refl 30728
law 30732
subst 30731 30586 30560 30590 30733
+ 2198 29808
+ 2203 29776
= 30735 30736
+ 901 8
+ 901 1
+ 5 30739
= 30738 30740
all 30741
spec 34 15194 4252
spec 30742 10367 30743
spec 30737 15210 30744
subst 30727 30728 30561 30734 30745
refl 30723
law 30747
subst 30726 30722 30561 30746 30748
+ 30714 1
+ 17 29776
= 30750 30751
spec 27803 15194 27804
spec 30752 30717 30753
subst 30721 30723 30562 30749 30754
* 51 30712
* 17 30712
+ 30756 30757
* 51 30714
* 127 30714
+ 30759 30760
= 30761 1
+ 30712 30757
+ 30714 30760
= 30764 30750
= 30760 1
+ 69 30221
* 127 2198
+ 462 30768
= 30769 1
+ 10367 30221
+ 2203 30768
= 30772 29808
= 30768 1
* 10367 127
spec 12323 127 12324
* 462 142
= 30777 7264
refl 30231
law 30779
subst 30778 69 10367 10370 30780
= 1 30777
spec 12335 127 12341
subst 30782 30231 30221 30783 30780
subst 30774 30231 30775 30781 30784
subst 30774 30775 15210 30776 30785
refl 30771
law 30787
subst 30773 30221 15210 30786 30788
+ 1 30768
= 30769 30790
refl 30767
law 30792
subst 30791 69 10367 10370 30793
subst 30770 30771 30717 30789 30794
* 127 25
+ 462 370
= 30796 30797
spec 28695 5 28696
spec 30798 15194 30799
subst 30766 30767 30717 30795 30800
refl 30763
law 30802
subst 30765 30757 30717 30801 30803
+ 1 30760
= 30761 30805
= 30759 1
+ 251 29898
* 51 2198
+ 7151 30809
= 30810 1
+ 5 29898
+ 17 30809
= 30813 25
spec 56 15194 4252
refl 30812
law 30816
subst 30814 29898 15194 30815 30817
+ 1 30809
= 30810 30819
refl 30808
law 30821
subst 30820 251 5 29251 30822
subst 30811 30812 30712 30818 30823
spec 29258 15194 29264
subst 30807 30808 30712 30824 30825
refl 30758
law 30827
subst 30806 30756 30712 30826 30828
subst 30762 30763 30718 30804 30829
spec 30694 30712 30695
subst 30716 30758 30718 30830 30831
subst 30716 30718 30562 30755 30832
* 21056 6749
* 21058 30399
= 30835 29338
= 30399 1
* 21058 5
* 21103 17
= 30839 1
+ 251 163
+ 7151 161
= 30842 1
+ 5 163
+ 17 161
= 30845 25
refl 30844
law 30847
subst 30846 163 15194 20328 30848
+ 1 161
= 30842 30850
refl 30841
law 30852
subst 30851 251 5 29251 30853
subst 30843 30844 30712 30849 30854
spec 29358 5 29359
subst 30840 30841 30712 30855 30856
= 30399 1405
refl 6749
law 30859
subst 30858 412 21058 28843 30860
subst 30837 30838 30712 30857 30861
refl 30834
law 30863
subst 30836 6749 30712 30862 30864
* 1 30399
= 30550 30866
refl 30544
law 30868
subst 30867 183 21056 21093 30869
subst 30552 30834 30713 30865 30870
subst 30552 30713 30562 30833 30871
subst 30552 30562 30553 30711 30872
subst 30552 30553 24665 30559 30873
subst 30551 30544 24665 30874 30869
* 26164 1
= 30876 30425
= 1 30547
= 30547 1
* 621 412
* 30880 24665
* 628 322
* 30882 26164
* 1 26164
= 30883 30884
spec 17616 412 17617
refl 30881
law 30887
subst 30885 30880 24665 30886 30888
= 1 30883
* 30882 1
* 628 675
= 30891 30892
spec 17639 412 17640
spec 30893 24665 30894
subst 30890 30881 30545 30895 30888
subst 30879 30881 30366 30889 30896
refl 30545
law 30898
subst 30878 30545 30366 30897 30899
refl 30367
law 30901
subst 30877 30366 30545 30900 30902
subst 30549 24665 30544 30875 30903
* 30399 1
* 25217 30905
* 30550 2337
= 30906 30907
* 25263 59
* 672 3690
= 30909 30910
all 30911
* 22661 59
* 967 70
= 30913 30914
all 30915
all 30916
spec 468 183 4252
spec 30917 621 30918
spec 30912 6749 30919
spec 30908 30408 30920
subst 30543 30546 30367 30904 30921
refl 30429
law 30923
subst 30542 30429 30367 30922 30924
refl 30423
law 30926
subst 30541 30367 30429 30925 30927
subst 30428 30431 30414 30539 30928
+ 30420 1
= 30421 30930
refl 30419
law 30932
subst 30931 30365 30368 4252 30933
subst 30422 30423 30414 30929 30934
+ 30401 1
* 26165 30936
+ 30420 30517
= 30937 30938
* 30389 8
+ 30390 30523
= 30940 30941
all 30942
spec 74 24666 4252
spec 30943 30409 30944
spec 30939 1 30945
subst 30417 30419 30414 30935 30946
mp 30415 30416 30947
intro 30948
mp 30407 30411 30949
intro 30950
mp 30398 4252 30951
intro 30952
gen 30953
mp 30371 30387 30954
intro 30955
dne 30956
mp 30364 4252 30957
intro 30958
gen 30959
mp 30289 30355 30960
intro 30961
dne 30962
mp 30286 4252 30963
intro 30964
gen 30965
mp 348 4252 30966
intro 30967
dne 30968
intro 30969
intro 30970
intro 30971
intro 30972
gen 30973
gen 30974
gen 30975
gen 30976
mp 510 30276 30977
intro 30978
* 1451 69
= 30980 1
* 127 83
* 127 69
* 142 30983
= 30984 1
* 127 15221
* 161 163
= 1 30987
spec 20334 70 20335
refl 464
law 30990
subst 30988 464 30986 30989 30991
= 30984 1006
= 30983 1
* 17 163
= 1 30995
= 30995 1
= 30995 70
refl 15221
law 30999
subst 30998 70 1405 15824 31000
subst 30997 30219 30087 30240 31001
subst 30996 15221 30087 31002 31000
* 17 64
= 30591 1
= 30600 59
refl 2433
law 31007
subst 31006 69 10367 10370 31008
* 1405 5
spec 16178 5 16179
* 70 5
= 30608 1405
refl 31012
law 31014
subst 31013 70 1405 15824 31015
= 1 30608
spec 11153 5 16188
subst 31017 31012 31004 31018 31015
subst 31005 31012 31010 31016 31019
subst 31005 31010 2433 31011 31020
subst 31005 2433 30087 31009 31021
= 30983 370
refl 83
law 31024
subst 31023 59 64 15232 31025
subst 30994 31004 30087 31022 31026
subst 30994 30087 15221 31003 31027
refl 30982
law 31029
subst 30993 83 15221 31028 31030
subst 30985 30986 464 30992 31031
spec 29175 59 29176
subst 30981 30982 464 31032 31033
gen 31034
gen 31035
gen 31036
gen 31037
mp 469 30979 31038
intro 31039
* 17 29742
s 31041
= 21797 31042
imp 31043 89
all 31044
imp 31045 89
s 59
* 6 31047
= 31048 455
spec 31044 31047 4252
s 64
* 208 31051
* 1 1
* 1 31053
s 31054
= 31052 31055
* 6 5
s 31057
* 24899 31058
= 31059 1
+ 31053 31054
+ 31053 31061
+ 31053 31062
+ 1 31063
+ 1 31064
+ 1 31065
+ 51 31066
+ 51 31067
* 208 208
* 208 31069
s 31070
* 6 6
* 6 31072
s 31073
= 1 31074
= 31074 1
+ 31067 51
+ 453 454
+ 453 31078
+ 453 31079
+ 5 31080
+ 5 31081
+ 5 31082
+ 51 31083
+ 31084 51
= 31085 1
+ 31066 51
+ 51 31087
+ 31083 51
+ 51 31089
= 31090 328
= 31089 1
+ 51 31065
+ 1 31093
spec 29294 31065 29296
+ 31065 51
+ 1 31096
+ 31082 51
+ 5 31098
= 31099 8
= 31098 1
+ 51 31064
+ 1 31102
spec 29294 31064 29296
+ 31064 51
+ 1 31105
+ 31081 51
+ 5 31107
= 31108 8
= 31107 1
+ 51 31063
+ 1 31111
spec 29294 31063 29296
+ 31063 51
+ 1 31114
+ 31080 51
+ 5 31116
= 31117 8
= 31116 1
+ 51 31062
+ 31053 31120
+ 453 328
+ 453 1
+ 51 31123
= 31122 31124
+ 29742 8
+ 29742 1
+ 5 31127
= 31126 31128
all 31129
spec 34 31053 4252
spec 31130 51 31131
spec 31125 31062 31132
+ 31062 51
+ 31053 31134
+ 31079 51
+ 453 31136
= 31137 31123
= 31136 1
+ 51 31061
+ 31053 31140
spec 31125 31061 31132
+ 31061 51
+ 31053 31143
+ 31078 51
+ 453 31145
= 31146 31123
= 31145 1
+ 51 31054
+ 31053 31149
spec 31125 31054 31132
+ 31054 51
+ 31053 31152
+ 454 51
+ 453 31154
= 31155 31123
+ 454 1
+ 1 454
= 31157 31158
spec 15 31054 4252
spec 31159 51 31160
refl 31153
law 31162
subst 31156 31152 31149 31161 31163
+ 31078 1
+ 453 31157
= 31165 31166
+ 29742 5
+ 31168 1
= 31169 31126
all 31170
spec 23 31053 4252
spec 31171 31054 31172
spec 31167 51 31173
subst 31148 31153 31150 31164 31174
subst 31148 31150 31140 31151 31175
refl 31144
law 31177
subst 31147 31143 31140 31176 31178
+ 31079 1
+ 453 31165
= 31180 31181
spec 31171 31061 31172
spec 31182 51 31183
subst 31139 31144 31141 31179 31184
subst 31139 31141 31120 31142 31185
refl 31135
law 31187
subst 31138 31134 31120 31186 31188
+ 31080 1
+ 453 31180
= 31190 31191
spec 31171 31062 31172
spec 31192 51 31193
subst 31119 31135 31121 31189 31194
subst 31119 31121 31111 31133 31195
refl 31115
law 31197
subst 31118 31114 31111 31196 31198
+ 31081 1
+ 5 31190
= 31200 31201
spec 22 31063 27845
spec 31202 51 31203
subst 31110 31115 31112 31199 31204
subst 31110 31112 31102 31113 31205
refl 31106
law 31207
subst 31109 31105 31102 31206 31208
+ 31082 1
+ 5 31200
= 31210 31211
spec 22 31064 27845
spec 31212 51 31213
subst 31101 31106 31103 31209 31214
subst 31101 31103 31093 31104 31215
refl 31097
law 31217
subst 31100 31096 31093 31216 31218
+ 31083 1
+ 5 31210
= 31220 31221
spec 22 31065 27845
spec 31222 51 31223
subst 31092 31097 31094 31219 31224
subst 31092 31094 31067 31095 31225
refl 31088
law 31227
subst 31091 31087 31067 31226 31228
+ 31084 1
+ 51 31220
= 31230 31231
spec 29791 31066 29792
spec 31232 51 31233
subst 31086 31088 31068 31229 31234
s 31067
= 1 31085
+ 31067 0
s 31238
+ 31084 0
s 31240
= 31241 208
add0 31067
law 31243
refl 31239
law 31245
subst 31242 31238 31067 31244 31246
addS 31067 0
law 31248
subst 31086 31239 31236 31247 31249
refl 31077
law 31251
subst 31237 31077 31236 31250 31252
= 31074 208
= 31073 1
+ 1 31053
+ 1 31256
+ 51 31257
* 328 31258
+ 5 453
+ 5 31260
+ 51 31261
* 28054 31262
= 31263 1
+ 1 31062
+ 31258 31265
+ 5 31079
+ 31262 31267
= 31268 1
+ 31257 31265
+ 51 31270
+ 31261 31267
+ 51 31272
= 31273 328
= 31272 1
+ 31256 31265
+ 1 31276
+ 31260 31267
+ 5 31278
= 31279 8
= 31278 1
+ 31053 31265
+ 1 31282
+ 453 31267
+ 5 31284
= 31285 8
+ 453 8
+ 5 31123
= 31287 31288
spec 31130 1 31131
spec 31289 31062 31290
refl 31283
law 31292
subst 31286 31282 31064 31291 31293
+ 31260 1
= 31295 31288
spec 22 31053 27845
spec 31296 31265 31297
subst 31281 31283 31065 31294 31298
refl 31277
law 31300
subst 31280 31276 31065 31299 31301
+ 31261 1
+ 5 31295
= 31303 31304
spec 22 31256 27845
spec 31305 31265 31306
subst 31275 31277 31066 31302 31307
refl 31271
law 31309
subst 31274 31270 31066 31308 31310
+ 31262 1
+ 51 31303
= 31312 31313
spec 29791 31257 29792
spec 31314 31265 31315
subst 31269 31271 31067 31311 31316
* 51 31258
* 1 31258
+ 31318 31319
* 51 31262
* 5 31262
+ 31321 31322
= 31323 1
+ 31258 31319
+ 31262 31322
= 31326 31312
= 31322 1
* 1 31257
+ 52 31329
* 5 31261
+ 27895 31331
= 31332 1
+ 1 31329
+ 5 31331
= 31335 8
= 31331 1
* 1 31256
+ 31053 31338
* 5 31260
+ 453 31340
= 31341 31123
* 5 8
+ 453 59
= 31343 31344
spec 73 1 27947
spec 31345 31053 31346
refl 31339
law 31348
subst 31342 31338 31061 31347 31349
spec 31345 31256 31346
subst 31337 31339 31062 31350 31351
refl 31334
law 31353
subst 31336 31329 31062 31352 31354
+ 1 31331
= 31332 31356
refl 31330
law 31358
subst 31357 52 1 10737 31359
subst 31333 31334 31265 31355 31360
spec 27961 31257 27962
subst 31328 31330 31265 31361 31362
refl 31325
law 31364
subst 31327 31319 31265 31363 31365
+ 1 31322
= 31323 31367
= 31321 1
* 51 31257
+ 29895 31370
* 51 31261
+ 29895 31372
= 31373 1
+ 51 31370
+ 51 31372
= 31376 328
= 31372 1
* 51 31256
+ 55 31379
* 51 31260
+ 251 31381
= 31382 1
+ 1 31379
+ 5 31381
= 31385 8
= 31381 1
* 51 31053
+ 55 31388
* 51 453
+ 251 31390
= 31391 1
+ 1 31388
+ 5 31390
= 31394 8
spec 56 31053 4252
refl 31393
law 31397
subst 31395 31388 31053 31396 31398
+ 1 31390
= 31391 31400
refl 31389
law 31402
subst 31401 55 1 6846 31403
subst 31392 31393 31256 31399 31404
spec 29262 1 29263
spec 29261 31053 31406
subst 31387 31389 31256 31405 31407
refl 31384
law 31409
subst 31386 31379 31256 31408 31410
+ 1 31381
= 31382 31412
refl 31380
law 31414
subst 31413 55 1 6846 31415
subst 31383 31384 31257 31411 31416
spec 29261 31256 31406
subst 31378 31380 31257 31417 31418
refl 31375
law 31420
subst 31377 31370 31257 31419 31421
+ 1 31372
= 31373 31423
refl 31371
law 31425
subst 31424 29895 51 29910 31426
subst 31374 31375 31258 31422 31427
spec 29917 31257 29918
subst 31369 31371 31258 31428 31429
refl 31320
law 31431
subst 31368 31318 31258 31430 31432
subst 31324 31325 31266 31366 31433
spec 28058 1 28059
spec 28057 31258 31435
subst 31264 31320 31266 31434 31436
subst 31264 31266 31067 31317 31437
* 328 31069
* 28054 31072
= 31440 28055
= 31072 1
* 328 328
* 28054 28054
= 31444 1
+ 328 31256
spec 29790 31256 30342
* 1 328
+ 29915 31448
* 51 28054
* 5 28054
+ 31450 31451
= 31452 1
+ 328 31448
+ 28054 31451
= 31455 29789
= 31451 1
+ 52 31053
+ 27895 453
+ 1 453
= 31459 31460
refl 31458
law 31462
subst 31461 52 1 10737 31463
spec 27961 1 27962
subst 31457 31458 31256 31464 31465
refl 31454
law 31467
subst 31456 31448 31256 31466 31468
+ 1 31451
= 31452 31470
= 31450 1
+ 29895 251
= 31473 1
+ 51 55
+ 51 251
= 31476 328
refl 31475
law 31478
subst 31477 55 1 6846 31479
+ 1 251
= 31473 31481
refl 29916
law 31483
subst 31482 29895 51 29910 31484
subst 31474 31475 328 31480 31485
spec 29917 1 29918
subst 31472 29916 328 31486 31487
refl 31449
law 31489
subst 31471 29915 328 31488 31490
subst 31453 31454 31446 31469 31491
spec 28057 328 31435
subst 31445 31449 31446 31492 31493
subst 31445 31446 31258 31447 31494
* 328 208
* 28054 6
= 31497 28055
refl 31496
law 31499
subst 31498 208 328 23870 31500
* 1 6
= 31072 31502
refl 31069
law 31504
subst 31503 208 328 23870 31505
subst 31442 31496 31443 31501 31506
subst 31442 31443 31258 31495 31507
refl 31439
law 31509
subst 31441 31069 31258 31508 31510
* 1 31072
= 31073 31512
refl 31070
law 31514
subst 31513 208 328 23870 31515
subst 31255 31439 31259 31511 31516
subst 31255 31259 31067 31438 31517
refl 31071
law 31519
subst 31254 31070 31067 31518 31520
subst 31076 31236 31077 31253 31521
subst 31076 31077 31068 31235 31522
subst 31075 31071 31068 31523 31520
+ 51 328
+ 51 31256
* 31525 31526
+ 51 28054
+ 51 31260
* 31528 31529
= 31530 1
+ 1 31265
+ 51 31532
+ 31526 31533
+ 5 31267
+ 51 31535
+ 31529 31536
= 31537 1
+ 31256 31533
+ 51 31539
+ 31260 31536
+ 51 31541
= 31542 328
= 31541 1
+ 31053 31533
+ 1 31545
+ 453 31536
+ 5 31547
= 31548 8
= 31547 1
+ 31053 31532
+ 51 31551
+ 453 31535
+ 51 31553
= 31554 328
= 31553 1
spec 31289 31265 31290
subst 31556 31283 31065 31294 31557
refl 31552
law 31559
subst 31555 31551 31065 31558 31560
spec 31125 31532 31132
subst 31550 31552 31093 31561 31562
refl 31546
law 31564
subst 31549 31545 31093 31563 31565
spec 31296 31533 31297
subst 31544 31546 31094 31566 31567
subst 31544 31094 31067 31095 31568
refl 31540
law 31570
subst 31543 31539 31067 31569 31571
+ 31529 1
+ 51 31295
= 31573 31574
spec 29791 31256 29792
spec 31575 31533 31576
subst 31538 31540 31068 31572 31577
* 51 31526
* 328 31526
+ 31579 31580
* 51 31529
* 28054 31529
+ 31582 31583
= 31584 1
+ 31526 31580
+ 31529 31583
= 31587 31573
= 31583 1
+ 1 31061
+ 31526 31590
+ 5 31078
+ 31529 31592
= 31593 1
+ 31256 31590
+ 51 31595
+ 31260 31592
+ 51 31597
= 31598 328
= 31597 1
+ 31053 31590
+ 1 31601
+ 453 31592
+ 5 31603
= 31604 8
spec 31289 31061 31290
refl 31602
law 31607
subst 31605 31601 31265 31606 31608
spec 31296 31590 31297
subst 31600 31602 31532 31609 31610
refl 31596
law 31612
subst 31599 31595 31532 31611 31613
spec 31575 31590 31576
subst 31594 31596 31533 31614 31615
* 1 31526
+ 31579 31617
* 5 31529
+ 31582 31619
= 31620 1
+ 31526 31617
+ 31529 31619
= 31623 31573
= 31619 1
+ 52 31338
+ 27895 31340
= 31627 1
+ 1 31338
+ 5 31340
= 31630 8
refl 31629
law 31632
subst 31631 31338 31061 31347 31633
+ 1 31340
= 31627 31635
refl 31626
law 31637
subst 31636 52 1 10737 31638
subst 31628 31629 31590 31634 31639
spec 27961 31256 27962
subst 31625 31626 31590 31640 31641
refl 31622
law 31643
subst 31624 31617 31590 31642 31644
+ 1 31619
= 31620 31646
= 31582 1
+ 29895 31379
+ 29895 31381
= 31650 1
+ 51 31379
+ 51 31381
= 31653 328
refl 31652
law 31655
subst 31654 31379 31256 31408 31656
= 31650 31412
refl 31649
law 31659
subst 31658 29895 51 29910 31660
subst 31651 31652 31526 31657 31661
spec 29917 31256 29918
subst 31648 31649 31526 31662 31663
refl 31618
law 31665
subst 31647 31579 31526 31664 31666
subst 31621 31622 31591 31645 31667
spec 28057 31526 31435
subst 31589 31618 31591 31668 31669
subst 31589 31591 31533 31616 31670
refl 31586
law 31672
subst 31588 31580 31533 31671 31673
+ 1 31583
= 31584 31675
refl 31581
law 31677
subst 31676 31579 31526 31664 31678
subst 31585 31586 31534 31674 31679
* 31528 1
+ 55 28055
= 31681 31682
spec 28058 328 28059
spec 31683 31526 31684
subst 31531 31581 31534 31680 31685
subst 31531 31534 31068 31578 31686
* 208 1
s 31688
* 31525 31689
* 31528 31058
= 31691 31681
= 31058 1
+ 31256 51
+ 31260 51
= 31695 1
+ 51 31053
+ 1 31697
spec 29294 31053 29296
+ 31053 51
+ 1 31700
+ 453 51
+ 5 31702
= 31703 8
= 31123 31460
spec 15 31053 4252
spec 31705 51 31706
refl 31701
law 31708
subst 31704 31700 31697 31707 31709
spec 31296 51 31297
subst 31696 31701 31698 31710 31711
subst 31696 31698 31526 31699 31712
s 31256
= 1 31695
+ 31256 0
s 31716
+ 31260 0
s 31718
= 31719 208
add0 31256
law 31721
refl 31717
law 31723
subst 31720 31716 31256 31722 31724
addS 31256 0
law 31726
subst 31696 31717 31714 31725 31727
refl 31694
law 31729
subst 31715 31694 31714 31728 31730
= 31058 208
= 31057 1
* 328 1
* 28054 5
= 31735 1
+ 55 31053
+ 251 453
= 31738 31460
refl 31737
law 31740
subst 31739 55 1 6846 31741
spec 28057 1 31435
subst 31736 31737 31256 31742 31743
= 31057 64
refl 31688
law 31746
subst 31745 208 328 23870 31747
subst 31733 31734 31256 31744 31748
refl 31689
law 31750
subst 31732 31688 31256 31749 31751
subst 31693 31714 31694 31731 31752
subst 31693 31694 31526 31713 31753
refl 31690
law 31755
subst 31692 31689 31526 31754 31756
* 1 31058
= 31059 31758
s 208
= 24899 1
+ 328 51
+ 28054 51
= 31763 1
+ 51 23843
+ 51 23846
= 31766 328
refl 31765
law 31768
subst 31767 23843 328 23845 31769
spec 29790 51 30342
subst 31764 31765 31525 31770 31771
s 328
= 1 31763
+ 328 0
s 31775
+ 28054 0
s 31777
= 31778 208
add0 328
law 31780
refl 31776
law 31782
subst 31779 31775 328 31781 31783
addS 328 0
law 31785
subst 31764 31776 31773 31784 31786
refl 31762
law 31788
subst 31774 31762 31773 31787 31789
= 24899 208
refl 31760
law 31792
subst 31791 208 328 23870 31793
subst 31761 31773 31762 31790 31794
subst 31761 31762 31525 31772 31795
* 31760 31689
refl 31797
law 31798
subst 31759 31760 31525 31796 31799
subst 31060 31690 31527 31757 31800
subst 31060 31527 31068 31687 31801
subst 31060 31068 31071 31524 31802
subst 31056 208 5 23334 31803
mp 31049 31050 31804
intro 31805
mp 31046 4252 31806
intro 31807
gen 31808
mp 211 23327 31809
intro 31810
dne 31811
intro 31812
gen 31813
mp 461 31040 31814
intro 31815
spec 213 1 4252
mp 207 31817 18926
intro 31818
gen 31819
mp 452 31816 31820
intro 31821
imp 439 89
all 31823
= 26553 17
imp 31825 89
all 31826
imp 31827 89
imp 31828 89
imp 720 31829
imp 31830 89
imp 31831 89
all 31832
imp 31833 89
* 208 5
spec 429 31835 4252
spec 31834 17 31836
imp 728 89
all 31838
imp 31839 89
spec 31838 1 4252
imp 26560 728
* 490 1
+ 31843 5
= 31844 621
imp 31845 89
all 31846
imp 31847 89
imp 31848 89
imp 24396 31849
imp 31850 89
imp 31851 24405
all 31852
= 432 628
imp 31854 89
all 31855
imp 31856 89
imp 31857 89
imp 275 31858
imp 31859 89
= 628 277
imp 31861 89
all 31862
imp 31863 89
imp 31864 89
imp 275 31865
imp 31866 89
imp 31860 31867
all 31868
all 31869
spec 443 127 4252
spec 31870 17 31871
spec 31853 5 31872
spec 31842 1 31873
mp 439 31874 4252
mp 284 31841 31875
intro 31876
mp 31840 4252 31877
intro 31878
gen 31879
mp 31824 31837 31880
intro 31881
dne 31882
gen 31883
gen 31884
gen 31885
mp 450 31822 31886
intro 31887
mp 438 4252 26699
intro 31889
dne 31890
mp 275 4252 31891
mp 436 4252 4252
intro 31893
intro 31894
mp 438 4252 31895
intro 31896
dne 31897
spec 573 1 4252
= 1 26712
subst 31900 432 142 4252 26720
subst 4338 432 277 26721 31901
mp 278 31899 31902
intro 31903
mp 575 4252 31904
intro 31905
gen 31906
mp 435 31898 31907
intro 31908
dne 31909
mp 281 31892 31910
intro 31911
intro 31912
gen 31913
gen 31914
gen 31915
gen 31916
mp 444 31888 31917
intro 31918
= 418 183
imp 31920 89
all 31921
imp 31922 89
imp 31923 89
imp 416 31924
imp 31925 89
imp 31926 89
all 31927
imp 31928 89
imp 428 31929
all 31930
= 23339 0
imp 31932 89
all 31933
imp 31934 89
imp 31935 89
imp 23338 31936
imp 31937 89
imp 31938 89
all 31939
imp 31940 89
ind 428
+ 58 0
= 31943 0
imp 31944 89
all 31945
imp 31946 89
imp 31947 89
imp 356 31948
imp 31949 89
spec 31939 0 4252
mp 356 4252 30291
* 208 0
+ 31953 0
= 31954 0
spec 31945 0 4252
* 6 0
+ 31957 0
= 31958 1
mul0 208
law 31960
add0 31953
law 31962
subst 31959 31953 0 31961 31963
mp 31955 31956 31964
intro 31965
mp 31947 31952 31966
intro 31967
mp 31950 31951 31968
intro 31969
mp 31941 31942 31970
+ 675 5
= 31972 412
imp 31973 89
all 31974
imp 31975 89
imp 31976 89
imp 16348 31977
imp 31978 89
imp 31979 89
all 31980
imp 31981 89
mp 422 4252 4252
intro 31983
intro 31984
mp 424 4252 31985
intro 31986
dne 31987
+ 26750 5
= 31989 322
imp 31990 89
all 31991
imp 31992 89
imp 31993 89
imp 23365 31994
imp 31995 89
imp 31996 89
all 31997
imp 31998 89
= 6 412
imp 32000 89
= 24609 322
imp 32002 89
all 32003
imp 32004 89
+ 675 183
= 32006 412
imp 32007 89
all 32008
imp 32009 89
imp 32010 89
imp 32005 32011
imp 32012 89
spec 31997 6 4252
imp 30321 89
= 24614 5
imp 32016 89
all 32017
imp 32018 89
imp 32015 32019
imp 16364 32020
spec 225 6 4252
spec 32021 412 32022
mp 25899 32023 4252
mp 32001 32024 4252
mp 32005 4252 32025
+ 417 6
= 32027 183
spec 32008 1 4252
+ 672 183
= 32030 1
s 418
s 26742
= 32033 208
refl 32032
law 32035
subst 32034 418 17 4252 32036
addS 417 5
law 32038
subst 32031 32032 183 32037 32039
mp 32028 32029 32040
intro 32041
mp 32010 32026 32042
intro 32043
mp 32013 32014 32044
intro 32045
mp 31999 4252 32046
intro 32047
+ 675 0
= 32049 412
imp 32050 89
all 32051
imp 32052 89
imp 32053 89
imp 21727 32054
imp 32055 89
spec 31997 0 4252
spec 356 127 4252
mp 21727 4252 32058
* 412 208
+ 32060 0
= 32061 183
spec 32051 208 4252
+ 27160 0
= 32064 1
+ 417 412
= 27005 1
+ 64 1
+ 64 183
= 32068 32069
= 1 322
= 1 183
refl 6
law 32073
subst 32072 6 412 4252 32074
refl 412
law 32076
subst 32071 412 6 32075 32077
+ 58 6
refl 32079
law 32080
subst 32070 6 412 32078 32081
subst 32067 32027 183 32040 32082
mulS 412 1
law 32084
add0 32060
law 32086
subst 32065 32060 32066 32085 32087
subst 32065 32066 183 32083 32088
mp 32062 32063 32089
intro 32090
mp 32053 32059 32091
intro 32092
mp 32056 32057 32093
intro 32094
mp 31999 4252 32095
intro 32096
mp 32001 32048 32097
intro 32098
dne 32099
mp 31999 4252 32100
intro 32101
gen 32102
mp 421 31988 32103
intro 32104
dne 32105
intro 32106
mp 424 4252 26896
intro 32108
dne 32109
mp 416 32107 32110
mp 31982 4252 32111
intro 32112
gen 32113
mp 427 4252 32114
intro 32115
dne 32116
intro 32117
gen 32118
mp 31931 31971 32119
gen 32120
mp 430 31919 32121
intro 32122
= 8 412
imp 32124 89
all 32125
imp 32126 89
imp 32127 397
imp 361 32128
all 32129
imp 32130 401
imp 32131 89
imp 32132 89
imp 361 32133
imp 32134 89
imp 32135 89
all 32136
imp 32137 89
imp 409 32138
all 32139
imp 1915 397
imp 361 32141
all 32142
imp 32143 215
imp 32144 89
imp 32145 89
imp 361 32146
imp 32147 89
imp 32148 89
all 32149
imp 32150 89
ind 409
= 59 183
imp 32153 89
all 32154
imp 32155 89
imp 1915 32156
imp 361 32157
all 32158
imp 117 89
imp 32159 32160
imp 32161 89
imp 32162 89
imp 356 32163
imp 32164 89
spec 32149 208 4252
= 328 0
imp 32167 89
all 32168
imp 32169 89
spec 196 0 4252
spec 10712 1 10713
spec 10711 0 32172
mp 361 32173 4252
mp 1915 32174 4252
mp 32170 32171 32175
intro 32176
dne 32177
intro 32178
intro 32179
gen 32180
mp 32159 4252 32181
mp 117 32182 26535
intro 32183
mp 32162 31952 32184
intro 32185
mp 32165 32166 32186
intro 32187
mp 32151 32152 32188
= 8 322
imp 32190 89
all 32191
imp 32192 89
imp 32193 397
imp 361 32194
all 32195
imp 739 89
imp 32196 32197
imp 32198 89
imp 32199 89
imp 361 32200
imp 32201 89
imp 32202 89
all 32203
imp 32204 89
* 5 183
= 328 32206
imp 32207 89
all 32208
imp 32209 89
* 17 412
= 59 32211
imp 32212 89
all 32213
imp 32214 89
imp 32127 32215
imp 361 32216
all 32217
= 128 32206
imp 32219 89
all 32220
imp 32221 89
imp 32222 89
imp 32218 32223
imp 32224 89
imp 32225 89
imp 32210 32226
imp 32227 89
spec 32203 31502 4252
spec 367 6 22625
mp 361 32230 4252
spec 356 5 4252
mp 18946 32231 32232
mp 32210 4252 32233
imp 32072 89
spec 15723 183 15725
imp 477 525
imp 361 32237
spec 32238 1 4252
mp 361 32239 4252
spec 246 17 16349
spec 224 183 29623
mp 32127 32242 4252
mp 32235 32243 4252
mp 416 32241 32244
mp 393 32240 32245
mp 397 32236 32246
mp 32215 4252 32247
intro 32248
= 64 32206
spec 32213 5 4252
= 1405 32211
subst 3183 1 183 4252 7605
* 1 412
= 417 32254
spec 66 183 4252
spec 32255 5 32256
subst 32252 183 1 32253 32257
mp 32250 32251 32258
intro 32259
mp 32215 4252 32260
intro 32261
mp 32235 32249 32262
intro 32263
dne 32264
intro 32265
intro 32266
gen 32267
mp 32218 4252 32268
= 8 32206
imp 32270 89
all 32271
imp 32272 89
spec 10879 1 10880
spec 27384 31502 32274
mp 136 32275 4252
spec 388 1 4252
spec 387 6 32277
mp 18946 32278 32232
mp 32273 32276 32279
mp 32222 32269 32280
intro 32281
mp 32225 32234 32282
intro 32283
mp 32228 32229 32284
intro 32285
intro 32286
mp 136 4252 4252
intro 32288
intro 32289
mp 402 4252 32290
intro 32291
dne 32292
mp 136 32287 32293
intro 32294
mp 400 4252 4252
intro 32296
intro 32297
mp 402 4252 32298
intro 32299
dne 32300
mp 400 32295 32301
intro 32302
mp 403 4252 4252
intro 32304
intro 32305
mp 405 4252 32306
intro 32307
dne 32308
mp 403 32303 32309
intro 32310
mp 405 4252 25865
intro 32312
dne 32313
mp 361 32311 32314
intro 32315
mp 406 32316 4252
mp 32205 4252 32317
intro 32318
gen 32319
mp 408 4252 32320
intro 32321
dne 32322
intro 32323
gen 32324
mp 32140 32189 32325
gen 32326
mp 411 32123 32327
intro 32328
+ 15738 1
= 32330 69
imp 32331 89
all 32332
imp 32333 89
= 25 15738
imp 32335 89
all 32336
imp 32337 89
= 128 28683
imp 32339 89
all 32340
imp 32341 89
+ 28683 1
= 32343 5
imp 32344 89
all 32345
imp 32346 89
imp 32347 136
imp 32342 32348
spec 27385 27895 27386
spec 32349 59 32350
= 5 27895
imp 1468 136
spec 125 5 4252
spec 32353 27895 32354
= 1 15738
refl 27895
law 32357
subst 32356 27895 5 20821 32358
mp 32352 32355 32359
mp 32338 32351 32360
= 32343 163
imp 32362 89
all 32363
imp 32364 89
imp 361 32365
imp 16233 32366
= 162 1461
imp 32368 89
all 32369
imp 32370 89
imp 123 32371
imp 27428 32372
all 32373
= 16773 163
imp 32375 89
all 32376
imp 32377 89
imp 123 32378
imp 19152 32379
all 32380
all 32381
spec 172 5 4252
spec 32382 5 32383
spec 32374 51 32384
spec 32367 1 32385
mp 16229 32386 16255
mp 361 32387 4252
mp 32334 32361 32388
intro 32389
gen 32390
gen 32391
mp 389 32329 32392
intro 32393
= 1006 462
imp 32395 89
all 32396
imp 32397 89
* 127 64
= 32399 69
spec 32396 64 4252
* 142 10367
= 32402 1
* 370 5
* 1461 17
= 32405 1405
refl 32404
law 32407
subst 32406 370 17 4252 32408
= 1 32405
spec 12338 5 15275
subst 32410 32404 32399 32411 32408
subst 32403 32404 69 32409 32412
mp 32400 32401 32413
intro 32414
mp 32398 4252 32415
intro 32416
gen 32417
mp 373 4252 32418
intro 32419
dne 32420
intro 32421
gen 32422
gen 32423
gen 32424
mp 382 32394 32425
intro 32426
+ 29895 1
= 32428 69
imp 32429 89
all 32430
imp 32431 89
= 328 29895
imp 32433 89
all 32434
imp 32435 89
= 32428 5
imp 32437 89
all 32438
imp 32439 89
imp 32440 361
imp 32436 32441
spec 10712 29895 10713
spec 32442 59 32443
= 51 29895
imp 10744 361
spec 125 51 4252
spec 32446 29895 32447
= 1 29895
refl 29895
law 32450
subst 32449 29895 51 29910 32451
mp 32445 32448 32452
mp 32436 32444 32453
= 32428 163
imp 32455 89
all 32456
imp 32457 89
imp 361 32458
imp 602 32459
= 27439 1461
imp 32461 89
all 32462
imp 32463 89
imp 123 32464
imp 473 32465
all 32466
spec 27454 5 27455
spec 32467 51 32468
spec 32460 1 32469
mp 332 32470 4252
mp 361 32471 4252
mp 32432 32454 32472
intro 32473
intro 32474
gen 32475
gen 32476
mp 369 32427 32477
intro 32478
gen 18954
mp 357 32479 32480
intro 32481
imp 3183 89
spec 224 5 29623
mp 219 32484 18714
spec 32353 1 32354
subst 3183 1 5 4252 7605
mp 119 32486 32487
mp 123 4252 32488
intro 32489
mp 32483 32485 32490
intro 32491
gen 32492
gen 32493
mp 352 32482 32494
intro 32495
+ 30399 1
= 32497 163
imp 32498 89
all 32499
imp 32500 89
= 334 30399
imp 32502 89
all 32503
imp 32504 89
= 1629 25568
imp 32506 89
all 32507
imp 32508 89
+ 25568 1
= 32510 5
imp 32511 89
all 32512
imp 32513 89
= 1629 5
imp 32515 89
all 32516
imp 32517 89
imp 32514 32518
imp 32509 32519
= 20923 17
imp 32521 89
all 32522
imp 32523 89
= 20923 5
imp 32525 89
all 32526
imp 32527 89
imp 123 32528
imp 32524 32529
all 32530
spec 140 29736 4252
spec 32531 6749 32532
spec 32520 70 32533
+ 161 51
+ 32535 1
= 32536 30399
imp 32537 89
all 32538
imp 32539 89
= 334 32535
imp 32541 89
all 32542
imp 32543 89
+ 1627 51
= 1629 32545
imp 32546 89
all 32547
imp 32548 89
+ 32545 1
= 32550 5
imp 32551 89
all 32552
imp 32553 89
imp 32554 32518
imp 32549 32555
+ 163 51
spec 32531 32557 32532
spec 32556 6749 32558
= 29736 32557
= 333 1
imp 32561 32518
spec 125 29736 4252
spec 32562 32557 32563
= 1 32535
= 32535 1
spec 30588 51 30589
= 32535 23843
refl 32557
law 32569
subst 32568 163 15194 20328 32570
subst 32566 29942 29756 32567 32571
subst 32565 32557 29756 32572 32570
s 15194
+ 2198 51
= 1 32575
= 32575 1
+ 2198 0
s 32578
= 32579 208
add0 15194
law 32581
refl 29947
law 32583
subst 32580 29946 15194 32582 32584
addS 15194 0
law 32586
subst 32577 29947 32574 32585 32587
refl 29942
law 32589
subst 32576 29942 32574 32588 32590
= 333 208
refl 29736
law 32593
subst 32592 163 15194 20328 32594
subst 32561 32574 29942 32591 32595
subst 32561 29942 29756 32567 32596
subst 32561 29756 32557 32573 32597
mp 32560 32564 32598
mp 32544 32559 32599
+ 161 17
+ 32601 1
= 32602 30399
imp 32603 89
all 32604
imp 32605 89
= 32536 32601
imp 32607 89
all 32608
imp 32609 89
+ 1627 127
= 32550 32611
imp 32612 89
all 32613
imp 32614 89
+ 32611 1
= 32616 5
imp 32617 89
all 32618
imp 32619 89
imp 32620 32554
imp 32615 32621
+ 8186 51
+ 32623 1
= 32624 17
imp 32625 89
all 32626
imp 32627 89
= 32624 5
imp 32629 89
all 32630
imp 32631 89
imp 123 32632
imp 32628 32633
all 32634
+ 163 5
spec 140 32557 4252
spec 32635 32636 32637
spec 32622 6749 32638
= 162 161
imp 32640 89
all 32641
imp 32642 89
= 21632 1627
imp 32644 89
all 32645
imp 32646 89
+ 1627 5
= 32550 32648
imp 32649 89
all 32650
imp 32651 89
imp 361 32652
imp 32647 32653
= 8187 8186
imp 32655 89
all 32656
imp 32657 89
+ 8186 17
+ 32659 1
+ 8186 5
= 32660 32661
imp 32662 89
all 32663
imp 32664 89
imp 123 32665
imp 32658 32666
all 32667
* 628 285
+ 32669 1
= 32670 127
imp 32671 89
all 32672
imp 32673 89
+ 32669 17
+ 32675 1
= 32676 150
imp 32677 89
all 32678
imp 32679 89
imp 123 32680
imp 32674 32681
all 32682
all 32683
spec 159 163 4252
spec 32684 163 32685
spec 32668 51 32686
spec 32654 5 32687
spec 107 163 4252
mp 32643 32688 32689
mp 332 32690 4252
mp 32610 32639 32691
= 32636 6749
= 32601 1
imp 32694 32620
spec 125 32636 4252
spec 32695 6749 32696
= 1 30399
subst 32698 6749 30712 30862 30860
+ 15194 5
spec 30588 5 30589
= 32601 42
refl 32636
law 32703
subst 32702 163 15194 20328 32704
subst 32694 32700 30712 32701 32705
subst 32694 30712 6749 32699 32706
mp 32693 32697 32707
mp 32606 32692 32708
mp 32540 32600 32709
mp 32505 32534 32710
= 3719 142
imp 32712 89
all 32713
imp 32714 89
= 32510 1461
imp 32716 89
all 32717
imp 32718 89
imp 136 32719
imp 32715 32720
= 3102 285
imp 32722 89
all 32723
imp 32724 89
= 27115 2012
imp 32726 89
all 32727
imp 32728 89
imp 123 32729
imp 32725 32730
all 32731
= 27187 163
imp 32733 89
all 32734
imp 32735 89
imp 123 32736
imp 20003 32737
all 32738
all 32739
spec 172 412 4252
spec 32740 17 32741
spec 32732 5 32742
spec 32721 1 32743
mp 327 32744 4252
mp 123 32745 4252
mp 32501 32711 32746
intro 32747
intro 32748
intro 32749
gen 32750
gen 32751
gen 32752
gen 32753
mp 345 32496 32754
intro 32755
= 51 258
imp 32757 89
all 32758
imp 32759 89
imp 32760 89
imp 256 32761
imp 32762 89
= 51 277
imp 32764 89
all 32765
imp 32766 89
imp 32767 89
imp 275 32768
imp 32769 89
s 11146
+ 32771 1
= 32772 291
imp 32773 89
all 32774
imp 32775 89
+ 296 11146
= 51 32777
imp 32778 89
all 32779
imp 32780 89
imp 32781 89
imp 32776 32782
imp 32783 89
imp 32770 32784
imp 269 32785
all 32786
all 32787
imp 32763 89
imp 32788 32789
imp 32790 89
imp 32791 89
imp 32763 32792
imp 32793 89
imp 32794 89
all 32795
imp 32796 89
spec 318 51 4252
s 29895
= 250 32799
imp 32800 89
all 32801
imp 32802 89
* 1 32799
+ 32804 51
= 51 32805
imp 32806 89
all 32807
imp 32808 89
imp 32809 89
imp 32803 32810
imp 32811 89
* 183 51
s 32813
= 7 32814
imp 32815 89
all 32816
imp 32817 89
* 1 32814
+ 32819 5
= 51 32820
imp 32821 89
all 32822
imp 32823 89
imp 32824 89
imp 32818 32825
imp 32826 89
+ 32574 1
* 289 51
s 32829
= 32828 32830
imp 32831 89
all 32832
imp 32833 89
* 1 32830
+ 32835 15194
= 51 32836
imp 32837 89
all 32838
imp 32839 89
imp 32840 89
imp 32834 32841
imp 32842 89
imp 32827 32843
imp 269 32844
all 32845
all 32846
imp 32812 89
imp 32847 32848
imp 32849 89
imp 32850 89
imp 32812 32851
imp 32852 89
spec 32795 51 4252
+ 249 0
= 32855 32799
spec 32801 0 4252
= 32855 1
+ 51 51
= 1 32799
= 32799 1
= 1 32859
= 32859 1
+ 51 0
s 32864
= 32865 208
add0 51
law 32867
refl 32865
law 32869
subst 32866 32864 51 32868 32870
addS 51 0
law 32872
subst 32863 32865 249 32871 32873
refl 32859
law 32875
subst 32862 32859 249 32874 32876
= 32799 208
refl 32799
law 32879
subst 32878 29895 51 29910 32880
subst 32861 249 32859 32877 32881
subst 32860 32799 32859 32882 32880
+ 32859 0
add0 32859
law 32885
= 32855 21579
refl 32855
law 32888
subst 32887 249 32859 32877 32889
subst 32858 32884 32859 32886 32890
subst 32858 32859 32799 32883 32891
mp 32856 32857 32892
intro 32893
mp 32803 4252 32894
* 0 32799
+ 32896 51
= 51 32897
spec 32807 0 4252
= 1 32897
= 32897 1
+ 0 51
spec 3 51 4252
= 32897 23843
= 32896 1
* 0 32859
spec 49 32859 4252
= 32896 48
refl 32896
law 32909
subst 32908 32799 32859 32882 32910
subst 32905 32906 0 32907 32911
refl 32897
law 32913
subst 32904 32896 0 32912 32914
subst 32901 32902 51 32903 32915
subst 32900 32897 51 32916 32914
mp 32898 32899 32917
intro 32918
mp 32809 32895 32919
intro 32920
mp 32812 4252 32921
mp 32847 4252 25955
mp 32812 32923 32921
intro 32924
mp 32850 32922 32925
intro 32926
mp 32853 32854 32927
intro 32928
mp 32797 32798 32929
intro 32930
gen 32931
mp 321 32756 32932
intro 32933
+ 21076 1
= 32935 23846
imp 32936 89
all 32937
imp 32938 89
= 18482 18
imp 32940 89
all 32941
imp 32942 89
imp 32943 1729
all 32944
spec 181 5 4252
spec 32945 1 32946
spec 179 51 32947
= 184 23846
imp 32949 89
all 32950
imp 32951 89
= 32935 183
imp 32953 89
all 32954
imp 32955 89
+ 21078 1
= 32957 412
imp 32958 89
all 32959
imp 32960 89
= 32957 5
imp 32962 89
all 32963
imp 32964 89
imp 16364 32965
imp 32961 32966
+ 21115 1
= 32968 17
imp 32969 89
all 32970
imp 32971 89
= 32968 5
imp 32973 89
all 32974
imp 32975 89
imp 123 32976
imp 32972 32977
all 32978
spec 140 23846 4252
spec 32979 6 32980
spec 32967 23843 32981
= 23846 6
imp 30324 32965
spec 125 23846 4252
spec 32984 6 32985
subst 32072 6 28054 30335 32074
subst 30324 28054 6 32987 30322
mp 32983 32986 32988
mp 32956 32982 32989
= 7 23846
imp 32991 89
all 32992
imp 32993 89
imp 201 16364
imp 21781 32995
spec 22858 208 22859
spec 32996 23843 32997
mp 188 32998 4252
= 208 23843
spec 23838 23843 23839
subst 23847 23843 328 23845 23861
subst 23837 328 23843 33002 23870
mp 33000 33001 33003
mp 32994 32999 33004
mp 32952 32990 33005
mp 32939 32948 33006
intro 33007
gen 33008
gen 33009
mp 248 32934 33010
intro 33011
imp 132 89
= 236 235
= 235 9970
imp 33015 16413
imp 30296 33016
imp 1729 9972
all 33018
spec 241 5 4252
spec 33019 17 33020
spec 33017 1 33021
imp 32197 477
spec 221 17 4252
spec 33023 5 33024
mp 33013 33025 4252
mp 488 33022 33026
* 127 6
= 1 33028
refl 235
law 33030
subst 33029 235 236 4252 33031
mp 33014 33027 33032
subst 1037 5 17 33033 6839
mp 37 4252 33034
intro 33035
= 9970 235
imp 33037 21630
imp 147 33038
* 142 208
= 33040 236
imp 33041 7022
imp 10872 33042
all 33043
spec 241 17 4252
spec 33044 5 33045
spec 33039 1 33046
mp 132 33047 4252
mp 237 33048 4252
mp 37 4252 33049
intro 33050
mp 33013 33036 33051
intro 33052
dne 33053
intro 33054
gen 33055
gen 33056
gen 33057
mp 245 33012 33058
intro 33059
= 31502 0
= 142 143
= 1 28068
refl 16724
law 33064
subst 33063 16724 127 16726 33065
subst 33062 0 1 10724 33066
subst 4538 128 17 4252 33067
intro 33068
= 32068 0
= 28521 0
imp 33071 206
spec 233 64 4252
spec 33072 1 33073
+ 10367 5
= 33075 1
= 1 32206
mulS 1 5
law 33078
refl 31502
law 33080
subst 33077 31502 32068 33079 33081
subst 33076 31502 0 4252 33082
mp 33070 33074 33083
mp 206 33069 33084
intro 33085
+ 33028 31502
+ 33028 0
= 33087 33088
+ 1 32206
= 33090 21579
= 32206 0
imp 33091 33092
+ 1 32211
= 33094 13
= 32211 5
imp 33095 33096
all 33097
spec 46 31502 4252
spec 33098 0 33099
spec 33093 33028 33100
* 142 183
+ 33102 32206
= 33103 1
* 128 6
* 18346 183
= 33106 1
* 17 6
* 127 183
= 33109 1
+ 33102 0
= 1 33111
add0 33028
law 33113
refl 33088
law 33115
subst 33112 33088 33028 33114 33116
= 1 33102
refl 33028
law 33119
subst 33118 33028 33108 4252 33120
subst 33110 33028 33088 33117 33121
* 1 183
= 33106 33123
refl 33105
law 33125
subst 33124 128 17 4252 33126
subst 33107 33108 33088 33122 33127
+ 15194 127
+ 64 33129
+ 1 33130
= 1 33106
* 18003 28054
+ 5 142
* 33134 21056
= 33135 1
+ 1 64
+ 33137 33129
+ 30565 1
+ 5 28521
= 33139 33140
spec 22 64 27845
spec 33141 33129 33142
* 1 28054
* 127 28054
+ 33144 33145
* 5 21056
* 142 21056
+ 33147 33148
= 33149 1
+ 33137 33145
+ 30565 33148
= 33152 33139
= 33148 1
+ 127 15194
spec 17604 15194 17605
+ 28683 163
+ 15770 161
= 33158 1
+ 127 163
+ 142 161
= 33161 143
refl 33160
law 33163
subst 33162 163 15194 20328 33164
= 33158 30850
spec 53 127 4252
refl 33157
law 33168
subst 33166 28683 127 33167 33169
subst 33159 33160 33155 33165 33170
* 142 328
+ 15770 1006
= 33172 33173
spec 30635 51 30636
spec 33174 5 33175
subst 33154 33157 33155 33171 33176
subst 33154 33155 33129 33156 33177
refl 33151
law 33179
subst 33153 33145 33129 33178 33180
+ 1 33148
= 33149 33182
= 33147 1
+ 52 64
+ 27895 10367
+ 1 10367
= 33186 33187
refl 33185
law 33189
subst 33188 52 1 10737 33190
spec 27961 5 27962
subst 33184 33185 33137 33191 33192
refl 33146
law 33194
subst 33183 33144 33137 33193 33195
subst 33150 33151 33138 33181 33196
* 33134 1
+ 59 1006
= 33198 33199
spec 79 127 27972
spec 33200 28054 33201
subst 33136 33146 33138 33197 33202
subst 33136 33138 33131 33143 33203
* 18003 6
* 33134 183
= 33206 33198
refl 33205
law 33208
subst 33207 6 28054 30335 33209
spec 17604 1 17605
subst 33124 128 18003 33211 33126
subst 33107 33205 33133 33210 33212
subst 33107 33133 33131 33204 33213
subst 33132 33105 33131 33214 33126
+ 33129 33137
+ 2198 142
+ 33217 30565
= 33218 1
+ 64 127
+ 1 33220
+ 15194 33221
+ 10367 142
+ 5 33223
+ 2198 33224
= 33225 1
+ 15194 33220
+ 1 33227
+ 2198 33223
+ 5 33229
= 33230 8
+ 2198 28521
+ 10367 29776
= 33232 33233
spec 30742 64 30743
spec 33234 127 33235
refl 33228
law 33237
subst 33231 33227 33130 33236 33238
spec 30742 1 30743
spec 29778 33220 33240
subst 33226 33228 33131 33239 33241
+ 127 33137
+ 15194 33243
+ 142 30565
+ 2198 33245
= 33246 29776
= 33245 1
+ 127 64
+ 1 33249
+ 142 10367
+ 5 33251
= 33252 8
spec 17604 64 17605
refl 33250
law 33255
subst 33253 33249 33220 33254 33256
spec 21110 64 28301
subst 33248 33250 33221 33257 33258
refl 33244
law 33260
subst 33247 33243 33221 33259 33261
+ 33217 1
+ 2198 143
= 33263 33264
+ 901 5
+ 33266 1
= 33267 30738
all 33268
spec 23 15194 4252
spec 33269 127 33270
spec 33265 33137 33271
subst 33219 33244 33222 33262 33272
subst 33219 33222 33131 33242 33273
+ 33129 31502
+ 33217 32206
= 33276 33263
= 32206 1
= 32206 59
subst 33279 6 28054 30335 33081
subst 33278 33144 33137 33193 33280
refl 33275
law 33282
subst 33277 31502 33137 33281 33283
= 33103 33090
= 33102 1
= 33102 1006
subst 33287 6 28054 30335 33120
subst 33286 33145 33129 33178 33288
refl 33087
law 33290
subst 33285 33028 33129 33289 33291
subst 33104 33275 33216 33284 33292
subst 33104 33216 33131 33274 33293
subst 33104 33131 33105 33215 33294
subst 33104 33105 33088 33128 33295
mp 33089 33101 33296
mp 33061 33086 33297
mp 21630 4252 33298
intro 33299
gen 33300
mp 131 4252 33301
intro 33302
dne 33303
intro 33304
intro 33305
gen 33306
gen 33307
gen 33308
mp 242 33060 33309
intro 33310
+ 5 208
= 33312 0
= 208 0
imp 33313 33314
imp 232 33315
all 33316
= 21579 0
imp 33318 1762
ind 232
mp 33319 33320 7137
= 9 0
nz 8
law 33323
s 18
= 33325 1
+ 17 6
= 1 33327
addS 5 1
law 33329
refl 33312
law 33331
subst 33328 33312 9 33330 33332
subst 33326 33312 0 4252 33333
mp 33322 33324 33334
intro 33335
dne 33336
intro 33337
intro 33338
gen 33339
mp 33317 33321 33340
gen 33341
mp 234 33311 33342
intro 33343
spec 22858 1 22859
spec 16366 5 33345
spec 24886 1 24887
mp 123 33347 4252
mp 202 33348 4252
mp 201 33346 33349
mp 219 33350 4252
mp 25936 25937 33351
intro 33352
dne 33353
intro 33354
intro 33355
gen 33356
gen 33357
mp 230 33344 33358
intro 33359
mp 207 31817 4252
spec 325 1 4252
+ 322 5
= 33363 1
= 1 148
refl 150
law 33366
subst 33365 150 17 4252 33367
subst 1260 17 150 33368 10207
= 33363 143
+ 51 18003
+ 127 208
+ 142 6
= 1 33373
= 33373 1
+ 142 28054
= 33376 1
+ 51 18346
= 33378 328
refl 21106
law 33380
subst 33379 128 18003 33211 33381
+ 142 328
+ 51 143
= 33383 33384
spec 28293 51 28294
spec 33385 1 33386
subst 33377 21106 33371 33382 33387
= 33373 143
refl 33372
law 33390
subst 33389 208 328 23870 33391
subst 33375 21105 33371 33388 33392
subst 33374 33372 33371 33393 33391
+ 21058 1
+ 21103 5
= 33396 1
+ 21103 1
= 33398 33384
spec 29791 127 29792
spec 33399 1 33400
subst 33397 21106 33371 33382 33401
= 33363 13
refl 769
law 33404
subst 33403 412 21058 28843 33405
subst 33364 33395 33371 33402 33406
subst 33364 33371 33372 33394 33407
subst 33370 208 5 23334 33408
subst 33364 150 17 33369 33409
mp 16357 33362 33410
intro 33411
mp 327 4252 33412
intro 33413
gen 33414
mp 211 33361 33415
intro 33416
dne 33417
mp 16360 4252 33418
intro 33419
= 127 128
subst 33421 0 1 10724 20832
subst 3387 25 5 4252 33422
mp 37 4252 33423
intro 33424
dne 33425
mp 16360 4252 33426
intro 33427
mp 207 33420 33428
intro 33429
dne 33430
mp 16360 4252 33431
intro 33432
gen 33433
mp 122 4252 33434
intro 33435
dne 33436
intro 33437
intro 33438
gen 33439
gen 33440
mp 226 33360 33441
intro 33442
imp 201 89
= 8 183
imp 33445 89
all 33446
imp 33447 89
imp 33444 33448
all 33449
imp 221 33450
all 33451
imp 112 89
imp 33453 1915
all 33454
ind 221
mp 112 4252 10894
intro 33457
dne 33458
intro 33459
gen 33460
mp 33455 33456 33461
spec 190 1 4252
spec 189 17 33463
spec 33023 1 4252
imp 739 21753
spec 190 17 4252
spec 33466 1 33467
mp 136 33468 4252
subst 21731 208 5 23334 33469
mp 16360 4252 33470
intro 33471
mp 401 33465 33472
mp 393 33464 33473
subst 32193 208 5 23334 33474
mp 16264 4252 33475
intro 33476
gen 33477
mp 211 33361 33478
intro 33479
dne 33480
mp 33448 4252 33481
intro 33482
spec 112 6 4252
subst 32127 0 1 10724 33484
mp 33448 4252 33485
intro 33486
mp 207 33483 33487
intro 33488
dne 33489
intro 33490
gen 33491
intro 33492
gen 33493
mp 33452 33462 33494
mp 222 33443 33495
intro 33496
imp 33314 89
= 6 208
imp 33499 89
all 33500
imp 33501 89
imp 33498 33502
imp 213 33503
all 33504
= 0 208
imp 33506 89
all 33507
imp 33508 89
imp 1771 33509
ind 213
dne 19629
intro 33512
mp 33510 33511 33513
= 208 208
spec 33500 1 4252
refl 208
law 33517
mp 33515 33516 33518
intro 33519
intro 33520
intro 33521
gen 33522
mp 33505 33514 33523
mp 214 33497 33524
intro 33525
mp 201 33346 4252
spec 125 1 4252
spec 124 5 33528
subst 1037 5 1 4252 6839
mp 3183 33529 33530
mp 219 33527 33531
mp 25936 25937 33532
intro 33533
intro 33534
gen 33535
gen 33536
mp 205 33526 33537
intro 33538
nz 1
law 33540
= 33312 17521
+ 1 6
= 33543 21579
= 6 0
imp 33544 33545
+ 1 183
= 33547 13
= 183 5
imp 33548 33549
all 33550
spec 46 208 4252
spec 33551 0 33552
spec 33546 5 33553
= 33327 1
= 1 20826
refl 17521
law 33557
subst 33556 17521 5 17523 33558
subst 30306 5 17521 33559 4252
+ 17 28054
= 33561 1
+ 17 328
= 33563 30315
spec 28137 51 28138
spec 33564 1 33565
subst 33562 29293 30303 30313 33566
= 33327 25
subst 33568 208 328 23870 33332
subst 33555 29292 30303 33567 33569
subst 33555 30303 7 30340 33570
subst 33555 7 17521 33560 33571
mp 33542 33554 33572
mp 33314 33541 33573
mp 89 4252 33574
intro 33575
gen 33576
mp 194 4252 33577
intro 33578
dne 33579
intro 33580
gen 33581
mp 197 33539 33582
intro 33583
spec 21779 1 4252
+ 412 5
= 33586 208
= 1 150
refl 25
law 33589
subst 33588 25 5 4252 33590
subst 1037 5 25 33591 6839
= 33586 1
+ 51 42
s 25
s 150
= 1 33596
= 33596 1
+ 42 51
+ 17969 51
= 33600 1
+ 1 21056
spec 29294 17 29296
+ 1 21076
+ 5 21078
= 33605 8
refl 33604
law 33607
subst 33606 21076 21056 21077 33608
+ 17969 1
= 33610 28135
spec 22 17 27845
spec 33611 51 33612
subst 33601 33604 33602 33609 33613
subst 33601 33602 33594 33603 33614
s 42
= 1 33600
+ 42 0
s 33618
+ 17969 0
s 33620
= 33621 208
add0 42
law 33623
refl 33619
law 33625
subst 33622 33618 42 33624 33626
addS 42 0
law 33628
subst 33601 33619 33616 33627 33629
refl 33599
law 33631
subst 33617 33599 33616 33630 33632
= 33596 208
refl 33595
law 33635
subst 33634 25 42 18006 33636
subst 33598 33616 33599 33633 33637
subst 33598 33599 33594 33615 33638
subst 33597 33595 33594 33639 33636
+ 21058 5
= 33641 1
+ 51 150
= 33643 328
refl 30315
law 33645
subst 33644 25 42 18006 33646
= 33395 21106
spec 29791 17 29792
spec 33648 1 33649
subst 33642 30315 33594 33647 33650
= 33586 13
refl 184
law 33653
subst 33652 183 21056 21093 33654
subst 33593 30314 33594 33651 33655
subst 33593 33594 33595 33640 33656
subst 33587 25 5 33592 33657
mp 185 33585 33658
intro 33659
mp 21781 4252 33660
intro 33661
gen 33662
mp 122 4252 33663
intro 33664
dne 33665
intro 33666
gen 33667
gen 33668
mp 191 33584 33669
intro 33670
spec 145 1 4252
+ 128 5
= 33673 18
= 18482 128
= 18346 127
imp 33675 33676
= 25433 8
= 25432 5
imp 33678 33679
all 33680
spec 40 128 4252
spec 33681 17 33682
spec 33677 5 33683
+ 18346 17
= 33685 1
+ 1 17969
+ 148 5
= 1 33688
= 33688 1
+ 18265 5
= 33691 1
+ 5 18003
spec 32 127 28153
+ 17 18346
= 33695 25
refl 28135
law 33697
subst 33696 128 18003 33211 33698
+ 18265 1
+ 17 143
= 33700 33701
spec 27803 127 27804
spec 33702 1 33703
subst 33692 28135 33693 33699 33704
subst 33692 33693 33687 33694 33705
= 33688 13
refl 174
law 33708
subst 33707 150 17969 18290 33709
subst 33690 33610 33687 33706 33710
subst 33689 174 33687 33711 33709
+ 18003 5
+ 33134 17
= 33714 1
+ 1 150
+ 5 148
= 33717 8
refl 33716
law 33719
subst 33718 150 17969 18290 33720
+ 33134 1
= 33722 21109
spec 22 127 27845
spec 33723 5 33724
subst 33715 33716 33687 33721 33725
= 33685 42
refl 33673
law 33728
subst 33727 128 18003 33211 33729
subst 33686 33713 33687 33726 33730
subst 33686 33687 174 33712 33731
subst 33686 174 18 4252 33732
mp 33674 33684 33733
mp 129 33672 33734
intro 33735
mp 147 4252 33736
intro 33737
gen 33738
mp 177 4252 33739
intro 33740
dne 33741
intro 33742
gen 33743
gen 33744
gen 33745
mp 182 33671 33746
intro 33747
= 21632 161
imp 33749 89
all 33750
imp 33751 89
= 8187 1627
imp 33753 89
all 33754
imp 33755 89
+ 15194 1006
+ 1627 33757
= 33758 161
spec 33754 33757 4252
+ 2198 64
+ 8186 33761
= 33762 1243
= 1 14498
refl 584
law 33765
subst 33764 584 142 4252 33766
subst 3455 142 584 33767 21899
* 14498 5
+ 2198 33769
+ 8186 33770
* 14498 1
= 33771 33772
= 1 18346
refl 128
law 33775
subst 33774 128 17 4252 33776
subst 1260 17 128 33777 10207
= 33771 1
+ 15194 901
+ 11160 33780
+ 64 33781
* 584 128
* 14498 18346
= 1 33784
= 33784 1
+ 5 285
* 33787 18003
+ 17 621
* 33789 33134
= 33790 1
+ 64 15194
+ 11160 901
+ 33792 33793
+ 10367 2198
+ 1173 15894
+ 33795 33796
= 33797 1
+ 15194 33793
+ 64 33799
+ 2198 33796
+ 10367 33801
= 33802 28521
+ 2198 27773
+ 1173 29776
= 33804 33805
spec 30742 11160 30743
spec 33806 901 33807
refl 33800
law 33809
subst 33803 33799 33781 33808 33810
+ 33795 1
= 33812 33233
spec 28630 15194 28631
spec 33813 33793 33814
subst 33798 33800 33782 33811 33815
* 5 18003
* 285 18003
+ 33817 33818
* 17 33134
* 621 33134
+ 33820 33821
= 33822 1
+ 33792 33818
+ 33795 33821
= 33825 33812
= 33821 1
+ 1417 1627
+ 7742 8186
= 33829 1
+ 11160 1627
+ 1173 8186
= 33832 27773
spec 12356 127 12357
refl 33831
law 33835
subst 33833 1627 901 33834 33836
+ 1 8186
= 33829 33838
refl 33828
law 33840
subst 33839 1417 11160 28362 33841
subst 33830 33831 33793 33837 33842
* 621 8
+ 7742 1841
= 33844 33845
spec 18765 1 18766
spec 33846 127 33847
subst 33827 33828 33793 33843 33848
refl 33824
law 33850
subst 33826 33818 33793 33849 33851
+ 1 33821
= 33822 33853
= 33820 1
+ 59 15194
+ 69 2198
= 33857 30587
refl 33856
law 33859
subst 33858 59 64 15232 33860
spec 27911 1 27912
spec 72 127 33862
subst 33855 33856 33792 33861 33863
refl 33819
law 33865
subst 33854 33817 33792 33864 33866
subst 33823 33824 33794 33852 33867
* 33789 1
+ 70 1841
= 33869 33870
* 150 1
+ 370 59
= 33872 33873
all 33874
spec 80 5 4252
spec 33875 285 33876
spec 33871 18003 33877
subst 33791 33819 33794 33868 33878
subst 33791 33794 33782 33816 33879
* 33787 128
* 33789 18346
= 33882 33869
refl 33881
law 33884
subst 33883 128 18003 33211 33885
* 1 18346
= 33784 33887
spec 18074 5 18075
refl 33783
law 33890
subst 33888 584 33787 33889 33891
subst 33786 33881 33788 33886 33892
subst 33786 33788 33782 33880 33893
subst 33785 33783 33782 33894 33891
+ 11160 15194
+ 64 33896
+ 901 33897
+ 1173 2198
+ 10367 33899
+ 15894 33900
= 33901 1
+ 901 33896
+ 64 33903
+ 15894 33899
+ 10367 33905
= 33906 28521
= 33905 1
+ 901 15194
+ 11160 33909
+ 15894 2198
+ 1173 33911
= 33912 27773
+ 15894 1
+ 1 15894
= 33914 33915
spec 15 901 4252
spec 33916 15194 33917
refl 33910
law 33919
subst 33913 33909 33780 33918 33920
+ 15894 27773
+ 1173 33914
= 33922 33923
+ 15990 8
+ 15990 1
+ 5 33926
= 33925 33927
all 33928
spec 34 901 4252
spec 33929 11160 33930
spec 33924 15194 33931
subst 33908 33910 33781 33921 33932
refl 33904
law 33934
subst 33907 33903 33781 33933 33935
+ 15894 28521
+ 10367 33914
= 33937 33938
spec 33929 64 33930
spec 33939 33896 33940
subst 33902 33904 33782 33936 33941
* 584 1
+ 15194 33943
+ 901 33944
+ 15894 33770
= 33946 33914
= 33770 1
+ 64 11160
+ 15194 33949
+ 10367 1173
+ 2198 33951
= 33952 1
+ 15194 11160
+ 64 33954
+ 2198 1173
+ 10367 33956
= 33957 28521
spec 30588 11160 30589
refl 33955
law 33960
subst 33958 33954 33896 33959 33961
spec 33234 11160 33235
subst 33953 33955 33897 33962 33963
= 33770 29776
= 33769 1
* 33787 1
* 33789 5
= 33968 1
+ 59 1417
+ 69 7742
= 33971 1
+ 64 1417
+ 10367 7742
= 33974 28521
refl 33973
law 33976
subst 33975 1417 11160 28362 33977
= 33971 18734
refl 33970
law 33980
subst 33979 59 64 15232 33981
subst 33972 33973 33949 33978 33982
spec 33871 1 33877
subst 33969 33970 33949 33983 33984
= 33769 64
refl 33943
law 33987
subst 33986 584 33787 33889 33988
subst 33966 33967 33949 33985 33989
refl 33944
law 33991
subst 33965 33943 33949 33990 33992
subst 33948 33950 33897 33964 33993
refl 33945
law 33995
subst 33947 33944 33897 33994 33996
+ 1 33770
= 33771 33998
+ 1627 33944
refl 34000
law 34001
subst 33999 1627 901 33834 34002
subst 33779 33945 33898 33997 34003
subst 33779 33898 33782 33942 34004
subst 33779 33782 33783 33895 34005
subst 33773 128 17 33778 34006
subst 33763 584 142 33768 34007
mp 33759 33760 34008
intro 34009
mp 33756 4252 34010
intro 34011
gen 34012
mp 131 4252 34013
intro 34014
dne 34015
mp 33752 4252 34016
intro 34017
gen 34018
mp 146 4252 34019
intro 34020
dne 34021
intro 34022
intro 34023
gen 34024
gen 34025
gen 34026
gen 34027
mp 173 33748 34028
intro 34029
+ 21049 1
= 34031 148
imp 34032 89
all 34033
imp 34034 89
+ 1630 1
= 34036 21049
imp 34037 89
all 34038
imp 34039 89
+ 21049 8
= 34041 148
spec 34038 8 4252
+ 1630 18
= 34044 18003
+ 14498 1
= 34044 34046
= 34044 1
+ 5 21100
+ 1 34049
+ 584 128
+ 14498 18346
= 1 34052
= 34052 1
+ 33787 18003
+ 33789 33134
= 34056 1
+ 1 21100
+ 5 34058
spec 32 21100 28153
+ 285 18003
+ 5 34061
+ 621 33134
+ 17 34063
= 34064 25
= 34063 1
+ 1 21049
+ 5 1630
= 34068 8
spec 18074 127 18075
refl 34067
law 34071
subst 34069 21049 21100 34070 34072
+ 628 8
+ 5 2293
= 34074 34075
all 34076
spec 34 285 4252
spec 34077 1 34078
spec 17960 127 34079
subst 34066 34067 34058 34073 34080
refl 34062
law 34082
subst 34065 34061 34058 34081 34083
+ 33789 1
+ 17 1792
= 34085 34086
spec 27803 285 27804
spec 34087 18003 34088
subst 34057 34062 34059 34084 34089
subst 34057 34059 34050 34060 34090
+ 33787 128
+ 33789 18346
= 34093 34085
refl 34092
law 34095
subst 34094 128 18003 33211 34096
+ 1 18346
= 34052 34098
refl 34051
law 34100
subst 34099 584 33787 33889 34101
subst 34054 34092 34055 34097 34102
subst 34054 34055 34050 34091 34103
subst 34053 34051 34050 34104 34101
+ 21100 13
+ 142 621
+ 34107 18418
= 34108 1
+ 1 33787
+ 127 34110
+ 5 33789
+ 142 34112
= 34113 1
+ 127 33787
+ 1 34115
+ 142 33789
+ 5 34117
= 34118 8
+ 142 25
= 34120 33701
spec 28293 5 28294
spec 34121 285 34122
refl 34116
law 34124
subst 34119 34115 34049 34123 34125
spec 21110 33787 28301
subst 34114 34116 34050 34126 34127
+ 285 13
+ 127 34129
+ 621 18418
+ 142 34131
= 34132 143
= 34131 1
+ 1 584
+ 5 14498
= 34136 8
refl 34135
law 34138
subst 34137 584 33787 33889 34139
spec 17960 5 34079
subst 34134 34135 34110 34140 34141
refl 34130
law 34143
subst 34133 34129 34110 34142 34144
+ 34107 1
+ 142 1792
= 34146 34147
= 18493 28290
all 34149
spec 23 127 4252
spec 34150 285 34151
spec 34148 13 34152
subst 34109 34130 34111 34145 34153
subst 34109 34111 34050 34128 34154
+ 21100 8
+ 34107 18
= 34157 34146
refl 34156
law 34159
subst 34158 8 13 18444 34160
+ 1 18
= 34044 34162
refl 34041
law 34164
subst 34163 21049 21100 34070 34165
subst 34048 34156 34106 34161 34166
subst 34048 34106 34050 34155 34167
subst 34048 34050 34051 34105 34168
subst 34047 128 17 33778 34169
subst 34045 584 142 33768 34170
mp 34042 34043 34171
intro 34172
mp 34040 4252 34173
intro 34174
gen 34175
mp 131 4252 34176
intro 34177
dne 34178
mp 34035 4252 34179
intro 34180
gen 34181
mp 146 4252 34182
intro 34183
dne 34184
intro 34185
intro 34186
gen 34187
gen 34188
gen 34189
gen 34190
mp 160 34030 34191
intro 34192
= 21108 17
spec 19150 8 4252
+ 285 18
= 34196 1
= 34196 13
= 1 25432
subst 34199 18346 127 4252 25549
subst 1499 127 18346 34200 13326
+ 1 33134
+ 25432 5
= 1 34203
= 34203 1
+ 25713 5
= 34206 1
+ 5 17603
spec 32 142 28153
+ 17 584
= 34210 25
spec 17721 1 17722
refl 21109
law 34213
subst 34211 143 17603 34212 34214
+ 25713 1
+ 17 1367
= 34216 34217
spec 27803 142 27804
spec 34218 1 34219
subst 34207 21109 34208 34215 34220
subst 34207 34208 34202 34209 34221
= 34203 13
spec 17721 5 17722
refl 18482
law 34225
subst 34223 18346 33134 34224 34226
subst 34205 33722 34202 34222 34227
subst 34204 18482 34202 34228 34226
+ 142 13
+ 285 18418
= 34231 1
+ 5 25432
= 34233 8
refl 34098
law 34235
subst 34234 18346 33134 34224 34236
spec 17961 1 17962
spec 28292 5 34238
subst 34232 34098 34202 34237 34239
= 34196 1367
refl 21108
law 34242
subst 34241 8 13 18444 34243
subst 34197 34230 34202 34240 34244
subst 34197 34202 18482 34229 34245
subst 34198 18346 127 34201 34246
subst 34197 128 17 33778 34247
mp 34194 34195 34248
intro 34249
mp 19152 4252 34250
intro 34251
gen 34252
mp 131 4252 34253
intro 34254
dne 34255
mp 1729 4252 34256
intro 34257
gen 34258
mp 131 4252 34259
intro 34260
dne 34261
intro 34262
intro 34263
gen 34264
gen 34265
gen 34266
mp 141 34193 34267
intro 34268
= 17521 1
spec 121 0 4252
= 20826 1
subst 34272 5 1 4252 17523
mp 34270 34271 34273
intro 34274
intro 34275
gen 34276
gen 34277
mp 126 34269 34278
intro 34279
= 23843 208
spec 115 51 4252
= 1 6
subst 34283 208 328 23870 33518
subst 23848 328 208 34284 23845
mp 34281 34282 34285
intro 34286
gen 34287
mp 118 34280 34288
intro 34289
spec 110 1 4252
mp 3 34291 16918
intro 34292
gen 34293
mp 113 34290 34294
intro 34295
= 21579 1
spec 105 0 4252
mp 34297 34298 23853
intro 34299
gen 34300
mp 108 34296 34301
intro 34302
* 1 0
= 34304 0
spec 100 0 4252
mul0 1
law 34307
mp 34305 34306 34308
intro 34309
gen 34310
mp 103 34303 34311
intro 34312
spec 95 1 4252
mp 56 34314 6846
intro 34315
gen 34316
mp 98 34313 34317
intro 34318
spec 90 51 4252
mp 53 34320 10737
intro 34321
gen 34322
mp 93 34319 34323
intro 34324
* 69 208
* 17 236
= 34326 34327
imp 84 34328
all 34329
* 59 0
* 5 34304
= 34331 34332
ind 84
* 69 0
= 34335 1
= 10909 70
= 1 23284
refl 34304
law 34339
subst 34338 34304 0 34308 34340
refl 23284
law 34342
subst 34337 0 34304 34341 34343
= 1 10909
mul0 5
law 34346
subst 34345 23284 0 34347 34343
subst 9844 23284 34332 34344 34348
mul0 59
law 34350
subst 34336 0 34332 34349 34351
mp 34333 34334 34352
* 462 6
= 34354 1
+ 82 69
* 462 5
+ 34357 462
= 34358 1
+ 83 69
+ 30983 462
= 34361 1
+ 59 5
* 17 34363
+ 69 17
* 127 34365
= 34366 370
= 1 33108
mulS 5 1
law 34369
refl 236
law 34371
subst 34368 236 34363 34370 34372
refl 34364
law 34374
subst 34367 34363 236 34373 34375
= 1 34366
* 127 1128
+ 30983 370
= 34378 34379
spec 28695 59 28696
spec 34380 5 34381
subst 34377 34364 34360 34382 34375
subst 34362 34364 34327 34376 34383
= 34358 30115
refl 34356
law 34386
subst 34385 82 83 4252 34387
subst 34359 34360 34327 34384 34388
mulS 69 1
law 34390
subst 34355 34356 34327 34389 34391
intro 34392
gen 34393
mp 34330 34353 34394
gen 34395
gen 34396
mp 87 34325 34397
intro 34398
* 2390 5
= 34400 1
* 1 18
* 5 2390
= 34403 1
+ 1405 64
+ 15194 10367
= 34406 1
+ 70 64
+ 163 10367
= 34409 1481
spec 66 1 4252
spec 65 5 34411
refl 34408
law 34413
subst 34410 64 59 34412 34414
= 34406 33187
spec 65 17 34411
refl 34405
law 34418
subst 34416 1405 70 34417 34419
subst 34407 34408 77 34415 34420
* 5 128
+ 15194 59
= 34422 34423
spec 73 17 27947
spec 34424 5 34425
subst 34404 34405 77 34421 34426
* 2390 1
* 1 2390
= 34428 34429
spec 66 18 4252
spec 34430 1 34431
subst 34401 34402 77 34427 34432
gen 34433
gen 34434
gen 34435
mp 81 34399 34436
intro 34437
* 17 33312
+ 69 235
= 34439 34440
imp 72 34441
all 34442
* 5 21579
+ 59 23284
= 34444 34445
ind 72
* 17 17521
= 34448 1
= 69 1
+ 59 0
+ 69 0
= 34452 1128
refl 34451
law 34454
subst 34453 0 23284 34348 34455
= 1 34452
add0 59
law 34458
subst 34457 34451 59 34459 34455
subst 34450 34451 34445 34456 34460
= 34448 70
refl 34444
law 34463
subst 34462 21579 1 23853 34464
subst 34449 59 34445 34461 34465
mp 34446 34447 34466
* 127 33327
= 34468 1
* 17 9
* 127 33325
= 34471 1
+ 68 17
* 127 18
+ 34474 127
= 34475 1
+ 71 17
+ 462 163
+ 34478 127
= 34479 1
+ 70 17
+ 69 34481
+ 163 127
+ 462 34483
= 34484 1146
mulS 17 1
law 34486
subst 33029 235 34481 34487 33031
refl 34482
law 34489
subst 34485 34481 235 34488 34490
+ 34478 1
+ 462 1481
= 34492 34493
+ 16968 1
+ 1451 8
= 34495 34496
all 34497
spec 23 69 4252
spec 34498 70 34499
spec 34494 17 34500
subst 34480 34482 34440 34491 34501
= 34475 18003
refl 34473
law 34504
subst 34503 68 71 4252 34505
subst 34476 34477 34440 34502 34506
mulS 17 8
law 34508
subst 34472 34473 34440 34507 34509
= 34468 370
refl 34439
law 34512
subst 34511 33312 9 33330 34513
subst 34469 34470 34440 34510 34514
intro 34515
gen 34516
mp 34443 34467 34517
gen 34518
gen 34519
mp 75 34438 34520
intro 34521
= 236 31835
imp 65 34523
all 34524
= 34304 48
ind 65
= 23284 1
subst 10836 48 0 10834 10838
subst 34528 0 48 34529 34308
mp 34526 34527 34530
= 33108 1
= 34365 1
+ 64 5
* 6 17
= 1 34535
spec 62 1 4252
spec 61 5 34537
refl 31835
law 34539
subst 34536 31835 34534 34538 34540
= 34365 42
refl 34363
law 34543
subst 34542 59 64 4252 34544
subst 34533 34534 31835 34541 34545
subst 34532 34363 31835 34546 34370
intro 34547
gen 34548
mp 34525 34531 34549
gen 34550
mp 67 34522 34551
intro 34552
* 6 208
+ 236 208
= 34554 34555
imp 61 34556
all 34557
+ 34304 0
= 31953 34559
ind 61
= 31957 1
+ 23284 0
= 1 34563
add0 34304
law 34565
refl 34559
law 34567
subst 34564 34559 34304 34566 34568
subst 9844 34304 34559 34569 34341
subst 34562 0 34559 34570 31961
mp 34560 34561 34571
* 183 6
= 34573 1
+ 21794 183
= 34575 1
+ 60 6
+ 69 5
+ 34578 183
= 34579 1
+ 60 5
s 34581
+ 34578 17
s 34583
= 34584 1
+ 34363 1
s 34586
+ 34365 5
s 34588
= 34589 1
+ 34363 208
+ 34365 6
= 34592 33543
refl 34591
law 34594
subst 34593 34363 236 34373 34595
= 1 34592
addS 34363 1
law 34598
subst 34597 34591 34587 34599 34595
subst 34590 34591 34555 34596 34600
= 34584 208
+ 34578 1
+ 1128 5
= 34603 34604
+ 554 1
+ 1146 5
= 34606 34607
all 34608
spec 29 59 4252
spec 34609 1 34610
spec 34605 5 34611
refl 34582
law 34613
subst 34602 34581 34586 34612 34614
subst 34585 34587 34555 34601 34615
addS 60 5
law 34617
subst 34580 34582 34555 34616 34618
= 34575 33547
subst 34620 58 60 4252 32081
subst 34576 34577 34555 34619 34621
mulS 6 1
law 34623
subst 34574 32079 34555 34622 34624
intro 34625
gen 34626
mp 34558 34572 34627
gen 34628
mp 63 34553 34629
intro 34630
= 9965 208
imp 56 34632
all 34633
* 51 0
= 34635 0
ind 56
mul0 51
law 34638
mp 34636 34637 34639
* 51 6
= 34641 1
+ 55 51
+ 251 51
= 34644 1
+ 55 0
s 34646
+ 251 0
s 34648
= 34649 1
subst 23863 55 1 4252 23865
= 34649 208
add0 55
law 34653
refl 34647
law 34655
subst 34652 34646 55 34654 34656
subst 34650 23833 208 34651 34657
addS 55 0
law 34659
subst 34645 34647 208 34658 34660
mulS 51 1
law 34662
subst 34642 34643 208 34661 34663
intro 34664
gen 34665
mp 34634 34640 34666
mp 57 34631 34667
intro 34668
= 27895 1
+ 34304 1
+ 23284 5
= 34672 1
= 34672 13
refl 34671
law 34675
subst 34674 34304 0 34308 34676
subst 34673 2 1 16918 34677
mulS 1 0
law 34679
subst 34670 34671 1 34678 34680
gen 34681
mp 54 34669 34682
intro 34683
= 13430 0
imp 49 34685
all 34686
* 0 0
= 34688 0
ind 49
mul0 0
law 34691
mp 34689 34690 34692
* 0 6
= 34694 1
+ 48 0
+ 10835 0
= 34697 1
add0 48
law 34699
subst 34698 48 0 4252 34700
mulS 0 1
law 34702
subst 34695 34696 0 34701 34703
intro 34704
gen 34705
mp 34687 34693 34706
mp 50 34684 34707
intro 34708
= 128 25
imp 34710 21630
= 143 8
imp 34712 7022
all 34713
spec 40 17 4252
spec 34714 5 34715
spec 34711 1 34716
= 150 1
= 17969 1
spec 14 5 23844
subst 34719 13 8 34720 4252
subst 34718 42 8 34721 18006
mp 36 34717 34722
intro 34723
gen 34724
gen 34725
gen 34726
mp 47 34709 34727
intro 34728
+ 17 208
= 34730 33312
imp 34731 37
imp 38 34732
all 34733
= 17521 21579
imp 34735 119
ind 38
subst 34272 21579 1 23853 4252
subst 1468 17521 1 34738 33559
intro 34739
mp 34736 34737 34740
= 33595 9
inj 25 8
law 34743
+ 127 6
= 34745 1
subst 34746 33312 9 33330 4252
= 1 34745
addS 17 1
law 34749
refl 34730
law 34751
subst 34748 34730 33595 34750 34752
subst 33598 34730 9 34747 34753
mp 34742 34744 34754
mp 36 4252 34755
intro 34756
intro 34757
gen 34758
mp 34734 34741 34759
gen 34760
gen 34761
mp 41 34729 34762
intro 34763
+ 127 18
= 34765 1
+ 2390 5
= 34767 1
+ 18418 1
+ 18542 1
= 34770 28548
spec 27803 17 27804
spec 34771 1 34772
= 34767 13
spec 18004 5 18005
refl 19
law 34776
subst 34774 18 18418 34775 34777
subst 34768 34769 31 34773 34778
= 1 34767
+ 2390 1
= 34781 28547
spec 21128 5 21129
spec 34782 1 34783
subst 34780 19 20 34784 34777
subst 34766 19 31 34779 34785
gen 34786
gen 34787
gen 34788
mp 35 34764 34789
intro 34790
+ 17 13
+ 150 17
= 1 34793
spec 21128 1 21129
spec 27802 5 34795
refl 26
law 34797
subst 34794 26 34792 34796 34798
= 34765 128
refl 20
law 34801
subst 34800 8 13 18444 34802
subst 34766 34792 26 34799 34803
subst 34768 20 26 34804 34784
gen 34805
gen 34806
gen 34807
mp 30 34791 34808
intro 34809
+ 18 208
+ 17 33312
= 34811 34812
imp 21 34813
all 34814
+ 8 0
+ 5 21579
= 34816 34817
ind 21
+ 18 0
= 34820 1
= 18 25
= 1 17521
refl 21579
law 34824
subst 34823 21579 1 23853 34825
subst 34822 1 21579 34826 13615
add0 8
law 34828
subst 34821 8 34817 34827 34829
mp 34818 34819 34830
+ 2390 6
= 34832 1
s 19
s 34767
= 34835 1
s 20
s 34765
= 34838 1
+ 17 9
+ 127 33325
= 34841 128
refl 34840
law 34843
subst 34842 9 33312 33333 34844
= 1 34841
addS 17 8
law 34847
subst 34846 34840 34837 34848 34844
subst 34839 34840 34812 34845 34849
= 34835 208
refl 34834
law 34852
subst 34851 19 20 4252 34853
subst 34836 34837 34812 34850 34854
addS 18 1
law 34856
subst 34833 34834 34812 34855 34857
intro 34858
gen 34859
mp 34815 34831 34860
gen 34861
gen 34862
mp 24 34810 34863
intro 34864
= 33312 30298
imp 14 34866
all 34867
= 21579 2
ind 14
= 1 18483
refl 2
law 34872
subst 34871 2 1 16918 34873
subst 34270 1 2 34874 23853
mp 34869 34870 34875
s 13
= 1 30301
spec 11 1 4252
spec 10 5 34879
subst 34878 30298 34877 34880 30346
= 33325 208
refl 9
law 34883
subst 34882 8 13 4252 34884
subst 33326 34877 30298 34881 34885
subst 33555 9 30298 34886 33330
intro 34887
gen 34888
mp 34868 34876 34889
gen 34890
mp 16 34865 34891
intro 34892
+ 6 208
s 33312
= 34894 34895
imp 10 34896
all 34897
+ 208 0
= 34899 23849
ind 10
+ 6 0
= 34902 1
subst 33499 1 21579 34826 33518
add0 208
law 34905
subst 34903 208 23849 34904 34906
mp 34900 34901 34907
+ 183 6
= 34909 1
s 7
s 30304
= 34912 1
s 9
s 33325
= 34915 208
refl 34914
law 34917
subst 34916 9 33312 33333 34918
= 34912 208
refl 34911
law 34921
subst 34920 7 9 4252 34922
subst 34913 34914 34895 34919 34923
addS 6 1
law 34925
subst 34910 34911 34895 34924 34926
intro 34927
gen 34928
mp 34898 34908 34929
gen 34930
mp 12 34893 34931
intro 34932
+ 0 208
= 34934 208
imp 3 34935
all 34936
+ 0 0
= 34938 0
ind 3
mp 34939 34940 13611
+ 0 6
= 34942 1
s 2
s 18483
= 34945 208
refl 34944
law 34947
subst 34946 2 1 4252 34948
addS 0 1
law 34950
subst 34943 34944 208 34949 34951
intro 34952
gen 34953
mp 34937 34941 34954
mp 4 34933 34955"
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
noncomputable def part10 := take Peanis.Theory.pa part9.rest 10
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 6
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 9
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 10
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 5
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 12
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 5
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 9
theorem result17 : part17.passed := by decide +kernel
noncomputable def part18 := take Peanis.Theory.pa part17.rest 6
theorem result18 : part18.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part18.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part9.rest 10 result10
    (link Peanis.Theory.pa target part10.rest 6 result11
    (link Peanis.Theory.pa target part11.rest 9 result12
    (link Peanis.Theory.pa target part12.rest 10 result13
    (link Peanis.Theory.pa target part13.rest 5 result14
    (link Peanis.Theory.pa target part14.rest 12 result15
    (link Peanis.Theory.pa target part15.rest 5 result16
    (link Peanis.Theory.pa target part16.rest 9 result17
    (link Peanis.Theory.pa target part17.rest 6 result18 bodyOk)))))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → ((((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n2)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n3) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n2)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n4) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n2) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n2) → False)) → False) → (((n8 = (Nat.succ 0)) → False) → (n8 = n2)))) → False)) → False) → ((∀ n8 : Nat, ((((((∀ n9 : Nat, (((n2 + n9) = (Nat.succ 0)) → False)) → False) → (n5 = 0)) → ((((((n4 * n0) = 0) → (n5 = 0)) → (((((∀ n9 : Nat, (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n5) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 * n2)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n5) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n5) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n9 * n8) = (n4 * n0)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = n2) → False)) → False) → ((((n4 * n0) = 0) → False) → (((∀ n9 : Nat, (((n2 * n9) = n8) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n2) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n2) → False)) → False) → (((n8 = (Nat.succ 0)) → False) → (n8 = n2)))) → False)) → False) → False) → (n5 = 0)) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n5) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n2)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n5) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n5) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n6 = 0) → (n7 = 0)) → ((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n6) → False)) → False) → ((∀ n8 : Nat, (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n6) → False)) → False) → ((((n6 * n7) + n8) = (n3 * n0)) → False)) → False) → False)) → False)) → False)) → False) → (n7 = n0)))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) → (((∃ n3 : Nat, ((n2 * n3) = n0)) → False) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n2)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n2))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n3) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n3)))))))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n2)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n2))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n4) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n4)))))))) → (((((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n2)) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n2)) → (((n8 = (Nat.succ 0)) → False) → (n8 = n2))))) → (∃ n8 : Nat, (((∃ n9 : Nat, ((n2 + n9) = (Nat.succ 0))) → (n5 = 0)) ∧ ((((n4 * n0) = 0) → (n5 = 0)) ∧ ((∃ n9 : Nat, ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n5)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 * n2)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n2))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n5) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n5) * n11))) + n9)))))))) ∧ ((n9 * n8) = (n4 * n0)))) ∧ ((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = n2)) → ((((n4 * n0) = 0) → False) → ((∃ n9 : Nat, ((n2 * n9) = n8)) → False)))))))) ∧ ((((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n2)) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n2)) → (((n8 = (Nat.succ 0)) → False) → (n8 = n2))))) → False) → (n5 = 0))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n5)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n2)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n2))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n5) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n5) * n9))) + n6)))))))) → ((((n6 = 0) → (n7 = 0)) ∧ ((∃ n8 : Nat, (((Nat.succ 0) + n8) = n6)) → (∃ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = n6)) ∧ (((n6 * n7) + n8) = (n3 * n0)))))) → (n7 = n0)))))))))))))))) :=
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
