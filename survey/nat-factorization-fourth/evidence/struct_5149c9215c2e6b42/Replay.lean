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
v n14
= 42 43
imp 44 7
all 45
imp 46 7
s 5
+ 48 3
v n3
* 41 50
s 51
= 49 52
imp 53 7
all 54
imp 55 7
v n4
* 3 52
+ 58 5
= 57 59
imp 60 7
all 61
imp 62 7
imp 63 7
imp 56 64
imp 65 7
v n13
* 5 67
s 68
+ 69 3
s 41
* 71 50
s 72
= 70 73
imp 74 7
all 75
imp 76 7
* 3 73
+ 78 68
= 57 79
imp 80 7
all 81
imp 82 7
imp 83 7
imp 77 84
imp 85 7
imp 66 86
imp 47 87
all 88
all 89
v n10
s 91
+ 92 3
v n12
s 94
* 95 5
s 96
= 93 97
imp 98 7
all 99
imp 100 7
* 3 97
+ 102 91
= 12 103
imp 104 7
all 105
imp 106 7
imp 107 7
imp 101 108
imp 109 7
imp 110 7
imp 90 111
imp 112 7
imp 113 7
imp 40 114
imp 115 7
imp 116 7
all 117
imp 118 7
imp 119 7
all 120
imp 121 7
v n9
s 123
+ 124 3
= 125 97
imp 126 7
all 127
imp 128 7
+ 102 123
= 12 130
imp 131 7
all 132
imp 133 7
imp 134 7
imp 129 135
imp 136 7
imp 137 7
imp 90 138
imp 139 7
imp 140 7
imp 40 141
imp 142 7
imp 143 7
all 144
imp 145 7
imp 146 7
all 147
imp 148 7
= 4 123
imp 150 7
all 151
imp 152 7
= 11 91
imp 154 7
all 155
imp 156 7
= 3 123
imp 18 158
imp 157 159
all 160
imp 161 7
imp 153 162
imp 163 7
+ 91 3
= 165 1
imp 166 7
all 167
imp 168 7
v n6
= 170 0
imp 169 171
v n7
v n11
* 173 174
= 175 0
imp 176 171
= 42 94
imp 178 7
all 179
imp 180 7
v n15
* 5 182
s 183
+ 184 3
= 185 73
imp 186 7
all 187
imp 188 7
+ 78 183
= 57 190
imp 191 7
all 192
imp 193 7
imp 194 7
imp 189 195
imp 196 7
imp 66 197
imp 181 198
all 199
all 200
s 50
+ 202 3
* 92 5
s 204
= 203 205
imp 206 7
all 207
imp 208 7
* 3 205
+ 210 50
= 12 211
imp 212 7
all 213
imp 214 7
imp 215 7
imp 209 216
imp 217 7
imp 218 7
imp 201 219
imp 220 7
imp 221 7
imp 40 222
imp 223 7
imp 224 7
all 225
imp 226 7
imp 227 7
all 228
imp 229 7
* 3 5
v n8
* 232 94
= 231 233
imp 234 7
imp 230 235
imp 236 7
imp 237 7
all 238
imp 239 7
= 4 91
imp 241 7
all 242
imp 243 7
imp 176 7
* 91 3
= 246 5
imp 247 7
all 248
imp 249 7
imp 250 7
imp 245 251
imp 244 252
imp 253 7
imp 240 254
imp 255 7
imp 256 7
imp 177 257
imp 258 7
imp 259 7
imp 172 260
imp 261 7
imp 262 7
all 263
imp 264 7
imp 164 265
imp 164 7
v n5
= 268 0
imp 267 269
imp 270 7
imp 266 271
imp 272 7
= 42 91
imp 274 7
all 275
imp 276 7
imp 277 87
all 278
all 279
s 173
+ 281 3
s 232
* 283 5
s 284
= 282 285
imp 286 7
all 287
imp 288 7
* 3 285
+ 290 173
= 12 291
imp 292 7
all 293
imp 294 7
imp 295 7
imp 289 296
imp 297 7
imp 298 7
imp 280 299
imp 300 7
imp 301 7
imp 40 302
imp 303 7
imp 304 7
all 305
imp 306 7
imp 307 7
all 308
imp 309 7
= 57 0
= 50 0
imp 311 312
+ 1 3
= 314 268
imp 315 7
all 316
imp 317 7
= 49 170
imp 319 7
all 320
imp 321 7
* 268 57
+ 323 3
* 232 174
= 324 325
imp 326 7
imp 322 327
imp 328 7
imp 329 7
all 330
imp 331 7
imp 318 332
imp 333 7
imp 313 334
imp 335 7
imp 169 312
= 174 0
imp 338 312
= 42 123
imp 340 7
all 341
imp 342 7
imp 343 198
all 344
all 345
* 281 5
s 347
= 203 348
imp 349 7
all 350
imp 351 7
* 3 348
+ 353 50
= 12 354
imp 355 7
all 356
imp 357 7
imp 358 7
imp 352 359
imp 360 7
imp 361 7
imp 346 362
imp 363 7
imp 364 7
imp 40 365
imp 366 7
imp 367 7
all 368
imp 369 7
imp 370 7
all 371
imp 372 7
= 231 94
imp 374 7
imp 373 375
imp 376 7
imp 377 7
all 378
imp 379 7
imp 338 7
imp 381 251
imp 244 382
imp 383 7
imp 380 384
imp 385 7
imp 386 7
imp 339 387
imp 388 7
imp 389 7
imp 337 390
imp 391 7
imp 392 7
all 393
imp 394 7
imp 164 395
= 12 0
imp 267 397
imp 398 7
imp 396 399
imp 400 7
= 42 173
imp 402 7
all 403
imp 404 7
imp 405 87
all 406
all 407
s 57
+ 409 3
s 268
* 411 5
s 412
= 410 413
imp 414 7
all 415
imp 416 7
* 3 413
+ 418 57
= 12 419
imp 420 7
all 421
imp 422 7
imp 423 7
imp 417 424
imp 425 7
imp 426 7
imp 408 427
imp 428 7
imp 429 7
imp 40 430
imp 431 7
imp 432 7
all 433
imp 434 7
imp 435 7
all 436
imp 437 7
= 5 0
= 3 0
imp 439 440
= 314 12
imp 442 7
all 443
imp 444 7
= 49 50
imp 446 7
all 447
imp 448 7
* 12 5
+ 450 3
= 451 174
imp 452 7
imp 449 453
imp 454 7
imp 455 7
all 456
imp 457 7
imp 445 458
imp 459 7
imp 441 460
imp 461 7
= 50 3
imp 462 463
imp 438 464
imp 401 465
imp 336 466
imp 310 467
imp 273 468
imp 149 469
imp 122 470
all 471
all 472
all 473
all 474
all 475
all 476
all 477
all 478
imp 25 479
all 480
all 481
all 482"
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
* 5 2655
s 3406
+ 3407 1
= 3408 291
imp 3409 89
all 3410
imp 3411 89
+ 296 3406
= 142 3413
imp 3414 89
all 3415
imp 3416 89
imp 3417 89
imp 3412 3418
imp 3419 89
imp 284 3420
imp 947 3421
all 3422
all 3423
imp 3424 1349
imp 3425 89
imp 3426 89
imp 265 3427
imp 3428 89
imp 3429 89
all 3430
imp 3431 89
imp 3432 89
all 3433
imp 3434 89
= 59 1374
imp 3436 89
all 3437
imp 3438 89
= 1 827
imp 1036 3440
imp 3439 3441
all 3442
imp 3443 89
imp 3268 3444
imp 3445 89
+ 1374 1
= 3447 51
imp 3448 89
all 3449
imp 3450 89
imp 3451 1049
* 5 2630
s 3453
+ 3454 1
= 3455 291
imp 3456 89
all 3457
imp 3458 89
+ 296 3453
= 142 3460
imp 3461 89
all 3462
imp 3463 89
imp 3464 89
imp 3459 3465
imp 3466 89
imp 284 3467
imp 1512 3468
all 3469
all 3470
imp 3471 1532
imp 3472 89
imp 3473 89
imp 265 3474
imp 3475 89
imp 3476 89
all 3477
imp 3478 89
imp 3479 89
all 3480
imp 3481 89
imp 3482 2940
imp 3483 89
imp 3484 89
all 3485
imp 3486 89
* 1374 1
= 3488 5
imp 3489 89
all 3490
imp 3491 89
imp 3492 89
imp 2946 3493
imp 2608 3494
imp 3495 89
imp 3487 3496
imp 3497 89
imp 3498 89
imp 2924 3499
imp 3500 89
imp 3501 89
imp 3452 3502
imp 3503 89
imp 3504 89
all 3505
imp 3506 89
imp 3446 3507
imp 3446 89
imp 3509 942
imp 3510 89
imp 3508 3511
imp 3512 89
* 628 1799
= 2910 3514
imp 3515 89
imp 2909 3516
imp 3517 89
imp 3518 89
all 3519
imp 3520 89
imp 2905 3521
imp 3522 89
imp 1798 3523
imp 3524 89
imp 2869 3421
all 3526
all 3527
imp 3528 2890
imp 3529 89
imp 3530 89
imp 265 3531
imp 3532 89
imp 3533 89
all 3534
imp 3535 89
imp 3536 89
all 3537
imp 3538 89
imp 3451 2779
= 3514 0
imp 3541 2779
imp 2808 3468
all 3543
all 3544
imp 3545 2827
imp 3546 89
imp 3547 89
imp 265 3548
imp 3549 89
imp 3550 89
all 3551
imp 3552 89
imp 3553 89
all 3554
imp 3555 89
* 794 2299
= 64 3557
imp 3558 89
imp 3556 3559
imp 3560 89
imp 3561 89
all 3562
imp 3563 89
imp 3541 89
imp 3565 3493
imp 2608 3566
imp 3567 89
imp 3564 3568
imp 3569 89
imp 3570 89
imp 3542 3571
imp 3572 89
imp 3573 89
imp 3540 3574
imp 3575 89
imp 3576 89
all 3577
imp 3578 89
imp 3446 3579
imp 3509 1507
imp 3581 89
imp 3580 3582
imp 3583 89
= 184 2728
imp 3585 89
all 3586
imp 3587 89
imp 3588 3421
all 3589
all 3590
s 2299
* 3592 5
s 3593
= 3194 3594
imp 3595 89
all 3596
imp 3597 89
* 1 3594
+ 3599 827
= 17 3600
imp 3601 89
all 3602
imp 3603 89
imp 3604 89
imp 3598 3605
imp 3606 89
imp 3607 89
imp 3591 3608
imp 3609 89
imp 3610 89
imp 265 3611
imp 3612 89
imp 3613 89
all 3614
imp 3615 89
imp 3616 89
all 3617
imp 3618 89
imp 2634 2744
all 3620
all 3621
= 2749 2658
imp 3623 89
all 3624
imp 3625 89
+ 2663 1374
= 17 3627
imp 3628 89
all 3629
imp 3630 89
imp 3631 89
imp 3626 3632
imp 3633 89
imp 3634 89
imp 3622 3635
imp 3636 89
imp 3637 89
imp 265 3638
imp 3639 89
imp 3640 89
all 3641
imp 3642 89
imp 3643 89
all 3644
imp 3645 89
imp 2624 2778
= 3557 0
imp 3648 2778
imp 2727 2651
all 3650
all 3651
= 769 2752
imp 3653 89
all 3654
imp 3655 89
+ 2757 127
= 17 3657
imp 3658 89
all 3659
imp 3660 89
imp 3661 89
imp 3656 3662
imp 3663 89
imp 3664 89
imp 3652 3665
imp 3666 89
imp 3667 89
imp 265 3668
imp 3669 89
imp 3670 89
all 3671
imp 3672 89
imp 3673 89
all 3674
imp 3675 89
* 827 2655
= 64 3677
imp 3678 89
imp 3676 3679
imp 3680 89
imp 3681 89
all 3682
imp 3683 89
imp 3648 89
imp 3685 2702
imp 2695 3686
imp 3687 89
imp 3684 3688
imp 3689 89
imp 3690 89
imp 3649 3691
imp 3692 89
imp 3693 89
imp 3647 3694
imp 3695 89
imp 3696 89
all 3697
imp 3698 89
imp 2619 3699
imp 2718 2779
imp 3701 89
imp 3700 3702
imp 3703 89
= 184 1799
imp 3705 89
all 3706
imp 3707 89
imp 3708 2744
all 3709
all 3710
+ 2874 1
* 3193 5
s 3713
= 3712 3714
imp 3715 89
all 3716
imp 3717 89
* 1 3714
+ 3719 794
= 17 3720
imp 3721 89
all 3722
imp 3723 89
imp 3724 89
imp 3718 3725
imp 3726 89
imp 3727 89
imp 3711 3728
imp 3729 89
imp 3730 89
imp 265 3731
imp 3732 89
imp 3733 89
all 3734
imp 3735 89
imp 3736 89
all 3737
imp 3738 89
imp 1507 1268
= 328 621
imp 3741 89
all 3742
imp 3743 89
= 7 628
imp 3745 89
all 3746
imp 3747 89
+ 2434 1
= 3749 3557
imp 3750 89
imp 3748 3751
imp 3752 89
imp 3753 89
all 3754
imp 3755 89
imp 3744 3756
imp 3757 89
imp 3740 3758
imp 3759 89
imp 2624 1268
imp 2803 1268
imp 2869 2651
all 3763
all 3764
= 769 2876
imp 3766 89
all 3767
imp 3768 89
+ 2881 127
= 17 3770
imp 3771 89
all 3772
imp 3773 89
imp 3774 89
imp 3769 3775
imp 3776 89
imp 3777 89
imp 3765 3778
imp 3779 89
imp 3780 89
imp 265 3781
imp 3782 89
imp 3783 89
all 3784
imp 3785 89
imp 3786 89
all 3787
imp 3788 89
imp 3789 2840
imp 3790 89
imp 3791 89
all 3792
imp 3793 89
imp 3794 2849
imp 3795 89
imp 3796 89
imp 3762 3797
imp 3798 89
imp 3799 89
imp 3761 3800
imp 3801 89
imp 3802 89
all 3803
imp 3804 89
imp 2619 3805
imp 2718 1049
imp 3807 89
imp 3806 3808
imp 3809 89
imp 1273 2744
all 3811
all 3812
+ 667 1
= 3814 1278
imp 3815 89
all 3816
imp 3817 89
+ 1283 285
= 17 3819
imp 3820 89
all 3821
imp 3822 89
imp 3823 89
imp 3818 3824
imp 3825 89
imp 3826 89
imp 3813 3827
imp 3828 89
imp 3829 89
imp 265 3830
imp 3831 89
imp 3832 89
all 3833
imp 3834 89
imp 3835 89
all 3836
imp 3837 89
= 1481 2299
imp 3839 89
imp 1145 3840
imp 3841 89
imp 3842 89
all 3843
imp 3844 89
imp 602 3845
imp 3846 89
imp 1480 3847
imp 3848 89
= 142 1
imp 3849 3850
imp 3838 3851
imp 3810 3852
imp 3760 3853
imp 3739 3854
imp 3704 3855
imp 3646 3856
= 184 2635
imp 3858 89
all 3859
imp 3860 89
imp 3861 3468
all 3862
all 3863
+ 2750 1
s 2728
* 3866 5
s 3867
= 3865 3868
imp 3869 89
all 3870
imp 3871 89
* 1 3868
+ 3873 1799
= 17 3874
imp 3875 89
all 3876
imp 3877 89
imp 3878 89
imp 3872 3879
imp 3880 89
imp 3881 89
imp 3864 3882
imp 3883 89
imp 3884 89
imp 265 3885
imp 3886 89
imp 3887 89
all 3888
imp 3889 89
imp 3890 89
all 3891
imp 3892 89
= 59 2299
imp 3894 89
all 3895
imp 3896 89
= 1 1799
imp 1036 3898
imp 3897 3899
all 3900
imp 3901 89
imp 2695 3902
imp 3903 89
+ 2299 1
= 3905 51
imp 3906 89
all 3907
imp 3908 89
imp 3909 2719
= 3677 0
imp 3911 2719
v n17
* 5 3913
s 3914
+ 3915 1
= 3916 291
imp 3917 89
all 3918
imp 3919 89
+ 296 3914
= 142 3921
imp 3922 89
all 3923
imp 3924 89
imp 3925 89
imp 3920 3926
imp 3927 89
imp 284 3928
imp 3588 3929
all 3930
all 3931
= 769 3594
imp 3933 89
all 3934
imp 3935 89
+ 3599 127
= 17 3937
imp 3938 89
all 3939
imp 3940 89
imp 3941 89
imp 3936 3942
imp 3943 89
imp 3944 89
imp 3932 3945
imp 3946 89
imp 3947 89
imp 265 3948
imp 3949 89
imp 3950 89
all 3951
imp 3952 89
imp 3953 89
all 3954
imp 3955 89
* 1374 2728
= 64 3957
imp 3958 89
imp 3956 3959
imp 3960 89
imp 3961 89
all 3962
imp 3963 89
= 250 2299
imp 3965 89
all 3966
imp 3967 89
imp 3911 89
* 2299 1
= 3970 5
imp 3971 89
all 3972
imp 3973 89
imp 3974 89
imp 3969 3975
imp 3968 3976
imp 3977 89
imp 3964 3978
imp 3979 89
imp 3980 89
imp 3912 3981
imp 3982 89
imp 3983 89
imp 3910 3984
imp 3985 89
imp 3986 89
all 3987
imp 3988 89
imp 3904 3989
imp 3904 89
imp 3991 2778
imp 3992 89
imp 3990 3993
imp 3994 89
= 3194 2813
imp 3996 89
all 3997
imp 3998 89
+ 2818 827
= 17 4000
imp 4001 89
all 4002
imp 4003 89
imp 4004 89
imp 3999 4005
imp 4006 89
imp 4007 89
imp 3545 4008
imp 4009 89
imp 4010 89
imp 265 4011
imp 4012 89
imp 4013 89
all 4014
imp 4015 89
imp 4016 89
all 4017
imp 4018 89
imp 2779 1507
= 328 628
imp 4021 89
all 4022
imp 4023 89
= 7 794
imp 4025 89
all 4026
imp 4027 89
* 628 621
+ 4029 1
= 4030 3677
imp 4031 89
imp 4028 4032
imp 4033 89
imp 4034 89
all 4035
imp 4036 89
imp 4024 4037
imp 4038 89
imp 4020 4039
imp 4040 89
imp 3909 1507
= 2655 0
imp 4043 1507
imp 3708 3929
all 4045
all 4046
= 769 3714
imp 4048 89
all 4049
imp 4050 89
+ 3719 127
= 17 4052
imp 4053 89
all 4054
imp 4055 89
imp 4056 89
imp 4051 4057
imp 4058 89
imp 4059 89
imp 4047 4060
imp 4061 89
imp 4062 89
imp 265 4063
imp 4064 89
imp 4065 89
all 4066
imp 4067 89
imp 4068 89
all 4069
imp 4070 89
= 64 2728
imp 4072 89
imp 4071 4073
imp 4074 89
imp 4075 89
all 4076
imp 4077 89
imp 4043 89
imp 4079 3975
imp 3968 4080
imp 4081 89
imp 4078 4082
imp 4083 89
imp 4084 89
imp 4044 4085
imp 4086 89
imp 4087 89
imp 4042 4088
imp 4089 89
imp 4090 89
all 4091
imp 4092 89
imp 3904 4093
imp 3991 1268
imp 4095 89
imp 4094 4096
imp 4097 89
= 323 1518
imp 4099 89
all 4100
imp 4101 89
+ 1523 142
= 17 4103
imp 4104 89
all 4105
imp 4106 89
imp 4107 89
imp 4102 4108
imp 4109 89
imp 4110 89
imp 3471 4111
imp 4112 89
imp 4113 89
imp 265 4114
imp 4115 89
imp 4116 89
all 4117
imp 4118 89
imp 4119 89
all 4120
imp 4121 89
= 1128 2655
imp 4123 89
imp 532 4124
imp 4125 89
imp 4126 89
all 4127
imp 4128 89
imp 332 4129
imp 4130 89
imp 1163 4131
imp 4132 89
= 285 1
imp 4133 4134
imp 4122 4135
imp 4098 4136
imp 4041 4137
imp 4019 4138
imp 3995 4139
imp 3893 4140
all 4141
= 184 3913
imp 4143 89
all 4144
imp 4145 89
imp 4146 2651
all 4147
all 4148
+ 3592 1
s 2630
* 4151 5
s 4152
= 4150 4153
imp 4154 89
all 4155
imp 4156 89
* 1 4153
+ 4158 2299
= 17 4159
imp 4160 89
all 4161
imp 4162 89
imp 4163 89
imp 4157 4164
imp 4165 89
imp 4166 89
imp 4149 4167
imp 4168 89
imp 4169 89
imp 265 4170
imp 4171 89
imp 4172 89
all 4173
imp 4174 89
imp 4175 89
all 4176
imp 4177 89
= 59 2655
imp 4179 89
all 4180
imp 4181 89
= 1 2299
imp 1036 4183
imp 4182 4184
all 4185
imp 4186 89
imp 3968 4187
imp 4188 89
+ 2655 1
= 4190 51
imp 4191 89
all 4192
imp 4193 89
imp 4194 2625
= 3957 0
imp 4196 2625
v n18
* 5 4198
s 4199
+ 4200 1
= 4201 291
imp 4202 89
all 4203
imp 4204 89
+ 296 4199
= 142 4206
imp 4207 89
all 4208
imp 4209 89
imp 4210 89
imp 4205 4211
imp 4212 89
imp 284 4213
imp 2634 4214
all 4215
all 4216
imp 4217 2672
imp 4218 89
imp 4219 89
imp 265 4220
imp 4221 89
imp 4222 89
all 4223
imp 4224 89
imp 4225 89
all 4226
imp 4227 89
* 1799 2630
= 64 4229
imp 4230 89
imp 4228 4231
imp 4232 89
imp 4233 89
all 4234
imp 4235 89
= 250 2655
imp 4237 89
all 4238
imp 4239 89
imp 4196 89
* 2655 1
= 4242 5
imp 4243 89
all 4244
imp 4245 89
imp 4246 89
imp 4241 4247
imp 4240 4248
imp 4249 89
imp 4236 4250
imp 4251 89
imp 4252 89
imp 4197 4253
imp 4254 89
imp 4255 89
imp 4195 4256
imp 4257 89
imp 4258 89
all 4259
imp 4260 89
imp 4189 4261
imp 4189 89
imp 4263 2719
imp 4264 89
imp 4262 4265
imp 4266 89
imp 3652 2766
imp 4268 89
imp 4269 89
imp 265 4270
imp 4271 89
imp 4272 89
all 4273
imp 4274 89
imp 4275 89
all 4276
imp 4277 89
= 2790 3957
imp 4279 89
imp 2788 4280
imp 4281 89
imp 4282 89
all 4283
imp 4284 89
imp 2784 4285
imp 4286 89
imp 2780 4287
imp 4288 89
imp 4194 1049
= 2728 0
imp 4291 1049
imp 1512 4214
all 4293
all 4294
imp 4295 1532
imp 4296 89
imp 4297 89
imp 265 4298
imp 4299 89
imp 4300 89
all 4301
imp 4302 89
imp 4303 89
all 4304
imp 4305 89
= 64 2630
imp 4307 89
imp 4306 4308
imp 4309 89
imp 4310 89
all 4311
imp 4312 89
imp 4291 89
imp 4314 4247
imp 4240 4315
imp 4316 89
imp 4313 4317
imp 4318 89
imp 4319 89
imp 4292 4320
imp 4321 89
imp 4322 89
imp 4290 4323
imp 4324 89
imp 4325 89
all 4326
imp 4327 89
imp 4189 4328
imp 4263 942
imp 4330 89
imp 4329 4331
imp 4332 89
imp 947 2651
all 4334
all 4335
imp 4336 1349
imp 4337 89
imp 4338 89
imp 265 4339
imp 4340 89
imp 4341 89
all 4342
imp 4343 89
imp 4344 89
all 4345
imp 4346 89
= 1128 2728
imp 4348 89
imp 532 4349
imp 4350 89
imp 4351 89
all 4352
imp 4353 89
imp 332 4354
imp 4355 89
imp 1163 4356
imp 4357 89
= 621 1
imp 4358 4359
imp 4347 4360
imp 4333 4361
imp 4289 4362
imp 4278 4363
imp 4267 4364
imp 4178 4365
all 4366
all 4367
= 184 4198
imp 4369 89
all 4370
imp 4371 89
imp 4372 3929
all 4373
all 4374
+ 2656 1
s 2635
* 4377 5
s 4378
= 4376 4379
imp 4380 89
all 4381
imp 4382 89
* 1 4379
+ 4384 2655
= 17 4385
imp 4386 89
all 4387
imp 4388 89
imp 4389 89
imp 4383 4390
imp 4391 89
imp 4392 89
imp 4375 4393
imp 4394 89
imp 4395 89
imp 265 4396
imp 4397 89
imp 4398 89
all 4399
imp 4400 89
imp 4401 89
all 4402
imp 4403 89
= 59 2728
imp 4405 89
all 4406
imp 4407 89
= 1 2655
imp 1036 4409
imp 4408 4410
all 4411
imp 4412 89
imp 4240 4413
imp 4414 89
+ 2728 1
= 4416 51
imp 4417 89
all 4418
imp 4419 89
imp 4420 3322
= 4229 0
imp 4422 3322
v n19
* 5 4424
s 4425
+ 4426 1
= 4427 291
imp 4428 89
all 4429
imp 4430 89
+ 296 4425
= 142 4432
imp 4433 89
all 4434
imp 4435 89
imp 4436 89
imp 4431 4437
imp 4438 89
imp 284 4439
imp 3861 4440
all 4441
all 4442
= 769 3868
imp 4444 89
all 4445
imp 4446 89
+ 3873 127
= 17 4448
imp 4449 89
all 4450
imp 4451 89
imp 4452 89
imp 4447 4453
imp 4454 89
imp 4455 89
imp 4443 4456
imp 4457 89
imp 4458 89
imp 265 4459
imp 4460 89
imp 4461 89
all 4462
imp 4463 89
imp 4464 89
all 4465
imp 4466 89
* 2299 2635
= 64 4468
imp 4469 89
imp 4467 4470
imp 4471 89
imp 4472 89
all 4473
imp 4474 89
= 250 2728
imp 4476 89
all 4477
imp 4478 89
imp 4422 89
* 2728 1
= 4481 5
imp 4482 89
all 4483
imp 4484 89
imp 4485 89
imp 4480 4486
imp 4479 4487
imp 4488 89
imp 4475 4489
imp 4490 89
imp 4491 89
imp 4423 4492
imp 4493 89
imp 4494 89
imp 4421 4495
imp 4496 89
imp 4497 89
all 4498
imp 4499 89
imp 4415 4500
imp 4415 89
imp 4502 2625
imp 4503 89
imp 4501 4504
imp 4505 89
= 3865 3594
imp 4507 89
all 4508
imp 4509 89
+ 3599 1799
= 17 4511
imp 4512 89
all 4513
imp 4514 89
imp 4515 89
imp 4510 4516
imp 4517 89
imp 4518 89
imp 3932 4519
imp 4520 89
imp 4521 89
imp 265 4522
imp 4523 89
imp 4524 89
all 4525
imp 4526 89
imp 4527 89
all 4528
imp 4529 89
imp 2719 1049
= 328 827
imp 4532 89
all 4533
imp 4534 89
= 7 1374
imp 4536 89
all 4537
imp 4538 89
* 827 142
+ 4540 1
= 4541 4229
imp 4542 89
imp 4539 4543
imp 4544 89
imp 4545 89
all 4546
imp 4547 89
imp 4535 4548
imp 4549 89
imp 4531 4550
imp 4551 89
imp 4420 1049
= 2630 0
imp 4554 1049
imp 1512 4440
all 4556
all 4557
imp 4558 1532
imp 4559 89
imp 4560 89
imp 265 4561
imp 4562 89
imp 4563 89
all 4564
imp 4565 89
imp 4566 89
all 4567
imp 4568 89
= 64 2635
imp 4570 89
imp 4569 4571
imp 4572 89
imp 4573 89
all 4574
imp 4575 89
imp 4554 89
imp 4577 4486
imp 4479 4578
imp 4579 89
imp 4576 4580
imp 4581 89
imp 4582 89
imp 4555 4583
imp 4584 89
imp 4585 89
imp 4553 4586
imp 4587 89
imp 4588 89
all 4589
imp 4590 89
imp 4415 4591
imp 4502 942
imp 4593 89
imp 4592 4594
imp 4595 89
imp 947 3929
all 4597
all 4598
imp 4599 1349
imp 4600 89
imp 4601 89
imp 265 4602
imp 4603 89
imp 4604 89
all 4605
imp 4606 89
imp 4607 89
all 4608
imp 4609 89
= 1128 2630
imp 4611 89
imp 532 4612
imp 4613 89
imp 4614 89
all 4615
imp 4616 89
imp 332 4617
imp 4618 89
imp 1163 4619
imp 4620 89
imp 4621 3387
imp 4610 4622
imp 4596 4623
imp 4552 4624
imp 4530 4625
imp 4506 4626
imp 4404 4627
all 4628
all 4629
all 4630
= 184 4424
imp 4632 89
all 4633
imp 4634 89
imp 4635 4214
all 4636
all 4637
+ 3866 1
s 3913
* 4640 5
s 4641
= 4639 4642
imp 4643 89
all 4644
imp 4645 89
* 1 4642
+ 4647 2728
= 17 4648
imp 4649 89
all 4650
imp 4651 89
imp 4652 89
imp 4646 4653
imp 4654 89
imp 4655 89
imp 4638 4656
imp 4657 89
imp 4658 89
imp 265 4659
imp 4660 89
imp 4661 89
all 4662
imp 4663 89
imp 4664 89
all 4665
imp 4666 89
= 59 2630
imp 4668 89
all 4669
imp 4670 89
= 1 2728
imp 1036 4672
imp 4671 4673
all 4674
imp 4675 89
imp 4479 4676
imp 4677 89
+ 2630 1
= 4679 51
imp 4680 89
all 4681
imp 4682 89
imp 4683 2923
= 4468 0
imp 4685 2923
v n20
* 5 4687
s 4688
+ 4689 1
= 4690 291
imp 4691 89
all 4692
imp 4693 89
+ 296 4688
= 142 4695
imp 4696 89
all 4697
imp 4698 89
imp 4699 89
imp 4694 4700
imp 4701 89
imp 284 4702
imp 4146 4703
all 4704
all 4705
= 769 4153
imp 4707 89
all 4708
imp 4709 89
+ 4158 127
= 17 4711
imp 4712 89
all 4713
imp 4714 89
imp 4715 89
imp 4710 4716
imp 4717 89
imp 4718 89
imp 4706 4719
imp 4720 89
imp 4721 89
imp 265 4722
imp 4723 89
imp 4724 89
all 4725
imp 4726 89
imp 4727 89
all 4728
imp 4729 89
* 2655 3913
= 64 4731
imp 4732 89
imp 4730 4733
imp 4734 89
imp 4735 89
all 4736
imp 4737 89
= 250 2630
imp 4739 89
all 4740
imp 4741 89
imp 4685 89
* 2630 1
= 4744 5
imp 4745 89
all 4746
imp 4747 89
imp 4748 89
imp 4743 4749
imp 4742 4750
imp 4751 89
imp 4738 4752
imp 4753 89
imp 4754 89
imp 4686 4755
imp 4756 89
imp 4757 89
imp 4684 4758
imp 4759 89
imp 4760 89
all 4761
imp 4762 89
imp 4678 4763
imp 4678 89
imp 4765 3322
imp 4766 89
imp 4764 4767
imp 4768 89
= 2873 2658
imp 4770 89
all 4771
imp 4772 89
+ 2663 628
= 17 4774
imp 4775 89
all 4776
imp 4777 89
imp 4778 89
imp 4773 4779
imp 4780 89
imp 4781 89
imp 4217 4782
imp 4783 89
imp 4784 89
imp 265 4785
imp 4786 89
imp 4787 89
all 4788
imp 4789 89
imp 4790 89
all 4791
imp 4792 89
= 2910 4468
imp 4794 89
imp 2909 4795
imp 4796 89
imp 4797 89
all 4798
imp 4799 89
imp 2905 4800
imp 4801 89
imp 1798 4802
imp 4803 89
imp 4683 1049
= 2635 0
imp 4806 1049
imp 1512 4703
all 4808
all 4809
imp 4810 1532
imp 4811 89
imp 4812 89
imp 265 4813
imp 4814 89
imp 4815 89
all 4816
imp 4817 89
imp 4818 89
all 4819
imp 4820 89
= 64 3913
imp 4822 89
imp 4821 4823
imp 4824 89
imp 4825 89
all 4826
imp 4827 89
imp 4806 89
imp 4829 4749
imp 4742 4830
imp 4831 89
imp 4828 4832
imp 4833 89
imp 4834 89
imp 4807 4835
imp 4836 89
imp 4837 89
imp 4805 4838
imp 4839 89
imp 4840 89
all 4841
imp 4842 89
imp 4678 4843
imp 4765 942
imp 4845 89
imp 4844 4846
imp 4847 89
imp 947 4214
all 4849
all 4850
imp 4851 1349
imp 4852 89
imp 4853 89
imp 265 4854
imp 4855 89
imp 4856 89
all 4857
imp 4858 89
imp 4859 89
all 4860
imp 4861 89
= 1128 2635
imp 4863 89
imp 532 4864
imp 4865 89
imp 4866 89
all 4867
imp 4868 89
imp 332 4869
imp 4870 89
imp 1163 4871
imp 4872 89
imp 4873 3387
imp 4862 4874
imp 4848 4875
imp 4804 4876
imp 4793 4877
imp 4769 4878
imp 4667 4879
all 4880
all 4881
all 4882
all 4883
= 184 4687
imp 4885 89
all 4886
imp 4887 89
imp 4888 4440
all 4889
all 4890
+ 4151 1
s 4198
* 4893 5
s 4894
= 4892 4895
imp 4896 89
all 4897
imp 4898 89
* 1 4895
+ 4900 2630
= 17 4901
imp 4902 89
all 4903
imp 4904 89
imp 4905 89
imp 4899 4906
imp 4907 89
imp 4908 89
imp 4891 4909
imp 4910 89
imp 4911 89
imp 265 4912
imp 4913 89
imp 4914 89
all 4915
imp 4916 89
imp 4917 89
all 4918
imp 4919 89
= 59 2635
imp 4921 89
all 4922
imp 4923 89
= 1 2630
imp 1036 4925
imp 4924 4926
all 4927
imp 4928 89
imp 4742 4929
imp 4930 89
+ 2635 1
= 4932 51
imp 4933 89
all 4934
imp 4935 89
imp 4936 2779
= 4731 0
imp 4938 2779
v n21
* 5 4940
s 4941
+ 4942 1
= 4943 291
imp 4944 89
all 4945
imp 4946 89
+ 296 4941
= 142 4948
imp 4949 89
all 4950
imp 4951 89
imp 4952 89
imp 4947 4953
imp 4954 89
imp 284 4955
imp 2808 4956
all 4957
all 4958
imp 4959 2827
imp 4960 89
imp 4961 89
imp 265 4962
imp 4963 89
imp 4964 89
all 4965
imp 4966 89
imp 4967 89
all 4968
imp 4969 89
* 2728 4198
= 64 4971
imp 4972 89
imp 4970 4973
imp 4974 89
imp 4975 89
all 4976
imp 4977 89
= 250 2635
imp 4979 89
all 4980
imp 4981 89
imp 4938 89
* 2635 1
= 4984 5
imp 4985 89
all 4986
imp 4987 89
imp 4988 89
imp 4983 4989
imp 4982 4990
imp 4991 89
imp 4978 4992
imp 4993 89
imp 4994 89
imp 4939 4995
imp 4996 89
imp 4997 89
imp 4937 4998
imp 4999 89
imp 5000 89
all 5001
imp 5002 89
imp 4931 5003
imp 4931 89
imp 5005 1507
imp 5006 89
imp 5004 5007
imp 5008 89
imp 2869 4440
all 5010
all 5011
imp 5012 2890
imp 5013 89
imp 5014 89
imp 265 5015
imp 5016 89
imp 5017 89
all 5018
imp 5019 89
imp 5020 89
all 5021
imp 5022 89
= 2910 4731
imp 5024 89
imp 2909 5025
imp 5026 89
imp 5027 89
all 5028
imp 5029 89
imp 2905 5030
imp 5031 89
imp 1798 5032
imp 5033 89
imp 4936 1049
= 3913 0
imp 5036 1049
imp 1512 4956
all 5038
all 5039
imp 5040 1532
imp 5041 89
imp 5042 89
imp 265 5043
imp 5044 89
imp 5045 89
all 5046
imp 5047 89
imp 5048 89
all 5049
imp 5050 89
= 64 4198
imp 5052 89
imp 5051 5053
imp 5054 89
imp 5055 89
all 5056
imp 5057 89
imp 5036 89
imp 5059 4989
imp 4982 5060
imp 5061 89
imp 5058 5062
imp 5063 89
imp 5064 89
imp 5037 5065
imp 5066 89
imp 5067 89
imp 5035 5068
imp 5069 89
imp 5070 89
all 5071
imp 5072 89
imp 4931 5073
imp 5005 942
imp 5075 89
imp 5074 5076
imp 5077 89
imp 947 4440
all 5079
all 5080
imp 5081 1349
imp 5082 89
imp 5083 89
imp 265 5084
imp 5085 89
imp 5086 89
all 5087
imp 5088 89
imp 5089 89
all 5090
imp 5091 89
= 1128 3913
imp 5093 89
imp 532 5094
imp 5095 89
imp 5096 89
all 5097
imp 5098 89
imp 332 5099
imp 5100 89
imp 1163 5101
imp 5102 89
imp 5103 3387
imp 5092 5104
imp 5078 5105
imp 5034 5106
imp 5023 5107
imp 5009 5108
imp 4920 5109
all 5110
all 5111
all 5112
all 5113
all 5114
= 184 4940
imp 5116 89
all 5117
imp 5118 89
imp 5119 4703
all 5120
all 5121
s 4424
* 5123 5
s 5124
= 3194 5125
imp 5126 89
all 5127
imp 5128 89
* 1 5125
+ 5130 827
= 17 5131
imp 5132 89
all 5133
imp 5134 89
imp 5135 89
imp 5129 5136
imp 5137 89
imp 5138 89
imp 5122 5139
imp 5140 89
imp 5141 89
imp 265 5142
imp 5143 89
imp 5144 89
all 5145
imp 5146 89
imp 5147 89
all 5148
imp 5149 89
= 59 3913
imp 5151 89
all 5152
imp 5153 89
= 1 2635
imp 1036 5155
imp 5154 5156
all 5157
imp 5158 89
imp 4982 5159
imp 5160 89
+ 3913 1
= 5162 51
imp 5163 89
all 5164
imp 5165 89
imp 5166 2779
* 628 4198
= 5168 0
imp 5169 2779
v n22
* 5 5171
s 5172
+ 5173 1
= 5174 291
imp 5175 89
all 5176
imp 5177 89
+ 296 5172
= 142 5179
imp 5180 89
all 5181
imp 5182 89
imp 5183 89
imp 5178 5184
imp 5185 89
imp 284 5186
imp 2808 5187
all 5188
all 5189
imp 5190 2827
imp 5191 89
imp 5192 89
imp 265 5193
imp 5194 89
imp 5195 89
all 5196
imp 5197 89
imp 5198 89
all 5199
imp 5200 89
* 794 4424
= 64 5202
imp 5203 89
imp 5201 5204
imp 5205 89
imp 5206 89
all 5207
imp 5208 89
= 250 3913
imp 5210 89
all 5211
imp 5212 89
imp 5169 89
* 3913 1
= 5215 5
imp 5216 89
all 5217
imp 5218 89
imp 5219 89
imp 5214 5220
imp 5213 5221
imp 5222 89
imp 5209 5223
imp 5224 89
imp 5225 89
imp 5170 5226
imp 5227 89
imp 5228 89
imp 5167 5229
imp 5230 89
imp 5231 89
all 5232
imp 5233 89
imp 5161 5234
imp 5161 89
imp 5236 1507
imp 5237 89
imp 5235 5238
imp 5239 89
imp 2869 4703
all 5241
all 5242
imp 5243 2890
imp 5244 89
imp 5245 89
imp 265 5246
imp 5247 89
imp 5248 89
all 5249
imp 5250 89
imp 5251 89
all 5252
imp 5253 89
= 2910 5168
imp 5255 89
imp 2909 5256
imp 5257 89
imp 5258 89
all 5259
imp 5260 89
imp 2905 5261
imp 5262 89
imp 1798 5263
imp 5264 89
imp 5166 1049
= 4198 0
imp 5267 1049
imp 1512 5187
all 5269
all 5270
imp 5271 1532
imp 5272 89
imp 5273 89
imp 265 5274
imp 5275 89
imp 5276 89
all 5277
imp 5278 89
imp 5279 89
all 5280
imp 5281 89
= 64 4424
imp 5283 89
imp 5282 5284
imp 5285 89
imp 5286 89
all 5287
imp 5288 89
imp 5267 89
imp 5290 5220
imp 5213 5291
imp 5292 89
imp 5289 5293
imp 5294 89
imp 5295 89
imp 5268 5296
imp 5297 89
imp 5298 89
imp 5266 5299
imp 5300 89
imp 5301 89
all 5302
imp 5303 89
imp 5161 5304
imp 5236 942
imp 5306 89
imp 5305 5307
imp 5308 89
imp 947 4703
all 5310
all 5311
imp 5312 1349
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
= 1128 4198
imp 5324 89
imp 532 5325
imp 5326 89
imp 5327 89
all 5328
imp 5329 89
imp 332 5330
imp 5331 89
imp 1163 5332
imp 5333 89
imp 5334 3387
imp 5323 5335
imp 5309 5336
imp 5265 5337
imp 5254 5338
imp 5240 5339
imp 5150 5340
all 5341
all 5342
all 5343
all 5344
all 5345
all 5346
= 184 5171
imp 5348 89
all 5349
imp 5350 89
imp 5351 2315
all 5352
all 5353
s 4687
* 5355 5
s 5356
= 3194 5357
imp 5358 89
all 5359
imp 5360 89
* 1 5357
+ 5362 827
= 17 5363
imp 5364 89
all 5365
imp 5366 89
imp 5367 89
imp 5361 5368
imp 5369 89
imp 5370 89
imp 5354 5371
imp 5372 89
imp 5373 89
imp 265 5374
imp 5375 89
imp 5376 89
all 5377
imp 5378 89
imp 5379 89
all 5380
imp 5381 89
* 628 4424
= 5383 0
imp 5384 2779
* 794 4687
= 64 5386
imp 5387 89
imp 3256 5388
imp 5389 89
imp 5390 89
all 5391
imp 5392 89
imp 5384 89
imp 5394 3275
imp 3268 5395
imp 5396 89
imp 5393 5397
imp 5398 89
imp 5399 89
imp 5385 5400
imp 5401 89
imp 5402 89
imp 3239 5403
imp 5404 89
imp 5405 89
all 5406
imp 5407 89
imp 3233 5408
imp 5409 3293
imp 5410 89
= 2910 5383
imp 5412 89
imp 2909 5413
imp 5414 89
imp 5415 89
all 5416
imp 5417 89
imp 2905 5418
imp 5419 89
imp 1798 5420
imp 5421 89
= 4424 0
imp 5423 1049
= 64 4687
imp 5425 89
imp 3337 5426
imp 5427 89
imp 5428 89
all 5429
imp 5430 89
imp 5423 89
imp 5432 3275
imp 3268 5433
imp 5434 89
imp 5431 5435
imp 5436 89
imp 5437 89
imp 5424 5438
imp 5439 89
imp 5440 89
imp 3321 5441
imp 5442 89
imp 5443 89
all 5444
imp 5445 89
imp 3233 5446
imp 5447 3362
imp 5448 89
= 1128 4424
imp 5450 89
imp 532 5451
imp 5452 89
imp 5453 89
all 5454
imp 5455 89
imp 332 5456
imp 5457 89
imp 1163 5458
imp 5459 89
imp 5460 3387
imp 3375 5461
imp 5449 5462
imp 5422 5463
imp 3309 5464
imp 5411 5465
imp 5382 5466
all 5467
all 5468
all 5469
all 5470
all 5471
all 5472
all 5473
imp 3189 5474
* 628 4687
= 5476 0
imp 5477 2779
* 794 4940
= 64 5479
imp 5480 89
imp 3256 5481
imp 5482 89
imp 5483 89
all 5484
imp 5485 89
imp 5477 89
imp 5487 3275
imp 3268 5488
imp 5489 89
imp 5486 5490
imp 5491 89
imp 5492 89
imp 5478 5493
imp 5494 89
imp 5495 89
imp 3239 5496
imp 5497 89
imp 5498 89
all 5499
imp 5500 89
imp 3233 5501
imp 5502 3293
imp 5503 89
= 2910 5476
imp 5505 89
imp 2909 5506
imp 5507 89
imp 5508 89
all 5509
imp 5510 89
imp 2905 5511
imp 5512 89
imp 1798 5513
imp 5514 89
= 4687 0
imp 5516 1049
= 64 4940
imp 5518 89
imp 3337 5519
imp 5520 89
imp 5521 89
all 5522
imp 5523 89
imp 5516 89
imp 5525 3275
imp 3268 5526
imp 5527 89
imp 5524 5528
imp 5529 89
imp 5530 89
imp 5517 5531
imp 5532 89
imp 5533 89
imp 3321 5534
imp 5535 89
imp 5536 89
all 5537
imp 5538 89
imp 3233 5539
imp 5540 3362
imp 5541 89
= 1128 4687
imp 5543 89
imp 532 5544
imp 5545 89
imp 5546 89
all 5547
imp 5548 89
imp 332 5549
imp 5550 89
imp 1163 5551
imp 5552 89
imp 5553 3387
imp 3375 5554
imp 5542 5555
imp 5515 5556
imp 3309 5557
imp 5504 5558
imp 3218 5559
all 5560
all 5561
all 5562
all 5563
all 5564
all 5565
all 5566
imp 3189 5567
all 5568
hyp
spec 3404 1374 5570
spec 5569 827 5571
spec 5475 794 5572
mp 3446 5573 5570
spec 5347 621 5574
spec 5115 285 5575
spec 4884 142 5576
spec 4631 127 5577
spec 4368 17 5578
spec 4142 5 5579
spec 3857 1 5580
mp 3619 5581 5570
mp 3584 5582 5570
mp 3539 5583 5570
= 3749 5
imp 5585 89
imp 3748 5586
imp 5587 89
imp 5588 89
all 5589
imp 5590 89
imp 3744 5591
imp 5592 89
imp 3740 5593
imp 5594 89
* 621 1374
* 1 1799
= 3257 5597
= 2749 3594
imp 5599 89
all 5600
imp 5601 89
+ 3599 1374
= 17 5603
imp 5604 89
all 5605
imp 5606 89
imp 5607 89
imp 5602 5608
imp 5609 89
imp 5610 89
imp 3591 5611
imp 5612 89
imp 5613 89
imp 265 5614
imp 5615 89
imp 5616 89
all 5617
imp 5618 89
imp 5619 89
all 5620
imp 5621 89
= 3865 2658
imp 5623 89
all 5624
imp 5625 89
+ 2663 1799
= 17 5627
imp 5628 89
all 5629
imp 5630 89
imp 5631 89
imp 5626 5632
imp 5633 89
imp 5634 89
imp 3622 5635
imp 5636 89
imp 5637 89
imp 265 5638
imp 5639 89
imp 5640 89
all 5641
imp 5642 89
imp 5643 89
all 5644
imp 5645 89
imp 3622 2672
imp 5647 89
imp 5648 89
imp 265 5649
imp 5650 89
imp 5651 89
all 5652
imp 5653 89
imp 5654 89
all 5655
imp 5656 89
= 794 1
imp 5657 5658
imp 5646 5659
= 323 3868
imp 5661 89
all 5662
imp 5663 89
+ 3873 142
= 17 5665
imp 5666 89
all 5667
imp 5668 89
imp 5669 89
imp 5664 5670
imp 5671 89
imp 5672 89
imp 3864 5673
imp 5674 89
imp 5675 89
imp 265 5676
imp 5677 89
imp 5678 89
all 5679
imp 5680 89
imp 5681 89
all 5682
imp 5683 89
imp 3864 4456
imp 5685 89
imp 5686 89
imp 265 5687
imp 5688 89
imp 5689 89
all 5690
imp 5691 89
imp 5692 89
all 5693
imp 5694 89
imp 5695 119
imp 5684 5696
all 5697
imp 4336 982
imp 5699 89
imp 5700 89
imp 265 5701
imp 5702 89
imp 5703 89
all 5704
imp 5705 89
imp 5706 89
all 5707
imp 5708 89
imp 5709 119
imp 4347 5710
all 5711
all 5712
spec 1365 794 5570
spec 5713 827 5714
spec 5698 628 5715
spec 5660 621 5716
mp 5622 5717 5570
mp 3619 5718 5570
refl 3240
law 5720
subst 5598 628 621 5719 5721
subst 5595 3240 5596 5722 5570
mp 3525 5584 5723
mp 3513 5724 5570
mp 3435 5725 5570
mp 2990 5726 5570
intro 5727
intro 5728
intro 5729
intro 5730
intro 5731
intro 5732
intro 5733
intro 5734
gen 5735
gen 5736
gen 5737
gen 5738
gen 5739
gen 5740
gen 5741
gen 5742
intro 5743
gen 5744
gen 5745
gen 5746
intro 5747
imp 3451 940
imp 2719 940
imp 947 3468
all 5751
all 5752
imp 5753 982
imp 5754 89
imp 5755 89
imp 265 5756
imp 5757 89
imp 5758 89
all 5759
imp 5760 89
imp 5761 89
all 5762
imp 5763 89
= 64 827
imp 5765 89
imp 5764 5766
imp 5767 89
imp 5768 89
all 5769
imp 5770 89
imp 2719 89
imp 5772 3493
imp 2608 5773
imp 5774 89
imp 5771 5775
imp 5776 89
imp 5777 89
imp 5750 5778
imp 5779 89
imp 5780 89
imp 5749 5781
imp 5782 89
imp 5783 89
all 5784
imp 5785 89
imp 3446 5786
imp 3509 206
imp 5788 89
imp 5787 5789
imp 5790 89
imp 5791 89
all 5792
imp 2625 940
= 64 1374
imp 5795 89
imp 1080 5796
imp 5797 89
imp 5798 89
all 5799
imp 5800 89
imp 2625 89
imp 5802 1097
imp 1091 5803
imp 5804 89
imp 5801 5805
imp 5806 89
imp 5807 89
imp 5794 5808
imp 5809 89
imp 5810 89
imp 1048 5811
imp 5812 89
imp 5813 89
all 5814
imp 5815 89
imp 1043 5816
imp 5817 1115
imp 5818 89
imp 5819 89
all 5820
imp 5821 89
spec 1121 621 5570
spec 5822 628 5823
= 142 5
imp 787 2744
all 5826
all 5827
imp 5828 881
imp 5829 89
imp 5830 89
imp 265 5831
imp 5832 89
imp 5833 89
all 5834
imp 5835 89
imp 5836 89
all 5837
imp 5838 89
imp 5839 89
all 5840
imp 787 3468
all 5842
all 5843
imp 5844 881
imp 5845 89
imp 5846 89
imp 265 5847
imp 5848 89
imp 5849 89
all 5850
imp 5851 89
imp 5852 89
all 5853
imp 5854 89
imp 5855 89
all 5856
imp 5857 89
spec 1126 794 5570
spec 5858 1 5859
= 285 17
imp 3386 89
all 5862
imp 2990 89
all 5864
imp 5865 89
spec 1171 794 5570
spec 5866 1 5867
= 621 127
= 628 1
* 1 142
= 5871 142
imp 5753 1349
imp 5873 89
imp 5874 89
imp 265 5875
imp 5876 89
imp 5877 89
all 5878
imp 5879 89
imp 5880 89
all 5881
imp 5882 89
imp 3909 1049
imp 1512 3929
all 5885
all 5886
imp 5887 1532
imp 5888 89
imp 5889 89
imp 265 5890
imp 5891 89
imp 5892 89
all 5893
imp 5894 89
imp 5895 89
all 5896
imp 5897 89
imp 5898 3339
imp 5899 89
imp 5900 89
all 5901
imp 5902 89
imp 3345 3975
imp 3968 5904
imp 5905 89
imp 5903 5906
imp 5907 89
imp 5908 89
imp 3323 5909
imp 5910 89
imp 5911 89
imp 5884 5912
imp 5913 89
imp 5914 89
all 5915
imp 5916 89
imp 3904 5917
imp 3991 942
imp 5919 89
imp 5918 5920
imp 5921 89
= 4150 3868
imp 5923 89
all 5924
imp 5925 89
+ 3873 2299
= 17 5927
imp 5928 89
all 5929
imp 5930 89
imp 5931 89
imp 5926 5932
imp 5933 89
imp 5934 89
imp 3864 5935
imp 5936 89
imp 5937 89
imp 265 5938
imp 5939 89
imp 5940 89
all 5941
imp 5942 89
imp 5943 89
all 5944
imp 5945 89
= 4376 4153
imp 5947 89
all 5948
imp 5949 89
+ 4158 2655
= 17 5951
imp 5952 89
all 5953
imp 5954 89
imp 5955 89
imp 5950 5956
imp 5957 89
imp 5958 89
imp 4149 5959
imp 5960 89
imp 5961 89
imp 265 5962
imp 5963 89
imp 5964 89
all 5965
imp 5966 89
imp 5967 89
all 5968
imp 5969 89
imp 4194 1268
imp 2923 1268
imp 2869 4214
all 5973
all 5974
imp 5975 3778
imp 5976 89
imp 5977 89
imp 265 5978
imp 5979 89
imp 5980 89
all 5981
imp 5982 89
imp 5983 89
all 5984
imp 5985 89
imp 5986 2940
imp 5987 89
imp 5988 89
all 5989
imp 5990 89
imp 2946 4247
imp 4240 5992
imp 5993 89
imp 5991 5994
imp 5995 89
imp 5996 89
imp 5972 5997
imp 5998 89
imp 5999 89
imp 5971 6000
imp 6001 89
imp 6002 89
all 6003
imp 6004 89
imp 4189 6005
imp 4263 1049
imp 6007 89
imp 6006 6008
imp 6009 89
imp 1273 2651
all 6011
all 6012
imp 6013 3827
imp 6014 89
imp 6015 89
imp 265 6016
imp 6017 89
imp 6018 89
all 6019
imp 6020 89
imp 6021 89
all 6022
imp 6023 89
= 1481 1799
imp 6025 89
imp 1145 6026
imp 6027 89
imp 6028 89
all 6029
imp 6030 89
imp 602 6031
imp 6032 89
imp 1480 6033
imp 6034 89
imp 6035 1035
imp 6024 6036
imp 6010 6037
imp 5970 6038
= 4639 4379
imp 6040 89
all 6041
imp 6042 89
+ 4384 2728
= 17 6044
imp 6045 89
all 6046
imp 6047 89
imp 6048 89
imp 6043 6049
imp 6050 89
imp 6051 89
imp 4375 6052
imp 6053 89
imp 6054 89
imp 265 6055
imp 6056 89
imp 6057 89
all 6058
imp 6059 89
imp 6060 89
all 6061
imp 6062 89
imp 4420 1507
imp 2803 1507
imp 3708 4440
all 6066
all 6067
imp 6068 4060
imp 6069 89
imp 6070 89
imp 265 6071
imp 6072 89
imp 6073 89
all 6074
imp 6075 89
imp 6076 89
all 6077
imp 6078 89
imp 6079 2840
imp 6080 89
imp 6081 89
all 6082
imp 6083 89
imp 2846 4486
imp 4479 6085
imp 6086 89
imp 6084 6087
imp 6088 89
imp 6089 89
imp 6065 6090
imp 6091 89
imp 6092 89
imp 6064 6093
imp 6094 89
imp 6095 89
all 6096
imp 6097 89
imp 4415 6098
imp 4502 1268
imp 6100 89
imp 6099 6101
imp 6102 89
imp 5887 4111
imp 6104 89
imp 6105 89
imp 265 6106
imp 6107 89
imp 6108 89
all 6109
imp 6110 89
imp 6111 89
all 6112
imp 6113 89
= 1128 2299
imp 6115 89
imp 532 6116
imp 6117 89
imp 6118 89
all 6119
imp 6120 89
imp 332 6121
imp 6122 89
imp 1163 6123
imp 6124 89
imp 6125 1035
imp 6114 6126
imp 6103 6127
imp 6063 6128
all 6129
= 4892 4642
imp 6131 89
all 6132
imp 6133 89
+ 4647 2630
= 17 6135
imp 6136 89
all 6137
imp 6138 89
imp 6139 89
imp 6134 6140
imp 6141 89
imp 6142 89
imp 4638 6143
imp 6144 89
imp 6145 89
imp 265 6146
imp 6147 89
imp 6148 89
all 6149
imp 6150 89
imp 6151 89
all 6152
imp 6153 89
imp 4043 1049
imp 4821 4073
imp 6156 89
imp 6157 89
all 6158
imp 6159 89
imp 4079 4749
imp 4742 6161
imp 6162 89
imp 6160 6163
imp 6164 89
imp 6165 89
imp 6155 6166
imp 6167 89
imp 6168 89
imp 4805 6169
imp 6170 89
imp 6171 89
all 6172
imp 6173 89
imp 4678 6174
imp 6175 4846
imp 6176 89
imp 4133 1035
imp 4862 6178
imp 6177 6179
imp 6154 6180
all 6181
all 6182
= 3102 4895
imp 6184 89
all 6185
imp 6186 89
+ 4900 621
= 17 6188
imp 6189 89
all 6190
imp 6191 89
imp 6192 89
imp 6187 6193
imp 6194 89
imp 6195 89
imp 4891 6196
imp 6197 89
imp 6198 89
imp 265 6199
imp 6200 89
imp 6201 89
all 6202
imp 6203 89
imp 6204 89
all 6205
imp 6206 89
imp 5051 1305
imp 6208 89
imp 6209 89
all 6210
imp 6211 89
imp 1311 4989
imp 4982 6213
imp 6214 89
imp 6212 6215
imp 6216 89
imp 6217 89
imp 1798 6218
imp 6219 89
imp 6220 89
imp 5035 6221
imp 6222 89
imp 6223 89
all 6224
imp 6225 89
imp 4931 6226
imp 6227 5076
imp 6228 89
imp 5092 3168
imp 6229 6230
imp 6207 6231
all 6232
all 6233
all 6234
imp 4810 3115
imp 6236 89
imp 6237 89
imp 265 6238
imp 6239 89
imp 6240 89
all 6241
imp 6242 89
imp 6243 89
all 6244
imp 6245 89
imp 5282 1305
imp 6247 89
imp 6248 89
all 6249
imp 6250 89
imp 1311 5220
imp 5213 6252
imp 6253 89
imp 6251 6254
imp 6255 89
imp 6256 89
imp 1798 6257
imp 6258 89
imp 6259 89
imp 5266 6260
imp 6261 89
imp 6262 89
all 6263
imp 6264 89
imp 5161 6265
imp 6266 5307
imp 6267 89
imp 5323 3168
imp 6268 6269
imp 6246 6270
all 6271
all 6272
all 6273
all 6274
imp 4189 6275
spec 3177 1374 5570
spec 6276 1799 6277
mp 3904 6278 5570
spec 6235 827 6279
spec 6183 17 6280
spec 6130 5 6281
spec 6039 1 6282
mp 5946 6283 5570
mp 5922 6284 5570
mp 5883 6285 5570
mp 3386 6286 5570
refl 1
law 6288
subst 3183 1 51 6287 6289
spec 56 127 5570
subst 5872 51 1 6290 6291
= 2910 2655
imp 6293 89
imp 2909 6294
imp 6295 89
imp 6296 89
all 6297
imp 6298 89
imp 2905 6299
imp 6300 89
imp 1798 6301
imp 6302 89
imp 2869 3468
all 6304
all 6305
imp 6306 2890
imp 6307 89
imp 6308 89
imp 265 6309
imp 6310 89
imp 6311 89
all 6312
imp 6313 89
imp 6314 89
all 6315
imp 6316 89
imp 3909 2779
imp 4043 2779
imp 2808 3929
all 6320
all 6321
imp 6322 2827
imp 6323 89
imp 6324 89
imp 265 6325
imp 6326 89
imp 6327 89
all 6328
imp 6329 89
imp 6330 89
all 6331
imp 6332 89
imp 6333 4073
imp 6334 89
imp 6335 89
all 6336
imp 6337 89
imp 6338 4082
imp 6339 89
imp 6340 89
imp 6319 6341
imp 6342 89
imp 6343 89
imp 6318 6344
imp 6345 89
imp 6346 89
all 6347
imp 6348 89
imp 3904 6349
imp 3991 1507
imp 6351 89
imp 6350 6352
imp 6353 89
* 1374 2655
= 2790 6355
imp 6356 89
imp 2788 6357
imp 6358 89
imp 6359 89
all 6360
imp 6361 89
imp 2784 6362
imp 6363 89
imp 2780 6364
imp 6365 89
imp 2727 3468
all 6367
all 6368
imp 6369 2766
imp 6370 89
imp 6371 89
imp 265 6372
imp 6373 89
imp 6374 89
all 6375
imp 6376 89
imp 6377 89
all 6378
imp 6379 89
imp 3909 2625
= 6355 0
imp 6382 2625
imp 2634 3929
all 6384
all 6385
imp 6386 2672
imp 6387 89
imp 6388 89
imp 265 6389
imp 6390 89
imp 6391 89
all 6392
imp 6393 89
imp 6394 89
all 6395
imp 6396 89
* 1799 2728
= 64 6398
imp 6399 89
imp 6397 6400
imp 6401 89
imp 6402 89
all 6403
imp 6404 89
imp 6382 89
imp 6406 3975
imp 3968 6407
imp 6408 89
imp 6405 6409
imp 6410 89
imp 6411 89
imp 6383 6412
imp 6413 89
imp 6414 89
imp 6381 6415
imp 6416 89
imp 6417 89
all 6418
imp 6419 89
imp 3904 6420
imp 3991 2719
imp 6422 89
imp 6421 6423
imp 6424 89
imp 4194 3322
= 6398 0
imp 6427 3322
imp 3861 4214
all 6429
all 6430
imp 6431 4456
imp 6432 89
imp 6433 89
imp 265 6434
imp 6435 89
imp 6436 89
all 6437
imp 6438 89
imp 6439 89
all 6440
imp 6441 89
* 2299 2630
= 64 6443
imp 6444 89
imp 6442 6445
imp 6446 89
imp 6447 89
all 6448
imp 6449 89
imp 6427 89
imp 6451 4247
imp 4240 6452
imp 6453 89
imp 6450 6454
imp 6455 89
imp 6456 89
imp 6428 6457
imp 6458 89
imp 6459 89
imp 6426 6460
imp 6461 89
imp 6462 89
all 6463
imp 6464 89
imp 4189 6465
imp 4263 2625
imp 6467 89
imp 6466 6468
imp 6469 89
imp 3588 2651
all 6471
all 6472
imp 6473 4519
imp 6474 89
imp 6475 89
imp 265 6476
imp 6477 89
imp 6478 89
all 6479
imp 6480 89
imp 6481 89
all 6482
imp 6483 89
imp 2719 2778
* 827 794
+ 6486 1
= 6487 6398
imp 6488 89
imp 4539 6489
imp 6490 89
imp 6491 89
all 6492
imp 6493 89
imp 4535 6494
imp 6495 89
imp 6485 6496
imp 6497 89
= 1146 1799
imp 6499 89
imp 1145 6500
imp 6501 89
imp 6502 89
all 6503
imp 6504 89
imp 602 6505
imp 6506 89
imp 943 6507
imp 6508 89
imp 4194 2778
imp 4291 2778
imp 2727 4214
all 6512
all 6513
imp 6514 3665
imp 6515 89
imp 6516 89
imp 265 6517
imp 6518 89
imp 6519 89
all 6520
imp 6521 89
imp 6522 89
all 6523
imp 6524 89
imp 6525 4308
imp 6526 89
imp 6527 89
all 6528
imp 6529 89
imp 6530 4317
imp 6531 89
imp 6532 89
imp 6511 6533
imp 6534 89
imp 6535 89
imp 6510 6536
imp 6537 89
imp 6538 89
all 6539
imp 6540 89
imp 4189 6541
imp 4263 2779
imp 6543 89
imp 6542 6544
imp 6545 89
imp 3708 2651
all 6547
all 6548
imp 6549 3728
imp 6550 89
imp 6551 89
imp 265 6552
imp 6553 89
imp 6554 89
all 6555
imp 6556 89
imp 6557 89
all 6558
imp 6559 89
imp 1507 206
* 621 5
+ 6562 1
= 6563 2728
imp 6564 89
imp 3748 6565
imp 6566 89
imp 6567 89
all 6568
imp 6569 89
imp 3744 6570
imp 6571 89
imp 6561 6572
imp 6573 89
= 628 59
imp 6574 6575
imp 6560 6576
imp 6546 6577
imp 6509 6578
imp 6024 6579
imp 6010 6580
imp 6498 6581
imp 6484 6582
imp 6470 6583
imp 4420 2923
= 6443 0
imp 6586 2923
imp 4146 4440
all 6588
all 6589
imp 6590 4719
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
* 2655 2635
= 64 6602
imp 6603 89
imp 6601 6604
imp 6605 89
imp 6606 89
all 6607
imp 6608 89
imp 6586 89
imp 6610 4486
imp 4479 6611
imp 6612 89
imp 6609 6613
imp 6614 89
imp 6615 89
imp 6587 6616
imp 6617 89
imp 6618 89
imp 6585 6619
imp 6620 89
imp 6621 89
all 6622
imp 6623 89
imp 4415 6624
imp 4502 3322
imp 6626 89
imp 6625 6627
imp 6628 89
= 4150 2658
imp 6630 89
all 6631
imp 6632 89
+ 2663 2299
= 17 6634
imp 6635 89
all 6636
imp 6637 89
imp 6638 89
imp 6633 6639
imp 6640 89
imp 6641 89
imp 6386 6642
imp 6643 89
imp 6644 89
imp 265 6645
imp 6646 89
imp 6647 89
all 6648
imp 6649 89
imp 6650 89
all 6651
imp 6652 89
imp 2625 2719
= 328 1374
imp 6655 89
all 6656
imp 6657 89
= 7 1799
imp 6659 89
all 6660
imp 6661 89
* 1374 827
+ 6663 1
= 6664 6443
imp 6665 89
imp 6662 6666
imp 6667 89
imp 6668 89
all 6669
imp 6670 89
imp 6658 6671
imp 6672 89
imp 6654 6673
imp 6674 89
imp 5887 3115
imp 6676 89
imp 6677 89
imp 265 6678
imp 6679 89
imp 6680 89
all 6681
imp 6682 89
imp 6683 89
all 6684
imp 6685 89
+ 1451 1
= 6687 2299
imp 6688 89
imp 1460 6689
imp 6690 89
imp 6691 89
all 6692
imp 6693 89
imp 473 6694
imp 6695 89
imp 1373 6696
imp 6697 89
imp 4420 2719
imp 4554 2719
imp 3588 4440
all 6701
all 6702
imp 6703 3945
imp 6704 89
imp 6705 89
imp 265 6706
imp 6707 89
imp 6708 89
all 6709
imp 6710 89
imp 6711 89
all 6712
imp 6713 89
imp 6714 4571
imp 6715 89
imp 6716 89
all 6717
imp 6718 89
imp 6719 4580
imp 6720 89
imp 6721 89
imp 6700 6722
imp 6723 89
imp 6724 89
imp 6699 6725
imp 6726 89
imp 6727 89
all 6728
imp 6729 89
imp 4415 6730
imp 4502 2778
imp 6732 89
imp 6731 6733
imp 6734 89
= 323 2813
imp 6736 89
all 6737
imp 6738 89
+ 2818 142
= 17 6740
imp 6741 89
all 6742
imp 6743 89
imp 6744 89
imp 6739 6745
imp 6746 89
imp 6747 89
imp 6322 6748
imp 6749 89
imp 6750 89
imp 265 6751
imp 6752 89
imp 6753 89
all 6754
imp 6755 89
imp 6756 89
all 6757
imp 6758 89
= 794 70
imp 4621 6760
imp 6759 6761
imp 6735 6762
imp 6698 6763
imp 6686 6764
imp 6103 6765
imp 6675 6766
imp 6653 6767
imp 6629 6768
all 6769
imp 4683 2803
= 6602 0
imp 6772 2803
imp 4372 4703
all 6774
all 6775
= 769 4379
imp 6777 89
all 6778
imp 6779 89
+ 4384 127
= 17 6781
imp 6782 89
all 6783
imp 6784 89
imp 6785 89
imp 6780 6786
imp 6787 89
imp 6788 89
imp 6776 6789
imp 6790 89
imp 6791 89
imp 265 6792
imp 6793 89
imp 6794 89
all 6795
imp 6796 89
imp 6797 89
all 6798
imp 6799 89
* 2728 3913
= 64 6801
imp 6802 89
imp 6800 6803
imp 6804 89
imp 6805 89
all 6806
imp 6807 89
imp 6772 89
imp 6809 4749
imp 4742 6810
imp 6811 89
imp 6808 6812
imp 6813 89
imp 6814 89
imp 6773 6815
imp 6816 89
imp 6817 89
imp 6771 6818
imp 6819 89
imp 6820 89
all 6821
imp 6822 89
imp 4678 6823
imp 4765 2923
imp 6825 89
imp 6824 6826
imp 6827 89
= 4376 3868
imp 6829 89
all 6830
imp 6831 89
+ 3873 2655
= 17 6833
imp 6834 89
all 6835
imp 6836 89
imp 6837 89
imp 6832 6838
imp 6839 89
imp 6840 89
imp 6431 6841
imp 6842 89
imp 6843 89
imp 265 6844
imp 6845 89
imp 6846 89
all 6847
imp 6848 89
imp 6849 89
all 6850
imp 6851 89
imp 3322 2625
= 328 1799
imp 6854 89
all 6855
imp 6856 89
= 7 2299
imp 6858 89
all 6859
imp 6860 89
* 1799 1374
+ 6862 1
= 6863 6602
imp 6864 89
imp 6861 6865
imp 6866 89
imp 6867 89
all 6868
imp 6869 89
imp 6857 6870
imp 6871 89
imp 6853 6872
imp 6873 89
imp 4683 2779
imp 2808 4703
all 6876
all 6877
imp 6878 2827
imp 6879 89
imp 6880 89
imp 265 6881
imp 6882 89
imp 6883 89
all 6884
imp 6885 89
imp 6886 89
all 6887
imp 6888 89
imp 6889 4073
imp 6890 89
imp 6891 89
all 6892
imp 6893 89
imp 6894 6163
imp 6895 89
imp 6896 89
imp 6319 6897
imp 6898 89
imp 6899 89
imp 6875 6900
imp 6901 89
imp 6902 89
all 6903
imp 6904 89
imp 4678 6905
imp 4765 1507
imp 6907 89
imp 6906 6908
imp 6909 89
imp 5975 2890
imp 6911 89
imp 6912 89
imp 265 6913
imp 6914 89
imp 6915 89
all 6916
imp 6917 89
imp 6918 89
all 6919
imp 6920 89
= 827 370
imp 4873 6922
imp 4862 6923
imp 4848 6924
imp 6303 6925
imp 6921 6926
imp 6910 6927
imp 6874 6928
imp 6852 6929
imp 6828 6930
all 6931
all 6932
imp 4936 4043
= 6801 0
imp 6935 4043
imp 4635 4956
all 6937
all 6938
= 769 4642
imp 6940 89
all 6941
imp 6942 89
+ 4647 127
= 17 6944
imp 6945 89
all 6946
imp 6947 89
imp 6948 89
imp 6943 6949
imp 6950 89
imp 6951 89
imp 6939 6952
imp 6953 89
imp 6954 89
imp 265 6955
imp 6956 89
imp 6957 89
all 6958
imp 6959 89
imp 6960 89
all 6961
imp 6962 89
* 2630 4198
= 64 6964
imp 6965 89
imp 6963 6966
imp 6967 89
imp 6968 89
all 6969
imp 6970 89
imp 6935 89
imp 6972 4989
imp 4982 6973
imp 6974 89
imp 6971 6975
imp 6976 89
imp 6977 89
imp 6936 6978
imp 6979 89
imp 6980 89
imp 6934 6981
imp 6982 89
imp 6983 89
all 6984
imp 6985 89
imp 4931 6986
imp 5005 2803
imp 6988 89
imp 6987 6989
imp 6990 89
= 4639 4153
imp 6992 89
all 6993
imp 6994 89
+ 4158 2728
= 17 6996
imp 6997 89
all 6998
imp 6999 89
imp 7000 89
imp 6995 7001
imp 7002 89
imp 7003 89
imp 6590 7004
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
imp 2923 3322
= 328 2299
imp 7017 89
all 7018
imp 7019 89
= 7 2655
imp 7021 89
all 7022
imp 7023 89
+ 2627 1
= 7025 6801
imp 7026 89
imp 7024 7027
imp 7028 89
imp 7029 89
all 7030
imp 7031 89
imp 7020 7032
imp 7033 89
imp 7016 7034
imp 7035 89
imp 4936 2778
imp 2727 4956
all 7038
all 7039
imp 7040 3665
imp 7041 89
imp 7042 89
imp 265 7043
imp 7044 89
imp 7045 89
all 7046
imp 7047 89
imp 7048 89
all 7049
imp 7050 89
imp 7051 4308
imp 7052 89
imp 7053 89
all 7054
imp 7055 89
imp 4314 4989
imp 4982 7057
imp 7058 89
imp 7056 7059
imp 7060 89
imp 7061 89
imp 6511 7062
imp 7063 89
imp 7064 89
imp 7037 7065
imp 7066 89
imp 7067 89
all 7068
imp 7069 89
imp 4931 7070
imp 5005 2779
imp 7072 89
imp 7071 7073
imp 7074 89
imp 6068 3728
imp 7076 89
imp 7077 89
imp 265 7078
imp 7079 89
imp 7080 89
all 7081
imp 7082 89
imp 7083 89
all 7084
imp 7085 89
* 621 142
+ 7087 1
= 7088 2728
imp 7089 89
imp 3748 7090
imp 7091 89
imp 7092 89
all 7093
imp 7094 89
imp 3744 7095
imp 7096 89
imp 1508 7097
imp 7098 89
= 1374 370
imp 5103 7100
imp 5092 7101
imp 5078 7102
imp 7099 7103
imp 7086 7104
imp 7075 7105
imp 7036 7106
imp 7015 7107
imp 6991 7108
all 7109
all 7110
all 7111
imp 5166 4291
= 6964 0
imp 7114 4291
imp 4888 5187
all 7116
all 7117
= 769 4895
imp 7119 89
all 7120
imp 7121 89
+ 4900 127
= 17 7123
imp 7124 89
all 7125
imp 7126 89
imp 7127 89
imp 7122 7128
imp 7129 89
imp 7130 89
imp 7118 7131
imp 7132 89
imp 7133 89
imp 265 7134
imp 7135 89
imp 7136 89
all 7137
imp 7138 89
imp 7139 89
all 7140
imp 7141 89
* 2635 4424
= 64 7143
imp 7144 89
imp 7142 7145
imp 7146 89
imp 7147 89
all 7148
imp 7149 89
imp 7114 89
imp 7151 5220
imp 5213 7152
imp 7153 89
imp 7150 7154
imp 7155 89
imp 7156 89
imp 7115 7157
imp 7158 89
imp 7159 89
imp 7113 7160
imp 7161 89
imp 7162 89
all 7163
imp 7164 89
imp 5161 7165
imp 5236 4043
imp 7167 89
imp 7166 7168
imp 7169 89
= 4892 4379
imp 7171 89
all 7172
imp 7173 89
+ 4384 2630
= 17 7175
imp 7176 89
all 7177
imp 7178 89
imp 7179 89
imp 7174 7180
imp 7181 89
imp 7182 89
imp 6776 7183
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
imp 2803 2923
= 328 2655
imp 7196 89
all 7197
imp 7198 89
= 7 2728
imp 7200 89
all 7201
imp 7202 89
+ 2684 1
= 7204 6964
imp 7205 89
imp 7203 7206
imp 7207 89
imp 7208 89
all 7209
imp 7210 89
imp 7199 7211
imp 7212 89
imp 7195 7213
imp 7214 89
imp 5166 2719
imp 3588 5187
all 7217
all 7218
imp 7219 3945
imp 7220 89
imp 7221 89
imp 265 7222
imp 7223 89
imp 7224 89
all 7225
imp 7226 89
imp 7227 89
all 7228
imp 7229 89
imp 7230 4571
imp 7231 89
imp 7232 89
all 7233
imp 7234 89
imp 4577 5220
imp 5213 7236
imp 7237 89
imp 7235 7238
imp 7239 89
imp 7240 89
imp 6700 7241
imp 7242 89
imp 7243 89
imp 7216 7244
imp 7245 89
imp 7246 89
all 7247
imp 7248 89
imp 5161 7249
imp 5236 2778
imp 7251 89
imp 7250 7252
imp 7253 89
= 2873 2813
imp 7255 89
all 7256
imp 7257 89
+ 2818 628
= 17 7259
imp 7260 89
all 7261
imp 7262 89
imp 7263 89
imp 7258 7264
imp 7265 89
imp 7266 89
imp 6878 7267
imp 7268 89
imp 7269 89
imp 265 7270
imp 7271 89
imp 7272 89
all 7273
imp 7274 89
imp 7275 89
all 7276
imp 7277 89
= 2910 2630
imp 7279 89
imp 2909 7280
imp 7281 89
imp 7282 89
all 7283
imp 7284 89
imp 2905 7285
imp 7286 89
imp 1798 7287
imp 7288 89
= 1799 370
imp 5334 7290
imp 5323 7291
imp 5309 7292
imp 7289 7293
imp 7278 7294
imp 7254 7295
imp 7215 7296
imp 7194 7297
imp 7170 7298
all 7299
all 7300
all 7301
all 7302
= 59 4198
imp 7304 89
all 7305
imp 7306 89
= 1 3913
imp 1036 7308
imp 7307 7309
all 7310
imp 7311 89
imp 5213 7312
imp 7313 89
+ 4198 1
= 7315 51
imp 7316 89
all 7317
imp 7318 89
imp 7319 4554
= 7143 0
imp 7321 4554
v n23
* 5 7323
s 7324
+ 7325 1
= 7326 291
imp 7327 89
all 7328
imp 7329 89
+ 296 7324
= 142 7331
imp 7332 89
all 7333
imp 7334 89
imp 7335 89
imp 7330 7336
imp 7337 89
imp 284 7338
imp 5119 7339
all 7340
all 7341
= 769 5125
imp 7343 89
all 7344
imp 7345 89
+ 5130 127
= 17 7347
imp 7348 89
all 7349
imp 7350 89
imp 7351 89
imp 7346 7352
imp 7353 89
imp 7354 89
imp 7342 7355
imp 7356 89
imp 7357 89
imp 265 7358
imp 7359 89
imp 7360 89
all 7361
imp 7362 89
imp 7363 89
all 7364
imp 7365 89
* 3913 4687
= 64 7367
imp 7368 89
imp 7366 7369
imp 7370 89
imp 7371 89
all 7372
imp 7373 89
= 250 4198
imp 7375 89
all 7376
imp 7377 89
imp 7321 89
* 4198 1
= 7380 5
imp 7381 89
all 7382
imp 7383 89
imp 7384 89
imp 7379 7385
imp 7378 7386
imp 7387 89
imp 7374 7388
imp 7389 89
imp 7390 89
imp 7322 7391
imp 7392 89
imp 7393 89
imp 7320 7394
imp 7395 89
imp 7396 89
all 7397
imp 7398 89
imp 7314 7399
imp 7314 89
imp 7401 4291
imp 7402 89
imp 7400 7403
imp 7404 89
+ 4377 1
= 7406 4642
imp 7407 89
all 7408
imp 7409 89
+ 4647 2635
= 17 7411
imp 7412 89
all 7413
imp 7414 89
imp 7415 89
imp 7410 7416
imp 7417 89
imp 7418 89
imp 6939 7419
imp 7420 89
imp 7421 89
imp 265 7422
imp 7423 89
imp 7424 89
all 7425
imp 7426 89
imp 7427 89
all 7428
imp 7429 89
imp 4043 2803
= 328 2728
imp 7432 89
all 7433
imp 7434 89
= 7 2630
imp 7436 89
all 7437
imp 7438 89
* 2728 2655
+ 7440 1
= 7441 7143
imp 7442 89
imp 7439 7443
imp 7444 89
imp 7445 89
all 7446
imp 7447 89
imp 7435 7448
imp 7449 89
imp 7431 7450
imp 7451 89
imp 7319 2779
imp 4806 2779
imp 2808 7339
all 7455
all 7456
imp 7457 2827
imp 7458 89
imp 7459 89
imp 265 7460
imp 7461 89
imp 7462 89
all 7463
imp 7464 89
imp 7465 89
all 7466
imp 7467 89
imp 7468 4823
imp 7469 89
imp 7470 89
all 7471
imp 7472 89
imp 4829 7385
imp 7378 7474
imp 7475 89
imp 7473 7476
imp 7477 89
imp 7478 89
imp 7454 7479
imp 7480 89
imp 7481 89
imp 7453 7482
imp 7483 89
imp 7484 89
all 7485
imp 7486 89
imp 7314 7487
imp 7401 1507
imp 7489 89
imp 7488 7490
imp 7491 89
imp 2869 4956
all 7493
all 7494
imp 7495 2890
imp 7496 89
imp 7497 89
imp 265 7498
imp 7499 89
imp 7500 89
all 7501
imp 7502 89
imp 7503 89
all 7504
imp 7505 89
= 2910 2635
imp 7507 89
imp 2909 7508
imp 7509 89
imp 7510 89
all 7511
imp 7512 89
imp 2905 7513
imp 7514 89
imp 1798 7515
imp 7516 89
imp 7319 1049
imp 1512 7339
all 7519
all 7520
imp 7521 1532
imp 7522 89
imp 7523 89
imp 265 7524
imp 7525 89
imp 7526 89
all 7527
imp 7528 89
imp 7529 89
all 7530
imp 7531 89
imp 7532 5426
imp 7533 89
imp 7534 89
all 7535
imp 7536 89
imp 5432 7385
imp 7378 7538
imp 7539 89
imp 7537 7540
imp 7541 89
imp 7542 89
imp 5424 7543
imp 7544 89
imp 7545 89
imp 7518 7546
imp 7547 89
imp 7548 89
all 7549
imp 7550 89
imp 7314 7551
imp 7401 942
imp 7553 89
imp 7552 7554
imp 7555 89
imp 947 4956
all 7557
all 7558
imp 7559 1349
imp 7560 89
imp 7561 89
imp 265 7562
imp 7563 89
imp 7564 89
all 7565
imp 7566 89
imp 7567 89
all 7568
imp 7569 89
= 2299 370
imp 5460 7571
imp 7570 7572
imp 7556 7573
imp 7517 7574
imp 7506 7575
imp 7492 7576
imp 7452 7577
imp 7430 7578
imp 7405 7579
all 7580
all 7581
all 7582
all 7583
all 7584
= 59 4424
imp 7586 89
all 7587
imp 7588 89
= 1 4198
imp 1036 7590
imp 7589 7591
all 7592
imp 7593 89
imp 7378 7594
imp 7595 89
+ 4424 1
= 7597 51
imp 7598 89
all 7599
imp 7600 89
imp 7601 4806
= 7367 0
imp 7603 4806
v n24
* 5 7605
s 7606
+ 7607 1
= 7608 291
imp 7609 89
all 7610
imp 7611 89
+ 296 7606
= 142 7613
imp 7614 89
all 7615
imp 7616 89
imp 7617 89
imp 7612 7618
imp 7619 89
imp 284 7620
imp 5351 7621
all 7622
all 7623
= 769 5357
imp 7625 89
all 7626
imp 7627 89
+ 5362 127
= 17 7629
imp 7630 89
all 7631
imp 7632 89
imp 7633 89
imp 7628 7634
imp 7635 89
imp 7636 89
imp 7624 7637
imp 7638 89
imp 7639 89
imp 265 7640
imp 7641 89
imp 7642 89
all 7643
imp 7644 89
imp 7645 89
all 7646
imp 7647 89
* 4198 4940
= 64 7649
imp 7650 89
imp 7648 7651
imp 7652 89
imp 7653 89
all 7654
imp 7655 89
= 250 4424
imp 7657 89
all 7658
imp 7659 89
imp 7603 89
* 4424 1
= 7662 5
imp 7663 89
all 7664
imp 7665 89
imp 7666 89
imp 7661 7667
imp 7660 7668
imp 7669 89
imp 7656 7670
imp 7671 89
imp 7672 89
imp 7604 7673
imp 7674 89
imp 7675 89
imp 7602 7676
imp 7677 89
imp 7678 89
all 7679
imp 7680 89
imp 7596 7681
imp 7596 89
imp 7683 4554
imp 7684 89
imp 7682 7685
imp 7686 89
+ 4640 1
= 7688 4895
imp 7689 89
all 7690
imp 7691 89
+ 4900 3913
= 17 7693
imp 7694 89
all 7695
imp 7696 89
imp 7697 89
imp 7692 7698
imp 7699 89
imp 7700 89
imp 7118 7701
imp 7702 89
imp 7703 89
imp 265 7704
imp 7705 89
imp 7706 89
all 7707
imp 7708 89
imp 7709 89
all 7710
imp 7711 89
imp 4291 2779
= 328 2630
imp 7714 89
all 7715
imp 7716 89
= 7 2635
imp 7718 89
all 7719
imp 7720 89
* 2630 628
+ 7722 1
= 7723 7367
imp 7724 89
imp 7721 7725
imp 7726 89
imp 7727 89
all 7728
imp 7729 89
imp 7717 7730
imp 7731 89
imp 7713 7732
imp 7733 89
imp 7601 2779
imp 5036 2779
imp 2808 7621
all 7737
all 7738
imp 7739 2827
imp 7740 89
imp 7741 89
imp 265 7742
imp 7743 89
imp 7744 89
all 7745
imp 7746 89
imp 7747 89
all 7748
imp 7749 89
imp 7750 5053
imp 7751 89
imp 7752 89
all 7753
imp 7754 89
imp 5059 7667
imp 7660 7756
imp 7757 89
imp 7755 7758
imp 7759 89
imp 7760 89
imp 7736 7761
imp 7762 89
imp 7763 89
imp 7735 7764
imp 7765 89
imp 7766 89
all 7767
imp 7768 89
imp 7596 7769
imp 7683 1507
imp 7771 89
imp 7770 7772
imp 7773 89
imp 2869 5187
all 7775
all 7776
imp 7777 2890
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
= 2910 3913
imp 7789 89
imp 2909 7790
imp 7791 89
imp 7792 89
all 7793
imp 7794 89
imp 2905 7795
imp 7796 89
imp 1798 7797
imp 7798 89
imp 7601 1049
imp 1512 7621
all 7801
all 7802
imp 7803 1532
imp 7804 89
imp 7805 89
imp 265 7806
imp 7807 89
imp 7808 89
all 7809
imp 7810 89
imp 7811 89
all 7812
imp 7813 89
imp 7814 5519
imp 7815 89
imp 7816 89
all 7817
imp 7818 89
imp 5525 7667
imp 7660 7820
imp 7821 89
imp 7819 7822
imp 7823 89
imp 7824 89
imp 5517 7825
imp 7826 89
imp 7827 89
imp 7800 7828
imp 7829 89
imp 7830 89
all 7831
imp 7832 89
imp 7596 7833
imp 7683 942
imp 7835 89
imp 7834 7836
imp 7837 89
imp 947 5187
all 7839
all 7840
imp 7841 1349
imp 7842 89
imp 7843 89
imp 265 7844
imp 7845 89
imp 7846 89
all 7847
imp 7848 89
imp 7849 89
all 7850
imp 7851 89
imp 5553 2991
imp 7852 7853
imp 7838 7854
imp 7799 7855
imp 7788 7856
imp 7774 7857
imp 7734 7858
imp 7712 7859
imp 7687 7860
all 7861
all 7862
all 7863
all 7864
all 7865
all 7866
= 59 4687
imp 7868 89
all 7869
imp 7870 89
= 1 4424
imp 1036 7872
imp 7871 7873
all 7874
imp 7875 89
imp 7660 7876
imp 7877 89
+ 4687 1
= 7879 51
imp 7880 89
all 7881
imp 7882 89
imp 7883 5036
= 7649 0
imp 7885 5036
= 184 7323
imp 7887 89
all 7888
imp 7889 89
v n25
* 5 7891
s 7892
+ 7893 1
= 7894 291
imp 7895 89
all 7896
imp 7897 89
+ 296 7892
= 142 7899
imp 7900 89
all 7901
imp 7902 89
imp 7903 89
imp 7898 7904
imp 7905 89
imp 284 7906
imp 7890 7907
all 7908
all 7909
s 4940
* 7911 5
s 7912
= 769 7913
imp 7914 89
all 7915
imp 7916 89
* 1 7913
+ 7918 127
= 17 7919
imp 7920 89
all 7921
imp 7922 89
imp 7923 89
imp 7917 7924
imp 7925 89
imp 7926 89
imp 7910 7927
imp 7928 89
imp 7929 89
imp 265 7930
imp 7931 89
imp 7932 89
all 7933
imp 7934 89
imp 7935 89
all 7936
imp 7937 89
* 4424 5171
= 64 7939
imp 7940 89
imp 7938 7941
imp 7942 89
imp 7943 89
all 7944
imp 7945 89
= 250 4687
imp 7947 89
all 7948
imp 7949 89
imp 7885 89
* 4687 1
= 7952 5
imp 7953 89
all 7954
imp 7955 89
imp 7956 89
imp 7951 7957
imp 7950 7958
imp 7959 89
imp 7946 7960
imp 7961 89
imp 7962 89
imp 7886 7963
imp 7964 89
imp 7965 89
imp 7884 7966
imp 7967 89
imp 7968 89
all 7969
imp 7970 89
imp 7878 7971
imp 7878 89
imp 7973 4806
imp 7974 89
imp 7972 7975
imp 7976 89
= 2749 5125
imp 7978 89
all 7979
imp 7980 89
+ 5130 1374
= 17 7982
imp 7983 89
all 7984
imp 7985 89
imp 7986 89
imp 7981 7987
imp 7988 89
imp 7989 89
imp 7342 7990
imp 7991 89
imp 7992 89
imp 265 7993
imp 7994 89
imp 7995 89
all 7996
imp 7997 89
imp 7998 89
all 7999
imp 8000 89
= 2790 7649
imp 8002 89
imp 2788 8003
imp 8004 89
imp 8005 89
all 8006
imp 8007 89
imp 2784 8008
imp 8009 89
imp 2780 8010
imp 8011 89
imp 7883 2779
imp 5267 2779
imp 2808 7907
all 8015
all 8016
imp 8017 2827
imp 8018 89
imp 8019 89
imp 265 8020
imp 8021 89
imp 8022 89
all 8023
imp 8024 89
imp 8025 89
all 8026
imp 8027 89
imp 8028 5284
imp 8029 89
imp 8030 89
all 8031
imp 8032 89
imp 5290 7957
imp 7950 8034
imp 8035 89
imp 8033 8036
imp 8037 89
imp 8038 89
imp 8014 8039
imp 8040 89
imp 8041 89
imp 8013 8042
imp 8043 89
imp 8044 89
all 8045
imp 8046 89
imp 7878 8047
imp 7973 1507
imp 8049 89
imp 8048 8050
imp 8051 89
imp 2869 7339
all 8053
all 8054
imp 8055 2890
imp 8056 89
imp 8057 89
imp 265 8058
imp 8059 89
imp 8060 89
all 8061
imp 8062 89
imp 8063 89
all 8064
imp 8065 89
= 2910 4198
imp 8067 89
imp 2909 8068
imp 8069 89
imp 8070 89
all 8071
imp 8072 89
imp 2905 8073
imp 8074 89
imp 1798 8075
imp 8076 89
imp 7883 1049
= 4940 0
imp 8079 1049
imp 1512 7907
all 8081
all 8082
imp 8083 1532
imp 8084 89
imp 8085 89
imp 265 8086
imp 8087 89
imp 8088 89
all 8089
imp 8090 89
imp 8091 89
all 8092
imp 8093 89
= 64 5171
imp 8095 89
imp 8094 8096
imp 8097 89
imp 8098 89
all 8099
imp 8100 89
imp 8079 89
imp 8102 7957
imp 7950 8103
imp 8104 89
imp 8101 8105
imp 8106 89
imp 8107 89
imp 8080 8108
imp 8109 89
imp 8110 89
imp 8078 8111
imp 8112 89
imp 8113 89
all 8114
imp 8115 89
imp 7878 8116
imp 7973 942
imp 8118 89
imp 8117 8119
imp 8120 89
imp 947 7339
all 8122
all 8123
imp 8124 1349
imp 8125 89
imp 8126 89
imp 265 8127
imp 8128 89
imp 8129 89
all 8130
imp 8131 89
imp 8132 89
all 8133
imp 8134 89
= 1128 4940
imp 8136 89
imp 532 8137
imp 8138 89
imp 8139 89
all 8140
imp 8141 89
imp 332 8142
imp 8143 89
imp 1163 8144
imp 8145 89
imp 8146 2991
imp 8135 8147
imp 8121 8148
imp 8077 8149
imp 8066 8150
imp 8052 8151
imp 8012 8152
imp 8001 8153
imp 7977 8154
all 8155
all 8156
all 8157
all 8158
all 8159
all 8160
all 8161
= 59 4940
imp 8163 89
all 8164
imp 8165 89
= 1 4687
imp 1036 8167
imp 8166 8168
all 8169
imp 8170 89
imp 7950 8171
imp 8172 89
+ 4940 1
= 8174 51
imp 8175 89
all 8176
imp 8177 89
imp 8178 2625
= 7939 0
imp 8180 2625
v n26
* 5 8182
s 8183
+ 8184 1
= 8185 291
imp 8186 89
all 8187
imp 8188 89
+ 296 8183
= 142 8190
imp 8191 89
all 8192
imp 8193 89
imp 8194 89
imp 8189 8195
imp 8196 89
imp 284 8197
imp 2634 8198
all 8199
all 8200
imp 8201 2672
imp 8202 89
imp 8203 89
imp 265 8204
imp 8205 89
imp 8206 89
all 8207
imp 8208 89
imp 8209 89
all 8210
imp 8211 89
* 4687 7323
= 64 8213
imp 8214 89
imp 8212 8215
imp 8216 89
imp 8217 89
all 8218
imp 8219 89
= 250 4940
imp 8221 89
all 8222
imp 8223 89
imp 8180 89
* 4940 1
= 8226 5
imp 8227 89
all 8228
imp 8229 89
imp 8230 89
imp 8225 8231
imp 8224 8232
imp 8233 89
imp 8220 8234
imp 8235 89
imp 8236 89
imp 8181 8237
imp 8238 89
imp 8239 89
imp 8179 8240
imp 8241 89
imp 8242 89
all 8243
imp 8244 89
imp 8173 8245
imp 8173 89
imp 8247 2719
imp 8248 89
imp 8246 8249
imp 8250 89
imp 2727 7621
all 8252
all 8253
imp 8254 2766
imp 8255 89
imp 8256 89
imp 265 8257
imp 8258 89
imp 8259 89
all 8260
imp 8261 89
imp 8262 89
all 8263
imp 8264 89
= 2790 7939
imp 8266 89
imp 2788 8267
imp 8268 89
imp 8269 89
all 8270
imp 8271 89
imp 2784 8272
imp 8273 89
imp 2780 8274
imp 8275 89
imp 8178 2779
imp 5423 2779
imp 2808 8198
all 8279
all 8280
imp 8281 2827
imp 8282 89
imp 8283 89
imp 265 8284
imp 8285 89
imp 8286 89
all 8287
imp 8288 89
imp 8289 89
all 8290
imp 8291 89
imp 8292 5426
imp 8293 89
imp 8294 89
all 8295
imp 8296 89
imp 5432 8231
imp 8224 8298
imp 8299 89
imp 8297 8300
imp 8301 89
imp 8302 89
imp 8278 8303
imp 8304 89
imp 8305 89
imp 8277 8306
imp 8307 89
imp 8308 89
all 8309
imp 8310 89
imp 8173 8311
imp 8247 1507
imp 8313 89
imp 8312 8314
imp 8315 89
imp 2869 7621
all 8317
all 8318
imp 8319 2890
imp 8320 89
imp 8321 89
imp 265 8322
imp 8323 89
imp 8324 89
all 8325
imp 8326 89
imp 8327 89
all 8328
imp 8329 89
= 2910 4424
imp 8331 89
imp 2909 8332
imp 8333 89
imp 8334 89
all 8335
imp 8336 89
imp 2905 8337
imp 8338 89
imp 1798 8339
imp 8340 89
imp 8178 1049
= 5171 0
imp 8343 1049
imp 1512 8198
all 8345
all 8346
imp 8347 1532
imp 8348 89
imp 8349 89
imp 265 8350
imp 8351 89
imp 8352 89
all 8353
imp 8354 89
imp 8355 89
all 8356
imp 8357 89
= 64 7323
imp 8359 89
imp 8358 8360
imp 8361 89
imp 8362 89
all 8363
imp 8364 89
imp 8343 89
imp 8366 8231
imp 8224 8367
imp 8368 89
imp 8365 8369
imp 8370 89
imp 8371 89
imp 8344 8372
imp 8373 89
imp 8374 89
imp 8342 8375
imp 8376 89
imp 8377 89
all 8378
imp 8379 89
imp 8173 8380
imp 8247 942
imp 8382 89
imp 8381 8383
imp 8384 89
imp 947 7621
all 8386
all 8387
imp 8388 1349
imp 8389 89
imp 8390 89
imp 265 8391
imp 8392 89
imp 8393 89
all 8394
imp 8395 89
imp 8396 89
all 8397
imp 8398 89
= 1128 5171
imp 8400 89
imp 532 8401
imp 8402 89
imp 8403 89
all 8404
imp 8405 89
imp 332 8406
imp 8407 89
imp 1163 8408
imp 8409 89
imp 8410 2991
imp 8399 8411
imp 8385 8412
imp 8341 8413
imp 8330 8414
imp 8316 8415
imp 8276 8416
imp 8265 8417
imp 8251 8418
all 8419
all 8420
all 8421
all 8422
all 8423
all 8424
all 8425
all 8426
= 8213 0
imp 8428 2625
* 4940 7605
= 64 8430
imp 8431 89
imp 2683 8432
imp 8433 89
imp 8434 89
all 8435
imp 8436 89
imp 8428 89
imp 8438 2702
imp 2695 8439
imp 8440 89
imp 8437 8441
imp 8442 89
imp 8443 89
imp 8429 8444
imp 8445 89
imp 8446 89
imp 2626 8447
imp 8448 89
imp 8449 89
all 8450
imp 8451 89
imp 2619 8452
imp 8453 2721
imp 8454 89
= 2790 8213
imp 8456 89
imp 2788 8457
imp 8458 89
imp 8459 89
all 8460
imp 8461 89
imp 2784 8462
imp 8463 89
imp 2780 8464
imp 8465 89
imp 5516 2779
imp 2838 5519
imp 8468 89
imp 8469 89
all 8470
imp 8471 89
imp 5525 2702
imp 2695 8473
imp 8474 89
imp 8472 8475
imp 8476 89
imp 8477 89
imp 8467 8478
imp 8479 89
imp 8480 89
imp 2802 8481
imp 8482 89
imp 8483 89
all 8484
imp 8485 89
imp 2619 8486
imp 8487 2863
imp 8488 89
= 2910 4687
imp 8490 89
imp 2909 8491
imp 8492 89
imp 8493 89
all 8494
imp 8495 89
imp 2905 8496
imp 8497 89
imp 1798 8498
imp 8499 89
= 7323 0
imp 8501 1049
= 64 7605
imp 8503 89
imp 2938 8504
imp 8505 89
imp 8506 89
all 8507
imp 8508 89
imp 8501 89
imp 8510 2702
imp 2695 8511
imp 8512 89
imp 8509 8513
imp 8514 89
imp 8515 89
imp 8502 8516
imp 8517 89
imp 8518 89
imp 2922 8519
imp 8520 89
imp 8521 89
all 8522
imp 8523 89
imp 2619 8524
imp 8525 2963
imp 8526 89
= 1128 7323
imp 8528 89
imp 532 8529
imp 8530 89
imp 8531 89
all 8532
imp 8533 89
imp 332 8534
imp 8535 89
imp 1163 8536
imp 8537 89
imp 8538 2991
imp 2979 8539
imp 8527 8540
imp 8500 8541
imp 2901 8542
imp 8489 8543
imp 8466 8544
imp 2777 8545
imp 8455 8546
all 8547
all 8548
all 8549
all 8550
all 8551
all 8552
all 8553
all 8554
all 8555
* 4940 1799
= 8557 0
imp 8558 2625
* 5171 2299
= 64 8560
imp 8561 89
imp 2683 8562
imp 8563 89
imp 8564 89
all 8565
imp 8566 89
imp 8558 89
imp 8568 2702
imp 2695 8569
imp 8570 89
imp 8567 8571
imp 8572 89
imp 8573 89
imp 8559 8574
imp 8575 89
imp 8576 89
imp 2626 8577
imp 8578 89
imp 8579 89
all 8580
imp 8581 89
imp 2619 8582
imp 8583 2721
imp 8584 89
= 2790 8557
imp 8586 89
imp 2788 8587
imp 8588 89
imp 8589 89
all 8590
imp 8591 89
imp 2784 8592
imp 8593 89
imp 2780 8594
imp 8595 89
imp 8079 2779
imp 2838 8096
imp 8598 89
imp 8599 89
all 8600
imp 8601 89
imp 8102 2702
imp 2695 8603
imp 8604 89
imp 8602 8605
imp 8606 89
imp 8607 89
imp 8597 8608
imp 8609 89
imp 8610 89
imp 2802 8611
imp 8612 89
imp 8613 89
all 8614
imp 8615 89
imp 2619 8616
imp 8617 2863
imp 8618 89
= 2910 4940
imp 8620 89
imp 2909 8621
imp 8622 89
imp 8623 89
all 8624
imp 8625 89
imp 2905 8626
imp 8627 89
imp 1798 8628
imp 8629 89
imp 8630 2994
imp 2901 8631
imp 8619 8632
imp 8596 8633
imp 2777 8634
imp 8585 8635
all 8636
all 8637
all 8638
all 8639
all 8640
all 8641
all 8642
all 8643
all 8644
all 8645
spec 3011 827 5570
spec 8646 2299 8647
spec 8556 1374 8648
spec 8427 794 8649
spec 8162 628 8650
spec 7867 621 8651
spec 7585 17 8652
spec 7303 5 8653
spec 7112 1 8654
spec 6933 285 8655
spec 6770 142 8656
spec 6584 127 8657
mp 6425 8658 5570
mp 6380 8659 5570
mp 6366 8660 5570
mp 5922 8661 5570
mp 5883 8662 5570
mp 3386 8663 5570
mp 6354 8664 5570
mp 6317 8665 5570
mp 6303 8666 5570
subst 5870 1243 127 6292 8667
mp 5869 5570 8668
intro 8669
gen 8670
mp 5863 5868 8671
intro 8672
dne 8673
mp 5861 5570 8674
intro 8675
gen 8676
mp 5841 5860 8677
intro 8678
dne 8679
mp 5825 5570 8680
intro 8681
gen 8682
mp 5793 5824 8683
intro 8684
dne 8685
intro 8686
intro 8687
intro 8688
intro 8689
intro 8690
intro 8691
intro 8692
gen 8693
gen 8694
gen 8695
gen 8696
gen 8697
gen 8698
gen 8699
intro 8700
gen 8701
gen 8702
gen 8703
mp 3405 5748 8704
intro 8705
= 17 208
imp 8707 89
all 8708
spec 213 5 5570
= 0 5
= 0 1
imp 8712 89
imp 361 8713
spec 204 0 5570
spec 8714 5 8715
+ 794 1
= 8717 51
imp 8718 89
all 8719
imp 8720 89
imp 8721 1268
imp 3528 3778
imp 8723 89
imp 8724 89
imp 265 8725
imp 8726 89
imp 8727 89
all 8728
imp 8729 89
imp 8730 89
all 8731
imp 8732 89
imp 8733 1545
imp 8734 89
imp 8735 89
all 8736
imp 8737 89
* 794 1
= 8739 5
imp 8740 89
all 8741
imp 8742 89
imp 8743 89
imp 1551 8744
imp 3222 8745
imp 8746 89
imp 8738 8747
imp 8748 89
imp 8749 89
imp 3740 8750
imp 8751 89
imp 8752 89
imp 8722 8753
imp 8754 89
imp 8755 89
all 8756
imp 8757 89
imp 2292 8758
imp 2292 89
imp 8760 1049
imp 8761 89
imp 8759 8762
imp 8763 89
imp 1273 1815
all 8765
all 8766
imp 8767 1292
imp 8768 89
imp 8769 89
imp 265 8770
imp 8771 89
imp 8772 89
all 8773
imp 8774 89
imp 8775 89
all 8776
imp 8777 89
imp 8778 361
imp 8764 8779
imp 3238 942
imp 2779 942
imp 3813 1292
imp 8783 89
imp 8784 89
imp 265 8785
imp 8786 89
imp 8787 89
all 8788
imp 8789 89
imp 8790 89
all 8791
imp 8792 89
= 64 628
imp 8794 89
imp 8793 8795
imp 8796 89
imp 8797 89
all 8798
imp 8799 89
imp 2779 89
imp 8801 3275
imp 3268 8802
imp 8803 89
imp 8800 8804
imp 8805 89
imp 8806 89
imp 8782 8807
imp 8808 89
imp 8809 89
imp 8781 8810
imp 8811 89
imp 8812 89
all 8813
imp 8814 89
imp 3233 8815
imp 3291 940
imp 8817 89
imp 8816 8818
imp 8819 89
imp 787 2315
all 8821
all 8822
imp 8823 881
imp 8824 89
imp 8825 89
imp 265 8826
imp 8827 89
imp 8828 89
all 8829
imp 8830 89
imp 8831 89
all 8832
imp 8833 89
imp 8834 361
imp 8820 8835
all 8836
imp 2778 942
= 64 794
imp 8839 89
imp 1303 8840
imp 8841 89
imp 8842 89
all 8843
imp 8844 89
imp 2778 89
imp 8846 1011
imp 1004 8847
imp 8848 89
imp 8845 8849
imp 8850 89
imp 8851 89
imp 8838 8852
imp 8853 89
imp 8854 89
imp 1267 8855
imp 8856 89
imp 8857 89
all 8858
imp 8859 89
imp 1266 8860
imp 8861 1329
imp 8862 89
imp 8863 1255
all 8864
all 8865
spec 1335 127 5570
spec 8866 285 8867
spec 8837 17 8868
spec 8780 5 8869
mp 3145 8870 5570
mp 3156 8871 5570
mp 332 8716 8872
refl 5
law 8874
subst 1037 5 0 5570 8875
mp 8711 8873 8876
intro 8877
mp 2471 8710 8878
= 5 51
* 51 208
= 236 8881
= 235 8881
= 17 51
imp 8883 8884
* 127 208
= 8886 236
imp 8887 1467
all 8888
spec 244 5 5570
spec 8889 51 8890
spec 8885 1 8891
= 70 55
= 2203 1
* 51 17
= 462 1
* 51 127
= 1 8897
spec 56 17 5570
refl 8895
law 8900
subst 8898 8895 17 8899 8901
imp 2869 1815
all 8903
all 8904
imp 8905 2890
imp 8906 89
imp 8907 89
imp 265 8908
imp 8909 89
imp 8910 89
all 8911
imp 8912 89
imp 8913 89
all 8914
imp 8915 89
= 3814 2876
imp 8917 89
all 8918
imp 8919 89
+ 2881 285
= 17 8921
imp 8922 89
all 8923
imp 8924 89
imp 8925 89
imp 8920 8926
imp 8927 89
imp 8928 89
imp 8905 8929
imp 8930 89
imp 8931 89
imp 265 8932
imp 8933 89
imp 8934 89
all 8935
imp 8936 89
imp 8937 89
all 8938
imp 8939 89
imp 3708 2315
all 8941
all 8942
= 3102 3714
imp 8944 89
all 8945
imp 8946 89
+ 3719 621
= 17 8948
imp 8949 89
all 8950
imp 8951 89
imp 8952 89
imp 8947 8953
imp 8954 89
imp 8955 89
imp 8943 8956
imp 8957 89
imp 8958 89
imp 265 8959
imp 8960 89
imp 8961 89
all 8962
imp 8963 89
imp 8964 89
all 8965
imp 8966 89
imp 8943 4060
imp 8968 89
imp 8969 89
imp 265 8970
imp 8971 89
imp 8972 89
all 8973
imp 8974 89
imp 8975 89
all 8976
imp 8977 89
imp 8978 3387
imp 8967 8979
imp 2808 3421
all 8981
all 8982
imp 8983 6748
imp 8984 89
imp 8985 89
imp 265 8986
imp 8987 89
imp 8988 89
all 8989
imp 8990 89
imp 8991 89
all 8992
imp 8993 89
imp 8983 2827
imp 8995 89
imp 8996 89
imp 265 8997
imp 8998 89
imp 8999 89
all 9000
imp 9001 89
imp 9002 89
all 9003
imp 9004 89
imp 9005 119
imp 8994 9006
all 9007
imp 2968 982
imp 9009 89
imp 9010 89
imp 265 9011
imp 9012 89
imp 9013 89
all 9014
imp 9015 89
imp 9016 89
all 9017
imp 9018 89
imp 9019 119
imp 2979 9020
all 9021
all 9022
spec 1365 621 5570
spec 9023 285 9024
spec 9008 17 9025
spec 8980 142 9026
imp 620 2315
all 9028
all 9029
* 412 5
s 9031
= 3102 9032
imp 9033 89
all 9034
imp 9035 89
* 1 9032
+ 9037 621
= 17 9038
imp 9039 89
all 9040
imp 9041 89
imp 9042 89
imp 9036 9043
imp 9044 89
imp 9045 89
imp 9030 9046
imp 9047 89
imp 9048 89
imp 265 9049
imp 9050 89
imp 9051 89
all 9052
imp 9053 89
imp 9054 89
all 9055
imp 9056 89
imp 8943 3728
imp 9058 89
imp 9059 89
imp 265 9060
imp 9061 89
imp 9062 89
all 9063
imp 9064 89
imp 9065 89
all 9066
imp 9067 89
imp 3238 940
imp 2779 940
imp 9019 8795
imp 9071 89
imp 9072 89
all 9073
imp 9074 89
imp 9075 8804
imp 9076 89
imp 9077 89
imp 9070 9078
imp 9079 89
imp 9080 89
imp 9069 9081
imp 9082 89
imp 9083 89
all 9084
imp 9085 89
imp 3233 9086
imp 3291 206
imp 9088 89
imp 9087 9089
imp 9090 89
imp 9091 2562
imp 9068 9092
imp 5764 995
imp 9094 89
imp 9095 89
all 9096
imp 9097 89
imp 1005 3493
imp 2608 9099
imp 9100 89
imp 9098 9101
imp 9102 89
imp 9103 89
imp 943 9104
imp 9105 89
imp 9106 89
imp 5749 9107
imp 9108 89
imp 9109 89
all 9110
imp 9111 89
imp 3446 9112
imp 9113 5789
imp 9114 89
imp 9115 2286
imp 8994 9116
all 9117
imp 2624 940
imp 5709 995
imp 9120 89
imp 9121 89
all 9122
imp 9123 89
imp 1005 2702
imp 2695 9125
imp 9126 89
imp 9124 9127
imp 9128 89
imp 9129 89
imp 943 9130
imp 9131 89
imp 9132 89
imp 9119 9133
imp 9134 89
imp 9135 89
all 9136
imp 9137 89
imp 2619 9138
imp 2718 206
imp 9140 89
imp 9139 9141
imp 9142 89
imp 9143 1037
imp 2979 9144
all 9145
all 9146
imp 3233 9147
spec 3100 621 5570
spec 9148 285 9149
mp 2292 9150 5570
spec 9118 142 9151
spec 9093 127 9152
mp 8916 9153 5570
mp 8764 9154 5570
subst 9057 127 285 9155 5570
mp 8940 9027 9156
mp 8916 9157 5570
refl 17
law 9159
subst 1260 17 142 9158 9160
subst 4134 17 8895 8902 9161
= 1146 285
imp 9163 89
imp 1145 9164
imp 9165 89
imp 9166 89
all 9167
imp 9168 89
imp 602 9169
imp 9170 89
imp 943 9171
imp 9172 89
imp 8767 3827
imp 9174 89
imp 9175 89
imp 265 9176
imp 9177 89
imp 9178 89
all 9179
imp 9180 89
imp 9181 89
all 9182
imp 9183 89
imp 3238 1507
imp 3711 4060
imp 9186 89
imp 9187 89
imp 265 9188
imp 9189 89
imp 9190 89
all 9191
imp 9192 89
imp 9193 89
all 9194
imp 9195 89
imp 9196 8795
imp 9197 89
imp 9198 89
all 9199
imp 9200 89
imp 9201 8804
imp 9202 89
imp 9203 89
imp 4020 9204
imp 9205 89
imp 9206 89
imp 9185 9207
imp 9208 89
imp 9209 89
all 9210
imp 9211 89
imp 3233 9212
imp 3291 1268
imp 9214 89
imp 9213 9215
imp 9216 89
imp 2318 3115
imp 9218 89
imp 9219 89
imp 265 9220
imp 9221 89
imp 9222 89
all 9223
imp 9224 89
imp 9225 89
all 9226
imp 9227 89
imp 1049 206
= 1462 621
imp 9230 89
imp 1460 9231
imp 9232 89
imp 9233 89
all 9234
imp 9235 89
imp 473 9236
imp 9237 89
imp 9229 9238
imp 9239 89
imp 9240 2172
imp 9228 9241
imp 9217 9242
imp 3556 8840
imp 9244 89
imp 9245 89
all 9246
imp 9247 89
imp 8846 3493
imp 2608 9249
imp 9250 89
imp 9248 9251
imp 9252 89
imp 9253 89
imp 2780 9254
imp 9255 89
imp 9256 89
imp 3540 9257
imp 9258 89
imp 9259 89
all 9260
imp 9261 89
imp 3446 9262
imp 9263 3582
imp 9264 89
= 323 2876
imp 9266 89
all 9267
imp 9268 89
+ 2881 142
= 17 9270
imp 9271 89
all 9272
imp 9273 89
imp 9274 89
imp 9269 9275
imp 9276 89
imp 9277 89
imp 3528 9278
imp 9279 89
imp 9280 89
imp 265 9281
imp 9282 89
imp 9283 89
all 9284
imp 9285 89
imp 9286 89
all 9287
imp 9288 89
= 1128 628
imp 9290 89
imp 532 9291
imp 9292 89
imp 9293 89
all 9294
imp 9295 89
imp 332 9296
imp 9297 89
imp 1163 9298
imp 9299 89
imp 9300 2180
imp 9289 9301
imp 9265 9302
all 9303
imp 2938 5766
imp 9305 89
imp 9306 89
all 9307
imp 9308 89
imp 5772 2702
imp 2695 9310
imp 9311 89
imp 9309 9312
imp 9313 89
imp 9314 89
imp 4531 9315
imp 9316 89
imp 9317 89
imp 2922 9318
imp 9319 89
imp 9320 89
all 9321
imp 9322 89
imp 2619 9323
imp 9324 2963
imp 9325 89
= 1128 794
imp 9327 89
imp 532 9328
imp 9329 89
imp 9330 89
all 9331
imp 9332 89
imp 332 9333
imp 9334 89
imp 1163 9335
imp 9336 89
imp 9337 2558
imp 2979 9338
imp 9326 9339
all 9340
all 9341
imp 2625 1049
imp 1543 5796
imp 9344 89
imp 9345 89
all 9346
imp 9347 89
imp 5802 1556
imp 1416 9349
imp 9350 89
imp 9348 9351
imp 9352 89
imp 9353 89
imp 9343 9354
imp 9355 89
imp 9356 89
imp 1506 9357
imp 9358 89
imp 9359 89
all 9360
imp 9361 89
imp 1505 9362
imp 9363 1574
imp 9364 89
= 1128 827
imp 9366 89
imp 532 9367
imp 9368 89
imp 9369 89
all 9370
imp 9371 89
imp 332 9372
imp 9373 89
imp 1163 9374
imp 9375 89
imp 9376 2282
imp 1360 9377
imp 9365 9378
all 9379
all 9380
all 9381
spec 1594 142 5570
spec 9382 621 9383
spec 9342 127 9384
spec 9304 17 9385
spec 9243 5 9386
mp 8764 9387 5570
mp 9184 9388 5570
mp 9173 9389 5570
subst 8896 142 8895 9162 9390
= 1 462
* 5 17
= 370 1243
spec 66 17 5570
spec 9394 5 9395
refl 69
law 9397
subst 9392 69 9393 9396 9398
subst 8894 69 8895 9391 9399
subst 8893 17 208 5570 9400
mp 8882 8892 9401
mp 8880 5570 9402
intro 9403
gen 9404
mp 8709 8879 9405
intro 9406
dne 9407
intro 9408
intro 9409
intro 9410
intro 9411
gen 9412
gen 9413
gen 9414
gen 9415
intro 9416
gen 9417
gen 9418
mp 3178 8706 9419
intro 9420
imp 1276 3827
imp 9422 89
imp 9423 89
imp 265 9424
imp 9425 89
imp 9426 89
all 9427
imp 9428 89
imp 9429 89
all 9430
imp 9431 89
imp 1873 1082
imp 9433 89
imp 9434 89
all 9435
imp 9436 89
imp 1092 1883
imp 1840 9438
imp 9439 89
imp 9437 9440
imp 9441 89
imp 9442 89
imp 1050 9443
imp 9444 89
imp 9445 89
imp 1858 9446
imp 9447 89
imp 9448 89
all 9449
imp 9450 89
imp 9451 1260
imp 9432 9452
imp 1515 4111
imp 9454 89
imp 9455 89
imp 265 9456
imp 9457 89
imp 9458 89
all 9459
imp 9460 89
imp 9461 89
all 9462
imp 9463 89
imp 2528 995
imp 9465 89
imp 9466 89
all 9467
imp 9468 89
imp 1005 2378
imp 2281 9470
imp 9471 89
imp 9469 9472
imp 9473 89
imp 9474 89
imp 943 9475
imp 9476 89
imp 9477 89
imp 2514 9478
imp 9479 89
imp 9480 89
all 9481
imp 9482 89
imp 9483 1499
imp 9464 9484
all 9485
imp 1862 1349
imp 9487 89
imp 9488 89
imp 265 9489
imp 9490 89
imp 9491 89
all 9492
imp 9493 89
imp 9494 89
all 9495
imp 9496 89
imp 8721 940
imp 3424 982
imp 9499 89
imp 9500 89
imp 265 9501
imp 9502 89
imp 9503 89
all 9504
imp 9505 89
imp 9506 89
all 9507
imp 9508 89
imp 9509 995
imp 9510 89
imp 9511 89
all 9512
imp 9513 89
imp 1005 8744
imp 3222 9515
imp 9516 89
imp 9514 9517
imp 9518 89
imp 9519 89
imp 943 9520
imp 9521 89
imp 9522 89
imp 9498 9523
imp 9524 89
imp 9525 89
all 9526
imp 9527 89
imp 9528 1037
imp 9497 9529
all 9530
all 9531
imp 1416 9532
spec 3083 127 5570
spec 9533 17 9534
mp 1004 5570 5570
intro 9536
intro 9537
mp 1504 5570 9538
intro 9539
dne 9540
mp 1004 9535 9541
spec 9486 5 9542
spec 9453 1 9543
mp 1360 9544 5570
= 1 285
imp 1036 9546
imp 2183 9547
all 9548
imp 9549 89
imp 1416 9550
imp 9551 89
imp 9552 9451
imp 9552 89
imp 9554 206
imp 9555 89
imp 9553 9556
imp 9557 89
imp 9558 9451
imp 9552 9559
imp 1080 1305
imp 9561 89
imp 9562 89
all 9563
imp 9564 89
imp 1311 1097
imp 1091 9566
imp 9567 89
imp 9565 9568
imp 9569 89
imp 9570 89
imp 1859 9571
imp 9572 89
imp 9573 89
imp 1048 9574
imp 9575 89
imp 9576 89
all 9577
imp 9578 89
imp 1043 9579
imp 9580 1115
imp 9581 89
imp 9582 9579
imp 1043 9583
all 9584
spec 3088 5 5570
spec 9585 127 9586
spec 9560 1 9587
mp 1505 9588 5570
mp 3094 9589 5570
mp 3077 9545 9590
intro 9591
intro 9592
gen 9593
gen 9594
intro 9595
gen 9596
gen 9597
mp 3101 9421 9598
intro 9599
mp 1112 5570 5570
intro 9601
intro 9602
mp 1116 5570 9603
intro 9604
dne 9605
mp 1043 9606 5570
intro 9607
intro 9608
gen 9609
gen 9610
gen 9611
mp 3089 9600 9612
intro 9613
imp 940 942
= 52 17
imp 9616 89
imp 1303 9617
imp 9618 89
imp 9619 89
all 9620
imp 9621 89
= 1006 51
imp 9623 89
all 9624
imp 9625 89
imp 9626 89
imp 2471 9627
imp 1004 9628
imp 9629 89
imp 9622 9630
imp 9631 89
imp 9632 89
imp 9615 9633
imp 9634 89
imp 9635 89
imp 1267 9636
imp 9637 89
imp 942 1049
imp 1543 995
imp 9640 89
imp 9641 89
all 9642
imp 9643 89
imp 9644 3066
imp 9645 89
imp 9646 89
imp 9639 9647
imp 9648 89
imp 9649 89
imp 1506 9650
imp 9651 89
imp 2544 1499
all 9653
imp 9652 9654
imp 1507 940
imp 9509 1545
imp 9657 89
imp 9658 89
all 9659
imp 9660 89
imp 9661 8747
imp 9662 89
imp 9663 89
imp 9656 9664
imp 9665 89
imp 9666 89
imp 9498 9667
imp 9668 89
imp 9669 89
all 9670
imp 9671 89
imp 9672 1037
all 9673
imp 9448 9674
all 9675
imp 9019 1305
imp 9677 89
imp 9678 89
all 9679
imp 9680 89
imp 1311 3275
imp 3268 9682
imp 9683 89
imp 9681 9684
imp 9685 89
imp 9686 89
imp 1859 9687
imp 9688 89
imp 9689 89
imp 9069 9690
imp 9691 89
imp 9692 89
all 9693
imp 9694 89
imp 9695 1037
all 9696
imp 9480 9697
all 9698
all 9699
spec 1911 127 5570
spec 9700 5 9701
spec 9676 17 9702
spec 9655 51 9703
imp 206 1049
imp 1543 3031
imp 9706 89
imp 9707 89
all 9708
imp 9709 89
= 1417 51
imp 9711 89
all 9712
imp 9713 89
imp 9714 89
imp 207 9715
imp 1416 9716
imp 9717 89
imp 9710 9718
imp 9719 89
imp 9720 89
imp 9705 9721
imp 9722 89
imp 9723 89
imp 1506 9724
imp 9725 89
imp 1303 9726
imp 1416 9727
imp 787 1390
all 9729
all 9730
imp 9731 881
imp 9732 89
imp 9733 89
imp 265 9734
imp 9735 89
imp 9736 89
all 9737
imp 9738 89
imp 9739 89
all 9740
imp 9741 89
imp 1873 3031
imp 9743 89
imp 9744 89
all 9745
imp 9746 89
= 1841 51
imp 9748 89
all 9749
imp 9750 89
imp 9751 89
imp 207 9752
imp 1840 9753
imp 9754 89
imp 9747 9755
imp 9756 89
imp 9757 89
imp 3029 9758
imp 9759 89
imp 9760 89
imp 1858 9761
imp 9762 89
imp 9742 9763
imp 1840 9764
all 9765
spec 3056 127 5570
spec 9766 17 9767
spec 9728 5 9768
mp 1004 9769 5570
mp 1360 9770 5570
mp 9638 9704 9771
spec 9452 1 9772
mp 3077 9773 5570
intro 9774
intro 9775
gen 9776
gen 9777
intro 9778
gen 9779
gen 9780
mp 3084 9614 9781
intro 9782
= 250 51
imp 9784 89
all 9785
imp 9786 89
spec 196 51 5570
imp 739 3182
imp 1004 9789
imp 123 3182
imp 1034 9791
all 9792
spec 140 249 5570
spec 9793 17 9794
spec 9790 51 9795
mp 1091 9796 5570
mp 1047 9797 5570
mp 9787 9788 9798
intro 9799
dne 9800
intro 9801
mp 1048 5570 9802
spec 8714 1 8715
imp 1080 361
imp 1618 361
all 9806
spec 1258 17 5570
= 328 249
imp 9809 89
all 9810
imp 9811 89
imp 3182 361
imp 9812 9813
imp 123 361
imp 332 9815
all 9816
spec 140 51 5570
spec 9817 249 9818
spec 9814 17 9819
spec 117 51 5570
mp 9812 9820 9821
mp 1091 9822 5570
mp 602 9808 9823
spec 9807 5 9824
spec 9805 1 9825
mp 892 9826 5570
mp 361 9804 9827
subst 3183 1 0 5570 6289
mp 8712 9828 9829
intro 9830
mp 206 9831 5570
intro 9832
dne 9833
intro 9834
mp 3029 5570 9835
imp 53 89
imp 892 9837
imp 9838 89
spec 3034 1 5570
mp 892 5570 5570
spec 53 1 5570
mp 53 9841 9842
intro 9843
mp 9839 9840 9844
intro 9845
mp 3036 5570 9846
= 51 17
= 51 1
imp 9849 89
imp 3182 9850
spec 204 51 5570
spec 9851 17 9852
mp 1091 9853 5570
subst 1260 17 51 5570 9160
mp 9848 9854 9855
intro 9856
spec 3027 17 5570
mp 3040 9858 5570
mp 8884 9857 9859
intro 9860
intro 9861
intro 9862
mp 3043 9847 9863
intro 9864
mp 3046 9836 9865
intro 9866
mp 3049 9803 9867
intro 9868
intro 9869
intro 9870
gen 9871
gen 9872
gen 9873
mp 3057 9783 9874
intro 9875
spec 3025 1 5570
spec 3024 51 9877
mp 2229 9878 5570
spec 97 1 5570
mp 97 9879 9880
intro 9881
gen 9882
mp 3028 9876 9883
intro 9884
imp 393 1468
imp 136 9886
spec 229 5 5570
spec 9887 1 9888
imp 207 136
imp 1096 9890
spec 3015 5 5570
spec 9891 1 9892
mp 1599 9893 5570
mp 207 9894 5570
mp 123 9889 9895
spec 3015 1 5570
spec 3014 5 9897
mp 397 9898 5570
mp 2471 9899 5570
mp 219 9896 9900
mp 119 5570 9901
intro 9902
subst 119 0 5 8876 5570
intro 9904
= 48 17
imp 9906 89
all 9907
imp 9908 89
spec 3021 5 5570
subst 525 1 0 5570 5570
mp 9909 9910 9911
mp 940 9905 9912
subst 3183 1 5 9913 6289
mp 119 5570 9914
intro 9915
mp 207 9903 9916
intro 9917
dne 9918
mp 119 5570 9919
intro 9920
subst 1468 0 1 9829 5570
intro 9922
spec 3021 1 5570
subst 397 5 0 5570 5570
mp 3020 9924 9925
mp 206 9923 9926
mp 119 5570 9927
intro 9928
mp 2471 9921 9929
intro 9930
dne 9931
intro 9932
intro 9933
gen 9934
gen 9935
mp 3026 9885 9936
intro 9937
spec 49 1 5570
* 0 5
= 1 9940
refl 48
law 9942
subst 9941 48 5 5570 9943
subst 1468 48 0 9939 9944
mp 940 5570 9945
intro 9946
gen 9947
mp 3019 5570 9948
intro 9949
dne 9950
intro 9951
gen 9952
mp 3022 9938 9953
intro 9954
= 1481 17
imp 9956 89
all 9957
imp 9958 89
= 128 163
imp 9960 89
all 9961
imp 9962 89
= 143 161
imp 9964 89
all 9965
imp 9966 89
= 162 5
imp 9968 89
all 9969
imp 9970 89
imp 9971 739
imp 9967 9972
= 1367 17
imp 9974 89
all 9975
imp 9976 89
= 1367 5
imp 9978 89
all 9979
imp 9980 89
imp 123 9981
imp 9977 9982
all 9983
spec 140 17 5570
spec 9984 70 9985
spec 9973 5 9986
= 143 1461
imp 9988 89
all 9989
imp 9990 89
imp 361 9991
spec 388 17 5570
spec 9992 1 9993
imp 8713 361
imp 112 9995
spec 225 0 5570
spec 9996 1 9997
spec 112 1 5570
mp 112 9998 9999
refl 0
law 10001
subst 206 0 1 5570 10002
mp 206 5570 10003
intro 10004
mp 8713 10000 10005
mp 361 9994 10006
mp 9963 9987 10007
= 163 1
imp 10009 9971
spec 125 70 5570
spec 10010 5 10011
mp 1596 10012 5570
mp 9959 10008 10013
intro 10014
* 17 0
mul0 17
law 10017
= 163 370
refl 70
law 10020
subst 10019 1 0 5570 10021
subst 10009 10016 0 10018 10022
= 1 163
subst 10024 70 5 5570 10021
subst 1468 70 0 10023 10025
mp 940 5570 10026
intro 10027
mp 207 10015 10028
mp 132 5570 10029
intro 10030
gen 10031
mp 1598 5570 10032
intro 10033
dne 10034
intro 10035
intro 10036
gen 10037
gen 10038
mp 3016 9955 10039
intro 10040
= 794 208
imp 10042 89
all 10043
spec 213 628 5570
= 0 628
spec 8714 628 8715
imp 3909 3322
= 2684 0
imp 10049 3322
imp 3861 3929
all 10051
all 10052
imp 10053 4456
imp 10054 89
imp 10055 89
imp 265 10056
imp 10057 89
imp 10058 89
all 10059
imp 10060 89
imp 10061 89
all 10062
imp 10063 89
= 64 7440
imp 10065 89
imp 10064 10066
imp 10067 89
imp 10068 89
all 10069
imp 10070 89
imp 10049 89
imp 10072 3975
imp 3968 10073
imp 10074 89
imp 10071 10075
imp 10076 89
imp 10077 89
imp 10050 10078
imp 10079 89
imp 10080 89
imp 10048 10081
imp 10082 89
imp 10083 89
all 10084
imp 10085 89
imp 3904 10086
imp 3991 2625
imp 10088 89
imp 10087 10089
imp 10090 89
imp 3588 3468
all 10092
all 10093
imp 10094 3945
imp 10095 89
imp 10096 89
imp 265 10097
imp 10098 89
imp 10099 89
all 10100
imp 10101 89
imp 10102 89
all 10103
imp 10104 89
imp 10105 361
imp 10091 10106
imp 4194 942
= 7440 0
imp 10109 942
imp 1273 4214
all 10111
all 10112
imp 10113 1292
imp 10114 89
imp 10115 89
imp 265 10116
imp 10117 89
imp 10118 89
all 10119
imp 10120 89
imp 10121 89
all 10122
imp 10123 89
* 2630 2728
= 64 10125
imp 10126 89
imp 10124 10127
imp 10128 89
imp 10129 89
all 10130
imp 10131 89
imp 10109 89
imp 10133 4247
imp 4240 10134
imp 10135 89
imp 10132 10136
imp 10137 89
imp 10138 89
imp 10110 10139
imp 10140 89
imp 10141 89
imp 10108 10142
imp 10143 89
imp 10144 89
all 10145
imp 10146 89
imp 4189 10147
imp 4263 940
imp 10149 89
imp 10148 10150
imp 10151 89
imp 787 2651
all 10153
all 10154
imp 10155 881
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
imp 10166 361
imp 10152 10167
all 10168
= 10125 0
imp 10170 942
* 2635 2630
= 64 10172
imp 10173 89
imp 1303 10174
imp 10175 89
imp 10176 89
all 10177
imp 10178 89
imp 10170 89
imp 10180 1011
imp 1004 10181
imp 10182 89
imp 10179 10183
imp 10184 89
imp 10185 89
imp 10171 10186
imp 10187 89
imp 10188 89
imp 1267 10189
imp 10190 89
imp 10191 89
all 10192
imp 10193 89
imp 1266 10194
imp 10195 1329
imp 10196 89
imp 10197 1255
all 10198
all 10199
spec 1335 6862 5570
spec 10200 827 10201
spec 10169 794 10202
spec 10107 628 10203
mp 2723 10204 5570
mp 2777 10205 5570
mp 2784 10047 10206
refl 628
law 10208
subst 3227 628 0 5570 10209
mp 10046 10207 10210
intro 10211
mp 8846 10045 10212
= 628 1461
* 628 208
* 1461 208
= 10215 10216
* 794 208
* 285 17
* 10219 208
= 10218 10220
= 794 10219
imp 10221 10222
* 827 208
= 10224 236
= 827 5
imp 10225 10226
all 10227
spec 244 628 5570
spec 10228 1461 10229
spec 10223 1 10230
* 10219 1
= 8739 10232
* 794 827
= 10234 1
* 1461 794
= 6486 1
= 2684 1
* 2393 69
* 2434 462
= 10240 1
* 10219 1461
* 621 127
* 10243 10219
= 10244 1
* 794 1461
* 827 10219
= 10247 1
* 142 794
* 5 10249
* 10219 827
= 1 10251
= 10251 1
* 5 142
* 10254 794
* 2193 1
* 17 1417
= 10256 10257
* 163 1
* 127 59
= 10259 10260
all 10261
spec 86 5 5570
spec 10262 142 10263
spec 10258 794 10264
* 1 827
= 10251 10266
* 1 285
= 1417 10268
spec 66 142 5570
spec 10269 5 10270
refl 10236
law 10272
subst 10267 1461 10254 10271 10273
subst 10253 10255 10250 10265 10274
subst 10252 10236 10250 10275 10273
* 794 10254
* 827 2193
= 10278 1
* 794 142
* 5 10280
* 827 285
* 17 10282
= 10283 70
= 3270 10266
spec 66 794 5570
spec 10285 142 10286
refl 10281
law 10288
subst 10284 10280 10249 10287 10289
* 1051 142
* 17 827
* 10292 1
* 17 3270
= 10293 10294
spec 10262 794 10263
spec 10295 142 10296
* 794 5
* 10298 142
* 827 17
* 10300 285
= 10301 10268
spec 10285 5 10286
refl 10299
law 10304
subst 10302 10298 1051 10303 10305
= 1 10301
* 10300 1
* 827 70
= 10308 10309
* 1374 5
* 10311 1
* 1374 59
= 10312 10313
all 10314
spec 86 794 5570
spec 10315 5 10316
spec 10310 142 10317
subst 10307 10299 10277 10318 10305
subst 10279 10299 10291 10306 10319
subst 10279 10291 10281 10297 10320
subst 10279 10281 10250 10290 10321
= 10247 3270
refl 10246
law 10324
subst 10323 1461 10254 10271 10325
subst 10248 10277 10250 10322 10326
subst 10248 10250 10236 10276 10327
* 1 10219
= 10244 10329
+ 1799 794
= 184 10331
imp 10332 89
all 10333
imp 10334 89
imp 10335 3468
all 10336
all 10337
* 794 285
s 10339
+ 10340 1
+ 827 621
s 10342
* 10343 5
s 10344
= 10341 10345
imp 10346 89
all 10347
imp 10348 89
* 1 10345
+ 10350 10339
= 17 10351
imp 10352 89
all 10353
imp 10354 89
imp 10355 89
imp 10349 10356
imp 10357 89
imp 10358 89
imp 10338 10359
imp 10360 89
imp 10361 89
imp 265 10362
imp 10363 89
imp 10364 89
all 10365
imp 10366 89
imp 10367 89
all 10368
imp 10369 89
= 3865 10345
imp 10371 89
all 10372
imp 10373 89
+ 10350 1799
= 17 10375
imp 10376 89
all 10377
imp 10378 89
imp 10379 89
imp 10374 10380
imp 10381 89
imp 10382 89
imp 10338 10383
imp 10384 89
imp 10385 89
imp 265 10386
imp 10387 89
imp 10388 89
all 10389
imp 10390 89
imp 10391 89
all 10392
imp 10393 89
+ 2299 827
= 184 10395
imp 10396 89
all 10397
imp 10398 89
imp 10399 2651
all 10400
all 10401
+ 1374 628
s 10403
* 10404 5
s 10405
= 4150 10406
imp 10407 89
all 10408
imp 10409 89
* 1 10406
+ 10411 2299
= 17 10412
imp 10413 89
all 10414
imp 10415 89
imp 10416 89
imp 10410 10417
imp 10418 89
imp 10419 89
imp 10402 10420
imp 10421 89
imp 10422 89
imp 265 10423
imp 10424 89
imp 10425 89
all 10426
imp 10427 89
imp 10428 89
all 10429
imp 10430 89
= 769 10406
imp 10432 89
all 10433
imp 10434 89
+ 10411 127
= 17 10436
imp 10437 89
all 10438
imp 10439 89
imp 10440 89
imp 10435 10441
imp 10442 89
imp 10443 89
imp 10402 10444
imp 10445 89
imp 10446 89
imp 265 10447
imp 10448 89
imp 10449 89
all 10450
imp 10451 89
imp 10452 89
all 10453
imp 10454 89
= 827 1
imp 10455 10456
imp 10431 10457
+ 2655 1374
= 184 10459
imp 10460 89
all 10461
imp 10462 89
imp 10463 3929
all 10464
all 10465
s 10331
* 10467 5
s 10468
= 323 10469
imp 10470 89
all 10471
imp 10472 89
* 1 10469
+ 10474 142
= 17 10475
imp 10476 89
all 10477
imp 10478 89
imp 10479 89
imp 10473 10480
imp 10481 89
imp 10482 89
imp 10466 10483
imp 10484 89
imp 10485 89
imp 265 10486
imp 10487 89
imp 10488 89
all 10489
imp 10490 89
imp 10491 89
all 10492
imp 10493 89
= 769 10469
imp 10495 89
all 10496
imp 10497 89
+ 10474 127
= 17 10499
imp 10500 89
all 10501
imp 10502 89
imp 10503 89
imp 10498 10504
imp 10505 89
imp 10506 89
imp 10466 10507
imp 10508 89
imp 10509 89
imp 265 10510
imp 10511 89
imp 10512 89
all 10513
imp 10514 89
imp 10515 89
all 10516
imp 10517 89
imp 10518 119
imp 10494 10519
all 10520
imp 4851 982
imp 10522 89
imp 10523 89
imp 265 10524
imp 10525 89
imp 10526 89
all 10527
imp 10528 89
imp 10529 89
all 10530
imp 10531 89
imp 10532 119
imp 4862 10533
all 10534
all 10535
+ 621 127
spec 1365 1374 5570
spec 10536 10537 10538
spec 10521 794 10539
spec 10458 10219 10540
imp 620 2651
all 10542
all 10543
= 4150 9032
imp 10545 89
all 10546
imp 10547 89
+ 9037 2299
= 17 10549
imp 10550 89
all 10551
imp 10552 89
imp 10553 89
imp 10548 10554
imp 10555 89
imp 10556 89
imp 10544 10557
imp 10558 89
imp 10559 89
imp 265 10560
imp 10561 89
imp 10562 89
all 10563
imp 10564 89
imp 10565 89
all 10566
imp 10567 89
imp 3909 1268
imp 2869 3929
all 10570
all 10571
imp 10572 3778
imp 10573 89
imp 10574 89
imp 265 10575
imp 10576 89
imp 10577 89
all 10578
imp 10579 89
imp 10580 89
all 10581
imp 10582 89
imp 10583 2840
imp 10584 89
imp 10585 89
all 10586
imp 10587 89
imp 2846 3975
imp 3968 10589
imp 10590 89
imp 10588 10591
imp 10592 89
imp 10593 89
imp 3762 10594
imp 10595 89
imp 10596 89
imp 10569 10597
imp 10598 89
imp 10599 89
all 10600
imp 10601 89
imp 3904 10602
imp 3991 1049
imp 10604 89
imp 10603 10605
imp 10606 89
imp 3909 2778
imp 4043 2778
imp 2727 3929
all 10610
all 10611
imp 10612 3665
imp 10613 89
imp 10614 89
imp 265 10615
imp 10616 89
imp 10617 89
all 10618
imp 10619 89
imp 10620 89
all 10621
imp 10622 89
imp 10623 4073
imp 10624 89
imp 10625 89
all 10626
imp 10627 89
imp 10628 4082
imp 10629 89
imp 10630 89
imp 10609 10631
imp 10632 89
imp 10633 89
imp 10608 10634
imp 10635 89
imp 10636 89
all 10637
imp 10638 89
imp 3904 10639
imp 3991 2779
imp 10641 89
imp 10640 10642
imp 10643 89
imp 4194 2923
imp 10109 2923
imp 4146 4214
all 10647
all 10648
imp 10649 4719
imp 10650 89
imp 10651 89
imp 265 10652
imp 10653 89
imp 10654 89
all 10655
imp 10656 89
imp 10657 89
all 10658
imp 10659 89
imp 10660 10127
imp 10661 89
imp 10662 89
all 10663
imp 10664 89
imp 10665 10136
imp 10666 89
imp 10667 89
imp 10646 10668
imp 10669 89
imp 10670 89
imp 10645 10671
imp 10672 89
imp 10673 89
all 10674
imp 10675 89
imp 4189 10676
imp 4263 3322
imp 10678 89
imp 10677 10679
imp 10680 89
imp 4194 2719
imp 4291 2719
imp 3588 4214
all 10684
all 10685
imp 10686 3945
imp 10687 89
imp 10688 89
imp 265 10689
imp 10690 89
imp 10691 89
all 10692
imp 10693 89
imp 10694 89
all 10695
imp 10696 89
imp 10697 4308
imp 10698 89
imp 10699 89
all 10700
imp 10701 89
imp 10702 4317
imp 10703 89
imp 10704 89
imp 10683 10705
imp 10706 89
imp 10707 89
imp 10682 10708
imp 10709 89
imp 10710 89
all 10711
imp 10712 89
imp 4189 10713
imp 4263 2778
imp 10715 89
imp 10714 10716
imp 10717 89
imp 4194 940
imp 4043 940
imp 10532 4073
imp 10721 89
imp 10722 89
all 10723
imp 10724 89
imp 4079 4247
imp 4240 10726
imp 10727 89
imp 10725 10728
imp 10729 89
imp 10730 89
imp 10720 10731
imp 10732 89
imp 10733 89
imp 10719 10734
imp 10735 89
imp 10736 89
all 10737
imp 10738 89
imp 4189 10739
imp 4263 206
imp 10741 89
imp 10740 10742
imp 10743 89
= 1374 2293
imp 10744 10745
imp 10718 10746
imp 10681 10747
imp 4420 2803
imp 10170 2803
imp 4372 4440
all 10751
all 10752
imp 10753 6789
imp 10754 89
imp 10755 89
imp 265 10756
imp 10757 89
imp 10758 89
all 10759
imp 10760 89
imp 10761 89
all 10762
imp 10763 89
imp 10764 10174
imp 10765 89
imp 10766 89
all 10767
imp 10768 89
imp 10180 4486
imp 4479 10770
imp 10771 89
imp 10769 10772
imp 10773 89
imp 10774 89
imp 10750 10775
imp 10776 89
imp 10777 89
imp 10749 10778
imp 10779 89
imp 10780 89
all 10781
imp 10782 89
imp 4415 10783
imp 4502 2923
imp 10785 89
imp 10784 10786
imp 10787 89
imp 4420 942
imp 4554 942
imp 1273 4440
all 10791
all 10792
imp 10793 1292
imp 10794 89
imp 10795 89
imp 265 10796
imp 10797 89
imp 10798 89
all 10799
imp 10800 89
imp 10801 89
all 10802
imp 10803 89
imp 10804 4571
imp 10805 89
imp 10806 89
all 10807
imp 10808 89
imp 10809 4580
imp 10810 89
imp 10811 89
imp 10790 10812
imp 10813 89
imp 10814 89
imp 10789 10815
imp 10816 89
imp 10817 89
all 10818
imp 10819 89
imp 4415 10820
imp 4502 940
imp 10822 89
imp 10821 10823
imp 10824 89
imp 4420 940
imp 4291 940
imp 5081 982
imp 10828 89
imp 10829 89
imp 265 10830
imp 10831 89
imp 10832 89
all 10833
imp 10834 89
imp 10835 89
all 10836
imp 10837 89
imp 10838 4308
imp 10839 89
imp 10840 89
all 10841
imp 10842 89
imp 4314 4486
imp 4479 10844
imp 10845 89
imp 10843 10846
imp 10847 89
imp 10848 89
imp 10827 10849
imp 10850 89
imp 10851 89
imp 10826 10852
imp 10853 89
imp 10854 89
all 10855
imp 10856 89
imp 4415 10857
imp 4502 206
imp 10859 89
imp 10858 10860
imp 10861 89
= 1799 8
imp 10862 10863
imp 10825 10864
imp 10788 10865
all 10866
= 10172 0
imp 10868 1049
* 3913 2635
= 64 10870
imp 10871 89
imp 4821 10872
imp 10873 89
imp 10874 89
all 10875
imp 10876 89
imp 10868 89
imp 10878 4749
imp 4742 10879
imp 10880 89
imp 10877 10881
imp 10882 89
imp 10883 89
imp 10869 10884
imp 10885 89
imp 10886 89
imp 4805 10887
imp 10888 89
imp 10889 89
all 10890
imp 10891 89
imp 4678 10892
imp 10893 4846
imp 10894 89
imp 4683 942
imp 4806 942
imp 1273 4703
all 10898
all 10899
imp 10900 1292
imp 10901 89
imp 10902 89
imp 265 10903
imp 10904 89
imp 10905 89
all 10906
imp 10907 89
imp 10908 89
all 10909
imp 10910 89
imp 10911 4823
imp 10912 89
imp 10913 89
all 10914
imp 10915 89
imp 10916 4832
imp 10917 89
imp 10918 89
imp 10897 10919
imp 10920 89
imp 10921 89
imp 10896 10922
imp 10923 89
imp 10924 89
all 10925
imp 10926 89
imp 4678 10927
imp 4765 940
imp 10929 89
imp 10928 10930
imp 10931 89
imp 4683 940
imp 4554 940
imp 5312 982
imp 10935 89
imp 10936 89
imp 265 10937
imp 10938 89
imp 10939 89
all 10940
imp 10941 89
imp 10942 89
all 10943
imp 10944 89
imp 10945 4571
imp 10946 89
imp 10947 89
all 10948
imp 10949 89
imp 4577 4749
imp 4742 10951
imp 10952 89
imp 10950 10953
imp 10954 89
imp 10955 89
imp 10934 10956
imp 10957 89
imp 10958 89
imp 10933 10959
imp 10960 89
imp 10961 89
all 10962
imp 10963 89
imp 4678 10964
imp 4765 206
imp 10966 89
imp 10965 10967
imp 10968 89
imp 10969 2545
imp 10932 10970
imp 10895 10971
all 10972
all 10973
* 3913 142
= 10975 0
imp 10976 1049
* 4198 285
= 64 10978
imp 10979 89
imp 5051 10980
imp 10981 89
imp 10982 89
all 10983
imp 10984 89
imp 10976 89
imp 10986 4989
imp 4982 10987
imp 10988 89
imp 10985 10989
imp 10990 89
imp 10991 89
imp 10977 10992
imp 10993 89
imp 10994 89
imp 5035 10995
imp 10996 89
imp 10997 89
all 10998
imp 10999 89
imp 4931 11000
imp 11001 5076
imp 11002 89
imp 4936 942
imp 5036 942
imp 1273 4956
all 11006
all 11007
imp 11008 1292
imp 11009 89
imp 11010 89
imp 265 11011
imp 11012 89
imp 11013 89
all 11014
imp 11015 89
imp 11016 89
all 11017
imp 11018 89
imp 11019 5053
imp 11020 89
imp 11021 89
all 11022
imp 11023 89
imp 11024 5062
imp 11025 89
imp 11026 89
imp 11005 11027
imp 11028 89
imp 11029 89
imp 11004 11030
imp 11031 89
imp 11032 89
all 11033
imp 11034 89
imp 4931 11035
imp 5005 940
imp 11037 89
imp 11036 11038
imp 11039 89
imp 4936 940
imp 7559 982
imp 11042 89
imp 11043 89
imp 265 11044
imp 11045 89
imp 11046 89
all 11047
imp 11048 89
imp 11049 89
all 11050
imp 11051 89
imp 11052 1305
imp 11053 89
imp 11054 89
all 11055
imp 11056 89
imp 11057 6215
imp 11058 89
imp 11059 89
imp 1859 11060
imp 11061 89
imp 11062 89
imp 11041 11063
imp 11064 89
imp 11065 89
all 11066
imp 11067 89
imp 4931 11068
imp 5005 206
imp 11070 89
imp 11069 11071
imp 11072 89
imp 11073 2545
imp 11040 11074
imp 11003 11075
all 11076
all 11077
all 11078
imp 207 11079
imp 4079 11080
imp 5282 2474
imp 11082 89
imp 11083 89
all 11084
imp 11085 89
imp 2442 5220
imp 5213 11087
imp 11088 89
imp 11086 11089
imp 11090 89
imp 11091 89
imp 2472 11092
imp 11093 89
imp 11094 89
imp 5266 11095
imp 11096 89
imp 11097 89
all 11098
imp 11099 89
imp 5161 11100
imp 11101 5307
imp 11102 89
imp 5166 942
imp 1273 5187
all 11105
all 11106
imp 11107 1292
imp 11108 89
imp 11109 89
imp 265 11110
imp 11111 89
imp 11112 89
all 11113
imp 11114 89
imp 11115 89
all 11116
imp 11117 89
imp 11118 1545
imp 11119 89
imp 11120 89
all 11121
imp 11122 89
imp 1551 5220
imp 5213 11124
imp 11125 89
imp 11123 11126
imp 11127 89
imp 11128 89
imp 2494 11129
imp 11130 89
imp 11131 89
imp 11104 11132
imp 11133 89
imp 11134 89
all 11135
imp 11136 89
imp 5161 11137
imp 5236 940
imp 11139 89
imp 11138 11140
imp 11141 89
imp 5166 940
imp 7841 982
imp 11144 89
imp 11145 89
imp 265 11146
imp 11147 89
imp 11148 89
all 11149
imp 11150 89
imp 11151 89
all 11152
imp 11153 89
imp 11154 1305
imp 11155 89
imp 11156 89
all 11157
imp 11158 89
imp 11159 6254
imp 11160 89
imp 11161 89
imp 1859 11162
imp 11163 89
imp 11164 89
imp 11143 11165
imp 11166 89
imp 11167 89
all 11168
imp 11169 89
imp 5161 11170
imp 5236 206
imp 11172 89
imp 11171 11173
imp 11174 89
imp 11175 2545
imp 11142 11176
imp 11103 11177
all 11178
all 11179
all 11180
imp 207 11181
imp 2471 11182
all 11183
spec 2594 1374 5570
spec 11184 2299 11185
spec 11081 1799 11186
mp 2846 11187 5570
mp 2946 11188 5570
spec 10974 827 11189
spec 10867 621 11190
spec 10748 127 11191
mp 10091 11192 5570
mp 10644 11193 5570
mp 10607 11194 5570
subst 10568 827 10537 11195 5570
mp 10394 10541 11196
imp 1273 3468
all 11198
all 11199
imp 11200 3827
imp 11201 89
imp 11202 89
imp 265 11203
imp 11204 89
imp 11205 89
all 11206
imp 11207 89
imp 11208 89
all 11209
imp 11210 89
* 827 127
s 11212
+ 11213 1
= 11214 10406
imp 11215 89
all 11216
imp 11217 89
+ 10411 11212
= 17 11219
imp 11220 89
all 11221
imp 11222 89
imp 11223 89
imp 11218 11224
imp 11225 89
imp 11226 89
imp 10402 11227
imp 11228 89
imp 11229 89
imp 265 11230
imp 11231 89
imp 11232 89
all 11233
imp 11234 89
imp 11235 89
all 11236
imp 11237 89
imp 2938 11238
imp 787 3929
all 11240
all 11241
imp 11242 881
imp 11243 89
imp 11244 89
imp 265 11245
imp 11246 89
imp 11247 89
all 11248
imp 11249 89
imp 11250 89
all 11251
imp 11252 89
+ 2655 621
= 184 11254
imp 11255 89
all 11256
imp 11257 89
imp 11258 3929
all 11259
all 11260
* 1374 127
s 11262
+ 11263 1
+ 1799 142
s 11265
* 11266 5
s 11267
= 11264 11268
imp 11269 89
all 11270
imp 11271 89
* 1 11268
+ 11273 11262
= 17 11274
imp 11275 89
all 11276
imp 11277 89
imp 11278 89
imp 11272 11279
imp 11280 89
imp 11281 89
imp 11261 11282
imp 11283 89
imp 11284 89
imp 265 11285
imp 11286 89
imp 11287 89
all 11288
imp 11289 89
imp 11290 89
all 11291
imp 11292 89
imp 11253 11293
all 11294
imp 3708 3468
all 11296
all 11297
imp 11298 3728
imp 11299 89
imp 11300 89
imp 265 11301
imp 11302 89
imp 11303 89
all 11304
imp 11305 89
imp 11306 89
all 11307
imp 11308 89
imp 787 4214
all 11310
all 11311
imp 11312 881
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
+ 2728 621
= 184 11324
imp 11325 89
all 11326
imp 11327 89
imp 11328 4214
all 11329
all 11330
+ 2299 142
s 11332
* 11333 5
s 11334
= 1629 11335
imp 11336 89
all 11337
imp 11338 89
* 1 11335
+ 11340 1627
= 17 11341
imp 11342 89
all 11343
imp 11344 89
imp 11345 89
imp 11339 11346
imp 11347 89
imp 11348 89
imp 11331 11349
imp 11350 89
imp 11351 89
imp 265 11352
imp 11353 89
imp 11354 89
all 11355
imp 11356 89
imp 11357 89
all 11358
imp 11359 89
imp 11323 11360
all 11361
all 11362
imp 2838 11363
imp 787 4440
all 11365
all 11366
imp 11367 881
imp 11368 89
imp 11369 89
imp 265 11370
imp 11371 89
imp 11372 89
all 11373
imp 11374 89
imp 11375 89
all 11376
imp 11377 89
imp 1623 4440
all 11379
all 11380
imp 11381 1647
imp 11382 89
imp 11383 89
imp 265 11384
imp 11385 89
imp 11386 89
all 11387
imp 11388 89
imp 11389 89
all 11390
imp 11391 89
imp 11378 11392
all 11393
all 11394
imp 11253 11395
all 11396
spec 1664 1374 5570
spec 11397 621 11398
spec 11364 285 11399
mp 11309 11400 5570
spec 11295 127 11401
spec 11239 17 11402
mp 11211 11403 5570
mp 10370 11197 11404
refl 794
law 11406
subst 3440 794 10219 11405 11407
refl 10242
law 11409
subst 10330 10219 794 11408 11410
subst 10245 10246 10236 10328 11411
* 142 285
* 17 11413
* 5 11414
= 1 10244
* 2193 10254
* 127 621
* 11418 2193
= 11419 1
* 5 11413
* 17 11421
* 285 621
* 17 11423
* 127 11424
= 11425 1
* 9393 11413
* 2203 1
* 17 370
= 11428 11429
spec 10262 17 10263
spec 11430 11413 11431
* 69 11413
* 462 11423
* 1 11423
= 11434 11435
refl 11433
law 11437
subst 11436 69 9393 9396 11438
= 1 11434
* 127 70
= 1698 11441
* 1461 1
* 142 59
= 11443 11444
all 11445
spec 86 17 5570
spec 11446 5 11447
spec 11442 11413 11448
subst 11440 11433 11422 11449 11438
subst 11426 11433 11427 11439 11450
subst 11426 11427 11415 11432 11451
* 285 10254
* 17 11453
* 621 2193
* 127 11455
= 11456 370
= 11455 1
* 5 2393
* 17 2434
= 11460 70
* 1 621
= 1841 11462
spec 66 285 5570
spec 11463 142 11464
refl 11459
law 11466
subst 11461 2393 11413 11465 11467
* 286 142
* 17 621
* 11470 1
* 17 1841
= 11471 11472
spec 10262 285 10263
spec 11473 142 11474
* 2012 142
* 621 17
* 11477 285
= 11478 10268
spec 11463 5 11464
refl 11476
law 11481
subst 11479 2012 286 11480 11482
= 1 11478
* 11477 1
* 621 70
= 11485 11486
* 628 5
* 11488 1
* 628 59
= 11489 11490
all 11491
spec 86 285 5570
spec 11492 5 11493
spec 11487 142 11494
subst 11484 11476 11453 11495 11482
subst 11458 11476 11469 11483 11496
subst 11458 11469 11459 11475 11497
subst 11458 11459 11421 11468 11498
refl 11454
law 11500
subst 11457 11453 11421 11499 11501
* 11418 1
* 127 1841
= 11503 11504
spec 11446 285 11447
spec 11505 10254 11506
subst 11420 11454 11422 11502 11507
subst 11420 11422 11415 11452 11508
* 2193 1461
* 11418 10219
= 11511 11503
refl 11510
law 11513
subst 11512 1461 10254 10271 11514
spec 11463 17 11464
subst 10330 10219 2193 11516 11410
subst 10245 11510 11417 11515 11517
subst 10245 11417 11415 11509 11518
subst 11416 10242 11415 11519 11410
* 11413 9393
* 11423 2203
= 11522 1
* 5 2193
* 142 11524
* 17 11418
* 285 11526
= 11527 1
* 142 2193
* 5 11529
* 285 11418
* 17 11531
= 11532 70
= 11531 1
* 2198 285
* 901 1
* 127 1417
= 11536 11537
spec 11446 142 11447
spec 11538 285 11539
* 161 285
* 1627 621
= 11542 11462
spec 10269 17 10270
refl 11541
law 11545
subst 11543 161 2198 11544 11546
= 1 11542
* 1627 1
* 285 370
= 11549 11550
* 6562 1
* 621 59
= 11552 11553
all 11554
spec 86 142 5570
spec 11555 17 11556
spec 11551 285 11557
subst 11548 11541 11529 11558 11546
subst 11534 11541 11535 11547 11559
subst 11534 11535 11414 11540 11560
refl 11530
law 11562
subst 11533 11529 11414 11561 11563
* 10254 2193
spec 10258 2193 10264
* 1461 2193
* 10219 11418
* 1 11418
= 11568 11569
refl 11567
law 11571
subst 11570 1461 10254 10271 11572
= 1 11568
* 285 70
= 10232 11575
spec 11555 5 11556
spec 11576 2193 11577
subst 11574 11567 11525 11578 11572
subst 11528 11567 11565 11573 11579
subst 11528 11565 11530 11566 11580
subst 11528 11530 11415 11564 11581
* 285 9393
* 142 11583
* 621 2203
* 285 11585
= 11586 1417
= 11585 1
* 5 10219
* 17 10243
= 11590 70
refl 11589
law 11592
subst 11591 10219 2193 11516 11593
* 286 17
spec 11473 17 11474
* 2012 17
* 11477 127
= 11598 1243
refl 11597
law 11600
subst 11599 2012 286 11480 11601
= 1 11598
spec 11487 17 11494
subst 11603 11597 11583 11604 11601
subst 11588 11597 11595 11602 11605
subst 11588 11595 11589 11596 11606
subst 11588 11589 11524 11594 11607
refl 11584
law 11609
subst 11587 11583 11524 11608 11610
* 11423 1
* 285 1841
= 11612 11613
spec 11555 285 11556
spec 11614 9393 11615
subst 11523 11584 11525 11611 11616
subst 11523 11525 11415 11582 11617
* 11413 69
* 11423 462
= 11620 11612
refl 11619
law 11622
subst 11621 69 9393 9396 11623
* 1 462
= 10240 11625
refl 10239
law 11627
subst 11626 2393 11413 11465 11628
subst 10241 11619 11521 11624 11629
subst 10241 11521 11415 11618 11630
subst 10241 11415 10242 11520 11631
subst 10241 10242 10236 11412 11632
= 2684 11625
= 1 2434
= 3749 2655
imp 11636 89
imp 3748 11637
imp 11638 89
imp 11639 89
all 11640
imp 11641 89
imp 3744 11642
imp 11643 89
imp 3740 11644
imp 11645 89
imp 2811 4008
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
imp 2779 206
+ 11488 1
= 11659 2728
imp 11660 89
imp 4028 11661
imp 11662 89
imp 11663 89
all 11664
imp 11665 89
imp 4024 11666
imp 11667 89
imp 11658 11668
imp 11669 89
= 1841 2655
imp 11670 11671
imp 11657 11672
imp 10718 11673
imp 4420 2625
imp 4554 2625
imp 2634 4440
all 11677
all 11678
imp 11679 2672
imp 11680 89
imp 11681 89
imp 265 11682
imp 11683 89
imp 11684 89
all 11685
imp 11686 89
imp 11687 89
all 11688
imp 11689 89
imp 11690 4571
imp 11691 89
imp 11692 89
all 11693
imp 11694 89
imp 11695 4580
imp 11696 89
imp 11697 89
imp 11676 11698
imp 11699 89
imp 11700 89
imp 11675 11701
imp 11702 89
imp 11703 89
all 11704
imp 11705 89
imp 4415 11706
imp 4502 2719
imp 11708 89
imp 11707 11709
imp 11710 89
= 323 2752
imp 11712 89
all 11713
imp 11714 89
+ 2757 142
= 17 11716
imp 11717 89
all 11718
imp 11719 89
imp 11720 89
imp 11715 11721
imp 11722 89
imp 11723 89
imp 10612 11724
imp 11725 89
imp 11726 89
imp 265 11727
imp 11728 89
imp 11729 89
all 11730
imp 11731 89
imp 11732 89
all 11733
imp 11734 89
imp 4621 4405
imp 11735 11736
imp 11711 11737
all 11738
imp 4873 4668
imp 4862 11740
imp 4848 11741
all 11742
all 11743
imp 1543 5053
imp 11745 89
imp 11746 89
all 11747
imp 11748 89
imp 5059 1556
imp 1416 11750
imp 11751 89
imp 11749 11752
imp 11753 89
imp 11754 89
imp 5037 11755
imp 11756 89
imp 11757 89
imp 1506 11758
imp 11759 89
imp 11760 89
all 11761
imp 11762 89
imp 1505 11763
imp 11764 1574
imp 11765 89
imp 5103 4921
imp 1360 11767
imp 11766 11768
all 11769
all 11770
all 11771
spec 1594 2299 5570
spec 11772 1374 11773
spec 11744 621 11774
spec 11739 285 11775
spec 11674 142 11776
mp 10644 11777 5570
mp 11309 11778 5570
mp 11646 11779 5570
refl 2393
law 11781
subst 11635 2393 2299 11780 11782
= 2684 4242
= 1146 2299
imp 11785 89
imp 1145 11786
imp 11787 89
imp 11788 89
all 11789
imp 11790 89
imp 602 11791
imp 11792 89
imp 943 11793
imp 11794 89
imp 4194 1507
imp 3708 4214
all 11797
all 11798
imp 11799 4060
imp 11800 89
imp 11801 89
imp 265 11802
imp 11803 89
imp 11804 89
all 11805
imp 11806 89
imp 11807 89
all 11808
imp 11809 89
imp 11810 4073
imp 11811 89
imp 11812 89
all 11813
imp 11814 89
imp 11815 10728
imp 11816 89
imp 11817 89
imp 4044 11818
imp 11819 89
imp 11820 89
imp 11796 11821
imp 11822 89
imp 11823 89
all 11824
imp 11825 89
imp 4189 11826
imp 4263 1268
imp 11828 89
imp 11827 11829
imp 11830 89
imp 2927 3115
imp 11832 89
imp 11833 89
imp 265 11834
imp 11835 89
imp 11836 89
all 11837
imp 11838 89
imp 11839 89
all 11840
imp 11841 89
= 1462 2655
imp 11843 89
imp 1460 11844
imp 11845 89
imp 11846 89
all 11847
imp 11848 89
imp 473 11849
imp 11850 89
imp 9229 11851
imp 11852 89
= 370 2299
imp 11853 11854
imp 11842 11855
imp 11831 11856
imp 4420 2779
imp 2808 4440
all 11859
all 11860
imp 11861 2827
imp 11862 89
imp 11863 89
imp 265 11864
imp 11865 89
imp 11866 89
all 11867
imp 11868 89
imp 11869 89
all 11870
imp 11871 89
imp 11872 4308
imp 11873 89
imp 11874 89
all 11875
imp 11876 89
imp 11877 10846
imp 11878 89
imp 11879 89
imp 7713 11880
imp 11881 89
imp 11882 89
imp 11858 11883
imp 11884 89
imp 11885 89
all 11886
imp 11887 89
imp 4415 11888
imp 4502 1507
imp 11890 89
imp 11889 11891
imp 11892 89
imp 10572 9278
imp 11894 89
imp 11895 89
imp 265 11896
imp 11897 89
imp 11898 89
all 11899
imp 11900 89
imp 11901 89
all 11902
imp 11903 89
imp 4358 4179
imp 11904 11905
imp 11893 11906
all 11907
imp 4821 4571
imp 11909 89
imp 11910 89
all 11911
imp 11912 89
imp 11913 10953
imp 11914 89
imp 11915 89
imp 4555 11916
imp 11917 89
imp 11918 89
imp 4805 11919
imp 11920 89
imp 11921 89
all 11922
imp 11923 89
imp 4678 11924
imp 11925 4846
imp 11926 89
imp 4862 11736
imp 11927 11928
all 11929
all 11930
imp 1543 4823
imp 11932 89
imp 11933 89
all 11934
imp 11935 89
imp 4829 1556
imp 1416 11937
imp 11938 89
imp 11936 11939
imp 11940 89
imp 11941 89
imp 4807 11942
imp 11943 89
imp 11944 89
imp 1506 11945
imp 11946 89
imp 11947 89
all 11948
imp 11949 89
imp 1505 11950
imp 11951 1574
imp 11952 89
imp 1360 11740
imp 11953 11954
all 11955
all 11956
all 11957
spec 1594 1799 5570
spec 11958 1374 11959
spec 11931 127 11960
spec 11908 17 11961
spec 11857 5 11962
mp 10607 11963 5570
mp 11211 11964 5570
mp 11795 11965 5570
subst 9392 69 1799 11966 9398
refl 2627
law 11968
subst 11784 1799 69 11967 11969
subst 11634 2299 2393 11783 11970
subst 10238 10239 10236 11633 11971
= 6487 2684
imp 11973 89
imp 4539 11974
imp 11975 89
imp 11976 89
all 11977
imp 11978 89
imp 4535 11979
imp 11980 89
imp 6485 11981
imp 11982 89
imp 10094 4519
imp 11984 89
imp 11985 89
imp 265 11986
imp 11987 89
imp 11988 89
all 11989
imp 11990 89
imp 11991 89
all 11992
imp 11993 89
imp 2654 6642
imp 11995 89
imp 11996 89
imp 265 11997
imp 11998 89
imp 11999 89
all 12000
imp 12001 89
imp 12002 89
all 12003
imp 12004 89
imp 2625 206
+ 10311 1
= 12007 7440
imp 12008 89
imp 6662 12009
imp 12010 89
imp 12011 89
all 12012
imp 12013 89
imp 6658 12014
imp 12015 89
imp 12006 12016
imp 12017 89
= 3270 2684
imp 12018 12019
imp 12005 12020
imp 10681 12021
imp 10053 5673
imp 12023 89
imp 12024 89
imp 265 12025
imp 12026 89
imp 12027 89
all 12028
imp 12029 89
imp 12030 89
all 12031
imp 12032 89
= 1128 10125
imp 12034 89
imp 532 12035
imp 12036 89
imp 12037 89
all 12038
imp 12039 89
imp 332 12040
imp 12041 89
imp 1163 12042
imp 12043 89
= 59 7440
imp 12044 12045
imp 12033 12046
imp 10788 12047
all 12048
= 1128 10172
imp 12050 89
imp 532 12051
imp 12052 89
imp 12053 89
all 12054
imp 12055 89
imp 332 12056
imp 12057 89
imp 1163 12058
imp 12059 89
= 59 10125
imp 12060 12061
imp 4862 12062
imp 10895 12063
all 12064
all 12065
= 10870 0
imp 12067 1049
* 4198 3913
= 64 12069
imp 12070 89
imp 1543 12071
imp 12072 89
imp 12073 89
all 12074
imp 12075 89
imp 12067 89
imp 12077 1556
imp 1416 12078
imp 12079 89
imp 12076 12080
imp 12081 89
imp 12082 89
imp 12068 12083
imp 12084 89
imp 12085 89
imp 1506 12086
imp 12087 89
imp 12088 89
all 12089
imp 12090 89
imp 1505 12091
imp 12092 1574
imp 12093 89
= 1128 10870
imp 12095 89
imp 532 12096
imp 12097 89
imp 12098 89
all 12099
imp 12100 89
imp 332 12101
imp 12102 89
imp 1163 12103
imp 12104 89
= 59 10172
imp 12105 12106
imp 1360 12107
imp 12094 12108
all 12109
all 12110
all 12111
spec 1594 2627 5570
spec 12112 1374 12113
spec 12066 827 12114
spec 12049 794 12115
spec 12022 628 12116
mp 10091 12117 5570
mp 11994 12118 5570
mp 11983 12119 5570
subst 10237 2627 10236 11972 12120
= 1 6486
* 628 794
spec 10285 628 10286
refl 2789
law 12125
subst 12122 2789 12123 12124 12126
subst 10235 2789 10236 12121 12127
subst 10233 794 208 5570 12128
mp 10217 10231 12129
mp 10214 5570 12130
intro 12131
gen 12132
mp 10044 10213 12133
intro 12134
dne 12135
mp 2991 5570 12136
intro 12137
= 1 1461
= 1006 0
imp 3849 206
imp 11211 12141
imp 10607 12142
imp 2923 12143
imp 2927 4111
imp 12145 89
imp 12146 89
imp 265 12147
imp 12148 89
imp 12149 89
all 12150
imp 12151 89
imp 12152 89
all 12153
imp 12154 89
imp 4133 206
imp 12155 12156
imp 11831 12157
imp 2803 12158
all 12159
imp 4569 4308
imp 12161 89
imp 12162 89
all 12163
imp 12164 89
imp 12165 10846
imp 12166 89
imp 12167 89
imp 4292 12168
imp 12169 89
imp 12170 89
imp 4553 12171
imp 12172 89
imp 12173 89
all 12174
imp 12175 89
imp 4415 12176
imp 12177 4594
imp 12178 89
imp 4358 206
imp 4610 12180
imp 12179 12181
imp 4043 12182
all 12183
all 12184
imp 1543 4571
imp 12186 89
imp 12187 89
all 12188
imp 12189 89
imp 4577 1556
imp 1416 12191
imp 12192 89
imp 12190 12193
imp 12194 89
imp 12195 89
imp 4555 12196
imp 12197 89
imp 12198 89
imp 1506 12199
imp 12200 89
imp 12201 89
all 12202
imp 12203 89
imp 1505 12204
imp 12205 1574
imp 12206 89
imp 4621 206
imp 1360 12208
imp 12207 12209
imp 4291 12210
all 12211
all 12212
all 12213
spec 2603 1374 5570
spec 12214 827 12215
spec 12185 17 12216
spec 12160 5 12217
spec 12144 1 12218
mp 3322 12219 5570
mp 2965 12220 5570
mp 2979 12221 5570
mp 2990 12222 5570
subst 3183 1 0 12223 6289
mul0 127
law 12225
subst 12140 0 1 12224 12226
refl 370
law 12228
subst 12139 370 0 12227 12229
= 6862 0
imp 2719 206
* 827 5
+ 12233 1
= 12234 2684
imp 12235 89
imp 4539 12236
imp 12237 89
imp 12238 89
all 12239
imp 12240 89
imp 4535 12241
imp 12242 89
imp 12232 12243
imp 12244 89
imp 12245 206
imp 11994 12246
imp 10091 12247
imp 2628 12248
= 323 2658
imp 12250 89
all 12251
imp 12252 89
+ 2663 142
= 17 12254
imp 12255 89
all 12256
imp 12257 89
imp 12258 89
imp 12253 12259
imp 12260 89
imp 12261 89
imp 2654 12262
imp 12263 89
imp 12264 89
imp 265 12265
imp 12266 89
imp 12267 89
all 12268
imp 12269 89
imp 12270 89
all 12271
imp 12272 89
= 1128 7440
imp 12274 89
imp 532 12275
imp 12276 89
imp 12277 89
all 12278
imp 12279 89
imp 332 12280
imp 12281 89
imp 1163 12282
imp 12283 89
imp 12284 206
imp 12273 12285
imp 10681 12286
imp 10049 12287
all 12288
imp 10170 1049
imp 4569 10174
imp 12291 89
imp 12292 89
all 12293
imp 12294 89
imp 12295 10772
imp 12296 89
imp 12297 89
imp 12290 12298
imp 12299 89
imp 12300 89
imp 4553 12301
imp 12302 89
imp 12303 89
all 12304
imp 12305 89
imp 4415 12306
imp 12307 4594
imp 12308 89
imp 12044 206
imp 4610 12310
imp 12309 12311
imp 10109 12312
all 12313
all 12314
imp 1543 10872
imp 12316 89
imp 12317 89
all 12318
imp 12319 89
imp 10878 1556
imp 1416 12321
imp 12322 89
imp 12320 12323
imp 12324 89
imp 12325 89
imp 10869 12326
imp 12327 89
imp 12328 89
imp 1506 12329
imp 12330 89
imp 12331 89
all 12332
imp 12333 89
imp 1505 12334
imp 12335 1574
imp 12336 89
imp 12060 206
imp 1360 12338
imp 12337 12339
imp 10170 12340
all 12341
all 12342
all 12343
spec 2603 6862 5570
spec 12344 827 12345
spec 12315 794 12346
spec 12289 628 12347
spec 12249 621 12348
= 3970 0
refl 1374
law 12351
subst 3898 1374 0 5570 12352
mul0 1799
law 12354
subst 12350 0 1374 12353 12355
mp 12231 12349 12356
mp 2723 12357 5570
mp 2777 12358 5570
mp 2801 12359 5570
subst 5870 0 370 12230 12360
mp 2991 5570 12361
intro 12362
mp 3345 12138 12363
intro 12364
dne 12365
mp 2991 5570 12366
intro 12367
= 6563 2655
imp 12369 89
imp 3748 12370
imp 12371 89
imp 12372 89
all 12373
imp 12374 89
imp 3744 12375
imp 12376 89
imp 6561 12377
imp 12378 89
imp 12379 206
imp 11309 12380
imp 10644 12381
imp 2803 12382
imp 2811 6748
imp 12384 89
imp 12385 89
imp 265 12386
imp 12387 89
imp 12388 89
all 12389
imp 12390 89
imp 12391 89
all 12392
imp 12393 89
imp 12394 12180
imp 10718 12395
imp 4043 12396
all 12397
imp 4610 12208
imp 4596 12399
imp 4291 12400
all 12401
all 12402
imp 4873 206
imp 1360 12404
imp 11953 12405
imp 4554 12406
all 12407
all 12408
all 12409
spec 2603 1799 5570
spec 12410 827 12411
spec 12403 285 12412
spec 12398 142 12413
spec 12383 127 12414
mp 2923 12415 5570
mp 2865 12416 5570
mp 2901 12417 5570
mp 2921 12418 5570
refl 127
law 12420
subst 1499 127 0 12419 12421
subst 1764 0 127 12422 9939
subst 12139 370 0 12423 12229
= 5597 0
refl 1799
law 12426
subst 4183 1799 0 5570 12427
spec 49 1374 5570
subst 12425 0 1799 12428 12429
mp 12231 12349 12430
mp 2723 12431 5570
mp 2777 12432 5570
mp 2801 12433 5570
subst 5870 0 370 12424 12434
mp 2991 5570 12435
intro 12436
mp 2946 12368 12437
intro 12438
dne 12439
intro 12440
intro 12441
intro 12442
intro 12443
intro 12444
intro 12445
intro 12446
intro 12447
intro 12448
gen 12449
gen 12450
gen 12451
gen 12452
gen 12453
gen 12454
gen 12455
gen 12456
gen 12457
gen 12458
gen 12459
gen 12460
mp 3012 10041 12461
intro 12462
imp 1796 1268
imp 2779 1268
imp 8905 3778
imp 12466 89
imp 12467 89
imp 265 12468
imp 12469 89
imp 12470 89
all 12471
imp 12472 89
imp 12473 89
all 12474
imp 12475 89
imp 12476 8795
imp 12477 89
imp 12478 89
all 12479
imp 12480 89
imp 8801 1883
imp 1840 12482
imp 12483 89
imp 12481 12484
imp 12485 89
imp 12486 89
imp 12465 12487
imp 12488 89
imp 12489 89
imp 12464 12490
imp 12491 89
imp 12492 89
all 12493
imp 12494 89
imp 9552 12495
imp 9554 1049
imp 12497 89
imp 12496 12498
imp 12499 89
imp 1303 361
imp 12500 12501
imp 2368 8840
imp 12503 89
imp 12504 89
all 12505
imp 12506 89
imp 8846 2378
imp 2281 12508
imp 12509 89
imp 12507 12510
imp 12511 89
imp 12512 89
imp 8838 12513
imp 12514 89
imp 12515 89
imp 2354 12516
imp 12517 89
imp 12518 89
all 12519
imp 12520 89
imp 2568 12521
imp 12522 2577
imp 12523 89
imp 9742 361
imp 12524 12525
all 12526
imp 2719 942
imp 1303 5766
imp 12529 89
imp 12530 89
all 12531
imp 12532 89
imp 5772 1011
imp 1004 12534
imp 12535 89
imp 12533 12536
imp 12537 89
imp 12538 89
imp 12528 12539
imp 12540 89
imp 12541 89
imp 1267 12542
imp 12543 89
imp 12544 89
all 12545
imp 12546 89
imp 1266 12547
imp 12548 1329
imp 12549 89
imp 12550 1255
all 12551
all 12552
spec 1335 142 5570
spec 12553 127 12554
spec 12527 17 12555
spec 12502 5 12556
mp 1576 12557 5570
mp 1360 12558 5570
mp 332 8716 12559
mp 8711 12560 8876
intro 12561
mp 2471 8710 12562
* 0 208
= 236 12564
= 235 12564
imp 12566 942
spec 8889 0 8890
spec 12567 1 12568
= 70 48
* 0 17
* 0 127
= 1 12572
spec 49 17 5570
refl 12571
law 12575
subst 12573 12571 0 12574 12576
subst 4359 0 12571 12577 5570
= 1146 621
imp 12579 89
imp 1145 12580
imp 12581 89
imp 12582 89
all 12583
imp 12584 89
imp 602 12585
imp 12586 89
imp 943 12587
imp 12588 89
imp 2297 1507
imp 2778 1507
imp 8978 8840
imp 12592 89
imp 12593 89
all 12594
imp 12595 89
imp 12596 12510
imp 12597 89
imp 12598 89
imp 12591 12599
imp 12600 89
imp 12601 89
imp 12590 12602
imp 12603 89
imp 12604 89
all 12605
imp 12606 89
imp 2568 12607
imp 2570 1268
imp 12609 89
imp 12608 12610
imp 12611 89
= 1462 628
imp 12613 89
imp 1460 12614
imp 12615 89
imp 12616 89
all 12617
imp 12618 89
imp 473 12619
imp 12620 89
imp 9229 12621
imp 12622 89
= 370 621
imp 12623 12624
imp 3126 12625
imp 12612 12626
imp 8721 2779
imp 2719 2779
imp 9005 5766
imp 12630 89
imp 12631 89
all 12632
imp 12633 89
imp 5772 8744
imp 3222 12635
imp 12636 89
imp 12634 12637
imp 12638 89
imp 12639 89
imp 12629 12640
imp 12641 89
imp 12642 89
imp 12628 12643
imp 12644 89
imp 12645 89
all 12646
imp 12647 89
imp 2292 12648
imp 8760 1507
imp 12650 89
imp 12649 12651
imp 12652 89
imp 8905 9278
imp 12654 89
imp 12655 89
imp 265 12656
imp 12657 89
imp 12658 89
all 12659
imp 12660 89
imp 12661 89
all 12662
imp 12663 89
imp 12664 9338
imp 12653 12665
all 12666
imp 3337 5796
imp 12668 89
imp 12669 89
all 12670
imp 12671 89
imp 5802 3275
imp 3268 12673
imp 12674 89
imp 12672 12675
imp 12676 89
imp 12677 89
imp 9343 12678
imp 12679 89
imp 12680 89
imp 3321 12681
imp 12682 89
imp 12683 89
all 12684
imp 12685 89
imp 3233 12686
imp 12687 3362
imp 12688 89
imp 3375 9377
imp 12689 12690
all 12691
all 12692
imp 1543 3339
imp 12694 89
imp 12695 89
all 12696
imp 12697 89
imp 3345 1556
imp 1416 12699
imp 12700 89
imp 12698 12701
imp 12702 89
imp 12703 89
imp 3323 12704
imp 12705 89
imp 12706 89
imp 1506 12707
imp 12708 89
imp 12709 89
all 12710
imp 12711 89
imp 1505 12712
imp 12713 1574
imp 12714 89
imp 3386 3223
imp 1360 12716
imp 12715 12717
all 12718
all 12719
all 12720
spec 1594 285 5570
spec 12721 142 12722
spec 12693 127 12723
spec 12667 17 12724
spec 12627 5 12725
mp 12500 12726 5570
mp 9432 12727 5570
mp 12589 12728 5570
subst 8896 285 12571 12578 12729
subst 8894 69 12571 12730 9399
subst 12570 17 208 5570 12731
mp 12565 12569 12732
mp 940 5570 12733
intro 12734
gen 12735
mp 8709 12563 12736
intro 12737
dne 12738
intro 12739
intro 12740
intro 12741
intro 12742
gen 12743
gen 12744
gen 12745
gen 12746
gen 12747
mp 2604 12463 12748
intro 12749
= 1 18
= 13 0
mp 2576 5570 5570
intro 12753
intro 12754
mp 2578 5570 12755
intro 12756
dne 12757
mp 2570 12758 5570
subst 1037 5 0 12759 8875
= 2 0
mp 2581 5570 5570
intro 12762
intro 12763
mp 2583 5570 12764
intro 12765
dne 12766
mp 2570 12767 5570
subst 3183 1 0 12768 6289
add0 0
law 12770
subst 12761 0 1 12769 12771
subst 12752 0 5 12760 12772
refl 8
law 12774
subst 12751 8 0 12773 12775
mp 2571 5570 5570
intro 12777
intro 12778
mp 2573 5570 12779
intro 12780
dne 12781
mp 2570 12782 5570
subst 3387 0 8 12776 12783
mp 2545 5570 12784
intro 12785
= 2434 0
imp 12787 1268
= 64 4029
imp 12789 89
imp 8733 12790
imp 12791 89
imp 12792 89
all 12793
imp 12794 89
imp 12787 89
imp 12796 8744
imp 3222 12797
imp 12798 89
imp 12795 12799
imp 12800 89
imp 12801 89
imp 12788 12802
imp 12803 89
imp 12804 89
imp 8722 12805
imp 12806 89
imp 12807 89
all 12808
imp 12809 89
imp 8721 1049
imp 2779 1049
imp 1512 3421
all 12813
all 12814
imp 12815 1532
imp 12816 89
imp 12817 89
imp 265 12818
imp 12819 89
imp 12820 89
all 12821
imp 12822 89
imp 12823 89
all 12824
imp 12825 89
imp 12826 8795
imp 12827 89
imp 12828 89
all 12829
imp 12830 89
imp 8801 8744
imp 3222 12832
imp 12833 89
imp 12831 12834
imp 12835 89
imp 12836 89
imp 12812 12837
imp 12838 89
imp 12839 89
imp 12811 12840
imp 12841 89
imp 12842 89
all 12843
imp 12844 89
= 127 25
imp 9672 12846
imp 12845 12847
imp 12810 12848
= 4029 0
imp 12850 1507
= 64 2789
imp 12852 89
imp 9196 12853
imp 12854 89
imp 12855 89
all 12856
imp 12857 89
imp 12850 89
imp 12859 3275
imp 3268 12860
imp 12861 89
imp 12858 12862
imp 12863 89
imp 12864 89
imp 12851 12865
imp 12866 89
imp 12867 89
imp 9185 12868
imp 12869 89
imp 12870 89
all 12871
imp 12872 89
imp 8793 8840
imp 12874 89
imp 12875 89
all 12876
imp 12877 89
imp 8846 3275
imp 3268 12879
imp 12880 89
imp 12878 12881
imp 12882 89
imp 12883 89
imp 8838 12884
imp 12885 89
imp 12886 89
imp 8781 12887
imp 12888 89
imp 12889 89
all 12890
imp 12891 89
= 142 8
imp 9086 12893
imp 12892 12894
imp 12873 12895
all 12896
= 2789 0
imp 12898 1049
= 64 6486
imp 12900 89
imp 3482 12901
imp 12902 89
imp 12903 89
all 12904
imp 12905 89
imp 12898 89
imp 12907 3493
imp 2608 12908
imp 12909 89
imp 12906 12910
imp 12911 89
imp 12912 89
imp 12899 12913
imp 12914 89
imp 12915 89
imp 3452 12916
imp 12917 89
imp 12918 89
all 12919
imp 12920 89
imp 3451 942
imp 11200 1292
imp 12923 89
imp 12924 89
imp 265 12925
imp 12926 89
imp 12927 89
all 12928
imp 12929 89
imp 12930 89
all 12931
imp 12932 89
imp 12933 5766
imp 12934 89
imp 12935 89
all 12936
imp 12937 89
imp 12938 5775
imp 12939 89
imp 12940 89
imp 12528 12941
imp 12942 89
imp 12943 89
imp 12922 12944
imp 12945 89
imp 12946 89
all 12947
imp 12948 89
imp 2778 940
imp 5764 8840
imp 12951 89
imp 12952 89
all 12953
imp 12954 89
imp 12955 9251
imp 12956 89
imp 12957 89
imp 12950 12958
imp 12959 89
imp 12960 89
imp 5749 12961
imp 12962 89
imp 12963 89
all 12964
imp 12965 89
imp 12966 2545
imp 12949 12967
imp 12921 12968
all 12969
all 12970
= 4540 0
imp 12972 1049
* 1374 285
= 64 12974
imp 12975 89
imp 2938 12976
imp 12977 89
imp 12978 89
all 12979
imp 12980 89
imp 12972 89
imp 12982 2702
imp 2695 12983
imp 12984 89
imp 12981 12985
imp 12986 89
imp 12987 89
imp 12973 12988
imp 12989 89
imp 12990 89
imp 2922 12991
imp 12992 89
imp 12993 89
all 12994
imp 12995 89
imp 2624 942
imp 2625 942
imp 6013 1292
imp 12999 89
imp 13000 89
imp 265 13001
imp 13002 89
imp 13003 89
all 13004
imp 13005 89
imp 13006 89
all 13007
imp 13008 89
imp 13009 5796
imp 13010 89
imp 13011 89
all 13012
imp 13013 89
imp 5802 2702
imp 2695 13015
imp 13016 89
imp 13014 13017
imp 13018 89
imp 13019 89
imp 12998 13020
imp 13021 89
imp 13022 89
imp 12997 13023
imp 13024 89
imp 13025 89
all 13026
imp 13027 89
imp 5709 1305
imp 13029 89
imp 13030 89
all 13031
imp 13032 89
imp 1311 2702
imp 2695 13034
imp 13035 89
imp 13033 13036
imp 13037 89
imp 13038 89
imp 1859 13039
imp 13040 89
imp 13041 89
imp 9119 13042
imp 13043 89
imp 13044 89
all 13045
imp 13046 89
imp 13047 2545
imp 13028 13048
imp 12996 13049
all 13050
all 13051
all 13052
imp 207 13053
imp 1551 13054
imp 2292 13055
imp 5898 2474
imp 13057 89
imp 13058 89
all 13059
imp 13060 89
imp 2442 3975
imp 3968 13062
imp 13063 89
imp 13061 13064
imp 13065 89
imp 13066 89
imp 2472 13067
imp 13068 89
imp 13069 89
imp 5884 13070
imp 13071 89
imp 13072 89
all 13073
imp 13074 89
imp 3909 942
imp 1273 3929
all 13077
all 13078
imp 13079 1292
imp 13080 89
imp 13081 89
imp 265 13082
imp 13083 89
imp 13084 89
all 13085
imp 13086 89
imp 13087 89
all 13088
imp 13089 89
imp 13090 1545
imp 13091 89
imp 13092 89
all 13093
imp 13094 89
imp 1551 3975
imp 3968 13096
imp 13097 89
imp 13095 13098
imp 13099 89
imp 13100 89
imp 2494 13101
imp 13102 89
imp 13103 89
imp 13076 13104
imp 13105 89
imp 13106 89
all 13107
imp 13108 89
imp 3909 940
imp 4599 982
imp 13111 89
imp 13112 89
imp 265 13113
imp 13114 89
imp 13115 89
all 13116
imp 13117 89
imp 13118 89
all 13119
imp 13120 89
imp 13121 1305
imp 13122 89
imp 13123 89
all 13124
imp 13125 89
imp 1311 3975
imp 3968 13127
imp 13128 89
imp 13126 13129
imp 13130 89
imp 13131 89
imp 1859 13132
imp 13133 89
imp 13134 89
imp 13110 13135
imp 13136 89
imp 13137 89
all 13138
imp 13139 89
imp 13140 2545
imp 13109 13141
imp 13075 13142
all 13143
all 13144
all 13145
imp 207 13146
imp 2471 13147
imp 3233 13148
all 13149
spec 2556 285 5570
spec 13150 142 13151
spec 13056 127 13152
mp 2568 13153 5570
mp 1311 13154 5570
mp 1092 13155 5570
spec 12971 17 13156
spec 12897 5 13157
spec 12849 1 13158
mp 2569 5570 5570
intro 13160
intro 13161
mp 2573 5570 13162
intro 13163
dne 13164
mp 2568 13165 5570
mp 2493 13159 13166
mp 2575 5570 5570
intro 13168
intro 13169
mp 2578 5570 13170
intro 13171
dne 13172
mp 2568 13173 5570
mp 2513 13167 13174
mp 2580 5570 5570
intro 13176
intro 13177
mp 2583 5570 13178
intro 13179
dne 13180
mp 2568 13181 5570
mp 2544 13175 13182
mp 2545 5570 13183
intro 13184
mp 2570 12786 13185
intro 13186
dne 13187
intro 13188
intro 13189
intro 13190
gen 13191
gen 13192
gen 13193
intro 13194
intro 13195
gen 13196
gen 13197
gen 13198
mp 2595 12750 13199
intro 13200
= 127 18
imp 8721 942
imp 1273 3421
all 13204
all 13205
imp 13206 1292
imp 13207 89
imp 13208 89
imp 265 13209
imp 13210 89
imp 13211 89
all 13212
imp 13213 89
imp 13214 89
all 13215
imp 13216 89
imp 13217 1545
imp 13218 89
imp 13219 89
all 13220
imp 13221 89
imp 13222 8747
imp 13223 89
imp 13224 89
imp 2494 13225
imp 13226 89
imp 13227 89
imp 13203 13228
imp 13229 89
imp 13230 89
all 13231
= 142 2390
imp 12898 940
imp 5764 12901
imp 13235 89
imp 13236 89
all 13237
imp 13238 89
imp 13239 12910
imp 13240 89
imp 13241 89
imp 13234 13242
imp 13243 89
imp 13244 89
imp 5749 13245
imp 13246 89
imp 13247 89
all 13248
imp 13249 89
+ 142 127
= 1 13251
imp 13250 13252
imp 8721 2391
imp 12787 2391
imp 2400 3421
all 13256
all 13257
imp 13258 2421
imp 13259 89
imp 13260 89
imp 265 13261
imp 13262 89
imp 13263 89
all 13264
imp 13265 89
imp 13266 89
all 13267
imp 13268 89
= 2433 4029
imp 13270 89
imp 13269 13271
imp 13272 89
imp 13273 89
all 13274
imp 13275 89
= 8739 69
imp 13277 89
all 13278
imp 13279 89
imp 13280 89
imp 12796 13281
imp 3222 13282
imp 13283 89
imp 13276 13284
imp 13285 89
imp 13286 89
imp 13255 13287
imp 13288 89
imp 13289 89
imp 13254 13290
imp 13291 89
= 13251 0
imp 3238 13293
imp 12850 13293
+ 1374 827
= 184 13296
imp 13297 89
all 13298
imp 13299 89
imp 13300 2744
all 13301
all 13302
+ 794 628
s 13304
* 13305 5
s 13306
= 769 13307
imp 13308 89
all 13309
imp 13310 89
* 1 13307
+ 13312 127
= 17 13313
imp 13314 89
all 13315
imp 13316 89
imp 13317 89
imp 13311 13318
imp 13319 89
imp 13320 89
imp 13303 13321
imp 13322 89
imp 13323 89
imp 265 13324
imp 13325 89
imp 13326 89
all 13327
imp 13328 89
imp 13329 89
all 13330
imp 13331 89
imp 13332 12853
imp 13333 89
imp 13334 89
all 13335
imp 13336 89
imp 13337 12862
imp 13338 89
imp 13339 89
imp 13295 13340
imp 13341 89
imp 13342 89
imp 13294 13343
imp 13344 89
= 6486 0
imp 13346 940
= 64 6663
imp 13348 89
imp 5709 13349
imp 13350 89
imp 13351 89
all 13352
imp 13353 89
imp 13346 89
imp 13355 2702
imp 2695 13356
imp 13357 89
imp 13354 13358
imp 13359 89
imp 13360 89
imp 13347 13361
imp 13362 89
imp 13363 89
imp 9119 13364
imp 13365 89
imp 13366 89
all 13367
imp 13368 89
+ 285 142
= 1 13370
imp 13369 13371
all 13372
imp 13345 13373
= 6663 0
imp 13375 940
= 64 6862
imp 13377 89
imp 13121 13378
imp 13379 89
imp 13380 89
all 13381
imp 13382 89
imp 13375 89
imp 13384 3975
imp 3968 13385
imp 13386 89
imp 13383 13387
imp 13388 89
imp 13389 89
imp 13376 13390
imp 13391 89
imp 13392 89
imp 13110 13393
imp 13394 89
imp 13395 89
all 13396
imp 13397 89
imp 13398 1037
all 13399
imp 13247 13400
all 13401
imp 10532 1305
imp 13403 89
imp 13404 89
all 13405
imp 13406 89
imp 1311 4247
imp 4240 13408
imp 13409 89
imp 13407 13410
imp 13411 89
imp 13412 89
imp 1859 13413
imp 13414 89
imp 13415 89
imp 10719 13416
imp 13417 89
imp 13418 89
all 13419
imp 13420 89
imp 13421 1037
all 13422
imp 9135 13423
all 13424
all 13425
spec 1911 628 5570
spec 13426 2434 13427
spec 13402 2390 13428
spec 13374 59 13429
= 1405 628
imp 13431 89
imp 12826 13432
imp 13433 89
imp 13434 89
all 13435
imp 13436 89
= 8739 17
imp 13438 89
all 13439
imp 13440 89
imp 13441 89
imp 8801 13442
imp 3222 13443
imp 13444 89
imp 13437 13445
imp 13446 89
imp 13447 89
imp 12812 13448
imp 13449 89
imp 13450 89
imp 12811 13451
imp 13452 89
imp 3238 1268
imp 2778 1268
imp 2872 3778
imp 13456 89
imp 13457 89
imp 265 13458
imp 13459 89
imp 13460 89
all 13461
imp 13462 89
imp 13463 89
all 13464
imp 13465 89
= 1243 794
imp 13467 89
imp 13466 13468
imp 13469 89
imp 13470 89
all 13471
imp 13472 89
= 3270 127
imp 13474 89
all 13475
imp 13476 89
imp 13477 89
imp 8846 13478
imp 3268 13479
imp 13480 89
imp 13473 13481
imp 13482 89
imp 13483 89
imp 13455 13484
imp 13485 89
imp 13486 89
imp 13454 13487
imp 13488 89
imp 3337 8795
imp 13490 89
imp 13491 89
all 13492
imp 13493 89
imp 13494 8804
imp 13495 89
imp 13496 89
imp 12812 13497
imp 13498 89
imp 13499 89
imp 3321 13500
imp 13501 89
* 1 163
= 13503 2789
imp 13504 89
imp 13332 13505
imp 13506 89
imp 13507 89
all 13508
imp 13509 89
= 3270 163
imp 13511 89
all 13512
imp 13513 89
imp 13514 89
imp 12859 13515
imp 3268 13516
imp 13517 89
imp 13510 13518
imp 13519 89
imp 13520 89
imp 13295 13521
imp 13522 89
imp 13523 89
imp 13294 13524
imp 13525 89
imp 13502 13526
imp 13489 13527
imp 8801 13528
imp 8846 13529
imp 3446 13530
imp 3451 1507
imp 2719 1507
imp 11298 4060
imp 13534 89
imp 13535 89
imp 265 13536
imp 13537 89
imp 13538 89
all 13539
imp 13540 89
imp 13541 89
all 13542
imp 13543 89
= 1405 827
imp 13545 89
imp 13544 13546
imp 13547 89
imp 13548 89
all 13549
imp 13550 89
= 3488 17
imp 13552 89
all 13553
imp 13554 89
imp 13555 89
imp 5772 13556
imp 2608 13557
imp 13558 89
imp 13551 13559
imp 13560 89
imp 13561 89
imp 13533 13562
imp 13563 89
imp 13564 89
imp 13532 13565
imp 13566 89
imp 3451 1268
imp 6306 3778
imp 13569 89
imp 13570 89
imp 265 13571
imp 13572 89
imp 13573 89
all 13574
imp 13575 89
imp 13576 89
all 13577
imp 13578 89
imp 13579 8840
imp 13580 89
imp 13581 89
all 13582
imp 13583 89
imp 13584 9251
imp 13585 89
imp 13586 89
imp 13455 13587
imp 13588 89
imp 13589 89
imp 13568 13590
imp 13591 89
= 13370 0
imp 3451 13593
imp 12898 13593
+ 1799 1374
= 184 13596
imp 13597 89
all 13598
imp 13599 89
imp 13600 3468
all 13601
all 13602
s 2396
* 13604 5
s 13605
= 769 13606
imp 13607 89
all 13608
imp 13609 89
* 1 13606
+ 13611 127
= 17 13612
imp 13613 89
all 13614
imp 13615 89
imp 13616 89
imp 13610 13617
imp 13618 89
imp 13619 89
imp 13603 13620
imp 13621 89
imp 13622 89
imp 265 13623
imp 13624 89
imp 13625 89
all 13626
imp 13627 89
imp 13628 89
all 13629
imp 13630 89
= 2433 6486
imp 13632 89
imp 13631 13633
imp 13634 89
imp 13635 89
all 13636
imp 13637 89
= 3488 69
imp 13639 89
all 13640
imp 13641 89
imp 13642 89
imp 12907 13643
imp 2608 13644
imp 13645 89
imp 13638 13646
imp 13647 89
imp 13648 89
imp 13595 13649
imp 13650 89
imp 13651 89
imp 13594 13652
imp 13653 89
imp 13592 13654
imp 13567 13655
imp 8846 13656
imp 5772 13657
imp 2619 13658
all 13659
imp 2625 2779
= 1405 1374
imp 13662 89
imp 2838 13663
imp 13664 89
imp 13665 89
all 13666
imp 13667 89
= 2697 17
imp 13669 89
all 13670
imp 13671 89
imp 13672 89
imp 5802 13673
imp 2695 13674
imp 13675 89
imp 13668 13676
imp 13677 89
imp 13678 89
imp 13661 13679
imp 13680 89
imp 13681 89
imp 2802 13682
imp 13683 89
imp 13009 5766
imp 13685 89
imp 13686 89
all 13687
imp 13688 89
imp 13689 9312
imp 13690 89
imp 13691 89
imp 12528 13692
imp 13693 89
imp 13694 89
imp 12997 13695
imp 13696 89
+ 621 17
= 13698 0
imp 2624 13699
imp 13346 13699
+ 2299 794
= 184 13702
imp 13703 89
all 13704
imp 13705 89
imp 13706 2651
all 13707
all 13708
+ 1374 621
s 13710
* 13711 5
s 13712
= 769 13713
imp 13714 89
all 13715
imp 13716 89
* 1 13713
+ 13718 127
= 17 13719
imp 13720 89
all 13721
imp 13722 89
imp 13723 89
imp 13717 13724
imp 13725 89
imp 13726 89
imp 13709 13727
imp 13728 89
imp 13729 89
imp 265 13730
imp 13731 89
imp 13732 89
all 13733
imp 13734 89
imp 13735 89
all 13736
imp 13737 89
= 2433 6663
imp 13739 89
imp 13738 13740
imp 13741 89
imp 13742 89
all 13743
imp 13744 89
= 2697 69
imp 13746 89
all 13747
imp 13748 89
imp 13749 89
imp 13355 13750
imp 2695 13751
imp 13752 89
imp 13745 13753
imp 13754 89
imp 13755 89
imp 13701 13756
imp 13757 89
imp 13758 89
imp 13700 13759
imp 13760 89
imp 13697 13761
imp 13684 13762
imp 5772 13763
imp 5802 13764
imp 3904 13765
all 13766
all 13767
= 1405 1799
imp 13769 89
imp 5898 13770
imp 13771 89
imp 13772 89
all 13773
imp 13774 89
= 3970 17
imp 13776 89
all 13777
imp 13778 89
imp 13779 89
imp 3345 13780
imp 3968 13781
imp 13782 89
imp 13775 13783
imp 13784 89
imp 13785 89
imp 3323 13786
imp 13787 89
imp 13788 89
imp 5884 13789
imp 13790 89
imp 13090 5796
imp 13792 89
imp 13793 89
all 13794
imp 13795 89
imp 5802 3975
imp 3968 13797
imp 13798 89
imp 13796 13799
imp 13800 89
imp 13801 89
imp 12998 13802
imp 13803 89
imp 13804 89
imp 13076 13805
imp 13806 89
imp 3909 2391
imp 13375 2391
imp 2400 3929
all 13810
all 13811
imp 13812 2421
imp 13813 89
imp 13814 89
imp 265 13815
imp 13816 89
imp 13817 89
all 13818
imp 13819 89
imp 13820 89
all 13821
imp 13822 89
= 2433 6862
imp 13824 89
imp 13823 13825
imp 13826 89
imp 13827 89
all 13828
imp 13829 89
= 3970 69
imp 13831 89
all 13832
imp 13833 89
imp 13834 89
imp 13384 13835
imp 3968 13836
imp 13837 89
imp 13830 13838
imp 13839 89
imp 13840 89
imp 13809 13841
imp 13842 89
imp 13843 89
imp 13808 13844
imp 13845 89
imp 13807 13846
imp 13791 13847
imp 5802 13848
imp 3345 13849
imp 4189 13850
all 13851
all 13852
all 13853
= 1405 2299
imp 13855 89
imp 4306 13856
imp 13857 89
imp 13858 89
all 13859
imp 13860 89
= 4242 17
imp 13862 89
all 13863
imp 13864 89
imp 13865 89
imp 2946 13866
imp 4240 13867
imp 13868 89
imp 13861 13869
imp 13870 89
imp 13871 89
imp 2924 13872
imp 13873 89
imp 13874 89
imp 4290 13875
imp 13876 89
imp 10124 1305
imp 13878 89
imp 13879 89
all 13880
imp 13881 89
imp 13882 13410
imp 13883 89
imp 13884 89
imp 1269 13885
imp 13886 89
imp 13887 89
imp 10108 13888
imp 13889 89
imp 4194 2391
* 1799 142
= 13892 0
imp 13893 2391
imp 2400 4214
all 13895
all 13896
imp 13897 2421
imp 13898 89
imp 13899 89
imp 265 13900
imp 13901 89
imp 13902 89
all 13903
imp 13904 89
imp 13905 89
all 13906
imp 13907 89
* 2299 285
= 2433 13909
imp 13910 89
imp 13908 13911
imp 13912 89
imp 13913 89
all 13914
imp 13915 89
imp 13893 89
= 4242 69
imp 13918 89
all 13919
imp 13920 89
imp 13921 89
imp 13917 13922
imp 4240 13923
imp 13924 89
imp 13916 13925
imp 13926 89
imp 13927 89
imp 13894 13928
imp 13929 89
imp 13930 89
imp 13891 13931
imp 13932 89
imp 13890 13933
imp 13877 13934
imp 1311 13935
imp 2946 13936
imp 4415 13937
all 13938
all 13939
all 13940
all 13941
imp 4569 2331
imp 13943 89
imp 13944 89
all 13945
imp 13946 89
= 4481 17
imp 13948 89
all 13949
imp 13950 89
imp 13951 89
imp 1551 13952
imp 4479 13953
imp 13954 89
imp 13947 13955
imp 13956 89
imp 13957 89
imp 1508 13958
imp 13959 89
imp 13960 89
imp 4553 13961
imp 13962 89
imp 10804 1305
imp 13964 89
imp 13965 89
all 13966
imp 13967 89
imp 1311 4486
imp 4479 13969
imp 13970 89
imp 13968 13971
imp 13972 89
imp 13973 89
imp 1269 13974
imp 13975 89
imp 13976 89
imp 10789 13977
imp 13978 89
imp 4420 2391
imp 2400 4440
all 13981
all 13982
imp 13983 2421
imp 13984 89
imp 13985 89
imp 265 13986
imp 13987 89
imp 13988 89
all 13989
imp 13990 89
imp 13991 89
all 13992
imp 13993 89
imp 13994 2436
imp 13995 89
imp 13996 89
all 13997
imp 13998 89
= 4481 69
imp 14000 89
all 14001
imp 14002 89
imp 14003 89
imp 2442 14004
imp 4479 14005
imp 14006 89
imp 13999 14007
imp 14008 89
imp 14009 89
imp 2395 14010
imp 14011 89
imp 14012 89
imp 13980 14013
imp 14014 89
imp 13979 14015
imp 13963 14016
imp 1311 14017
imp 1551 14018
imp 4678 14019
all 14020
all 14021
all 14022
all 14023
all 14024
spec 2469 628 5570
spec 14025 621 14026
spec 13942 285 14027
spec 13854 127 14028
spec 13768 17 14029
spec 13660 5 14030
spec 13531 1 14031
mp 3233 14032 5570
mp 8801 14033 5570
mp 1551 14034 5570
mp 13453 14035 5570
mp 13230 14036 5570
mp 13292 13430 14037
spec 13253 142 14038
mp 12873 14039 5570
mp 13233 5570 14040
intro 14041
gen 14042
mp 13232 5570 14043
intro 14044
dne 14045
mp 13202 5570 14046
intro 14047
gen 14048
mp 2512 5570 14049
intro 14050
dne 14051
intro 14052
intro 14053
intro 14054
gen 14055
gen 14056
gen 14057
intro 14058
intro 14059
intro 14060
gen 14061
gen 14062
gen 14063
mp 2557 13201 14064
intro 14065
imp 8721 13293
imp 12787 13293
imp 13300 3421
all 14069
all 14070
imp 14071 13321
imp 14072 89
imp 14073 89
imp 265 14074
imp 14075 89
imp 14076 89
all 14077
imp 14078 89
imp 14079 89
all 14080
imp 14081 89
= 11625 4029
imp 14083 89
imp 14082 14084
imp 14085 89
imp 14086 89
all 14087
imp 14088 89
= 8739 462
imp 14090 89
all 14091
imp 14092 89
imp 14093 89
imp 12796 14094
imp 3222 14095
imp 14096 89
imp 14089 14097
imp 14098 89
imp 14099 89
imp 14068 14100
imp 14101 89
imp 14102 89
imp 14067 14103
imp 14104 89
imp 12826 2331
imp 14106 89
imp 14107 89
all 14108
imp 14109 89
imp 1551 13442
imp 3222 14111
imp 14112 89
imp 14110 14113
imp 14114 89
imp 14115 89
imp 1508 14116
imp 14117 89
imp 14118 89
imp 12811 14119
imp 14120 89
imp 3238 13593
imp 12850 13593
imp 13600 2744
all 14124
all 14125
imp 14126 13620
imp 14127 89
imp 14128 89
imp 265 14129
imp 14130 89
imp 14131 89
all 14132
imp 14133 89
imp 14134 89
all 14135
imp 14136 89
* 1 1451
= 14138 2789
imp 14139 89
imp 14137 14140
imp 14141 89
imp 14142 89
all 14143
imp 14144 89
= 3270 1451
imp 14146 89
all 14147
imp 14148 89
imp 14149 89
imp 12859 14150
imp 3268 14151
imp 14152 89
imp 14145 14153
imp 14154 89
imp 14155 89
imp 14123 14156
imp 14157 89
imp 14158 89
imp 14122 14159
imp 14160 89
= 3447 5
imp 14162 89
all 14163
imp 14164 89
imp 14165 3182
imp 2608 14166
spec 9793 794 9794
spec 14167 51 14168
mp 3268 5570 5570
intro 14170
intro 14171
mp 3445 5570 14172
intro 14173
dne 14174
mp 3268 14169 14175
mp 3238 14176 5570
mp 9787 9788 14177
intro 14178
dne 14179
intro 14180
mp 14122 5570 14181
= 0 4029
= 328 2789
imp 14184 89
all 14185
imp 14186 89
spec 8714 4029 8715
= 328 12233
imp 14189 89
all 14190
imp 14191 89
imp 361 14192
imp 4535 14193
spec 368 628 5570
spec 14194 621 14195
imp 10046 89
= 2 794
imp 14198 89
all 14199
imp 14200 89
spec 9996 628 9997
spec 112 628 5570
mp 14201 14202 14203
subst 206 0 628 5570 10002
mp 2778 5570 14205
intro 14206
mp 14197 14204 14207
mp 2784 14196 14208
= 0 621
imp 14210 89
= 2 628
imp 14212 89
all 14213
imp 14214 89
spec 9996 621 9997
spec 112 621 5570
mp 14215 14216 14217
subst 206 0 621 5570 10002
mp 2779 5570 14219
intro 14220
mp 14211 14218 14221
mp 4024 14209 14222
mp 14187 14188 14223
= 1 2789
refl 4029
law 14226
subst 14225 4029 0 5570 14227
mp 14183 14224 14228
intro 14229
mp 12850 14230 5570
intro 14231
dne 14232
intro 14233
mp 14123 5570 14234
s 1451
+ 14236 1
= 14237 13307
imp 14238 89
all 14239
imp 14240 89
+ 13312 1451
= 17 14242
imp 14243 89
all 14244
imp 14245 89
imp 14246 89
imp 14241 14247
imp 14248 89
imp 14249 89
imp 14071 14250
imp 14251 89
imp 14252 89
imp 265 14253
imp 14254 89
imp 14255 89
all 14256
imp 14257 89
imp 14258 89
all 14259
imp 14260 89
* 59 462
= 14262 4029
imp 14263 89
imp 14261 14264
imp 14265 89
spec 14143 59 5570
= 1629 13606
imp 14268 89
all 14269
imp 14270 89
+ 13611 1627
= 17 14272
imp 14273 89
all 14274
imp 14275 89
imp 14276 89
imp 14271 14277
imp 14278 89
imp 14279 89
imp 14126 14280
imp 14281 89
imp 14282 89
imp 265 14283
imp 14284 89
imp 14285 89
all 14286
imp 14287 89
imp 14288 89
all 14289
imp 14290 89
imp 13466 14291
+ 2299 621
= 184 14293
imp 14294 89
all 14295
imp 14296 89
imp 14297 3468
all 14298
all 14299
s 10243
+ 14301 1
+ 1374 142
s 14303
* 14304 5
s 14305
= 14302 14306
imp 14307 89
all 14308
imp 14309 89
* 1 14306
+ 14311 10243
= 17 14312
imp 14313 89
all 14314
imp 14315 89
imp 14316 89
imp 14310 14317
imp 14318 89
imp 14319 89
imp 14300 14320
imp 14321 89
imp 14322 89
imp 265 14323
imp 14324 89
imp 14325 89
all 14326
imp 14327 89
imp 14328 89
all 14329
imp 14330 89
imp 5855 14331
all 14332
imp 11258 2651
all 14334
all 14335
= 1629 11268
imp 14337 89
all 14338
imp 14339 89
+ 11273 1627
= 17 14341
imp 14342 89
all 14343
imp 14344 89
imp 14345 89
imp 14340 14346
imp 14347 89
imp 14348 89
imp 14336 14349
imp 14350 89
imp 14351 89
imp 265 14352
imp 14353 89
imp 14354 89
all 14355
imp 14356 89
imp 14357 89
all 14358
imp 14359 89
imp 10166 14360
all 14361
all 14362
imp 9196 14363
imp 1623 3929
all 14365
all 14366
imp 14367 1647
imp 14368 89
imp 14369 89
imp 265 14370
imp 14371 89
imp 14372 89
all 14373
imp 14374 89
imp 14375 89
all 14376
imp 14377 89
imp 11253 14378
all 14379
all 14380
imp 5855 14381
all 14382
spec 1664 794 5570
spec 14383 285 14384
spec 14364 5 14385
mp 9289 14386 5570
spec 14333 142 14387
spec 14292 1 14388
mp 12826 14389 5570
mp 14261 5570 14390
* 69 1451
= 14392 1
* 5 127
* 14394 1405
* 2198 14394
= 14396 1
* 628 1405
* 794 14394
= 14399 8739
refl 14398
law 14401
subst 14400 1405 621 5570 14402
* 1 14394
= 14396 14404
refl 14395
law 14406
subst 14405 14394 628 5570 14407
subst 14397 14398 4029 14403 14408
* 5 2203
* 1 14410
= 1 14396
* 1 2203
* 5 14413
* 127 142
* 5 14415
* 17 14416
= 14417 1
* 64 2203
* 9393 1
* 5 70
= 14420 14421
spec 86 1 5570
spec 85 5 14423
spec 14422 2203 14424
* 59 2203
* 69 14415
* 1 14415
= 14427 14428
= 70 1405
spec 66 5 5570
spec 14430 1 14431
refl 14426
law 14433
subst 14429 59 64 14432 14434
= 1 14427
spec 10262 1 10263
spec 84 2203 14437
subst 14436 14426 14414 14438 14434
subst 14418 14426 14419 14435 14439
subst 14418 14419 14411 14425 14440
* 127 1405
* 5 14442
* 142 14394
* 17 14444
= 14445 70
= 14444 1
* 5 1451
= 14448 59
= 1006 5871
spec 66 127 5570
spec 14450 17 14451
refl 11625
law 14453
subst 14449 462 2203 14452 14454
* 1243 17
* 10254 1
* 5 1006
= 14457 14458
spec 85 127 14423
spec 14459 17 14460
* 370 17
* 1461 127
= 14463 1243
spec 14450 1 14451
refl 14462
law 14466
subst 14464 370 1243 14465 14467
= 1 14463
* 2012 1
* 285 59
= 14470 14471
all 14472
spec 86 127 5570
spec 14473 1 14474
spec 11445 17 14475
subst 14469 14462 14442 14476 14467
subst 14447 14462 14456 14468 14477
subst 14447 14456 11625 14461 14478
subst 14447 11625 14413 14455 14479
refl 14443
law 14481
subst 14446 14442 14413 14480 14482
* 2198 1
* 17 1006
= 14484 14485
spec 10262 127 10263
spec 14486 1405 14487
subst 14397 14443 14414 14483 14488
subst 14397 14414 14411 14441 14489
subst 14412 14395 14411 14490 14407
* 64 462
* 9393 1451
= 14493 14420
refl 14492
law 14495
subst 14494 462 2203 14452 14496
= 14392 14138
refl 14262
law 14499
subst 14498 59 64 14432 14500
subst 14393 14492 14419 14497 14501
subst 14393 14419 14411 14425 14502
subst 14393 14411 14395 14491 14503
subst 14393 14395 4029 14409 14504
mp 14263 14391 14505
intro 14506
mp 14266 14267 14507
intro 14508
mp 14145 5570 14509
= 3270 142
imp 14511 89
all 14512
imp 14513 89
imp 14514 89
= 3488 285
imp 14516 89
all 14517
imp 14518 89
imp 14519 89
= 3488 2012
imp 14521 89
all 14522
imp 14523 89
imp 14524 89
imp 3493 14525
imp 14520 14526
imp 2619 14527
imp 2702 13750
imp 13673 14529
imp 3904 14530
all 14531
spec 2276 794 5570
spec 14532 127 14533
spec 14528 17 14534
mp 3446 14535 5570
= 5871 794
imp 14537 89
imp 9196 14538
imp 14539 89
imp 14540 89
all 14541
imp 14542 89
imp 8846 14515
imp 3268 14544
imp 14545 89
imp 14543 14546
imp 14547 89
imp 14548 89
imp 12591 14549
imp 14550 89
imp 14551 89
imp 9185 14552
imp 14553 89
imp 3556 5766
imp 14555 89
imp 14556 89
all 14557
imp 14558 89
imp 14559 5775
imp 14560 89
imp 14561 89
imp 12629 14562
imp 14563 89
imp 14564 89
imp 3540 14565
imp 14566 89
imp 14567 5774
imp 5709 5796
imp 14569 89
imp 14570 89
all 14571
imp 14572 89
imp 14573 13017
imp 14574 89
imp 14575 89
imp 5794 14576
imp 14577 89
imp 14578 89
imp 9119 14579
imp 14580 89
imp 14581 13016
all 14582
imp 13121 995
imp 14584 89
imp 14585 89
all 14586
imp 14587 89
imp 1005 3975
imp 3968 14589
imp 14590 89
imp 14588 14591
imp 14592 89
imp 14593 89
imp 943 14594
imp 14595 89
imp 14596 89
imp 13110 14597
imp 14598 89
imp 14599 14590
all 14600
all 14601
spec 1753 794 5570
spec 14602 628 14603
spec 14583 285 14604
spec 14568 127 14605
mp 14554 14606 5570
mp 3268 14607 14175
mp 8846 14608 5570
mp 14515 14536 14609
= 1243 628
imp 14611 89
imp 13466 14612
imp 14613 89
imp 14614 89
all 14615
imp 14616 89
imp 8801 13478
imp 3268 14618
imp 14619 89
imp 14617 14620
imp 14621 89
imp 14622 89
imp 12465 14623
imp 14624 89
imp 14625 89
imp 13454 14626
imp 14627 89
imp 13544 8840
imp 14629 89
imp 14630 89
all 14631
imp 14632 89
imp 14633 9251
imp 14634 89
imp 14635 89
imp 12591 14636
imp 14637 89
imp 14638 89
imp 13532 14639
imp 14640 89
imp 14641 9250
imp 5709 5766
imp 14643 89
imp 14644 89
all 14645
imp 14646 89
imp 14647 9312
imp 14648 89
imp 14649 89
imp 5750 14650
imp 14651 89
imp 14652 89
imp 9119 14653
imp 14654 89
imp 14655 9311
all 14656
spec 14602 621 14603
spec 14657 142 14658
spec 14642 17 14659
mp 14628 14660 5570
mp 3268 14661 14175
mp 8801 14662 5570
mp 13478 14610 14663
intro 14664
intro 14665
mp 14152 14510 14666
intro 14667
mp 14155 14235 14668
intro 14669
mp 14158 14182 14670
intro 14671
intro 14672
mp 2330 5570 5570
intro 14674
intro 14675
mp 14106 5570 14676
intro 14677
dne 14678
mp 2330 14673 14679
intro 14680
mp 12826 5570 5570
intro 14682
intro 14683
mp 14106 5570 14684
intro 14685
dne 14686
mp 12826 14681 14687
intro 14688
mp 14107 14689 5570
mp 14161 5570 14690
intro 14691
gen 14692
mp 14109 5570 14693
intro 14694
dne 14695
intro 14696
mp 14112 5570 5570
intro 14698
intro 14699
mp 14114 5570 14700
intro 14701
dne 14702
mp 14112 14697 14703
intro 14704
mp 14110 5570 5570
intro 14706
intro 14707
mp 14114 5570 14708
intro 14709
dne 14710
mp 14110 14705 14711
intro 14712
mp 14115 5570 5570
intro 14714
intro 14715
mp 14117 5570 14716
intro 14717
dne 14718
mp 14115 14713 14719
intro 14720
mp 1508 5570 5570
intro 14722
intro 14723
mp 14117 5570 14724
intro 14725
dne 14726
mp 1508 14721 14727
intro 14728
mp 14118 5570 5570
intro 14730
intro 14731
mp 14120 5570 14732
intro 14733
dne 14734
mp 14118 14729 14735
intro 14736
mp 12811 5570 5570
intro 14738
intro 14739
mp 14120 5570 14740
intro 14741
dne 14742
mp 12811 14737 14743
intro 14744
mp 14121 14745 5570
intro 14746
mp 2332 5570 14676
intro 14748
dne 14749
mp 2330 14747 14750
intro 14751
mp 2329 5570 5570
intro 14753
intro 14754
mp 2332 5570 14755
intro 14756
dne 14757
mp 2329 14752 14758
intro 14759
mp 2333 14760 5570
mp 14105 5570 14761
intro 14762
gen 14763
mp 2335 5570 14764
intro 14765
dne 14766
intro 14767
mp 2344 5570 5570
intro 14769
intro 14770
mp 2346 5570 14771
intro 14772
dne 14773
mp 2344 14768 14774
intro 14775
mp 2336 5570 5570
intro 14777
intro 14778
mp 2346 5570 14779
intro 14780
dne 14781
mp 2336 14776 14782
intro 14783
mp 2347 5570 5570
intro 14785
intro 14786
mp 2349 5570 14787
intro 14788
dne 14789
mp 2347 14784 14790
intro 14791
mp 2349 5570 14724
intro 14793
dne 14794
mp 1508 14792 14795
intro 14796
mp 2350 5570 5570
intro 14798
intro 14799
mp 2352 5570 14800
intro 14801
dne 14802
mp 2350 14797 14803
intro 14804
mp 2298 5570 5570
intro 14806
intro 14807
mp 2352 5570 14808
intro 14809
dne 14810
mp 2298 14805 14811
intro 14812
mp 2353 14813 5570
intro 14814
intro 14815
intro 14816
intro 14817
intro 14818
gen 14819
gen 14820
gen 14821
gen 14822
gen 14823
gen 14824
gen 14825
mp 2470 14066 14826
intro 14827
imp 378 1096
imp 1096 378
imp 14830 89
imp 14829 14831
imp 606 2242
all 14833
imp 481 1035
imp 397 14835
all 14836
= 59 161
imp 14838 89
all 14839
imp 14840 89
imp 14841 397
imp 397 14841
imp 14843 89
imp 14842 14844
imp 14845 89
imp 14837 14846
all 14847
spec 2268 5 5570
spec 14848 1 14849
spec 2266 17 14850
mp 1502 5570 5570
intro 14852
intro 14853
mp 1504 5570 14854
intro 14855
dne 14856
spec 1501 1 14857
mp 606 14858 5570
mp 1036 14859 5570
subst 606 1 127 14860 5570
mp 2069 5570 14861
intro 14862
dne 14863
intro 14864
intro 14865
gen 14866
mp 14834 14851 14867
mp 14829 5570 5570
intro 14869
intro 14870
mp 14832 14868 14871
intro 14872
dne 14873
mp 378 14874 5570
mp 1096 5570 14875
intro 14876
intro 14877
intro 14878
intro 14879
gen 14880
gen 14881
gen 14882
mp 2277 14828 14883
intro 14884
imp 2207 397
imp 397 2207
imp 14887 89
imp 14886 14888
= 59 14415
imp 14890 89
all 14891
imp 14892 89
imp 14893 525
imp 525 14893
imp 14895 89
imp 14894 14896
imp 14897 89
imp 14837 14898
imp 14841 606
imp 606 14841
imp 14901 89
imp 14900 14902
imp 14903 89
imp 2244 14904
all 14905
spec 2256 5 5570
spec 14906 17 14907
spec 14899 1 14908
mp 2260 14909 5570
mp 14886 5570 5570
intro 14911
intro 14912
mp 14889 14910 14913
intro 14914
dne 14915
subst 1599 69 9393 9396 5570
mp 2207 14916 14917
intro 14918
mp 2261 5570 14919
= 70 127
imp 14921 89
all 14922
imp 14923 89
= 70 163
imp 14925 89
all 14926
imp 14927 89
imp 14924 14928
spec 381 1 5570
spec 380 5 14930
spec 14929 17 14931
mp 397 14932 5570
subst 1599 9393 69 9399 14933
intro 14934
mp 2262 14920 14935
intro 14936
intro 14937
gen 14938
gen 14939
gen 14940
mp 2269 14885 14941
intro 14942
* 17 51
spec 53 17 5570
= 59 163
imp 14946 89
all 14947
imp 14948 89
imp 525 2229
imp 397 14950
all 14951
imp 14952 89
imp 2225 14953
imp 14954 89
imp 14955 89
imp 97 14956
imp 14957 89
= 55 127
imp 14959 89
all 14960
imp 14961 89
imp 606 2229
imp 525 14963
all 14964
imp 14965 89
imp 14962 14966
imp 14967 89
imp 14968 89
imp 2225 14969
imp 14970 89
= 59 1451
imp 14972 89
all 14973
imp 14974 89
* 142 51
= 59 14976
imp 14977 89
all 14978
imp 14979 89
imp 14975 14980
imp 14841 14981
imp 14971 14982
= 55 142
imp 14984 89
all 14985
imp 14986 89
imp 481 2229
imp 606 14988
all 14989
imp 14990 89
imp 14987 14991
imp 14992 89
imp 14993 89
imp 14962 14994
imp 14995 89
= 59 14944
imp 14997 89
all 14998
imp 14999 89
imp 2202 15000
imp 2207 15001
imp 14996 15002
all 15003
imp 2183 606
imp 481 15005
all 15006
imp 15007 89
imp 2175 15008
imp 15009 89
imp 15010 89
imp 2179 15011
imp 15012 89
imp 2197 2207
imp 2202 15014
imp 15013 15015
all 15016
all 15017
spec 2214 1 5570
spec 2213 5 15019
spec 15018 51 15020
spec 15004 17 15021
spec 14983 1 15022
spec 2240 1 5570
spec 2239 5 15024
mp 2244 15025 5570
mp 14958 15023 15026
= 1405 70
spec 14947 17 5570
spec 9394 1 9395
subst 10024 70 1405 15030 10021
mp 15028 15029 15031
intro 15032
mp 14949 15027 15033
mp 2248 15034 5570
subst 1599 14944 17 14945 15035
intro 15036
mp 2249 5570 15037
= 70 142
imp 15039 89
all 15040
imp 15041 89
= 70 1461
imp 15043 89
all 15044
imp 15045 89
imp 15042 15046
spec 380 17 14930
spec 15047 5 15048
mp 525 15049 5570
intro 15050
mp 2250 15038 15051
intro 15052
intro 15053
gen 15054
gen 15055
gen 15056
mp 2257 14943 15057
intro 15058
spec 97 5 5570
mp 2225 5570 15060
mp 97 5570 9880
spec 2217 1 5570
spec 2216 51 15063
spec 14833 1 5570
mp 525 15065 5570
mp 397 15066 5570
mp 1035 15064 15067
intro 15068
intro 15069
gen 15070
mp 2232 15062 15071
intro 15072
mp 2235 15061 15073
intro 15074
intro 15075
gen 15076
gen 15077
mp 2241 15059 15078
intro 15079
spec 92 5 5570
subst 1096 5 1 5570 15081
intro 15082
gen 15083
gen 15084
mp 2218 15080 15085
intro 15086
= 59 11418
imp 15088 89
all 15089
imp 15090 89
= 59 901
imp 15092 89
all 15093
imp 15094 89
* 142 628
= 59 15096
imp 15097 89
all 15098
imp 15099 89
* 142 621
= 59 15101
imp 15102 89
all 15103
imp 15104 89
imp 15105 397
imp 15100 15106
all 15107
imp 15108 89
imp 15095 15109
imp 15110 89
imp 15111 89
imp 15091 15112
imp 15113 89
imp 15114 89
all 15115
* 285 794
= 59 15117
imp 15118 89
all 15119
imp 15120 89
imp 15121 1964
all 15122
imp 15123 89
imp 397 15124
imp 15125 89
imp 15126 89
imp 15100 15127
imp 15128 89
imp 15129 89
all 15130
imp 15131 89
spec 2166 10254 5570
spec 15132 14394 15133
= 70 14415
imp 15135 89
all 15136
imp 15137 89
= 370 901
imp 15139 89
all 15140
imp 15141 89
= 370 11418
imp 15143 89
all 15144
imp 15145 89
mp 15111 5570 5570
intro 15147
intro 15148
mp 15113 5570 15149
intro 15150
dne 15151
mp 15108 5570 5570
intro 15153
intro 15154
mp 15110 15152 15155
intro 15156
dne 15157
spec 15107 17 15158
= 2193 2193
spec 15144 285 5570
refl 2193
law 15162
mp 15160 15161 15163
intro 15164
mp 15146 15159 15165
= 2198 2198
spec 15140 142 5570
refl 2198
law 15169
mp 15167 15168 15170
intro 15171
mp 15142 15166 15172
= 370 11413
imp 15174 89
all 15175
imp 15176 89
= 70 11413
imp 15178 89
all 15179
imp 15180 89
imp 1096 1010
imp 2069 15182
imp 1599 1555
imp 1421 15184
all 15185
spec 1603 17 5570
spec 15186 5 15187
spec 15183 14415 15188
= 370 15101
imp 15190 89
all 15191
imp 15192 89
= 370 15096
imp 15194 89
all 15195
imp 15196 89
* 285 628
= 59 15198
imp 15199 89
all 15200
imp 15201 89
imp 15202 525
imp 15121 15203
= 70 15101
imp 15205 89
all 15206
imp 15207 89
all 15204
imp 15209 89
imp 15208 15210
= 70 15096
imp 15212 89
all 15213
imp 15214 89
imp 15211 89
imp 15216 89
imp 15215 15217
mp 15216 5570 5570
intro 15219
intro 15220
mp 15218 5570 15221
intro 15222
dne 15223
mp 15209 5570 5570
intro 15225
intro 15226
mp 15211 15224 15227
intro 15228
dne 15229
spec 15204 17 15230
mp 15197 15231 5570
mp 15193 15232 5570
mp 374 15189 15233
= 59 11423
imp 15235 89
all 15236
imp 15237 89
= 10232 2012
imp 15239 89
all 15240
imp 15241 89
imp 1599 15242
= 11485 6562
imp 15244 89
all 15245
imp 15246 89
imp 1599 15247
all 15248
spec 2170 127 5570
spec 15249 1 15250
spec 15243 142 15251
imp 2561 2183
imp 2285 15253
= 1417 621
imp 15255 89
all 15256
imp 15257 89
all 15254
imp 15259 89
imp 15258 15260
= 1417 628
imp 15262 89
all 15263
imp 15264 89
imp 15261 89
imp 15266 89
imp 15265 15267
mp 15266 5570 5570
intro 15269
intro 15270
mp 15268 5570 15271
intro 15272
dne 15273
mp 15259 5570 5570
intro 15275
intro 15276
mp 15261 15274 15277
intro 15278
dne 15279
spec 15254 1 15280
= 11443 15096
imp 15282 89
all 15283
imp 15284 89
imp 15242 1599
imp 1311 15286
imp 15247 1599
imp 1551 15288
all 15289
spec 1706 127 5570
spec 15290 1 15291
spec 15287 621 15292
mp 1092 15293 5570
subst 12139 370 5 5570 12229
mp 15215 5570 5570
intro 15296
intro 15297
mp 15218 5570 15298
intro 15299
dne 15300
subst 15121 5 370 15295 15301
mp 15285 15294 15302
mp 2561 15281 15303
= 11443 15101
imp 15305 89
all 15306
imp 15307 89
spec 15287 285 15292
mp 1092 15309 5570
mp 15208 5570 5570
intro 15311
intro 15312
mp 15211 15224 15313
intro 15314
dne 15315
subst 15202 5 370 15295 15316
mp 15308 15310 15317
mp 2183 15304 15318
mp 481 15252 15319
subst 15238 370 5 5570 15320
mp 15181 15234 15321
mp 15177 5570 15322
intro 15323
gen 15324
mp 1095 15173 15325
intro 15326
dne 15327
mp 15138 5570 15328
intro 15329
gen 15330
mp 15116 15134 15331
intro 15332
dne 15333
mp 2207 5570 15334
intro 15335
= 1 2203
= 1243 0
subst 15338 0 5 8876 12574
refl 9393
law 15340
subst 15337 9393 0 15339 15341
spec 102 1 5570
subst 1599 0 9393 15342 15343
mp 2207 5570 15344
intro 15345
mp 2471 15336 15346
intro 15347
dne 15348
intro 15349
intro 15350
intro 15351
gen 15352
gen 15353
gen 15354
gen 15355
gen 15356
mp 2215 15087 15357
intro 15358
* 1451 1
= 15360 161
imp 15361 89
all 15362
imp 15363 89
spec 15362 1 5570
* 1451 5
= 15366 1
* 142 163
= 15368 1006
refl 11441
law 15370
subst 15369 70 5 5570 15371
= 1 15368
= 15368 1
subst 15369 70 1405 15030 15371
subst 15374 14442 14413 14480 15375
subst 15373 11441 14413 15376 15371
* 14415 5
= 15378 1
* 17 1243
* 127 10254
= 15381 1
* 1405 127
* 14394 1
* 5 370
= 15384 15385
spec 85 17 14423
spec 15386 127 15387
* 70 127
* 163 142
= 15390 5871
refl 15389
law 15392
subst 15391 70 1405 15030 15393
= 1 15390
spec 11446 1 11447
spec 10261 127 15396
subst 15395 15389 15380 15397 15393
subst 15382 15389 15383 15394 15398
subst 15382 15383 14413 15388 15399
* 127 1461
= 15401 370
refl 11429
law 15403
subst 15402 370 1243 14465 15404
* 14415 1
* 127 1006
= 15406 15407
spec 11446 127 11447
spec 15408 1 15409
subst 15379 11429 15380 15405 15410
subst 15379 15380 14413 15400 15411
= 15366 64
refl 1698
law 15414
subst 15413 462 2203 14452 15415
subst 15367 11428 14413 15412 15416
subst 15367 14413 11441 15377 15417
subst 15367 11441 163 15372 15418
mp 1699 15365 15419
intro 15420
mp 15364 5570 15421
intro 15422
gen 15423
mp 1598 5570 15424
intro 15425
dne 15426
intro 15427
gen 15428
gen 15429
gen 15430
mp 2171 15359 15431
intro 15432
= 25 17
imp 15434 89
all 15435
imp 15436 89
= 128 127
imp 15438 89
all 15439
imp 15440 89
imp 481 1964
all 15442
imp 15443 89
imp 397 15444
imp 15445 89
imp 15446 89
imp 606 15447
imp 15448 89
imp 15449 89
all 15450
imp 15451 89
imp 15441 15452
= 25 142
imp 15454 89
all 15455
imp 15456 89
imp 15457 2161
all 15458
spec 2164 5 5570
spec 15459 5 15460
spec 15453 1 15461
spec 107 5 5570
mp 15437 15462 15463
gen 15464
gen 15465
mp 2167 15433 15466
intro 15467
= 25 412
imp 15469 89
all 15470
imp 15471 89
imp 15472 2161
all 15473
all 15474
imp 2164 15475
all 15476
= 25 0
imp 15478 89
all 15479
imp 15480 89
imp 15481 2161
all 15482
all 15483
ind 2164
imp 525 1918
all 15486
imp 15487 89
imp 92 15488
imp 15489 89
imp 15490 89
imp 397 15491
imp 15492 89
spec 2159 1 5570
= 70 17
imp 15495 89
all 15496
imp 15497 89
imp 525 525
imp 397 15499
all 15500
imp 15501 89
imp 15498 15502
imp 15503 89
imp 15504 89
imp 1599 15505
imp 15506 89
spec 1916 5 5570
mp 15481 15508 5570
subst 1037 5 0 15509 8875
spec 1926 1 5570
subst 15507 0 5 15510 15511
mp 15493 15494 15512
intro 15513
intro 15514
gen 15515
gen 15516
mp 15484 15485 15517
imp 942 3183
= 1929 17
imp 15520 89
all 15521
imp 15522 89
imp 15523 89
imp 532 15524
imp 15525 89
imp 602 15526
imp 15527 89
imp 15519 15528
imp 15529 89
imp 15530 89
all 15531
spec 1962 1 5570
spec 1961 5 15533
imp 2152 89
all 15535
imp 15536 89
imp 2095 89
all 15538
= 25 285
imp 15540 89
all 15541
imp 15542 89
imp 15543 2161
= 25 621
imp 15545 89
all 15546
imp 15547 89
imp 15548 2161
all 15549
spec 15550 1 5570
spec 15544 17 15551
= 7 322
imp 15553 89
all 15554
imp 15555 89
spec 247 1 5570
spec 246 127 15557
= 128 322
imp 15559 89
all 15560
imp 15561 89
imp 739 201
imp 2132 15563
= 769 17
imp 15565 89
all 15566
imp 15567 89
= 769 5
imp 15569 89
all 15570
imp 15571 89
imp 123 15572
imp 15568 15573
all 15574
spec 140 208 5570
spec 15575 17 15576
spec 15564 412 15577
mp 15527 5570 5570
intro 15579
intro 15580
mp 15529 5570 15581
intro 15582
dne 15583
= 0 17
imp 15585 89
= 2 127
imp 15587 89
all 15588
imp 15589 89
spec 9996 17 9997
spec 112 17 5570
mp 15590 15591 15592
subst 206 0 17 5570 10002
mp 942 5570 15594
intro 15595
mp 15586 15593 15596
mp 602 15584 15597
mp 532 5570 5570
intro 15599
intro 15600
mp 15525 15598 15601
intro 15602
dne 15603
mp 532 15578 15604
mp 15562 15605 5570
mp 15556 15558 15606
mp 477 15552 15607
imp 2183 2079
all 15609
imp 15610 89
imp 606 15611
imp 15612 89
imp 15613 89
imp 481 15614
imp 15615 89
imp 15616 89
all 15617
imp 15618 89
spec 15617 1 5570
= 17 127
imp 1268 15621
+ 1417 127
= 15623 142
imp 15624 89
all 15625
imp 15626 89
imp 15627 89
imp 1450 15628
imp 15629 89
imp 2905 15630
imp 15631 89
imp 15622 15632
imp 15633 89
imp 2183 397
imp 606 15635
all 15636
imp 15637 89
imp 481 15638
imp 15639 89
imp 15640 89
imp 525 15641
imp 15642 89
imp 15643 15616
imp 15634 15644
= 5 142
imp 1507 15646
+ 1841 17
= 15648 285
imp 15649 89
all 15650
imp 15651 89
imp 15652 89
imp 787 15653
imp 15654 89
imp 3744 15655
imp 15656 89
imp 15647 15657
imp 15658 89
imp 2561 397
imp 525 15660
all 15661
imp 15662 89
imp 2183 15663
imp 15664 89
imp 15665 89
imp 397 15666
imp 15667 89
imp 2561 15635
all 15669
imp 15670 89
imp 481 15671
imp 15672 89
imp 15673 89
imp 2183 15674
imp 15675 89
imp 15668 15676
imp 15659 15677
all 15678
imp 2779 2127
+ 2337 17
= 15681 127
imp 15682 89
all 15683
imp 15684 89
imp 15685 89
imp 947 15686
imp 15687 89
imp 4024 15688
imp 15689 89
imp 15680 15690
imp 15691 89
imp 2285 397
imp 525 15693
all 15694
imp 15695 89
imp 2561 15696
imp 15697 89
imp 15698 89
imp 397 15699
imp 15700 89
imp 2285 1973
all 15702
imp 15703 89
imp 525 15704
imp 15705 89
imp 15706 89
imp 2561 15707
imp 15708 89
imp 15701 15709
imp 15692 15710
all 15711
all 15712
spec 2157 127 5570
spec 15713 17 15714
spec 15679 5 15715
spec 15645 1 15716
mp 2144 15717 5570
mp 2095 15718 5570
mp 2152 15620 15719
intro 15720
mp 15619 5570 15721
intro 15722
gen 15723
mp 15539 15608 15724
intro 15725
dne 15726
mp 15537 5570 15727
intro 15728
gen 15729
mp 15532 15534 15730
intro 15731
dne 15732
mp 2161 5570 15733
intro 15734
subst 15507 0 5 8876 15511
mp 15493 15494 15736
intro 15737
mp 2161 5570 15738
intro 15739
mp 2471 15735 15740
intro 15741
dne 15742
intro 15743
gen 15744
gen 15745
intro 15746
gen 15747
mp 15477 15518 15748
mp 2165 15468 15749
intro 15750
imp 481 15635
all 15752
imp 15753 89
imp 481 15754
imp 15755 89
imp 15756 89
imp 606 15757
imp 15758 89
imp 15759 15616
imp 2183 1964
all 15761
imp 15762 89
imp 397 15763
imp 15764 89
imp 15765 89
imp 481 15766
imp 15767 89
imp 525 15635
all 15769
imp 15770 89
imp 481 15771
imp 15772 89
imp 15773 89
imp 397 15774
imp 15775 89
imp 15768 15776
all 15777
spec 1984 17 5570
spec 15778 127 15779
spec 15760 1 15780
+ 142 1417
= 2022 15782
imp 15783 89
all 15784
imp 15785 89
imp 15786 89
all 15787
imp 15788 89
+ 142 6562
+ 285 1841
= 15790 15791
imp 15792 89
all 15793
imp 15794 89
imp 15795 89
all 15796
imp 15797 89
imp 15643 15759
imp 15798 15799
+ 285 11488
+ 127 2337
= 15801 15802
imp 15803 89
all 15804
imp 15805 89
imp 15806 89
all 15807
imp 15808 89
imp 481 15660
all 15810
imp 15811 89
imp 2183 15812
imp 15813 89
imp 15814 89
imp 606 15815
imp 15816 89
imp 15817 15668
imp 15809 15818
all 15819
+ 142 10298
+ 127 8739
= 15821 15822
imp 15823 89
all 15824
imp 15825 89
imp 15826 89
all 15827
imp 15828 89
imp 606 15693
all 15830
imp 15831 89
imp 2561 15832
imp 15833 89
imp 15834 89
imp 525 15835
imp 15836 89
imp 15837 15701
imp 15829 15838
all 15839
all 15840
spec 2100 127 5570
spec 15841 5 15842
spec 15820 17 15843
spec 15800 1 15844
imp 1268 1260
+ 1417 5
= 15847 142
imp 15848 89
all 15849
imp 15850 89
imp 15851 89
imp 1460 15852
imp 15853 89
imp 2905 15854
imp 15855 89
imp 15846 15856
imp 15857 89
+ 17 6562
= 15859 15791
imp 15860 89
all 15861
imp 15862 89
imp 15863 89
all 15864
imp 15865 89
imp 15858 15866
imp 940 1499
= 1947 285
imp 15869 89
all 15870
imp 15871 89
imp 15872 89
imp 349 15873
imp 15874 89
imp 332 15875
imp 15876 89
imp 15868 15877
imp 15878 89
+ 621 370
= 2000 15880
imp 15881 89
all 15882
imp 15883 89
imp 15884 89
all 15885
imp 15886 89
imp 15879 15887
all 15888
spec 2125 17 5570
spec 15889 127 15890
spec 15867 5 15891
mp 2144 15892 5570
mp 15789 15845 15893
mp 2095 15894 5570
mp 2087 15781 15895
intro 15896
intro 15897
gen 15898
gen 15899
gen 15900
gen 15901
mp 2158 15751 15902
intro 15903
imp 1492 89
all 15905
imp 1587 89
all 15907
imp 15908 89
spec 1171 17 5570
spec 15909 5 15910
+ 285 1006
= 2044 15912
imp 15913 89
all 15914
imp 15915 89
imp 15916 89
all 15917
imp 15918 89
spec 15917 1 5570
+ 5 70
+ 127 10016
= 15921 15922
spec 2117 0 5570
= 2000 1
+ 163 17
= 15926 1
* 127 0
+ 142 15928
= 1 15929
= 15929 1
+ 127 0
add0 127
law 15933
= 15929 143
refl 15922
law 15936
subst 15935 10016 0 10018 15937
subst 15931 15932 127 15934 15938
subst 15930 15922 127 15939 15937
= 5 127
imp 942 15941
+ 370 17
= 15943 142
imp 15944 89
all 15945
imp 15946 89
imp 15947 89
imp 844 15948
imp 15949 89
imp 602 15950
imp 15951 89
imp 15942 15952
imp 15953 89
= 162 285
imp 15955 89
imp 1460 15956
imp 15957 89
imp 15958 89
all 15959
imp 15960 89
imp 473 15961
imp 15962 89
imp 1050 15963
imp 15964 89
imp 1049 1499
+ 1006 5
= 15967 285
imp 15968 89
all 15969
imp 15970 89
imp 15971 89
imp 1145 15972
imp 15973 89
imp 473 15974
imp 15975 89
imp 15966 15976
imp 15977 89
imp 15978 1482
imp 15965 15979
+ 10219 1
= 15981 621
imp 15982 89
imp 2909 15983
imp 15984 89
imp 15985 89
all 15986
imp 15987 89
imp 2905 15988
imp 15989 89
imp 1859 15990
imp 15991 89
imp 1268 9546
= 15847 621
imp 15994 89
all 15995
imp 15996 89
imp 15997 89
imp 1460 15998
imp 15999 89
imp 2905 16000
imp 16001 89
imp 15993 16002
imp 16003 89
imp 16004 1463
imp 15992 16005
all 16006
= 1146 628
imp 16008 89
imp 1145 16009
imp 16010 89
imp 16011 89
all 16012
imp 16013 89
imp 602 16014
imp 16015 89
imp 943 16016
imp 16017 89
imp 942 2562
= 1929 628
imp 16020 89
all 16021
imp 16022 89
imp 16023 89
imp 532 16024
imp 16025 89
imp 602 16026
imp 16027 89
imp 16019 16028
imp 16029 89
= 1128 621
imp 16030 16031
imp 16018 16032
all 16033
all 16034
spec 2113 127 5570
spec 16035 17 16036
spec 16007 1 16037
spec 15980 5 16038
mp 1492 16039 5570
mp 15954 16040 5570
subst 15927 127 15922 15940 16041
+ 1405 5
= 1 15926
= 15926 42
refl 1947
law 16046
subst 16045 70 1405 15030 16047
subst 16044 1947 16043 16048 16047
+ 5 1405
= 25 42
spec 15 5 5570
spec 16051 1405 16052
= 2000 25
refl 15921
law 16055
subst 16054 70 1405 15030 16056
subst 15925 16050 16043 16053 16057
subst 15925 16043 1947 16049 16058
subst 15925 1947 15922 16042 16059
mp 15923 15924 16060
intro 16061
mp 2119 15920 16062
intro 16063
mp 15919 5570 16064
intro 16065
gen 16066
mp 15906 15911 16067
intro 16068
dne 16069
intro 16070
gen 16071
gen 16072
gen 16073
mp 2126 15904 16074
intro 16075
= 6687 285
imp 16077 89
imp 1460 16078
imp 16079 89
imp 16080 89
all 16081
imp 16082 89
imp 473 16083
imp 16084 89
imp 1373 16085
imp 16086 89
imp 15978 1150
imp 16087 16088
imp 473 16089
imp 16004 1466
imp 15992 16091
imp 2905 16092
all 16093
imp 16031 89
imp 532 16095
imp 16096 89
imp 16030 16097
imp 16018 16098
imp 602 16099
all 16100
all 16101
spec 2107 127 5570
spec 16102 17 16103
spec 16094 5 16104
spec 16090 1 16105
mp 602 16106 15597
mp 1157 16107 5570
mp 1940 16108 5570
mp 1129 5570 5570
intro 16110
intro 16111
mp 1131 16109 16112
intro 16113
dne 16114
mp 1129 5570 16115
intro 16116
= 554 1
mp 1928 5570 5570
intro 16119
intro 16120
mp 1939 5570 16121
intro 16122
dne 16123
mp 942 16124 5570
spec 3 1 5570
= 554 13
spec 49 5 5570
= 462 1405
subst 16129 17 0 5570 9398
subst 8896 9940 0 16128 16130
refl 1128
law 16132
subst 16127 69 0 16131 16133
subst 16118 2 1 16126 16134
subst 16118 1 127 16125 16135
mp 1129 5570 16136
intro 16137
mp 1005 16117 16138
intro 16139
dne 16140
intro 16141
intro 16142
gen 16143
gen 16144
gen 16145
gen 16146
mp 2114 16076 16147
intro 16148
mp 1154 5570 5570
intro 16150
intro 16151
mp 1156 5570 16152
intro 16153
dne 16154
mp 602 16155 5570
= 554 142
imp 16157 89
imp 2132 16158
imp 16159 89
= 2133 285
imp 16161 89
all 16162
imp 16163 89
imp 16164 89
imp 2132 16165
imp 16166 89
imp 1450 16162
imp 16168 89
= 2910 621
imp 16170 89
imp 2909 16171
imp 16172 89
imp 2127 89
imp 3387 16174
+ 1451 5
= 16176 285
imp 16177 89
imp 620 16178
imp 16179 89
= 769 621
imp 16181 89
all 16182
imp 16183 89
+ 2393 17
= 16185 621
imp 16186 89
imp 16184 16187
imp 16188 89
+ 2012 1
= 16190 621
imp 16191 89
imp 2909 16192
imp 16193 89
imp 5825 1469
imp 16195 89
imp 16194 16196
imp 16189 16197
= 323 628
imp 16199 89
all 16200
imp 16201 89
+ 2434 127
= 16203 628
imp 16204 89
imp 16202 16205
imp 16206 89
= 6563 628
imp 16208 89
imp 3748 16209
imp 16210 89
= 285 5
imp 3387 89
imp 16212 16213
imp 16214 89
imp 16211 16215
imp 16207 16216
all 16217
= 769 794
imp 16219 89
all 16220
imp 16221 89
+ 4029 17
= 16223 794
imp 16224 89
imp 16222 16225
imp 16226 89
= 11659 794
imp 16228 89
imp 4028 16229
imp 16230 89
= 621 5
imp 16232 1469
imp 16233 89
imp 16231 16234
imp 16227 16235
all 16236
all 16237
= 769 827
imp 16239 89
all 16240
imp 16241 89
* 794 127
+ 16243 17
= 16244 827
imp 16245 89
imp 16242 16246
imp 16247 89
+ 10298 1
= 16249 827
imp 16250 89
imp 2788 16251
imp 16252 89
imp 16253 1471
imp 16248 16254
all 16255
all 16256
all 16257
= 1452 1374
imp 16259 89
imp 1450 16260
imp 16261 89
= 1462 1374
imp 16263 89
imp 1460 16264
imp 16265 89
imp 16266 1471
imp 16262 16267
all 16268
all 16269
all 16270
all 16271
spec 1478 285 5570
spec 16272 142 16273
spec 16258 127 16274
spec 16238 5 16275
spec 16218 1 16276
spec 16198 17 16277
mp 16180 16278 5570
mp 16169 16279 5570
mp 2127 5570 5570
intro 16281
intro 16282
mp 16175 16280 16283
intro 16284
dne 16285
subst 16173 5 17 16286 5570
intro 16287
mp 1450 5570 5570
mp 16161 16289 5570
intro 16290
mp 16169 16288 16291
mp 1456 5570 16292
intro 16293
gen 16294
mp 16163 5570 16295
intro 16296
dne 16297
intro 16298
mp 16164 5570 5570
intro 16300
intro 16301
mp 16166 5570 16302
intro 16303
dne 16304
mp 16164 16299 16305
intro 16306
mp 2132 5570 5570
intro 16308
intro 16309
mp 16166 5570 16310
intro 16311
dne 16312
mp 2132 16307 16313
intro 16314
imp 1049 15646
imp 473 16167
imp 16317 89
imp 16316 16318
mp 16317 5570 5570
intro 16320
intro 16321
mp 16319 5570 16322
intro 16323
dne 16324
mp 473 16325 5570
mp 16167 16315 16326
intro 16327
mp 1147 5570 5570
intro 16329
intro 16330
mp 1149 5570 16331
intro 16332
dne 16333
mp 1147 16328 16334
intro 16335
mp 1145 5570 5570
intro 16337
intro 16338
mp 1149 5570 16339
intro 16340
dne 16341
mp 1145 16336 16342
intro 16343
mp 1150 16344 5570
mp 16160 5570 16345
intro 16346
gen 16347
mp 1152 16156 16348
intro 16349
dne 16350
intro 16351
intro 16352
intro 16353
gen 16354
gen 16355
gen 16356
gen 16357
mp 2108 16149 16358
intro 16359
+ 127 69
+ 0 70
= 16361 16362
imp 16363 89
all 16364
imp 16365 89
imp 16366 89
all 16367
imp 16368 89
spec 2010 1 5570
spec 2009 5 16370
+ 142 69
= 16372 16362
imp 16373 89
all 16374
imp 16375 89
imp 16376 89
all 16377
imp 16378 89
+ 142 70
= 16361 16380
imp 16381 89
all 16382
imp 16383 89
imp 16384 89
all 16385
imp 16386 89
+ 142 163
+ 285 370
= 16388 16389
imp 16390 89
all 16391
imp 16392 89
imp 16393 89
all 16394
imp 16395 89
+ 285 163
+ 17 370
= 16397 16398
imp 16399 89
all 16400
imp 16401 89
imp 16402 89
all 16403
imp 16404 89
= 16388 16398
imp 16406 89
all 16407
imp 16408 89
imp 16409 89
all 16410
imp 16411 89
imp 16405 16412
imp 16396 16413
+ 285 1461
= 16415 2054
imp 16416 89
all 16417
imp 16418 89
imp 16419 89
all 16420
imp 16421 89
= 16415 2045
imp 16423 89
all 16424
imp 16425 89
imp 16426 89
all 16427
imp 16428 89
imp 2052 16429
imp 16422 16430
all 16431
spec 2042 1 5570
spec 2041 5 16433
spec 16432 17 16434
spec 16414 0 16435
+ 127 70
= 16372 16437
imp 16438 89
all 16439
imp 16440 89
imp 16441 89
all 16442
imp 16443 89
= 2000 16389
imp 16445 89
all 16446
imp 16447 89
imp 16448 89
all 16449
imp 16450 89
imp 16405 16451
spec 2064 1 5570
spec 2063 17 16453
spec 16452 5 16454
= 70 285
imp 16456 89
all 16457
imp 16458 89
+ 285 6562
+ 17 1841
= 16460 16461
imp 16462 89
all 16463
imp 16464 89
imp 16465 89
all 16466
imp 16467 89
imp 16468 16405
imp 16459 16469
imp 12624 89
all 16471
imp 16472 89
+ 127 11488
+ 17 2337
= 16474 16475
imp 16476 89
all 16477
imp 16478 89
imp 16479 89
all 16480
imp 16481 89
imp 16482 2052
imp 16473 16483
all 16484
spec 2074 1 5570
spec 2073 127 16486
spec 16485 17 16487
spec 16470 5 16488
mp 2084 5570 5570
intro 16490
intro 16491
mp 2086 5570 16492
intro 16493
dne 16494
mp 606 5570 5570
intro 16496
intro 16497
mp 2083 16495 16498
intro 16499
dne 16500
mp 606 16489 16501
mp 2021 16502 5570
mp 16444 16455 16503
mp 16387 16436 16504
spec 2077 1 5570
spec 2076 17 16506
mp 525 5570 5570
intro 16508
intro 16509
mp 2086 5570 16510
intro 16511
dne 16512
mp 525 16507 16513
mp 16379 16505 16514
mp 16369 16371 16515
mp 397 5570 16516
mp 606 5570 16501
imp 2183 525
imp 481 16519
all 16520
imp 16521 89
imp 16459 16522
imp 16523 89
imp 16524 89
imp 15042 16525
mp 16524 5570 5570
intro 16527
intro 16528
mp 16526 5570 16529
intro 16530
dne 16531
mp 16521 5570 5570
intro 16533
intro 16534
mp 16523 16532 16535
intro 16536
dne 16537
spec 16520 1 16538
+ 285 69
= 16540 16362
imp 16541 89
all 16542
imp 16543 89
imp 16544 89
all 16545
imp 16546 89
spec 2009 127 16370
= 16540 16380
imp 16549 89
all 16550
imp 16551 89
imp 16552 89
all 16553
imp 16554 89
+ 621 163
= 16556 16389
imp 16557 89
all 16558
imp 16559 89
imp 16560 89
all 16561
imp 16562 89
= 16556 16398
imp 16564 89
all 16565
imp 16566 89
imp 16567 89
all 16568
imp 16569 89
imp 16405 16570
imp 16563 16571
+ 628 1461
= 16573 2054
imp 16574 89
all 16575
imp 16576 89
imp 16577 89
all 16578
imp 16579 89
= 16573 2045
imp 16581 89
all 16582
imp 16583 89
imp 16584 89
all 16585
imp 16586 89
imp 2052 16587
imp 16580 16588
all 16589
spec 2041 127 16433
spec 16590 17 16591
spec 16572 0 16592
+ 285 70
= 16372 16594
imp 16595 89
all 16596
imp 16597 89
imp 16598 89
all 16599
imp 16600 89
spec 16452 127 16454
= 70 621
imp 16603 89
all 16604
imp 16605 89
= 15801 16475
imp 16607 89
all 16608
imp 16609 89
imp 16610 89
all 16611
imp 16612 89
imp 16613 16405
imp 16606 16614
= 370 628
imp 16616 89
all 16617
imp 16618 89
+ 127 10298
+ 17 8739
= 16620 16621
imp 16622 89
all 16623
imp 16624 89
imp 16625 89
all 16626
imp 16627 89
imp 16628 2052
imp 16619 16629
all 16630
spec 2073 142 16486
spec 16631 17 16632
spec 16615 127 16633
mp 481 16634 5570
+ 142 1841
= 16460 16636
imp 16637 89
all 16638
imp 16639 89
imp 16640 89
all 16641
imp 16642 89
+ 621 11488
= 16644 16475
imp 16645 89
all 16646
imp 16647 89
imp 16648 89
all 16649
imp 16650 89
+ 17 11488
+ 621 2337
= 16652 16653
imp 16654 89
all 16655
imp 16656 89
imp 16657 89
all 16658
imp 16659 89
imp 16651 16660
+ 17 10298
= 16662 15822
imp 16663 89
all 16664
imp 16665 89
imp 16666 89
all 16667
imp 16668 89
imp 16628 16669
all 16670
spec 2064 142 5570
spec 16671 127 16672
spec 16661 17 16673
mp 16643 16674 5570
mp 15798 16635 16675
mp 16601 16602 16676
mp 16555 16593 16677
mp 525 16507 5570
mp 16379 16678 16679
mp 16547 16548 16680
mp 606 16539 16681
mp 481 16682 5570
intro 16683
intro 16684
gen 16685
mp 2089 16518 16686
intro 16687
mp 2092 16517 16688
intro 16689
intro 16690
intro 16691
gen 16692
gen 16693
gen 16694
gen 16695
mp 2101 16360 16696
intro 16697
+ 0 1006
= 2044 16699
imp 16700 89
all 16701
imp 16702 89
imp 16703 89
all 16704
imp 16705 89
+ 17 15928
= 16707 2001
imp 16708 89
all 16709
imp 16710 89
spec 16704 0 5570
+ 5 10016
= 16713 16362
spec 16709 1 5570
= 16707 1
+ 0 163
= 1 16717
= 16717 1
+ 0 1405
spec 3 1405 5570
= 16717 2
refl 16362
law 16723
subst 16722 70 1405 15030 16724
subst 16719 16720 1405 16721 16725
subst 16718 16362 1405 16726 16724
subst 10009 1405 16362 16727 15030
subst 1468 70 16362 16728 10025
+ 5 0
add0 5
law 16731
= 16707 25
refl 16713
law 16734
subst 16733 10016 0 10018 16735
subst 16716 16730 5 16732 16736
subst 16716 5 16362 16729 16737
mp 16714 16715 16738
intro 16739
mp 16711 16712 16740
intro 16741
mp 16706 5570 16742
intro 16743
gen 16744
mp 1598 5570 16745
intro 16746
dne 16747
intro 16748
gen 16749
gen 16750
mp 2078 16698 16751
intro 16752
+ 127 1841
= 15790 16754
imp 16755 89
all 16756
imp 16757 89
imp 16758 89
all 16759
imp 16760 89
+ 142 2337
= 15801 16762
imp 16763 89
all 16764
imp 16765 89
imp 16766 89
all 16767
imp 16768 89
+ 621 10298
+ 285 8739
= 16770 16771
imp 16772 89
all 16773
imp 16774 89
imp 16775 89
all 16776
imp 16777 89
* 628 462
+ 285 16779
= 16780 16762
imp 16781 89
all 16782
imp 16783 89
spec 16776 69 5570
* 621 69
+ 142 16786
+ 127 11486
= 16787 16788
spec 16782 70 5570
= 16780 1
* 11477 5
+ 142 16792
* 628 127
* 16794 17
+ 285 16795
= 16796 1
+ 285 11477
= 16798 1
= 15790 1
+ 127 11485
* 16794 5
+ 142 16802
= 16803 1
* 1 11470
+ 16805 127
* 628 163
+ 142 16807
= 1 16808
= 16808 1
+ 127 16805
+ 1 142
= 143 16812
spec 15 127 5570
spec 16813 16805 16814
= 16808 143
= 16807 1
* 621 1405
* 628 14394
= 16819 1
* 1 11477
* 5 16794
= 16822 59
* 1 628
= 2337 16824
spec 66 621 5570
spec 16825 17 16826
refl 16821
law 16828
subst 16823 11477 11470 16827 16829
* 11462 17
* 862 1
* 5 2337
= 16832 16833
spec 85 621 14423
spec 16834 17 16835
* 1841 17
* 11488 127
= 16838 1243
spec 16825 1 16826
refl 16837
law 16841
subst 16839 1841 11462 16840 16842
= 1 16838
* 10298 1
* 794 59
= 16845 16846
all 16847
spec 86 621 5570
spec 16848 1 16849
spec 11491 17 16850
subst 16844 16837 16818 16851 16842
subst 16820 16837 16831 16843 16852
subst 16820 16831 16821 16836 16853
subst 16820 16821 16805 16830 16854
= 16807 2337
refl 11486
law 16857
subst 16856 70 1405 15030 16858
subst 16817 16818 16805 16855 16859
refl 16788
law 16861
subst 16816 11486 16805 16860 16862
subst 16810 16811 16806 16815 16863
subst 16809 16788 16806 16864 16862
= 16803 143
= 16802 1
* 127 628
* 16868 5
= 16869 1
* 17 11462
* 127 862
= 16872 1
* 1405 621
spec 15386 621 15387
* 70 621
* 163 628
= 16877 16824
refl 16876
law 16879
subst 16878 70 1405 15030 16880
= 1 16877
spec 10261 621 15396
subst 16882 16876 16871 16883 16880
subst 16873 16876 16874 16881 16884
subst 16873 16874 16805 16875 16885
* 127 11488
= 16887 370
refl 11472
law 16889
subst 16888 1841 11462 16840 16890
* 16868 1
* 127 2337
= 16892 16893
spec 11446 621 11447
spec 16894 1 16895
subst 16870 11472 16871 16891 16896
subst 16870 16871 16805 16886 16897
= 16802 64
refl 11485
law 16900
subst 16899 11477 11470 16827 16901
subst 16867 11471 16805 16898 16902
refl 16801
law 16904
subst 16866 11485 16805 16903 16905
subst 16804 16811 16806 16815 16906
subst 16804 16806 16788 16865 16907
+ 142 64
= 15790 16909
= 1 16794
refl 11477
law 16912
subst 16911 11477 285 5570 16913
refl 2014
law 16915
subst 16910 285 11477 16914 16916
subst 16800 16801 16788 16908 16917
subst 16799 2014 16788 16918 5570
+ 285 1405
= 16796 16920
refl 16793
law 16922
subst 16921 11477 285 5570 16923
subst 16797 2013 16788 16919 16924
* 5 11470
+ 16926 142
= 1 16796
+ 142 16926
+ 1 285
= 1367 16930
spec 15 142 5570
spec 16931 16926 16932
= 16796 1367
= 16795 1
* 11470 5
* 16868 17
= 16937 1
* 17 1173
* 17 628
* 127 16940
= 16941 1
* 9393 621
spec 11430 621 11431
* 69 621
* 462 628
= 16946 16824
refl 16945
law 16948
subst 16947 69 9393 9396 16949
= 1 16946
spec 11442 621 11448
subst 16951 16945 16939 16952 16949
subst 16942 16945 16943 16950 16953
subst 16942 16943 16926 16944 16954
* 17 6562
* 628 17
* 127 16957
= 16958 370
spec 16825 5 16826
refl 16956
law 16961
subst 16959 6562 1173 16960 16962
spec 16894 5 16895
subst 16938 16956 16939 16963 16964
subst 16938 16939 16926 16955 16965
= 16795 1405
refl 16792
law 16968
subst 16967 11477 11470 16827 16969
subst 16935 16936 16926 16966 16970
subst 16934 16792 16926 16971 16923
subst 16797 16929 16927 16933 16972
subst 16928 16793 16927 16973 16923
= 16780 1367
= 16779 1
* 621 9393
* 628 2203
= 16978 1
* 5 11477
* 17 16794
= 16981 70
refl 16980
law 16983
subst 16982 11477 11470 16827 16984
* 1173 17
* 16940 1
* 17 2337
= 16987 16988
spec 10262 621 10263
spec 16989 17 16990
* 6562 17
* 16957 127
= 16993 1243
refl 16992
law 16995
subst 16994 6562 1173 16960 16996
= 1 16993
* 16957 1
* 628 70
= 16999 17000
spec 16848 5 16849
spec 17001 17 17002
subst 16998 16992 16977 17003 16996
subst 16979 16992 16986 16997 17004
subst 16979 16986 16980 16991 17005
subst 16979 16980 16926 16985 17006
= 16779 2337
refl 16786
law 17009
subst 17008 69 9393 9396 17010
subst 16976 16977 16926 17007 17011
refl 16787
law 17013
subst 16975 16786 16926 17012 17014
subst 16791 16929 16927 16933 17015
subst 16791 16927 16793 16974 17016
subst 16791 16793 16788 16925 17017
mp 16789 16790 17018
intro 17019
mp 16784 16785 17020
intro 17021
mp 16778 5570 17022
intro 17023
gen 17024
mp 2017 5570 17025
intro 17026
dne 17027
mp 16769 5570 17028
intro 17029
gen 17030
mp 2020 5570 17031
intro 17032
dne 17033
mp 16761 5570 17034
intro 17035
gen 17036
mp 2068 5570 17037
intro 17038
dne 17039
intro 17040
intro 17041
gen 17042
gen 17043
gen 17044
gen 17045
mp 2075 16753 17046
intro 17047
spec 15796 1 5570
= 2045 2044
spec 15784 5 5570
+ 142 10219
= 1 17052
refl 2044
law 17054
subst 17053 2044 2045 5570 17055
mp 17050 17051 17056
intro 17057
mp 15786 17049 17058
intro 17059
mp 15798 5570 17060
intro 17061
gen 17062
mp 2048 5570 17063
intro 17064
dne 17065
mp 15789 5570 17066
intro 17067
gen 17068
mp 2051 5570 17069
intro 17070
dne 17071
intro 17072
gen 17073
gen 17074
gen 17075
mp 2065 17048 17076
intro 17077
= 16460 16754
imp 17079 89
all 17080
imp 17081 89
imp 17082 89
all 17083
imp 17084 89
= 16644 16762
imp 17086 89
all 17087
imp 17088 89
imp 17089 89
all 17090
imp 17091 89
+ 628 10298
= 17093 16771
imp 17094 89
all 17095
imp 17096 89
imp 17097 89
all 17098
imp 17099 89
+ 794 12233
+ 621 3270
= 17101 17102
imp 17103 89
all 17104
imp 17105 89
imp 17106 89
all 17107
imp 17108 89
* 794 148
+ 628 17110
= 17111 16771
imp 17112 89
all 17113
imp 17114 89
spec 17107 150 5570
* 628 150
+ 621 17117
* 628 25
+ 142 17119
= 17118 17120
spec 17113 25 5570
= 17111 1
+ 621 16794
+ 17124 11488
+ 628 10280
* 794 17
+ 17126 17127
= 17128 1
+ 285 16957
+ 17130 11488
+ 621 16243
+ 17132 17127
= 17133 1
+ 15801 16957
+ 621 17127
+ 17136 16243
= 17137 1
+ 16762 16957
+ 285 10298
+ 17140 16243
= 17141 1
+ 16940 142
+ 16824 17143
* 794 150
+ 285 17145
= 1 17146
= 17146 1
+ 16824 16940
+ 142 17149
* 127 794
+ 1051 17151
+ 285 17152
= 17153 1
+ 142 16940
+ 16824 17155
+ 285 17151
+ 1051 17157
+ 1051 1
= 17158 17159
spec 16931 16940 16932
refl 17156
law 17162
subst 17160 17155 17143 17161 17163
+ 285 17159
+ 1051 1367
= 17165 17166
+ 621 8
+ 5 1792
= 17168 17169
all 17170
spec 34 142 5570
spec 17171 16824 17172
spec 17167 16940 17173
subst 17154 17156 17144 17164 17174
= 17146 1367
= 17145 1
* 628 42
+ 5 127
* 794 17179
= 17180 1
+ 2337 16957
+ 10298 16243
= 17183 1
+ 16824 16957
+ 1051 16243
= 17186 17159
* 1 794
= 8739 17188
spec 66 628 5570
spec 17189 17 17190
refl 17185
law 17192
subst 17187 16957 16940 17191 17193
+ 1 16243
= 17183 17195
spec 17189 1 17190
refl 17182
law 17198
subst 17196 2337 16824 17197 17199
subst 17184 17185 17149 17194 17200
* 794 8
+ 10298 8739
= 17202 17203
* 827 8
+ 12233 3270
= 17205 17206
all 17207
spec 74 628 5570
spec 17208 1 17209
spec 17204 17 17210
subst 17181 17182 17149 17201 17211
= 17145 8739
+ 1 127
= 128 17214
spec 15 17 5570
spec 17215 1 17216
refl 17119
law 17218
subst 17213 25 42 17217 17219
subst 17177 17178 17149 17212 17220
refl 17120
law 17222
subst 17176 17119 17149 17221 17223
subst 17148 17150 17144 17175 17224
subst 17147 17120 17144 17225 17223
+ 16824 142
+ 17227 16940
+ 1051 285
+ 17229 17151
= 17230 1
+ 17229 1
= 17232 17166
+ 10292 5
+ 17234 1
+ 10292 8
= 17235 17236
all 17237
spec 23 16824 5570
spec 17238 142 17239
spec 17233 16940 17240
subst 17231 17156 17144 17164 17241
+ 17227 16957
+ 17229 16243
= 17244 17232
refl 17243
law 17246
subst 17245 16957 16940 17191 17247
= 17141 17195
= 17140 1
+ 142 16824
spec 16931 16824 16932
= 17140 1367
refl 16762
law 17254
subst 17253 2337 16824 17197 17255
subst 17250 17251 17227 17252 17256
refl 17139
law 17258
subst 17249 16762 17227 17257 17259
subst 17142 17243 17228 17248 17260
subst 17142 17228 17144 17242 17261
subst 17142 17144 17120 17226 17262
= 17137 17195
refl 17135
law 17265
subst 17264 15801 16762 5570 17266
subst 17138 17139 17120 17263 17267
+ 16940 285
+ 862 17269
= 1 17137
+ 862 285
+ 17272 16940
* 17 794
+ 17274 621
+ 17275 17151
= 17276 1
+ 285 16940
+ 862 17278
+ 621 17151
+ 17274 17280
+ 17274 1
= 17281 17282
+ 1 621
= 1792 17284
spec 15 285 5570
spec 17285 16940 17286
refl 17279
law 17288
subst 17283 17278 17269 17287 17289
+ 17275 1
+ 17274 1792
= 17291 17292
* 127 827
+ 17294 5
+ 17295 1
+ 17294 8
= 17296 17297
all 17298
spec 23 862 5570
spec 17299 285 17300
spec 17293 16940 17301
subst 17277 17279 17270 17290 17302
+ 17272 16957
+ 17275 16243
= 17305 17291
refl 17304
law 17307
subst 17306 16957 16940 17191 17308
= 17136 1
+ 285 862
spec 17285 862 17286
= 17136 1792
spec 17189 5 17190
refl 15801
law 17315
subst 17313 11488 862 17314 17316
subst 17310 17311 17272 17312 17317
subst 17264 15801 17272 17318 17266
subst 17138 17304 17273 17309 17319
subst 17138 17273 17270 17303 17320
subst 17271 17135 17270 17321 17266
+ 17269 862
+ 17151 621
+ 17324 17274
= 17325 1
+ 16940 17272
+ 17151 17282
+ 17151 1
+ 17274 17329
= 17328 17330
* 142 827
+ 17332 8
+ 17332 1
+ 5 17334
= 17333 17335
all 17336
spec 34 16940 5570
spec 17337 862 17338
spec 17331 285 17339
+ 16940 17311
+ 621 17274
+ 17151 17342
= 17343 17329
refl 17341
law 17345
subst 17344 17311 17272 17312 17346
+ 17324 1
+ 17151 1792
= 17348 17349
+ 17332 5
+ 17351 1
= 17352 17333
all 17353
spec 23 16940 5570
spec 17354 285 17355
spec 17350 862 17356
subst 17326 17341 17327 17347 17357
subst 17326 17327 17270 17340 17358
+ 17269 11488
+ 17324 17127
= 17361 17348
refl 17360
law 17363
subst 17362 11488 862 17314 17364
+ 1 17127
= 17133 17366
= 17132 1
= 17132 1792
refl 17130
law 17370
subst 17369 16957 16940 17191 17371
subst 17368 17278 17269 17287 17372
refl 17131
law 17374
subst 17367 17130 17269 17373 17375
subst 17134 17360 17323 17365 17376
subst 17134 17323 17270 17359 17377
subst 17134 17270 17135 17322 17378
subst 17134 17135 17120 17268 17379
= 17128 17366
refl 17125
law 17382
subst 17381 17124 17130 5570 17383
subst 17129 17131 17120 17380 17384
+ 16868 621
+ 862 17386
= 1 17128
+ 17386 862
+ 10249 628
+ 17390 17274
= 17391 1
+ 862 621
+ 16868 17393
+ 10249 17282
+ 10249 1
+ 17274 17396
= 17395 17397
* 285 827
+ 17399 8
+ 17399 1
+ 5 17401
= 17400 17402
all 17403
spec 34 16868 5570
spec 17404 862 17405
spec 17398 621 17406
+ 621 862
+ 16868 17408
+ 628 17274
+ 10249 17410
= 17411 17396
+ 1 628
= 2293 17413
spec 15 621 5570
spec 17414 862 17415
refl 17409
law 17417
subst 17412 17408 17393 17416 17418
+ 17390 1
+ 10249 2293
= 17420 17421
+ 17399 5
+ 17423 1
= 17424 17400
all 17425
spec 23 16868 5570
spec 17426 621 17427
spec 17422 862 17428
subst 17392 17409 17394 17419 17429
subst 17392 17394 17387 17407 17430
+ 17386 11488
+ 17390 17127
= 17433 17420
refl 17432
law 17435
subst 17434 11488 862 17314 17436
= 17126 1
+ 621 16868
spec 17414 16868 17415
= 17126 2293
spec 17189 127 17190
refl 17124
law 17443
subst 17441 16794 16868 17442 17444
subst 17438 17439 17386 17440 17445
subst 17381 17124 17386 17446 17383
subst 17129 17432 17389 17437 17447
subst 17129 17389 17387 17431 17448
subst 17388 17125 17387 17449 17383
+ 862 16868
+ 621 17451
+ 17274 10249
+ 628 17453
= 17454 1
+ 862 17439
+ 628 10249
+ 17274 17457
= 17458 17282
refl 17456
law 17460
subst 17459 17439 17386 17440 17461
+ 628 17282
+ 17274 2293
= 17463 17464
+ 794 8
+ 5 8717
= 17466 17467
all 17468
spec 34 621 5570
spec 17469 862 17470
spec 17465 16868 17471
subst 17455 17456 17387 17462 17472
= 17111 2293
= 17110 1
* 628 17179
+ 17 142
* 794 17477
= 17478 1
+ 11488 16794
+ 17127 10280
= 17481 1
+ 862 16794
+ 17274 10280
= 17484 17282
refl 17483
law 17486
subst 17485 16794 16868 17442 17487
+ 1 10280
= 17481 17489
refl 17480
law 17491
subst 17490 11488 862 17314 17492
subst 17482 17483 17451 17488 17493
* 794 25
+ 17127 8739
= 17495 17496
spec 17208 5 17209
spec 17497 127 17498
subst 17479 17480 17451 17494 17499
= 17110 8739
spec 16813 5 16814
refl 17117
law 17503
subst 17501 150 17179 17502 17504
subst 17475 17476 17451 17500 17505
refl 17118
law 17507
subst 17474 17117 17451 17506 17508
subst 17123 17452 17387 17473 17509
subst 17123 17387 17125 17450 17510
subst 17123 17125 17120 17385 17511
mp 17121 17122 17512
intro 17513
mp 17115 17116 17514
intro 17515
mp 17109 5570 17516
intro 17517
gen 17518
mp 16765 5570 17519
intro 17520
dne 17521
mp 17100 5570 17522
intro 17523
gen 17524
mp 16768 5570 17525
intro 17526
dne 17527
mp 17092 5570 17528
intro 17529
gen 17530
mp 2017 5570 17531
intro 17532
dne 17533
mp 17085 5570 17534
intro 17535
gen 17536
mp 2020 5570 17537
intro 17538
dne 17539
intro 17540
intro 17541
gen 17542
gen 17543
gen 17544
gen 17545
mp 2043 17078 17546
intro 17547
+ 127 161
= 1006 17549
imp 17550 89
all 17551
imp 17552 89
= 1006 161
imp 17554 89
all 17555
imp 17556 89
+ 142 5
= 1417 17558
imp 17559 89
all 17560
imp 17561 89
= 1417 142
imp 17563 89
all 17564
imp 17565 89
imp 17562 17566
imp 1555 17567
= 1841 18
imp 17569 89
all 17570
imp 17571 89
= 1841 17
imp 17573 89
all 17574
imp 17575 89
imp 17572 17576
imp 1882 17577
all 17578
spec 1998 127 5570
spec 17579 17 17580
spec 17568 163 17581
= 163 163
spec 17555 5 5570
refl 163
law 17585
mp 17583 17584 17586
intro 17587
mp 17557 17582 17588
= 370 2000
spec 17551 1 5570
= 1461 1
= 1 17549
refl 2000
law 17594
subst 17593 2000 2001 5570 17595
+ 0 1461
= 1 17597
= 17597 1
+ 0 1243
spec 3 1243 5570
= 17597 2
refl 2001
law 17603
subst 17602 370 1243 14465 17604
subst 17599 17600 1243 17601 17605
subst 17598 2001 1243 17606 17604
subst 17592 1243 2001 17607 14465
subst 17592 2001 2000 17596 17608
mp 17590 17591 17609
intro 17610
mp 17553 17589 17611
mp 2069 5570 17612
intro 17613
gen 17614
mp 2004 5570 17615
intro 17616
dne 17617
mp 374 5570 17618
intro 17619
gen 17620
mp 2007 5570 17621
intro 17622
dne 17623
intro 17624
gen 17625
gen 17626
mp 2011 17548 17627
intro 17628
+ 5 17
= 370 17630
imp 17631 89
all 17632
imp 17633 89
= 1006 17
imp 17635 89
all 17636
imp 17637 89
= 1006 18
imp 17639 89
all 17640
imp 17641 89
imp 17642 1010
imp 17638 17643
= 1417 18
imp 17645 89
all 17646
imp 17647 89
imp 17648 1555
imp 1421 17649
all 17650
spec 1993 17 5570
spec 17651 1 17652
spec 17644 5 17653
mp 1096 17654 5570
spec 16051 1 16052
subst 1010 8 13 17656 5570
mp 17634 17655 17657
intro 17658
intro 17659
gen 17660
gen 17661
gen 17662
mp 1999 17629 17663
intro 17664
= 1006 2390
imp 17666 89
all 17667
= 1417 127
imp 17669 89
all 17670
imp 17671 89
+ 13251 1
= 17673 142
imp 17674 89
all 17675
imp 17676 89
subst 1260 17 0 5570 9160
spec 102 142 5570
subst 1882 0 17 17678 17679
intro 17680
= 128 0
imp 17682 89
all 17683
imp 17684 89
spec 1916 17 5570
+ 127 142
+ 17687 1
+ 0 142
= 17688 17689
imp 17690 89
all 17691
imp 17692 89
+ 17558 1
+ 0 5
= 17694 17695
imp 17696 89
all 17697
imp 17698 89
= 143 0
imp 17700 89
all 17701
imp 17702 89
imp 17699 17703
+ 584 1
= 17705 18
imp 17706 89
all 17707
imp 17708 89
imp 17709 9977
all 17710
spec 181 17 5570
spec 17711 0 17712
spec 17704 127 17713
= 17673 17689
imp 17715 89
all 17716
imp 17717 89
= 17688 13251
imp 17719 89
all 17720
imp 17721 89
+ 142 285
+ 17723 1
= 17724 13370
imp 17725 89
all 17726
imp 17727 89
+ 13370 1
= 17729 5
imp 17730 89
all 17731
imp 17732 89
= 17724 5
imp 17734 89
all 17735
imp 17736 89
imp 17733 17737
imp 17728 17738
+ 0 127
+ 285 621
+ 17741 1
= 17742 17
imp 17743 89
all 17744
imp 17745 89
= 17742 5
imp 17747 89
all 17748
imp 17749 89
imp 123 17750
imp 17746 17751
all 17752
+ 17 127
spec 140 17754 5570
spec 17753 2390 17755
spec 17739 17740 17756
= 17754 2390
= 17687 1
imp 17759 17737
spec 125 17754 5570
spec 17760 2390 17761
spec 16813 17 16814
refl 2390
law 17764
subst 13252 2390 17754 17763 17765
mp 17758 17762 17766
mp 17722 17757 17767
= 143 17689
imp 17769 89
all 17770
imp 17771 89
= 17729 285
imp 17773 89
all 17774
imp 17775 89
imp 9981 17733
imp 17776 17777
+ 621 285
+ 17779 1
= 17780 17
imp 17781 89
all 17782
imp 17783 89
= 17780 5
imp 17785 89
all 17786
imp 17787 89
imp 123 17788
imp 17784 17789
all 17790
spec 140 2390 5570
spec 17791 127 17792
spec 17778 17740 17793
mp 17677 17794 5570
= 127 17740
imp 3850 9981
spec 125 127 5570
spec 17797 17740 17798
= 1 17689
spec 3 127 5570
refl 17740
law 17802
subst 17800 17740 127 17801 17803
mp 17796 17799 17804
mp 17772 17795 17805
mp 17718 17768 17806
mp 17693 17714 17807
mp 17685 17686 17808
mp 942 17681 17809
intro 17810
= 16190 142
imp 17812 89
all 17813
imp 17814 89
= 17673 2012
imp 17816 89
all 17817
imp 17818 89
= 17729 11477
imp 17820 89
all 17821
imp 17822 89
+ 11477 1
= 17824 5
imp 17825 89
all 17826
imp 17827 89
imp 17828 17733
imp 17823 17829
spec 17791 1006 17792
spec 17830 127 17831
= 2390 1006
= 13251 1
imp 17834 17733
spec 125 2390 5570
spec 17835 1006 17836
= 1 2012
refl 1006
law 17839
subst 17838 1006 2390 5570 17840
mp 17833 17837 17841
mp 17819 17832 17842
= 15981 142
imp 17844 89
all 17845
imp 17846 89
= 16190 10219
imp 17848 89
all 17849
imp 17850 89
= 17824 10243
imp 17852 89
all 17853
imp 17854 89
+ 10243 1
= 17856 5
imp 17857 89
all 17858
imp 17859 89
imp 17860 17828
imp 17855 17861
+ 16794 1
= 17863 17
imp 17864 89
all 17865
imp 17866 89
= 17863 5
imp 17868 89
all 17869
imp 17870 89
imp 123 17871
imp 17867 17872
all 17873
spec 140 1006 5570
spec 17874 1461 17875
spec 17862 127 17876
= 1367 285
imp 17878 89
all 17879
imp 17880 89
= 1792 621
imp 17882 89
all 17883
imp 17884 89
= 17824 6562
imp 17886 89
all 17887
imp 17888 89
imp 123 17889
imp 17885 17890
= 2293 628
imp 17892 89
all 17893
imp 17894 89
+ 16957 1
= 17896 11488
imp 17897 89
all 17898
imp 17899 89
imp 123 17900
imp 17895 17901
all 17902
= 8717 127
imp 17904 89
all 17905
imp 17906 89
+ 17127 1
= 17908 163
imp 17909 89
all 17910
imp 17911 89
imp 123 17912
imp 17907 17913
all 17914
all 17915
spec 172 142 5570
spec 17916 142 17917
spec 17903 1 17918
spec 17891 5 17919
spec 107 142 5570
mp 17881 17920 17921
imp 401 393
spec 221 5 5570
spec 17923 1 17924
mp 215 17925 5570
mp 219 17922 17926
mp 17851 17877 17927
= 1461 127
= 10219 1
imp 17930 17860
spec 125 1461 5570
spec 17931 127 17932
mp 17929 17933 5570
mp 17847 17928 17934
mp 17815 17843 17935
mp 17677 17811 17936
mp 17672 5570 17937
intro 17938
= 1841 142
imp 17940 89
all 17941
imp 17942 89
spec 17941 1 5570
= 15782 13251
+ 1 6562
= 17946 16812
= 6562 142
imp 17947 17948
+ 1 16957
= 17950 13
= 16957 5
imp 17951 17952
all 17953
spec 46 1417 5570
spec 17954 127 17955
spec 17949 142 17956
= 16460 1
+ 10219 1417
+ 10243 6562
= 17960 1
* 285 25
* 621 150
= 17963 1
= 17963 1841
refl 17962
law 17966
subst 17965 25 5 5570 17967
subst 17964 2012 13251 5570 17968
= 1 17963
* 621 128
+ 10243 1841
= 17971 17972
* 628 8
+ 11488 2337
= 17974 17975
all 17976
spec 74 285 5570
spec 17977 17 17978
spec 17973 1 17979
subst 17970 17962 17959 17980 17967
subst 17961 17962 13251 17969 17981
= 16460 17946
= 1 10243
refl 10219
law 17985
subst 17984 10219 142 5570 17986
refl 15782
law 17988
subst 17983 142 10219 17987 17989
subst 17958 17959 13251 17982 17990
mp 17945 17957 17991
mp 17669 17944 17992
intro 17993
mp 17943 5570 17994
intro 17995
gen 17996
mp 122 5570 17997
intro 17998
dne 17999
mp 17672 5570 18000
intro 18001
mp 215 17939 18002
intro 18003
dne 18004
mp 17672 5570 18005
intro 18006
gen 18007
mp 17668 5570 18008
intro 18009
dne 18010
mp 17638 5570 18011
intro 18012
gen 18013
mp 373 5570 18014
intro 18015
dne 18016
intro 18017
intro 18018
gen 18019
gen 18020
gen 18021
mp 1994 17665 18022
intro 18023
mp 1969 5570 5570
intro 18025
intro 18026
mp 1971 5570 18027
intro 18028
dne 18029
mp 397 5570 5570
intro 18031
intro 18032
mp 1968 18030 18033
intro 18034
dne 18035
mp 397 5570 18036
mp 1971 5570 16510
intro 18038
dne 18039
mp 525 5570 18040
imp 606 525
imp 481 18042
all 18043
imp 18044 89
imp 14924 18045
imp 18046 89
imp 18047 89
imp 15042 18048
mp 18047 5570 5570
intro 18050
intro 18051
mp 18049 5570 18052
intro 18053
dne 18054
mp 18044 5570 5570
intro 18056
intro 18057
mp 18046 18055 18058
intro 18059
dne 18060
spec 18043 1 18061
mp 606 18062 5570
mp 525 18063 5570
intro 18064
intro 18065
gen 18066
mp 1975 18041 18067
intro 18068
mp 1978 18037 18069
intro 18070
intro 18071
gen 18072
gen 18073
gen 18074
mp 1985 18024 18075
intro 18076
imp 3163 89
all 18078
imp 18079 89
imp 361 18080
spec 1140 5 5570
spec 18081 1 18082
mp 361 18083 10006
imp 1940 89
all 18085
imp 18086 89
imp 15978 89
all 18088
imp 18089 89
spec 18088 1 5570
imp 1150 15978
imp 1466 16004
all 18093
imp 16097 16030
all 18095
all 18096
spec 1944 127 5570
spec 18097 17 18098
spec 18094 5 18099
spec 18092 1 18100
mp 1132 18101 5570
mp 1940 18091 18102
intro 18103
mp 18090 5570 18104
intro 18105
gen 18106
mp 1134 5570 18107
intro 18108
dne 18109
mp 18087 5570 18110
intro 18111
gen 18112
mp 1137 18084 18113
intro 18114
dne 18115
mp 1961 5570 18116
intro 18117
= 5 5
imp 206 18119
+ 59 17
= 18121 17
imp 18122 89
all 18123
imp 18124 89
imp 18125 89
imp 201 18126
imp 18127 89
imp 361 18128
imp 18129 89
imp 18120 18130
imp 18131 89
spec 1959 5 5570
intro 8875
mp 18120 5570 18134
mp 361 9804 5570
mp 8712 18136 9829
intro 18137
dne 18138
intro 18139
mp 18129 18135 18140
intro 18141
mp 18132 18133 18142
intro 18143
mp 1961 5570 18144
intro 18145
mp 207 18118 18146
intro 18147
dne 18148
gen 18149
gen 18150
mp 1963 18077 18151
intro 18152
spec 8714 17 8715
= 328 183
imp 18155 89
all 18156
imp 18157 89
imp 201 361
imp 18158 18159
spec 9817 208 9818
spec 18160 17 18161
imp 112 356
spec 190 0 5570
spec 18163 1 18164
mp 112 18165 9999
mp 356 18162 18166
mp 1131 5570 15601
intro 18168
dne 18169
mp 532 18167 18170
mp 602 18154 18171
mp 15585 18172 17678
intro 18173
dne 18174
intro 18175
mp 1928 5570 18176
mp 532 5570 18170
spec 1931 5 5570
mp 1131 5570 16112
intro 18180
dne 18181
mp 1129 18179 18182
intro 18183
mp 1933 18178 18184
intro 18185
intro 18186
mp 1937 18177 18187
intro 18188
intro 18189
gen 18190
gen 18191
gen 18192
gen 18193
mp 1945 18153 18194
intro 18195
mp 102 5570 15343
spec 92 1 5570
mp 92 5570 18198
intro 5570
intro 18200
gen 18201
mp 1920 18199 18202
intro 18203
mp 1923 18197 18204
intro 18205
gen 18206
mp 1927 18196 18207
intro 18208
spec 229 1 5570
spec 228 0 18210
mp 1915 18211 5570
mp 112 18212 9999
intro 18213
gen 18214
mp 1917 18209 18215
intro 18216
imp 2368 2331
imp 18218 89
imp 18219 89
all 18220
imp 18221 89
imp 18222 2345
imp 18223 89
imp 18224 89
imp 2494 18225
imp 18226 89
imp 18227 89
imp 2354 18228
imp 18229 89
imp 2297 1268
imp 3298 3778
imp 18232 89
imp 18233 89
imp 265 18234
imp 18235 89
imp 18236 89
all 18237
imp 18238 89
imp 18239 89
all 18240
imp 18241 89
imp 18242 1545
imp 18243 89
imp 18244 89
all 18245
imp 18246 89
imp 18247 2502
imp 18248 89
imp 18249 89
imp 3740 18250
imp 18251 89
imp 18252 89
imp 18231 18253
imp 18254 89
= 17 142
imp 18255 18256
imp 18230 18257
imp 12826 14612
imp 18259 89
imp 18260 89
all 18261
imp 18262 89
= 8739 127
imp 18264 89
all 18265
imp 18266 89
imp 18267 89
imp 8801 18268
imp 3222 18269
imp 18270 89
imp 18263 18271
imp 18272 89
imp 18273 89
imp 12812 18274
imp 18275 89
imp 18276 89
imp 12811 18277
imp 18278 89
imp 9509 8795
imp 18280 89
imp 18281 89
all 18282
imp 18283 89
imp 18284 12834
imp 18285 89
imp 18286 89
imp 9070 18287
imp 18288 89
imp 18289 89
imp 9498 18290
imp 18291 89
imp 18292 1467
imp 18279 18293
all 18294
imp 9019 8840
imp 18296 89
imp 18297 89
all 18298
imp 18299 89
imp 18300 12881
imp 18301 89
imp 18302 89
imp 12950 18303
imp 18304 89
imp 18305 89
imp 9069 18306
imp 18307 89
imp 18308 5825
imp 13489 18309
all 18310
all 18311
= 1243 827
imp 18313 89
imp 3482 18314
imp 18315 89
imp 18316 89
all 18317
imp 18318 89
= 3488 127
imp 18320 89
all 18321
imp 18322 89
imp 18323 89
imp 5772 18324
imp 2608 18325
imp 18326 89
imp 18319 18327
imp 18328 89
imp 18329 89
imp 4531 18330
imp 18331 89
imp 18332 89
imp 3452 18333
imp 18334 89
imp 5783 1467
imp 18335 18336
all 18337
all 18338
all 18339
imp 2938 1831
imp 18341 89
imp 18342 89
all 18343
imp 18344 89
= 2697 127
imp 18346 89
all 18347
imp 18348 89
imp 18349 89
imp 1311 18350
imp 2695 18351
imp 18352 89
imp 18345 18353
imp 18354 89
imp 18355 89
imp 1798 18356
imp 18357 89
imp 18358 89
imp 2922 18359
imp 18360 89
imp 13044 1467
imp 18361 18362
all 18363
all 18364
all 18365
all 18366
spec 1901 285 5570
spec 18367 142 18368
spec 18340 5 18369
spec 18312 1 18370
spec 18295 127 18371
spec 18258 17 18372
mp 1894 18373 5570
mp 1857 18374 5570
mp 15941 5570 18375
intro 18376
gen 18377
mp 1904 5570 18378
intro 18379
dne 18380
intro 18381
gen 18382
intro 18383
gen 18384
gen 18385
gen 18386
gen 18387
mp 1912 18217 18388
intro 18389
imp 1796 89
= 8 285
imp 18392 89
all 18393
imp 18394 89
imp 18395 3850
imp 9981 18396
spec 229 127 5570
spec 18397 5 18398
imp 1829 2183
all 18400
imp 18401 1729
imp 1729 18401
imp 18403 89
imp 18402 18404
imp 1873 1304
all 18406
imp 2368 1544
all 18408
imp 18242 2561
all 18410
= 1367 127
imp 18412 89
all 18413
imp 18414 89
imp 18411 18415
imp 18415 18411
imp 18417 89
imp 18416 18418
imp 18419 89
imp 2378 18420
imp 18409 18421
imp 1551 18422
imp 2281 18423
imp 9509 8794
all 18425
imp 3708 3421
all 18427
all 18428
imp 18429 4060
imp 18430 89
imp 18431 89
imp 265 18432
imp 18433 89
imp 18434 89
all 18435
imp 18436 89
imp 18437 89
all 18438
imp 18439 89
imp 18440 2285
all 18441
= 1792 17
imp 18443 89
all 18444
imp 18445 89
imp 18442 18446
imp 18446 18442
imp 18448 89
imp 18447 18449
imp 18450 89
imp 8744 18451
imp 18426 18452
imp 8801 18453
imp 3222 18454
all 18455
imp 9019 994
all 18457
imp 3256 606
all 18459
= 2293 17
imp 18461 89
all 18462
imp 18463 89
imp 18460 18464
imp 18464 18460
imp 18466 89
imp 18465 18467
imp 18468 89
imp 3275 18469
imp 18458 18470
imp 1005 18471
imp 3268 18472
all 18473
all 18474
imp 5764 994
all 18476
imp 3482 606
all 18478
imp 18479 1729
imp 1729 18479
imp 18481 89
imp 18480 18482
imp 18483 89
imp 3493 18484
imp 18477 18485
imp 1005 18486
imp 2608 18487
all 18488
all 18489
all 18490
spec 1742 285 5570
spec 18491 127 18492
spec 18475 142 18493
spec 18456 5 18494
spec 18424 1 18495
= 2293 5
imp 18497 89
all 18498
imp 18499 89
imp 18500 89
imp 18501 3748
spec 351 285 5570
spec 18502 51 18503
mp 18391 18504 5570
mp 1840 18496 18505
mp 1311 18506 5570
imp 2510 18409
imp 18292 18426
all 18509
imp 9019 995
imp 18511 89
imp 18512 89
all 18513
imp 18514 89
imp 1005 3275
imp 3268 18516
imp 18517 89
imp 18515 18518
imp 18519 89
imp 18520 89
imp 943 18521
imp 18522 89
imp 18523 89
imp 9069 18524
imp 18525 89
imp 18526 18458
all 18527
all 18528
spec 1748 285 5570
spec 18529 142 18530
spec 18510 5 18531
spec 18508 1 18532
mp 1894 18533 5570
mp 18407 18507 18534
imp 2510 2501
imp 18292 12833
all 18537
imp 18526 18517
all 18539
all 18540
spec 1753 285 5570
spec 18541 142 18542
spec 18538 5 18543
spec 18536 1 18544
mp 1894 18545 5570
mp 1840 18546 18505
mp 1311 18547 5570
mp 1883 18535 18548
mp 18402 5570 5570
intro 18550
intro 18551
mp 18405 18549 18552
intro 18553
dne 18554
imp 18255 18411
imp 9509 2285
all 18557
imp 18292 18558
all 18559
imp 9019 606
all 18561
imp 18526 18562
all 18563
all 18564
spec 1760 285 5570
spec 18565 142 18566
spec 18560 127 18567
spec 18556 17 18568
mp 1857 18569 5570
mp 18401 18555 18570
mp 1729 18399 18571
imp 1873 2183
all 18573
imp 18574 15457
imp 15457 18574
imp 18576 89
imp 18575 18577
imp 1829 1830
all 18579
imp 18242 1544
all 18581
imp 2368 2561
all 18583
= 128 285
imp 18585 89
all 18586
imp 18587 89
imp 18584 18588
imp 18588 18584
imp 18590 89
imp 18589 18591
imp 18592 89
imp 2378 18593
imp 18582 18594
imp 1551 18595
imp 2281 18596
imp 12826 2285
all 18598
imp 18599 1729
imp 1729 18599
imp 18601 89
imp 18600 18602
imp 18603 89
imp 8744 18604
imp 18426 18605
imp 8801 18606
imp 3222 18607
all 18608
imp 13466 606
all 18610
imp 18611 9977
imp 9977 18611
imp 18613 89
imp 18612 18614
imp 18615 89
imp 3275 18616
imp 18458 18617
imp 1005 18618
imp 3268 18619
all 18620
all 18621
spec 18491 5 18492
spec 18622 142 18623
spec 18609 127 18624
spec 18597 17 18625
mp 1840 18626 18505
mp 1311 18627 5570
imp 18255 18582
spec 18510 127 18531
spec 18629 17 18630
mp 1857 18631 5570
mp 18580 18628 18632
imp 18255 2501
spec 18538 127 18543
spec 18634 17 18635
mp 1857 18636 5570
mp 1840 18637 18505
mp 1311 18638 5570
mp 1846 18633 18639
mp 18575 5570 5570
intro 18641
intro 18642
mp 18578 18640 18643
intro 18644
dne 18645
imp 2510 18584
spec 18560 5 18567
spec 18647 1 18648
mp 1894 18649 5570
mp 18574 18646 18650
mp 15457 18572 18651
mp 1467 5570 18652
intro 18653
imp 1873 1765
imp 18655 89
imp 18656 89
all 18657
imp 18658 89
imp 1771 1883
imp 1840 18660
imp 18661 89
imp 18659 18662
imp 18663 89
imp 18664 89
imp 1763 18665
imp 18666 89
imp 18667 89
imp 1858 18668
imp 18669 89
imp 1762 942
imp 2368 1765
imp 18672 89
imp 18673 89
all 18674
imp 18675 89
imp 1771 2378
imp 2281 18677
imp 18678 89
imp 18676 18679
imp 18680 89
imp 18681 89
imp 18671 18682
imp 18683 89
imp 18684 89
imp 2354 18685
imp 18686 89
imp 18687 942
imp 9509 1765
imp 18689 89
imp 18690 89
all 18691
imp 18692 89
imp 1771 8744
imp 3222 18694
imp 18695 89
imp 18693 18696
imp 18697 89
imp 18698 89
imp 1763 18699
imp 18700 89
imp 18701 89
imp 9498 18702
imp 18703 89
imp 18704 940
all 18705
spec 1785 285 5570
spec 18706 5 18707
spec 18688 1 18708
imp 206 942
= 1405 5
imp 18711 89
imp 2368 18712
imp 18713 89
imp 18714 89
all 18715
imp 18716 89
imp 207 2342
imp 2281 18718
imp 18719 89
imp 18717 18720
imp 18721 89
imp 18722 89
imp 18710 18723
imp 18724 89
imp 18725 89
imp 2354 18726
imp 18727 89
subst 18728 142 0 5570 5570
mp 18670 18709 18729
subst 1037 5 0 18730 8875
imp 1762 1049
imp 15338 89
imp 1829 18733
imp 18734 89
imp 18735 89
all 18736
imp 18737 89
imp 1771 1846
imp 1840 18739
imp 18740 89
imp 18738 18741
imp 18742 89
imp 18743 89
imp 18732 18744
imp 18745 89
imp 18746 89
imp 1797 18747
imp 18748 89
imp 1762 1268
imp 18242 1765
imp 18751 89
imp 18752 89
all 18753
imp 18754 89
imp 18755 18679
imp 18756 89
imp 18757 89
imp 18750 18758
imp 18759 89
imp 18760 89
imp 18231 18761
imp 18762 89
imp 18763 1268
spec 18706 127 18707
spec 18764 17 18765
imp 206 1268
= 5871 5
imp 18768 89
imp 18242 18769
imp 18770 89
imp 18771 89
all 18772
imp 18773 89
= 2337 142
imp 18775 89
all 18776
imp 18777 89
imp 18778 89
imp 207 18779
imp 2281 18780
imp 18781 89
imp 18774 18782
imp 18783 89
imp 18784 89
imp 18767 18785
imp 18786 89
imp 18787 89
imp 18231 18788
imp 18789 89
subst 18790 142 0 5570 5570
mp 18749 18766 18791
subst 3850 0 5 18731 18792
mp 1467 5570 18793
intro 18794
mp 1311 18654 18795
intro 18796
dne 18797
mp 1467 5570 18798
intro 18799
imp 2510 2354
imp 18292 9498
all 18802
imp 18526 9069
all 18804
all 18805
spec 1790 285 5570
spec 18806 142 18807
spec 18803 5 18808
spec 18801 1 18809
mp 1894 18810 5570
mp 1796 18811 5570
subst 1037 5 0 18812 8875
imp 18255 18231
spec 18803 127 18808
spec 18814 17 18815
mp 1857 18816 5570
mp 1796 18817 5570
subst 3850 0 5 18813 18818
mp 1467 5570 18819
intro 18820
mp 18391 18800 18821
intro 18822
dne 18823
intro 18824
intro 18825
gen 18826
gen 18827
gen 18828
gen 18829
gen 18830
gen 18831
mp 1902 18390 18832
intro 18833
mp 939 5570 5570
intro 18835
mp 1013 5570 5570
intro 18837
intro 18838
mp 1015 5570 18839
intro 18840
dne 18841
mp 1013 18836 18842
intro 18843
mp 1000 5570 5570
intro 18845
intro 18846
mp 1015 5570 18847
intro 18848
dne 18849
mp 1000 18844 18850
intro 18851
mp 1016 5570 5570
intro 18853
intro 18854
mp 1018 5570 18855
intro 18856
dne 18857
mp 1016 18852 18858
intro 18859
mp 943 5570 5570
intro 18861
intro 18862
mp 1018 5570 18863
intro 18864
dne 18865
mp 943 18860 18866
intro 18867
mp 1019 5570 5570
intro 18869
intro 18870
mp 1021 5570 18871
intro 18872
dne 18873
mp 1019 18868 18874
intro 18875
mp 941 5570 5570
intro 18877
intro 18878
mp 1021 5570 18879
intro 18880
dne 18881
mp 941 18876 18882
intro 18883
mp 1022 18884 5570
intro 18885
intro 18886
gen 18887
gen 18888
gen 18889
gen 18890
mp 1791 18834 18891
intro 18892
mp 1762 5570 10002
intro 18894
mp 1773 5570 5570
intro 18896
intro 18897
mp 1775 5570 18898
intro 18899
dne 18900
mp 1773 18895 18901
intro 18902
mp 1770 5570 5570
intro 18904
intro 18905
mp 1775 5570 18906
intro 18907
dne 18908
mp 1770 18903 18909
intro 18910
mp 1776 5570 5570
intro 18912
intro 18913
mp 1778 5570 18914
intro 18915
dne 18916
mp 1776 18911 18917
intro 18918
mp 1763 5570 5570
intro 18920
intro 18921
mp 1778 5570 18922
intro 18923
dne 18924
mp 1763 18919 18925
intro 18926
mp 1779 5570 5570
intro 18928
intro 18929
mp 1781 5570 18930
intro 18931
dne 18932
mp 1779 18927 18933
intro 18934
mp 1048 5570 5570
intro 18936
intro 18937
mp 1781 5570 18938
intro 18939
dne 18940
mp 1048 18935 18941
intro 18942
mp 1782 18943 5570
intro 18944
gen 18945
gen 18946
gen 18947
mp 1786 18893 18948
intro 18949
spec 604 5 5570
imp 1404 1406
imp 1857 18952
imp 18242 2331
imp 18954 89
imp 18955 89
all 18956
imp 18957 89
imp 18958 2345
imp 18959 89
imp 18960 89
imp 3740 18961
imp 18962 89
imp 18963 89
imp 18231 18964
imp 18965 89
imp 1829 1304
imp 18966 18967
all 18968
imp 13217 13432
imp 18970 89
imp 18971 89
all 18972
imp 18973 89
imp 18974 13445
imp 18975 89
imp 18976 89
imp 8782 18977
imp 18978 89
imp 18979 89
imp 13203 18980
imp 18981 89
imp 2528 1544
imp 18982 18983
all 18984
all 18985
imp 8793 1407
imp 18987 89
imp 18988 89
all 18989
imp 18990 89
= 3270 17
imp 18992 89
all 18993
imp 18994 89
imp 18995 89
imp 1092 18996
imp 3268 18997
imp 18998 89
imp 18991 18999
imp 19000 89
imp 19001 89
imp 1373 19002
imp 19003 89
imp 19004 89
imp 8781 19005
imp 19006 89
imp 9509 994
imp 19007 19008
all 19009
all 19010
all 19011
spec 1439 142 5570
spec 19012 127 19013
spec 18986 17 19014
spec 18969 5 19015
spec 18953 1 19016
mp 1433 19017 5570
mp 993 19018 5570
mp 994 18951 19019
intro 19020
intro 19021
gen 19022
intro 19023
gen 19024
gen 19025
gen 19026
gen 19027
mp 1761 18950 19028
intro 19029
mp 1005 9536 5570
intro 19031
mp 1013 19032 18842
intro 19033
mp 1000 19034 18850
intro 19035
mp 1016 19036 18858
intro 19037
mp 943 19038 18866
intro 19039
mp 1019 19040 18874
intro 19041
mp 941 19042 18882
intro 19043
mp 1022 19044 5570
intro 19045
intro 19046
intro 19047
gen 19048
gen 19049
gen 19050
gen 19051
mp 1754 19030 19052
intro 19053
intro 19019
gen 19055
intro 19056
gen 19057
gen 19058
gen 19059
gen 19060
mp 1749 19054 19061
intro 19062
imp 1721 89
all 19064
imp 787 1815
all 19066
all 19067
imp 19068 881
imp 19069 89
imp 19070 89
imp 265 19071
imp 19072 89
imp 19073 89
all 19074
imp 19075 89
imp 19076 89
all 19077
imp 19078 89
imp 19079 89
all 19080
imp 19081 89
spec 1126 142 5570
spec 19082 5 19083
imp 12476 89
all 19085
imp 8834 89
all 19087
imp 19088 89
spec 1126 285 5570
spec 19089 142 19090
= 9393 142
= 16987 285
imp 19093 89
all 19094
imp 19095 89
= 2337 127
imp 19097 89
all 19098
imp 19099 89
= 16987 2203
imp 19101 89
all 19102
imp 19103 89
* 17151 1
= 19105 163
imp 19106 89
all 19107
imp 19108 89
imp 19109 8743
imp 1005 19110
* 161 1
= 19112 1461
imp 19113 89
all 19114
imp 19115 89
imp 19116 1599
imp 1092 19117
all 19118
spec 1706 5 5570
spec 19119 621 19120
spec 19111 17 19121
subst 15337 9393 142 5570 15341
subst 4134 9393 0 15339 19123
mp 1268 5570 19124
intro 19125
mp 2471 19122 19126
= 19105 5
imp 19128 89
all 19129
imp 19130 89
subst 19131 142 9393 19123 5570
mp 19104 19127 19132
mp 19100 5570 19133
intro 19134
= 16987 5
imp 19136 89
all 19137
imp 19138 89
= 19105 17
imp 19140 89
all 19141
imp 19142 89
imp 1599 19131
imp 19143 19144
* 17332 1
= 19146 17
imp 19147 89
all 19148
imp 19149 89
= 19146 5
imp 19151 89
all 19152
imp 19153 89
imp 1599 19154
imp 19150 19155
all 19156
spec 1603 1173 5570
spec 19157 1 19158
spec 19145 142 19159
= 184 2874
imp 19161 89
all 19162
imp 19163 89
imp 19164 1815
all 19165
all 19166
s 17332
+ 19168 1
s 893
* 19170 5
s 19171
= 19169 19172
imp 19173 89
all 19174
imp 19175 89
* 1 19172
+ 19177 17332
= 17 19178
imp 19179 89
all 19180
imp 19181 89
imp 19182 89
imp 19176 19183
imp 19184 89
imp 19185 89
imp 19167 19186
imp 19187 89
imp 19188 89
imp 265 19189
imp 19190 89
imp 19191 89
all 19192
imp 19193 89
imp 19194 89
all 19195
imp 19196 89
= 323 621
imp 19198 89
all 19199
imp 19200 89
= 3814 628
imp 19202 89
all 19203
imp 19204 89
= 184 3193
imp 19206 89
all 19207
imp 19208 89
imp 19209 2315
all 19210
all 19211
* 285 1374
s 19213
+ 19214 1
s 1516
* 19216 5
s 19217
= 19215 19218
imp 19219 89
all 19220
imp 19221 89
* 1 19218
+ 19223 19213
= 17 19224
imp 19225 89
all 19226
imp 19227 89
imp 19228 89
imp 19222 19229
imp 19230 89
imp 19231 89
imp 19212 19232
imp 19233 89
imp 19234 89
imp 265 19235
imp 19236 89
imp 19237 89
all 19238
imp 19239 89
imp 19240 89
all 19241
imp 19242 89
imp 8978 19131
imp 19243 19244
imp 19205 19245
= 3102 794
imp 19247 89
all 19248
imp 19249 89
= 184 2748
imp 19251 89
all 19252
imp 19253 89
imp 19254 3421
all 19255
all 19256
s 2874
* 19258 5
s 19259
= 323 19260
imp 19261 89
all 19262
imp 19263 89
* 1 19260
+ 19265 142
= 17 19266
imp 19267 89
all 19268
imp 19269 89
imp 19270 89
imp 19264 19271
imp 19272 89
imp 19273 89
imp 19257 19274
imp 19275 89
imp 19276 89
imp 265 19277
imp 19278 89
imp 19279 89
all 19280
imp 19281 89
imp 19282 89
all 19283
imp 19284 89
imp 9005 1599
imp 19285 19286
imp 19250 19287
all 19288
= 2873 127
imp 19290 89
all 19291
imp 19292 89
= 184 2750
imp 19294 89
all 19295
imp 19296 89
imp 19297 2744
all 19298
all 19299
s 3193
* 19301 5
s 19302
= 323 19303
imp 19304 89
all 19305
imp 19306 89
* 1 19303
+ 19308 142
= 17 19309
imp 19310 89
all 19311
imp 19312 89
imp 19313 89
imp 19307 19314
imp 19315 89
imp 19316 89
imp 19300 19317
imp 19318 89
imp 19319 89
imp 265 19320
imp 19321 89
imp 19322 89
all 19323
imp 19324 89
imp 19325 89
all 19326
imp 19327 89
imp 9019 1599
imp 19328 19329
imp 19293 19330
all 19331
all 19332
imp 11200 1678
imp 19334 89
imp 19335 89
imp 265 19336
imp 19337 89
imp 19338 89
all 19339
imp 19340 89
imp 19341 89
all 19342
imp 19343 89
imp 5764 1599
imp 19344 19345
imp 147 19346
all 19347
all 19348
all 19349
spec 1696 621 5570
spec 19350 412 19351
spec 19333 285 19352
spec 19289 1173 19353
spec 19246 1 19354
= 1792 142
imp 19356 89
all 19357
imp 19358 89
imp 19359 89
spec 18502 127 18503
mp 19360 19361 5570
mp 19201 19355 19362
imp 8767 1678
imp 19364 89
imp 19365 89
imp 265 19366
imp 19367 89
imp 19368 89
all 19369
imp 19370 89
imp 19371 89
all 19372
imp 19373 89
* 127 1374
s 19375
+ 19376 1
= 19377 19218
imp 19378 89
all 19379
imp 19380 89
+ 19223 19375
= 17 19382
imp 19383 89
all 19384
imp 19385 89
imp 19386 89
imp 19381 19387
imp 19388 89
imp 19389 89
imp 19212 19390
imp 19391 89
imp 19392 89
imp 265 19393
imp 19394 89
imp 19395 89
all 19396
imp 19397 89
imp 19398 89
all 19399
imp 19400 89
imp 2329 19401
imp 787 3421
all 19403
all 19404
imp 19405 881
imp 19406 89
imp 19407 89
imp 265 19408
imp 19409 89
imp 19410 89
all 19411
imp 19412 89
imp 19413 89
all 19414
imp 19415 89
imp 897 3421
all 19417
all 19418
* 127 1799
s 19420
+ 19421 1
= 19422 906
imp 19423 89
all 19424
imp 19425 89
+ 911 19420
= 17 19427
imp 19428 89
all 19429
imp 19430 89
imp 19431 89
imp 19426 19432
imp 19433 89
imp 19434 89
imp 19419 19435
imp 19436 89
imp 19437 89
imp 265 19438
imp 19439 89
imp 19440 89
all 19441
imp 19442 89
imp 19443 89
all 19444
imp 19445 89
imp 19416 19446
all 19447
spec 934 621 5570
spec 19448 127 19449
spec 19402 5 19450
mp 19374 19451 5570
mp 19197 19363 19452
mp 12476 19453 5570
mp 19139 19160 19454
imp 8978 2183
spec 19456 1 5570
mp 12476 19457 5570
mp 481 19455 19458
mp 19096 19135 19459
intro 19460
imp 2329 1830
spec 19462 5 5570
mp 19374 19463 5570
mp 19092 19461 19464
mp 89 5570 19465
intro 19466
gen 19467
mp 19086 19091 19468
intro 19469
dne 19470
mp 89 5570 19471
intro 19472
gen 19473
mp 19065 19084 19474
intro 19475
dne 19476
intro 19477
dne 19478
intro 19479
mp 1730 5570 19480
imp 8778 89
all 19482
spec 19089 17 19090
imp 1599 1010
imp 17638 19485
all 19486
spec 1603 5 5570
spec 19487 1 19488
spec 1601 142 19489
= 2293 285
imp 19491 89
all 19492
imp 19493 89
= 3814 3714
imp 19495 89
all 19496
imp 19497 89
+ 3719 285
= 17 19499
imp 19500 89
all 19501
imp 19502 89
imp 19503 89
imp 19498 19504
imp 19505 89
imp 19506 89
imp 8943 19507
imp 19508 89
imp 19509 89
imp 265 19510
imp 19511 89
imp 19512 89
all 19513
imp 19514 89
imp 19515 89
all 19516
imp 19517 89
imp 2329 1096
imp 19518 19519
imp 19494 19520
= 8717 621
imp 19522 89
all 19523
imp 19524 89
imp 8733 1599
imp 8994 19526
imp 19525 19527
all 19528
= 3234 127
imp 19530 89
all 19531
imp 19532 89
imp 2747 11724
imp 19534 89
imp 19535 89
imp 265 19536
imp 19537 89
imp 19538 89
all 19539
imp 19540 89
imp 19541 89
all 19542
imp 19543 89
imp 19544 19329
imp 19533 19545
all 19546
all 19547
spec 19350 285 19351
spec 19548 127 19549
spec 19529 5 19550
spec 19521 1 19551
mp 19359 19552 5570
mp 12664 19553 5570
mp 8778 19554 5570
mp 1599 19490 19555
spec 479 17 5570
spec 19462 1 5570
mp 8778 19558 5570
mp 1406 19557 19559
intro 19560
mp 481 19556 19561
mp 16459 5570 19562
intro 19563
gen 19564
mp 19483 19484 19565
intro 19566
dne 19567
intro 19568
gen 19569
intro 19570
mp 1731 19481 19571
intro 19572
intro 19573
intro 19574
intro 19575
intro 19576
gen 19577
gen 19578
gen 19579
gen 19580
gen 19581
mp 1743 19063 19582
intro 19583
spec 372 1 5570
= 142 208
imp 19586 89
all 19587
spec 213 127 5570
mp 1092 19589 5570
= 163 17
* 163 208
= 19592 235
* 161 208
= 19594 8886
= 161 127
imp 19595 19596
* 1627 208
= 19598 236
= 1627 5
imp 19599 19600
all 19601
spec 244 163 5570
spec 19602 17 19603
spec 19597 1 19604
= 19112 370
= 11541 1
* 2393 17
= 19608 1
subst 19609 161 2198 11544 5570
= 1 19608
* 11413 17
= 19612 1
= 11529 1
* 14394 142
spec 14486 142 14487
= 11541 10268
spec 14450 5 14451
refl 15390
law 19619
subst 19617 163 14394 19618 19620
= 1 11541
* 142 70
= 19112 19623
spec 14473 5 14474
spec 19624 142 19625
subst 19622 15390 15381 19626 19620
subst 19614 15390 19615 19621 19627
subst 19614 19615 14416 19616 19628
* 142 10219
= 19630 1006
refl 15401
law 19632
subst 19631 1461 10254 10271 19633
* 11413 1
* 142 1417
= 19635 19636
spec 14473 142 14474
spec 19637 5 19638
subst 19613 15401 15381 19634 19639
subst 19613 15381 14416 19629 19640
= 19608 1405
spec 10269 127 10270
refl 15366
law 19644
subst 19642 1451 14415 19643 19645
subst 19609 15378 14416 19641 19646
subst 19611 15366 14416 19647 19645
subst 19607 19615 14416 19616 19621
subst 19607 14416 15366 19648 19649
subst 19607 15366 2198 19610 19650
subst 19606 142 208 5570 19651
mp 19593 19605 19652
mp 19591 5570 19653
intro 19654
gen 19655
mp 19588 19590 19656
intro 19657
dne 19658
mp 1596 19585 19659
intro 19660
mp 374 5570 19661
intro 19662
gen 19663
mp 1701 5570 19664
intro 19665
dne 19666
intro 19667
intro 19668
gen 19669
gen 19670
gen 19671
mp 1707 19584 19672
intro 19673
spec 19089 1 19090
= 3814 1518
imp 19676 89
all 19677
imp 19678 89
+ 1523 285
= 17 19680
imp 19681 89
all 19682
imp 19683 89
imp 19684 89
imp 19679 19685
imp 19686 89
imp 19687 89
imp 1818 19688
imp 19689 89
imp 19690 89
imp 265 19691
imp 19692 89
imp 19693 89
all 19694
imp 19695 89
imp 19696 89
all 19697
imp 19698 89
= 14302 1518
imp 19700 89
all 19701
imp 19702 89
+ 1523 10243
= 17 19704
imp 19705 89
all 19706
imp 19707 89
imp 19708 89
imp 19703 19709
imp 19710 89
imp 19711 89
imp 1818 19712
imp 19713 89
imp 19714 89
imp 265 19715
imp 19716 89
imp 19717 89
all 19718
imp 19719 89
imp 19720 89
all 19721
imp 19722 89
* 628 142
s 19724
+ 19725 1
= 19726 2876
imp 19727 89
all 19728
imp 19729 89
+ 2881 19724
= 17 19731
imp 19732 89
all 19733
imp 19734 89
imp 19735 89
imp 19730 19736
imp 19737 89
imp 19738 89
imp 3298 19739
imp 19740 89
imp 19741 89
imp 265 19742
imp 19743 89
imp 19744 89
all 19745
imp 19746 89
imp 19747 89
all 19748
imp 19749 89
imp 18242 17592
imp 19750 19751
= 323 3714
imp 19753 89
all 19754
imp 19755 89
+ 3719 142
= 17 19757
imp 19758 89
all 19759
imp 19760 89
imp 19761 89
imp 19756 19762
imp 19763 89
imp 19764 89
imp 18429 19765
imp 19766 89
imp 19767 89
imp 265 19768
imp 19769 89
imp 19770 89
all 19771
imp 19772 89
imp 19773 89
all 19774
imp 19775 89
imp 18440 119
imp 19776 19777
all 19778
spec 9023 142 9024
spec 19779 370 19780
spec 19752 17 19781
= 19726 9032
imp 19783 89
all 19784
imp 19785 89
+ 9037 19724
= 17 19787
imp 19788 89
all 19789
imp 19790 89
imp 19791 89
imp 19786 19792
imp 19793 89
imp 19794 89
imp 9030 19795
imp 19796 89
imp 19797 89
imp 265 19798
imp 19799 89
imp 19800 89
all 19801
imp 19802 89
imp 19803 89
all 19804
imp 19805 89
+ 1799 628
= 184 19807
imp 19808 89
all 19809
imp 19810 89
imp 19811 2315
all 19812
all 19813
s 16794
+ 19815 1
+ 827 285
s 19817
* 19818 5
s 19819
= 19816 19820
imp 19821 89
all 19822
imp 19823 89
* 1 19820
+ 19825 16794
= 17 19826
imp 19827 89
all 19828
imp 19829 89
imp 19830 89
imp 19824 19831
imp 19832 89
imp 19833 89
imp 19814 19834
imp 19835 89
imp 19836 89
imp 265 19837
imp 19838 89
imp 19839 89
all 19840
imp 19841 89
imp 19842 89
all 19843
imp 19844 89
imp 2528 19845
imp 14297 3421
all 19847
all 19848
s 16243
+ 19850 1
= 19851 14306
imp 19852 89
all 19853
imp 19854 89
+ 14311 16243
= 17 19856
imp 19857 89
all 19858
imp 19859 89
imp 19860 89
imp 19855 19861
imp 19862 89
imp 19863 89
imp 19849 19864
imp 19865 89
imp 19866 89
imp 265 19867
imp 19868 89
imp 19869 89
all 19870
imp 19871 89
imp 19872 89
all 19873
imp 19874 89
imp 19416 19875
all 19876
= 3102 2876
imp 19878 89
all 19879
imp 19880 89
+ 2881 621
= 17 19882
imp 19883 89
all 19884
imp 19885 89
imp 19886 89
imp 19881 19887
imp 19888 89
imp 19889 89
imp 8905 19890
imp 19891 89
imp 19892 89
imp 265 19893
imp 19894 89
imp 19895 89
all 19896
imp 19897 89
imp 19898 89
all 19899
imp 19900 89
imp 11258 2744
all 19902
all 19903
imp 19904 14349
imp 19905 89
imp 19906 89
imp 265 19907
imp 19908 89
imp 19909 89
all 19910
imp 19911 89
imp 19912 89
all 19913
imp 19914 89
imp 5839 19915
all 19916
all 19917
imp 8978 19918
imp 1623 3468
all 19920
all 19921
imp 19922 1647
imp 19923 89
imp 19924 89
imp 265 19925
imp 19926 89
imp 19927 89
all 19928
imp 19929 89
imp 19930 89
all 19931
imp 19932 89
imp 5855 19933
all 19934
all 19935
imp 19416 19936
all 19937
spec 1664 621 5570
spec 19938 285 19939
spec 19919 127 19940
mp 19901 19941 5570
spec 19877 5 19942
spec 19846 1 19943
mp 19079 19944 5570
subst 19806 584 142 5570 19945
mp 19723 19782 19946
mp 19699 19947 5570
= 370 370
= 1006 1461
imp 19950 89
spec 19951 1 5570
mp 19949 19952 12229
intro 19953
subst 1555 370 17 19948 19954
mp 2069 5570 19955
intro 19956
gen 19957
mp 19081 19675 19958
intro 19959
dne 19960
mp 374 5570 19961
intro 19962
gen 19963
mp 146 5570 19964
intro 19965
dne 19966
intro 19967
intro 19968
intro 19969
gen 19970
gen 19971
gen 19972
gen 19973
gen 19974
mp 1697 19674 19975
intro 19976
imp 897 963
all 19978
all 19979
imp 19980 1231
imp 19981 89
imp 19982 89
imp 265 19983
imp 19984 89
imp 19985 89
all 19986
imp 19987 89
imp 19988 89
all 19989
imp 19990 89
+ 794 893
= 184 19992
imp 19993 89
all 19994
imp 19995 89
imp 19996 963
all 19997
all 19998
+ 621 322
s 20000
* 20001 5
s 20002
= 1629 20003
imp 20004 89
all 20005
imp 20006 89
* 1 20003
+ 20008 1627
= 17 20009
imp 20010 89
all 20011
imp 20012 89
imp 20013 89
imp 20007 20014
imp 20015 89
imp 20016 89
imp 19999 20017
imp 20018 89
imp 20019 89
imp 265 20020
imp 20021 89
imp 20022 89
all 20023
imp 20024 89
imp 20025 89
all 20026
imp 20027 89
imp 19991 20028
all 20029
imp 1660 20030
all 20031
imp 269 1066
all 20033
all 20034
imp 20035 1204
imp 20036 89
imp 20037 89
imp 265 20038
imp 20039 89
imp 20040 89
all 20041
imp 20042 89
imp 20043 89
all 20044
imp 20045 89
+ 628 0
= 184 20047
imp 20048 89
all 20049
imp 20050 89
imp 20051 1066
all 20052
all 20053
+ 285 0
s 20055
* 20056 5
s 20057
= 14237 20058
imp 20059 89
all 20060
imp 20061 89
* 1 20058
+ 20063 1451
= 17 20064
imp 20065 89
all 20066
imp 20067 89
imp 20068 89
imp 20062 20069
imp 20070 89
imp 20071 89
imp 20054 20072
imp 20073 89
imp 20074 89
imp 265 20075
imp 20076 89
imp 20077 89
all 20078
imp 20079 89
imp 20080 89
all 20081
imp 20082 89
imp 20046 20083
all 20084
ind 1660
+ 794 0
= 184 20087
imp 20088 89
all 20089
imp 20090 89
imp 20091 963
all 20092
all 20093
+ 621 0
s 20095
* 20096 5
s 20097
= 769 20098
imp 20099 89
all 20100
imp 20101 89
* 1 20098
+ 20103 127
= 17 20104
imp 20105 89
all 20106
imp 20107 89
imp 20108 89
imp 20102 20109
imp 20110 89
imp 20111 89
imp 20094 20112
imp 20113 89
imp 20114 89
imp 265 20115
imp 20116 89
imp 20117 89
all 20118
imp 20119 89
imp 20120 89
all 20121
imp 20122 89
= 1 69
imp 269 963
all 20125
all 20126
imp 20127 1204
imp 20128 89
imp 20129 89
imp 265 20130
imp 20131 89
imp 20132 89
all 20133
imp 20134 89
imp 20135 89
all 20136
imp 20137 89
imp 20138 1035
spec 1217 127 5570
spec 20139 1 20140
mp 20046 20141 5570
subst 3183 1 51 20142 6289
spec 53 5 5570
subst 15495 51 1 20143 20144
refl 59
law 20146
subst 20124 59 5 20145 20147
imp 620 963
all 20149
all 20150
= 3814 9032
imp 20152 89
all 20153
imp 20154 89
+ 9037 285
= 17 20156
imp 20157 89
all 20158
imp 20159 89
imp 20160 89
imp 20155 20161
imp 20162 89
imp 20163 89
imp 20151 20164
imp 20165 89
imp 20166 89
imp 265 20167
imp 20168 89
imp 20169 89
all 20170
imp 20171 89
imp 20172 89
all 20173
imp 20174 89
+ 17 0
= 1 15932
add0 17
law 20178
refl 20176
law 20180
subst 20177 20176 17 20179 20181
subst 20175 17 20176 20182 5570
subst 20123 5 59 20148 20183
intro 20184
gen 20185
mp 20085 20086 20186
= 5 10268
imp 20188 89
imp 1721 20189
imp 20190 89
imp 20191 89
all 20192
= 184 1516
imp 20194 89
all 20195
imp 20196 89
imp 20197 1390
all 20198
all 20199
s 667
* 20201 5
s 20202
= 769 20203
imp 20204 89
all 20205
imp 20206 89
* 1 20203
+ 20208 127
= 17 20209
imp 20210 89
all 20211
imp 20212 89
imp 20213 89
imp 20207 20214
imp 20215 89
imp 20216 89
imp 20200 20217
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
= 5 11462
imp 20229 89
imp 8778 20230
imp 20231 89
imp 20232 89
all 20233
imp 20234 89
imp 20228 20235
imp 897 1815
all 20237
all 20238
imp 20239 1231
imp 20240 89
imp 20241 89
imp 265 20242
imp 20243 89
imp 20244 89
all 20245
imp 20246 89
imp 20247 89
all 20248
imp 20249 89
= 5 16824
imp 20251 89
imp 2528 20252
imp 20253 89
imp 20254 89
all 20255
imp 20256 89
imp 20250 20257
all 20258
spec 1253 142 5570
spec 20259 5 20260
spec 20236 1 20261
mp 19991 20262 5570
+ 827 1516
= 184 20264
imp 20265 89
all 20266
imp 20267 89
imp 20268 1390
all 20269
all 20270
s 7087
+ 20272 1
+ 628 667
s 20274
* 20275 5
s 20276
= 20273 20277
imp 20278 89
all 20279
imp 20280 89
* 1 20277
+ 20282 7087
= 17 20283
imp 20284 89
all 20285
imp 20286 89
imp 20287 89
imp 20281 20288
imp 20289 89
imp 20290 89
imp 20271 20291
imp 20292 89
imp 20293 89
imp 265 20294
imp 20295 89
imp 20296 89
all 20297
imp 20298 89
imp 20299 89
all 20300
imp 20301 89
+ 1374 2874
= 184 20303
imp 20304 89
all 20305
imp 20306 89
imp 20307 1815
all 20308
all 20309
s 19992
* 20311 5
s 20312
= 769 20313
imp 20314 89
all 20315
imp 20316 89
* 1 20313
+ 20318 127
= 17 20319
imp 20320 89
all 20321
imp 20322 89
imp 20323 89
imp 20317 20324
imp 20325 89
imp 20326 89
imp 20310 20327
imp 20328 89
imp 20329 89
imp 265 20330
imp 20331 89
imp 20332 89
all 20333
imp 20334 89
imp 20335 89
all 20336
imp 20337 89
* 370 285
* 1461 621
= 20340 1
* 127 10268
* 142 1173
= 20343 1006
subst 1037 5 10268 5570 8875
refl 20342
law 20346
subst 20344 10268 5 20345 20347
* 1 901
= 1 20343
= 20343 1
* 1243 285
spec 14459 285 14460
= 20340 11462
refl 20339
law 20355
subst 20354 370 1243 14465 20356
= 1 20340
spec 11445 285 14475
subst 20358 20339 20342 20359 20356
subst 20351 20339 20352 20357 20360
subst 20351 20352 20349 20353 20361
subst 20350 20342 20349 20362 20347
subst 20341 20352 20349 20353 20357
subst 20341 20349 20342 20363 20364
subst 20341 20342 163 20348 20365
imp 620 1815
all 20367
all 20368
* 19724 827
s 20370
+ 20371 1
= 20372 9032
imp 20373 89
all 20374
imp 20375 89
+ 9037 20370
= 17 20377
imp 20378 89
all 20379
imp 20380 89
imp 20381 89
imp 20376 20382
imp 20383 89
imp 20384 89
imp 20369 20385
imp 20386 89
imp 20387 89
imp 265 20388
imp 20389 89
imp 20390 89
all 20391
imp 20392 89
imp 20393 89
all 20394
imp 20395 89
s 148
+ 142 183
+ 285 127
s 20399
= 20400 1
+ 51 17477
+ 285 412
= 1 20403
= 20403 1
+ 51 17
+ 142 20406
+ 51 127
+ 285 20408
= 20409 1
+ 51 148
+ 51 20399
= 20412 328
spec 16931 17 16932
refl 20411
law 20415
subst 20413 148 17477 20414 20416
+ 285 328
+ 51 1367
= 20418 20419
spec 17171 51 17172
spec 20420 17 20421
subst 20410 20411 20402 20417 20422
= 20403 1367
= 412 1
+ 17 51
spec 17215 51 17216
+ 127 51
= 1 20428
= 20428 1
s 20176
s 15932
= 20432 208
refl 20431
law 20434
subst 20433 20176 17 20179 20435
addS 17 0
law 20437
subst 20430 20431 183 20436 20438
refl 20426
law 20440
subst 20429 20426 183 20439 20441
subst 20425 20426 20406 20427 20442
refl 20398
law 20444
subst 20424 183 20406 20443 20445
subst 20405 20407 20402 20423 20446
subst 20404 20398 20402 20447 20445
+ 17477 51
+ 127 285
+ 20450 51
= 20451 1
+ 51 142
+ 17 20453
+ 127 328
+ 51 128
= 20455 20456
+ 142 8
+ 5 143
= 20458 20459
all 20460
spec 34 17 5570
spec 20461 51 20462
spec 20457 142 20463
+ 142 51
+ 17 20465
+ 285 51
+ 127 20467
= 20468 128
spec 16931 51 16932
refl 20466
law 20471
subst 20469 20465 20453 20470 20472
+ 20450 1
+ 127 1367
= 20474 20475
= 17694 20458
all 20477
spec 23 17 5570
spec 20478 142 20479
spec 20476 51 20480
subst 20452 20466 20454 20473 20481
subst 20452 20454 20402 20464 20482
s 17477
= 1 20451
+ 17477 0
s 20486
+ 20450 0
s 20488
= 20489 208
add0 17477
law 20491
refl 20487
law 20493
subst 20490 20486 17477 20492 20494
addS 17477 0
law 20496
subst 20452 20487 20484 20495 20497
refl 20449
law 20499
subst 20485 20449 20484 20498 20500
= 20400 208
refl 20397
law 20503
subst 20502 148 17477 20414 20504
subst 20401 20484 20449 20501 20505
subst 20401 20449 20402 20483 20506
subst 20401 20402 20398 20448 20507
+ 827 628
= 184 20509
imp 20510 89
all 20511
imp 20512 89
imp 20513 1390
all 20514
all 20515
+ 628 285
s 20517
* 20518 5
s 20519
= 14302 20520
imp 20521 89
all 20522
imp 20523 89
* 1 20520
+ 20525 10243
= 17 20526
imp 20527 89
all 20528
imp 20529 89
imp 20530 89
imp 20524 20531
imp 20532 89
imp 20533 89
imp 20516 20534
imp 20535 89
imp 20536 89
imp 265 20537
imp 20538 89
imp 20539 89
all 20540
imp 20541 89
imp 20542 89
all 20543
imp 20544 89
+ 1374 794
= 184 20546
imp 20547 89
all 20548
imp 20549 89
imp 20550 1815
all 20551
all 20552
s 1619
* 20554 5
s 20555
= 769 20556
imp 20557 89
all 20558
imp 20559 89
* 1 20556
+ 20561 127
= 17 20562
imp 20563 89
all 20564
imp 20565 89
imp 20566 89
imp 20560 20567
imp 20568 89
imp 20569 89
imp 20553 20570
imp 20571 89
imp 20572 89
imp 265 20573
imp 20574 89
imp 20575 89
all 20576
imp 20577 89
imp 20578 89
all 20579
imp 20580 89
s 20546
= 184 20582
imp 20583 89
all 20584
imp 20585 89
imp 20586 1815
all 20587
all 20588
s 17294
+ 20590 1
s 20554
* 20592 5
s 20593
= 20591 20594
imp 20595 89
all 20596
imp 20597 89
* 1 20594
+ 20599 17294
= 17 20600
imp 20601 89
all 20602
imp 20603 89
imp 20604 89
imp 20598 20605
imp 20606 89
imp 20607 89
imp 20589 20608
imp 20609 89
imp 20610 89
imp 265 20611
imp 20612 89
imp 20613 89
all 20614
imp 20615 89
imp 20616 89
all 20617
imp 20618 89
imp 20581 20619
imp 897 2315
all 20621
all 20622
= 19377 906
imp 20624 89
all 20625
imp 20626 89
+ 911 19375
= 17 20628
imp 20629 89
all 20630
imp 20631 89
imp 20632 89
imp 20627 20633
imp 20634 89
imp 20635 89
imp 20623 20636
imp 20637 89
imp 20638 89
imp 265 20639
imp 20640 89
imp 20641 89
all 20642
imp 20643 89
imp 20644 89
all 20645
imp 20646 89
imp 8834 20647
all 20648
spec 934 285 5570
spec 20649 148 20650
spec 20620 370 20651
= 19816 20556
imp 20653 89
all 20654
imp 20655 89
+ 20561 16794
= 17 20657
imp 20658 89
all 20659
imp 20660 89
imp 20661 89
imp 20656 20662
imp 20663 89
imp 20664 89
imp 20553 20665
imp 20666 89
imp 20667 89
imp 265 20668
imp 20669 89
imp 20670 89
all 20671
imp 20672 89
imp 20673 89
all 20674
imp 20675 89
imp 8778 20676
spec 20677 1 5570
mp 1721 20678 5570
mp 20545 20652 20679
subst 20396 20397 20398 20508 20680
subst 20338 20339 163 20366 20681
intro 20682
mp 20188 5570 5570
intro 20684
intro 20685
mp 20190 5570 20686
intro 20687
dne 20688
mp 20188 20683 20689
intro 20690
mp 1721 5570 5570
intro 20692
intro 20693
mp 20190 5570 20694
intro 20695
dne 20696
mp 1721 20691 20697
intro 20698
mp 20191 20699 5570
mp 20302 5570 20700
intro 20701
gen 20702
mp 20193 20263 20703
intro 20704
dne 20705
intro 20706
gen 20707
intro 20708
gen 20709
mp 20032 20187 20710
intro 20711
gen 20712
gen 20713
gen 20714
mp 1665 19977 20715
intro 20716
= 11444 17
spec 17670 59 5570
* 285 69
= 20720 1
* 10219 5
= 20722 1
= 20722 64
refl 11443
law 20725
subst 20724 1461 127 5570 20726
subst 20723 370 17 5570 20727
= 1 20722
spec 11576 1 11577
subst 20729 11443 11444 20730 20726
subst 20721 11443 17 20728 20731
mp 20718 20719 20732
intro 20733
mp 17672 5570 20734
intro 20735
gen 20736
mp 373 5570 20737
intro 20738
dne 20739
mp 17638 5570 20740
intro 20741
gen 20742
mp 373 5570 20743
intro 20744
dne 20745
intro 20746
intro 20747
gen 20748
gen 20749
gen 20750
mp 1604 20717 20751
intro 20752
imp 1303 2183
imp 12500 20754
imp 9742 2561
imp 12524 20756
all 20757
imp 892 2285
imp 12550 20759
all 20760
all 20761
spec 1445 142 5570
spec 20762 127 20763
spec 20758 17 20764
spec 20755 5 20765
mp 1576 20766 5570
mp 1360 20767 5570
= 69 285
= 1481 621
imp 20770 89
imp 1145 20771
imp 20772 89
imp 20773 89
all 20774
imp 20775 89
imp 602 20776
imp 20777 89
imp 1480 20778
imp 20779 89
= 6687 628
imp 20781 89
imp 1460 20782
imp 20783 89
imp 20784 89
all 20785
imp 20786 89
imp 473 20787
imp 20788 89
imp 1373 20789
imp 20790 89
imp 12623 1468
imp 20791 20792
= 15981 794
imp 20794 89
imp 2909 20795
imp 20796 89
imp 20797 89
all 20798
imp 20799 89
imp 2905 20800
imp 20801 89
imp 1859 20802
imp 20803 89
imp 1268 206
= 16190 794
imp 20806 89
imp 2909 20807
imp 20808 89
imp 20809 89
all 20810
imp 20811 89
imp 2905 20812
imp 20813 89
imp 20805 20814
imp 20815 89
imp 20816 119
imp 20804 20817
all 20818
= 1146 827
imp 20820 89
imp 1145 20821
imp 20822 89
imp 20823 89
all 20824
imp 20825 89
imp 602 20826
imp 20827 89
imp 943 20828
imp 20829 89
= 1481 827
imp 20831 89
imp 1145 20832
imp 20833 89
imp 20834 89
all 20835
imp 20836 89
imp 602 20837
imp 20838 89
imp 1480 20839
imp 20840 89
imp 20841 119
imp 20830 20842
all 20843
all 20844
spec 1497 285 5570
spec 20845 17 20846
spec 20819 5 20847
spec 20793 1 20848
mp 12589 20849 5570
+ 70 0
= 20851 285
imp 20852 89
imp 602 20853
imp 20854 89
= 162 628
imp 20856 89
imp 1460 20857
imp 20858 89
imp 20859 89
all 20860
imp 20861 89
imp 473 20862
imp 20863 89
imp 1050 20864
imp 20865 89
imp 20773 20866
imp 12616 20804
all 20868
imp 9330 20830
all 20870
all 20871
spec 1161 285 5570
spec 20872 17 20873
spec 20869 1 20874
spec 20867 0 20875
imp 1543 361
imp 12612 20877
imp 13217 5766
imp 20879 89
imp 20880 89
all 20881
imp 20882 89
imp 20883 12637
imp 20884 89
imp 20885 89
imp 12528 20886
imp 20887 89
imp 20888 89
imp 13203 20889
imp 20890 89
imp 20891 89
all 20892
imp 20893 89
imp 2292 20894
imp 8760 940
imp 20896 89
imp 20895 20897
imp 20898 89
imp 19079 361
imp 20899 20900
all 20901
imp 1303 5796
imp 20903 89
imp 20904 89
all 20905
imp 20906 89
imp 5802 1011
imp 1004 20908
imp 20909 89
imp 20907 20910
imp 20911 89
imp 20912 89
imp 12998 20913
imp 20914 89
imp 20915 89
imp 1267 20916
imp 20917 89
imp 20918 89
all 20919
imp 20920 89
imp 1266 20921
imp 20922 1329
imp 20923 89
imp 20924 1255
all 20925
all 20926
spec 1335 285 5570
spec 20927 142 20928
spec 20902 127 20929
spec 20878 17 20930
mp 12500 20931 5570
mp 9432 20932 5570
mp 602 5570 20933
+ 163 0
= 20935 1
+ 1405 0
add0 1405
law 20938
+ 1 0
= 20935 20940
refl 20851
law 20942
subst 20941 70 1405 15030 20943
subst 20936 20937 1405 20939 20944
subst 20936 1405 70 15031 20945
subst 20936 70 285 5570 20946
mp 20852 20934 20947
intro 20948
mp 20855 20876 20949
mp 20780 20850 20950
subst 1037 5 1 20951 8875
subst 12624 1 5 20952 5570
mp 20769 5570 20953
intro 20954
gen 20955
mp 16458 20768 20956
intro 20957
dne 20958
intro 20959
intro 20960
intro 20961
gen 20962
gen 20963
gen 20964
gen 20965
gen 20966
mp 1595 20753 20967
intro 20968
mp 602 16155 15597
mp 15962 5570 5570
intro 20971
intro 20972
mp 15964 5570 20973
intro 20974
dne 20975
= 0 127
imp 20977 89
= 2 142
imp 20979 89
all 20980
imp 20981 89
spec 9996 127 9997
spec 112 127 5570
mp 20982 20983 20984
subst 206 0 127 5570 10002
mp 1049 5570 20986
intro 20987
mp 20978 20985 20988
mp 473 20976 20989
= 127 17
imp 20991 202
+ 1627 1
= 20993 621
imp 20994 89
imp 2909 20995
imp 20996 89
= 142 127
imp 20998 1469
imp 20999 89
imp 20997 21000
imp 16189 21001
spec 16218 17 16276
spec 21002 1 21003
mp 16180 21004 5570
mp 15958 21005 5570
mp 20991 5570 5570
intro 21007
intro 21008
mp 20992 21006 21009
intro 21010
dne 21011
intro 21012
mp 15955 5570 5570
intro 21014
intro 21015
mp 15957 5570 21016
intro 21017
dne 21018
mp 15955 21013 21019
intro 21020
mp 1460 5570 5570
intro 21022
intro 21023
mp 15957 5570 21024
intro 21025
dne 21026
mp 1460 21021 21027
intro 21028
mp 15958 21029 5570
mp 20991 5570 21030
intro 21031
gen 21032
mp 15960 20990 21033
intro 21034
dne 21035
intro 21036
mp 1147 21037 16334
intro 21038
mp 1145 21039 16342
intro 21040
mp 1150 21041 5570
mp 37 5570 21042
intro 21043
gen 21044
mp 1152 20970 21045
intro 21046
dne 21047
mp 119 5570 21048
intro 21049
mp 1480 5570 5570
intro 21051
intro 21052
mp 1491 5570 21053
intro 21054
dne 21055
mp 942 21056 5570
subst 3183 1 0 21057 6289
mp 1156 5570 18863
intro 21059
dne 21060
mp 942 21061 5570
subst 1468 0 1 21058 21062
mp 119 5570 21063
intro 21064
mp 1005 21050 21065
intro 21066
dne 21067
intro 21068
intro 21069
gen 21070
gen 21071
gen 21072
gen 21073
mp 1498 20969 21074
intro 21075
= 285 208
imp 21077 89
all 21078
spec 451 142 5570
= 328 412
imp 21081 89
all 21082
imp 21083 89
= 328 322
imp 21085 89
all 21086
imp 21087 89
= 323 5
imp 21089 89
all 21090
imp 21091 89
imp 21092 361
imp 21088 21093
spec 9817 183 9818
spec 21094 142 21095
spec 18163 17 18164
mp 15590 21097 15592
mp 21084 21096 21098
intro 16289
intro 21100
mp 1455 5570 21101
intro 21102
dne 21103
mp 1450 21099 21104
mp 2905 21080 21105
= 142 17
imp 1467 89
imp 21107 21108
imp 21109 89
= 323 6
imp 21111 89
all 21112
imp 21113 89
* 208 142
+ 21115 127
= 21116 621
imp 21117 89
imp 21114 21118
imp 21119 89
* 208 17
+ 21121 5
= 21122 621
imp 21123 89
imp 188 21124
imp 21125 89
= 1792 5
imp 21127 89
all 21128
imp 21129 89
= 8 621
imp 21131 89
all 21132
imp 21133 89
imp 21134 4134
imp 21130 21135
spec 229 142 5570
spec 21136 17 21137
= 769 183
imp 21139 89
all 21140
imp 21141 89
* 6 127
+ 21143 17
= 21144 628
+ 58 142
= 21146 628
imp 21147 477
imp 21145 21148
imp 21142 21149
= 323 412
imp 21151 89
all 21152
imp 21153 89
* 183 5
+ 21155 127
= 21156 794
* 183 1
+ 21158 285
= 21159 794
imp 21160 219
imp 21157 21161
imp 21154 21162
all 21163
= 3814 322
imp 21165 89
all 21166
imp 21167 89
+ 9031 142
= 21169 827
= 691 827
imp 21171 219
imp 21170 21172
imp 21168 21173
all 21174
all 21175
= 673 1374
= 676 1374
imp 21178 219
imp 21177 21179
imp 671 21180
all 21181
all 21182
all 21183
= 673 1799
= 676 1799
imp 21186 219
imp 21185 21187
imp 671 21188
all 21189
all 21190
all 21191
all 21192
spec 685 621 5570
spec 21193 1 21194
spec 21184 5 21195
spec 21176 127 21196
spec 21164 17 21197
spec 21150 142 21198
mp 188 21199 5570
mp 21123 21200 5570
mp 21117 21201 5570
mp 18415 21138 21202
= 3814 183
imp 21204 89
all 21205
imp 21206 89
* 6 285
+ 21208 142
= 21209 628
+ 58 17
= 21211 628
imp 21212 21134
imp 21210 21213
imp 21207 21214
= 3102 412
imp 21216 89
all 21217
imp 21218 89
+ 21155 285
= 21220 794
+ 21158 127
= 21222 794
imp 21223 219
imp 21221 21224
imp 21219 21225
all 21226
= 2873 322
imp 21228 89
all 21229
imp 21230 89
+ 9031 621
= 21232 827
imp 21233 21172
imp 21231 21234
all 21235
all 21236
spec 21184 127 21195
spec 21237 5 21238
spec 21227 142 21239
spec 21215 17 21240
mp 21114 21241 5570
mp 21117 21242 5570
mp 21123 21243 5570
mp 18588 21203 21244
mp 21107 5570 21245
+ 21115 5
= 21116 21247
= 16812 42
imp 21249 21107
= 16930 13
imp 21251 16212
all 21252
spec 46 127 5570
spec 21253 5 21254
spec 21250 21115 21255
= 21209 1
= 21144 21211
refl 142
law 21259
subst 9546 142 17 21245 21260
refl 21122
law 21262
subst 21258 17 142 21261 21263
= 1 21144
subst 21265 21122 621 5570 21263
subst 5870 21122 21247 21264 21266
subst 21257 621 21247 21267 5570
mp 21248 21256 21268
mp 1467 21246 21269
intro 21270
intro 21271
mp 21123 5570 5570
intro 21273
intro 21274
mp 21125 5570 21275
intro 21276
dne 21277
mp 21123 21272 21278
intro 21279
mp 188 5570 5570
intro 21281
intro 21282
mp 21125 5570 21283
intro 21284
dne 21285
mp 188 21280 21286
intro 21287
+ 1243 17
= 21289 628
imp 21290 89
imp 15572 21291
imp 21292 89
subst 21293 285 208 5570 5570
mp 21126 21288 21294
intro 21295
mp 21117 5570 5570
intro 21297
intro 21298
mp 21119 5570 21299
intro 21300
dne 21301
mp 21117 21296 21302
intro 21303
mp 21114 5570 5570
intro 21305
intro 21306
mp 21119 5570 21307
intro 21308
dne 21309
mp 21114 21304 21310
intro 21311
= 3814 5
imp 21313 89
all 21314
imp 21315 89
+ 10268 142
= 21317 628
imp 21318 89
imp 21316 21319
imp 21320 89
subst 21321 285 208 5570 5570
mp 21120 21312 21322
mp 21110 5570 21323
intro 21324
gen 21325
mp 21079 21106 21326
intro 21327
dne 21328
intro 21329
intro 21330
gen 21331
gen 21332
gen 21333
gen 21334
gen 21335
gen 21336
mp 1479 21076 21337
intro 21338
imp 269 877
all 21340
all 21341
imp 21342 1204
imp 21343 89
imp 21344 89
imp 265 21345
imp 21346 89
imp 21347 89
all 21348
imp 21349 89
imp 21350 89
all 21351
imp 21352 89
imp 20046 1035
spec 1217 17 5570
spec 21354 1 21355
imp 620 1066
all 21357
all 21358
= 323 9032
imp 21360 89
all 21361
imp 21362 89
+ 9037 142
= 17 21364
imp 21365 89
all 21366
imp 21367 89
imp 21368 89
imp 21363 21369
imp 21370 89
imp 21371 89
imp 21359 21372
imp 21373 89
imp 21374 89
imp 265 21375
imp 21376 89
imp 21377 89
all 21378
imp 21379 89
imp 21380 89
all 21381
imp 21382 89
mp 1328 5570 5570
intro 21384
intro 21385
mp 1330 5570 21386
intro 21387
dne 21388
mp 1327 21389 5570
subst 21383 5 0 21390 5570
mp 21353 21356 21391
subst 3183 1 51 21392 6289
spec 97 127 5570
subst 481 51 1 21393 21394
mp 606 5570 21395
intro 21396
mp 1326 5570 5570
intro 21398
intro 21399
mp 1330 5570 21400
intro 21401
dne 21402
mp 1266 21403 5570
spec 16457 1 5570
imp 1543 2331
imp 21406 89
imp 21407 89
all 21408
imp 21409 89
imp 1551 1422
imp 1416 21411
imp 21412 89
imp 21410 21413
imp 21414 89
imp 21415 89
imp 1508 21416
imp 21417 89
imp 21418 89
imp 1506 21419
imp 21420 89
imp 1303 1304
imp 21421 21422
imp 12476 13432
imp 21424 89
imp 21425 89
all 21426
imp 21427 89
imp 17576 89
imp 8801 21429
imp 1840 21430
imp 21431 89
imp 21428 21432
imp 21433 89
imp 21434 89
imp 12465 21435
imp 21436 89
imp 21437 89
imp 12464 21438
imp 21439 89
imp 1543 1544
imp 21440 21441
all 21442
= 1405 794
imp 21444 89
imp 2368 21445
imp 21446 89
imp 21447 89
all 21448
imp 21449 89
imp 8846 2342
imp 2281 21451
imp 21452 89
imp 21450 21453
imp 21454 89
imp 21455 89
imp 8838 21456
imp 21457 89
imp 21458 89
imp 2354 21459
imp 21460 89
imp 1873 8794
imp 21461 21462
all 21463
all 21464
imp 13217 1407
imp 21466 89
imp 21467 89
all 21468
imp 21469 89
imp 1092 13442
imp 3222 21471
imp 21472 89
imp 21470 21473
imp 21474 89
imp 21475 89
imp 1373 21476
imp 21477 89
imp 21478 89
imp 13203 21479
imp 21480 89
imp 2528 994
imp 21481 21482
all 21483
all 21484
all 21485
spec 1439 127 5570
spec 21486 142 21487
spec 21465 17 21488
spec 21443 1 21489
spec 21423 5 21490
mp 1322 21491 5570
mp 1360 21492 5570
mp 603 21405 21493
intro 21494
mp 16459 5570 21495
intro 21496
gen 21497
mp 1324 21404 21498
intro 21499
dne 21500
mp 606 5570 21501
intro 21502
mp 1327 21397 21503
intro 21504
dne 21505
intro 21506
intro 21507
gen 21508
gen 21509
gen 21510
gen 21511
mp 1446 21339 21512
intro 21513
imp 1393 1678
imp 21515 89
imp 21516 89
imp 265 21517
imp 21518 89
imp 21519 89
all 21520
imp 21521 89
imp 21522 89
all 21523
imp 21524 89
imp 1818 4111
imp 21526 89
imp 21527 89
imp 265 21528
imp 21529 89
imp 21530 89
all 21531
imp 21532 89
imp 21533 89
all 21534
imp 21535 89
imp 1829 119
imp 21536 21537
imp 3298 9278
imp 21539 89
imp 21540 89
imp 265 21541
imp 21542 89
imp 21543 89
all 21544
imp 21545 89
imp 21546 89
all 21547
imp 21548 89
imp 18242 119
imp 21549 21550
all 21551
imp 9509 119
imp 3435 21553
all 21554
all 21555
spec 1365 285 5570
spec 21556 127 21557
spec 21552 1 21558
spec 21538 5 21559
mp 1404 21560 5570
mp 21525 21561 5570
subst 1830 1 5 21562 5570
intro 21563
mp 1406 5570 5570
intro 21565
intro 21566
mp 1408 5570 21567
intro 21568
dne 21569
mp 1406 21564 21570
intro 21571
mp 1404 5570 5570
intro 21573
intro 21574
mp 1408 5570 21575
intro 21576
dne 21577
mp 1404 21572 21578
intro 21579
mp 1409 21580 5570
mp 19092 5570 21581
intro 21582
gen 21583
mp 1411 5570 21584
intro 21585
dne 21586
intro 21587
mp 1424 5570 5570
intro 21589
intro 21590
mp 1426 5570 21591
intro 21592
dne 21593
mp 1424 21588 21594
intro 21595
mp 1412 5570 5570
intro 21597
intro 21598
mp 1426 5570 21599
intro 21600
dne 21601
mp 1412 21596 21602
intro 21603
mp 1427 5570 5570
intro 21605
intro 21606
mp 1429 5570 21607
intro 21608
dne 21609
mp 1427 21604 21610
intro 21611
mp 1373 5570 5570
intro 21613
intro 21614
mp 1429 5570 21615
intro 21616
dne 21617
mp 1373 21612 21618
intro 21619
mp 1430 5570 5570
intro 21621
intro 21622
mp 1432 5570 21623
intro 21624
dne 21625
mp 1430 21620 21626
intro 21627
mp 1372 5570 5570
intro 21629
intro 21630
mp 1432 5570 21631
intro 21632
dne 21633
mp 1372 21628 21634
intro 21635
mp 1433 21636 5570
intro 21637
intro 21638
gen 21639
gen 21640
gen 21641
gen 21642
gen 21643
mp 1440 21514 21644
intro 21645
imp 20197 1066
all 21647
all 21648
= 323 20203
imp 21650 89
all 21651
imp 21652 89
+ 20208 142
= 17 21654
imp 21655 89
all 21656
imp 21657 89
imp 21658 89
imp 21653 21659
imp 21660 89
imp 21661 89
imp 21649 21662
imp 21663 89
imp 21664 89
imp 265 21665
imp 21666 89
imp 21667 89
all 21668
imp 21669 89
imp 21670 89
all 21671
imp 21672 89
imp 21649 20217
imp 21674 89
imp 21675 89
imp 265 21676
imp 21677 89
imp 21678 89
all 21679
imp 21680 89
imp 21681 89
all 21682
imp 21683 89
imp 21684 119
imp 21673 21685
all 21686
all 21687
imp 1364 21688
all 21689
= 323 252
imp 21691 89
all 21692
imp 21693 89
+ 257 142
= 17 21695
imp 21696 89
all 21697
imp 21698 89
imp 21699 89
imp 21694 21700
imp 21701 89
imp 21702 89
imp 21342 21703
imp 21704 89
imp 21705 89
imp 265 21706
imp 21707 89
imp 21708 89
all 21709
imp 21710 89
imp 21711 89
all 21712
imp 21713 89
imp 21353 119
imp 21714 21715
all 21716
all 21717
ind 1364
mp 21353 21356 5570
subst 3183 1 51 21720 6289
spec 21354 5 21355
mp 21714 21722 5570
subst 1468 51 1 21721 21723
intro 21724
intro 21725
gen 21726
gen 21727
mp 21718 21719 21728
= 17 5871
imp 21730 89
imp 1303 21731
imp 21732 89
imp 21733 89
all 21734
imp 19164 963
all 21736
all 21737
= 769 19172
imp 21739 89
all 21740
imp 21741 89
+ 19177 127
= 17 21743
imp 21744 89
all 21745
imp 21746 89
imp 21747 89
imp 21742 21748
imp 21749 89
imp 21750 89
imp 21738 21751
imp 21752 89
imp 21753 89
imp 265 21754
imp 21755 89
imp 21756 89
all 21757
imp 21758 89
imp 21759 89
all 21760
imp 21761 89
imp 1543 20189
imp 21763 89
imp 21764 89
all 21765
imp 21766 89
imp 21762 21767
imp 897 1390
all 21769
all 21770
imp 21771 1231
imp 21772 89
imp 21773 89
imp 265 21774
imp 21775 89
imp 21776 89
all 21777
imp 21778 89
imp 21779 89
all 21780
imp 21781 89
imp 1873 20230
imp 21783 89
imp 21784 89
all 21785
imp 21786 89
imp 21782 21787
all 21788
spec 1253 127 5570
spec 21789 17 21790
spec 21768 5 21791
mp 21673 21792 5570
= 17 10268
imp 21794 89
imp 1543 21795
imp 21796 89
imp 21797 89
all 21798
= 323 19172
imp 21800 89
all 21801
imp 21802 89
+ 19177 142
= 17 21804
imp 21805 89
all 21806
imp 21807 89
imp 21808 89
imp 21803 21809
imp 21810 89
imp 21811 89
imp 21738 21812
imp 21813 89
imp 21814 89
imp 265 21815
imp 21816 89
imp 21817 89
all 21818
imp 21819 89
imp 21820 89
all 21821
imp 21822 89
imp 19209 1390
all 21824
all 21825
= 769 19218
imp 21827 89
all 21828
imp 21829 89
+ 19223 127
= 17 21831
imp 21832 89
all 21833
imp 21834 89
imp 21835 89
imp 21830 21836
imp 21837 89
imp 21838 89
imp 21826 21839
imp 21840 89
imp 21841 89
imp 265 21842
imp 21843 89
imp 21844 89
all 21845
imp 21846 89
imp 21847 89
all 21848
imp 21849 89
imp 12476 20230
imp 21851 89
imp 21852 89
all 21853
imp 21854 89
imp 21850 21855
spec 20259 127 20260
spec 21856 5 21857
mp 21823 21858 5570
= 11470 1
mp 21794 5570 5570
intro 21861
intro 21862
mp 21796 5570 21863
intro 21864
dne 21865
subst 1260 17 10268 21866 9160
= 11470 11462
imp 12476 1468
imp 8940 21869
imp 8943 19765
imp 21871 89
imp 21872 89
imp 265 21873
imp 21874 89
imp 21875 89
all 21876
imp 21877 89
imp 21878 89
all 21879
imp 21880 89
imp 8978 119
imp 21881 21882
all 21883
spec 21884 5 5570
spec 21870 1 21885
= 127 286
imp 21887 89
imp 9464 21888
mp 9464 5570 5570
intro 21890
intro 21891
mp 21889 5570 21892
intro 21893
dne 21894
mp 9464 21886 21895
mp 1543 5570 5570
intro 21897
intro 21898
mp 21796 5570 21899
intro 21900
dne 21901
mp 1543 21896 21902
refl 286
law 21904
subst 21868 5 1 21903 21905
subst 21860 10268 17 21867 21906
mp 21887 5570 5570
intro 21908
intro 21909
mp 21889 5570 21910
intro 21911
dne 21912
subst 3850 286 17 21907 21913
mp 20991 5570 21914
intro 21915
gen 21916
mp 21799 21859 21917
intro 21918
dne 21919
mp 37 5570 21920
intro 21921
gen 21922
mp 21735 21793 21923
intro 21924
dne 21925
intro 21926
intro 21927
gen 21928
gen 21929
intro 21930
gen 21931
mp 21690 21729 21932
gen 21933
mp 1366 21646 21934
intro 21935
spec 356 0 5570
subst 361 51 1 21393 21937
mp 361 5570 21938
intro 21939
mp 1091 5570 5570
intro 21941
intro 21942
mp 1265 5570 21943
intro 21944
dne 21945
mp 1091 9822 21946
mp 602 9808 21947
spec 9807 5 21948
spec 9805 1 21949
mp 892 21950 5570
mp 361 5570 21951
intro 21952
mp 1327 21940 21953
intro 21954
dne 21955
intro 21956
intro 21957
gen 21958
gen 21959
gen 21960
gen 21961
mp 1336 21936 21962
intro 21963
imp 1242 361
all 21965
imp 1256 21966
all 21967
imp 1215 361
all 21969
ind 1256
imp 21353 1035
spec 1217 5 5570
spec 21972 1 21973
mp 1215 21974 5570
subst 3183 1 51 21975 6289
spec 107 51 5570
subst 361 51 1 21976 21977
intro 21978
gen 21979
mp 21970 21971 21980
= 5 5871
imp 21982 89
imp 1303 21983
imp 21984 89
imp 21985 89
all 21986
imp 21987 89
imp 21684 21988
imp 20193 89
imp 19991 21990
all 21991
spec 1253 17 5570
spec 21992 5 21993
spec 21989 1 21994
mp 1242 21995 5570
mp 1244 5570 5570
intro 21997
intro 21998
mp 1246 5570 21999
intro 22000
dne 22001
subst 1037 5 1243 22002 8875
spec 368 1 5570
spec 367 127 22004
spec 12501 1 5570
mp 1080 5570 5570
intro 22007
intro 22008
mp 1246 5570 22009
intro 22010
dne 22011
mp 1080 22006 22012
mp 361 22005 22013
mp 473 22014 5570
subst 361 1243 5 22003 22015
mp 332 5570 22016
intro 22017
gen 22018
mp 1249 21996 22019
intro 22020
dne 22021
intro 22022
gen 22023
intro 22024
gen 22025
mp 21968 21981 22026
intro 22027
gen 22028
mp 1259 21964 22029
intro 22030
imp 21735 89
= 127 10268
imp 22033 89
imp 1543 22034
imp 22035 89
imp 22036 89
all 22037
imp 22038 89
* 667 17
s 22040
= 7 22041
imp 22042 89
all 22043
imp 22044 89
* 1 22041
+ 22046 5
= 127 22047
imp 22048 89
all 22049
imp 22050 89
imp 22051 89
imp 22045 22052
imp 22053 89
imp 22054 89
all 22055
= 285 277
imp 22057 89
all 22058
imp 22059 89
imp 22060 89
imp 275 22061
imp 22062 89
imp 22063 89
all 22064
imp 22065 89
all 22066
spec 449 5 5570
spec 22067 1 22068
spec 447 127 22069
= 142 11462
imp 22071 89
imp 12476 22072
imp 22073 89
imp 22074 89
all 22075
imp 22076 89
spec 22075 1 5570
= 142 258
imp 22079 89
all 22080
imp 22081 89
imp 22082 89
imp 256 22083
imp 22084 89
= 621 277
imp 22086 89
all 22087
imp 22088 89
imp 22089 89
imp 275 22090
imp 22091 89
= 621 955
imp 22093 89
all 22094
imp 22095 89
imp 22096 89
imp 954 22097
imp 22098 89
imp 22092 22099
imp 1273 22100
all 22101
all 22102
= 184 1278
imp 22104 89
all 22105
imp 22106 89
+ 1283 17
= 142 22108
imp 22109 89
all 22110
imp 22111 89
imp 22112 89
imp 22107 22113
imp 22114 89
imp 22115 89
imp 22103 22116
imp 22117 89
imp 22118 89
imp 22085 22119
imp 22120 89
imp 22121 89
all 22122
imp 22123 89
spec 1541 17 5570
s 8895
= 250 22126
imp 22127 89
all 22128
imp 22129 89
* 1 22126
+ 22131 51
= 127 22132
imp 22133 89
all 22134
imp 22135 89
imp 22136 89
imp 22130 22137
imp 22138 89
* 289 142
s 22140
= 1053 22141
imp 22142 89
all 22143
imp 22144 89
* 1 22141
+ 22146 1051
= 285 22147
imp 22148 89
all 22149
imp 22150 89
imp 22151 89
imp 22145 22152
imp 22153 89
imp 851 22154
imp 947 22155
all 22156
all 22157
imp 22158 22055
imp 22159 89
imp 22160 89
imp 22139 22161
imp 22162 89
spec 22122 5 5570
mp 22139 5570 5570
= 769 2874
imp 22166 89
all 22167
imp 22168 89
= 7 493
imp 22170 89
all 22171
imp 22172 89
* 1 493
+ 22174 5
= 621 22175
imp 22176 89
all 22177
imp 22178 89
imp 22179 89
imp 22173 22180
imp 22181 89
s 412
* 22183 285
s 22184
= 950 22185
imp 22186 89
all 22187
imp 22188 89
* 1 22185
+ 22190 948
= 621 22191
imp 22192 89
all 22193
imp 22194 89
imp 22195 89
imp 22189 22196
imp 22197 89
imp 22182 22198
imp 22169 22199
* 289 621
s 22201
= 1377 22202
imp 22203 89
all 22204
imp 22205 89
* 1 22202
+ 22207 1375
= 628 22208
imp 22209 89
all 22210
imp 22211 89
imp 22212 89
imp 22206 22213
imp 22214 89
imp 637 22215
imp 19209 22216
all 22217
spec 22218 5 5570
spec 22200 1 22219
= 2293 1516
imp 22221 89
all 22222
imp 22223 89
= 8717 5
imp 22225 89
all 22226
imp 22227 89
imp 22228 15572
imp 16222 22229
= 323 17
imp 22231 89
all 22232
imp 22233 89
imp 123 21092
imp 22234 22235
all 22236
spec 140 6 5570
spec 22237 621 22238
spec 22230 893 22239
mp 947 22240 5570
spec 117 621 5570
mp 22224 22241 22242
mp 20197 22220 22243
mp 851 22244 5570
intro 22245
intro 22246
gen 22247
gen 22248
mp 22158 5570 22249
mp 22054 22250 5570
intro 22251
mp 22160 22165 22252
intro 22253
mp 22163 22164 22254
intro 22255
mp 22124 22125 22256
intro 22257
mp 1543 5570 22258
* 20201 17
s 22260
= 1175 22261
imp 22262 89
all 22263
imp 22264 89
* 1 22261
+ 22266 1173
= 127 22267
imp 22268 89
all 22269
imp 22270 89
imp 22271 89
imp 22265 22272
imp 22273 89
= 323 22261
imp 22275 89
all 22276
imp 22277 89
+ 22266 142
= 127 22279
imp 22280 89
all 22281
imp 22282 89
imp 22283 89
imp 22278 22284
imp 22285 89
* 19170 127
s 22287
= 3814 22288
imp 22289 89
all 22290
imp 22291 89
* 1 22288
+ 22293 285
= 142 22294
imp 22295 89
all 22296
imp 22297 89
imp 22298 89
imp 22292 22299
imp 22300 89
= 7 22288
imp 22302 89
all 22303
imp 22304 89
+ 22293 5
= 142 22306
imp 22307 89
all 22308
imp 22309 89
imp 22310 89
imp 22305 22311
imp 22312 89
imp 22313 3850
imp 22301 22314
* 19216 142
s 22316
= 184 22317
imp 22318 89
all 22319
imp 22320 89
* 1 22317
+ 22322 17
= 285 22323
imp 22324 89
all 22325
imp 22326 89
imp 22327 89
imp 22321 22328
imp 22329 89
= 7 22317
imp 22331 89
all 22332
imp 22333 89
+ 22322 5
= 285 22335
imp 22336 89
all 22337
imp 22338 89
imp 22339 89
imp 22334 22340
imp 22341 89
imp 22342 119
imp 22330 22343
all 22344
= 184 493
imp 22346 89
all 22347
imp 22348 89
+ 22174 17
= 621 22350
imp 22351 89
all 22352
imp 22353 89
imp 22354 89
imp 22349 22355
imp 22356 89
imp 22182 119
imp 22357 22358
all 22359
all 22360
= 628 571
imp 22362 89
all 22363
imp 22364 89
imp 22365 89
imp 569 22366
imp 22367 89
= 628 721
imp 22369 89
all 22370
imp 22371 89
imp 22372 89
imp 720 22373
imp 22374 89
imp 22375 119
imp 22368 22376
all 22377
all 22378
all 22379
spec 734 17 5570
spec 22380 5 22381
spec 22361 322 22382
spec 22345 127 22383
spec 22315 10268 22384
mp 22286 22385 5570
= 3814 667
imp 22387 89
all 22388
imp 22389 89
= 3102 893
imp 22391 89
all 22392
imp 22393 89
* 893 127
s 22395
= 7 22396
imp 22397 89
all 22398
imp 22399 89
* 1 22396
+ 22401 5
= 142 22402
imp 22403 89
all 22404
imp 22405 89
imp 22406 89
imp 22400 22407
imp 22408 89
= 864 22288
imp 22410 89
all 22411
imp 22412 89
+ 22293 862
= 142 22414
imp 22415 89
all 22416
imp 22417 89
imp 22418 89
imp 22413 22419
imp 22420 89
imp 22409 22421
imp 22394 22422
imp 20197 22155
all 22424
spec 22425 142 5570
spec 22423 1 22426
spec 107 322 5570
mp 22390 22427 22428
mp 22054 22429 5570
mp 22274 22386 22430
mp 22033 22259 22431
intro 22432
mp 22036 22078 22433
intro 22434
mp 22077 5570 22435
intro 22436
gen 22437
mp 22056 22070 22438
intro 22439
dne 22440
intro 22441
mp 1230 5570 5570
intro 22443
intro 22444
mp 1232 5570 22445
intro 22446
dne 22447
mp 1230 22442 22448
intro 22449
mp 900 5570 5570
intro 22451
intro 22452
mp 1232 5570 22453
intro 22454
dne 22455
mp 900 22450 22456
intro 22457
mp 1233 5570 5570
intro 22459
intro 22460
mp 1235 5570 22461
intro 22462
dne 22463
mp 1233 22458 22464
intro 22465
mp 265 5570 5570
intro 22467
intro 22468
mp 1235 5570 22469
intro 22470
dne 22471
mp 265 22466 22472
intro 22473
mp 1236 22474 5570
mp 22039 5570 22475
intro 22476
gen 22477
mp 1238 5570 22478
intro 22479
dne 22480
mp 22032 5570 22481
intro 22482
gen 22483
mp 1241 5570 22484
intro 22485
dne 22486
intro 22487
gen 22488
gen 22489
gen 22490
mp 1254 22031 22491
intro 22492
= 323 22126
imp 22494 89
all 22495
imp 22496 89
+ 22131 142
= 127 22498
imp 22499 89
all 22500
imp 22501 89
imp 22502 89
imp 22497 22503
imp 22504 89
= 7 22126
imp 22506 89
all 22507
imp 22508 89
+ 22131 5
= 127 22510
imp 22511 89
all 22512
imp 22513 89
imp 22514 89
imp 22509 22515
imp 22516 89
imp 22517 3387
imp 22505 22518
s 8897
= 184 22520
imp 22521 89
all 22522
imp 22523 89
* 1 22520
+ 22525 17
= 142 22526
imp 22527 89
all 22528
imp 22529 89
imp 22530 89
imp 22524 22531
imp 22532 89
= 7 22520
imp 22534 89
all 22535
imp 22536 89
+ 22525 5
= 142 22538
imp 22539 89
all 22540
imp 22541 89
imp 22542 89
imp 22537 22543
imp 22544 89
imp 22545 119
imp 22533 22546
all 22547
= 621 571
imp 22549 89
all 22550
imp 22551 89
imp 22552 89
imp 569 22553
imp 22554 89
= 621 721
imp 22556 89
all 22557
imp 22558 89
imp 22559 89
imp 720 22560
imp 22561 89
imp 22562 119
imp 22555 22563
all 22564
all 22565
all 22566
spec 734 5 5570
spec 22567 1 22568
spec 732 0 22569
spec 22548 17 22570
spec 22519 51 22571
mp 1203 22572 5570
mp 265 22573 5570
intro 22574
mp 1203 5570 5570
intro 22576
intro 22577
mp 1205 5570 22578
intro 22579
dne 22580
mp 1203 22575 22581
intro 22582
mp 1191 5570 5570
intro 22584
intro 22585
mp 1205 5570 22586
intro 22587
dne 22588
mp 1191 22583 22589
intro 22590
mp 1206 5570 5570
intro 22592
intro 22593
mp 1208 5570 22594
intro 22595
dne 22596
mp 1206 22591 22597
intro 22598
mp 1208 5570 22469
intro 22600
dne 22601
mp 265 22599 22602
intro 22603
mp 1209 22604 5570
mp 8884 5570 22605
intro 22606
gen 22607
mp 1211 5570 22608
intro 22609
dne 22610
mp 8880 5570 22611
intro 22612
gen 22613
mp 1214 5570 22614
intro 22615
dne 22616
intro 22617
gen 22618
gen 22619
mp 1218 22493 22620
intro 22621
imp 15906 89
imp 1466 89
all 22624
imp 22625 89
imp 473 22626
imp 22627 89
imp 9229 22628
imp 22629 89
imp 22630 89
all 22631
imp 22632 89
spec 22631 5 5570
imp 1150 16087
imp 1466 15992
all 22636
imp 16097 16018
all 22638
all 22639
spec 1161 127 5570
spec 22640 17 22641
spec 22637 5 22642
spec 22635 1 22643
mp 1132 22644 5570
mp 1157 22634 22645
intro 22646
mp 22633 5570 22647
intro 22648
gen 22649
mp 1134 5570 22650
intro 22651
dne 22652
mp 22623 5570 22653
intro 22654
gen 22655
mp 1137 18084 22656
intro 22657
dne 22658
mp 1170 5570 22659
intro 22660
imp 206 1762
* 5 0
+ 22663 1
= 22664 17
imp 22665 89
imp 349 22666
imp 22667 89
imp 22668 89
all 22669
imp 22670 89
imp 361 22671
imp 22672 89
imp 22662 22673
imp 22674 89
spec 1168 0 5570
intro 10002
mp 22662 5570 22677
mp 22672 22678 18140
intro 22679
mp 22675 22676 22680
intro 22681
mp 1170 5570 22682
intro 22683
mp 207 22661 22684
intro 22685
dne 22686
gen 22687
gen 22688
mp 1172 22622 22689
intro 22690
mp 943 5570 18176
spec 1151 1 5570
mp 1132 22693 5570
intro 22694
intro 22695
mp 1154 22692 22696
intro 22697
intro 22698
gen 22699
gen 22700
gen 22701
gen 22702
mp 1162 22691 22703
intro 22704
spec 451 1 5570
mp 361 22706 5570
imp 1488 89
all 22708
imp 22709 89
imp 1583 89
all 22711
imp 22712 89
subst 1037 5 208 5570 8875
= 7 183
imp 22715 89
all 22716
imp 22717 89
+ 21158 5
= 22719 142
imp 22720 89
all 22721
imp 22722 89
imp 22723 89
imp 22718 22724
imp 22725 89
imp 22726 89
all 22727
spec 429 1 5570
spec 428 17 22729
+ 9031 1
= 22731 285
imp 22732 89
imp 15556 22733
imp 22734 89
imp 22735 89
all 22736
imp 22737 89
imp 22738 89
all 22739
imp 22740 89
= 7 667
imp 22742 89
all 22743
imp 22744 89
+ 672 1
= 22746 621
imp 22747 89
imp 22745 22748
imp 22749 89
imp 22750 89
all 22751
imp 22752 89
imp 22753 89
all 22754
imp 22755 89
spec 22754 1 5570
imp 690 22721
imp 22758 89
spec 22736 5 5570
mp 690 5570 5570
mp 22720 22761 5570
intro 22762
mp 22759 22760 22763
intro 22764
mp 22738 22757 22765
intro 22766
mp 22756 5570 22767
intro 22768
gen 22769
mp 22722 5570 22770
intro 22771
dne 22772
intro 22773
mp 22723 5570 5570
intro 22775
intro 22776
mp 22725 5570 22777
intro 22778
dne 22779
mp 22723 22774 22780
intro 22781
mp 22718 5570 5570
intro 22783
intro 22784
mp 22725 5570 22785
intro 22786
dne 22787
mp 22718 22782 22788
intro 22789
mp 22726 22790 5570
mp 22741 5570 22791
intro 22792
gen 22793
mp 22728 22730 22794
intro 22795
dne 22796
subst 22713 208 5 22714 22797
mp 22710 5570 22798
intro 22799
gen 22800
mp 211 22707 22801
intro 22802
dne 22803
intro 22804
gen 22805
gen 22806
mp 1141 22705 22807
intro 22808
imp 1242 89
all 22810
imp 22811 89
imp 1125 22812
all 22813
imp 1215 89
all 22815
imp 22816 89
ind 1125
spec 22815 51 5570
spec 320 1 5570
mp 320 22819 22820
intro 22821
mp 22817 22818 22822
imp 21684 89
all 22824
imp 22825 89
spec 22824 1405 5570
s 11418
+ 22828 1
= 22829 20203
imp 22830 89
all 22831
imp 22832 89
+ 20208 11418
= 17 22834
imp 22835 89
all 22836
imp 22837 89
imp 22838 89
imp 22833 22839
imp 22840 89
imp 22841 89
imp 21649 22842
imp 22843 89
imp 22844 89
imp 265 22845
imp 22846 89
imp 22847 89
all 22848
imp 22849 89
imp 22850 89
all 22851
imp 22852 89
imp 1080 22853
s 16868
+ 22855 1
= 22856 906
imp 22857 89
all 22858
imp 22859 89
+ 911 16868
= 17 22861
imp 22862 89
all 22863
imp 22864 89
imp 22865 89
imp 22860 22866
imp 22867 89
imp 22868 89
imp 19980 22869
imp 22870 89
imp 22871 89
imp 265 22872
imp 22873 89
imp 22874 89
all 22875
imp 22876 89
imp 22877 89
all 22878
imp 22879 89
imp 1618 22880
all 22881
spec 934 17 5570
spec 22882 5 22883
spec 22854 1 22884
mp 892 22885 5570
mp 931 22827 22886
intro 22887
mp 22826 5570 22888
intro 22889
gen 22890
mp 1124 5570 22891
intro 22892
dne 22893
intro 22894
gen 22895
mp 22814 22823 22896
gen 22897
mp 1127 22809 22898
intro 22899
imp 3189 89
= 25 51
imp 22902 89
all 22903
imp 22904 89
imp 22905 1762
imp 942 1762
imp 21353 995
imp 22908 89
imp 22909 89
all 22910
imp 22911 89
imp 1599 89
imp 1005 22913
imp 1034 22914
imp 22915 89
imp 22912 22916
imp 22917 89
imp 22918 89
imp 22907 22919
imp 22920 89
imp 22921 89
imp 22906 22922
imp 22923 89
imp 22924 89
all 22925
imp 22926 89
imp 3189 22927
imp 22901 1762
imp 22929 89
imp 22928 22930
imp 22931 89
spec 1118 0 5570
mp 3189 5570 5570
intro 22934
dne 22935
intro 22936
mp 22928 5570 22937
mp 22929 22938 22677
intro 22939
mp 22932 22933 22940
intro 22941
mp 1120 5570 22942
intro 22943
imp 1111 89
all 22945
spec 1029 1 5570
spec 1028 5 22947
imp 993 1305
imp 22949 89
imp 22950 89
all 22951
imp 22952 89
imp 22953 1314
imp 22954 89
imp 22955 89
imp 1859 22956
imp 22957 89
imp 22958 89
imp 941 22959
imp 22960 89
imp 22961 89
all 22962
imp 22963 89
imp 1266 22964
imp 1327 206
imp 22966 89
imp 22965 22967
imp 22968 89
imp 22969 89
all 22970
imp 22971 89
spec 22970 1 5570
mp 1112 5570 18200
mp 1043 5570 5570
intro 22975
dne 22976
intro 22977
mp 1114 22974 22978
intro 22979
mp 1117 22973 22980
intro 22981
mp 22972 5570 22982
intro 22983
gen 22984
mp 22946 22948 22985
intro 22986
dne 22987
mp 1120 5570 22988
intro 22989
mp 22901 22944 22990
intro 22991
dne 22992
gen 22993
gen 22994
mp 1122 22900 22995
intro 22996
imp 3077 89
all 22998
imp 22999 89
spec 1029 5 5570
spec 23000 1 23001
imp 1721 1082
imp 23003 89
imp 23004 89
all 23005
imp 23006 89
imp 1092 1556
imp 1416 23008
imp 23009 89
imp 23007 23010
imp 23011 89
imp 23012 89
imp 1050 23013
imp 23014 89
imp 23015 89
imp 3058 23016
imp 23017 89
imp 23018 89
all 23019
imp 23020 89
imp 23021 89
all 23022
imp 23023 89
imp 1905 89
all 23025
imp 23026 89
imp 1404 1082
imp 23028 89
imp 23029 89
all 23030
imp 23031 89
imp 23032 23010
imp 23033 89
imp 23034 89
imp 1373 23035
imp 23036 89
imp 23037 89
imp 1372 23038
imp 23039 89
imp 23040 89
all 23041
imp 23042 89
spec 23025 5 5570
spec 23041 1 5570
mp 1022 23045 5570
intro 23046
mp 23043 23044 23047
intro 23048
mp 23027 5570 23049
intro 23050
gen 23051
mp 1024 5570 23052
intro 23053
dne 23054
mp 23024 5570 23055
intro 23056
gen 23057
mp 1027 23002 23058
intro 23059
dne 23060
gen 23061
gen 23062
mp 1030 22997 23063
intro 23064
imp 349 23000
all 23066
all 23067
= 7 6
imp 23069 89
all 23070
imp 23071 89
imp 22718 23000
imp 1873 995
imp 23074 89
imp 23075 89
all 23076
imp 23077 89
imp 1005 1883
imp 1840 23079
imp 23080 89
imp 23078 23081
imp 23082 89
imp 23083 89
imp 943 23084
imp 23085 89
imp 23086 89
imp 1858 23087
imp 23088 89
imp 23089 89
all 23090
imp 23091 89
imp 23092 89
all 23093
imp 23094 89
imp 349 23095
all 23096
spec 23097 208 5570
spec 23073 1 23098
spec 107 208 5570
mp 23072 23099 23100
gen 23101
intro 23102
all 23073
imp 23067 23104
all 23105
= 7 0
imp 23107 89
all 23108
imp 23109 89
imp 23110 1028
all 23111
ind 23067
spec 196 1 5570
imp 112 201
imp 269 23115
spec 15575 0 15576
spec 23116 1 23117
mp 23110 23118 5570
mp 112 23119 9999
mp 195 23114 23120
intro 23121
dne 23122
intro 23123
gen 23124
mp 23112 23113 23125
imp 1047 89
imp 939 1762
imp 940 1762
= 64 17
imp 23130 89
imp 20138 23131
imp 23132 89
imp 23133 89
all 23134
imp 23135 89
imp 2471 1011
imp 1004 23137
imp 23138 89
imp 23136 23139
imp 23140 89
imp 23141 89
imp 23129 23142
imp 23143 89
imp 23144 89
imp 23128 23145
imp 23146 89
imp 23147 89
all 23148
imp 23149 89
spec 22998 0 5570
imp 1047 1762
= 64 5
imp 23153 89
imp 20046 23154
imp 23155 89
imp 23156 89
all 23157
imp 23158 89
imp 207 1097
imp 1091 23160
imp 23161 89
imp 23159 23162
imp 23163 89
imp 23164 89
imp 22662 23165
imp 23166 89
imp 23167 89
imp 23152 23168
imp 23169 89
spec 23148 1 5570
mp 23152 5570 22677
imp 21342 309
imp 23173 89
imp 23174 89
imp 265 23175
imp 23176 89
imp 23177 89
all 23178
imp 23179 89
imp 23180 89
all 23181
imp 23182 89
imp 56 89
imp 23183 23184
imp 23185 89
spec 23157 51 5570
spec 320 17 5570
mp 23183 5570 23188
spec 56 1 5570
mp 56 23189 23190
intro 23191
mp 23186 23187 23192
intro 23193
mp 23159 5570 23194
mp 23161 23195 18201
intro 23196
mp 23164 22678 23197
intro 23198
mp 23167 23172 23199
intro 23200
mp 23170 23171 23201
intro 23202
mp 23150 23151 23203
intro 23204
mp 23000 5570 23205
intro 23206
imp 9451 89
all 23208
imp 23209 89
imp 9483 89
all 23211
imp 23212 89
imp 532 23213
spec 23214 1 5570
+ 252 1
= 23216 17
imp 23217 89
all 23218
imp 23219 89
= 7 252
imp 23221 89
all 23222
imp 23223 89
= 184 22126
imp 23225 89
all 23226
imp 23227 89
+ 22126 1
= 23229 5
imp 23230 89
all 23231
imp 23232 89
imp 23233 201
imp 23228 23234
s 55
spec 15575 23236 15576
spec 23235 5 23237
= 208 23236
= 6 1
imp 23240 201
spec 125 208 5570
spec 23241 23236 23242
= 1 252
= 252 1
+ 1 51
spec 15 1 5570
spec 14 51 23247
+ 5 51
= 1 23249
= 23249 1
s 20940
s 16730
= 23253 208
add0 1
law 23255
refl 23252
law 23257
subst 23254 20940 1 23256 23258
addS 1 0
law 23260
subst 23251 23252 208 23259 23261
refl 23246
law 23263
subst 23250 23246 208 23262 23264
= 252 208
refl 23236
law 23267
subst 23266 55 1 23190 23268
subst 23245 208 23246 23265 23269
subst 23245 23246 328 23248 23270
subst 23244 23236 328 23271 23268
subst 23240 23246 328 23248 23265
subst 23240 328 23236 23272 23273
mp 23239 23243 23274
mp 23224 23238 23275
= 1462 17
imp 23277 89
all 23278
imp 23279 89
= 23216 1461
imp 23281 89
all 23282
imp 23283 89
= 23229 10219
imp 23285 89
all 23286
imp 23287 89
= 15981 5
imp 23289 89
all 23290
imp 23291 89
imp 23292 23233
imp 23288 23293
+ 22520 1
= 23295 17
imp 23296 89
all 23297
imp 23298 89
= 23295 5
imp 23300 89
all 23301
imp 23302 89
imp 123 23303
imp 23299 23304
all 23305
spec 140 23236 5570
spec 23306 370 23307
spec 23294 5 23308
= 23229 2012
imp 23310 89
all 23311
imp 23312 89
imp 123 23313
imp 332 23314
imp 1416 23315
= 23229 6562
imp 23317 89
all 23318
imp 23319 89
imp 123 23320
imp 332 23321
imp 1840 23322
all 23323
= 23229 163
imp 23325 89
all 23326
imp 23327 89
imp 123 23328
imp 332 23329
imp 1091 23330
all 23331
all 23332
spec 344 51 5570
spec 23333 127 23334
spec 23324 1 23335
spec 23316 1 23336
imp 939 89
imp 9981 89
imp 23339 1460
spec 351 127 5570
spec 23340 51 23341
mp 23338 23342 5570
mp 1004 23337 23343
subst 12140 0 1 9829 12226
subst 1468 370 0 23345 15295
mp 940 5570 23346
intro 23347
mp 206 23348 10003
intro 23349
mp 8713 10000 23350
mp 361 23344 23351
spec 107 1 5570
mp 107 23352 23353
mp 23284 23309 23354
imp 17592 23292
spec 125 370 5570
spec 23356 5 23357
mp 1093 23358 5570
mp 23280 23355 23359
mp 23220 23276 23360
mp 349 23215 23361
imp 2544 89
all 23363
imp 23364 89
imp 9672 89
all 23366
imp 23367 89
imp 9086 89
all 23369
imp 23370 89
= 412 0
imp 8721 23372
imp 1507 23372
imp 19209 3421
all 23375
all 23376
imp 23377 21839
imp 23378 89
imp 23379 89
imp 265 23380
imp 23381 89
imp 23382 89
all 23383
imp 23384 89
imp 23385 89
all 23386
imp 23387 89
imp 23388 1545
imp 23389 89
imp 23390 89
all 23391
imp 23392 89
imp 23393 8747
imp 23394 89
imp 23395 89
imp 23374 23396
imp 23397 89
imp 23398 89
imp 23373 23399
imp 23400 89
imp 23401 89
all 23402
imp 23403 89
spec 23369 183 5570
= 183 0
imp 2297 23406
imp 1268 23406
imp 19164 2315
all 23409
all 23410
imp 23411 21751
imp 23412 89
imp 23413 89
imp 265 23414
imp 23415 89
imp 23416 89
all 23417
imp 23418 89
imp 23419 89
all 23420
imp 23421 89
= 1405 285
imp 23423 89
imp 23422 23424
imp 23425 89
imp 23426 89
all 23427
imp 23428 89
imp 1311 2342
imp 2281 23430
imp 23431 89
imp 23429 23432
imp 23433 89
imp 23434 89
imp 23408 23435
imp 23436 89
imp 23437 89
imp 23407 23438
imp 23439 89
spec 23402 5 5570
mp 2297 5570 5570
intro 23442
dne 23443
intro 23444
mp 23407 5570 23445
mp 1268 5570 5570
intro 23447
dne 23448
intro 23449
mp 23408 5570 23450
imp 20197 1815
all 23452
all 23453
= 20591 20203
imp 23455 89
all 23456
imp 23457 89
+ 20208 17294
= 17 23459
imp 23460 89
all 23461
imp 23462 89
imp 23463 89
imp 23458 23464
imp 23465 89
imp 23466 89
imp 23454 23467
imp 23468 89
imp 23469 89
imp 265 23470
imp 23471 89
imp 23472 89
all 23473
imp 23474 89
imp 23475 89
all 23476
imp 23477 89
* 11462 5
= 23479 142
imp 23480 89
imp 23478 23481
imp 23482 89
spec 23427 11462 5570
= 19377 19172
imp 23485 89
all 23486
imp 23487 89
+ 19177 19375
= 17 23489
imp 23490 89
all 23491
imp 23492 89
imp 23493 89
imp 23488 23494
imp 23495 89
imp 23496 89
imp 23411 23497
imp 23498 89
imp 23499 89
imp 265 23500
imp 23501 89
imp 23502 89
all 23503
imp 23504 89
imp 23505 89
all 23506
imp 23507 89
imp 2368 23508
spec 19448 17 19449
spec 23509 1 23510
mp 1873 23511 5570
mp 23478 5570 23512
* 862 17
= 23514 1
* 621 64
* 628 9393
= 23517 1
= 23517 2337
refl 23516
law 23520
subst 23519 64 127 5570 23521
subst 23518 10243 142 5570 23522
* 1 1173
= 1 23517
* 1 6562
* 5 16957
= 23527 59
refl 23526
law 23529
subst 23528 6562 1173 16960 23530
spec 16834 5 16835
* 1841 5
* 11488 17
= 23534 1405
refl 23533
law 23536
subst 23535 1841 11462 16840 23537
= 1 23534
spec 11491 5 16850
subst 23539 23533 23516 23540 23537
subst 23518 23533 23479 23538 23541
subst 23518 23479 23526 23532 23542
subst 23518 23526 23524 23531 23543
subst 23525 23516 23524 23544 23521
subst 23515 23526 23524 23531 23532
subst 23515 23524 23516 23545 23546
subst 23515 23516 142 23523 23547
mp 23480 23513 23548
intro 23549
mp 23483 23484 23550
intro 23551
mp 23429 5570 23552
mp 2281 5570 5570
= 2337 0
subst 1499 127 0 5570 12421
mul0 621
law 23557
subst 23555 0 127 23556 23558
= 1 19724
refl 10243
law 23561
subst 23560 10243 142 5570 23562
subst 4134 10243 0 23559 23563
mp 1268 5570 23564
intro 23565
mp 1092 23554 23566
intro 23567
intro 23568
mp 23431 23553 23569
intro 23570
mp 23434 23451 23571
intro 23572
mp 23437 23446 23573
intro 23574
mp 23440 23441 23575
intro 23576
mp 23404 23405 23577
intro 23578
intro 23579
mp 994 5570 5570
intro 23581
intro 23582
mp 23074 5570 23583
intro 23584
dne 23585
mp 994 23580 23586
intro 23587
mp 1873 5570 5570
intro 23589
intro 23590
mp 23074 5570 23591
intro 23592
dne 23593
mp 1873 23588 23594
intro 23595
mp 23075 23596 5570
mp 23371 5570 23597
intro 23598
gen 23599
mp 23077 5570 23600
intro 23601
dne 23602
intro 23603
mp 23080 5570 5570
intro 23605
intro 23606
mp 23082 5570 23607
intro 23608
dne 23609
mp 23080 23604 23610
intro 23611
mp 23078 5570 5570
intro 23613
intro 23614
mp 23082 5570 23615
intro 23616
dne 23617
mp 23078 23612 23618
intro 23619
mp 23083 5570 5570
intro 23621
intro 23622
mp 23085 5570 23623
intro 23624
dne 23625
mp 23083 23620 23626
intro 23627
mp 23085 5570 18863
intro 23629
dne 23630
mp 943 23628 23631
intro 23632
mp 23086 5570 5570
intro 23634
intro 23635
mp 23088 5570 23636
intro 23637
dne 23638
mp 23086 23633 23639
intro 23640
mp 1858 5570 5570
intro 23642
intro 23643
mp 23088 5570 23644
intro 23645
dne 23646
mp 1858 23641 23647
intro 23648
mp 23089 23649 5570
mp 23368 5570 23650
intro 23651
gen 23652
mp 23091 5570 23653
intro 23654
dne 23655
mp 23365 5570 23656
intro 23657
gen 23658
mp 23094 23362 23659
intro 23660
dne 23661
mp 23210 5570 23662
intro 23663
gen 23664
mp 1095 5570 23665
intro 23666
dne 23667
mp 23000 5570 23668
intro 23669
mp 1097 23207 23670
intro 23671
dne 23672
mp 23000 5570 23673
intro 23674
mp 206 5570 5570
intro 23676
dne 23677
intro 23678
intro 23679
mp 23161 23195 23680
intro 23681
mp 23164 22678 23682
intro 23683
mp 23167 23172 23684
intro 23685
mp 23170 23171 23686
intro 23687
mp 23150 23151 23688
intro 23689
mp 23000 5570 23690
intro 23691
mp 207 23675 23692
intro 23693
dne 23694
mp 23000 5570 23695
intro 23696
intro 9802
mp 23161 23195 23698
intro 23699
mp 23164 22678 23700
intro 23701
mp 23167 23172 23702
intro 23703
mp 23170 23171 23704
intro 23705
mp 23150 23151 23706
intro 23707
mp 23000 5570 23708
intro 23709
mp 23127 23697 23710
intro 23711
dne 23712
intro 23713
imp 1145 23213
spec 23715 1 5570
imp 136 201
imp 844 23717
spec 15575 5 15576
spec 23718 17 23719
mp 349 23720 5570
= 769 6
imp 23722 89
all 23723
imp 23724 89
imp 23725 136
spec 247 5 5570
spec 23726 17 23727
mp 690 23728 5570
mp 488 23721 23729
mp 532 23716 23730
intro 23731
gen 23732
mp 23097 23714 23733
intro 23734
gen 23735
intro 23736
gen 23737
mp 23106 23126 23738
mp 23068 23103 23739
gen 23740
mp 1030 23065 23741
intro 23742
s 15101
+ 23744 1
= 23745 20203
imp 23746 89
all 23747
imp 23748 89
+ 20208 15101
= 17 23750
imp 23751 89
all 23752
imp 23753 89
imp 23754 89
imp 23749 23755
imp 23756 89
imp 23757 89
imp 21649 23758
imp 23759 89
imp 23760 89
imp 265 23761
imp 23762 89
imp 23763 89
all 23764
imp 23765 89
imp 23766 89
all 23767
imp 23768 89
s 15198
+ 23770 1
= 23771 19172
imp 23772 89
all 23773
imp 23774 89
+ 19177 15198
= 17 23776
imp 23777 89
all 23778
imp 23779 89
imp 23780 89
imp 23775 23781
imp 23782 89
imp 23783 89
imp 21738 23784
imp 23785 89
imp 23786 89
imp 265 23787
imp 23788 89
imp 23789 89
all 23790
imp 23791 89
imp 23792 89
all 23793
imp 23794 89
= 7 490
imp 23796 89
all 23797
imp 23798 89
* 1 490
+ 23800 5
= 621 23801
imp 23802 89
all 23803
imp 23804 89
imp 23805 89
imp 23799 23806
imp 23807 89
imp 23808 284
imp 19164 23809
all 23810
all 23811
imp 23812 89
imp 23783 23813
imp 23814 89
imp 23815 89
all 23816
imp 23817 89
imp 23818 89
all 23819
imp 637 284
imp 19209 23821
all 23822
all 23823
imp 23824 89
imp 21838 23825
imp 23826 89
imp 23827 89
all 23828
imp 23829 89
imp 23830 89
all 23831
imp 23832 89
= 827 796
imp 23834 89
all 23835
imp 23836 89
imp 23837 89
imp 793 23838
imp 23839 89
imp 23840 284
imp 787 23841
all 23842
all 23843
imp 23844 89
imp 783 23845
imp 23846 89
imp 23847 89
all 23848
imp 23849 89
imp 23850 89
all 23851
imp 23852 89
all 23853
all 23854
spec 819 5 5570
spec 23855 1 23856
spec 817 412 23857
spec 23833 2198 23858
* 621 794
s 23860
+ 23861 1
= 23862 19218
imp 23863 89
all 23864
imp 23865 89
+ 19223 23860
= 17 23867
imp 23868 89
all 23869
imp 23870 89
imp 23871 89
imp 23866 23872
imp 23873 89
imp 23874 89
imp 21826 23875
imp 23876 89
imp 23877 89
imp 265 23878
imp 23879 89
imp 23880 89
all 23881
imp 23882 89
imp 23883 89
all 23884
imp 23885 89
imp 19254 1815
all 23887
all 23888
* 628 827
s 23890
+ 23891 1
= 23892 19260
imp 23893 89
all 23894
imp 23895 89
+ 19265 23890
= 17 23897
imp 23898 89
all 23899
imp 23900 89
imp 23901 89
imp 23896 23902
imp 23903 89
imp 23904 89
imp 23889 23905
imp 23906 89
imp 23907 89
imp 265 23908
imp 23909 89
imp 23910 89
all 23911
imp 23912 89
imp 23913 89
all 23914
imp 23915 89
= 127 258
imp 23917 89
all 23918
imp 23919 89
imp 23920 89
imp 256 23921
imp 23922 89
= 285 1382
imp 23924 89
all 23925
imp 23926 89
imp 23927 89
imp 1381 23928
imp 23929 89
imp 22063 23930
imp 19209 23931
all 23932
all 23933
= 127 23867
imp 23935 89
all 23936
imp 23937 89
imp 23938 89
imp 23866 23939
imp 23940 89
imp 23941 89
imp 23934 23942
imp 23943 89
imp 23944 89
imp 23923 23945
imp 23946 89
imp 23947 89
all 23948
imp 23949 89
spec 23914 5 5570
spec 23948 1 5570
= 250 22520
imp 23953 89
all 23954
imp 23955 89
+ 22525 51
= 142 23957
imp 23958 89
all 23959
imp 23960 89
imp 23961 89
imp 23956 23962
imp 23963 89
= 328 893
imp 23965 89
all 23966
imp 23967 89
= 328 1516
imp 23969 89
all 23970
imp 23971 89
* 51 142
s 23973
= 7 23974
imp 23975 89
all 23976
imp 23977 89
* 1 23974
+ 23979 5
= 285 23980
imp 23981 89
all 23982
imp 23983 89
imp 23984 89
imp 23978 23985
imp 23986 89
imp 23987 22517
imp 23972 23988
spec 23811 0 5570
spec 23989 51 23990
spec 356 285 5570
mp 23968 23991 23992
mp 23964 23993 5570
mp 265 5570 23994
= 5 628
imp 23996 89
* 289 285
s 23998
= 950 23999
imp 24000 89
all 24001
imp 24002 89
* 1 23999
+ 24004 948
= 621 24005
imp 24006 89
all 24007
imp 24008 89
imp 24009 89
imp 24003 24010
imp 24011 89
+ 289 1
= 24013 2874
imp 24014 89
all 24015
imp 24016 89
+ 22183 1
= 24018 3193
imp 24019 89
all 24020
imp 24021 89
* 22183 621
s 24023
= 7 24024
imp 24025 89
all 24026
imp 24027 89
* 1 24024
+ 24029 5
= 628 24030
imp 24031 89
all 24032
imp 24033 89
imp 24034 89
imp 24028 24035
imp 24036 89
* 22183 142
s 24038
= 7 24039
imp 24040 89
all 24041
imp 24042 89
* 1 24039
+ 24044 5
= 285 24045
imp 24046 89
all 24047
imp 24048 89
imp 24049 89
imp 24043 24050
imp 24051 89
imp 24037 24052
imp 24022 24053
imp 803 23808
imp 19254 24055
all 24056
spec 24057 6 5570
spec 24054 17188 24058
= 24018 6
imp 24060 89
all 24061
imp 24062 89
imp 15572 24063
spec 190 6 5570
spec 24064 628 24065
mp 1273 24066 5570
mp 24017 24059 24067
* 412 621
s 24069
= 7 24070
imp 24071 89
all 24072
imp 24073 89
* 1 24070
+ 24075 5
= 628 24076
imp 24077 89
all 24078
imp 24079 89
imp 24080 89
imp 24074 24081
imp 24082 89
= 1377 24024
imp 24084 89
all 24085
imp 24086 89
+ 24029 1375
= 628 24088
imp 24089 89
all 24090
imp 24091 89
imp 24092 89
imp 24087 24093
imp 24094 89
imp 24083 24095
imp 16242 24096
* 289 628
s 24098
= 1802 24099
imp 24100 89
all 24101
imp 24102 89
* 1 24099
+ 24104 1800
= 794 24105
imp 24106 89
all 24107
imp 24108 89
imp 24109 89
imp 24103 24110
imp 24111 89
imp 803 24112
imp 2869 24113
all 24114
spec 24115 5 5570
spec 24097 1 24116
mp 1273 24117 5570
all 24057
imp 19297 837
all 24120
all 24121
= 769 3193
imp 24123 89
all 24124
imp 24125 89
imp 728 24083
imp 24126 24127
imp 24122 24128
= 184 3592
imp 24130 89
all 24131
imp 24132 89
* 183 827
s 24134
= 7 24135
imp 24136 89
all 24137
imp 24138 89
* 1 24135
+ 24140 5
= 1374 24141
imp 24142 89
all 24143
imp 24144 89
imp 24145 89
imp 24139 24146
imp 24147 89
imp 24148 803
imp 24133 24149
all 24150
all 24151
imp 23808 803
imp 19254 24153
imp 24152 24154
all 24155
* 183 1374
s 24157
= 7 24158
imp 24159 89
all 24160
imp 24161 89
* 1 24158
+ 24163 5
= 1799 24164
imp 24165 89
all 24166
imp 24167 89
imp 24168 89
imp 24162 24169
imp 24170 89
imp 24171 836
imp 620 24172
all 24173
all 24174
imp 637 836
imp 844 24176
imp 24175 24177
all 24178
all 24179
* 183 1799
s 24181
= 7 24182
imp 24183 89
all 24184
imp 24185 89
* 1 24182
+ 24187 5
= 2299 24188
imp 24189 89
all 24190
imp 24191 89
imp 24192 89
imp 24186 24193
imp 24194 89
= 1374 630
imp 24196 89
all 24197
imp 24198 89
imp 24199 89
imp 627 24200
imp 24201 89
imp 24195 24202
imp 620 24203
all 24204
all 24205
= 794 747
imp 24207 89
all 24208
imp 24209 89
imp 24210 89
imp 745 24211
imp 24212 89
imp 24213 24148
imp 844 24214
imp 24206 24215
all 24216
all 24217
all 24218
* 183 2299
s 24220
= 7 24221
imp 24222 89
all 24223
imp 24224 89
* 1 24221
+ 24226 5
= 2655 24227
imp 24228 89
all 24229
imp 24230 89
imp 24231 89
imp 24225 24232
imp 24233 89
imp 24234 637
imp 620 24235
all 24236
all 24237
imp 851 24171
imp 844 24239
imp 24238 24240
all 24241
all 24242
all 24243
all 24244
= 2728 829
imp 24246 89
all 24247
imp 24248 89
imp 24249 89
imp 826 24250
imp 24251 89
imp 24252 637
imp 620 24253
all 24254
all 24255
= 2299 630
imp 24257 89
all 24258
imp 24259 89
imp 24260 89
imp 627 24261
imp 24262 89
imp 851 24263
imp 844 24264
imp 24256 24265
all 24266
all 24267
all 24268
all 24269
all 24270
spec 860 285 5570
spec 24271 142 24272
spec 24245 127 24273
spec 24219 17 24274
spec 24180 1516 24275
spec 24156 5 24276
spec 24129 1 24277
mp 24119 24278 5570
mp 19164 24279 5570
mp 284 24280 5570
mp 23808 24118 24281
mp 24012 24068 24282
intro 24283
= 25 794
imp 24285 89
all 24286
imp 24287 89
imp 1469 15572
imp 136 24289
spec 225 5 5570
spec 24290 628 24291
spec 23726 628 23727
mp 19164 24293 5570
mp 24288 24292 24294
mp 23997 24295 5570
mp 1273 24284 24296
mp 962 5570 24297
intro 24298
* 17 1374
s 24300
+ 24301 1
s 6
* 24303 142
s 24304
= 24302 24305
imp 24306 89
all 24307
imp 24308 89
* 1 24305
+ 24310 24300
= 285 24311
imp 24312 89
all 24313
imp 24314 89
imp 24315 89
imp 24309 24316
imp 24317 89
subst 1037 5 628 5570 8875
* 19301 142
s 24320
= 1377 24321
imp 24322 89
all 24323
imp 24324 89
* 1 24321
+ 24326 1375
= 285 24327
imp 24328 89
all 24329
imp 24330 89
imp 24331 89
imp 24325 24332
imp 24333 89
* 2874 127
s 24335
= 7 24336
imp 24337 89
all 24338
imp 24339 89
* 1 24336
+ 24341 5
= 142 24342
imp 24343 89
all 24344
imp 24345 89
imp 24346 89
imp 24340 24347
imp 24348 89
= 2873 24336
imp 24350 89
all 24351
imp 24352 89
+ 24341 628
= 142 24354
imp 24355 89
all 24356
imp 24357 89
imp 24358 89
imp 24353 24359
imp 24360 89
* 3193 142
s 24362
= 3712 24363
imp 24364 89
all 24365
imp 24366 89
* 1 24363
+ 24368 794
= 285 24369
imp 24370 89
all 24371
imp 24372 89
imp 24373 89
imp 24367 24374
imp 24375 89
= 7 24363
imp 24377 89
all 24378
imp 24379 89
+ 24368 5
= 285 24381
imp 24382 89
all 24383
imp 24384 89
imp 24385 89
imp 24380 24386
imp 24387 89
imp 24388 5870
imp 24376 24389
* 2748 285
s 24391
= 184 24392
imp 24393 89
all 24394
imp 24395 89
* 1 24392
+ 24397 17
= 621 24398
imp 24399 89
all 24400
imp 24401 89
imp 24402 89
imp 24396 24403
imp 24404 89
= 7 24392
imp 24406 89
all 24407
imp 24408 89
+ 24397 5
= 621 24410
imp 24411 89
all 24412
imp 24413 89
imp 24414 89
imp 24409 24415
imp 24416 89
imp 24417 119
imp 24405 24418
all 24419
= 184 24070
imp 24421 89
all 24422
imp 24423 89
+ 24075 17
= 628 24425
imp 24426 89
all 24427
imp 24428 89
imp 24429 89
imp 24424 24430
imp 24431 89
imp 24083 119
imp 24432 24433
all 24434
all 24435
= 794 571
imp 24437 89
all 24438
imp 24439 89
imp 24440 89
imp 569 24441
imp 24442 89
= 794 721
imp 24444 89
all 24445
imp 24446 89
imp 24447 89
imp 720 24448
imp 24449 89
imp 24450 119
imp 24443 24451
all 24452
all 24453
all 24454
spec 734 127 5570
spec 24455 17 24456
spec 24436 628 24457
spec 24420 621 24458
spec 24390 1 24459
* 2874 285
s 24461
= 2873 24462
imp 24463 89
all 24464
imp 24465 89
* 1 24462
+ 24467 628
= 621 24468
imp 24469 89
all 24470
imp 24471 89
imp 24472 89
imp 24466 24473
imp 24474 89
= 3712 2874
imp 24476 89
all 24477
imp 24478 89
= 3194 3193
imp 24480 89
all 24481
imp 24482 89
* 3193 621
s 24484
= 7 24485
imp 24486 89
all 24487
imp 24488 89
* 1 24485
+ 24490 5
= 628 24491
imp 24492 89
all 24493
imp 24494 89
imp 24495 89
imp 24489 24496
imp 24497 89
imp 24498 24388
imp 24483 24499
spec 24057 628 5570
spec 24500 621 24501
spec 107 1516 5570
mp 24479 24502 24503
mp 24475 24504 5570
mp 24361 24460 24505
= 184 534
imp 24507 89
all 24508
imp 24509 89
* 1 534
+ 24511 17
= 285 24512
imp 24513 89
all 24514
imp 24515 89
imp 24516 89
imp 24510 24517
imp 24518 89
subst 24519 5 628 5570 5570
mp 24349 24506 24520
subst 24334 621 1 24521 5570
subst 24318 628 5 24319 24522
mp 962 5570 24523
intro 24524
mp 23997 24299 24525
intro 24526
dne 24527
intro 24528
intro 24529
gen 24530
gen 24531
mp 21738 5570 24532
mp 23783 24533 5570
intro 24534
mp 23786 23995 24535
intro 24536
mp 23789 23952 24537
intro 24538
mp 23950 23951 24539
intro 24540
intro 24541
mp 23812 5570 5570
intro 24543
intro 24544
mp 23814 5570 24545
intro 24546
dne 24547
mp 23812 24542 24548
intro 24549
mp 23783 5570 5570
intro 24551
intro 24552
mp 23814 5570 24553
intro 24554
dne 24555
mp 23783 24550 24556
intro 24557
mp 23815 24558 5570
mp 23916 5570 24559
intro 24560
gen 24561
mp 23817 5570 24562
intro 24563
dne 24564
mp 23886 5570 24565
intro 24566
gen 24567
mp 23820 23859 24568
intro 24569
dne 24570
intro 24571
mp 783 5570 5570
intro 24573
intro 24574
mp 882 5570 24575
intro 24576
dne 24577
mp 783 24572 24578
intro 24579
mp 880 5570 5570
intro 24581
intro 24582
mp 882 5570 24583
intro 24584
dne 24585
mp 880 24580 24586
intro 24587
mp 883 5570 5570
intro 24589
intro 24590
mp 885 5570 24591
intro 24592
dne 24593
mp 883 24588 24594
intro 24595
mp 885 5570 22469
intro 24597
dne 24598
mp 265 24596 24599
intro 24600
mp 886 24601 5570
mp 23795 5570 24602
intro 24603
gen 24604
mp 888 5570 24605
intro 24606
dne 24607
mp 23769 5570 24608
intro 24609
gen 24610
mp 891 5570 24611
intro 24612
dne 24613
intro 24614
gen 24615
gen 24616
gen 24617
mp 935 23743 24618
intro 24619
* 412 628
s 24621
= 7 24622
imp 24623 89
all 24624
imp 24625 89
* 1 24622
+ 24627 5
= 794 24628
imp 24629 89
all 24630
imp 24631 89
imp 24632 89
imp 24626 24633
imp 24634 89
imp 24635 89
all 24636
imp 836 89
all 24638
imp 24639 89
= 1374 277
imp 24641 89
all 24642
imp 24643 89
imp 24644 89
imp 275 24645
imp 24646 89
imp 24647 89
all 24648
imp 24649 89
all 24650
spec 449 621 5570
spec 24651 285 24652
spec 24640 5 24653
= 184 24622
imp 24655 89
all 24656
imp 24657 89
+ 24627 17
= 794 24659
imp 24660 89
all 24661
imp 24662 89
imp 24663 89
imp 24658 24664
imp 24665 89
* 322 794
s 24667
= 7 24668
imp 24669 89
all 24670
imp 24671 89
* 1 24668
+ 24673 5
= 827 24674
imp 24675 89
all 24676
imp 24677 89
imp 24678 89
imp 24672 24679
imp 24680 89
* 322 621
s 24682
= 184 24683
imp 24684 89
all 24685
imp 24686 89
* 1 24683
+ 24688 17
= 628 24689
imp 24690 89
all 24691
imp 24692 89
imp 24693 89
imp 24687 24694
imp 24695 89
= 7 24683
imp 24697 89
all 24698
imp 24699 89
+ 24688 5
= 628 24701
imp 24702 89
all 24703
imp 24704 89
imp 24705 89
imp 24700 24706
imp 24707 89
imp 24708 119
imp 24696 24709
* 667 628
s 24711
= 184 24712
imp 24713 89
all 24714
imp 24715 89
* 1 24712
+ 24717 17
= 794 24718
imp 24719 89
all 24720
imp 24721 89
imp 24722 89
imp 24716 24723
imp 24724 89
= 7 24712
imp 24726 89
all 24727
imp 24728 89
+ 24717 5
= 794 24730
imp 24731 89
all 24732
imp 24733 89
imp 24734 89
imp 24729 24735
imp 24736 89
imp 24737 119
imp 24725 24738
all 24739
* 412 794
s 24741
= 184 24742
imp 24743 89
all 24744
imp 24745 89
* 1 24742
+ 24747 17
= 827 24748
imp 24749 89
all 24750
imp 24751 89
imp 24752 89
imp 24746 24753
imp 24754 89
= 7 24742
imp 24756 89
all 24757
imp 24758 89
+ 24747 5
= 827 24760
imp 24761 89
all 24762
imp 24763 89
imp 24764 89
imp 24759 24765
imp 24766 89
imp 24767 119
imp 24755 24768
all 24769
all 24770
= 1374 571
imp 24772 89
all 24773
imp 24774 89
imp 24775 89
imp 569 24776
imp 24777 89
= 1374 721
imp 24779 89
all 24780
imp 24781 89
imp 24782 89
imp 720 24783
imp 24784 89
imp 24785 119
imp 24778 24786
all 24787
all 24788
all 24789
spec 734 285 5570
spec 24790 142 24791
spec 24771 17 24792
spec 24740 1 24793
spec 24710 5 24794
= 769 142
imp 24796 89
all 24797
imp 24798 89
= 323 285
imp 24800 89
all 24801
imp 24802 89
imp 24681 24708
imp 24803 24804
imp 787 24149
all 24806
spec 24807 17 5570
spec 24805 1 24808
mp 24799 24809 5570
mp 24635 24810 5570
mp 22182 24795 24811
mp 22357 24812 5570
subst 24681 1 5 24813 5570
mp 24666 5570 24814
intro 24815
gen 24816
mp 24637 24654 24817
intro 24818
dne 24819
intro 24820
intro 24821
intro 24822
gen 24823
gen 24824
gen 24825
gen 24826
gen 24827
gen 24828
gen 24829
mp 861 24620 24830
intro 24831
imp 477 397
imp 361 24833
all 24834
+ 285 17
+ 24836 1
= 24837 5
imp 24838 89
all 24839
imp 24840 89
imp 24841 89
imp 24835 24842
imp 24843 89
imp 24844 89
imp 361 24845
imp 24846 89
imp 24847 89
all 24848
+ 10537 1
= 24850 5
imp 24851 89
all 24852
imp 24853 89
imp 24854 89
imp 400 24855
imp 24856 89
imp 24857 89
imp 361 24858
imp 24859 89
imp 24860 89
all 24861
imp 24862 89
spec 410 128 5570
spec 24863 5 24864
imp 836 284
imp 947 24866
all 24867
all 24868
imp 24869 89
imp 1348 24870
imp 24871 89
imp 24872 89
all 24873
imp 24874 89
imp 24875 89
all 24876
imp 24877 89
imp 803 754
imp 787 24879
all 24880
all 24881
imp 24882 89
all 24883
imp 18395 397
imp 361 24885
all 24886
imp 836 754
imp 947 24888
all 24889
all 24890
imp 24891 89
all 24892
imp 24893 89
imp 21130 24894
imp 24887 24895
imp 361 24896
imp 24148 754
imp 620 24898
all 24899
all 24900
imp 24901 89
all 24902
imp 24903 89
imp 18500 24904
imp 400 24905
imp 361 24906
all 24907
= 1799 630
imp 24909 89
all 24910
imp 24911 89
imp 24912 89
imp 627 24913
imp 24914 89
imp 24915 754
imp 620 24916
all 24917
all 24918
imp 24919 89
all 24920
imp 24921 89
imp 22228 24922
imp 400 24923
imp 361 24924
all 24925
all 24926
spec 767 142 5570
spec 24927 127 24928
spec 24908 17 24929
spec 24897 1 24930
mp 361 24931 5570
mp 24835 24932 5570
= 1367 24836
imp 24934 89
all 24935
imp 24936 89
= 1792 10537
imp 24938 89
all 24939
imp 24940 89
imp 24854 21130
imp 24941 24942
imp 123 18500
imp 18464 24944
all 24945
spec 140 142 5570
spec 24946 17558 24947
spec 24943 1 24948
= 17558 17558
spec 24935 5 5570
refl 17558
law 24952
mp 24950 24951 24953
intro 24954
mp 24937 24949 24955
mp 24841 24956 5570
mp 9981 24933 24957
imp 24148 284
imp 1273 24959
all 24960
all 24961
imp 24962 89
imp 3826 24963
imp 24964 89
imp 24965 89
all 24966
imp 24967 89
imp 24968 89
all 24969
imp 24970 89
* 667 127
s 24972
= 323 24973
imp 24974 89
all 24975
imp 24976 89
* 1 24973
+ 24978 142
= 5 24979
imp 24980 89
all 24981
imp 24982 89
imp 24983 89
imp 24977 24984
imp 24985 89
= 142 23801
imp 24987 89
all 24988
imp 24989 89
imp 24990 89
imp 23799 24991
imp 24992 89
= 127 23801
imp 24994 89
all 24995
imp 24996 89
imp 24997 89
imp 23799 24998
imp 24999 89
imp 24993 25000
imp 947 25001
all 25002
all 25003
imp 25004 89
imp 24986 25005
imp 25006 89
imp 25007 89
all 25008
imp 18395 525
imp 361 25010
all 25011
imp 21134 606
imp 361 25013
all 25014
* 893 142
s 25016
= 184 25017
imp 25018 89
all 25019
imp 25020 89
* 1 25017
+ 25022 17
= 5 25023
imp 25024 89
all 25025
imp 25026 89
imp 25027 89
imp 25021 25028
imp 25029 89
= 285 630
imp 25031 89
all 25032
imp 25033 89
imp 25034 89
imp 627 25035
imp 25036 89
imp 25037 644
imp 1273 25038
all 25039
all 25040
imp 25041 89
imp 25030 25042
imp 25043 89
imp 25044 89
all 25045
imp 25046 89
imp 393 25047
imp 25015 25048
imp 602 25049
imp 393 481
imp 361 25051
all 25052
= 5 22350
imp 25054 89
all 25055
imp 25056 89
imp 25057 89
imp 22349 25058
imp 25059 89
= 621 796
imp 25061 89
all 25062
imp 25063 89
imp 25064 89
imp 793 25065
imp 25066 89
= 127 796
imp 25068 89
all 25069
imp 25070 89
imp 25071 89
imp 793 25072
imp 25073 89
imp 25067 25074
imp 620 25075
all 25076
all 25077
imp 25078 89
imp 25060 25079
imp 25080 89
imp 25081 89
all 25082
imp 25083 89
imp 477 25084
imp 25053 25085
imp 473 25086
all 25087
spec 660 1 5570
spec 659 5 25089
spec 25088 127 25090
spec 25050 17 25091
mp 332 25092 5570
mp 25012 25093 5570
= 24850 17
imp 25095 89
all 25096
imp 25097 89
= 128 10537
imp 25099 89
all 25100
imp 25101 89
+ 628 142
= 143 25103
imp 25104 89
all 25105
imp 25106 89
+ 25103 1
= 25108 5
imp 25109 89
all 25110
imp 25111 89
imp 25112 739
imp 25107 25113
spec 9984 24836 9985
spec 25114 5 25115
+ 17 285
= 25117 24836
spec 25100 285 5570
spec 17215 285 17216
mp 25118 25119 25120
intro 25121
mp 25102 25116 25122
mp 25098 25123 5570
mp 132 25094 25124
imp 24171 284
imp 1512 25126
all 25127
all 25128
imp 25129 89
imp 3114 25130
imp 25131 89
imp 25132 89
all 25133
imp 25134 89
imp 25135 89
all 25136
imp 25137 89
spec 25136 1 5570
imp 836 25000
imp 947 25140
all 25141
all 25142
imp 25143 89
imp 24986 25144
imp 25145 89
spec 24966 17 5570
mp 24986 5570 5570
= 285 24076
imp 25149 89
all 25150
imp 25151 89
imp 25152 89
imp 24074 25153
imp 25154 89
= 142 24076
imp 25156 89
all 25157
imp 25158 89
imp 25159 89
imp 24074 25160
imp 25161 89
imp 25155 25162
imp 16222 25163
= 285 796
imp 25165 89
all 25166
imp 25167 89
imp 25168 89
imp 793 25169
imp 25170 89
imp 25067 25171
imp 1512 25172
all 25173
spec 25174 5 5570
spec 25164 1 25175
mp 947 25176 5570
* 412 827
s 25178
= 7 25179
imp 25180 89
all 25181
imp 25182 89
* 1 25179
+ 25184 5
= 1374 25185
imp 25186 89
all 25187
imp 25188 89
imp 25189 89
imp 25183 25190
imp 25191 89
imp 25192 25155
imp 16222 25193
imp 24171 25067
imp 1512 25195
all 25196
spec 25197 5 5570
spec 25194 1 25198
mp 947 25199 5570
mp 836 25200 5570
mp 24993 25177 25201
intro 25202
intro 25203
gen 25204
gen 25205
mp 25143 25148 25206
intro 25207
mp 25146 25147 25208
intro 25209
mp 24968 25139 25210
intro 25211
intro 25212
mp 25004 5570 5570
intro 25214
intro 25215
mp 25006 5570 25216
intro 25217
dne 25218
mp 25004 25213 25219
intro 25220
intro 25148
intro 25222
mp 25006 5570 25223
intro 25224
dne 25225
mp 24986 25221 25226
intro 25227
mp 25007 25228 5570
mp 25138 5570 25229
intro 25230
gen 25231
mp 25009 25125 25232
intro 25233
dne 25234
mp 24971 5570 25235
intro 25236
gen 25237
mp 24884 24958 25238
intro 25239
dne 25240
intro 25241
mp 24841 5570 5570
intro 25243
intro 25244
mp 24843 5570 25245
intro 25246
dne 25247
mp 24841 25242 25248
intro 25249
mp 24835 5570 5570
intro 25251
intro 25252
mp 24843 5570 25253
intro 25254
dne 25255
mp 24835 25250 25256
intro 25257
mp 24844 5570 5570
intro 25259
intro 25260
mp 24846 5570 25261
intro 25262
dne 25263
mp 24844 25258 25264
intro 25265
mp 361 5570 5570
intro 25267
intro 25268
mp 24846 5570 25269
intro 25270
dne 25271
mp 361 25266 25272
intro 25273
mp 24847 25274 5570
mp 24878 5570 25275
intro 25276
gen 25277
mp 24849 24865 25278
intro 25279
dne 25280
gen 25281
gen 25282
gen 25283
gen 25284
mp 820 24832 25285
intro 25286
imp 803 25000
imp 2132 25288
all 25289
all 25290
imp 25291 89
all 25292
imp 25293 89
imp 393 25294
all 25295
spec 25295 5 5570
mp 15437 25297 15463
intro 25298
= 184 322
imp 25300 89
all 25301
imp 25302 89
imp 25303 25288
all 25304
all 25305
imp 25306 89
all 25307
imp 25308 89
imp 532 25309
imp 25295 25310
all 25311
= 2 17
imp 25313 89
all 25314
imp 25315 89
imp 269 755
all 25317
all 25318
imp 25319 89
all 25320
imp 25321 89
imp 25316 25322
ind 25295
= 0 277
imp 25325 89
all 25326
imp 25327 89
imp 25328 89
imp 275 25329
imp 25330 89
imp 23808 25331
imp 269 25332
all 25333
all 25334
spec 25320 0 5570
= 184 17
imp 25337 89
all 25338
imp 25339 89
spec 196 5 5570
= 769 0
imp 25342 89
all 25343
imp 25344 89
imp 112 15572
imp 25345 25346
spec 22237 0 22238
spec 25347 5 25348
mp 269 25349 5570
spec 112 5 5570
mp 25316 25350 25351
mp 25340 25341 25352
intro 25353
dne 25354
intro 25355
intro 25356
gen 25357
gen 25358
mp 25335 25336 25359
intro 25360
intro 25361
mp 25323 25324 25362
mp 393 5570 5570
= 184 667
imp 25365 89
all 25366
imp 25367 89
imp 836 644
imp 25368 25369
all 25370
all 25371
imp 25372 89
all 25373
imp 25374 89
imp 24083 89
all 25376
imp 803 89
all 25378
imp 25379 89
= 827 277
imp 25381 89
all 25382
imp 25383 89
imp 25384 89
imp 275 25385
imp 25386 89
imp 25387 89
all 25388
imp 25389 89
all 25390
spec 449 285 5570
spec 25391 142 25392
spec 25380 5 25393
imp 24148 25074
imp 897 25395
all 25396
all 25397
imp 25398 89
all 25399
imp 25400 89
* 322 285
s 25402
= 184 25403
imp 25404 89
all 25405
imp 25406 89
* 1 25403
+ 25408 17
= 5 25409
imp 25410 89
all 25411
imp 25412 89
imp 25413 89
imp 25407 25414
imp 25415 89
imp 25171 25074
imp 787 25417
all 25418
all 25419
imp 25420 89
imp 25416 25421
imp 25422 89
imp 25423 89
all 25424
imp 18395 2183
imp 361 25426
all 25427
* 667 621
s 25429
= 184 25430
imp 25431 89
all 25432
imp 25433 89
* 1 25430
+ 25435 17
= 5 25436
imp 25437 89
all 25438
imp 25439 89
imp 25440 89
imp 25434 25441
imp 25442 89
= 621 829
imp 25444 89
all 25445
imp 25446 89
imp 25447 89
imp 826 25448
imp 25449 89
= 127 829
imp 25451 89
all 25452
imp 25453 89
imp 25454 89
imp 826 25455
imp 25456 89
imp 25450 25457
imp 947 25458
all 25459
all 25460
imp 25461 89
imp 25443 25462
imp 25463 89
imp 25464 89
all 25465
imp 25466 89
imp 18395 25467
imp 25428 25468
imp 2905 25469
imp 393 2561
imp 361 25471
all 25472
= 5 24659
imp 25474 89
all 25475
imp 25476 89
imp 25477 89
imp 24658 25478
imp 25479 89
= 628 24141
imp 25481 89
all 25482
imp 25483 89
imp 25484 89
imp 24139 25485
imp 25486 89
= 127 24141
imp 25488 89
all 25489
imp 25490 89
imp 25491 89
imp 24139 25492
imp 25493 89
imp 25487 25494
imp 620 25495
all 25496
all 25497
imp 25498 89
imp 25480 25499
imp 25500 89
imp 25501 89
all 25502
imp 25503 89
imp 21134 25504
imp 25473 25505
imp 3744 25506
all 25507
= 794 630
imp 25509 89
all 25510
imp 25511 89
imp 25512 89
imp 627 25513
imp 25514 89
imp 25515 644
imp 620 25516
all 25517
all 25518
imp 25519 89
imp 616 25520
imp 25521 89
imp 25522 89
all 25523
imp 25524 89
imp 393 25525
imp 609 25526
imp 602 25527
all 25528
all 25529
spec 660 5 5570
spec 25530 127 25531
spec 25508 17 25532
spec 25470 1 25533
mp 473 25534 5570
= 8 628
imp 25536 89
all 25537
imp 25538 89
imp 25539 2183
imp 361 25540
spec 25541 1 5570
mp 361 25542 5570
= 143 621
imp 25544 89
all 25545
imp 25546 89
imp 9981 123
imp 15543 25548
spec 140 1 5570
spec 139 127 25550
spec 25549 285 25551
mp 477 25552 5570
mp 25547 25553 5570
mp 21134 25543 25554
intro 25555
intro 25556
gen 25557
mp 484 25535 25558
= 2293 142
imp 25560 89
all 25561
imp 25562 89
imp 22228 123
imp 24288 25564
spec 139 621 25550
spec 25565 127 25566
* 322 628
s 25568
= 7 25569
imp 25570 89
all 25571
imp 25572 89
* 1 25569
+ 25574 5
= 794 25575
imp 25576 89
all 25577
imp 25578 89
imp 25579 89
imp 25573 25580
imp 25581 89
= 8 794
imp 25583 89
all 25584
imp 25585 89
imp 25582 25586
= 8 827
imp 25588 89
all 25589
imp 25590 89
imp 836 25591
all 25592
= 8 1374
imp 25594 89
all 25595
imp 25596 89
imp 24647 25597
all 25598
all 25599
spec 665 621 5570
spec 25600 285 25601
spec 25593 17 25602
spec 25587 1 25603
mp 24083 25604 5570
mp 25539 25567 25605
mp 25563 25606 5570
mp 477 25559 25607
imp 24171 25457
imp 20197 25609
all 25610
all 25611
imp 25612 89
all 25613
imp 25614 89
spec 25613 1 5570
= 5 285
imp 25617 89
= 769 628
imp 25619 89
all 25620
imp 25621 89
= 621 24760
imp 25623 89
all 25624
imp 25625 89
imp 25626 89
imp 24759 25627
imp 25628 89
= 142 24760
imp 25630 89
all 25631
imp 25632 89
imp 25633 89
imp 24759 25634
imp 25635 89
imp 25629 25636
imp 25622 25637
= 285 24141
imp 25639 89
all 25640
imp 25641 89
imp 25642 89
imp 24139 25643
imp 25644 89
imp 25487 25645
imp 1273 25646
all 25647
spec 25648 5 5570
spec 25638 1 25649
mp 787 25650 5570
* 412 1374
s 25652
= 7 25653
imp 25654 89
all 25655
imp 25656 89
* 1 25653
+ 25658 5
= 1799 25659
imp 25660 89
all 25661
imp 25662 89
imp 25663 89
imp 25657 25664
imp 25665 89
imp 25666 25629
imp 25622 25667
imp 24195 25487
imp 1273 25669
all 25670
spec 25671 5 5570
spec 25668 1 25672
mp 787 25673 5570
mp 24148 25674 5570
mp 25171 25651 25675
intro 25676
spec 24290 285 24291
spec 23726 285 23727
mp 897 25679 5570
mp 15548 25678 25680
mp 25618 25681 5570
mp 787 25677 25682
mp 25074 5570 25683
intro 25684
* 6 794
s 25686
= 184 25687
imp 25688 89
all 25689
imp 25690 89
* 1 25687
+ 25692 17
= 142 25693
imp 25694 89
all 25695
imp 25696 89
imp 25697 89
imp 25691 25698
imp 25699 89
subst 1037 5 285 5570 8875
* 893 827
s 25702
= 7 25703
imp 25704 89
all 25705
imp 25706 89
* 1 25703
+ 25708 5
= 1374 25709
imp 25710 89
all 25711
imp 25712 89
imp 25713 89
imp 25707 25714
imp 25715 89
* 1516 794
s 25717
= 7 25718
imp 25719 89
all 25720
imp 25721 89
* 1 25718
+ 25723 5
= 142 25724
imp 25725 89
all 25726
imp 25727 89
imp 25728 89
imp 25722 25729
imp 25730 89
= 323 25703
imp 25732 89
all 25733
imp 25734 89
+ 25708 142
= 1374 25736
imp 25737 89
all 25738
imp 25739 89
imp 25740 89
imp 25735 25741
imp 25742 89
* 1516 1374
s 25744
= 3814 25745
imp 25746 89
all 25747
imp 25748 89
* 1 25745
+ 25750 285
= 1799 25751
imp 25752 89
all 25753
imp 25754 89
imp 25755 89
imp 25749 25756
imp 25757 89
= 7 25745
imp 25759 89
all 25760
imp 25761 89
+ 25750 5
= 1799 25763
imp 25764 89
all 25765
imp 25766 89
imp 25767 89
imp 25762 25768
imp 25769 89
imp 25770 3850
imp 25758 25771
* 2874 1799
s 25773
= 184 25774
imp 25775 89
all 25776
imp 25777 89
* 1 25774
+ 25779 17
= 2299 25780
imp 25781 89
all 25782
imp 25783 89
imp 25784 89
imp 25778 25785
imp 25786 89
= 7 25774
imp 25788 89
all 25789
imp 25790 89
+ 25779 5
= 2299 25792
imp 25793 89
all 25794
imp 25795 89
imp 25796 89
imp 25791 25797
imp 25798 89
imp 25799 119
imp 25787 25800
all 25801
* 412 2299
s 25803
= 184 25804
imp 25805 89
all 25806
imp 25807 89
* 1 25804
+ 25809 17
= 2655 25810
imp 25811 89
all 25812
imp 25813 89
imp 25814 89
imp 25808 25815
imp 25816 89
= 7 25804
imp 25818 89
all 25819
imp 25820 89
+ 25809 5
= 2655 25822
imp 25823 89
all 25824
imp 25825 89
imp 25826 89
imp 25821 25827
imp 25828 89
imp 25829 119
imp 25817 25830
all 25831
all 25832
= 2728 571
imp 25834 89
all 25835
imp 25836 89
imp 25837 89
imp 569 25838
imp 25839 89
= 2728 721
imp 25841 89
all 25842
imp 25843 89
imp 25844 89
imp 720 25845
imp 25846 89
imp 25847 119
imp 25840 25848
all 25849
all 25850
all 25851
spec 734 827 5570
spec 25852 794 25853
spec 25833 285 25854
spec 25802 127 25855
spec 25772 1 25856
mp 25743 25857 5570
mp 25716 25858 5570
subst 25731 127 1 25859 5570
intro 25860
* 6 1374
s 25862
= 184 25863
imp 25864 89
all 25865
imp 25866 89
* 1 25863
+ 25868 17
= 1799 25869
imp 25870 89
all 25871
imp 25872 89
imp 25873 89
imp 25867 25874
imp 25875 89
refl 285
law 25877
subst 2562 285 5 25701 25878
subst 25876 5 285 25879 5570
mp 25716 25861 25880
subst 25700 285 5 25701 25881
mp 25074 5570 25882
intro 25883
mp 25618 25685 25884
intro 25885
dne 25886
intro 25887
intro 25888
gen 25889
gen 25890
mp 25398 25616 25891
intro 25892
intro 25893
mp 25420 5570 5570
intro 25895
intro 25896
mp 25422 5570 25897
intro 25898
dne 25899
mp 25420 25894 25900
intro 25901
mp 25416 5570 5570
intro 25903
intro 25904
mp 25422 5570 25905
intro 25906
dne 25907
mp 25416 25902 25908
intro 25909
mp 25423 25910 5570
mp 25615 5570 25911
intro 25912
gen 25913
mp 25425 25608 25914
intro 25915
dne 25916
mp 25401 5570 25917
intro 25918
gen 25919
mp 25377 25394 25920
intro 25921
dne 25922
mp 25375 5570 25923
intro 25924
gen 25925
mp 25293 25364 25926
intro 25927
dne 25928
intro 25929
= 25 183
imp 25931 89
all 25932
imp 25933 89
imp 201 123
imp 25934 25935
spec 139 208 25550
spec 25936 17 25937
spec 117 1 5570
mp 117 25938 25939
mp 532 25940 5570
mp 393 25930 25941
intro 25942
intro 25943
gen 25944
mp 25312 25363 25945
mp 25296 25299 25946
intro 25947
intro 25948
intro 25949
gen 25950
gen 25951
gen 25952
gen 25953
mp 768 25287 25954
intro 25955
+ 579 5
= 25957 285
imp 25958 89
all 25959
imp 25960 89
imp 25961 89
imp 720 25962
imp 25963 89
+ 579 17
= 25965 285
imp 25966 89
all 25967
imp 25968 89
imp 25969 89
imp 569 25970
imp 25971 89
= 769 25403
imp 25973 89
all 25974
imp 25975 89
* 25403 1
+ 25977 127
= 25978 621
imp 25979 89
all 25980
imp 25981 89
imp 25982 89
imp 25976 25983
imp 25984 89
= 7 25403
imp 25986 89
all 25987
imp 25988 89
+ 25977 5
= 25990 621
imp 25991 89
all 25992
imp 25993 89
imp 25994 89
imp 25989 25995
imp 25996 89
imp 25997 1468
imp 25985 25998
* 25430 1
+ 26000 17
= 26001 628
imp 26002 89
all 26003
imp 26004 89
imp 26005 89
imp 25434 26006
imp 26007 89
= 7 25430
imp 26009 89
all 26010
imp 26011 89
+ 26000 5
= 26013 628
imp 26014 89
all 26015
imp 26016 89
imp 26017 89
imp 26012 26018
imp 26019 89
imp 26020 119
imp 26008 26021
all 26022
= 691 794
imp 26024 89
all 26025
imp 26026 89
imp 26027 89
imp 690 26028
imp 26029 89
= 418 794
imp 26031 89
all 26032
imp 26033 89
imp 26034 89
imp 416 26035
imp 26036 89
imp 26037 119
imp 26030 26038
all 26039
all 26040
spec 710 142 5570
spec 26041 270 26042
spec 26023 5 26043
spec 25999 1 26044
+ 25408 5
= 621 26046
imp 26047 89
all 26048
imp 26049 89
imp 26050 89
imp 25989 26051
imp 26052 89
imp 26053 25997
* 623 1
+ 26055 5
= 26056 628
imp 26057 89
all 26058
imp 26059 89
imp 26060 89
imp 627 26061
imp 26062 89
imp 637 26063
all 26064
= 794 277
imp 26066 89
all 26067
imp 26068 89
imp 26069 89
imp 275 26070
imp 26071 89
= 432 794
imp 26073 89
all 26074
imp 26075 89
imp 26076 89
imp 275 26077
imp 26078 89
imp 26072 26079
all 26080
all 26081
spec 715 142 5570
spec 26082 127 26083
spec 26065 17 26084
spec 26054 5 26085
mp 578 26086 5570
mp 25972 26045 26087
spec 26054 1 26085
mp 728 26089 5570
mp 25964 26088 26090
intro 26091
intro 26092
gen 26093
gen 26094
gen 26095
gen 26096
gen 26097
mp 735 25956 26098
intro 26099
mp 275 5570 5570
intro 26101
intro 26102
mp 283 5570 26103
intro 26104
dne 26105
mp 275 5570 26106
mp 281 5570 5570
intro 26108
intro 26109
mp 283 5570 26110
intro 26111
dne 26112
spec 25967 1 5570
* 537 5
+ 26115 17
= 26116 1
subst 9546 142 277 5570 21260
= 26116 42
= 579 570
spec 66 271 5570
spec 26120 1 26121
refl 432
law 26123
subst 26119 431 276 26122 26124
subst 26117 277 142 26118 26125
mp 433 26114 26126
intro 26127
mp 25969 5570 26128
intro 26129
gen 26130
mp 280 26113 26131
intro 26132
dne 26133
mp 436 26107 26134
intro 26135
intro 26136
gen 26137
gen 26138
gen 26139
gen 26140
mp 716 26100 26141
intro 26142
imp 677 89
all 26144
+ 672 17
= 673 26146
= 16812 17214
imp 26148 20998
spec 21253 17 21254
spec 26149 672 26150
+ 22040 142
= 26152 1
* 667 1
+ 26154 127
+ 22040 127
= 26155 26156
= 769 667
imp 26158 89
all 26159
imp 26160 89
= 323 893
imp 26162 89
all 26163
imp 26164 89
+ 967 127
= 26166 621
+ 26154 142
= 26168 621
imp 26169 219
imp 26167 26170
imp 26165 26171
= 3814 1516
imp 26173 89
all 26174
imp 26175 89
+ 1277 142
= 26177 628
* 893 1
+ 26179 285
= 26180 628
imp 26181 219
imp 26178 26182
imp 26176 26183
all 26184
= 3102 2874
imp 26186 89
all 26187
imp 26188 89
+ 1517 285
= 26190 794
* 1516 1
+ 26192 17
= 26193 794
imp 26194 219
imp 26191 26195
imp 26189 26196
all 26197
all 26198
= 323 3193
imp 26200 89
all 26201
imp 26202 89
+ 2875 127
= 26204 827
* 2874 1
+ 26206 17
= 26207 827
imp 26208 219
imp 26205 26209
imp 26203 26210
all 26211
all 26212
all 26213
all 21184
spec 685 285 5570
spec 26215 142 26216
spec 26214 17 26217
spec 26199 127 26218
spec 26185 1 26219
spec 26172 5 26220
mp 26161 26221 5570
mp 677 26222 5570
mp 674 26223 5570
mp 123 9889 26224
= 3814 893
imp 26226 89
all 26227
imp 26228 89
= 26152 621
= 26155 621
imp 26231 393
imp 26230 26232
imp 26229 26233
= 3102 1516
imp 26235 89
all 26236
imp 26237 89
+ 1277 285
= 26239 628
+ 26179 142
= 26241 628
imp 26242 219
imp 26240 26243
imp 26238 26244
all 26245
= 2873 2874
imp 26247 89
all 26248
imp 26249 89
+ 1517 621
= 26251 794
imp 26252 26195
imp 26250 26253
all 26254
all 26255
spec 26214 127 26217
spec 26256 17 26257
spec 26246 5 26258
spec 26234 1 26259
mp 671 26260 5570
mp 674 26261 5570
mp 677 26262 5570
mp 219 26225 26263
subst 1037 5 1 26264 8875
subst 3183 1 5 26265 6289
refl 26146
law 26267
subst 26157 5 1 26266 26268
= 1 26166
refl 676
law 26271
subst 26270 676 285 5570 26272
subst 4359 676 26146 26269 26273
subst 26153 285 26146 26274 5570
mp 26147 26151 26275
mp 20991 5570 26276
intro 26277
gen 26278
mp 26145 5570 26279
intro 26280
dne 26281
mp 37 5570 26282
intro 26283
gen 26284
mp 694 5570 26285
intro 26286
dne 26287
intro 26288
mp 702 5570 5570
intro 26290
intro 26291
mp 704 5570 26292
intro 26293
dne 26294
mp 702 26289 26295
intro 26296
mp 416 5570 5570
intro 26298
intro 26299
mp 704 5570 26300
intro 26301
dne 26302
mp 416 26297 26303
intro 26304
mp 705 26305 5570
intro 26306
mp 695 5570 5570
intro 26308
intro 26309
mp 697 5570 26310
intro 26311
dne 26312
mp 695 26307 26313
intro 26314
intro 22761
intro 26316
mp 697 5570 26317
intro 26318
dne 26319
mp 690 26315 26320
intro 26321
mp 698 26322 5570
intro 26323
intro 26324
gen 26325
gen 26326
gen 26327
gen 26328
mp 711 26143 26329
intro 26330
s 26152
+ 26332 1
= 26333 26152
imp 26334 89
all 26335
imp 26336 89
spec 196 673 5570
+ 26166 1
= 26339 26152
imp 26340 89
all 26341
imp 26342 89
= 26333 26166
imp 26344 89
all 26345
imp 26346 89
+ 22395 285
s 26348
+ 26349 1
* 893 17
+ 26351 142
= 26350 26352
imp 26353 89
all 26354
imp 26355 89
+ 26352 1
= 26357 5
imp 26358 89
all 26359
imp 26360 89
= 26350 5
imp 26362 89
all 26363
imp 26364 89
imp 26361 26365
imp 26356 26366
* 1516 142
+ 26368 621
s 26369
+ 26370 1
= 26371 17
imp 26372 89
all 26373
imp 26374 89
= 26371 5
imp 26376 89
all 26377
imp 26378 89
imp 123 26379
imp 26375 26380
all 26381
s 673
spec 140 26383 5570
spec 26382 676 26384
spec 26367 673 26385
+ 22040 667
+ 26387 1
= 26388 26166
imp 26389 89
all 26390
imp 26391 89
= 26333 26387
imp 26393 89
all 26394
imp 26395 89
+ 22395 893
= 26350 26397
imp 26398 89
all 26399
imp 26400 89
+ 26397 1
= 26402 5
imp 26403 89
all 26404
imp 26405 89
imp 26406 26365
imp 26401 26407
+ 672 322
spec 26382 26409 26384
spec 26408 676 26410
+ 22040 322
+ 26412 1
= 26413 26387
imp 26414 89
all 26415
imp 26416 89
= 26333 26412
imp 26418 89
all 26419
imp 26420 89
+ 22395 667
= 26350 26422
imp 26423 89
all 26424
imp 26425 89
+ 26422 1
= 26427 5
imp 26428 89
all 26429
imp 26430 89
imp 26431 26365
imp 26426 26432
+ 672 412
spec 26382 26434 26384
spec 26433 26409 26435
= 26383 26434
= 26332 1
imp 26438 26365
spec 125 26383 5570
spec 26439 26434 26440
= 1 26412
addS 672 127
law 26443
refl 26434
law 26445
subst 26442 26434 26383 26444 26446
mp 26437 26441 26447
mp 26421 26436 26448
+ 22040 1
= 26450 22040
imp 26451 89
all 26452
imp 26453 89
+ 22395 1
= 26455 22395
imp 26456 89
all 26457
imp 26458 89
+ 22395 5
= 26427 26460
imp 26461 89
all 26462
imp 26463 89
imp 21316 26464
imp 26459 26465
+ 26368 1
= 26467 26368
imp 26468 89
all 26469
imp 26470 89
+ 26368 17
+ 26472 1
+ 26368 5
= 26473 26474
imp 26475 89
all 26476
imp 26477 89
imp 123 26478
imp 26471 26479
all 26480
+ 24461 1
= 26482 127
imp 26483 89
all 26484
imp 26485 89
+ 24461 17
+ 26487 1
= 26488 150
imp 26489 89
all 26490
imp 26491 89
imp 123 26492
imp 26486 26493
all 26494
all 26495
spec 159 672 5570
spec 26496 672 26497
spec 26481 412 26498
spec 26466 322 26499
spec 107 672 5570
mp 26454 26500 26501
mp 671 26502 5570
mp 26417 26449 26503
mp 26396 26411 26504
+ 967 1
= 26506 26166
imp 26507 89
all 26508
imp 26509 89
= 26388 967
imp 26511 89
all 26512
imp 26513 89
= 26402 26351
imp 26515 89
all 26516
imp 26517 89
+ 26351 1
= 26519 5
imp 26520 89
all 26521
imp 26522 89
imp 26523 26406
imp 26518 26524
+ 26368 1516
+ 26526 1
= 26527 17
imp 26528 89
all 26529
imp 26530 89
= 26527 5
imp 26532 89
all 26533
imp 26534 89
imp 123 26535
imp 26531 26536
all 26537
spec 140 26409 5570
spec 26538 675 26539
spec 26525 676 26540
* 667 183
+ 26542 1
= 26543 967
imp 26544 89
all 26545
imp 26546 89
= 26388 26542
imp 26548 89
all 26549
imp 26550 89
* 893 412
= 26402 26552
imp 26553 89
all 26554
imp 26555 89
+ 26552 1
= 26557 5
imp 26558 89
all 26559
imp 26560 89
imp 26561 26406
imp 26556 26562
* 322 6
spec 26538 26564 26539
spec 26563 675 26565
= 26409 26564
= 26387 1
imp 26568 26406
spec 125 26409 5570
spec 26569 26564 26570
= 1 26542
mulS 322 5
law 26573
refl 26564
law 26575
subst 26572 26564 26409 26574 26576
mp 26567 26571 26577
mp 26551 26566 26578
= 26557 1277
imp 26580 89
all 26581
imp 26582 89
imp 15572 26583
imp 22394 26584
= 2873 1516
imp 26586 89
all 26587
imp 26588 89
* 1516 17
+ 26590 1
= 26591 1517
imp 26592 89
all 26593
imp 26594 89
imp 123 26595
imp 26589 26596
all 26597
= 3712 127
imp 26599 89
all 26600
imp 26601 89
* 2874 17
+ 26603 1
= 26604 163
imp 26605 89
all 26606
imp 26607 89
imp 123 26608
imp 26602 26609
all 26610
all 26611
spec 172 322 5570
spec 26612 322 26613
spec 26598 6 26614
spec 26585 1 26615
mp 22390 26616 22428
mp 201 26617 5570
mp 26547 26579 26618
mp 26514 26541 26619
= 676 676
spec 26508 17 5570
mp 26621 26622 26272
intro 26623
mp 26510 26620 26624
mp 26392 26505 26625
mp 26347 26386 26626
= 676 673
= 26166 1
imp 26629 26361
spec 125 676 5570
spec 26630 673 26631
= 1 26152
refl 673
law 26634
subst 26633 673 285 5570 26635
subst 26629 285 673 26636 5570
mp 26628 26632 26637
mp 26343 26627 26638
mp 26337 26338 26639
intro 26640
imp 219 89
spec 351 1 5570
spec 350 5 26643
mp 26642 26644 5570
mp 201 26641 26645
intro 26646
dne 26647
intro 26648
intro 26649
intro 26650
gen 26651
gen 26652
gen 26653
gen 26654
gen 26655
gen 26656
mp 686 26331 26657
intro 26658
+ 5 276
= 26660 142
spec 15541 276 5570
* 5 537
+ 17 26663
= 26664 1
spec 16051 276 16052
subst 26665 277 142 26118 26666
mp 26661 26662 26667
intro 26668
mp 15543 5570 26669
intro 26670
gen 26671
mp 280 26113 26672
intro 26673
dne 26674
intro 26675
gen 26676
gen 26677
gen 26678
gen 26679
mp 666 26659 26680
intro 26681
s 21208
* 26683 1
* 25403 17
s 26685
= 26684 26686
imp 26687 89
all 26688
imp 26689 89
imp 1145 26690
all 26691
imp 26692 89
all 26693
imp 219 481
imp 361 26695
all 26696
* 6 621
s 26698
* 26699 1
* 24070 17
s 26701
= 26700 26702
imp 26703 89
all 26704
imp 26705 89
imp 532 26706
all 26707
imp 26708 89
all 26709
imp 26710 89
imp 26697 26711
imp 473 26712
spec 551 17 5570
spec 26713 5 26714
mp 602 26715 5570
mp 609 26716 5570
+ 25408 127
= 5 26718
imp 26719 89
all 26720
imp 26721 89
imp 26722 89
imp 25976 26723
imp 26724 89
imp 803 25074
imp 787 26726
all 26727
all 26728
imp 26729 89
imp 26725 26730
imp 26731 89
imp 26732 89
all 26733
imp 26734 89
s 26115
* 536 285
+ 26737 17
* 26736 26738
+ 285 26739
= 26740 571
imp 26741 89
all 26742
imp 26743 89
imp 26744 89
imp 569 26745
imp 26746 89
* 25430 127
s 26748
* 25429 628
+ 26750 142
* 26749 26751
+ 628 26752
= 26753 630
imp 26754 89
all 26755
imp 26756 89
imp 26757 89
imp 627 26758
imp 26759 89
imp 637 26760
imp 620 26761
all 26762
all 26763
imp 26764 89
imp 26747 26765
imp 26766 89
s 431
* 270 142
+ 26769 5
* 26768 26770
+ 142 26771
spec 26733 26772 5570
= 25 536
imp 26774 89
all 26775
imp 26776 89
imp 136 23725
spec 190 5 5570
spec 26778 270 26779
= 143 536
imp 26781 89
all 26782
imp 26783 89
imp 9981 136
imp 18588 26785
imp 123 739
imp 1729 26787
all 26788
spec 140 5 5570
spec 26789 127 26790
spec 26786 270 26791
mp 15457 26792 5570
+ 23973 1
= 26794 536
imp 26795 89
all 26796
imp 26797 89
= 143 23973
imp 26799 89
all 26800
imp 26801 89
* 51 285
= 1367 26803
imp 26804 89
all 26805
imp 26806 89
+ 26803 1
= 26808 5
imp 26809 89
all 26810
imp 26811 89
imp 26812 9981
imp 26807 26813
imp 123 21130
imp 18446 26815
all 26816
spec 140 127 5570
spec 26817 8897 26818
spec 26814 270 26819
= 127 8897
spec 17797 8897 17798
= 1 23973
refl 8897
law 26824
subst 26823 8897 127 6291 26825
mp 26821 26822 26826
mp 26802 26820 26827
= 143 142
imp 26829 89
all 26830
imp 26831 89
= 26808 672
imp 26833 89
all 26834
imp 26835 89
imp 9981 26836
imp 21088 26837
= 328 667
imp 26839 89
all 26840
imp 26841 89
+ 8895 1
= 26843 967
imp 26844 89
all 26845
imp 26846 89
imp 123 26847
imp 26842 26848
all 26849
= 26843 163
imp 26851 89
all 26852
imp 26853 89
imp 123 26854
imp 602 26855
all 26856
all 26857
spec 172 51 5570
spec 26858 183 26859
spec 26850 127 26860
spec 26838 127 26861
spec 356 17 5570
mp 21084 26862 26863
spec 107 127 5570
mp 26832 26864 26865
mp 26798 26828 26866
mp 26784 26793 26867
mp 26777 26780 26868
mp 569 5570 26869
* 1 26770
+ 26871 142
* 26872 271
+ 26873 5
= 26772 26874
spec 26742 26872 5570
s 579
* 26877 26738
+ 285 26878
* 1 26738
+ 26880 285
* 26881 537
+ 26882 17
= 26879 26883
s 25977
* 25402 621
+ 26886 5
* 26885 26887
+ 621 26888
* 1 26887
+ 26890 621
* 26891 25403
+ 26892 5
= 26889 26893
all 26894
s 26000
* 25429 17
+ 26897 5
* 26896 26898
+ 17 26899
* 1 26898
+ 26901 17
* 26902 25430
+ 26903 5
= 26900 26904
all 26905
all 26906
spec 564 270 5570
spec 26907 142 26908
spec 26895 5 26909
spec 26884 1 26910
mp 26875 26876 26911
intro 26912
mp 26744 26870 26913
intro 26914
mp 26747 5570 26915
= 26055 26752
imp 26917 89
all 26918
imp 26919 89
* 24622 1
= 26921 5
imp 26922 89
all 26923
imp 26924 89
+ 794 5
= 26926 24659
imp 26927 89
all 26928
imp 26929 89
imp 26930 89
imp 24658 26931
imp 26932 89
imp 26925 26933
imp 24666 26934
+ 26886 127
* 26686 26936
= 184 24668
imp 26938 89
all 26939
imp 26940 89
+ 24673 17
= 827 26942
imp 26943 89
all 26944
imp 26945 89
imp 26946 89
imp 26941 26947
imp 26948 89
* 24668 1
= 26950 5
imp 26951 89
all 26952
imp 26953 89
+ 827 5
= 26955 26942
imp 26956 89
all 26957
imp 26958 89
imp 26959 89
imp 26941 26960
imp 26961 89
imp 26954 26962
imp 26949 26963
all 26964
= 184 25179
imp 26966 89
all 26967
imp 26968 89
+ 25184 17
= 1374 26970
imp 26971 89
all 26972
imp 26973 89
imp 26974 89
imp 26969 26975
imp 26976 89
* 25179 1
= 26978 5
imp 26979 89
all 26980
imp 26981 89
+ 1374 5
= 26983 26970
imp 26984 89
all 26985
imp 26986 89
imp 26987 89
imp 26969 26988
imp 26989 89
imp 26982 26990
imp 26977 26991
all 26992
all 26993
= 1799 571
imp 26995 89
all 26996
imp 26997 89
imp 26998 89
imp 569 26999
imp 27000 89
+ 1799 5
= 27002 571
imp 27003 89
all 27004
imp 27005 89
imp 27006 89
imp 569 27007
imp 27008 89
imp 583 27009
imp 27001 27010
all 27011
all 27012
all 27013
spec 597 621 5570
spec 27014 285 27015
spec 26994 5 27016
spec 26965 1 27017
spec 26935 26937 27018
mp 637 27019 5570
= 26055 26749
imp 27021 89
all 27022
imp 27023 89
* 893 628
s 27025
* 27026 142
s 27027
= 26921 27028
imp 27029 89
all 27030
imp 27031 89
* 27028 5
= 26921 27033
imp 27034 89
all 27035
imp 27036 89
imp 27032 27037
= 26950 17
imp 27039 89
all 27040
imp 27041 89
= 26950 69
imp 27043 89
all 27044
imp 27045 89
imp 27042 27046
all 27047
spec 381 26683 5570
spec 27048 26686 27049
spec 27038 26936 27050
* 6 628
s 27052
* 27053 1
= 27054 27028
imp 27055 89
all 27056
imp 27057 89
imp 2909 27058
spec 27059 5 5570
mp 620 27060 5570
mp 27024 27051 27061
mp 26920 27020 27062
intro 27063
intro 27064
gen 27065
gen 27066
mp 26764 26916 27067
intro 27068
mp 26767 26773 27069
intro 27070
mp 26735 5570 27071
intro 27072
gen 27073
mp 26694 26717 27074
intro 27075
dne 27076
intro 27077
intro 27078
intro 27079
gen 27080
gen 27081
gen 27082
gen 27083
mp 661 26682 27084
intro 27085
mp 569 5570 5570
intro 27087
intro 27088
mp 577 5570 27089
intro 27090
dne 27091
mp 569 5570 27092
mp 575 5570 5570
intro 27094
intro 27095
mp 577 5570 27096
intro 27097
dne 27098
= 13698 26718
imp 27100 89
all 27101
imp 27102 89
= 25977 17
imp 27104 89
all 27105
+ 628 127
+ 25435 142
= 27107 27108
imp 27109 89
all 27110
imp 27111 89
* 8 25403
+ 27113 127
= 13698 27114
spec 27110 8 5570
* 18 25430
+ 27117 142
= 17214 27118
* 5 25403
+ 27120 127
refl 621
law 27122
subst 2286 621 27121 5570 27123
* 17 25430
+ 27125 142
+ 27126 1
= 27127 27118
* 25430 5
= 1 27129
refl 25977
law 27131
subst 27130 25977 17 5570 27132
subst 1260 17 25977 27133 9160
+ 27126 27129
= 27135 1
* 1 11413
+ 286 127
+ 11421 27138
+ 5 27139
+ 10268 27140
+ 27137 27141
+ 1 27142
= 1 27118
= 27118 1
+ 11421 286
+ 5 27146
+ 10268 27147
+ 27137 27148
+ 1 27149
+ 27150 127
* 5 11423
+ 11424 11470
+ 17 27153
+ 1173 27154
+ 27152 27155
+ 5 27156
+ 27157 142
= 27158 1
+ 27149 127
+ 1 27160
+ 27156 142
+ 5 27162
= 27163 8
= 27162 1
+ 27148 127
+ 27137 27166
+ 27155 142
+ 27152 27168
+ 27152 1
= 27169 27170
= 27168 1
+ 27147 127
+ 10268 27173
+ 27154 142
+ 1173 27175
+ 1173 1
= 27176 27177
= 27175 1
+ 27146 127
+ 5 27180
+ 27153 142
+ 17 27182
= 27183 25
+ 27153 1
+ 11470 1
+ 11424 27186
= 27185 27187
* 621 628
* 127 27189
+ 27190 5
+ 27191 1
+ 27190 8
= 27192 27193
all 27194
spec 23 11421 5570
spec 27195 286 27196
spec 27188 127 27197
refl 27181
law 27199
subst 27184 27180 27139 27198 27200
+ 27154 1
+ 17 27185
= 27202 27203
+ 127 8
= 174 27205
all 27206
spec 23 5 5570
spec 27207 27146 27208
spec 27204 127 27209
subst 27179 27181 27140 27201 27210
refl 27174
law 27212
subst 27178 27173 27140 27211 27213
+ 27155 1
+ 1173 27202
= 27215 27216
+ 16940 5
+ 27218 1
+ 16940 8
= 27219 27220
all 27221
spec 23 10268 5570
spec 27222 27147 27223
spec 27217 127 27224
subst 27172 27174 27141 27214 27225
refl 27167
law 27227
subst 27171 27166 27141 27226 27228
+ 27156 1
+ 27152 27215
= 27230 27231
* 17 27189
+ 27233 5
+ 27234 1
+ 27233 8
= 27235 27236
all 27237
spec 23 27137 5570
spec 27238 27148 27239
spec 27232 127 27240
subst 27165 27167 27142 27229 27241
refl 27161
law 27243
subst 27164 27160 27142 27242 27244
+ 27157 1
+ 5 27230
= 27246 27247
spec 23 1 5570
spec 22 27149 27249
spec 27248 127 27250
subst 27159 27161 27143 27245 27251
= 27118 16812
= 27117 1
+ 11413 285
+ 51 27255
* 13 27256
+ 11423 621
+ 51 27258
* 17630 27259
= 27260 1
+ 27137 10268
+ 1 27262
+ 27263 27147
+ 27152 1173
+ 5 27265
+ 27266 27154
= 27267 1
+ 27262 27147
+ 1 27269
+ 27265 27154
+ 5 27271
= 27272 8
+ 27265 1
+ 27152 27177
= 27274 27275
spec 27238 10268 27239
spec 27276 27147 27277
refl 27270
law 27279
subst 27273 27269 27149 27278 27280
+ 27266 1
+ 5 27274
= 27282 27283
spec 22 27262 27249
spec 27284 27147 27285
subst 27268 27270 27150 27281 27286
* 1 27256
* 5 27256
+ 27288 27289
* 5 27259
* 17 27259
+ 27291 27292
= 27293 1
+ 27263 27289
+ 27266 27292
= 27296 27282
= 27292 1
* 5 51
* 5 27255
+ 27299 27300
* 17 27258
+ 14944 27302
= 27303 1
+ 5 27300
+ 17 27302
= 27306 25
+ 11423 1
* 17 27308
+ 11424 70
= 27309 27310
* 127 8
+ 163 370
= 27312 27313
all 27314
spec 74 5 5570
spec 27315 11413 27316
spec 27311 285 27317
refl 27305
law 27319
subst 27307 27300 27146 27318 27320
+ 1 27302
= 27303 27322
refl 27301
law 27324
subst 27323 27299 5 20144 27325
subst 27304 27305 27147 27321 27326
* 17 328
+ 14944 70
= 27328 27329
spec 27315 51 27316
spec 27330 27255 27331
subst 27298 27301 27147 27327 27332
refl 27295
law 27334
subst 27297 27289 27147 27333 27335
+ 1 27292
= 27293 27337
= 27291 1
* 1 27255
+ 52 27340
* 5 27258
+ 27299 27342
= 27343 1
+ 1 27340
+ 5 27342
= 27346 8
* 5 27308
+ 27152 59
= 27348 27349
spec 74 1 5570
spec 73 11413 27351
spec 27350 285 27352
refl 27345
law 27354
subst 27347 27340 27262 27353 27355
+ 1 27342
= 27343 27357
refl 27341
law 27359
subst 27358 52 1 9842 27360
subst 27344 27345 27263 27356 27361
* 5 328
+ 27299 59
= 27363 27364
spec 73 51 27351
spec 27365 27255 27366
subst 27339 27341 27263 27362 27367
refl 27290
law 27369
subst 27338 27288 27263 27368 27370
subst 27294 27295 27264 27336 27371
* 17630 1
+ 59 70
= 27373 27374
spec 80 1 5570
spec 79 5 27376
spec 27375 27256 27377
subst 27261 27290 27264 27372 27378
subst 27261 27264 27150 27287 27379
* 13 25403
* 17630 25430
= 27382 27373
= 25430 1
+ 27255 51
+ 27258 51
= 27386 1
+ 51 285
+ 11413 27388
+ 11423 328
+ 51 27308
= 27390 27391
+ 27189 8
+ 27189 1
+ 5 27394
= 27393 27395
all 27396
spec 34 11413 5570
spec 27397 51 27398
spec 27392 285 27399
+ 11413 20467
+ 621 51
+ 11423 27402
= 27403 27308
spec 17285 51 17286
refl 27401
law 27406
subst 27404 20467 27388 27405 27407
+ 27258 1
+ 11423 1792
= 27409 27410
+ 27189 5
+ 27412 1
= 27413 27393
all 27414
spec 23 11413 5570
spec 27415 285 27416
spec 27411 51 27417
subst 27387 27401 27389 27408 27418
subst 27387 27389 27256 27400 27419
s 27255
= 1 27386
+ 27255 0
s 27423
+ 27258 0
s 27425
= 27426 208
add0 27255
law 27428
refl 27424
law 27430
subst 27427 27423 27255 27429 27431
addS 27255 0
law 27433
subst 27387 27424 27421 27432 27434
refl 27385
law 27436
subst 27422 27385 27421 27435 27437
= 25430 208
= 25429 1
* 20453 285
* 27388 621
= 27442 1
+ 285 11413
spec 17285 11413 17286
+ 26803 11413
* 51 621
+ 27447 11423
+ 1 11423
= 27448 27449
spec 56 285 5570
refl 27446
law 27452
subst 27450 26803 285 27451 27453
* 27388 1
+ 55 1417
= 27455 27456
+ 51 5
* 27458 1
+ 55 59
= 27459 27460
all 27461
spec 80 51 5570
spec 27462 142 27463
spec 27457 285 27464
subst 27443 27446 27444 27454 27465
subst 27443 27444 27255 27445 27466
= 25429 11462
= 667 1
= 1 20467
= 20467 1
+ 142 0
s 27472
= 20056 208
add0 142
law 27475
refl 27473
law 27477
subst 27474 27472 142 27476 27478
addS 142 0
law 27480
subst 27471 27473 322 27479 27481
refl 20465
law 27483
subst 27470 20465 322 27482 27484
subst 27469 20465 20453 20470 27485
refl 25402
law 27487
subst 27468 322 20453 27486 27488
subst 27440 27441 27255 27467 27489
refl 25403
law 27491
subst 27439 25402 27255 27490 27492
subst 27384 27421 27385 27438 27493
subst 27384 27385 27256 27420 27494
refl 27381
law 27496
subst 27383 25403 27256 27495 27497
= 27117 25435
refl 27113
law 27500
subst 27499 8 13 17656 27501
subst 27254 27381 27257 27498 27502
subst 27254 27257 27150 27380 27503
refl 27114
law 27505
subst 27253 27113 27150 27504 27506
subst 27145 27151 27143 27252 27507
subst 27144 27114 27143 27508 27506
+ 27140 27263
+ 11470 142
+ 11424 27511
+ 17 27512
+ 27513 27266
= 27514 1
+ 10268 27139
+ 27137 27516
+ 1 27517
+ 5 27518
+ 1173 27512
+ 27152 27520
+ 5 27521
+ 17 27522
= 27523 1
+ 5 27517
+ 1 27525
+ 17 27521
+ 5 27527
= 27528 8
= 27527 1
+ 5 27516
+ 27137 27531
+ 17 27520
+ 27152 27533
= 27534 27170
+ 17 27177
+ 1173 25
= 27536 27537
+ 5 128
= 27205 27539
all 27540
spec 34 5 5570
spec 27541 10268 27542
spec 27538 27139 27543
refl 27532
law 27545
subst 27535 27531 27141 27544 27546
+ 17 27170
+ 27152 25
= 27548 27549
spec 27541 27137 27542
spec 27550 27516 27551
subst 27530 27532 27142 27547 27552
refl 27526
law 27554
subst 27529 27525 27142 27553 27555
spec 27541 1 27542
spec 32 27517 27557
subst 27524 27526 27143 27556 27558
+ 27139 27263
+ 5 27560
+ 27512 27266
+ 17 27562
= 27563 25
= 27562 1
+ 10268 27138
+ 27137 27566
+ 1 27567
+ 11421 27568
+ 1173 27511
+ 27152 27570
+ 5 27571
+ 11424 27572
= 27573 1
+ 11421 27567
+ 1 27575
+ 11424 27571
+ 5 27577
= 27578 8
= 27577 1
+ 11421 27566
+ 27137 27581
+ 11424 27570
+ 27152 27583
= 27584 27170
+ 11424 27177
+ 11424 1
+ 1173 27587
= 27586 27588
+ 27190 1
+ 5 27590
= 27193 27591
all 27592
spec 34 11421 5570
spec 27593 10268 27594
spec 27589 27138 27595
refl 27582
law 27597
subst 27585 27581 27516 27596 27598
+ 11424 27170
+ 27152 27587
= 27600 27601
spec 27593 27137 27594
spec 27602 27566 27603
subst 27580 27582 27517 27599 27604
refl 27576
law 27606
subst 27579 27575 27517 27605 27607
+ 11424 8
+ 5 27587
= 27609 27610
spec 27593 1 27594
spec 27611 27567 27612
subst 27574 27576 27518 27608 27613
+ 27138 27263
+ 11421 27615
+ 27511 27266
+ 11424 27617
= 27618 27587
= 27617 1
+ 10268 127
+ 27137 27621
+ 1 27622
+ 286 27623
+ 1173 142
+ 27152 27625
+ 5 27626
+ 11470 27627
= 27628 1
+ 286 27622
+ 1 27630
+ 11470 27626
+ 5 27632
= 27633 8
= 27632 1
+ 286 27621
+ 27137 27636
+ 11470 27625
+ 27152 27638
= 27639 27170
+ 11470 27177
+ 1173 27186
= 27641 27642
+ 16868 8
+ 16868 1
+ 5 27645
= 27644 27646
all 27647
spec 34 286 5570
spec 27648 10268 27649
spec 27643 127 27650
refl 27637
law 27652
subst 27640 27636 27566 27651 27653
+ 11470 27170
+ 27152 27186
= 27655 27656
spec 27648 27137 27649
spec 27657 27621 27658
subst 27635 27637 27567 27654 27659
refl 27631
law 27661
subst 27634 27630 27567 27660 27662
+ 11470 8
+ 5 27186
= 27664 27665
spec 27648 1 27649
spec 27666 27622 27667
subst 27629 27631 27568 27663 27668
+ 127 27263
+ 286 27670
+ 142 27266
+ 11470 27672
= 27673 27186
= 27672 1
+ 127 27262
+ 1 27676
+ 142 27265
+ 5 27678
= 27679 8
= 27678 1
+ 127 10268
+ 27137 27682
+ 142 1173
+ 27152 27684
= 27685 27170
spec 16813 10268 16814
refl 27683
law 27688
subst 27686 27682 27621 27687 27689
+ 142 27170
+ 27152 143
= 27691 27692
+ 285 8
+ 5 1367
= 27694 27695
all 27696
spec 34 127 5570
spec 27697 27137 27698
spec 27693 10268 27699
subst 27681 27683 27622 27690 27700
refl 27677
law 27702
subst 27680 27676 27622 27701 27703
spec 27697 1 27698
spec 20460 27262 27705
subst 27675 27677 27623 27704 27706
refl 27671
law 27708
subst 27674 27670 27623 27707 27709
+ 27511 1
+ 11470 143
= 27711 27712
+ 16868 5
+ 27714 1
= 27715 27644
all 27716
spec 23 286 5570
spec 27717 127 27718
spec 27713 27263 27719
subst 27620 27671 27624 27710 27720
subst 27620 27624 27568 27669 27721
refl 27616
law 27723
subst 27619 27615 27568 27722 27724
+ 27512 1
+ 11424 27711
= 27726 27727
spec 27195 27138 27196
spec 27728 27263 27729
subst 27565 27616 27569 27725 27730
subst 27565 27569 27518 27614 27731
refl 27561
law 27733
subst 27564 27560 27518 27732 27734
+ 27513 1
+ 17 27726
= 27736 27737
spec 27207 27139 27208
spec 27738 27263 27739
subst 27515 27561 27519 27735 27740
subst 27515 27519 27143 27559 27741
+ 27140 25977
+ 27513 27129
= 27744 27736
= 27129 1
* 27256 1
* 27259 5
= 27748 1
* 27255 1
+ 55 27750
* 27258 5
+ 251 27752
= 27753 1
+ 1 27750
+ 5 27752
= 27756 8
= 27752 1
+ 19635 1417
* 11423 5
+ 27760 6562
= 27761 1
+ 27137 1417
+ 27152 6562
= 27764 27170
spec 11463 1 11464
refl 27763
law 27767
subst 27765 1417 10268 27766 27768
= 27761 17946
= 27760 1
* 142 10268
* 285 1173
= 27773 1
* 5871 285
* 286 1
* 5 1417
= 27776 27777
spec 85 142 14423
spec 27778 285 27779
* 1006 285
* 2012 621
= 27782 11462
spec 10269 1 10270
refl 27781
law 27785
subst 27783 1006 5871 27784 27786
= 1 27782
spec 11555 1 11556
spec 14472 285 27789
subst 27788 27781 27772 27790 27786
subst 27774 27781 27775 27787 27791
subst 27774 27775 27137 27780 27792
* 285 6562
= 27794 1417
refl 19636
law 27796
subst 27795 1417 10268 27766 27797
spec 11614 1 11615
subst 27771 19636 27772 27798 27799
subst 27771 27772 27137 27793 27800
refl 27759
law 27802
subst 27770 19635 27137 27801 27803
subst 27762 27763 27262 27769 27804
* 27258 1
+ 11612 1841
= 27806 27807
* 27412 1
* 27189 1
+ 27810 59
= 27809 27811
all 27812
spec 80 11413 5570
spec 27813 285 27814
spec 27808 1 27815
subst 27758 27759 27262 27805 27816
refl 27755
law 27818
subst 27757 27750 27262 27817 27819
+ 1 27752
= 27753 27821
refl 27751
law 27823
subst 27822 55 1 23190 27824
subst 27754 27755 27263 27820 27825
* 27259 1
+ 55 27806
= 27827 27828
spec 27462 27255 27463
spec 27829 1 27830
subst 27749 27751 27263 27826 27831
= 27129 64
subst 27833 25403 27256 27495 27132
subst 27746 27747 27263 27832 27834
refl 27743
law 27836
subst 27745 25977 27263 27835 27837
+ 1 27129
= 27135 27839
= 27126 1
= 27126 16812
= 27125 1
= 27125 70
refl 27120
law 27845
subst 27844 25403 27256 27495 27846
subst 27843 27289 27147 27333 27847
refl 27121
law 27849
subst 27842 27120 27147 27848 27850
subst 27841 27173 27140 27211 27851
+ 27121 25977
refl 27853
law 27854
subst 27840 27121 27140 27852 27855
subst 27136 27743 27510 27838 27856
subst 27136 27510 27143 27742 27857
subst 27136 27143 27114 27509 27858
subst 27128 25977 17 27134 27859
subst 27119 27121 621 27124 27860
mp 27115 27116 27861
intro 27862
mp 27112 5570 27863
intro 27864
gen 27865
mp 27106 5570 27866
intro 27867
dne 27868
mp 27103 5570 27869
intro 27870
gen 27871
mp 574 27099 27872
intro 27873
dne 27874
mp 588 27093 27875
intro 27876
intro 27877
intro 27878
gen 27879
gen 27880
gen 27881
gen 27882
gen 27883
mp 598 27086 27884
intro 27885
* 770 1452
+ 127 27887
= 27888 1
* 127 127
* 17 27890
* 1 27891
+ 17 2203
+ 5 27893
+ 27892 27894
+ 14413 27895
+ 14404 27896
+ 64 27897
* 5 1452
+ 27899 127
* 27900 322
+ 27901 17
= 1 27902
= 27902 1
+ 27892 27893
+ 14413 27905
+ 14404 27906
+ 64 27907
+ 27908 5
* 5 2198
* 142 142
* 127 27911
* 5 27912
+ 127 14415
+ 27913 27914
+ 14416 27915
+ 27910 27916
+ 9393 27917
+ 27918 17
= 27919 1
+ 27907 5
+ 64 27921
+ 27917 17
+ 9393 27923
+ 9393 1
= 27924 27925
= 27923 1
+ 27906 5
+ 14404 27928
+ 27916 17
+ 27910 27930
+ 27910 1
= 27931 27932
= 27930 1
+ 27905 5
+ 14413 27935
+ 27915 17
+ 14416 27937
+ 14416 1
= 27938 27939
= 27937 1
+ 27893 5
+ 27892 27942
+ 27914 17
+ 27913 27944
+ 27913 1
= 27945 27946
= 27944 1
+ 5 2203
+ 17 27949
+ 127 25
+ 17 128
= 27951 27952
spec 20461 5 20462
spec 27953 2203 27954
+ 2203 5
+ 17 27956
+ 14415 17
+ 127 27958
= 27959 128
+ 14415 1
+ 1 14415
= 27961 27962
spec 15 2203 5570
spec 27963 5 27964
refl 27957
law 27966
subst 27960 27956 27949 27965 27967
+ 27914 1
+ 127 27961
= 27969 27970
spec 20478 2203 20479
spec 27971 5 27972
subst 27948 27957 27950 27968 27973
subst 27948 27950 27894 27955 27974
refl 27943
law 27976
subst 27947 27942 27894 27975 27977
+ 27915 1
+ 27913 27969
= 27979 27980
* 285 285
* 142 27982
* 17 27983
+ 27984 5
+ 27985 1
+ 27984 8
= 27986 27987
all 27988
spec 23 27892 5570
spec 27989 27893 27990
spec 27981 5 27991
subst 27941 27943 27895 27978 27992
refl 27936
law 27994
subst 27940 27935 27895 27993 27995
+ 27916 1
+ 14416 27979
= 27997 27998
+ 11414 5
+ 28000 1
+ 11414 8
= 28001 28002
all 28003
spec 23 14413 5570
spec 28004 27905 28005
spec 27999 5 28006
subst 27934 27936 27896 27996 28007
refl 27929
law 28009
subst 27933 27928 27896 28008 28010
+ 27917 1
+ 27910 27997
= 28012 28013
* 17 901
+ 28015 5
+ 28016 1
+ 28015 8
= 28017 28018
all 28019
spec 23 14404 5570
spec 28020 27906 28021
spec 28014 5 28022
subst 27927 27929 27897 28011 28023
refl 27922
law 28025
subst 27926 27921 27897 28024 28026
+ 27918 1
+ 9393 28012
= 28028 28029
+ 27956 1
+ 2203 8
= 28031 28032
all 28033
spec 23 64 5570
spec 28034 27907 28035
spec 28030 5 28036
subst 27920 27922 27898 28027 28037
= 27902 42
= 27901 1
+ 14413 17
+ 64 28041
* 28042 20408
+ 14416 127
+ 9393 28044
* 28045 20453
= 28046 1
+ 64 14404
+ 28048 27906
+ 9393 27910
+ 28050 1
+ 9393 27932
= 28051 28052
spec 28034 14404 28035
spec 28053 27906 28054
* 64 20408
* 28041 20408
+ 28056 28057
* 9393 20453
* 28044 20453
+ 28059 28060
= 28061 1
+ 28048 28057
+ 28050 28060
= 28064 28051
= 28060 1
+ 14413 27892
+ 28067 27893
+ 14416 27913
+ 28069 1
+ 14416 27946
= 28070 28071
spec 28004 27892 28005
spec 28072 27893 28073
* 14413 20408
* 17 20408
+ 28075 28076
* 14416 20453
* 127 20453
+ 28078 28079
= 28080 1
+ 28067 28076
+ 28069 28079
= 28083 28070
= 28079 1
+ 14944 2203
* 127 51
+ 28087 14415
= 28088 27962
refl 28086
law 28090
subst 28089 14944 17 14945 28091
* 127 328
+ 28087 370
= 28093 28094
* 142 8
+ 1461 1006
= 28096 28097
all 28098
spec 74 17 5570
spec 28099 51 28100
spec 28095 127 28101
subst 28085 28086 27893 28092 28102
refl 28082
law 28104
subst 28084 28076 27893 28103 28105
+ 1 28079
= 28080 28107
= 28078 1
* 14413 51
* 14413 127
+ 28110 28111
* 14416 51
* 14416 142
+ 28113 28114
= 28115 1
+ 14413 28111
+ 14416 28114
= 28118 27939
= 28114 1
* 2203 127
* 1 28121
* 14415 142
* 5 28123
= 28124 59
spec 15408 127 15409
refl 28122
law 28127
subst 28125 28121 27891 28126 28128
* 14416 1
* 5 15406
= 28130 28131
spec 85 2203 14423
spec 28132 127 28133
subst 28120 28122 27892 28129 28134
refl 28117
law 28136
subst 28119 28111 27892 28135 28137
+ 1 28114
= 28115 28139
spec 53 14413 5570
refl 28112
law 28142
subst 28140 28110 14413 28141 28143
subst 28116 28117 28067 28138 28144
* 14416 328
+ 28113 28130
= 28146 28147
* 11414 8
* 11414 5
* 11414 1
+ 28150 28151
= 28149 28152
all 28153
spec 74 14413 5570
spec 28154 51 28155
spec 28148 127 28156
subst 28109 28112 28067 28145 28157
refl 28077
law 28159
subst 28108 28075 28067 28158 28160
subst 28081 28082 28068 28106 28161
* 28044 1
+ 28130 370
= 28163 28164
* 28000 1
+ 28151 59
= 28166 28167
all 28168
spec 80 14413 5570
spec 28169 17 28170
spec 28165 20408 28171
subst 28066 28077 28068 28162 28172
subst 28066 28068 27906 28074 28173
refl 28063
law 28175
subst 28065 28057 27906 28174 28176
+ 1 28060
= 28061 28178
= 28059 1
* 64 51
* 64 127
+ 28181 28182
* 9393 51
* 9393 142
+ 28184 28185
= 28186 1
+ 64 28182
+ 9393 28185
= 28189 27925
spec 14422 127 14424
refl 28188
law 28192
subst 28190 28182 14404 28191 28193
+ 1 28185
= 28186 28195
spec 53 64 5570
refl 28183
law 28198
subst 28196 28181 64 28197 28199
subst 28187 28188 28048 28194 28200
* 9393 328
+ 28184 14420
= 28202 28203
* 2203 8
* 2203 5
+ 28206 11428
= 28205 28207
all 28208
spec 74 64 5570
spec 28209 51 28210
spec 28204 127 28211
subst 28180 28183 28048 28201 28212
refl 28058
law 28214
subst 28179 28056 28048 28213 28215
subst 28062 28063 28049 28177 28216
* 28045 1
+ 14420 28163
= 28218 28219
* 27956 1
+ 11428 59
= 28221 28222
all 28223
spec 80 64 5570
spec 28224 28041 28225
spec 28220 20408 28226
subst 28047 28058 28049 28217 28227
subst 28047 28049 27908 28055 28228
* 28042 412
* 28045 322
= 28231 28218
= 322 1
spec 16813 51 16814
= 1 20465
= 20465 1
= 27473 208
refl 20432
law 28238
subst 28237 15932 127 15934 28239
addS 127 0
law 28241
subst 28236 20432 412 28240 28242
refl 20428
law 28244
subst 28235 20428 412 28243 28245
subst 28233 20428 20408 28234 28246
refl 28230
law 28248
subst 28232 412 20408 28247 28249
* 1 322
= 27901 28251
= 27900 1
+ 64 14413
+ 28254 17
+ 9393 14416
+ 28256 1
+ 9393 27939
= 28257 28258
spec 28034 14413 28035
spec 28259 17 28260
= 27900 17214
= 27899 1
* 1 27949
* 5 25
+ 9393 59
= 28265 28266
spec 73 5 27351
spec 28267 2203 28268
= 27899 59
= 1452 1
= 1452 42
refl 554
law 28273
subst 28272 462 2203 14452 28274
subst 28271 27956 27949 27965 28275
refl 557
law 28277
subst 28270 554 27949 28276 28278
subst 28263 28264 28254 28269 28279
refl 558
law 28281
subst 28262 557 28254 28280 28282
subst 28253 28255 28042 28261 28283
refl 559
law 28285
subst 28252 558 28042 28284 28286
subst 28040 28230 28043 28250 28287
subst 28040 28043 27908 28229 28288
refl 560
law 28290
subst 28039 559 27908 28289 28291
subst 27904 27909 27898 28038 28292
subst 27903 560 27898 28293 28291
+ 27892 27949
+ 14413 28295
+ 14404 28296
+ 64 28297
+ 17 28298
+ 17 14415
+ 27913 28300
+ 14416 28301
+ 27910 28302
+ 9393 28303
+ 127 28304
= 28305 1
+ 17 28297
+ 64 28307
+ 127 28303
+ 9393 28309
= 28310 27925
= 28309 1
+ 17 28296
+ 14404 28313
+ 127 28302
+ 27910 28315
= 28316 27932
= 28315 1
+ 17 28295
+ 14413 28319
+ 127 28301
+ 14416 28321
= 28322 27939
= 28321 1
+ 27892 27950
+ 127 28300
+ 27913 28326
= 28327 27946
refl 28325
law 28329
subst 28328 27950 27894 27955 28330
+ 127 27946
+ 27913 128
= 28332 28333
spec 20461 27892 20462
spec 28334 27949 28335
subst 28324 28325 27895 28331 28336
refl 28320
law 28338
subst 28323 28319 27895 28337 28339
+ 127 27939
+ 14416 128
= 28341 28342
spec 20461 14413 20462
spec 28343 28295 28344
subst 28318 28320 27896 28340 28345
refl 28314
law 28347
subst 28317 28313 27896 28346 28348
+ 127 27932
+ 27910 128
= 28350 28351
spec 20461 14404 20462
spec 28352 28296 28353
subst 28312 28314 27897 28349 28354
refl 28308
law 28356
subst 28311 28307 27897 28355 28357
+ 127 27925
+ 9393 128
= 28359 28360
spec 20461 64 20462
spec 28361 28297 28362
subst 28306 28308 27898 28358 28363
= 27888 128
= 27887 1
+ 1 1243
+ 51 28367
* 28368 27949
+ 5 10254
+ 51 28370
* 28371 28300
= 28372 1
+ 14404 28067
+ 64 28374
+ 27949 28375
+ 27910 28069
+ 9393 28377
+ 28300 28378
= 28379 1
+ 27892 2203
+ 14413 28381
+ 14404 28382
+ 64 28383
+ 5 28384
+ 27913 14415
+ 14416 28386
+ 27910 28387
+ 9393 28388
+ 17 28389
= 28390 1
+ 5 28383
+ 64 28392
+ 17 28388
+ 9393 28394
= 28395 27925
= 28394 1
+ 5 28382
+ 14404 28398
+ 17 28387
+ 27910 28400
= 28401 27932
= 28400 1
+ 5 28381
+ 14413 28404
+ 17 28386
+ 14416 28406
= 28407 27939
+ 17 27946
+ 27913 25
= 28409 28410
spec 27541 27892 27542
spec 28411 2203 28412
refl 28405
law 28414
subst 28408 28404 28295 28413 28415
+ 17 27939
+ 14416 25
= 28417 28418
spec 27541 14413 27542
spec 28419 28381 28420
subst 28403 28405 28296 28416 28421
refl 28399
law 28423
subst 28402 28398 28296 28422 28424
+ 17 27932
+ 27910 25
= 28426 28427
spec 27541 14404 27542
spec 28428 28382 28429
subst 28397 28399 28297 28425 28430
refl 28393
law 28432
subst 28396 28392 28297 28431 28433
+ 17 27925
+ 9393 25
= 28435 28436
spec 27541 64 27542
spec 28437 28383 28438
subst 28391 28393 28298 28434 28439
+ 2203 28375
+ 5 28441
+ 14415 28378
+ 17 28443
= 28444 25
= 28443 1
+ 2203 28374
+ 64 28447
+ 14415 28377
+ 9393 28449
= 28450 27925
= 28449 1
+ 2203 28067
+ 14404 28453
+ 14415 28069
+ 27910 28455
= 28456 27932
= 28455 1
+ 2203 27892
+ 14413 28459
+ 14415 27913
+ 14416 28461
= 28462 27939
spec 27963 27892 27964
refl 28460
law 28465
subst 28463 28459 28381 28464 28466
+ 14415 27939
+ 14416 27961
= 28468 28469
+ 11413 8
+ 11413 1
+ 5 28472
= 28471 28473
all 28474
spec 34 2203 5570
spec 28475 14413 28476
spec 28470 27892 28477
subst 28458 28460 28382 28467 28478
refl 28454
law 28480
subst 28457 28453 28382 28479 28481
+ 14415 27932
+ 27910 27961
= 28483 28484
spec 28475 14404 28476
spec 28485 28067 28486
subst 28452 28454 28383 28482 28487
refl 28448
law 28489
subst 28451 28447 28383 28488 28490
+ 14415 27925
+ 9393 27961
= 28492 28493
spec 28475 64 28476
spec 28494 28374 28495
subst 28446 28448 28384 28491 28496
refl 28442
law 28498
subst 28445 28441 28384 28497 28499
+ 28300 1
+ 17 27961
= 28501 28502
spec 27207 2203 27208
spec 28503 28375 28504
subst 28380 28442 28385 28500 28505
subst 28380 28385 28298 28440 28506
* 51 27949
* 28367 27949
+ 28508 28509
* 51 28300
* 28370 28300
+ 28511 28512
= 28513 1
+ 27949 28509
+ 28300 28512
= 28516 28501
= 28512 1
+ 14404 27892
+ 28254 28519
+ 27910 27913
+ 28256 28521
= 28522 1
+ 14413 28519
+ 64 28524
+ 14416 28521
+ 9393 28526
= 28527 27925
+ 14416 27932
+ 27910 27939
= 28529 28530
+ 11414 1
+ 5 28532
= 28002 28533
all 28534
spec 34 14413 5570
spec 28535 14404 28536
spec 28531 27892 28537
refl 28525
law 28539
subst 28528 28524 28374 28538 28540
spec 28259 28519 28260
subst 28523 28525 28375 28541 28542
* 1243 27949
+ 28264 28544
* 5 28300
* 10254 28300
+ 28546 28547
= 28548 1
+ 28254 28544
+ 28256 28547
= 28551 28257
= 28547 1
* 1243 5
* 1243 2203
+ 28554 28555
* 10254 17
* 10254 14415
+ 28557 28558
= 28559 1
+ 14404 28555
+ 27910 28558
= 28562 27932
= 28558 1
* 127 2203
* 1 28565
* 142 14415
* 5 28567
= 28568 59
= 28567 1
* 462 127
* 1451 142
= 28572 5871
refl 28571
law 28574
subst 28573 462 2203 14452 28575
= 1 28572
* 142 370
= 15360 28578
spec 14473 17 14474
spec 28579 127 28580
subst 28577 28571 28565 28581 28575
subst 28570 28571 28121 28576 28582
subst 28570 28121 27891 28126 28583
refl 28566
law 28585
subst 28569 28565 27891 28584 28586
spec 14459 2203 14460
subst 28564 28566 27892 28587 28588
refl 28561
law 28590
subst 28563 28555 27892 28589 28591
+ 1 28558
= 28559 28593
= 28557 1
* 5 161
= 28596 59
refl 13503
law 28598
subst 28597 163 14394 19618 28599
spec 14459 5 14460
subst 28595 13503 14404 28600 28601
refl 28556
law 28603
subst 28594 28554 14404 28602 28604
subst 28560 28561 28519 28592 28605
* 10254 25
+ 28557 14457
= 28607 28608
* 2193 8
* 2193 5
+ 28611 10256
= 28610 28612
all 28613
spec 74 1243 5570
spec 28614 5 28615
spec 28609 2203 28616
subst 28553 28556 28519 28606 28617
refl 28550
law 28619
subst 28552 28544 28519 28618 28620
+ 1 28547
= 28548 28622
refl 28545
law 28624
subst 28623 28264 28254 28269 28625
subst 28549 28550 28520 28621 28626
* 28370 1
+ 59 14457
= 28628 28629
spec 79 1243 27376
spec 28630 27949 28631
subst 28518 28545 28520 28627 28632
subst 28518 28520 28375 28543 28633
refl 28515
law 28635
subst 28517 28509 28375 28634 28636
+ 1 28512
= 28513 28638
= 28511 1
* 51 2203
+ 251 28641
* 51 14415
+ 8895 28643
= 28644 1
+ 5 28641
+ 17 28643
= 28647 25
spec 56 2203 5570
refl 28646
law 28650
subst 28648 28641 2203 28649 28651
+ 1 28643
= 28644 28653
spec 56 5 5570
refl 28642
law 28656
subst 28654 251 5 28655 28657
subst 28645 28646 27949 28652 28658
* 51 25
+ 8895 55
= 28660 28661
* 51 8
+ 251 55
= 28663 28664
all 28665
spec 74 51 5570
spec 28666 5 28667
spec 28662 2203 28668
subst 28640 28642 27949 28659 28669
refl 28510
law 28671
subst 28639 28508 27949 28670 28672
subst 28514 28515 28376 28637 28673
* 28371 1
+ 55 28628
= 28675 28676
spec 27462 28367 27463
spec 28677 27949 28678
subst 28373 28510 28376 28674 28679
subst 28373 28376 28298 28507 28680
* 28368 554
* 28371 1452
= 28683 28675
refl 28682
law 28685
subst 28684 554 27949 28276 28686
* 1 1452
= 27887 28688
= 770 1
+ 28367 51
+ 28370 51
= 28692 1
+ 51 1243
+ 1 28694
+ 5 328
+ 51 8
= 28696 28697
spec 34 1 5570
spec 33 51 28699
spec 28698 1243 28700
+ 1243 51
+ 1 28702
+ 10254 51
+ 5 28704
= 28705 8
+ 10254 1
+ 1 10254
= 28707 28708
spec 15 1243 5570
spec 28709 51 28710
refl 28703
law 28712
subst 28706 28702 28694 28711 28713
+ 28370 1
+ 5 28707
= 28715 28716
spec 22 1243 27249
spec 28717 51 28718
subst 28693 28703 28695 28714 28719
subst 28693 28695 28368 28701 28720
s 28367
= 1 28692
+ 28367 0
s 28724
+ 28370 0
s 28726
= 28727 208
add0 28367
law 28729
refl 28725
law 28731
subst 28728 28724 28367 28730 28732
addS 28367 0
law 28734
subst 28693 28725 28722 28733 28735
refl 28691
law 28737
subst 28723 28691 28722 28736 28738
= 770 208
= 672 1
* 20408 1
* 20453 5
= 28743 1
+ 55 370
+ 251 1461
= 28746 1
+ 1 370
+ 5 1461
= 28749 8
refl 28748
law 28751
subst 28750 370 1243 14465 28752
+ 1 1461
= 28746 28754
refl 28745
law 28756
subst 28755 55 1 23190 28757
subst 28747 28748 28367 28753 28758
* 20453 1
+ 55 1006
= 28760 28761
spec 27462 127 27463
spec 28762 1 28763
subst 28744 28745 28367 28759 28764
= 672 64
refl 417
law 28767
subst 28766 412 20408 28247 28768
subst 28741 28742 28367 28765 28769
refl 553
law 28771
subst 28740 417 28367 28770 28772
subst 28690 28722 28691 28739 28773
subst 28690 28691 28368 28721 28774
refl 555
law 28776
subst 28689 553 28368 28775 28777
subst 28366 28682 28369 28687 28778
subst 28366 28369 28298 28681 28779
refl 556
law 28781
subst 28365 555 28298 28780 28782
subst 27889 28299 27898 28364 28783
subst 27889 27898 560 28294 28784
gen 28785
gen 28786
gen 28787
gen 28788
mp 565 27886 28789
intro 28790
imp 532 26690
all 28792
imp 28793 89
all 28794
imp 28795 89
imp 219 28796
all 28797
spec 28797 1 5570
mp 107 28799 23353
intro 28800
imp 416 26690
all 28802
imp 28803 89
all 28804
imp 28805 89
imp 349 28806
imp 28797 28807
all 28808
imp 23110 543
all 28810
imp 28811 89
all 28812
imp 28813 89
imp 112 28814
ind 28797
s 21143
* 28817 1
* 271 0
s 28819
= 28818 28820
imp 28821 89
all 28822
imp 28823 89
imp 23110 28824
all 28825
spec 28812 0 5570
mp 28826 28827 23125
intro 28828
intro 28829
mp 28815 28816 28830
spec 25936 5 25937
mp 117 28832 25939
mp 349 28833 5570
mp 219 5570 28834
* 25430 17
s 28836
= 26700 28837
imp 28838 89
all 28839
imp 28840 89
imp 15556 28841
all 28842
imp 28843 89
all 28844
imp 28845 89
* 493 5
= 28847 26885
imp 28848 89
all 28849
imp 28850 89
imp 28851 89
all 28852
* 623 5
= 28854 26896
imp 28855 89
all 28856
imp 28857 89
imp 28858 89
all 28859
imp 28860 89
imp 1145 28861
imp 26832 28862
imp 25428 28863
imp 2905 28864
imp 21134 2561
imp 361 28866
all 28867
* 789 5
s 26921
= 28869 28870
imp 28871 89
all 28872
imp 28873 89
imp 28874 89
all 28875
imp 28876 89
imp 349 28877
imp 15543 28878
imp 28868 28879
imp 3744 28880
all 28881
imp 477 2285
imp 361 28883
all 28884
* 822 5
* 24742 1
s 28887
= 28886 28888
imp 28889 89
all 28890
imp 28891 89
imp 28892 89
all 28893
imp 28894 89
imp 349 28895
imp 488 28896
imp 28885 28897
imp 4024 28898
all 28899
all 28900
spec 509 127 5570
spec 28901 17 28902
spec 28882 17 28903
spec 28865 5 28904
mp 473 28905 5570
mp 484 28906 5570
spec 107 17 5570
mp 15441 28907 28908
mp 844 28909 5570
* 27026 17
s 28911
= 27054 28912
imp 28913 89
all 28914
imp 28915 89
imp 22745 28916
all 28917
imp 28918 89
all 28919
imp 28920 89
= 7 893
imp 28922 89
all 28923
imp 28924 89
* 25687 1
* 25718 17
s 28927
= 28926 28928
imp 28929 89
all 28930
imp 28931 89
imp 28925 28932
all 28933
imp 28934 89
all 28935
imp 28936 89
* 142 28912
+ 28938 17
* 27026 28939
s 28940
= 27054 28941
imp 28942 89
all 28943
imp 28944 89
imp 22745 28945
all 28946
* 17 26885
+ 28948 1
spec 28935 28949 5570
* 822 1
= 28951 5
imp 28952 89
all 28953
imp 28954 89
s 27129
* 26749 28956
* 127 28956
+ 28958 5
* 25430 28959
s 28960
= 1 28941
* 27026 1
s 28963
* 142 28964
+ 28965 1
* 27026 28966
s 28967
* 27028 28964
= 28968 28969
* 25718 1
s 28971
* 5 28972
+ 28973 1
* 25718 28974
s 28975
* 25718 5
s 28977
* 28978 28972
= 28976 28979
all 28980
spec 520 25430 5570
spec 28981 127 28982
spec 28970 5 28983
refl 28961
law 28985
subst 28962 28961 28957 28984 28986
imp 1499 89
* 27028 28912
= 27054 28989
imp 28990 89
all 28991
imp 28992 89
* 25718 285
s 28994
= 28951 28995
imp 28996 89
all 28997
imp 28998 89
* 28995 5
= 28951 29000
imp 29001 89
all 29002
imp 29003 89
imp 28999 29004
= 26978 17
imp 29006 89
all 29007
imp 29008 89
= 26978 69
imp 29010 89
all 29011
imp 29012 89
imp 29009 29013
all 29014
* 208 621
s 29016
spec 381 29017 5570
spec 29015 26749 29018
spec 29005 28956 29019
= 28926 28995
imp 29021 89
all 29022
imp 29023 89
imp 2909 29024
spec 29025 1 5570
spec 225 1 5570
spec 224 142 29027
spec 246 142 15557
mp 22745 29029 5570
mp 18395 29028 29030
mp 28988 29031 5570
mp 1460 29026 29032
mp 27058 29020 29033
mp 28993 5570 29034
intro 29035
* 25718 127
s 29037
* 28995 29038
= 28926 29039
imp 29040 89
all 29041
imp 29042 89
subst 3183 1 142 5570 6289
* 893 794
s 29045
* 29046 1
= 29047 5
imp 29048 89
all 29049
imp 29050 89
* 28956 26749
= 1 28989
* 27028 1
* 1 27028
= 29054 29055
spec 66 26749 5570
spec 29056 28956 29057
refl 28957
law 29059
subst 29053 28957 29052 29058 29060
* 24712 1
= 29062 28912
imp 29063 89
all 29064
imp 29065 89
= 29047 29038
imp 29067 89
all 29068
imp 29069 89
* 29038 5
= 29047 29071
imp 29072 89
all 29073
imp 29074 89
imp 29070 29075
* 1516 827
s 29077
* 29078 1
= 29079 17
imp 29080 89
all 29081
imp 29082 89
= 29079 69
imp 29084 89
all 29085
imp 29086 89
imp 29083 29087
all 29088
spec 381 24683 5570
spec 29089 28956 29090
spec 29076 26749 29091
* 24683 17
= 29093 28956
spec 29064 17 5570
mp 29094 29095 5570
intro 29096
mp 29066 29092 29097
subst 29051 29052 28957 29061 29098
subst 29043 142 1 29044 29099
mp 28993 5570 29100
intro 29101
mp 28988 29036 29102
intro 29103
dne 29104
subst 28955 28957 28961 28987 29105
intro 29106
gen 29107
mp 28947 28950 29108
intro 29109
mp 28937 5570 29110
intro 29111
gen 29112
mp 28850 5570 29113
intro 29114
dne 29115
mp 28921 5570 29116
intro 29117
gen 29118
mp 28853 28910 29119
intro 29120
dne 29121
mp 28846 5570 29122
intro 29123
gen 29124
mp 28795 28835 29125
intro 29126
dne 29127
intro 29128
intro 29129
gen 29130
mp 28809 28831 29131
mp 28798 28801 29132
intro 29133
intro 29134
gen 29135
gen 29136
mp 552 28791 29137
intro 29138
s 163
* 17 29140
+ 29141 5
* 127 29142
s 29143
= 29144 1
* 17 17
* 5 29146
* 1 29147
+ 1405 9393
+ 29148 29149
+ 51 29150
s 462
* 29152 29140
= 1 29153
= 29153 1
+ 51 9393
+ 51 1405
* 29156 29157
+ 51 2203
+ 51 14394
* 29159 29160
= 29161 1
+ 29148 9393
+ 29157 29163
* 5 27891
+ 29165 2203
+ 29160 29166
= 29167 1
+ 1405 29163
+ 51 29169
+ 14394 29166
+ 51 29171
= 29172 328
+ 29165 1
+ 14394 29174
+ 14394 1
+ 29165 29176
= 29175 29177
+ 2198 8
+ 2198 1
+ 5 29180
= 29179 29181
all 29182
spec 34 1405 5570
spec 29183 29148 29184
spec 29178 9393 29185
refl 29170
law 29187
subst 29173 29169 29150 29186 29188
+ 29160 1
+ 51 29176
= 29190 29191
+ 27458 1
= 29193 28697
all 29194
spec 23 51 5570
spec 29195 1405 29196
spec 29192 29163 29197
subst 29168 29170 29151 29189 29198
* 51 29157
* 9393 29157
+ 29200 29201
* 51 29160
* 2203 29160
+ 29203 29204
= 29205 1
+ 29157 29201
+ 29160 29204
= 29208 29190
= 29204 1
+ 9393 29148
+ 2203 1
+ 1 2203
= 29212 29213
spec 15 9393 5570
spec 29214 29148 29215
* 9393 1405
+ 28184 29217
* 2203 51
* 2203 14394
+ 29219 29220
= 29221 1
+ 9393 29217
+ 2203 29220
= 29224 29212
= 29220 1
* 1 29146
* 5 29227
* 5 27890
* 17 29229
= 29230 1
* 64 29146
spec 14422 29146 14424
* 59 29146
* 69 27890
* 1 27890
= 29235 29236
refl 29234
law 29238
subst 29237 59 64 14432 29239
= 1 29235
spec 84 29146 14437
subst 29241 29234 29228 29242 29239
subst 29231 29234 29232 29240 29243
subst 29231 29232 29148 29233 29244
* 17 1405
* 5 29246
* 127 14394
* 17 29248
= 29249 70
= 29248 1
* 1405 17
spec 15386 17 15387
* 70 17
* 163 127
= 29255 1243
refl 29254
law 29257
subst 29256 70 1405 15030 29258
= 1 29255
spec 10261 17 15396
subst 29260 29254 29246 29261 29258
subst 29251 29254 29252 29259 29262
subst 29251 29252 29227 29253 29263
refl 29247
law 29265
subst 29250 29246 29227 29264 29266
spec 11430 1405 11431
subst 29226 29247 29228 29267 29268
subst 29226 29228 29148 29245 29269
refl 29223
law 29271
subst 29225 29217 29148 29270 29272
+ 1 29220
= 29221 29274
spec 53 9393 5570
refl 29218
law 29277
subst 29275 28184 9393 29276 29278
subst 29222 29223 29211 29273 29279
* 2203 328
+ 29219 11428
= 29281 29282
* 14415 8
+ 15378 15406
= 29284 29285
all 29286
spec 74 9393 5570
spec 29287 51 29288
spec 29283 1405 29289
subst 29210 29218 29211 29280 29290
subst 29210 29211 29163 29216 29291
refl 29207
law 29293
subst 29209 29201 29163 29292 29294
+ 1 29204
= 29205 29296
= 29203 1
* 51 51
* 51 1405
+ 29299 29300
* 51 14394
+ 29299 29302
= 29303 1
+ 51 29300
+ 51 29302
= 29306 328
spec 56 1405 5570
refl 29305
law 29309
subst 29307 29300 1405 29308 29310
+ 1 29302
= 29303 29312
spec 56 51 5570
refl 29301
law 29315
subst 29313 29299 51 29314 29316
subst 29304 29305 29157 29311 29317
* 51 328
+ 29299 55
= 29319 29320
spec 28666 51 28667
spec 29321 1405 29322
subst 29298 29301 29157 29318 29323
refl 29202
law 29325
subst 29297 29200 29157 29324 29326
subst 29206 29207 29164 29295 29327
* 29159 1
+ 55 11428
= 29329 29330
spec 27462 9393 27463
spec 29331 29157 29332
subst 29162 29202 29164 29328 29333
subst 29162 29164 29151 29199 29334
* 29156 511
* 29159 29140
= 29337 29329
= 29140 1
+ 1405 51
+ 1 14394
= 29176 29341
spec 15 1405 5570
spec 29342 51 29343
s 1405
+ 14394 51
= 1 29346
= 29346 1
s 20937
+ 14394 0
s 29350
= 29351 208
refl 29349
law 29353
subst 29352 20937 1405 20939 29354
addS 1405 0
law 29356
subst 29348 29349 29345 29355 29357
refl 29340
law 29359
subst 29347 29340 29345 29358 29360
= 29140 208
refl 511
law 29363
subst 29362 70 1405 15030 29364
subst 29339 29345 29340 29361 29365
subst 29339 29340 29157 29344 29366
refl 29336
law 29368
subst 29338 511 29157 29367 29369
* 1 29140
= 29153 29371
= 29152 1
+ 9393 51
spec 29214 51 29215
s 9393
+ 2203 51
= 1 29377
= 29377 1
+ 9393 0
s 29380
+ 2203 0
s 29382
= 29383 208
add0 9393
law 29385
refl 29381
law 29387
subst 29384 29380 9393 29386 29388
addS 9393 0
law 29390
subst 29379 29381 29376 29389 29391
refl 29374
law 29393
subst 29378 29374 29376 29392 29394
= 29152 208
refl 516
law 29397
subst 29396 69 9393 9396 29398
subst 29373 29376 29374 29395 29399
subst 29373 29374 29156 29375 29400
refl 517
law 29402
subst 29372 516 29156 29401 29403
subst 29155 29336 29158 29370 29404
subst 29155 29158 29151 29335 29405
subst 29154 517 29151 29406 29403
+ 29150 51
+ 14394 2203
+ 29165 29409
+ 29410 51
= 29411 1
+ 51 29149
+ 29148 29413
+ 29165 328
+ 51 29174
= 29415 29416
* 17 27912
+ 29418 8
+ 29418 1
+ 5 29420
= 29419 29421
all 29422
spec 34 29148 5570
spec 29423 51 29424
spec 29417 29149 29425
+ 29149 51
+ 29148 29427
+ 29409 51
+ 29165 29429
= 29430 29174
= 29429 1
+ 1405 29156
+ 14394 328
= 29434 29191
spec 29183 51 29184
spec 29435 9393 29436
+ 1405 29374
+ 14394 29377
= 29439 29176
refl 29438
law 29441
subst 29440 29374 29156 29375 29442
+ 29409 1
+ 14394 29212
= 29444 29445
+ 2198 5
+ 29447 1
= 29448 29179
all 29449
spec 23 1405 5570
spec 29450 9393 29451
spec 29446 51 29452
subst 29432 29438 29433 29443 29453
subst 29432 29433 29413 29437 29454
refl 29428
law 29456
subst 29431 29427 29413 29455 29457
+ 29410 1
+ 29165 29444
= 29459 29460
+ 29418 5
+ 29462 1
= 29463 29419
all 29464
spec 23 29148 5570
spec 29465 29149 29466
spec 29461 51 29467
subst 29412 29428 29414 29458 29468
subst 29412 29414 29151 29426 29469
s 29150
= 1 29411
+ 29150 0
s 29473
+ 29410 0
s 29475
= 29476 208
add0 29150
law 29478
refl 29474
law 29480
subst 29477 29473 29150 29479 29481
addS 29150 0
law 29483
subst 29412 29474 29471 29482 29484
refl 29408
law 29486
subst 29472 29408 29471 29485 29487
= 29144 208
= 29143 1
* 1 9393
+ 29491 5
+ 1 29492
* 17 29493
+ 14410 17
+ 5 29495
* 127 29496
= 29497 1
* 17 29492
+ 70 29499
* 127 29495
+ 163 29501
= 29502 1
+ 1405 29499
+ 14394 29501
= 29505 29176
= 29501 1
* 17 29491
+ 29508 69
* 127 14410
+ 29510 462
= 29511 1
+ 29148 69
+ 29165 462
= 29514 29174
refl 29513
law 29516
subst 29515 69 9393 9396 29517
+ 1 462
= 29511 29519
= 29510 1
* 17 9393
* 1 29522
* 5 28565
= 29524 59
= 28565 1
* 9393 17
spec 11430 17 11431
* 69 17
= 28571 1243
refl 29529
law 29531
subst 29530 69 9393 9396 29532
= 1 28571
spec 11442 17 11448
subst 29534 29529 29522 29535 29532
subst 29526 29529 29527 29533 29536
subst 29526 29527 29147 29528 29537
refl 29523
law 29539
subst 29525 29522 29147 29538 29540
* 1405 9393
spec 15386 9393 15387
* 70 9393
* 163 2203
= 29545 14413
refl 29544
law 29547
subst 29546 70 1405 15030 29548
= 1 29545
spec 10261 9393 15396
subst 29550 29544 29508 29551 29548
subst 29521 29544 29542 29549 29552
subst 29521 29542 29523 29543 29553
subst 29521 29523 29148 29541 29554
refl 29509
law 29556
subst 29520 29508 29148 29555 29557
subst 29512 29513 29163 29518 29558
+ 14410 1
* 127 29560
+ 29510 370
= 29561 29562
spec 28099 29491 28100
spec 29563 5 29564
subst 29507 29509 29163 29559 29565
refl 29504
law 29567
subst 29506 29499 29163 29566 29568
+ 1 29501
= 29502 29570
refl 29500
law 29572
subst 29571 70 1405 15030 29573
subst 29503 29504 29169 29569 29574
spec 28099 1 28100
spec 27314 29492 29576
subst 29498 29500 29169 29575 29577
subst 29498 29169 29150 29186 29578
= 29143 370
= 29142 1
+ 29492 1
+ 29495 5
= 29583 1
+ 29491 13
+ 14410 8
+ 5 29560
= 29586 29587
* 17 14415
+ 29589 8
+ 29589 1
+ 5 29591
= 29590 29592
all 29593
spec 34 29491 5570
spec 29594 1 29595
spec 29588 5 29596
+ 29491 8
+ 14410 18
= 29599 29560
refl 29598
law 29601
subst 29600 8 13 17656 29602
+ 29495 1
+ 14410 25
= 29604 29605
+ 29589 5
+ 29607 1
= 29608 29590
all 29609
spec 23 29491 5570
spec 29610 5 29611
spec 29606 1 29612
subst 29584 29598 29585 29603 29613
subst 29584 29585 29493 29597 29614
= 29142 13
= 29141 1
* 5 29157
* 17 29160
= 29619 1
+ 5 29491
spec 16051 29491 16052
* 5 1405
+ 27299 29623
* 17 14394
+ 14944 29625
= 29626 1
+ 5 29623
+ 17 29625
= 29629 25
= 29625 1
* 64 17
spec 14422 17 14424
* 59 17
* 69 127
= 29635 1243
refl 29634
law 29637
subst 29636 59 64 14432 29638
= 1 29635
spec 84 17 14437
subst 29640 29634 29623 29641 29638
subst 29631 29634 29632 29639 29642
subst 29631 29632 29491 29633 29643
refl 29628
law 29645
subst 29630 29623 29491 29644 29646
+ 1 29625
= 29626 29648
refl 29624
law 29650
subst 29649 27299 5 20144 29651
subst 29627 29628 29621 29647 29652
spec 27330 1405 27331
subst 29620 29624 29621 29653 29654
subst 29620 29621 29492 29622 29655
= 29141 70
refl 512
law 29658
subst 29657 511 29157 29367 29659
subst 29617 29618 29492 29656 29660
refl 513
law 29662
subst 29616 512 29492 29661 29663
subst 29581 29582 29493 29615 29664
refl 514
law 29666
subst 29580 513 29493 29665 29667
subst 29490 29494 29150 29579 29668
refl 515
law 29670
subst 29489 514 29150 29669 29671
subst 29145 29471 29408 29488 29672
subst 29145 29408 29151 29470 29673
subst 29145 29151 517 29407 29674
gen 29675
gen 29676
gen 29677
mp 521 29139 29678
intro 29679
* 24070 5
* 24683 1
s 29682
= 29681 29683
imp 29684 89
all 29685
imp 29686 89
imp 29687 89
all 29688
imp 29689 89
= 58 285
imp 29691 89
all 29692
spec 25427 208 5570
spec 356 1 5570
mp 356 29694 29695
= 128 142
imp 29697 89
all 29698
imp 29699 89
spec 15564 127 15577
+ 208 5
= 29702 17
spec 530 5 5570
+ 6 17
= 29705 1
+ 51 13
+ 183 5
= 1 29708
= 29708 1
+ 20406 5
= 29711 1
+ 51 18
= 29713 328
refl 28697
law 29715
subst 29714 8 13 17656 29716
+ 20406 1
+ 51 25
= 29718 29719
spec 29195 5 29196
spec 29720 1 29721
subst 29712 28697 29707 29717 29722
= 29708 13
= 183 1
spec 16051 51 16052
= 1 20426
= 20426 1
= 20431 208
refl 23253
law 29730
subst 29729 16730 5 16732 29731
addS 5 0
law 29733
subst 29728 23253 6 29732 29734
refl 23249
law 29736
subst 29727 23249 6 29735 29737
subst 29725 23249 27458 29726 29738
refl 7
law 29740
subst 29724 6 27458 29739 29741
subst 29710 29193 29707 29723 29742
subst 29709 7 29707 29743 29741
+ 328 5
spec 29195 1 29196
spec 29194 5 29746
= 29705 42
refl 29702
law 29749
subst 29748 208 328 23273 29750
subst 29706 29745 29707 29747 29751
subst 29706 29707 7 29744 29752
subst 29706 7 17 5570 29753
mp 29703 29704 29754
intro 29755
mp 532 29701 29756
mp 29700 29757 5570
mp 1145 29696 29758
* 25569 5
s 29062
= 29760 29761
imp 29762 89
all 29763
imp 29764 89
imp 29765 89
all 29766
imp 29767 89
* 24070 1
* 24069 24069
* 24069 29770
s 29771
= 29769 29772
imp 29773 89
all 29774
= 328 24069
imp 29776 89
all 29777
imp 29778 89
spec 460 489 5570
= 328 672
imp 29781 89
all 29782
imp 29783 89
imp 361 29784
imp 21088 29785
spec 368 183 5570
spec 29786 285 29787
mp 21084 29788 26863
mp 3744 29789 5570
mp 29779 29780 29790
* 667 794
s 29792
* 29793 5
s 29047
= 29794 29795
imp 29796 89
all 29797
imp 29798 89
imp 29799 89
all 29800
imp 29801 89
* 322 17
* 322 25568
* 29803 29804
+ 29805 5
* 25569 29806
= 29807 29761
imp 29808 89
all 29809
imp 29810 89
* 412 24069
* 9031 29812
+ 29813 1
spec 29800 29814 5570
* 24070 29814
* 24683 29813
s 29817
= 29816 29818
spec 29809 29813 5570
= 29807 1
* 24070 29813
+ 29822 29769
* 25569 29805
+ 29824 29760
= 29825 1
+ 29822 29772
* 25568 25568
* 25568 29828
s 29829
+ 29824 29830
= 29831 1
* 622 29813
s 29833
+ 29822 29834
* 24621 29805
s 29836
+ 29824 29837
= 29838 1
+ 24070 622
* 29840 29813
s 29841
+ 25569 24621
* 29843 29805
s 29844
* 1 29805
s 29846
= 29845 29847
= 1 24712
= 24712 1
+ 412 183
* 29851 621
s 29852
+ 322 412
* 29854 628
s 29855
= 29856 1
+ 24069 622
s 29858
= 1 29843
+ 25569 1
+ 25568 1
s 29862
= 29861 29863
spec 11 24069 5570
spec 29864 622 29865
refl 29840
law 29867
subst 29860 29840 29859 29866 29868
= 29856 208
* 29854 1
+ 675 417
= 29871 29872
+ 667 5
* 29874 1
+ 26154 59
= 29875 29876
all 29877
spec 80 412 5570
spec 29878 183 29879
spec 29873 621 29880
refl 29853
law 29882
subst 29870 29852 29858 29881 29883
subst 29857 29859 29840 29869 29884
s 16824
= 24712 29886
+ 412 17
s 29888
= 1 29854
addS 412 17
law 29891
refl 29851
law 29893
subst 29890 29851 29889 29892 29894
= 667 208
+ 322 127
= 1 29897
refl 29888
law 29899
subst 29898 29888 142 5570 29900
refl 322
law 29902
subst 29896 142 29888 29901 29903
subst 27469 29889 29851 29895 29904
refl 24683
law 29906
subst 29887 322 29851 29905 29907
subst 29850 29853 29840 29885 29908
subst 29849 24683 29840 29909 29907
refl 29842
law 29911
subst 29848 29840 24683 29910 29912
+ 29822 29833
s 29914
+ 29824 29836
s 29916
= 29917 208
= 1 29844
* 29843 1
* 25569 1
* 24621 1
+ 29921 29922
= 29920 29923
+ 29793 5
* 29925 1
* 29793 1
+ 29927 59
= 29926 29928
all 29929
spec 80 24070 5570
spec 29930 622 29931
spec 29924 29813 29932
refl 29841
law 29934
subst 29919 29841 29914 29933 29935
refl 29915
law 29937
subst 29918 29914 29841 29936 29938
addS 29822 29833
law 29940
subst 29839 29915 29842 29939 29941
subst 29839 29842 29818 29913 29942
+ 29824 208
= 29831 29944
= 1 29836
= 29836 1
* 183 9031
* 621 29812
* 29948 29949
* 628 29804
* 1 29951
= 29952 29829
* 412 29803
= 1 29954
= 29954 1
* 412 21155
* 412 17
* 322 29958
= 29959 675
refl 29957
law 29961
subst 29960 21155 621 5570 29962
+ 14410 14394
+ 9393 29964
+ 5 29965
= 1 29959
= 29959 1
+ 5 9393
* 20408 29969
* 20453 27893
= 29971 1
+ 29969 29964
+ 27893 1
+ 17 29212
= 29974 29975
spec 27207 9393 27208
spec 29976 29964 29977
* 51 29969
* 127 29969
+ 29979 29980
* 51 27893
* 142 27893
+ 29982 29983
= 29984 1
+ 29969 29980
+ 27893 29983
= 29987 29974
= 29983 1
+ 14394 14410
+ 1 2198
= 29180 29991
spec 15 14394 5570
spec 29992 14410 29993
* 127 9393
+ 163 29995
* 142 2203
+ 161 29997
= 29998 1
+ 14394 29995
+ 2198 29997
= 30001 29180
= 29997 1
* 5 462
* 17 1451
= 30005 70
refl 30004
law 30007
subst 30006 462 2203 14452 30008
* 14394 17
spec 14486 17 14487
* 163 17
* 161 127
= 30013 1243
refl 30012
law 30015
subst 30014 163 14394 19618 30016
= 1 30013
spec 19624 17 19625
subst 30018 30012 29995 30019 30016
subst 30003 30012 30010 30017 30020
subst 30003 30010 30004 30011 30021
subst 30003 30004 14410 30009 30022
refl 30000
law 30024
subst 30002 29995 14410 30023 30025
+ 1 29997
= 29998 30027
refl 29996
law 30029
subst 30028 163 14394 19618 30030
subst 29999 30000 29990 30026 30031
* 142 25
+ 161 1006
= 30033 30034
* 285 8
+ 2012 1417
= 30036 30037
all 30038
spec 74 127 5570
spec 30039 5 30040
spec 30035 9393 30041
subst 29989 29996 29990 30032 30042
subst 29989 29990 29964 29994 30043
refl 29986
law 30045
subst 29988 29980 29964 30044 30046
+ 1 29983
= 29984 30048
= 29982 1
* 51 9393
+ 251 30051
+ 8895 28641
= 30053 1
+ 5 30051
+ 17 28641
= 30056 25
spec 56 9393 5570
refl 30055
law 30059
subst 30057 30051 9393 30058 30060
+ 1 28641
= 30053 30062
refl 30052
law 30064
subst 30063 251 5 28655 30065
subst 30054 30055 29969 30061 30066
spec 28662 9393 28668
subst 30050 30052 29969 30067 30068
refl 29981
law 30070
subst 30049 29979 29969 30069 30071
subst 29985 29986 29973 30047 30072
spec 28762 29969 28763
subst 29972 29981 29973 30073 30074
subst 29972 29973 29966 29978 30075
* 20408 21155
* 20453 29958
= 30078 28760
= 29958 1
* 20406 5
* 20408 17
= 30082 1
+ 251 69
+ 8895 462
= 30085 1
+ 5 69
+ 17 462
= 30088 25
refl 30087
law 30090
subst 30089 69 9393 9396 30091
= 30085 29519
refl 30084
law 30094
subst 30093 251 5 28655 30095
subst 30086 30087 29969 30092 30096
= 28742 28745
spec 27462 17 27463
spec 30098 5 30099
subst 30083 30084 29969 30097 30100
= 29958 1405
refl 21155
law 30103
subst 30102 183 20406 20443 30104
subst 30080 30081 29969 30101 30105
refl 30077
law 30107
subst 30079 21155 29969 30106 30108
* 1 29958
= 29959 30110
subst 30111 412 20408 28247 29962
subst 29968 30077 29970 30109 30112
subst 29968 29970 29966 30076 30113
subst 29967 29957 29966 30114 29962
+ 5 14394
* 20406 30116
+ 17 2198
* 20408 30118
= 30119 1
+ 9393 14410
+ 30116 30121
+ 2203 29589
+ 30118 30123
= 30124 1
+ 14394 30121
+ 5 30126
+ 2198 30123
+ 17 30128
= 30129 25
= 30128 1
+ 9393 29990
+ 2198 29589
+ 2203 30133
= 30134 29212
refl 30132
law 30136
subst 30135 29990 29964 29994 30137
+ 2198 29212
+ 2203 29180
= 30139 30140
+ 901 8
+ 901 1
+ 5 30143
= 30142 30144
all 30145
spec 34 14394 5570
spec 30146 9393 30147
spec 30141 14410 30148
subst 30131 30132 29965 30138 30149
refl 30127
law 30151
subst 30130 30126 29965 30150 30152
+ 30118 1
+ 17 29180
= 30154 30155
spec 27207 14394 27208
spec 30156 30121 30157
subst 30125 30127 29966 30153 30158
* 51 30116
* 17 30116
+ 30160 30161
* 51 30118
* 127 30118
+ 30163 30164
= 30165 1
+ 30116 30161
+ 30118 30164
= 30168 30154
= 30164 1
+ 69 29625
* 127 2198
+ 462 30172
= 30173 1
+ 9393 29625
+ 2203 30172
= 30176 29212
= 30172 1
* 9393 127
spec 11430 127 11431
* 462 142
= 30181 5871
refl 29635
law 30183
subst 30182 69 9393 9396 30184
= 1 30181
spec 11442 127 11448
subst 30186 29635 29625 30187 30184
subst 30178 29635 30179 30185 30188
subst 30178 30179 14410 30180 30189
refl 30175
law 30191
subst 30177 29625 14410 30190 30192
+ 1 30172
= 30173 30194
refl 30171
law 30196
subst 30195 69 9393 9396 30197
subst 30174 30175 30121 30193 30198
* 127 25
+ 462 370
= 30200 30201
spec 28099 5 28100
spec 30202 14394 30203
subst 30170 30171 30121 30199 30204
refl 30167
law 30206
subst 30169 30161 30121 30205 30207
+ 1 30164
= 30165 30209
= 30163 1
+ 251 29302
* 51 2198
+ 8895 30213
= 30214 1
+ 5 29302
+ 17 30213
= 30217 25
spec 56 14394 5570
refl 30216
law 30220
subst 30218 29302 14394 30219 30221
+ 1 30213
= 30214 30223
refl 30212
law 30225
subst 30224 251 5 28655 30226
subst 30215 30216 30116 30222 30227
spec 28662 14394 28668
subst 30211 30212 30116 30228 30229
refl 30162
law 30231
subst 30210 30160 30116 30230 30232
subst 30166 30167 30122 30208 30233
spec 30098 30116 30099
subst 30120 30162 30122 30234 30235
subst 30120 30122 29966 30159 30236
* 20406 9031
* 20408 29803
= 30239 28742
= 29803 1
* 20408 5
* 20453 17
= 30243 1
+ 251 163
+ 8895 161
= 30246 1
+ 5 163
+ 17 161
= 30249 25
refl 30248
law 30251
subst 30250 163 14394 19618 30252
+ 1 161
= 30246 30254
refl 30245
law 30256
subst 30255 251 5 28655 30257
subst 30247 30248 30116 30253 30258
spec 28762 5 28763
subst 30244 30245 30116 30259 30260
= 29803 1405
refl 9031
law 30263
subst 30262 412 20408 28247 30264
subst 30241 30242 30116 30261 30265
refl 30238
law 30267
subst 30240 9031 30116 30266 30268
* 1 29803
= 29954 30270
refl 29948
law 30272
subst 30271 183 20406 20443 30273
subst 29956 30238 30117 30269 30274
subst 29956 30117 29966 30237 30275
subst 29956 29966 29957 30115 30276
subst 29956 29957 24069 29963 30277
subst 29955 29948 24069 30278 30273
* 25568 1
= 30280 29829
= 1 29951
= 29951 1
* 621 412
* 30284 24069
* 628 322
* 30286 25568
* 1 25568
= 30287 30288
spec 16825 412 16826
refl 30285
law 30291
subst 30289 30284 24069 30290 30292
= 1 30287
* 30286 1
* 628 675
= 30295 30296
spec 16848 412 16849
spec 30297 24069 30298
subst 30294 30285 29949 30299 30292
subst 30283 30285 29770 30293 30300
refl 29949
law 30302
subst 30282 29949 29770 30301 30303
refl 29771
law 30305
subst 30281 29770 29949 30304 30306
subst 29953 24069 29948 30279 30307
* 29803 1
* 24621 30309
* 29954 2337
= 30310 30311
* 24667 59
* 672 8739
= 30313 30314
all 30315
* 22040 59
* 967 70
= 30317 30318
all 30319
all 30320
spec 468 183 5570
spec 30321 621 30322
spec 30316 9031 30323
spec 30312 29812 30324
subst 29947 29950 29771 30308 30325
refl 29833
law 30327
subst 29946 29833 29771 30326 30328
refl 29827
law 30330
subst 29945 29771 29833 30329 30331
subst 29832 29835 29818 29943 30332
+ 29824 1
= 29825 30334
refl 29823
law 30336
subst 30335 29769 29772 5570 30337
subst 29826 29827 29818 30333 30338
+ 29805 1
* 25569 30340
+ 29824 29921
= 30341 30342
* 29793 8
+ 29794 29927
= 30344 30345
all 30346
spec 74 24070 5570
spec 30347 29813 30348
spec 30343 1 30349
subst 29821 29823 29818 30339 30350
mp 29819 29820 30351
intro 30352
mp 29811 29815 30353
intro 30354
mp 29802 5570 30355
intro 30356
gen 30357
mp 29775 29791 30358
intro 30359
dne 30360
mp 29768 5570 30361
intro 30362
gen 30363
mp 29693 29759 30364
intro 30365
dne 30366
mp 29690 5570 30367
intro 30368
gen 30369
mp 348 5570 30370
intro 30371
dne 30372
intro 30373
intro 30374
intro 30375
intro 30376
gen 30377
gen 30378
gen 30379
gen 30380
mp 510 29680 30381
intro 30382
* 1451 69
= 30384 1
* 127 83
* 127 69
* 142 30387
= 30388 1
* 127 14421
* 161 163
= 1 30391
spec 19624 70 19625
refl 464
law 30394
subst 30392 464 30390 30393 30395
= 30388 1006
= 30387 1
* 17 163
= 1 30399
= 30399 1
= 30399 70
refl 14421
law 30403
subst 30402 70 1405 15030 30404
subst 30401 29623 29491 29644 30405
subst 30400 14421 29491 30406 30404
* 17 64
= 29995 1
= 30004 59
refl 2433
law 30411
subst 30410 69 9393 9396 30412
* 1405 5
spec 15386 5 15387
* 70 5
= 30012 1405
refl 30416
law 30418
subst 30417 70 1405 15030 30419
= 1 30012
spec 10261 5 15396
subst 30421 30416 30408 30422 30419
subst 30409 30416 30414 30420 30423
subst 30409 30414 2433 30415 30424
subst 30409 2433 29491 30413 30425
= 30387 370
refl 83
law 30428
subst 30427 59 64 14432 30429
subst 30398 30408 29491 30426 30430
subst 30398 29491 14421 30407 30431
refl 30386
law 30433
subst 30397 83 14421 30432 30434
subst 30389 30390 464 30396 30435
spec 28579 59 28580
subst 30385 30386 464 30436 30437
gen 30438
gen 30439
gen 30440
gen 30441
mp 469 30383 30442
intro 30443
* 17 29146
s 30445
= 21158 30446
imp 30447 89
all 30448
imp 30449 89
s 59
* 6 30451
= 30452 455
spec 30448 30451 5570
s 64
* 208 30455
* 1 1
* 1 30457
s 30458
= 30456 30459
* 6 5
s 30461
* 24303 30462
= 30463 1
+ 30457 30458
+ 30457 30465
+ 30457 30466
+ 1 30467
+ 1 30468
+ 1 30469
+ 51 30470
+ 51 30471
* 208 208
* 208 30473
s 30474
* 6 6
* 6 30476
s 30477
= 1 30478
= 30478 1
+ 30471 51
+ 453 454
+ 453 30482
+ 453 30483
+ 5 30484
+ 5 30485
+ 5 30486
+ 51 30487
+ 30488 51
= 30489 1
+ 30470 51
+ 51 30491
+ 30487 51
+ 51 30493
= 30494 328
= 30493 1
+ 51 30469
+ 1 30497
spec 28698 30469 28700
+ 30469 51
+ 1 30500
+ 30486 51
+ 5 30502
= 30503 8
= 30502 1
+ 51 30468
+ 1 30506
spec 28698 30468 28700
+ 30468 51
+ 1 30509
+ 30485 51
+ 5 30511
= 30512 8
= 30511 1
+ 51 30467
+ 1 30515
spec 28698 30467 28700
+ 30467 51
+ 1 30518
+ 30484 51
+ 5 30520
= 30521 8
= 30520 1
+ 51 30466
+ 30457 30524
+ 453 328
+ 453 1
+ 51 30527
= 30526 30528
+ 29146 8
+ 29146 1
+ 5 30531
= 30530 30532
all 30533
spec 34 30457 5570
spec 30534 51 30535
spec 30529 30466 30536
+ 30466 51
+ 30457 30538
+ 30483 51
+ 453 30540
= 30541 30527
= 30540 1
+ 51 30465
+ 30457 30544
spec 30529 30465 30536
+ 30465 51
+ 30457 30547
+ 30482 51
+ 453 30549
= 30550 30527
= 30549 1
+ 51 30458
+ 30457 30553
spec 30529 30458 30536
+ 30458 51
+ 30457 30556
+ 454 51
+ 453 30558
= 30559 30527
+ 454 1
+ 1 454
= 30561 30562
spec 15 30458 5570
spec 30563 51 30564
refl 30557
law 30566
subst 30560 30556 30553 30565 30567
+ 30482 1
+ 453 30561
= 30569 30570
+ 29146 5
+ 30572 1
= 30573 30530
all 30574
spec 23 30457 5570
spec 30575 30458 30576
spec 30571 51 30577
subst 30552 30557 30554 30568 30578
subst 30552 30554 30544 30555 30579
refl 30548
law 30581
subst 30551 30547 30544 30580 30582
+ 30483 1
+ 453 30569
= 30584 30585
spec 30575 30465 30576
spec 30586 51 30587
subst 30543 30548 30545 30583 30588
subst 30543 30545 30524 30546 30589
refl 30539
law 30591
subst 30542 30538 30524 30590 30592
+ 30484 1
+ 453 30584
= 30594 30595
spec 30575 30466 30576
spec 30596 51 30597
subst 30523 30539 30525 30593 30598
subst 30523 30525 30515 30537 30599
refl 30519
law 30601
subst 30522 30518 30515 30600 30602
+ 30485 1
+ 5 30594
= 30604 30605
spec 22 30467 27249
spec 30606 51 30607
subst 30514 30519 30516 30603 30608
subst 30514 30516 30506 30517 30609
refl 30510
law 30611
subst 30513 30509 30506 30610 30612
+ 30486 1
+ 5 30604
= 30614 30615
spec 22 30468 27249
spec 30616 51 30617
subst 30505 30510 30507 30613 30618
subst 30505 30507 30497 30508 30619
refl 30501
law 30621
subst 30504 30500 30497 30620 30622
+ 30487 1
+ 5 30614
= 30624 30625
spec 22 30469 27249
spec 30626 51 30627
subst 30496 30501 30498 30623 30628
subst 30496 30498 30471 30499 30629
refl 30492
law 30631
subst 30495 30491 30471 30630 30632
+ 30488 1
+ 51 30624
= 30634 30635
spec 29195 30470 29196
spec 30636 51 30637
subst 30490 30492 30472 30633 30638
s 30471
= 1 30489
+ 30471 0
s 30642
+ 30488 0
s 30644
= 30645 208
add0 30471
law 30647
refl 30643
law 30649
subst 30646 30642 30471 30648 30650
addS 30471 0
law 30652
subst 30490 30643 30640 30651 30653
refl 30481
law 30655
subst 30641 30481 30640 30654 30656
= 30478 208
= 30477 1
+ 1 30457
+ 1 30660
+ 51 30661
* 328 30662
+ 5 453
+ 5 30664
+ 51 30665
* 27458 30666
= 30667 1
+ 1 30466
+ 30662 30669
+ 5 30483
+ 30666 30671
= 30672 1
+ 30661 30669
+ 51 30674
+ 30665 30671
+ 51 30676
= 30677 328
= 30676 1
+ 30660 30669
+ 1 30680
+ 30664 30671
+ 5 30682
= 30683 8
= 30682 1
+ 30457 30669
+ 1 30686
+ 453 30671
+ 5 30688
= 30689 8
+ 453 8
+ 5 30527
= 30691 30692
spec 30534 1 30535
spec 30693 30466 30694
refl 30687
law 30696
subst 30690 30686 30468 30695 30697
+ 30664 1
= 30699 30692
spec 22 30457 27249
spec 30700 30669 30701
subst 30685 30687 30469 30698 30702
refl 30681
law 30704
subst 30684 30680 30469 30703 30705
+ 30665 1
+ 5 30699
= 30707 30708
spec 22 30660 27249
spec 30709 30669 30710
subst 30679 30681 30470 30706 30711
refl 30675
law 30713
subst 30678 30674 30470 30712 30714
+ 30666 1
+ 51 30707
= 30716 30717
spec 29195 30661 29196
spec 30718 30669 30719
subst 30673 30675 30471 30715 30720
* 51 30662
* 1 30662
+ 30722 30723
* 51 30666
* 5 30666
+ 30725 30726
= 30727 1
+ 30662 30723
+ 30666 30726
= 30730 30716
= 30726 1
* 1 30661
+ 52 30733
* 5 30665
+ 27299 30735
= 30736 1
+ 1 30733
+ 5 30735
= 30739 8
= 30735 1
* 1 30660
+ 30457 30742
* 5 30664
+ 453 30744
= 30745 30527
* 5 8
+ 453 59
= 30747 30748
spec 73 1 27351
spec 30749 30457 30750
refl 30743
law 30752
subst 30746 30742 30465 30751 30753
spec 30749 30660 30750
subst 30741 30743 30466 30754 30755
refl 30738
law 30757
subst 30740 30733 30466 30756 30758
+ 1 30735
= 30736 30760
refl 30734
law 30762
subst 30761 52 1 9842 30763
subst 30737 30738 30669 30759 30764
spec 27365 30661 27366
subst 30732 30734 30669 30765 30766
refl 30729
law 30768
subst 30731 30723 30669 30767 30769
+ 1 30726
= 30727 30771
= 30725 1
* 51 30661
+ 29299 30774
* 51 30665
+ 29299 30776
= 30777 1
+ 51 30774
+ 51 30776
= 30780 328
= 30776 1
* 51 30660
+ 55 30783
* 51 30664
+ 251 30785
= 30786 1
+ 1 30783
+ 5 30785
= 30789 8
= 30785 1
* 51 30457
+ 55 30792
* 51 453
+ 251 30794
= 30795 1
+ 1 30792
+ 5 30794
= 30798 8
spec 56 30457 5570
refl 30797
law 30801
subst 30799 30792 30457 30800 30802
+ 1 30794
= 30795 30804
refl 30793
law 30806
subst 30805 55 1 23190 30807
subst 30796 30797 30660 30803 30808
spec 28666 1 28667
spec 28665 30457 30810
subst 30791 30793 30660 30809 30811
refl 30788
law 30813
subst 30790 30783 30660 30812 30814
+ 1 30785
= 30786 30816
refl 30784
law 30818
subst 30817 55 1 23190 30819
subst 30787 30788 30661 30815 30820
spec 28665 30660 30810
subst 30782 30784 30661 30821 30822
refl 30779
law 30824
subst 30781 30774 30661 30823 30825
+ 1 30776
= 30777 30827
refl 30775
law 30829
subst 30828 29299 51 29314 30830
subst 30778 30779 30662 30826 30831
spec 29321 30661 29322
subst 30773 30775 30662 30832 30833
refl 30724
law 30835
subst 30772 30722 30662 30834 30836
subst 30728 30729 30670 30770 30837
spec 27462 1 27463
spec 27461 30662 30839
subst 30668 30724 30670 30838 30840
subst 30668 30670 30471 30721 30841
* 328 30473
* 27458 30476
= 30844 27459
= 30476 1
* 328 328
* 27458 27458
= 30848 1
+ 328 30660
spec 29194 30660 29746
* 1 328
+ 29319 30852
* 51 27458
* 5 27458
+ 30854 30855
= 30856 1
+ 328 30852
+ 27458 30855
= 30859 29193
= 30855 1
+ 52 30457
+ 27299 453
+ 1 453
= 30863 30864
refl 30862
law 30866
subst 30865 52 1 9842 30867
spec 27365 1 27366
subst 30861 30862 30660 30868 30869
refl 30858
law 30871
subst 30860 30852 30660 30870 30872
+ 1 30855
= 30856 30874
= 30854 1
+ 29299 251
= 30877 1
+ 51 55
+ 51 251
= 30880 328
refl 30879
law 30882
subst 30881 55 1 23190 30883
+ 1 251
= 30877 30885
refl 29320
law 30887
subst 30886 29299 51 29314 30888
subst 30878 30879 328 30884 30889
spec 29321 1 29322
subst 30876 29320 328 30890 30891
refl 30853
law 30893
subst 30875 29319 328 30892 30894
subst 30857 30858 30850 30873 30895
spec 27461 328 30839
subst 30849 30853 30850 30896 30897
subst 30849 30850 30662 30851 30898
* 328 208
* 27458 6
= 30901 27459
refl 30900
law 30903
subst 30902 208 328 23273 30904
* 1 6
= 30476 30906
refl 30473
law 30908
subst 30907 208 328 23273 30909
subst 30846 30900 30847 30905 30910
subst 30846 30847 30662 30899 30911
refl 30843
law 30913
subst 30845 30473 30662 30912 30914
* 1 30476
= 30477 30916
refl 30474
law 30918
subst 30917 208 328 23273 30919
subst 30659 30843 30663 30915 30920
subst 30659 30663 30471 30842 30921
refl 30475
law 30923
subst 30658 30474 30471 30922 30924
subst 30480 30640 30481 30657 30925
subst 30480 30481 30472 30639 30926
subst 30479 30475 30472 30927 30924
+ 51 328
+ 51 30660
* 30929 30930
+ 51 27458
+ 51 30664
* 30932 30933
= 30934 1
+ 1 30669
+ 51 30936
+ 30930 30937
+ 5 30671
+ 51 30939
+ 30933 30940
= 30941 1
+ 30660 30937
+ 51 30943
+ 30664 30940
+ 51 30945
= 30946 328
= 30945 1
+ 30457 30937
+ 1 30949
+ 453 30940
+ 5 30951
= 30952 8
= 30951 1
+ 30457 30936
+ 51 30955
+ 453 30939
+ 51 30957
= 30958 328
= 30957 1
spec 30693 30669 30694
subst 30960 30687 30469 30698 30961
refl 30956
law 30963
subst 30959 30955 30469 30962 30964
spec 30529 30936 30536
subst 30954 30956 30497 30965 30966
refl 30950
law 30968
subst 30953 30949 30497 30967 30969
spec 30700 30937 30701
subst 30948 30950 30498 30970 30971
subst 30948 30498 30471 30499 30972
refl 30944
law 30974
subst 30947 30943 30471 30973 30975
+ 30933 1
+ 51 30699
= 30977 30978
spec 29195 30660 29196
spec 30979 30937 30980
subst 30942 30944 30472 30976 30981
* 51 30930
* 328 30930
+ 30983 30984
* 51 30933
* 27458 30933
+ 30986 30987
= 30988 1
+ 30930 30984
+ 30933 30987
= 30991 30977
= 30987 1
+ 1 30465
+ 30930 30994
+ 5 30482
+ 30933 30996
= 30997 1
+ 30660 30994
+ 51 30999
+ 30664 30996
+ 51 31001
= 31002 328
= 31001 1
+ 30457 30994
+ 1 31005
+ 453 30996
+ 5 31007
= 31008 8
spec 30693 30465 30694
refl 31006
law 31011
subst 31009 31005 30669 31010 31012
spec 30700 30994 30701
subst 31004 31006 30936 31013 31014
refl 31000
law 31016
subst 31003 30999 30936 31015 31017
spec 30979 30994 30980
subst 30998 31000 30937 31018 31019
* 1 30930
+ 30983 31021
* 5 30933
+ 30986 31023
= 31024 1
+ 30930 31021
+ 30933 31023
= 31027 30977
= 31023 1
+ 52 30742
+ 27299 30744
= 31031 1
+ 1 30742
+ 5 30744
= 31034 8
refl 31033
law 31036
subst 31035 30742 30465 30751 31037
+ 1 30744
= 31031 31039
refl 31030
law 31041
subst 31040 52 1 9842 31042
subst 31032 31033 30994 31038 31043
spec 27365 30660 27366
subst 31029 31030 30994 31044 31045
refl 31026
law 31047
subst 31028 31021 30994 31046 31048
+ 1 31023
= 31024 31050
= 30986 1
+ 29299 30783
+ 29299 30785
= 31054 1
+ 51 30783
+ 51 30785
= 31057 328
refl 31056
law 31059
subst 31058 30783 30660 30812 31060
= 31054 30816
refl 31053
law 31063
subst 31062 29299 51 29314 31064
subst 31055 31056 30930 31061 31065
spec 29321 30660 29322
subst 31052 31053 30930 31066 31067
refl 31022
law 31069
subst 31051 30983 30930 31068 31070
subst 31025 31026 30995 31049 31071
spec 27461 30930 30839
subst 30993 31022 30995 31072 31073
subst 30993 30995 30937 31020 31074
refl 30990
law 31076
subst 30992 30984 30937 31075 31077
+ 1 30987
= 30988 31079
refl 30985
law 31081
subst 31080 30983 30930 31068 31082
subst 30989 30990 30938 31078 31083
* 30932 1
+ 55 27459
= 31085 31086
spec 27462 328 27463
spec 31087 30930 31088
subst 30935 30985 30938 31084 31089
subst 30935 30938 30472 30982 31090
* 208 1
s 31092
* 30929 31093
* 30932 30462
= 31095 31085
= 30462 1
+ 30660 51
+ 30664 51
= 31099 1
+ 51 30457
+ 1 31101
spec 28698 30457 28700
+ 30457 51
+ 1 31104
+ 453 51
+ 5 31106
= 31107 8
= 30527 30864
spec 15 30457 5570
spec 31109 51 31110
refl 31105
law 31112
subst 31108 31104 31101 31111 31113
spec 30700 51 30701
subst 31100 31105 31102 31114 31115
subst 31100 31102 30930 31103 31116
s 30660
= 1 31099
+ 30660 0
s 31120
+ 30664 0
s 31122
= 31123 208
add0 30660
law 31125
refl 31121
law 31127
subst 31124 31120 30660 31126 31128
addS 30660 0
law 31130
subst 31100 31121 31118 31129 31131
refl 31098
law 31133
subst 31119 31098 31118 31132 31134
= 30462 208
= 30461 1
* 328 1
* 27458 5
= 31139 1
+ 55 30457
+ 251 453
= 31142 30864
refl 31141
law 31144
subst 31143 55 1 23190 31145
spec 27461 1 30839
subst 31140 31141 30660 31146 31147
= 30461 64
refl 31092
law 31150
subst 31149 208 328 23273 31151
subst 31137 31138 30660 31148 31152
refl 31093
law 31154
subst 31136 31092 30660 31153 31155
subst 31097 31118 31098 31135 31156
subst 31097 31098 30930 31117 31157
refl 31094
law 31159
subst 31096 31093 30930 31158 31160
* 1 30462
= 30463 31162
s 208
= 24303 1
+ 328 51
+ 27458 51
= 31167 1
+ 51 23246
+ 51 23249
= 31170 328
refl 31169
law 31172
subst 31171 23246 328 23248 31173
spec 29194 51 29746
subst 31168 31169 30929 31174 31175
s 328
= 1 31167
+ 328 0
s 31179
+ 27458 0
s 31181
= 31182 208
add0 328
law 31184
refl 31180
law 31186
subst 31183 31179 328 31185 31187
addS 328 0
law 31189
subst 31168 31180 31177 31188 31190
refl 31166
law 31192
subst 31178 31166 31177 31191 31193
= 24303 208
refl 31164
law 31196
subst 31195 208 328 23273 31197
subst 31165 31177 31166 31194 31198
subst 31165 31166 30929 31176 31199
* 31164 31093
refl 31201
law 31202
subst 31163 31164 30929 31200 31203
subst 30464 31094 30931 31161 31204
subst 30464 30931 30472 31091 31205
subst 30464 30472 30475 30928 31206
subst 30460 208 5 22714 31207
mp 30453 30454 31208
intro 31209
mp 30450 5570 31210
intro 31211
gen 31212
mp 211 22707 31213
intro 31214
dne 31215
intro 31216
gen 31217
mp 461 30444 31218
intro 31219
spec 213 1 5570
mp 207 31221 18138
intro 31222
gen 31223
mp 452 31220 31224
intro 31225
imp 439 89
all 31227
= 25957 17
imp 31229 89
all 31230
imp 31231 89
imp 31232 89
imp 720 31233
imp 31234 89
imp 31235 89
all 31236
imp 31237 89
* 208 5
spec 429 31239 5570
spec 31238 17 31240
imp 728 89
all 31242
imp 31243 89
spec 31242 1 5570
imp 25964 728
* 490 1
+ 31247 5
= 31248 621
imp 31249 89
all 31250
imp 31251 89
imp 31252 89
imp 23799 31253
imp 31254 89
imp 31255 23808
all 31256
= 432 628
imp 31258 89
all 31259
imp 31260 89
imp 31261 89
imp 275 31262
imp 31263 89
= 628 277
imp 31265 89
all 31266
imp 31267 89
imp 31268 89
imp 275 31269
imp 31270 89
imp 31264 31271
all 31272
all 31273
spec 443 127 5570
spec 31274 17 31275
spec 31257 5 31276
spec 31246 1 31277
mp 439 31278 5570
mp 284 31245 31279
intro 31280
mp 31244 5570 31281
intro 31282
gen 31283
mp 31228 31241 31284
intro 31285
dne 31286
gen 31287
gen 31288
gen 31289
mp 450 31226 31290
intro 31291
mp 438 5570 26103
intro 31293
dne 31294
mp 275 5570 31295
mp 436 5570 5570
intro 31297
intro 31298
mp 438 5570 31299
intro 31300
dne 31301
spec 573 1 5570
= 1 26116
subst 31304 432 142 5570 26124
subst 4134 432 277 26125 31305
mp 278 31303 31306
intro 31307
mp 575 5570 31308
intro 31309
gen 31310
mp 435 31302 31311
intro 31312
dne 31313
mp 281 31296 31314
intro 31315
intro 31316
gen 31317
gen 31318
gen 31319
gen 31320
mp 444 31292 31321
intro 31322
= 418 183
imp 31324 89
all 31325
imp 31326 89
imp 31327 89
imp 416 31328
imp 31329 89
imp 31330 89
all 31331
imp 31332 89
imp 428 31333
all 31334
= 22719 0
imp 31336 89
all 31337
imp 31338 89
imp 31339 89
imp 22718 31340
imp 31341 89
imp 31342 89
all 31343
imp 31344 89
ind 428
+ 58 0
= 31347 0
imp 31348 89
all 31349
imp 31350 89
imp 31351 89
imp 356 31352
imp 31353 89
spec 31343 0 5570
mp 356 5570 29695
* 208 0
+ 31357 0
= 31358 0
spec 31349 0 5570
* 6 0
+ 31361 0
= 31362 1
mul0 208
law 31364
add0 31357
law 31366
subst 31363 31357 0 31365 31367
mp 31359 31360 31368
intro 31369
mp 31351 31356 31370
intro 31371
mp 31354 31355 31372
intro 31373
mp 31345 31346 31374
+ 675 5
= 31376 412
imp 31377 89
all 31378
imp 31379 89
imp 31380 89
imp 15556 31381
imp 31382 89
imp 31383 89
all 31384
imp 31385 89
mp 422 5570 5570
intro 31387
intro 31388
mp 424 5570 31389
intro 31390
dne 31391
+ 26154 5
= 31393 322
imp 31394 89
all 31395
imp 31396 89
imp 31397 89
imp 22745 31398
imp 31399 89
imp 31400 89
all 31401
imp 31402 89
= 6 412
imp 31404 89
= 24013 322
imp 31406 89
all 31407
imp 31408 89
+ 675 183
= 31410 412
imp 31411 89
all 31412
imp 31413 89
imp 31414 89
imp 31409 31415
imp 31416 89
spec 31401 6 5570
imp 29725 89
= 24018 5
imp 31420 89
all 31421
imp 31422 89
imp 31419 31423
imp 15572 31424
spec 225 6 5570
spec 31425 412 31426
mp 25303 31427 5570
mp 31405 31428 5570
mp 31409 5570 31429
+ 417 6
= 31431 183
spec 31412 1 5570
+ 672 183
= 31434 1
s 418
s 26146
= 31437 208
refl 31436
law 31439
subst 31438 418 17 5570 31440
addS 417 5
law 31442
subst 31435 31436 183 31441 31443
mp 31432 31433 31444
intro 31445
mp 31414 31430 31446
intro 31447
mp 31417 31418 31448
intro 31449
mp 31403 5570 31450
intro 31451
+ 675 0
= 31453 412
imp 31454 89
all 31455
imp 31456 89
imp 31457 89
imp 21088 31458
imp 31459 89
spec 31401 0 5570
spec 356 127 5570
mp 21088 5570 31462
* 412 208
+ 31464 0
= 31465 183
spec 31455 208 5570
+ 26564 0
= 31468 1
+ 417 412
= 26409 1
+ 64 1
+ 64 183
= 31472 31473
= 1 322
= 1 183
refl 6
law 31477
subst 31476 6 412 5570 31478
refl 412
law 31480
subst 31475 412 6 31479 31481
+ 58 6
refl 31483
law 31484
subst 31474 6 412 31482 31485
subst 31471 31431 183 31444 31486
mulS 412 1
law 31488
add0 31464
law 31490
subst 31469 31464 31470 31489 31491
subst 31469 31470 183 31487 31492
mp 31466 31467 31493
intro 31494
mp 31457 31463 31495
intro 31496
mp 31460 31461 31497
intro 31498
mp 31403 5570 31499
intro 31500
mp 31405 31452 31501
intro 31502
dne 31503
mp 31403 5570 31504
intro 31505
gen 31506
mp 421 31392 31507
intro 31508
dne 31509
intro 31510
mp 424 5570 26300
intro 31512
dne 31513
mp 416 31511 31514
mp 31386 5570 31515
intro 31516
gen 31517
mp 427 5570 31518
intro 31519
dne 31520
intro 31521
gen 31522
mp 31335 31375 31523
gen 31524
mp 430 31323 31525
intro 31526
= 8 412
imp 31528 89
all 31529
imp 31530 89
imp 31531 397
imp 361 31532
all 31533
imp 31534 401
imp 31535 89
imp 31536 89
imp 361 31537
imp 31538 89
imp 31539 89
all 31540
imp 31541 89
imp 409 31542
all 31543
imp 1915 397
imp 361 31545
all 31546
imp 31547 215
imp 31548 89
imp 31549 89
imp 361 31550
imp 31551 89
imp 31552 89
all 31553
imp 31554 89
ind 409
= 59 183
imp 31557 89
all 31558
imp 31559 89
imp 1915 31560
imp 361 31561
all 31562
imp 117 89
imp 31563 31564
imp 31565 89
imp 31566 89
imp 356 31567
imp 31568 89
spec 31553 208 5570
= 328 0
imp 31571 89
all 31572
imp 31573 89
spec 196 0 5570
spec 9817 1 9818
spec 9816 0 31576
mp 361 31577 5570
mp 1915 31578 5570
mp 31574 31575 31579
intro 31580
dne 31581
intro 31582
intro 31583
gen 31584
mp 31563 5570 31585
mp 117 31586 25939
intro 31587
mp 31566 31356 31588
intro 31589
mp 31569 31570 31590
intro 31591
mp 31555 31556 31592
= 8 322
imp 31594 89
all 31595
imp 31596 89
imp 31597 397
imp 361 31598
all 31599
imp 739 89
imp 31600 31601
imp 31602 89
imp 31603 89
imp 361 31604
imp 31605 89
imp 31606 89
all 31607
imp 31608 89
* 5 183
= 328 31610
imp 31611 89
all 31612
imp 31613 89
* 17 412
= 59 31615
imp 31616 89
all 31617
imp 31618 89
imp 31531 31619
imp 361 31620
all 31621
= 128 31610
imp 31623 89
all 31624
imp 31625 89
imp 31626 89
imp 31622 31627
imp 31628 89
imp 31629 89
imp 31614 31630
imp 31631 89
spec 31607 30906 5570
spec 367 6 22004
mp 361 31634 5570
spec 356 5 5570
mp 18158 31635 31636
mp 31614 5570 31637
imp 31476 89
spec 14929 183 14931
imp 477 525
imp 361 31641
spec 31642 1 5570
mp 361 31643 5570
spec 246 17 15557
spec 224 183 29027
mp 31531 31646 5570
mp 31639 31647 5570
mp 416 31645 31648
mp 393 31644 31649
mp 397 31640 31650
mp 31619 5570 31651
intro 31652
= 64 31610
spec 31617 5 5570
= 1405 31615
subst 3183 1 183 5570 6289
* 1 412
= 417 31658
spec 66 183 5570
spec 31659 5 31660
subst 31656 183 1 31657 31661
mp 31654 31655 31662
intro 31663
mp 31619 5570 31664
intro 31665
mp 31639 31653 31666
intro 31667
dne 31668
intro 31669
intro 31670
gen 31671
mp 31622 5570 31672
= 8 31610
imp 31674 89
all 31675
imp 31676 89
spec 9984 1 9985
spec 26788 30906 31678
mp 136 31679 5570
spec 388 1 5570
spec 387 6 31681
mp 18158 31682 31636
mp 31677 31680 31683
mp 31626 31673 31684
intro 31685
mp 31629 31638 31686
intro 31687
mp 31632 31633 31688
intro 31689
intro 31690
mp 136 5570 5570
intro 31692
intro 31693
mp 402 5570 31694
intro 31695
dne 31696
mp 136 31691 31697
intro 31698
mp 400 5570 5570
intro 31700
intro 31701
mp 402 5570 31702
intro 31703
dne 31704
mp 400 31699 31705
intro 31706
mp 403 5570 5570
intro 31708
intro 31709
mp 405 5570 31710
intro 31711
dne 31712
mp 403 31707 31713
intro 31714
mp 405 5570 25269
intro 31716
dne 31717
mp 361 31715 31718
intro 31719
mp 406 31720 5570
mp 31609 5570 31721
intro 31722
gen 31723
mp 408 5570 31724
intro 31725
dne 31726
intro 31727
gen 31728
mp 31544 31593 31729
gen 31730
mp 411 31527 31731
intro 31732
+ 14944 1
= 31734 69
imp 31735 89
all 31736
imp 31737 89
= 25 14944
imp 31739 89
all 31740
imp 31741 89
= 128 28087
imp 31743 89
all 31744
imp 31745 89
+ 28087 1
= 31747 5
imp 31748 89
all 31749
imp 31750 89
imp 31751 136
imp 31746 31752
spec 26789 27299 26790
spec 31753 59 31754
= 5 27299
imp 1468 136
spec 125 5 5570
spec 31757 27299 31758
= 1 14944
refl 27299
law 31761
subst 31760 27299 5 20144 31762
mp 31756 31759 31763
mp 31742 31755 31764
= 31747 163
imp 31766 89
all 31767
imp 31768 89
imp 361 31769
imp 15441 31770
= 162 1461
imp 31772 89
all 31773
imp 31774 89
imp 123 31775
imp 26832 31776
all 31777
= 15981 163
imp 31779 89
all 31780
imp 31781 89
imp 123 31782
imp 18415 31783
all 31784
all 31785
spec 172 5 5570
spec 31786 5 31787
spec 31778 51 31788
spec 31771 1 31789
mp 15437 31790 15463
mp 361 31791 5570
mp 31738 31765 31792
intro 31793
gen 31794
gen 31795
mp 389 31733 31796
intro 31797
= 1006 462
imp 31799 89
all 31800
imp 31801 89
* 127 64
= 31803 69
spec 31800 64 5570
* 142 9393
= 31806 1
* 370 5
* 1461 17
= 31809 1405
refl 31808
law 31811
subst 31810 370 17 5570 31812
= 1 31809
spec 11445 5 14475
subst 31814 31808 31803 31815 31812
subst 31807 31808 69 31813 31816
mp 31804 31805 31817
intro 31818
mp 31802 5570 31819
intro 31820
gen 31821
mp 373 5570 31822
intro 31823
dne 31824
intro 31825
gen 31826
gen 31827
gen 31828
mp 382 31798 31829
intro 31830
+ 29299 1
= 31832 69
imp 31833 89
all 31834
imp 31835 89
= 328 29299
imp 31837 89
all 31838
imp 31839 89
= 31832 5
imp 31841 89
all 31842
imp 31843 89
imp 31844 361
imp 31840 31845
spec 9817 29299 9818
spec 31846 59 31847
= 51 29299
imp 9849 361
spec 125 51 5570
spec 31850 29299 31851
= 1 29299
refl 29299
law 31854
subst 31853 29299 51 29314 31855
mp 31849 31852 31856
mp 31840 31848 31857
= 31832 163
imp 31859 89
all 31860
imp 31861 89
imp 361 31862
imp 602 31863
= 26843 1461
imp 31865 89
all 31866
imp 31867 89
imp 123 31868
imp 473 31869
all 31870
spec 26858 5 26859
spec 31871 51 31872
spec 31864 1 31873
mp 332 31874 5570
mp 361 31875 5570
mp 31836 31858 31876
intro 31877
intro 31878
gen 31879
gen 31880
mp 369 31831 31881
intro 31882
gen 18166
mp 357 31883 31884
intro 31885
imp 3183 89
spec 224 5 29027
mp 219 31888 17926
spec 31757 1 31758
subst 3183 1 5 5570 6289
mp 119 31890 31891
mp 123 5570 31892
intro 31893
mp 31887 31889 31894
intro 31895
gen 31896
gen 31897
mp 352 31886 31898
intro 31899
+ 29803 1
= 31901 163
imp 31902 89
all 31903
imp 31904 89
= 334 29803
imp 31906 89
all 31907
imp 31908 89
= 1629 24972
imp 31910 89
all 31911
imp 31912 89
+ 24972 1
= 31914 5
imp 31915 89
all 31916
imp 31917 89
= 1629 5
imp 31919 89
all 31920
imp 31921 89
imp 31918 31922
imp 31913 31923
= 20273 17
imp 31925 89
all 31926
imp 31927 89
= 20273 5
imp 31929 89
all 31930
imp 31931 89
imp 123 31932
imp 31928 31933
all 31934
spec 140 29140 5570
spec 31935 9031 31936
spec 31924 70 31937
+ 161 51
+ 31939 1
= 31940 29803
imp 31941 89
all 31942
imp 31943 89
= 334 31939
imp 31945 89
all 31946
imp 31947 89
+ 1627 51
= 1629 31949
imp 31950 89
all 31951
imp 31952 89
+ 31949 1
= 31954 5
imp 31955 89
all 31956
imp 31957 89
imp 31958 31922
imp 31953 31959
+ 163 51
spec 31935 31961 31936
spec 31960 9031 31962
= 29140 31961
= 333 1
imp 31965 31922
spec 125 29140 5570
spec 31966 31961 31967
= 1 31939
= 31939 1
spec 29992 51 29993
= 31939 23246
refl 31961
law 31973
subst 31972 163 14394 19618 31974
subst 31970 29346 29160 31971 31975
subst 31969 31961 29160 31976 31974
s 14394
+ 2198 51
= 1 31979
= 31979 1
+ 2198 0
s 31982
= 31983 208
add0 14394
law 31985
refl 29351
law 31987
subst 31984 29350 14394 31986 31988
addS 14394 0
law 31990
subst 31981 29351 31978 31989 31991
refl 29346
law 31993
subst 31980 29346 31978 31992 31994
= 333 208
refl 29140
law 31997
subst 31996 163 14394 19618 31998
subst 31965 31978 29346 31995 31999
subst 31965 29346 29160 31971 32000
subst 31965 29160 31961 31977 32001
mp 31964 31968 32002
mp 31948 31963 32003
+ 161 17
+ 32005 1
= 32006 29803
imp 32007 89
all 32008
imp 32009 89
= 31940 32005
imp 32011 89
all 32012
imp 32013 89
+ 1627 127
= 31954 32015
imp 32016 89
all 32017
imp 32018 89
+ 32015 1
= 32020 5
imp 32021 89
all 32022
imp 32023 89
imp 32024 31958
imp 32019 32025
+ 7087 51
+ 32027 1
= 32028 17
imp 32029 89
all 32030
imp 32031 89
= 32028 5
imp 32033 89
all 32034
imp 32035 89
imp 123 32036
imp 32032 32037
all 32038
+ 163 5
spec 140 31961 5570
spec 32039 32040 32041
spec 32026 9031 32042
= 162 161
imp 32044 89
all 32045
imp 32046 89
= 20993 1627
imp 32048 89
all 32049
imp 32050 89
+ 1627 5
= 31954 32052
imp 32053 89
all 32054
imp 32055 89
imp 361 32056
imp 32051 32057
= 7088 7087
imp 32059 89
all 32060
imp 32061 89
+ 7087 17
+ 32063 1
+ 7087 5
= 32064 32065
imp 32066 89
all 32067
imp 32068 89
imp 123 32069
imp 32062 32070
all 32071
* 628 285
+ 32073 1
= 32074 127
imp 32075 89
all 32076
imp 32077 89
+ 32073 17
+ 32079 1
= 32080 150
imp 32081 89
all 32082
imp 32083 89
imp 123 32084
imp 32078 32085
all 32086
all 32087
spec 159 163 5570
spec 32088 163 32089
spec 32072 51 32090
spec 32058 5 32091
spec 107 163 5570
mp 32047 32092 32093
mp 332 32094 5570
mp 32014 32043 32095
= 32040 9031
= 32005 1
imp 32098 32024
spec 125 32040 5570
spec 32099 9031 32100
= 1 29803
subst 32102 9031 30116 30266 30264
+ 14394 5
spec 29992 5 29993
= 32005 42
refl 32040
law 32107
subst 32106 163 14394 19618 32108
subst 32098 32104 30116 32105 32109
subst 32098 30116 9031 32103 32110
mp 32097 32101 32111
mp 32010 32096 32112
mp 31944 32004 32113
mp 31909 31938 32114
= 3814 142
imp 32116 89
all 32117
imp 32118 89
= 31914 1461
imp 32120 89
all 32121
imp 32122 89
imp 136 32123
imp 32119 32124
= 3102 285
imp 32126 89
all 32127
imp 32128 89
= 26519 2012
imp 32130 89
all 32131
imp 32132 89
imp 123 32133
imp 32129 32134
all 32135
= 26591 163
imp 32137 89
all 32138
imp 32139 89
imp 123 32140
imp 19293 32141
all 32142
all 32143
spec 172 412 5570
spec 32144 17 32145
spec 32136 5 32146
spec 32125 1 32147
mp 327 32148 5570
mp 123 32149 5570
mp 31905 32115 32150
intro 32151
intro 32152
intro 32153
gen 32154
gen 32155
gen 32156
gen 32157
mp 345 31900 32158
intro 32159
= 51 258
imp 32161 89
all 32162
imp 32163 89
imp 32164 89
imp 256 32165
imp 32166 89
= 51 277
imp 32168 89
all 32169
imp 32170 89
imp 32171 89
imp 275 32172
imp 32173 89
s 10254
+ 32175 1
= 32176 291
imp 32177 89
all 32178
imp 32179 89
+ 296 10254
= 51 32181
imp 32182 89
all 32183
imp 32184 89
imp 32185 89
imp 32180 32186
imp 32187 89
imp 32174 32188
imp 269 32189
all 32190
all 32191
imp 32167 89
imp 32192 32193
imp 32194 89
imp 32195 89
imp 32167 32196
imp 32197 89
imp 32198 89
all 32199
imp 32200 89
spec 318 51 5570
s 29299
= 250 32203
imp 32204 89
all 32205
imp 32206 89
* 1 32203
+ 32208 51
= 51 32209
imp 32210 89
all 32211
imp 32212 89
imp 32213 89
imp 32207 32214
imp 32215 89
* 183 51
s 32217
= 7 32218
imp 32219 89
all 32220
imp 32221 89
* 1 32218
+ 32223 5
= 51 32224
imp 32225 89
all 32226
imp 32227 89
imp 32228 89
imp 32222 32229
imp 32230 89
+ 31978 1
* 289 51
s 32233
= 32232 32234
imp 32235 89
all 32236
imp 32237 89
* 1 32234
+ 32239 14394
= 51 32240
imp 32241 89
all 32242
imp 32243 89
imp 32244 89
imp 32238 32245
imp 32246 89
imp 32231 32247
imp 269 32248
all 32249
all 32250
imp 32216 89
imp 32251 32252
imp 32253 89
imp 32254 89
imp 32216 32255
imp 32256 89
spec 32199 51 5570
+ 249 0
= 32259 32203
spec 32205 0 5570
= 32259 1
+ 51 51
= 1 32203
= 32203 1
= 1 32263
= 32263 1
+ 51 0
s 32268
= 32269 208
add0 51
law 32271
refl 32269
law 32273
subst 32270 32268 51 32272 32274
addS 51 0
law 32276
subst 32267 32269 249 32275 32277
refl 32263
law 32279
subst 32266 32263 249 32278 32280
= 32203 208
refl 32203
law 32283
subst 32282 29299 51 29314 32284
subst 32265 249 32263 32281 32285
subst 32264 32203 32263 32286 32284
+ 32263 0
add0 32263
law 32289
= 32259 20940
refl 32259
law 32292
subst 32291 249 32263 32281 32293
subst 32262 32288 32263 32290 32294
subst 32262 32263 32203 32287 32295
mp 32260 32261 32296
intro 32297
mp 32207 5570 32298
* 0 32203
+ 32300 51
= 51 32301
spec 32211 0 5570
= 1 32301
= 32301 1
+ 0 51
spec 3 51 5570
= 32301 23246
= 32300 1
* 0 32263
spec 49 32263 5570
= 32300 48
refl 32300
law 32313
subst 32312 32203 32263 32286 32314
subst 32309 32310 0 32311 32315
refl 32301
law 32317
subst 32308 32300 0 32316 32318
subst 32305 32306 51 32307 32319
subst 32304 32301 51 32320 32318
mp 32302 32303 32321
intro 32322
mp 32213 32299 32323
intro 32324
mp 32216 5570 32325
mp 32251 5570 25359
mp 32216 32327 32325
intro 32328
mp 32254 32326 32329
intro 32330
mp 32257 32258 32331
intro 32332
mp 32201 32202 32333
intro 32334
gen 32335
mp 321 32160 32336
intro 32337
+ 20426 1
= 32339 23249
imp 32340 89
all 32341
imp 32342 89
= 17694 18
imp 32344 89
all 32345
imp 32346 89
imp 32347 1729
all 32348
spec 181 5 5570
spec 32349 1 32350
spec 179 51 32351
= 184 23249
imp 32353 89
all 32354
imp 32355 89
= 32339 183
imp 32357 89
all 32358
imp 32359 89
+ 20428 1
= 32361 412
imp 32362 89
all 32363
imp 32364 89
= 32361 5
imp 32366 89
all 32367
imp 32368 89
imp 15572 32369
imp 32365 32370
+ 20465 1
= 32372 17
imp 32373 89
all 32374
imp 32375 89
= 32372 5
imp 32377 89
all 32378
imp 32379 89
imp 123 32380
imp 32376 32381
all 32382
spec 140 23249 5570
spec 32383 6 32384
spec 32371 23246 32385
= 23249 6
imp 29728 32369
spec 125 23249 5570
spec 32388 6 32389
subst 31476 6 27458 29739 31478
subst 29728 27458 6 32391 29726
mp 32387 32390 32392
mp 32360 32386 32393
= 7 23249
imp 32395 89
all 32396
imp 32397 89
imp 201 15572
imp 21142 32399
spec 22237 208 22238
spec 32400 23246 32401
mp 188 32402 5570
= 208 23246
spec 23241 23246 23242
subst 23250 23246 328 23248 23264
subst 23240 328 23246 32406 23273
mp 32404 32405 32407
mp 32398 32403 32408
mp 32356 32394 32409
mp 32343 32352 32410
intro 32411
gen 32412
gen 32413
mp 248 32338 32414
intro 32415
imp 132 89
= 236 235
= 235 8886
imp 32419 15621
imp 29700 32420
imp 1729 8888
all 32422
spec 241 5 5570
spec 32423 17 32424
spec 32421 1 32425
imp 31601 477
spec 221 17 5570
spec 32427 5 32428
mp 32417 32429 5570
mp 488 32426 32430
* 127 6
= 1 32432
refl 235
law 32434
subst 32433 235 236 5570 32435
mp 32418 32431 32436
subst 1037 5 17 32437 8875
mp 37 5570 32438
intro 32439
= 8886 235
imp 32441 20991
imp 147 32442
* 142 208
= 32444 236
imp 32445 5825
imp 9977 32446
all 32447
spec 241 17 5570
spec 32448 5 32449
spec 32443 1 32450
mp 132 32451 5570
mp 237 32452 5570
mp 37 5570 32453
intro 32454
mp 32417 32440 32455
intro 32456
dne 32457
intro 32458
gen 32459
gen 32460
gen 32461
mp 245 32416 32462
intro 32463
= 30906 0
= 142 143
= 1 27472
refl 15932
law 32468
subst 32467 15932 127 15934 32469
subst 32466 0 1 9829 32470
subst 3850 128 17 5570 32471
intro 32472
= 31472 0
= 27925 0
imp 32475 206
spec 233 64 5570
spec 32476 1 32477
+ 9393 5
= 32479 1
= 1 31610
mulS 1 5
law 32482
refl 30906
law 32484
subst 32481 30906 31472 32483 32485
subst 32480 30906 0 5570 32486
mp 32474 32478 32487
mp 206 32473 32488
intro 32489
+ 32432 30906
+ 32432 0
= 32491 32492
+ 1 31610
= 32494 20940
= 31610 0
imp 32495 32496
+ 1 31615
= 32498 13
= 31615 5
imp 32499 32500
all 32501
spec 46 30906 5570
spec 32502 0 32503
spec 32497 32432 32504
* 142 183
+ 32506 31610
= 32507 1
* 128 6
* 17558 183
= 32510 1
* 17 6
* 127 183
= 32513 1
+ 32506 0
= 1 32515
add0 32432
law 32517
refl 32492
law 32519
subst 32516 32492 32432 32518 32520
= 1 32506
refl 32432
law 32523
subst 32522 32432 32512 5570 32524
subst 32514 32432 32492 32521 32525
* 1 183
= 32510 32527
refl 32509
law 32529
subst 32528 128 17 5570 32530
subst 32511 32512 32492 32526 32531
+ 14394 127
+ 64 32533
+ 1 32534
= 1 32510
* 17214 27458
+ 5 142
* 32538 20406
= 32539 1
+ 1 64
+ 32541 32533
+ 29969 1
+ 5 27925
= 32543 32544
spec 22 64 27249
spec 32545 32533 32546
* 1 27458
* 127 27458
+ 32548 32549
* 5 20406
* 142 20406
+ 32551 32552
= 32553 1
+ 32541 32549
+ 29969 32552
= 32556 32543
= 32552 1
+ 127 14394
spec 16813 14394 16814
+ 28087 163
+ 14976 161
= 32562 1
+ 127 163
+ 142 161
= 32565 143
refl 32564
law 32567
subst 32566 163 14394 19618 32568
= 32562 30254
spec 53 127 5570
refl 32561
law 32572
subst 32570 28087 127 32571 32573
subst 32563 32564 32559 32569 32574
* 142 328
+ 14976 1006
= 32576 32577
spec 30039 51 30040
spec 32578 5 32579
subst 32558 32561 32559 32575 32580
subst 32558 32559 32533 32560 32581
refl 32555
law 32583
subst 32557 32549 32533 32582 32584
+ 1 32552
= 32553 32586
= 32551 1
+ 52 64
+ 27299 9393
+ 1 9393
= 32590 32591
refl 32589
law 32593
subst 32592 52 1 9842 32594
spec 27365 5 27366
subst 32588 32589 32541 32595 32596
refl 32550
law 32598
subst 32587 32548 32541 32597 32599
subst 32554 32555 32542 32585 32600
* 32538 1
+ 59 1006
= 32602 32603
spec 79 127 27376
spec 32604 27458 32605
subst 32540 32550 32542 32601 32606
subst 32540 32542 32535 32547 32607
* 17214 6
* 32538 183
= 32610 32602
refl 32609
law 32612
subst 32611 6 27458 29739 32613
spec 16813 1 16814
subst 32528 128 17214 32615 32530
subst 32511 32609 32537 32614 32616
subst 32511 32537 32535 32608 32617
subst 32536 32509 32535 32618 32530
+ 32533 32541
+ 2198 142
+ 32621 29969
= 32622 1
+ 64 127
+ 1 32624
+ 14394 32625
+ 9393 142
+ 5 32627
+ 2198 32628
= 32629 1
+ 14394 32624
+ 1 32631
+ 2198 32627
+ 5 32633
= 32634 8
+ 2198 27925
+ 9393 29180
= 32636 32637
spec 30146 64 30147
spec 32638 127 32639
refl 32632
law 32641
subst 32635 32631 32534 32640 32642
spec 30146 1 30147
spec 29182 32624 32644
subst 32630 32632 32535 32643 32645
+ 127 32541
+ 14394 32647
+ 142 29969
+ 2198 32649
= 32650 29180
= 32649 1
+ 127 64
+ 1 32653
+ 142 9393
+ 5 32655
= 32656 8
spec 16813 64 16814
refl 32654
law 32659
subst 32657 32653 32624 32658 32660
spec 20460 64 27705
subst 32652 32654 32625 32661 32662
refl 32648
law 32664
subst 32651 32647 32625 32663 32665
+ 32621 1
+ 2198 143
= 32667 32668
+ 901 5
+ 32670 1
= 32671 30142
all 32672
spec 23 14394 5570
spec 32673 127 32674
spec 32669 32541 32675
subst 32623 32648 32626 32666 32676
subst 32623 32626 32535 32646 32677
+ 32533 30906
+ 32621 31610
= 32680 32667
= 31610 1
= 31610 59
subst 32683 6 27458 29739 32485
subst 32682 32548 32541 32597 32684
refl 32679
law 32686
subst 32681 30906 32541 32685 32687
= 32507 32494
= 32506 1
= 32506 1006
subst 32691 6 27458 29739 32524
subst 32690 32549 32533 32582 32692
refl 32491
law 32694
subst 32689 32432 32533 32693 32695
subst 32508 32679 32620 32688 32696
subst 32508 32620 32535 32678 32697
subst 32508 32535 32509 32619 32698
subst 32508 32509 32492 32532 32699
mp 32493 32505 32700
mp 32465 32490 32701
mp 20991 5570 32702
intro 32703
gen 32704
mp 131 5570 32705
intro 32706
dne 32707
intro 32708
intro 32709
gen 32710
gen 32711
gen 32712
mp 242 32464 32713
intro 32714
+ 5 208
= 32716 0
= 208 0
imp 32717 32718
imp 232 32719
all 32720
= 20940 0
imp 32722 1762
ind 232
mp 32723 32724 22677
= 9 0
nz 8
law 32727
s 18
= 32729 1
+ 17 6
= 1 32731
addS 5 1
law 32733
refl 32716
law 32735
subst 32732 32716 9 32734 32736
subst 32730 32716 0 5570 32737
mp 32726 32728 32738
intro 32739
dne 32740
intro 32741
intro 32742
gen 32743
mp 32721 32725 32744
gen 32745
mp 234 32715 32746
intro 32747
spec 22237 1 22238
spec 15574 5 32749
spec 24290 1 24291
mp 123 32751 5570
mp 202 32752 5570
mp 201 32750 32753
mp 219 32754 5570
mp 25340 25341 32755
intro 32756
dne 32757
intro 32758
intro 32759
gen 32760
gen 32761
mp 230 32748 32762
intro 32763
mp 207 31221 5570
spec 325 1 5570
+ 322 5
= 32767 1
= 1 148
refl 150
law 32770
subst 32769 150 17 5570 32771
subst 1260 17 150 32772 9160
= 32767 143
+ 51 17214
+ 127 208
+ 142 6
= 1 32777
= 32777 1
+ 142 27458
= 32780 1
+ 51 17558
= 32782 328
refl 20456
law 32784
subst 32783 128 17214 32615 32785
+ 142 328
+ 51 143
= 32787 32788
spec 27697 51 27698
spec 32789 1 32790
subst 32781 20456 32775 32786 32791
= 32777 143
refl 32776
law 32794
subst 32793 208 328 23273 32795
subst 32779 20455 32775 32792 32796
subst 32778 32776 32775 32797 32795
+ 20408 1
+ 20453 5
= 32800 1
+ 20453 1
= 32802 32788
spec 29195 127 29196
spec 32803 1 32804
subst 32801 20456 32775 32786 32805
= 32767 13
refl 769
law 32808
subst 32807 412 20408 28247 32809
subst 32768 32799 32775 32806 32810
subst 32768 32775 32776 32798 32811
subst 32774 208 5 22714 32812
subst 32768 150 17 32773 32813
mp 15565 32766 32814
intro 32815
mp 327 5570 32816
intro 32817
gen 32818
mp 211 32765 32819
intro 32820
dne 32821
mp 15568 5570 32822
intro 32823
= 127 128
subst 32825 0 1 9829 20182
subst 3387 25 5 5570 32826
mp 37 5570 32827
intro 32828
dne 32829
mp 15568 5570 32830
intro 32831
mp 207 32824 32832
intro 32833
dne 32834
mp 15568 5570 32835
intro 32836
gen 32837
mp 122 5570 32838
intro 32839
dne 32840
intro 32841
intro 32842
gen 32843
gen 32844
mp 226 32764 32845
intro 32846
imp 201 89
= 8 183
imp 32849 89
all 32850
imp 32851 89
imp 32848 32852
all 32853
imp 221 32854
all 32855
imp 112 89
imp 32857 1915
all 32858
ind 221
mp 112 5570 9999
intro 32861
dne 32862
intro 32863
gen 32864
mp 32859 32860 32865
spec 190 1 5570
spec 189 17 32867
spec 32427 1 5570
imp 739 21114
spec 190 17 5570
spec 32870 1 32871
mp 136 32872 5570
subst 21092 208 5 22714 32873
mp 15568 5570 32874
intro 32875
mp 401 32869 32876
mp 393 32868 32877
subst 31597 208 5 22714 32878
mp 15472 5570 32879
intro 32880
gen 32881
mp 211 32765 32882
intro 32883
dne 32884
mp 32852 5570 32885
intro 32886
spec 112 6 5570
subst 31531 0 1 9829 32888
mp 32852 5570 32889
intro 32890
mp 207 32887 32891
intro 32892
dne 32893
intro 32894
gen 32895
intro 32896
gen 32897
mp 32856 32866 32898
mp 222 32847 32899
intro 32900
imp 32718 89
= 6 208
imp 32903 89
all 32904
imp 32905 89
imp 32902 32906
imp 213 32907
all 32908
= 0 208
imp 32910 89
all 32911
imp 32912 89
imp 1771 32913
ind 213
dne 18895
intro 32916
mp 32914 32915 32917
= 208 208
spec 32904 1 5570
refl 208
law 32921
mp 32919 32920 32922
intro 32923
intro 32924
intro 32925
gen 32926
mp 32909 32918 32927
mp 214 32901 32928
intro 32929
mp 201 32750 5570
spec 125 1 5570
spec 124 5 32932
subst 1037 5 1 5570 8875
mp 3183 32933 32934
mp 219 32931 32935
mp 25340 25341 32936
intro 32937
intro 32938
gen 32939
gen 32940
mp 205 32930 32941
intro 32942
nz 1
law 32944
= 32716 16730
+ 1 6
= 32947 20940
= 6 0
imp 32948 32949
+ 1 183
= 32951 13
= 183 5
imp 32952 32953
all 32954
spec 46 208 5570
spec 32955 0 32956
spec 32950 5 32957
= 32731 1
= 1 20176
refl 16730
law 32961
subst 32960 16730 5 16732 32962
subst 29710 5 16730 32963 5570
+ 17 27458
= 32965 1
+ 17 328
= 32967 29719
spec 27541 51 27542
spec 32968 1 32969
subst 32966 28697 29707 29717 32970
= 32731 25
subst 32972 208 328 23273 32736
subst 32959 28696 29707 32971 32973
subst 32959 29707 7 29744 32974
subst 32959 7 16730 32964 32975
mp 32946 32958 32976
mp 32718 32945 32977
mp 89 5570 32978
intro 32979
gen 32980
mp 194 5570 32981
intro 32982
dne 32983
intro 32984
gen 32985
mp 197 32943 32986
intro 32987
spec 21140 1 5570
+ 412 5
= 32990 208
= 1 150
refl 25
law 32993
subst 32992 25 5 5570 32994
subst 1037 5 25 32995 8875
= 32990 1
+ 51 42
s 25
s 150
= 1 33000
= 33000 1
+ 42 51
+ 17179 51
= 33004 1
+ 1 20406
spec 28698 17 28700
+ 1 20426
+ 5 20428
= 33009 8
refl 33008
law 33011
subst 33010 20426 20406 20427 33012
+ 17179 1
= 33014 27539
spec 22 17 27249
spec 33015 51 33016
subst 33005 33008 33006 33013 33017
subst 33005 33006 32998 33007 33018
s 42
= 1 33004
+ 42 0
s 33022
+ 17179 0
s 33024
= 33025 208
add0 42
law 33027
refl 33023
law 33029
subst 33026 33022 42 33028 33030
addS 42 0
law 33032
subst 33005 33023 33020 33031 33033
refl 33003
law 33035
subst 33021 33003 33020 33034 33036
= 33000 208
refl 32999
law 33039
subst 33038 25 42 17217 33040
subst 33002 33020 33003 33037 33041
subst 33002 33003 32998 33019 33042
subst 33001 32999 32998 33043 33040
+ 20408 5
= 33045 1
+ 51 150
= 33047 328
refl 29719
law 33049
subst 33048 25 42 17217 33050
= 32799 20456
spec 29195 17 29196
spec 33052 1 33053
subst 33046 29719 32998 33051 33054
= 32990 13
refl 184
law 33057
subst 33056 183 20406 20443 33058
subst 32997 29718 32998 33055 33059
subst 32997 32998 32999 33044 33060
subst 32991 25 5 32996 33061
mp 185 32989 33062
intro 33063
mp 21142 5570 33064
intro 33065
gen 33066
mp 122 5570 33067
intro 33068
dne 33069
intro 33070
gen 33071
gen 33072
mp 191 32988 33073
intro 33074
spec 145 1 5570
+ 128 5
= 33077 18
= 17694 128
= 17558 127
imp 33079 33080
= 24837 8
= 24836 5
imp 33082 33083
all 33084
spec 40 128 5570
spec 33085 17 33086
spec 33081 5 33087
+ 17558 17
= 33089 1
+ 1 17179
+ 148 5
= 1 33092
= 33092 1
+ 17477 5
= 33095 1
+ 5 17214
spec 32 127 27557
+ 17 17558
= 33099 25
refl 27539
law 33101
subst 33100 128 17214 32615 33102
+ 17477 1
+ 17 143
= 33104 33105
spec 27207 127 27208
spec 33106 1 33107
subst 33096 27539 33097 33103 33108
subst 33096 33097 33091 33098 33109
= 33092 13
refl 174
law 33112
subst 33111 150 17179 17502 33113
subst 33094 33014 33091 33110 33114
subst 33093 174 33091 33115 33113
+ 17214 5
+ 32538 17
= 33118 1
+ 1 150
+ 5 148
= 33121 8
refl 33120
law 33123
subst 33122 150 17179 17502 33124
+ 32538 1
= 33126 20459
spec 22 127 27249
spec 33127 5 33128
subst 33119 33120 33091 33125 33129
= 33089 42
refl 33077
law 33132
subst 33131 128 17214 32615 33133
subst 33090 33117 33091 33130 33134
subst 33090 33091 174 33116 33135
subst 33090 174 18 5570 33136
mp 33078 33088 33137
mp 129 33076 33138
intro 33139
mp 147 5570 33140
intro 33141
gen 33142
mp 177 5570 33143
intro 33144
dne 33145
intro 33146
gen 33147
gen 33148
gen 33149
mp 182 33075 33150
intro 33151
= 20993 161
imp 33153 89
all 33154
imp 33155 89
= 7088 1627
imp 33157 89
all 33158
imp 33159 89
+ 14394 1006
+ 1627 33161
= 33162 161
spec 33158 33161 5570
+ 2198 64
+ 7087 33165
= 33166 1243
= 1 13698
refl 584
law 33169
subst 33168 584 142 5570 33170
subst 9546 142 584 33171 21260
* 13698 5
+ 2198 33173
+ 7087 33174
* 13698 1
= 33175 33176
= 1 17558
refl 128
law 33179
subst 33178 128 17 5570 33180
subst 1260 17 128 33181 9160
= 33175 1
+ 14394 901
+ 10268 33184
+ 64 33185
* 584 128
* 13698 17558
= 1 33188
= 33188 1
+ 5 285
* 33191 17214
+ 17 621
* 33193 32538
= 33194 1
+ 64 14394
+ 10268 901
+ 33196 33197
+ 9393 2198
+ 1173 15101
+ 33199 33200
= 33201 1
+ 14394 33197
+ 64 33203
+ 2198 33200
+ 9393 33205
= 33206 27925
+ 2198 27177
+ 1173 29180
= 33208 33209
spec 30146 10268 30147
spec 33210 901 33211
refl 33204
law 33213
subst 33207 33203 33185 33212 33214
+ 33199 1
= 33216 32637
spec 28034 14394 28035
spec 33217 33197 33218
subst 33202 33204 33186 33215 33219
* 5 17214
* 285 17214
+ 33221 33222
* 17 32538
* 621 32538
+ 33224 33225
= 33226 1
+ 33196 33222
+ 33199 33225
= 33229 33216
= 33225 1
+ 1417 1627
+ 6562 7087
= 33233 1
+ 10268 1627
+ 1173 7087
= 33236 27177
spec 11463 127 11464
refl 33235
law 33239
subst 33237 1627 901 33238 33240
+ 1 7087
= 33233 33242
refl 33232
law 33244
subst 33243 1417 10268 27766 33245
subst 33234 33235 33197 33241 33246
* 621 8
+ 6562 1841
= 33248 33249
spec 17977 1 17978
spec 33250 127 33251
subst 33231 33232 33197 33247 33252
refl 33228
law 33254
subst 33230 33222 33197 33253 33255
+ 1 33225
= 33226 33257
= 33224 1
+ 59 14394
+ 69 2198
= 33261 29991
refl 33260
law 33263
subst 33262 59 64 14432 33264
spec 27315 1 27316
spec 72 127 33266
subst 33259 33260 33196 33265 33267
refl 33223
law 33269
subst 33258 33221 33196 33268 33270
subst 33227 33228 33198 33256 33271
* 33193 1
+ 70 1841
= 33273 33274
* 150 1
+ 370 59
= 33276 33277
all 33278
spec 80 5 5570
spec 33279 285 33280
spec 33275 17214 33281
subst 33195 33223 33198 33272 33282
subst 33195 33198 33186 33220 33283
* 33191 128
* 33193 17558
= 33286 33273
refl 33285
law 33288
subst 33287 128 17214 32615 33289
* 1 17558
= 33188 33291
spec 17285 5 17286
refl 33187
law 33294
subst 33292 584 33191 33293 33295
subst 33190 33285 33192 33290 33296
subst 33190 33192 33186 33284 33297
subst 33189 33187 33186 33298 33295
+ 10268 14394
+ 64 33300
+ 901 33301
+ 1173 2198
+ 9393 33303
+ 15101 33304
= 33305 1
+ 901 33300
+ 64 33307
+ 15101 33303
+ 9393 33309
= 33310 27925
= 33309 1
+ 901 14394
+ 10268 33313
+ 15101 2198
+ 1173 33315
= 33316 27177
+ 15101 1
+ 1 15101
= 33318 33319
spec 15 901 5570
spec 33320 14394 33321
refl 33314
law 33323
subst 33317 33313 33184 33322 33324
+ 15101 27177
+ 1173 33318
= 33326 33327
+ 15198 8
+ 15198 1
+ 5 33330
= 33329 33331
all 33332
spec 34 901 5570
spec 33333 10268 33334
spec 33328 14394 33335
subst 33312 33314 33185 33325 33336
refl 33308
law 33338
subst 33311 33307 33185 33337 33339
+ 15101 27925
+ 9393 33318
= 33341 33342
spec 33333 64 33334
spec 33343 33300 33344
subst 33306 33308 33186 33340 33345
* 584 1
+ 14394 33347
+ 901 33348
+ 15101 33174
= 33350 33318
= 33174 1
+ 64 10268
+ 14394 33353
+ 9393 1173
+ 2198 33355
= 33356 1
+ 14394 10268
+ 64 33358
+ 2198 1173
+ 9393 33360
= 33361 27925
spec 29992 10268 29993
refl 33359
law 33364
subst 33362 33358 33300 33363 33365
spec 32638 10268 32639
subst 33357 33359 33301 33366 33367
= 33174 29180
= 33173 1
* 33191 1
* 33193 5
= 33372 1
+ 59 1417
+ 69 6562
= 33375 1
+ 64 1417
+ 9393 6562
= 33378 27925
refl 33377
law 33380
subst 33379 1417 10268 27766 33381
= 33375 17946
refl 33374
law 33384
subst 33383 59 64 14432 33385
subst 33376 33377 33353 33382 33386
spec 33275 1 33281
subst 33373 33374 33353 33387 33388
= 33173 64
refl 33347
law 33391
subst 33390 584 33191 33293 33392
subst 33370 33371 33353 33389 33393
refl 33348
law 33395
subst 33369 33347 33353 33394 33396
subst 33352 33354 33301 33368 33397
refl 33349
law 33399
subst 33351 33348 33301 33398 33400
+ 1 33174
= 33175 33402
+ 1627 33348
refl 33404
law 33405
subst 33403 1627 901 33238 33406
subst 33183 33349 33302 33401 33407
subst 33183 33302 33186 33346 33408
subst 33183 33186 33187 33299 33409
subst 33177 128 17 33182 33410
subst 33167 584 142 33172 33411
mp 33163 33164 33412
intro 33413
mp 33160 5570 33414
intro 33415
gen 33416
mp 131 5570 33417
intro 33418
dne 33419
mp 33156 5570 33420
intro 33421
gen 33422
mp 146 5570 33423
intro 33424
dne 33425
intro 33426
intro 33427
gen 33428
gen 33429
gen 33430
gen 33431
mp 173 33152 33432
intro 33433
+ 20399 1
= 33435 148
imp 33436 89
all 33437
imp 33438 89
+ 1630 1
= 33440 20399
imp 33441 89
all 33442
imp 33443 89
+ 20399 8
= 33445 148
spec 33442 8 5570
+ 1630 18
= 33448 17214
+ 13698 1
= 33448 33450
= 33448 1
+ 5 20450
+ 1 33453
+ 584 128
+ 13698 17558
= 1 33456
= 33456 1
+ 33191 17214
+ 33193 32538
= 33460 1
+ 1 20450
+ 5 33462
spec 32 20450 27557
+ 285 17214
+ 5 33465
+ 621 32538
+ 17 33467
= 33468 25
= 33467 1
+ 1 20399
+ 5 1630
= 33472 8
spec 17285 127 17286
refl 33471
law 33475
subst 33473 20399 20450 33474 33476
+ 628 8
+ 5 2293
= 33478 33479
all 33480
spec 34 285 5570
spec 33481 1 33482
spec 17170 127 33483
subst 33470 33471 33462 33477 33484
refl 33466
law 33486
subst 33469 33465 33462 33485 33487
+ 33193 1
+ 17 1792
= 33489 33490
spec 27207 285 27208
spec 33491 17214 33492
subst 33461 33466 33463 33488 33493
subst 33461 33463 33454 33464 33494
+ 33191 128
+ 33193 17558
= 33497 33489
refl 33496
law 33499
subst 33498 128 17214 32615 33500
+ 1 17558
= 33456 33502
refl 33455
law 33504
subst 33503 584 33191 33293 33505
subst 33458 33496 33459 33501 33506
subst 33458 33459 33454 33495 33507
subst 33457 33455 33454 33508 33505
+ 20450 13
+ 142 621
+ 33511 17630
= 33512 1
+ 1 33191
+ 127 33514
+ 5 33193
+ 142 33516
= 33517 1
+ 127 33191
+ 1 33519
+ 142 33193
+ 5 33521
= 33522 8
+ 142 25
= 33524 33105
spec 27697 5 27698
spec 33525 285 33526
refl 33520
law 33528
subst 33523 33519 33453 33527 33529
spec 20460 33191 27705
subst 33518 33520 33454 33530 33531
+ 285 13
+ 127 33533
+ 621 17630
+ 142 33535
= 33536 143
= 33535 1
+ 1 584
+ 5 13698
= 33540 8
refl 33539
law 33542
subst 33541 584 33191 33293 33543
spec 17170 5 33483
subst 33538 33539 33514 33544 33545
refl 33534
law 33547
subst 33537 33533 33514 33546 33548
+ 33511 1
+ 142 1792
= 33550 33551
= 17705 27694
all 33553
spec 23 127 5570
spec 33554 285 33555
spec 33552 13 33556
subst 33513 33534 33515 33549 33557
subst 33513 33515 33454 33532 33558
+ 20450 8
+ 33511 18
= 33561 33550
refl 33560
law 33563
subst 33562 8 13 17656 33564
+ 1 18
= 33448 33566
refl 33445
law 33568
subst 33567 20399 20450 33474 33569
subst 33452 33560 33510 33565 33570
subst 33452 33510 33454 33559 33571
subst 33452 33454 33455 33509 33572
subst 33451 128 17 33182 33573
subst 33449 584 142 33172 33574
mp 33446 33447 33575
intro 33576
mp 33444 5570 33577
intro 33578
gen 33579
mp 131 5570 33580
intro 33581
dne 33582
mp 33439 5570 33583
intro 33584
gen 33585
mp 146 5570 33586
intro 33587
dne 33588
intro 33589
intro 33590
gen 33591
gen 33592
gen 33593
gen 33594
mp 160 33434 33595
intro 33596
= 20458 17
spec 18413 8 5570
+ 285 18
= 33600 1
= 33600 13
= 1 24836
subst 33603 17558 127 5570 24953
subst 1499 127 17558 33604 12421
+ 1 32538
+ 24836 5
= 1 33607
= 33607 1
+ 25117 5
= 33610 1
+ 5 16812
spec 32 142 27557
+ 17 584
= 33614 25
spec 16931 1 16932
refl 20459
law 33617
subst 33615 143 16812 33616 33618
+ 25117 1
+ 17 1367
= 33620 33621
spec 27207 142 27208
spec 33622 1 33623
subst 33611 20459 33612 33619 33624
subst 33611 33612 33606 33613 33625
= 33607 13
spec 16931 5 16932
refl 17694
law 33629
subst 33627 17558 32538 33628 33630
subst 33609 33126 33606 33626 33631
subst 33608 17694 33606 33632 33630
+ 142 13
+ 285 17630
= 33635 1
+ 5 24836
= 33637 8
refl 33502
law 33639
subst 33638 17558 32538 33628 33640
spec 17171 1 17172
spec 27696 5 33642
subst 33636 33502 33606 33641 33643
= 33600 1367
refl 20458
law 33646
subst 33645 8 13 17656 33647
subst 33601 33634 33606 33644 33648
subst 33601 33606 17694 33633 33649
subst 33602 17558 127 33605 33650
subst 33601 128 17 33182 33651
mp 33598 33599 33652
intro 33653
mp 18415 5570 33654
intro 33655
gen 33656
mp 131 5570 33657
intro 33658
dne 33659
mp 1729 5570 33660
intro 33661
gen 33662
mp 131 5570 33663
intro 33664
dne 33665
intro 33666
intro 33667
gen 33668
gen 33669
gen 33670
mp 141 33597 33671
intro 33672
= 16730 1
spec 121 0 5570
= 20176 1
subst 33676 5 1 5570 16732
mp 33674 33675 33677
intro 33678
intro 33679
gen 33680
gen 33681
mp 126 33673 33682
intro 33683
= 23246 208
spec 115 51 5570
= 1 6
subst 33687 208 328 23273 32922
subst 23251 328 208 33688 23248
mp 33685 33686 33689
intro 33690
gen 33691
mp 118 33684 33692
intro 33693
spec 110 1 5570
mp 3 33695 16126
intro 33696
gen 33697
mp 113 33694 33698
intro 33699
= 20940 1
spec 105 0 5570
mp 33701 33702 23256
intro 33703
gen 33704
mp 108 33700 33705
intro 33706
* 1 0
= 33708 0
spec 100 0 5570
mul0 1
law 33711
mp 33709 33710 33712
intro 33713
gen 33714
mp 103 33707 33715
intro 33716
spec 95 1 5570
mp 56 33718 23190
intro 33719
gen 33720
mp 98 33717 33721
intro 33722
spec 90 51 5570
mp 53 33724 9842
intro 33725
gen 33726
mp 93 33723 33727
intro 33728
* 69 208
* 17 236
= 33730 33731
imp 84 33732
all 33733
* 59 0
* 5 33708
= 33735 33736
ind 84
* 69 0
= 33739 1
= 10016 70
= 1 22663
refl 33708
law 33743
subst 33742 33708 0 33712 33744
refl 22663
law 33746
subst 33741 0 33708 33745 33747
= 1 10016
mul0 5
law 33750
subst 33749 22663 0 33751 33747
subst 8712 22663 33736 33748 33752
mul0 59
law 33754
subst 33740 0 33736 33753 33755
mp 33737 33738 33756
* 462 6
= 33758 1
+ 82 69
* 462 5
+ 33761 462
= 33762 1
+ 83 69
+ 30387 462
= 33765 1
+ 59 5
* 17 33767
+ 69 17
* 127 33769
= 33770 370
= 1 32512
mulS 5 1
law 33773
refl 236
law 33775
subst 33772 236 33767 33774 33776
refl 33768
law 33778
subst 33771 33767 236 33777 33779
= 1 33770
* 127 1128
+ 30387 370
= 33782 33783
spec 28099 59 28100
spec 33784 5 33785
subst 33781 33768 33764 33786 33779
subst 33766 33768 33731 33780 33787
= 33762 29519
refl 33760
law 33790
subst 33789 82 83 5570 33791
subst 33763 33764 33731 33788 33792
mulS 69 1
law 33794
subst 33759 33760 33731 33793 33795
intro 33796
gen 33797
mp 33734 33757 33798
gen 33799
gen 33800
mp 87 33729 33801
intro 33802
* 2390 5
= 33804 1
* 1 18
* 5 2390
= 33807 1
+ 1405 64
+ 14394 9393
= 33810 1
+ 70 64
+ 163 9393
= 33813 1481
spec 66 1 5570
spec 65 5 33815
refl 33812
law 33817
subst 33814 64 59 33816 33818
= 33810 32591
spec 65 17 33815
refl 33809
law 33822
subst 33820 1405 70 33821 33823
subst 33811 33812 77 33819 33824
* 5 128
+ 14394 59
= 33826 33827
spec 73 17 27351
spec 33828 5 33829
subst 33808 33809 77 33825 33830
* 2390 1
* 1 2390
= 33832 33833
spec 66 18 5570
spec 33834 1 33835
subst 33805 33806 77 33831 33836
gen 33837
gen 33838
gen 33839
mp 81 33803 33840
intro 33841
* 17 32716
+ 69 235
= 33843 33844
imp 72 33845
all 33846
* 5 20940
+ 59 22663
= 33848 33849
ind 72
* 17 16730
= 33852 1
= 69 1
+ 59 0
+ 69 0
= 33856 1128
refl 33855
law 33858
subst 33857 0 22663 33752 33859
= 1 33856
add0 59
law 33862
subst 33861 33855 59 33863 33859
subst 33854 33855 33849 33860 33864
= 33852 70
refl 33848
law 33867
subst 33866 20940 1 23256 33868
subst 33853 59 33849 33865 33869
mp 33850 33851 33870
* 127 32731
= 33872 1
* 17 9
* 127 32729
= 33875 1
+ 68 17
* 127 18
+ 33878 127
= 33879 1
+ 71 17
+ 462 163
+ 33882 127
= 33883 1
+ 70 17
+ 69 33885
+ 163 127
+ 462 33887
= 33888 1146
mulS 17 1
law 33890
subst 32433 235 33885 33891 32435
refl 33886
law 33893
subst 33889 33885 235 33892 33894
+ 33882 1
+ 462 1481
= 33896 33897
+ 16176 1
+ 1451 8
= 33899 33900
all 33901
spec 23 69 5570
spec 33902 70 33903
spec 33898 17 33904
subst 33884 33886 33844 33895 33905
= 33879 17214
refl 33877
law 33908
subst 33907 68 71 5570 33909
subst 33880 33881 33844 33906 33910
mulS 17 8
law 33912
subst 33876 33877 33844 33911 33913
= 33872 370
refl 33843
law 33916
subst 33915 32716 9 32734 33917
subst 33873 33874 33844 33914 33918
intro 33919
gen 33920
mp 33847 33871 33921
gen 33922
gen 33923
mp 75 33842 33924
intro 33925
= 236 31239
imp 65 33927
all 33928
= 33708 48
ind 65
= 22663 1
subst 9941 48 0 9939 9943
subst 33932 0 48 33933 33712
mp 33930 33931 33934
= 32512 1
= 33769 1
+ 64 5
* 6 17
= 1 33939
spec 62 1 5570
spec 61 5 33941
refl 31239
law 33943
subst 33940 31239 33938 33942 33944
= 33769 42
refl 33767
law 33947
subst 33946 59 64 5570 33948
subst 33937 33938 31239 33945 33949
subst 33936 33767 31239 33950 33774
intro 33951
gen 33952
mp 33929 33935 33953
gen 33954
mp 67 33926 33955
intro 33956
* 6 208
+ 236 208
= 33958 33959
imp 61 33960
all 33961
+ 33708 0
= 31357 33963
ind 61
= 31361 1
+ 22663 0
= 1 33967
add0 33708
law 33969
refl 33963
law 33971
subst 33968 33963 33708 33970 33972
subst 8712 33708 33963 33973 33745
subst 33966 0 33963 33974 31365
mp 33964 33965 33975
* 183 6
= 33977 1
+ 21155 183
= 33979 1
+ 60 6
+ 69 5
+ 33982 183
= 33983 1
+ 60 5
s 33985
+ 33982 17
s 33987
= 33988 1
+ 33767 1
s 33990
+ 33769 5
s 33992
= 33993 1
+ 33767 208
+ 33769 6
= 33996 32947
refl 33995
law 33998
subst 33997 33767 236 33777 33999
= 1 33996
addS 33767 1
law 34002
subst 34001 33995 33991 34003 33999
subst 33994 33995 33959 34000 34004
= 33988 208
+ 33982 1
+ 1128 5
= 34007 34008
+ 554 1
+ 1146 5
= 34010 34011
all 34012
spec 29 59 5570
spec 34013 1 34014
spec 34009 5 34015
refl 33986
law 34017
subst 34006 33985 33990 34016 34018
subst 33989 33991 33959 34005 34019
addS 60 5
law 34021
subst 33984 33986 33959 34020 34022
= 33979 32951
subst 34024 58 60 5570 31485
subst 33980 33981 33959 34023 34025
mulS 6 1
law 34027
subst 33978 31483 33959 34026 34028
intro 34029
gen 34030
mp 33962 33976 34031
gen 34032
mp 63 33957 34033
intro 34034
= 8881 208
imp 56 34036
all 34037
* 51 0
= 34039 0
ind 56
mul0 51
law 34042
mp 34040 34041 34043
* 51 6
= 34045 1
+ 55 51
+ 251 51
= 34048 1
+ 55 0
s 34050
+ 251 0
s 34052
= 34053 1
subst 23266 55 1 5570 23268
= 34053 208
add0 55
law 34057
refl 34051
law 34059
subst 34056 34050 55 34058 34060
subst 34054 23236 208 34055 34061
addS 55 0
law 34063
subst 34049 34051 208 34062 34064
mulS 51 1
law 34066
subst 34046 34047 208 34065 34067
intro 34068
gen 34069
mp 34038 34044 34070
mp 57 34035 34071
intro 34072
= 27299 1
+ 33708 1
+ 22663 5
= 34076 1
= 34076 13
refl 34075
law 34079
subst 34078 33708 0 33712 34080
subst 34077 2 1 16126 34081
mulS 1 0
law 34083
subst 34074 34075 1 34082 34084
gen 34085
mp 54 34073 34086
intro 34087
= 12564 0
imp 49 34089
all 34090
* 0 0
= 34092 0
ind 49
mul0 0
law 34095
mp 34093 34094 34096
* 0 6
= 34098 1
+ 48 0
+ 9940 0
= 34101 1
add0 48
law 34103
subst 34102 48 0 5570 34104
mulS 0 1
law 34106
subst 34099 34100 0 34105 34107
intro 34108
gen 34109
mp 34091 34097 34110
mp 50 34088 34111
intro 34112
= 128 25
imp 34114 20991
= 143 8
imp 34116 5825
all 34117
spec 40 17 5570
spec 34118 5 34119
spec 34115 1 34120
= 150 1
= 17179 1
spec 14 5 23247
subst 34123 13 8 34124 5570
subst 34122 42 8 34125 17217
mp 36 34121 34126
intro 34127
gen 34128
gen 34129
gen 34130
mp 47 34113 34131
intro 34132
+ 17 208
= 34134 32716
imp 34135 37
imp 38 34136
all 34137
= 16730 20940
imp 34139 119
ind 38
subst 33676 20940 1 23256 5570
subst 1468 16730 1 34142 32963
intro 34143
mp 34140 34141 34144
= 32999 9
inj 25 8
law 34147
+ 127 6
= 34149 1
subst 34150 32716 9 32734 5570
= 1 34149
addS 17 1
law 34153
refl 34134
law 34155
subst 34152 34134 32999 34154 34156
subst 33002 34134 9 34151 34157
mp 34146 34148 34158
mp 36 5570 34159
intro 34160
intro 34161
gen 34162
mp 34138 34145 34163
gen 34164
gen 34165
mp 41 34133 34166
intro 34167
+ 127 18
= 34169 1
+ 2390 5
= 34171 1
+ 17630 1
+ 17754 1
= 34174 27952
spec 27207 17 27208
spec 34175 1 34176
= 34171 13
spec 17215 5 17216
refl 19
law 34180
subst 34178 18 17630 34179 34181
subst 34172 34173 31 34177 34182
= 1 34171
+ 2390 1
= 34185 27951
spec 20478 5 20479
spec 34186 1 34187
subst 34184 19 20 34188 34181
subst 34170 19 31 34183 34189
gen 34190
gen 34191
gen 34192
mp 35 34168 34193
intro 34194
+ 17 13
+ 150 17
= 1 34197
spec 20478 1 20479
spec 27206 5 34199
refl 26
law 34201
subst 34198 26 34196 34200 34202
= 34169 128
refl 20
law 34205
subst 34204 8 13 17656 34206
subst 34170 34196 26 34203 34207
subst 34172 20 26 34208 34188
gen 34209
gen 34210
gen 34211
mp 30 34195 34212
intro 34213
+ 18 208
+ 17 32716
= 34215 34216
imp 21 34217
all 34218
+ 8 0
+ 5 20940
= 34220 34221
ind 21
+ 18 0
= 34224 1
= 18 25
= 1 16730
refl 20940
law 34228
subst 34227 20940 1 23256 34229
subst 34226 1 20940 34230 12775
add0 8
law 34232
subst 34225 8 34221 34231 34233
mp 34222 34223 34234
+ 2390 6
= 34236 1
s 19
s 34171
= 34239 1
s 20
s 34169
= 34242 1
+ 17 9
+ 127 32729
= 34245 128
refl 34244
law 34247
subst 34246 9 32716 32737 34248
= 1 34245
addS 17 8
law 34251
subst 34250 34244 34241 34252 34248
subst 34243 34244 34216 34249 34253
= 34239 208
refl 34238
law 34256
subst 34255 19 20 5570 34257
subst 34240 34241 34216 34254 34258
addS 18 1
law 34260
subst 34237 34238 34216 34259 34261
intro 34262
gen 34263
mp 34219 34235 34264
gen 34265
gen 34266
mp 24 34214 34267
intro 34268
= 32716 29702
imp 14 34270
all 34271
= 20940 2
ind 14
= 1 17695
refl 2
law 34276
subst 34275 2 1 16126 34277
subst 33674 1 2 34278 23256
mp 34273 34274 34279
s 13
= 1 29705
spec 11 1 5570
spec 10 5 34283
subst 34282 29702 34281 34284 29750
= 32729 208
refl 9
law 34287
subst 34286 8 13 5570 34288
subst 32730 34281 29702 34285 34289
subst 32959 9 29702 34290 32734
intro 34291
gen 34292
mp 34272 34280 34293
gen 34294
mp 16 34269 34295
intro 34296
+ 6 208
s 32716
= 34298 34299
imp 10 34300
all 34301
+ 208 0
= 34303 23252
ind 10
+ 6 0
= 34306 1
subst 32903 1 20940 34230 32922
add0 208
law 34309
subst 34307 208 23252 34308 34310
mp 34304 34305 34311
+ 183 6
= 34313 1
s 7
s 29708
= 34316 1
s 9
s 32729
= 34319 208
refl 34318
law 34321
subst 34320 9 32716 32737 34322
= 34316 208
refl 34315
law 34325
subst 34324 7 9 5570 34326
subst 34317 34318 34299 34323 34327
addS 6 1
law 34329
subst 34314 34315 34299 34328 34330
intro 34331
gen 34332
mp 34302 34312 34333
gen 34334
mp 12 34297 34335
intro 34336
+ 0 208
= 34338 208
imp 3 34339
all 34340
+ 0 0
= 34342 0
ind 3
mp 34343 34344 12771
+ 0 6
= 34346 1
s 2
s 17695
= 34349 208
refl 34348
law 34351
subst 34350 2 1 5570 34352
addS 0 1
law 34354
subst 34347 34348 208 34353 34355
intro 34356
gen 34357
mp 34341 34345 34358
mp 4 34337 34359"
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
noncomputable def part18 := take Peanis.Theory.pa part17.rest 2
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
    (link Peanis.Theory.pa target part17.rest 2 result18 bodyOk)))))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n1) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ (n14 * n2)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n3) + n13) = (Nat.succ ((Nat.succ n1) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n1) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ (n14 * n2)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n4) + n13) = (Nat.succ ((Nat.succ n1) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = n2) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((n11 * n12) = n2) → False)) → False) → (((n11 = (Nat.succ 0)) → False) → (n11 = n2)))) → False)) → False) → ((∀ n11 : Nat, ((((((∀ n12 : Nat, (((n2 + n12) = (Nat.succ 0)) → False)) → False) → (n5 = 0)) → ((((((n4 * n0) = 0) → (n5 = 0)) → (((((∀ n12 : Nat, (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n5) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ (n16 * n2)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n5) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n5) * n14))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n12 * n11) = (n4 * n0)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = n2) → False)) → False) → ((((n4 * n0) = 0) → False) → (((∀ n12 : Nat, (((n2 * n12) = n11) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = n2) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((n11 * n12) = n2) → False)) → False) → (((n11 = (Nat.succ 0)) → False) → (n11 = n2)))) → False)) → False) → False) → (n5 = 0)) → False)) → False) → (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n5) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ (n14 * n2)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n6) + n13) = (Nat.succ ((Nat.succ n5) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n5) * n12))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n6 = 0) → (n7 = 0)) → ((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = n6) → False)) → False) → ((∀ n11 : Nat, (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = n6) → False)) → False) → ((((n6 * n7) + n11) = (n3 * n0)) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = n2) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((n11 * n12) = n2) → False)) → False) → (((n11 = (Nat.succ 0)) → False) → (n11 = n2)))) → False)) → False) → ((∀ n11 : Nat, ((((((∀ n12 : Nat, (((n2 + n12) = (Nat.succ 0)) → False)) → False) → (n8 = 0)) → (((((n0 = 0) → (n8 = 0)) → (((((∀ n12 : Nat, (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n8) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ (n16 * n2)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n8) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n8) * n14))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n12 * n11) = n0) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = n2) → False)) → False) → (((n0 = 0) → False) → (((∀ n12 : Nat, (((n2 * n12) = n11) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = n2) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((n11 * n12) = n2) → False)) → False) → (((n11 = (Nat.succ 0)) → False) → (n11 = n2)))) → False)) → False) → False) → (n8 = 0)) → False)) → False) → (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n8) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ (n14 * n2)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n8) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n8) * n12))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n9 = 0) → (n10 = 0)) → ((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = n9) → False)) → False) → ((∀ n11 : Nat, (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = n9) → False)) → False) → ((((n9 * n10) + n11) = n0) → False)) → False) → False)) → False)) → False)) → False) → (n7 = n10))))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n1)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ (n14 * n2)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * n2))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n3) + n13) = (Nat.succ ((Nat.succ n1) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n3)))))))) → ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n1)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ (n14 * n2)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * n2))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n4) + n13) = (Nat.succ ((Nat.succ n1) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n4)))))))) → (((((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = n2)) ∧ (∀ n11 : Nat, ((∃ n12 : Nat, ((n11 * n12) = n2)) → (((n11 = (Nat.succ 0)) → False) → (n11 = n2))))) → (∃ n11 : Nat, (((∃ n12 : Nat, ((n2 + n12) = (Nat.succ 0))) → (n5 = 0)) ∧ ((((n4 * n0) = 0) → (n5 = 0)) ∧ ((∃ n12 : Nat, ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n5)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ (n16 * n2)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 * n2))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n5) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n5) * n14))) + n12)))))))) ∧ ((n12 * n11) = (n4 * n0)))) ∧ ((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = n2)) → ((((n4 * n0) = 0) → False) → ((∃ n12 : Nat, ((n2 * n12) = n11)) → False)))))))) ∧ ((((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = n2)) ∧ (∀ n11 : Nat, ((∃ n12 : Nat, ((n11 * n12) = n2)) → (((n11 = (Nat.succ 0)) → False) → (n11 = n2))))) → False) → (n5 = 0))) → ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n5)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ (n14 * n2)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * n2))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n6) + n13) = (Nat.succ ((Nat.succ n5) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n5) * n12))) + n6)))))))) → ((((n6 = 0) → (n7 = 0)) ∧ ((∃ n11 : Nat, (((Nat.succ 0) + n11) = n6)) → (∃ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n11) + n12) = n6)) ∧ (((n6 * n7) + n11) = (n3 * n0)))))) → (((((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = n2)) ∧ (∀ n11 : Nat, ((∃ n12 : Nat, ((n11 * n12) = n2)) → (((n11 = (Nat.succ 0)) → False) → (n11 = n2))))) → (∃ n11 : Nat, (((∃ n12 : Nat, ((n2 + n12) = (Nat.succ 0))) → (n8 = 0)) ∧ (((n0 = 0) → (n8 = 0)) ∧ ((∃ n12 : Nat, ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n8)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ (n16 * n2)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 * n2))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n8) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n8) * n14))) + n12)))))))) ∧ ((n12 * n11) = n0))) ∧ ((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = n2)) → (((n0 = 0) → False) → ((∃ n12 : Nat, ((n2 * n12) = n11)) → False)))))))) ∧ ((((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = n2)) ∧ (∀ n11 : Nat, ((∃ n12 : Nat, ((n11 * n12) = n2)) → (((n11 = (Nat.succ 0)) → False) → (n11 = n2))))) → False) → (n8 = 0))) → ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n8)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ (n14 * n2)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * n2))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n8) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n8) * n12))) + n9)))))))) → ((((n9 = 0) → (n10 = 0)) ∧ ((∃ n11 : Nat, (((Nat.succ 0) + n11) = n9)) → (∃ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n11) + n12) = n9)) ∧ (((n9 * n10) + n11) = n0))))) → (n7 = n10))))))))))))))))))))) :=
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
