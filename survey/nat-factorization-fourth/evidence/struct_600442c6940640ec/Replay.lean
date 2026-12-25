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
v n3
v n0
* 5 6
v n2
= 7 8
imp 9 3
all 10
imp 11 3
s 1
s 13
+ 14 6
v n5
= 15 16
imp 17 3
all 18
imp 19 3
* 0 6
v n6
= 21 22
imp 23 3
all 24
imp 25 3
= 6 13
imp 27 3
= 6 16
imp 28 29
imp 26 30
all 31
imp 32 3
imp 20 33
imp 34 3
+ 22 6
= 36 13
imp 37 3
all 38
imp 39 3
v n4
= 41 1
imp 40 42
v n7
= 44 1
imp 45 42
* 13 0
s 47
= 15 48
imp 49 3
all 50
imp 51 3
* 6 48
+ 53 13
= 8 54
imp 55 3
all 56
imp 57 3
imp 58 3
imp 52 59
imp 60 3
s 8
+ 62 6
v n10
= 63 64
imp 65 3
all 66
imp 67 3
s 0
+ 69 6
* 62 5
s 71
= 70 72
imp 73 3
all 74
imp 75 3
* 6 72
+ 77 0
= 41 78
imp 79 3
all 80
imp 81 3
imp 82 3
imp 76 83
imp 84 3
v n11
* 0 86
s 87
+ 88 6
s 62
* 90 5
s 91
= 89 92
imp 93 3
all 94
imp 95 3
* 6 92
+ 97 87
= 41 98
imp 99 3
all 100
imp 101 3
imp 102 3
imp 96 103
imp 104 3
imp 85 105
imp 68 106
all 107
all 108
s 5
+ 110 6
v n8
s 112
* 113 0
s 114
= 111 115
imp 116 3
all 117
imp 118 3
* 6 115
+ 120 5
= 8 121
imp 122 3
all 123
imp 124 3
imp 125 3
imp 119 126
imp 127 3
imp 128 3
imp 109 129
imp 130 3
imp 131 3
imp 61 132
imp 133 3
imp 134 3
all 135
imp 136 3
imp 137 3
all 138
imp 139 3
* 6 0
= 141 112
imp 142 3
imp 140 143
imp 144 3
imp 145 3
all 146
imp 147 3
= 15 22
imp 149 3
all 150
imp 151 3
imp 45 3
* 22 6
= 154 0
imp 155 3
all 156
imp 157 3
imp 158 3
imp 153 159
imp 152 160
imp 161 3
imp 148 162
imp 163 3
imp 164 3
imp 46 165
imp 166 3
imp 167 3
imp 43 168
imp 169 3
imp 170 3
all 171
imp 172 3
imp 35 173
imp 35 3
= 5 1
imp 175 176
imp 177 3
imp 174 178
imp 179 3
= 63 112
imp 181 3
all 182
imp 183 3
v n9
* 0 185
s 186
+ 187 6
= 188 92
imp 189 3
all 190
imp 191 3
+ 97 186
= 41 193
imp 194 3
all 195
imp 196 3
imp 197 3
imp 192 198
imp 199 3
imp 85 200
imp 184 201
all 202
all 203
s 16
+ 205 6
s 22
* 207 0
s 208
= 206 209
imp 210 3
all 211
imp 212 3
* 6 209
+ 214 16
= 8 215
imp 216 3
all 217
imp 218 3
imp 219 3
imp 213 220
imp 221 3
imp 222 3
imp 204 223
imp 224 3
imp 225 3
imp 61 226
imp 227 3
imp 228 3
all 229
imp 230 3
imp 231 3
all 232
imp 233 3
= 8 1
imp 40 235
= 22 1
imp 237 235
imp 184 106
all 239
all 240
= 111 209
imp 242 3
all 243
imp 244 3
+ 214 5
= 8 246
imp 247 3
all 248
imp 249 3
imp 250 3
imp 245 251
imp 252 3
imp 253 3
imp 241 254
imp 255 3
imp 256 3
imp 61 257
imp 258 3
imp 259 3
all 260
imp 261 3
imp 262 3
all 263
imp 264 3
= 141 44
imp 266 3
imp 265 267
imp 268 3
imp 269 3
all 270
imp 271 3
imp 237 3
imp 273 159
imp 152 274
imp 275 3
imp 272 276
imp 277 3
imp 278 3
imp 238 279
imp 280 3
imp 281 3
imp 236 282
imp 283 3
imp 284 3
all 285
imp 286 3
imp 35 287
imp 175 2
imp 289 3
imp 288 290
imp 291 3
= 63 22
imp 293 3
all 294
imp 295 3
imp 296 201
all 297
all 298
s 41
* 300 0
s 301
= 111 302
imp 303 3
all 304
imp 305 3
* 6 302
+ 307 5
= 8 308
imp 309 3
all 310
imp 311 3
imp 312 3
imp 306 313
imp 314 3
imp 315 3
imp 299 316
imp 317 3
imp 318 3
imp 61 319
imp 320 3
imp 321 3
all 322
imp 323 3
imp 324 3
all 325
imp 326 3
= 7 0
imp 328 3
all 329
imp 330 3
imp 327 331
imp 292 332
imp 234 333
imp 180 334
all 335
all 336
all 337
all 338
imp 12 339
imp 4 340
all 341
all 342
all 343"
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
= 55 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 8 5
imp 94 89
all 95
imp 96 89
all 97
= 2 5
imp 99 89
all 100
imp 101 89
all 102
= 8 6
imp 104 89
all 105
imp 106 89
all 107
= 5 1
= 25 5
imp 110 89
all 111
imp 112 89
imp 109 113
all 114
all 115
v n3
+ 117 1
= 118 17
imp 119 89
all 120
imp 121 89
= 118 5
imp 123 89
all 124
imp 125 89
imp 113 126
imp 122 127
all 128
all 129
all 130
v n4
+ 132 1
= 133 117
imp 134 89
all 135
imp 136 89
+ 132 17
+ 138 1
+ 117 5
= 139 140
imp 141 89
all 142
imp 143 89
imp 113 144
imp 137 145
all 146
all 147
all 148
all 149
* 132 17
+ 151 1
* 117 5
= 152 153
imp 154 89
all 155
imp 156 89
imp 113 157
imp 137 158
all 159
all 160
all 161
all 162
+ 140 1
= 164 18
imp 165 89
all 166
imp 167 89
imp 168 122
all 169
all 170
all 171
s 17
+ 173 1
= 174 6
imp 175 89
all 176
imp 177 89
imp 113 178
all 179
all 180
= 7 5
imp 182 89
all 183
imp 184 89
imp 185 89
all 186
= 174 5
imp 188 89
all 189
imp 190 89
imp 109 89
imp 191 192
all 193
all 194
= 1 0
imp 196 89
s 1
= 5 198
imp 199 89
all 200
imp 201 89
imp 197 202
all 203
imp 113 89
= 8 17
imp 206 89
all 207
imp 208 89
imp 205 209
all 210
all 211
imp 192 191
imp 113 213
all 214
all 215
imp 209 109
imp 113 217
all 218
all 219
= 8 0
imp 221 196
all 222
all 223
* 17 198
* 5 198
= 225 226
imp 227 37
imp 122 228
all 229
all 230
all 231
all 228
all 233
all 234
s 51
+ 236 1
* 51 5
s 238
= 237 239
imp 240 89
all 241
imp 242 89
* 1 239
+ 244 51
= 17 245
imp 246 89
all 247
imp 248 89
imp 249 89
imp 243 250
imp 251 89
= 174 0
imp 253 89
all 254
imp 255 89
* 173 117
s 257
= 7 258
imp 259 89
all 260
imp 261 89
* 1 258
+ 263 5
= 132 264
imp 265 89
all 266
imp 267 89
imp 268 89
imp 262 269
imp 270 89
v n5
* 5 272
s 273
+ 274 1
s 173
* 276 117
s 277
= 275 278
imp 279 89
all 280
imp 281 89
* 1 278
+ 283 273
= 132 284
imp 285 89
all 286
imp 287 89
imp 288 89
imp 282 289
imp 290 89
imp 271 291
imp 256 292
all 293
all 294
imp 252 89
imp 295 296
imp 297 89
imp 298 89
imp 252 299
imp 300 89
imp 301 89
all 302
imp 303 89
imp 304 89
all 305
imp 306 89
all 307
+ 51 1
= 309 6
imp 310 89
all 311
imp 312 89
all 313
= 309 17
imp 315 89
all 316
imp 317 89
= 309 5
imp 319 89
all 320
imp 321 89
= 309 69
imp 323 89
all 324
imp 325 89
imp 322 326
imp 318 327
all 328
all 329
* 117 1
= 331 17
imp 332 89
all 333
imp 334 89
= 331 69
imp 336 89
all 337
imp 338 89
imp 335 339
all 340
all 341
all 342
imp 178 113
all 344
all 345
= 25 69
imp 347 89
all 348
imp 349 89
imp 322 350
all 351
all 352
= 8 117
imp 354 89
all 355
imp 356 89
= 59 17
imp 358 89
all 359
imp 360 89
imp 357 361
imp 322 362
all 363
imp 126 89
imp 364 365
imp 366 89
imp 367 89
imp 322 368
imp 369 89
imp 370 89
all 371
imp 372 89
all 373
all 374
s 117
= 7 376
imp 377 89
all 378
imp 379 89
* 376 1
+ 381 5
= 382 17
imp 383 89
all 384
imp 385 89
imp 386 89
imp 380 387
imp 388 89
imp 389 89
all 390
imp 391 89
all 392
all 393
* 258 1
+ 395 5
= 396 132
imp 397 89
all 398
imp 399 89
imp 400 89
imp 262 401
imp 402 89
imp 403 271
all 404
all 405
all 406
all 407
imp 271 89
all 409
imp 410 89
all 411
all 412
all 413
imp 322 202
all 415
* 5 5
* 5 417
s 418
= 58 419
imp 420 89
all 421
imp 422 89
imp 322 423
all 424
* 117 17
* 426 59
* 153 70
= 427 428
all 429
all 430
all 431
all 432
= 309 132
imp 434 89
all 435
imp 436 89
= 8 132
imp 438 89
all 439
imp 440 89
= 59 272
imp 442 89
all 443
imp 444 89
imp 441 445
imp 322 446
all 447
= 25 117
imp 449 89
all 450
imp 451 89
= 7 17
imp 453 89
all 454
imp 455 89
* 173 272
s 457
* 458 5
* 376 272
s 460
* 461 1
s 462
= 459 463
imp 464 89
all 465
imp 466 89
imp 467 89
all 468
imp 469 89
imp 456 470
imp 452 471
imp 448 472
imp 437 473
all 474
all 475
all 476
all 477
s 70
* 5 479
+ 480 1
* 17 481
s 482
s 69
* 484 479
= 483 485
all 486
all 487
all 488
= 59 117
imp 490 89
all 491
imp 492 89
imp 209 493
imp 322 494
all 495
= 7 117
imp 497 89
all 498
imp 499 89
* 6 132
s 501
* 502 1
* 376 132
s 504
* 505 17
s 506
= 503 507
imp 508 89
all 509
imp 510 89
imp 500 511
all 512
imp 513 89
all 514
imp 515 89
imp 496 516
imp 318 517
all 518
all 519
s 381
+ 426 5
* 521 522
+ 17 523
* 1 522
+ 525 17
* 526 376
+ 527 5
= 524 528
all 529
all 530
all 531
all 532
= 174 505
imp 534 89
all 535
imp 536 89
* 1 505
+ 538 17
= 272 539
imp 540 89
all 541
imp 542 89
imp 543 89
imp 537 544
imp 545 89
* 505 1
= 547 5
imp 548 89
all 549
imp 550 89
+ 272 5
= 552 539
imp 553 89
all 554
imp 555 89
imp 556 89
imp 537 557
imp 558 89
imp 551 559
imp 546 560
all 561
all 562
all 563
all 564
all 565
= 309 117
imp 567 89
all 568
imp 569 89
= 59 132
imp 571 89
all 572
imp 573 89
imp 357 574
imp 322 575
all 576
= 5 539
imp 578 89
all 579
imp 580 89
imp 581 89
imp 537 582
imp 583 89
= 174 272
imp 585 89
all 586
imp 587 89
v n6
* 173 589
s 590
= 7 591
imp 592 89
all 593
imp 594 89
v n7
* 1 591
+ 597 5
= 596 598
imp 599 89
all 600
imp 601 89
imp 602 89
imp 595 603
imp 604 89
= 117 598
imp 606 89
all 607
imp 608 89
imp 609 89
imp 595 610
imp 611 89
imp 605 612
imp 588 613
all 614
all 615
imp 616 89
imp 584 617
imp 618 89
imp 619 89
all 620
imp 621 89
imp 357 622
imp 577 623
imp 570 624
all 625
all 626
all 627
all 628
imp 271 441
all 630
all 631
all 632
all 633
imp 205 456
all 635
all 636
s 132
+ 638 1
s 272
= 639 640
imp 641 89
all 642
imp 643 89
* 638 5
+ 645 117
= 646 272
* 638 1
+ 648 17
= 649 272
imp 650 209
imp 647 651
imp 644 652
all 653
all 654
all 655
all 656
all 657
all 658
= 174 376
imp 660 89
all 661
imp 662 89
+ 381 17
= 664 132
imp 665 89
all 666
imp 667 89
imp 668 89
imp 663 669
imp 670 89
= 382 132
imp 672 89
all 673
imp 674 89
imp 675 89
imp 380 676
imp 677 89
imp 678 109
imp 671 679
all 680
all 681
all 682
all 683
imp 271 403
all 685
all 686
all 687
all 688
= 7 505
imp 690 89
all 691
imp 692 89
+ 538 5
= 272 694
imp 695 89
all 696
imp 697 89
imp 698 89
imp 693 699
imp 700 89
imp 701 109
imp 546 702
all 703
all 704
all 705
all 706
all 707
= 133 5
imp 709 89
all 710
imp 711 89
* 173 132
s 713
= 7 714
imp 715 89
all 716
imp 717 89
* 1 714
+ 719 5
= 117 720
imp 721 89
all 722
imp 723 89
imp 724 89
imp 718 725
imp 726 89
imp 605 727
imp 588 728
all 729
all 730
imp 731 89
all 732
imp 733 89
imp 712 734
imp 364 735
imp 322 736
all 737
all 738
all 739
all 740
+ 376 1
s 645
= 742 743
imp 744 89
all 745
imp 746 89
* 1 743
+ 748 117
= 17 749
imp 750 89
all 751
imp 752 89
imp 753 89
imp 747 754
imp 755 89
= 174 589
imp 757 89
all 758
imp 759 89
* 173 596
s 761
= 7 762
imp 763 89
all 764
imp 765 89
v n8
* 1 762
+ 768 5
= 767 769
imp 770 89
all 771
imp 772 89
imp 773 89
imp 766 774
imp 775 89
imp 776 271
imp 760 777
all 778
all 779
imp 780 89
imp 756 781
imp 782 89
imp 783 89
all 784
imp 785 89
imp 786 89
all 787
imp 788 89
all 789
all 790
all 791
all 792
* 173 767
s 794
= 7 795
imp 796 89
all 797
imp 798 89
v n9
* 1 795
+ 801 5
= 800 802
imp 803 89
all 804
imp 805 89
imp 806 89
imp 799 807
imp 808 89
imp 809 605
imp 588 810
all 811
all 812
= 174 117
imp 814 89
all 815
imp 816 89
= 272 720
imp 818 89
all 819
imp 820 89
imp 821 89
imp 718 822
imp 823 89
imp 824 605
imp 817 825
imp 813 826
all 827
all 828
all 829
all 830
all 831
all 832
all 833
* 5 596
s 835
+ 836 1
= 837 278
imp 838 89
all 839
imp 840 89
+ 283 835
= 132 842
imp 843 89
all 844
imp 845 89
imp 846 89
imp 841 847
imp 848 89
imp 271 849
imp 760 850
all 851
all 852
imp 756 89
imp 853 854
imp 855 89
imp 856 89
imp 252 857
imp 858 89
imp 859 89
all 860
imp 861 89
imp 862 89
all 863
imp 864 89
s 589
= 174 866
imp 867 89
all 868
imp 869 89
imp 870 850
all 871
all 872
* 117 272
s 874
+ 875 1
s 638
* 877 5
s 878
= 876 879
imp 880 89
all 881
imp 882 89
* 1 879
+ 884 874
= 17 885
imp 886 89
all 887
imp 888 89
imp 889 89
imp 883 890
imp 891 89
imp 892 89
imp 873 893
imp 894 89
imp 895 89
imp 252 896
imp 897 89
imp 898 89
all 899
imp 900 89
imp 901 89
all 902
imp 903 89
imp 865 904
all 905
all 906
all 907
imp 865 89
all 909
imp 910 89
all 911
all 912
* 5 589
s 914
+ 915 1
= 916 278
imp 917 89
all 918
imp 919 89
+ 283 914
= 132 921
imp 922 89
all 923
imp 924 89
imp 925 89
imp 920 926
imp 927 89
imp 271 928
imp 256 929
all 930
all 931
= 742 239
imp 933 89
all 934
imp 935 89
+ 244 117
= 17 937
imp 938 89
all 939
imp 940 89
imp 941 89
imp 936 942
imp 943 89
imp 944 89
imp 932 945
imp 946 89
imp 947 89
imp 252 948
imp 949 89
imp 950 89
all 951
imp 952 89
imp 953 89
all 954
imp 955 89
= 1 51
imp 956 957
all 958
all 959
= 742 879
imp 961 89
all 962
imp 963 89
+ 884 117
= 17 965
imp 966 89
all 967
imp 968 89
imp 969 89
imp 964 970
imp 971 89
imp 972 89
imp 873 973
imp 974 89
imp 975 89
imp 252 976
imp 977 89
imp 978 89
all 979
imp 980 89
imp 981 89
all 982
imp 983 89
= 174 596
imp 985 89
all 986
imp 987 89
* 5 767
s 989
+ 990 1
= 991 278
imp 992 89
all 993
imp 994 89
+ 283 989
= 132 996
imp 997 89
all 998
imp 999 89
imp 1000 89
imp 995 1001
imp 1002 89
imp 271 1003
imp 988 1004
all 1005
all 1006
* 640 5
s 1008
= 742 1009
imp 1010 89
all 1011
imp 1012 89
* 1 1009
+ 1014 117
= 17 1015
imp 1016 89
all 1017
imp 1018 89
imp 1019 89
imp 1013 1020
imp 1021 89
imp 1022 89
imp 1007 1023
imp 1024 89
imp 1025 89
imp 252 1026
imp 1027 89
imp 1028 89
all 1029
imp 1030 89
imp 1031 89
all 1032
imp 1033 89
* 1 117
= 5 1035
imp 1036 89
imp 1034 1037
imp 1038 89
imp 1039 89
all 1040
imp 1041 89
imp 984 1042
all 1043
all 1044
all 1045
= 639 1009
imp 1047 89
all 1048
imp 1049 89
+ 1014 132
= 17 1051
imp 1052 89
all 1053
imp 1054 89
imp 1055 89
imp 1050 1056
imp 1057 89
imp 1058 89
imp 1007 1059
imp 1060 89
imp 1061 89
imp 252 1062
imp 1063 89
imp 1064 89
all 1065
imp 1066 89
imp 1067 89
all 1068
imp 1069 89
imp 1034 109
imp 1070 1071
all 1072
all 1073
all 1074
all 1075
* 5 800
s 1077
+ 1078 1
= 1079 278
imp 1080 89
all 1081
imp 1082 89
+ 283 1077
= 132 1084
imp 1085 89
all 1086
imp 1087 89
imp 1088 89
imp 1083 1089
imp 1090 89
imp 271 1091
imp 760 1092
all 1093
all 1094
imp 1095 854
imp 1096 89
imp 1097 89
imp 252 1098
imp 1099 89
imp 1100 89
all 1101
imp 1102 89
imp 1103 89
all 1104
imp 1105 89
+ 767 589
= 174 1107
imp 1108 89
all 1109
imp 1110 89
imp 1111 1092
all 1112
all 1113
* 272 117
s 1115
+ 1116 1
+ 589 132
s 1118
* 1119 5
s 1120
= 1117 1121
imp 1122 89
all 1123
imp 1124 89
* 1 1121
+ 1126 1115
= 17 1127
imp 1128 89
all 1129
imp 1130 89
imp 1131 89
imp 1125 1132
imp 1133 89
imp 1134 89
imp 1114 1135
imp 1136 89
imp 1137 89
imp 252 1138
imp 1139 89
imp 1140 89
all 1141
imp 1142 89
imp 1143 89
all 1144
imp 1145 89
imp 1106 1146
all 1147
all 1148
imp 865 1149
all 1150
all 1151
all 1152
= 174 767
imp 1154 89
all 1155
imp 1156 89
imp 1157 1092
all 1158
all 1159
* 866 5
s 1161
= 639 1162
imp 1163 89
all 1164
imp 1165 89
* 1 1162
+ 1167 132
= 17 1168
imp 1169 89
all 1170
imp 1171 89
imp 1172 89
imp 1166 1173
imp 1174 89
imp 1175 89
imp 1160 1176
imp 1177 89
imp 1178 89
imp 252 1179
imp 1180 89
imp 1181 89
all 1182
imp 1183 89
imp 1184 89
all 1185
imp 1186 89
imp 988 1092
all 1188
all 1189
imp 1190 1023
imp 1191 89
imp 1192 89
imp 252 1193
imp 1194 89
imp 1195 89
all 1196
imp 1197 89
imp 1198 89
all 1199
imp 1200 89
= 70 5
imp 1202 89
all 1203
imp 1204 89
imp 1201 1205
imp 1187 1206
imp 137 1207
all 1208
all 1209
all 1210
all 1211
all 1212
= 331 5
imp 1214 89
all 1215
imp 1216 89
imp 1205 1217
imp 335 1218
all 1219
all 1220
all 1221
= 17 0
imp 1223 89
* 426 1
= 1225 153
imp 1226 89
all 1227
imp 1228 89
imp 1229 1205
imp 1224 1230
all 1231
all 1232
all 1233
= 237 272
imp 1235 89
all 1236
imp 1237 89
v n10
* 5 1239
s 1240
+ 1241 1
= 1242 278
imp 1243 89
all 1244
imp 1245 89
+ 283 1240
= 132 1247
imp 1248 89
all 1249
imp 1250 89
imp 1251 89
imp 1246 1252
imp 1253 89
imp 271 1254
imp 988 1255
all 1256
all 1257
imp 1258 1023
imp 1259 89
imp 1260 89
imp 252 1261
imp 1262 89
imp 1263 89
all 1264
imp 1265 89
imp 1266 89
all 1267
imp 1268 89
= 64 117
imp 1269 1270
all 1271
* 272 1
= 1273 5
imp 1274 89
all 1275
imp 1276 89
imp 1277 89
= 174 800
imp 1279 89
all 1280
imp 1281 89
imp 1282 1255
all 1283
all 1284
s 596
* 1286 5
s 1287
= 742 1288
imp 1289 89
all 1290
imp 1291 89
* 1 1288
+ 1293 117
= 17 1294
imp 1295 89
all 1296
imp 1297 89
imp 1298 89
imp 1292 1299
imp 1300 89
imp 1301 89
imp 1285 1302
imp 1303 89
imp 1304 89
imp 252 1305
imp 1306 89
imp 1307 89
all 1308
imp 1309 89
imp 1310 89
all 1311
imp 1312 89
imp 1313 574
all 1314
= 133 17
imp 1316 89
all 1317
imp 1318 89
imp 1315 1319
imp 1319 1315
imp 1321 89
imp 1320 1322
imp 1323 89
imp 1278 1324
imp 1272 1325
imp 1224 1326
imp 1238 1327
all 1328
all 1329
all 1330
all 1331
all 1332
+ 272 1
= 1334 51
imp 1335 89
all 1336
imp 1337 89
imp 1338 1223
= 117 0
imp 1340 1223
imp 1157 1255
all 1342
all 1343
= 742 1162
imp 1345 89
all 1346
imp 1347 89
+ 1167 117
= 17 1349
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
imp 1348 1354
imp 1355 89
imp 1356 89
imp 1344 1357
imp 1358 89
imp 1359 89
imp 252 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
* 1 17
= 1369 132
imp 1370 89
imp 1368 1371
imp 1372 89
imp 1373 89
all 1374
imp 1375 89
imp 1340 89
= 1273 17
imp 1378 89
all 1379
imp 1380 89
imp 1381 89
imp 1377 1382
imp 1238 1383
imp 1384 89
imp 1376 1385
imp 1386 89
imp 1387 89
imp 1341 1388
imp 1389 89
imp 1390 89
imp 1339 1391
imp 1392 89
imp 1201 1270
imp 1393 1394
all 1395
all 1396
all 1397
all 1398
all 1399
= 133 51
imp 1401 89
all 1402
imp 1403 89
= 5 0
imp 1404 1405
imp 1223 1405
imp 1270 89
imp 1201 1408
imp 1409 89
imp 1410 89
all 1411
imp 1412 89
= 237 132
imp 1414 89
all 1415
imp 1416 89
* 132 1
= 1418 5
imp 1419 89
all 1420
imp 1421 89
imp 1422 89
imp 1224 1423
imp 1417 1424
imp 1425 89
imp 1413 1426
imp 1427 89
imp 1428 89
imp 1407 1429
imp 1430 89
imp 1431 89
imp 1406 1432
imp 1433 89
all 1394
imp 1434 1435
all 1436
all 1437
all 1438
all 1439
imp 1434 1425
all 1441
all 1442
all 1443
all 1444
= 639 117
imp 1446 89
all 1447
imp 1448 89
s 151
+ 1450 1
= 1451 153
imp 1452 89
all 1453
imp 1454 89
imp 113 1455
imp 318 1456
imp 1449 1457
all 1458
all 1459
all 1460
all 1461
imp 1434 89
all 1463
imp 1464 89
imp 1465 89
all 1466
imp 1467 89
all 1468
all 1469
= 237 117
imp 1471 89
all 1472
imp 1473 89
imp 1034 361
all 1475
imp 1338 1405
imp 1269 1408
imp 1478 89
imp 1479 89
all 1480
imp 1481 89
imp 1224 1278
imp 1238 1483
imp 1484 89
imp 1482 1485
imp 1486 89
imp 1487 89
imp 1407 1488
imp 1489 89
imp 1490 89
imp 1477 1491
imp 1492 89
imp 1493 89
all 1494
imp 1495 89
imp 1496 126
all 1497
imp 1476 1498
imp 1498 1476
imp 1500 89
imp 1499 1501
imp 1502 89
imp 197 1503
imp 1474 1504
all 1505
all 1506
all 1507
imp 957 89
= 1 117
imp 1509 1510
imp 574 1511
all 1512
imp 1513 89
imp 1474 1514
imp 1515 89
imp 1404 1223
= 132 0
imp 1518 1223
imp 1160 1357
imp 1520 89
imp 1521 89
imp 252 1522
imp 1523 89
imp 1524 89
all 1525
imp 1526 89
imp 1527 89
all 1528
imp 1529 89
= 64 272
imp 1531 89
imp 1530 1532
imp 1533 89
imp 1534 89
all 1535
imp 1536 89
imp 1518 89
imp 1538 1423
imp 1417 1539
imp 1540 89
imp 1537 1541
imp 1542 89
imp 1543 89
imp 1519 1544
imp 1545 89
imp 1546 89
imp 1517 1547
imp 1548 89
imp 1549 89
all 1550
imp 1551 89
imp 1516 1552
imp 1516 89
imp 1554 1405
imp 1555 89
imp 1553 1556
imp 1557 89
imp 865 574
imp 1558 1559
all 1560
all 1561
all 1562
all 1563
imp 1405 89
= 59 589
imp 1566 89
all 1567
imp 1568 89
= 1 272
imp 1509 1570
imp 1569 1571
all 1572
imp 1573 89
imp 1238 1574
imp 1575 89
+ 589 1
= 1577 51
imp 1578 89
all 1579
imp 1580 89
imp 1581 1223
v n11
* 5 1583
s 1584
+ 1585 1
= 1586 278
imp 1587 89
all 1588
imp 1589 89
+ 283 1584
= 132 1591
imp 1592 89
all 1593
imp 1594 89
imp 1595 89
imp 1590 1596
imp 1597 89
imp 271 1598
imp 1157 1599
all 1600
all 1601
imp 1602 1357
imp 1603 89
imp 1604 89
imp 252 1605
imp 1606 89
imp 1607 89
all 1608
imp 1609 89
imp 1610 89
all 1611
imp 1612 89
imp 1613 1532
imp 1614 89
imp 1615 89
all 1616
imp 1617 89
= 237 589
imp 1619 89
all 1620
imp 1621 89
* 589 1
= 1623 5
imp 1624 89
all 1625
imp 1626 89
imp 1627 89
imp 1538 1628
imp 1622 1629
imp 1630 89
imp 1618 1631
imp 1632 89
imp 1633 89
imp 1519 1634
imp 1635 89
imp 1636 89
imp 1582 1637
imp 1638 89
imp 1639 89
all 1640
imp 1641 89
imp 1576 1642
imp 1576 89
imp 1644 1405
imp 1645 89
imp 1643 1646
imp 1647 89
imp 1581 1405
imp 1340 1405
imp 988 1599
all 1651
all 1652
imp 1653 1023
imp 1654 89
imp 1655 89
imp 252 1656
imp 1657 89
imp 1658 89
all 1659
imp 1660 89
imp 1661 89
all 1662
imp 1663 89
= 64 132
imp 1665 89
imp 1664 1666
imp 1667 89
imp 1668 89
all 1669
imp 1670 89
imp 1377 1628
imp 1622 1672
imp 1673 89
imp 1671 1674
imp 1675 89
imp 1676 89
imp 1650 1677
imp 1678 89
imp 1679 89
imp 1649 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
imp 1576 1685
imp 1644 196
imp 1687 89
imp 1686 1688
imp 1689 89
imp 1690 113
imp 1648 1691
all 1692
all 1693
imp 197 1694
imp 1565 1695
imp 1205 1696
all 1697
all 1698
all 1699
= 48 5
imp 1701 89
all 1702
imp 1703 89
imp 1704 196
all 1705
imp 1581 1518
= 596 0
imp 1708 1518
= 174 1239
imp 1710 89
all 1711
imp 1712 89
imp 1713 1599
all 1714
all 1715
s 767
* 1717 5
s 1718
= 742 1719
imp 1720 89
all 1721
imp 1722 89
* 1 1719
+ 1724 117
= 17 1725
imp 1726 89
all 1727
imp 1728 89
imp 1729 89
imp 1723 1730
imp 1731 89
imp 1732 89
imp 1716 1733
imp 1734 89
imp 1735 89
imp 252 1736
imp 1737 89
imp 1738 89
all 1739
imp 1740 89
imp 1741 89
all 1742
imp 1743 89
= 64 767
imp 1745 89
imp 1744 1746
imp 1747 89
imp 1748 89
all 1749
imp 1750 89
imp 1708 89
imp 1752 1628
imp 1622 1753
imp 1754 89
imp 1751 1755
imp 1756 89
imp 1757 89
imp 1709 1758
imp 1759 89
imp 1760 89
imp 1707 1761
imp 1762 89
imp 1763 89
all 1764
imp 1765 89
imp 1576 1766
imp 1644 1340
imp 1768 89
imp 1767 1769
imp 1770 89
+ 640 1
= 1772 1162
imp 1773 89
all 1774
imp 1775 89
+ 1167 272
= 17 1777
imp 1778 89
all 1779
imp 1780 89
imp 1781 89
imp 1776 1782
imp 1783 89
imp 1784 89
imp 1160 1785
imp 1786 89
imp 1787 89
imp 252 1788
imp 1789 89
imp 1790 89
all 1791
imp 1792 89
imp 1793 89
all 1794
imp 1795 89
= 589 0
imp 1797 1223
= 64 596
imp 1799 89
imp 1613 1800
imp 1801 89
imp 1802 89
all 1803
imp 1804 89
imp 1797 89
imp 1806 1628
imp 1622 1807
imp 1808 89
imp 1805 1809
imp 1810 89
imp 1811 89
imp 1798 1812
imp 1813 89
imp 1814 89
imp 1582 1815
imp 1816 89
imp 1817 89
all 1818
imp 1819 89
imp 1576 1820
imp 1821 1646
imp 1822 89
imp 1106 1217
imp 1823 1824
imp 1796 1825
imp 1771 1826
all 1827
all 1828
all 1829
all 1830
all 1831
imp 1205 1832
imp 197 1833
all 1834
all 1835
= 59 596
imp 1837 89
all 1838
imp 1839 89
= 1 589
imp 1509 1841
imp 1840 1842
all 1843
imp 1844 89
imp 1622 1845
imp 1846 89
+ 596 1
= 1848 51
imp 1849 89
all 1850
imp 1851 89
= 272 0
imp 1852 1853
= 767 0
imp 1855 1853
= 174 1583
imp 1857 89
all 1858
imp 1859 89
v n12
* 5 1861
s 1862
+ 1863 1
= 1864 278
imp 1865 89
all 1866
imp 1867 89
+ 283 1862
= 132 1869
imp 1870 89
all 1871
imp 1872 89
imp 1873 89
imp 1868 1874
imp 1875 89
imp 271 1876
imp 1860 1877
all 1878
all 1879
s 800
* 1881 5
s 1882
= 742 1883
imp 1884 89
all 1885
imp 1886 89
* 1 1883
+ 1888 117
= 17 1889
imp 1890 89
all 1891
imp 1892 89
imp 1893 89
imp 1887 1894
imp 1895 89
imp 1896 89
imp 1880 1897
imp 1898 89
imp 1899 89
imp 252 1900
imp 1901 89
imp 1902 89
all 1903
imp 1904 89
imp 1905 89
all 1906
imp 1907 89
= 64 800
imp 1909 89
imp 1908 1910
imp 1911 89
imp 1912 89
all 1913
imp 1914 89
= 237 596
imp 1916 89
all 1917
imp 1918 89
imp 1855 89
* 596 1
= 1921 5
imp 1922 89
all 1923
imp 1924 89
imp 1925 89
imp 1920 1926
imp 1919 1927
imp 1928 89
imp 1915 1929
imp 1930 89
imp 1931 89
imp 1856 1932
imp 1933 89
imp 1934 89
imp 1854 1935
imp 1936 89
imp 1937 89
all 1938
imp 1939 89
imp 1847 1940
imp 1847 89
imp 1942 1518
imp 1943 89
imp 1941 1944
imp 1945 89
+ 866 1
= 1947 1288
imp 1948 89
all 1949
imp 1950 89
+ 1293 589
= 17 1952
imp 1953 89
all 1954
imp 1955 89
imp 1956 89
imp 1951 1957
imp 1958 89
imp 1959 89
imp 1285 1960
imp 1961 89
imp 1962 89
imp 252 1963
imp 1964 89
imp 1965 89
all 1966
imp 1967 89
imp 1968 89
all 1969
imp 1970 89
imp 1852 1340
imp 1708 1340
imp 1282 1877
all 1974
all 1975
imp 1976 1302
imp 1977 89
imp 1978 89
imp 252 1979
imp 1980 89
imp 1981 89
all 1982
imp 1983 89
imp 1984 89
all 1985
imp 1986 89
imp 1987 1746
imp 1988 89
imp 1989 89
all 1990
imp 1991 89
imp 1752 1926
imp 1919 1993
imp 1994 89
imp 1992 1995
imp 1996 89
imp 1997 89
imp 1973 1998
imp 1999 89
imp 2000 89
imp 1972 2001
imp 2002 89
imp 2003 89
all 2004
imp 2005 89
imp 1847 2006
imp 1942 1223
imp 2008 89
imp 2007 2009
imp 2010 89
imp 1269 1422
imp 2011 2012
imp 1971 2013
imp 1946 2014
= 59 767
imp 2016 89
all 2017
imp 2018 89
= 1 596
imp 1509 2020
imp 2019 2021
all 2022
imp 2023 89
imp 1919 2024
imp 2025 89
+ 767 1
= 2027 51
imp 2028 89
all 2029
imp 2030 89
imp 2031 1797
= 800 0
imp 2033 1797
= 174 1861
imp 2035 89
all 2036
imp 2037 89
v n13
* 5 2039
s 2040
+ 2041 1
= 2042 278
imp 2043 89
all 2044
imp 2045 89
+ 283 2040
= 132 2047
imp 2048 89
all 2049
imp 2050 89
imp 2051 89
imp 2046 2052
imp 2053 89
imp 271 2054
imp 2038 2055
all 2056
all 2057
s 1239
* 2059 5
s 2060
= 742 2061
imp 2062 89
all 2063
imp 2064 89
* 1 2061
+ 2066 117
= 17 2067
imp 2068 89
all 2069
imp 2070 89
imp 2071 89
imp 2065 2072
imp 2073 89
imp 2074 89
imp 2058 2075
imp 2076 89
imp 2077 89
imp 252 2078
imp 2079 89
imp 2080 89
all 2081
imp 2082 89
imp 2083 89
all 2084
imp 2085 89
= 64 1239
imp 2087 89
imp 2086 2088
imp 2089 89
imp 2090 89
all 2091
imp 2092 89
= 237 767
imp 2094 89
all 2095
imp 2096 89
imp 2033 89
* 767 1
= 2099 5
imp 2100 89
all 2101
imp 2102 89
imp 2103 89
imp 2098 2104
imp 2097 2105
imp 2106 89
imp 2093 2107
imp 2108 89
imp 2109 89
imp 2034 2110
imp 2111 89
imp 2112 89
imp 2032 2113
imp 2114 89
imp 2115 89
all 2116
imp 2117 89
imp 2026 2118
imp 2026 89
imp 2120 1853
imp 2121 89
imp 2119 2122
imp 2123 89
+ 1286 1
= 2125 1719
imp 2126 89
all 2127
imp 2128 89
+ 1724 596
= 17 2130
imp 2131 89
all 2132
imp 2133 89
imp 2134 89
imp 2129 2135
imp 2136 89
imp 2137 89
imp 1716 2138
imp 2139 89
imp 2140 89
imp 252 2141
imp 2142 89
imp 2143 89
all 2144
imp 2145 89
imp 2146 89
all 2147
imp 2148 89
imp 2031 1223
imp 1855 1223
imp 1157 2055
all 2152
all 2153
imp 2154 1357
imp 2155 89
imp 2156 89
imp 252 2157
imp 2158 89
imp 2159 89
all 2160
imp 2161 89
imp 2162 89
all 2163
imp 2164 89
imp 2165 1910
imp 2166 89
imp 2167 89
all 2168
imp 2169 89
imp 1920 2104
imp 2097 2171
imp 2172 89
imp 2170 2173
imp 2174 89
imp 2175 89
imp 2151 2176
imp 2177 89
imp 2178 89
imp 2150 2179
imp 2180 89
imp 2181 89
all 2182
imp 2183 89
imp 2026 2184
imp 2120 1405
imp 2186 89
imp 2185 2187
imp 2188 89
imp 760 1599
all 2190
all 2191
imp 2192 854
imp 2193 89
imp 2194 89
imp 252 2195
imp 2196 89
imp 2197 89
all 2198
imp 2199 89
imp 2200 89
all 2201
imp 2202 89
imp 2203 1277
imp 2189 2204
imp 2149 2205
imp 2124 2206
all 2207
= 59 800
imp 2209 89
all 2210
imp 2211 89
= 1 767
imp 1509 2213
imp 2212 2214
all 2215
imp 2216 89
imp 2097 2217
imp 2218 89
+ 800 1
= 2220 51
imp 2221 89
all 2222
imp 2223 89
imp 2224 1708
= 1239 0
imp 2226 1708
= 174 2039
imp 2228 89
all 2229
imp 2230 89
v n14
* 5 2232
s 2233
+ 2234 1
= 2235 278
imp 2236 89
all 2237
imp 2238 89
+ 283 2233
= 132 2240
imp 2241 89
all 2242
imp 2243 89
imp 2244 89
imp 2239 2245
imp 2246 89
imp 271 2247
imp 2231 2248
all 2249
all 2250
s 1583
* 2252 5
s 2253
= 742 2254
imp 2255 89
all 2256
imp 2257 89
* 1 2254
+ 2259 117
= 17 2260
imp 2261 89
all 2262
imp 2263 89
imp 2264 89
imp 2258 2265
imp 2266 89
imp 2267 89
imp 2251 2268
imp 2269 89
imp 2270 89
imp 252 2271
imp 2272 89
imp 2273 89
all 2274
imp 2275 89
imp 2276 89
all 2277
imp 2278 89
= 64 1583
imp 2280 89
imp 2279 2281
imp 2282 89
imp 2283 89
all 2284
imp 2285 89
= 237 800
imp 2287 89
all 2288
imp 2289 89
imp 2226 89
* 800 1
= 2292 5
imp 2293 89
all 2294
imp 2295 89
imp 2296 89
imp 2291 2297
imp 2290 2298
imp 2299 89
imp 2286 2300
imp 2301 89
imp 2302 89
imp 2227 2303
imp 2304 89
imp 2305 89
imp 2225 2306
imp 2307 89
imp 2308 89
all 2309
imp 2310 89
imp 2219 2311
imp 2219 89
imp 2313 1797
imp 2314 89
imp 2312 2315
imp 2316 89
= 1772 1883
imp 2318 89
all 2319
imp 2320 89
+ 1888 272
= 17 2322
imp 2323 89
all 2324
imp 2325 89
imp 2326 89
imp 2321 2327
imp 2328 89
imp 2329 89
imp 1880 2330
imp 2331 89
imp 2332 89
imp 252 2333
imp 2334 89
imp 2335 89
all 2336
imp 2337 89
imp 2338 89
all 2339
imp 2340 89
imp 2224 1223
imp 2033 1223
imp 1157 2248
all 2344
all 2345
imp 2346 1357
imp 2347 89
imp 2348 89
imp 252 2349
imp 2350 89
imp 2351 89
all 2352
imp 2353 89
imp 2354 89
all 2355
imp 2356 89
imp 2357 2088
imp 2358 89
imp 2359 89
all 2360
imp 2361 89
imp 2098 2297
imp 2290 2363
imp 2364 89
imp 2362 2365
imp 2366 89
imp 2367 89
imp 2343 2368
imp 2369 89
imp 2370 89
imp 2342 2371
imp 2372 89
imp 2373 89
all 2374
imp 2375 89
imp 2219 2376
imp 2313 1405
imp 2378 89
imp 2377 2379
imp 2380 89
imp 760 1877
all 2382
all 2383
imp 2384 854
imp 2385 89
imp 2386 89
imp 252 2387
imp 2388 89
imp 2389 89
all 2390
imp 2391 89
imp 2392 89
all 2393
imp 2394 89
imp 2395 1217
imp 2381 2396
imp 2341 2397
imp 2317 2398
all 2399
all 2400
= 59 1239
imp 2402 89
all 2403
imp 2404 89
= 1 800
imp 1509 2406
imp 2405 2407
all 2408
imp 2409 89
imp 2290 2410
imp 2411 89
+ 1239 1
= 2413 51
imp 2414 89
all 2415
imp 2416 89
imp 2417 1518
= 1583 0
imp 2419 1518
v n15
* 5 2421
s 2422
+ 2423 1
= 2424 278
imp 2425 89
all 2426
imp 2427 89
+ 283 2422
= 132 2429
imp 2430 89
all 2431
imp 2432 89
imp 2433 89
imp 2428 2434
imp 2435 89
imp 271 2436
imp 1713 2437
all 2438
all 2439
imp 2440 1733
imp 2441 89
imp 2442 89
imp 252 2443
imp 2444 89
imp 2445 89
all 2446
imp 2447 89
imp 2448 89
all 2449
imp 2450 89
= 64 1861
imp 2452 89
imp 2451 2453
imp 2454 89
imp 2455 89
all 2456
imp 2457 89
= 237 1239
imp 2459 89
all 2460
imp 2461 89
imp 2419 89
* 1239 1
= 2464 5
imp 2465 89
all 2466
imp 2467 89
imp 2468 89
imp 2463 2469
imp 2462 2470
imp 2471 89
imp 2458 2472
imp 2473 89
imp 2474 89
imp 2420 2475
imp 2476 89
imp 2477 89
imp 2418 2478
imp 2479 89
imp 2480 89
all 2481
imp 2482 89
imp 2412 2483
imp 2412 89
imp 2485 1340
imp 2486 89
imp 2484 2487
imp 2488 89
imp 2154 1785
imp 2490 89
imp 2491 89
imp 252 2492
imp 2493 89
imp 2494 89
all 2495
imp 2496 89
imp 2497 89
all 2498
imp 2499 89
imp 2417 1223
imp 2226 1223
imp 1157 2437
all 2503
all 2504
imp 2505 1357
imp 2506 89
imp 2507 89
imp 252 2508
imp 2509 89
imp 2510 89
all 2511
imp 2512 89
imp 2513 89
all 2514
imp 2515 89
imp 2516 2281
imp 2517 89
imp 2518 89
all 2519
imp 2520 89
imp 2291 2469
imp 2462 2522
imp 2523 89
imp 2521 2524
imp 2525 89
imp 2526 89
imp 2502 2527
imp 2528 89
imp 2529 89
imp 2501 2530
imp 2531 89
imp 2532 89
all 2533
imp 2534 89
imp 2412 2535
imp 2485 1405
imp 2537 89
imp 2536 2538
imp 2539 89
imp 760 2055
all 2541
all 2542
imp 2543 854
imp 2544 89
imp 2545 89
imp 252 2546
imp 2547 89
imp 2548 89
all 2549
imp 2550 89
imp 2551 89
all 2552
imp 2553 89
imp 2554 1217
imp 2540 2555
imp 2500 2556
imp 2489 2557
all 2558
all 2559
all 2560
= 1861 0
imp 2562 1518
= 64 2039
imp 2564 89
imp 1744 2565
imp 2566 89
imp 2567 89
all 2568
imp 2569 89
imp 2562 89
imp 2571 1628
imp 1622 2572
imp 2573 89
imp 2570 2574
imp 2575 89
imp 2576 89
imp 2563 2577
imp 2578 89
imp 2579 89
imp 1707 2580
imp 2581 89
imp 2582 89
all 2583
imp 2584 89
imp 1576 2585
imp 2586 1769
imp 2587 89
imp 2419 1223
imp 1613 2453
imp 2590 89
imp 2591 89
all 2592
imp 2593 89
imp 2463 1628
imp 1622 2595
imp 2596 89
imp 2594 2597
imp 2598 89
imp 2599 89
imp 2589 2600
imp 2601 89
imp 2602 89
imp 1582 2603
imp 2604 89
imp 2605 89
all 2606
imp 2607 89
imp 1576 2608
imp 2609 1646
imp 2610 89
imp 2611 1824
imp 1796 2612
imp 2588 2613
all 2614
all 2615
all 2616
all 2617
= 1921 589
imp 2619 89
all 2620
imp 2621 89
imp 1853 89
= 2039 0
imp 2624 1518
= 64 2232
imp 2626 89
imp 1744 2627
imp 2628 89
imp 2629 89
all 2630
imp 2631 89
imp 2624 89
imp 2633 1628
imp 1622 2634
imp 2635 89
imp 2632 2636
imp 2637 89
imp 2638 89
imp 2625 2639
imp 2640 89
imp 2641 89
imp 1707 2642
imp 2643 89
imp 2644 89
all 2645
imp 2646 89
imp 1576 2647
imp 2648 1769
imp 2649 89
imp 2650 1826
all 2651
all 2652
all 2653
all 2654
all 2655
imp 2103 2656
imp 197 2657
hyp
spec 1835 589 2659
spec 2658 272 2660
mp 2623 2661 2659
mp 2622 2662 2659
spec 2618 132 2663
spec 2561 117 2664
spec 2401 17 2665
spec 2208 5 2666
spec 2015 1 2667
mp 1771 2668 2659
mp 1796 2669 2659
mp 1823 2670 2659
mp 1106 2671 2659
intro 2672
intro 2673
intro 2674
intro 2675
gen 2676
gen 2677
gen 2678
gen 2679
intro 2680
intro 2681
gen 2682
gen 2683
gen 2684
intro 2685
= 1334 117
imp 2687 89
all 2688
imp 2689 89
imp 1971 2012
imp 2690 2691
= 1577 132
imp 2693 89
all 2694
imp 2695 89
= 639 1719
imp 2697 89
all 2698
imp 2699 89
+ 1724 132
= 17 2701
imp 2702 89
all 2703
imp 2704 89
imp 2705 89
imp 2700 2706
imp 2707 89
imp 2708 89
imp 1716 2709
imp 2710 89
imp 2711 89
imp 252 2712
imp 2713 89
imp 2714 89
all 2715
imp 2716 89
imp 2717 89
all 2718
imp 2719 89
imp 1613 1205
imp 2720 2721
imp 2696 2722
all 2723
= 1848 117
imp 2725 89
all 2726
imp 2727 89
= 639 1883
imp 2729 89
all 2730
imp 2731 89
+ 1888 132
= 17 2733
imp 2734 89
all 2735
imp 2736 89
imp 2737 89
imp 2732 2738
imp 2739 89
imp 2740 89
imp 1880 2741
imp 2742 89
imp 2743 89
imp 252 2744
imp 2745 89
imp 2746 89
all 2747
imp 2748 89
imp 2749 89
all 2750
imp 2751 89
imp 988 1877
all 2753
all 2754
imp 2755 1023
imp 2756 89
imp 2757 89
imp 252 2758
imp 2759 89
imp 2760 89
all 2761
imp 2762 89
imp 2763 89
all 2764
imp 2765 89
imp 2766 1205
imp 2752 2767
imp 2728 2768
all 2769
all 2770
imp 2154 1176
imp 2772 89
imp 2773 89
imp 252 2774
imp 2775 89
imp 2776 89
all 2777
imp 2778 89
imp 2779 89
all 2780
imp 2781 89
imp 988 2055
all 2783
all 2784
imp 2785 1023
imp 2786 89
imp 2787 89
imp 252 2788
imp 2789 89
imp 2790 89
all 2791
imp 2792 89
imp 2793 89
all 2794
imp 2795 89
imp 2796 1205
imp 2782 2797
imp 137 2798
all 2799
all 2800
all 2801
spec 1212 132 2659
spec 2802 117 2803
spec 2771 5 2804
spec 2724 17 2805
spec 2692 1 2806
imp 1852 1405
imp 1708 1405
imp 2766 1746
imp 2810 89
imp 2811 89
all 2812
imp 2813 89
imp 2814 1995
imp 2815 89
imp 2816 89
imp 2809 2817
imp 2818 89
imp 2819 89
imp 2808 2820
imp 2821 89
imp 2822 89
all 2823
imp 2824 89
imp 1847 2825
imp 1942 196
imp 2827 89
imp 2826 2828
imp 2829 89
= 1334 5
imp 2831 89
all 2832
imp 2833 89
imp 2830 2834
imp 1946 2835
imp 2165 2088
imp 2837 89
imp 2838 89
all 2839
imp 2840 89
imp 2841 2107
imp 2842 89
imp 2843 89
imp 2343 2844
imp 2845 89
imp 2846 89
imp 2150 2847
imp 2848 89
imp 2849 89
all 2850
imp 2851 89
imp 2026 2852
imp 2853 2187
imp 2854 89
imp 2031 1405
imp 1855 1405
imp 2796 1910
imp 2858 89
imp 2859 89
all 2860
imp 2861 89
imp 2862 2173
imp 2863 89
imp 2864 89
imp 2857 2865
imp 2866 89
imp 2867 89
imp 2856 2868
imp 2869 89
imp 2870 89
all 2871
imp 2872 89
imp 2026 2873
imp 2120 196
imp 2875 89
imp 2874 2876
imp 2877 89
imp 2878 113
imp 2855 2879
all 2880
imp 2357 2281
imp 2882 89
imp 2883 89
all 2884
imp 2885 89
imp 2886 2300
imp 2887 89
imp 2888 89
imp 2502 2889
imp 2890 89
imp 2891 89
imp 2342 2892
imp 2893 89
imp 2894 89
all 2895
imp 2896 89
imp 2219 2897
imp 2898 2379
imp 2899 89
imp 2224 1405
imp 988 2248
all 2902
all 2903
imp 2904 1023
imp 2905 89
imp 2906 89
imp 252 2907
imp 2908 89
imp 2909 89
all 2910
imp 2911 89
imp 2912 89
all 2913
imp 2914 89
imp 2915 1666
imp 2916 89
imp 2917 89
all 2918
imp 2919 89
imp 1377 2297
imp 2290 2921
imp 2922 89
imp 2920 2923
imp 2924 89
imp 2925 89
imp 1650 2926
imp 2927 89
imp 2928 89
imp 2901 2929
imp 2930 89
imp 2931 89
all 2932
imp 2933 89
imp 2219 2934
imp 2313 196
imp 2936 89
imp 2935 2937
imp 2938 89
imp 2939 113
imp 2900 2940
all 2941
all 2942
imp 197 2943
imp 1752 2944
imp 2103 2945
imp 2516 1532
imp 2947 89
imp 2948 89
all 2949
imp 2950 89
imp 1538 2469
imp 2462 2952
imp 2953 89
imp 2951 2954
imp 2955 89
imp 2956 89
imp 1519 2957
imp 2958 89
imp 2959 89
imp 2501 2960
imp 2961 89
imp 2962 89
all 2963
imp 2964 89
imp 2412 2965
imp 2966 2538
imp 2967 89
imp 2417 1405
imp 988 2437
all 2970
all 2971
imp 2972 1023
imp 2973 89
imp 2974 89
imp 252 2975
imp 2976 89
imp 2977 89
all 2978
imp 2979 89
imp 2980 89
all 2981
imp 2982 89
imp 2983 1666
imp 2984 89
imp 2985 89
all 2986
imp 2987 89
imp 1377 2469
imp 2462 2989
imp 2990 89
imp 2988 2991
imp 2992 89
imp 2993 89
imp 1650 2994
imp 2995 89
imp 2996 89
imp 2969 2997
imp 2998 89
imp 2999 89
all 3000
imp 3001 89
imp 2412 3002
imp 2485 196
imp 3004 89
imp 3003 3005
imp 3006 89
imp 3007 113
imp 2968 3008
all 3009
all 3010
imp 197 3011
imp 1565 3012
imp 1205 3013
all 3014
spec 1699 132 2659
spec 3015 589 3016
spec 2946 272 3017
mp 2622 3018 2659
= 48 589
imp 3020 89
all 3021
imp 3022 89
spec 1705 272 2659
subst 1840 589 0 2659 2659
mp 3023 3024 3025
mp 1853 2659 3026
intro 3027
mp 1806 3019 3028
mp 2623 3029 2659
spec 2881 117 3030
spec 2836 5 3031
mp 1771 3032 2659
mp 1823 3033 2659
mp 1319 2807 3034
mp 1796 3035 2659
mp 1106 3036 2659
intro 3037
intro 3038
intro 3039
intro 3040
gen 3041
gen 3042
gen 3043
gen 3044
gen 3045
intro 3046
intro 3047
gen 3048
gen 3049
mp 1836 2686 3050
intro 3051
= 17 1
spec 49 1 2659
* 0 5
= 1 3055
refl 48
law 3057
subst 3056 48 5 2659 3058
subst 3053 48 0 3054 3059
mp 1405 2659 3060
intro 3061
gen 3062
mp 1703 2659 3063
intro 3064
dne 3065
intro 3066
gen 3067
mp 1706 3052 3068
intro 3069
imp 3053 126
spec 115 5 2659
spec 3071 1 3072
= 1 5
mp 1687 2659 2659
intro 3075
intro 3076
mp 1689 2659 3077
intro 3078
dne 3079
mp 1644 3080 2659
refl 1
law 3082
subst 3074 1 0 3081 3083
mp 1645 2659 2659
intro 3085
intro 3086
mp 1647 2659 3087
intro 3088
dne 3089
mp 1644 3090 2659
subst 3053 0 1 3084 3091
mp 109 3073 3092
mp 113 2659 3093
intro 3094
imp 1518 1405
imp 2766 1532
imp 3097 89
imp 3098 89
all 3099
imp 3100 89
imp 1538 1926
imp 1919 3102
imp 3103 89
imp 3101 3104
imp 3105 89
imp 3106 89
imp 3096 3107
imp 3108 89
imp 3109 89
imp 2808 3110
imp 3111 89
imp 3112 89
all 3113
imp 3114 89
imp 3115 126
imp 1269 574
all 3117
all 3116
imp 3118 3119
imp 3119 3118
imp 3121 89
imp 3120 3122
imp 1613 361
all 3124
imp 2796 1408
imp 3126 89
imp 3127 89
all 3128
imp 3129 89
imp 1224 2104
imp 2097 3131
imp 3132 89
imp 3130 3133
imp 3134 89
imp 3135 89
imp 1407 3136
imp 3137 89
imp 3138 89
imp 2856 3139
imp 3140 89
imp 3141 89
all 3142
imp 3143 89
imp 3144 712
all 3145
imp 3125 3146
imp 3146 3125
imp 3148 89
imp 3147 3149
imp 3150 89
imp 197 3151
imp 1622 3152
imp 2766 361
all 3154
imp 2915 1408
imp 3156 89
imp 3157 89
all 3158
imp 3159 89
imp 1224 2297
imp 2290 3161
imp 3162 89
imp 3160 3163
imp 3164 89
imp 3165 89
imp 1407 3166
imp 3167 89
imp 3168 89
imp 2901 3169
imp 3170 89
imp 3171 89
all 3172
imp 3173 89
imp 3174 126
all 3175
imp 3155 3176
imp 3176 3155
imp 3178 89
imp 3177 3179
imp 3180 89
imp 197 3181
imp 1919 3182
all 3183
spec 1507 132 2659
spec 3184 5 3185
spec 3153 17 3186
mp 1238 2659 2659
intro 3188
intro 3189
mp 1575 2659 3190
intro 3191
dne 3192
mp 1238 3187 3193
mp 1224 3194 2659
mp 3120 2659 2659
intro 3196
intro 3197
mp 3123 3195 3198
intro 3199
dne 3200
= 1273 132
imp 3202 89
all 3203
imp 3204 89
= 70 589
imp 3206 89
all 3207
imp 3208 89
imp 1627 1205
imp 3209 3210
spec 1221 1 2659
spec 1220 132 3212
spec 3211 117 3213
imp 1853 1340
= 64 589
imp 3216 89
imp 1987 3217
imp 3218 89
imp 3219 89
all 3220
imp 3221 89
imp 2623 1926
imp 1919 3223
imp 3224 89
imp 3222 3225
imp 3226 89
imp 3227 89
imp 3215 3228
imp 3229 89
imp 3230 89
imp 1972 3231
imp 3232 89
imp 3233 89
all 3234
imp 3235 89
imp 1847 3236
imp 3237 2009
imp 3238 89
imp 2031 1518
imp 1797 1518
imp 1713 2055
all 3242
all 3243
imp 3244 1733
imp 3245 89
imp 3246 89
imp 252 3247
imp 3248 89
imp 3249 89
all 3250
imp 3251 89
imp 3252 89
all 3253
imp 3254 89
imp 3255 1800
imp 3256 89
imp 3257 89
all 3258
imp 3259 89
imp 1806 2104
imp 2097 3261
imp 3262 89
imp 3260 3263
imp 3264 89
imp 3265 89
imp 3241 3266
imp 3267 89
imp 3268 89
imp 3240 3269
imp 3270 89
imp 3271 89
all 3272
imp 3273 89
imp 2026 3274
imp 2120 1340
imp 3276 89
imp 3275 3277
imp 3278 89
imp 1613 1569
imp 3279 3280
imp 1708 1223
imp 2357 1746
imp 3283 89
imp 3284 89
all 3285
imp 3286 89
imp 1752 2297
imp 2290 3288
imp 3289 89
imp 3287 3290
imp 3291 89
imp 3292 89
imp 3282 3293
imp 3294 89
imp 3295 89
imp 2342 3296
imp 3297 89
imp 3298 89
all 3299
imp 3300 89
imp 2219 3301
imp 3302 2379
imp 3303 89
imp 2395 1840
imp 3304 3305
all 3306
imp 1530 1910
imp 3308 89
imp 3309 89
all 3310
imp 3311 89
imp 1920 1423
imp 1417 3313
imp 3314 89
imp 3312 3315
imp 3316 89
imp 3317 89
imp 2151 3318
imp 3319 89
imp 3320 89
imp 1517 3321
imp 3322 89
imp 3323 89
all 3324
imp 3325 89
imp 1516 3326
imp 3327 1556
imp 3328 89
imp 865 2019
imp 3329 3330
all 3331
all 3332
spec 1563 132 2659
spec 3333 272 3334
spec 3307 17 3335
spec 3281 1 3336
mp 3239 3337 2659
mp 1269 3338 2659
mp 445 3214 3339
mp 3205 3340 2659
intro 3341
gen 3342
mp 3118 3201 3343
spec 3116 1 3344
mp 1686 2659 2659
intro 3346
intro 3347
mp 1689 2659 3348
intro 3349
dne 3350
mp 1576 3351 2659
mp 1685 3345 3352
mp 113 2659 3353
intro 3354
mp 1644 3095 3355
intro 3356
dne 3357
intro 3358
intro 3359
gen 3360
gen 3361
intro 3362
intro 3363
intro 3364
gen 3365
gen 3366
gen 3367
mp 1700 3070 3368
intro 3369
imp 256 850
all 3371
all 3372
imp 3373 945
imp 3374 89
imp 3375 89
imp 252 3376
imp 3377 89
imp 3378 89
all 3379
imp 3380 89
imp 3381 89
all 3382
imp 3383 89
imp 256 1004
all 3385
all 3386
imp 3387 945
imp 3388 89
imp 3389 89
imp 252 3390
imp 3391 89
imp 3392 89
all 3393
imp 3394 89
imp 3395 89
all 3396
imp 3397 89
imp 3398 957
spec 959 17 2659
spec 3399 1 3400
imp 588 1004
all 3402
all 3403
* 376 5
s 3405
= 639 3406
imp 3407 89
all 3408
imp 3409 89
* 1 3406
+ 3411 132
= 17 3412
imp 3413 89
all 3414
imp 3415 89
imp 3416 89
imp 3410 3417
imp 3418 89
imp 3419 89
imp 3404 3420
imp 3421 89
imp 3422 89
imp 252 3423
imp 3424 89
imp 3425 89
all 3426
imp 3427 89
imp 3428 89
all 3429
imp 3430 89
mp 1555 2659 2659
intro 3432
intro 3433
mp 1557 2659 3434
intro 3435
dne 3436
mp 1554 3437 2659
subst 3431 5 0 3438 2659
mp 3384 3401 3439
subst 3074 1 51 3440 3083
spec 92 117 2659
subst 445 51 1 3441 3442
mp 574 2659 3443
intro 3444
mp 1553 2659 2659
intro 3446
intro 3447
mp 1557 2659 3448
intro 3449
dne 3450
mp 1516 3451 2659
= 70 272
imp 3453 89
all 3454
imp 3455 89
spec 3454 1 2659
imp 1338 1340
= 1369 589
imp 3459 89
imp 1313 3460
imp 3461 89
imp 3462 89
all 3463
imp 3464 89
imp 2623 1382
imp 1238 3466
imp 3467 89
imp 3465 3468
imp 3469 89
imp 3470 89
imp 3215 3471
imp 3472 89
imp 3473 89
imp 3458 3474
imp 3475 89
imp 1530 1531
imp 3476 3477
= 1369 596
imp 3479 89
imp 1744 3480
imp 3481 89
imp 3482 89
all 3483
imp 3484 89
= 1623 17
imp 3486 89
all 3487
imp 3488 89
imp 3489 89
imp 1806 3490
imp 1622 3491
imp 3492 89
imp 3485 3493
imp 3494 89
imp 3495 89
imp 3241 3496
imp 3497 89
imp 3498 89
imp 1707 3499
imp 3500 89
imp 1313 3216
imp 3501 3502
all 3503
imp 1852 1223
imp 1157 1877
all 3506
all 3507
imp 3508 1357
imp 3509 89
imp 3510 89
imp 252 3511
imp 3512 89
imp 3513 89
all 3514
imp 3515 89
imp 3516 89
all 3517
imp 3518 89
= 1369 767
imp 3520 89
imp 3519 3521
imp 3522 89
imp 3523 89
all 3524
imp 3525 89
= 1921 17
imp 3527 89
all 3528
imp 3529 89
imp 3530 89
imp 1752 3531
imp 1919 3532
imp 3533 89
imp 3526 3534
imp 3535 89
imp 3536 89
imp 3282 3537
imp 3538 89
imp 3539 89
imp 3505 3540
imp 3541 89
imp 1664 1799
imp 3542 3543
all 3544
all 3545
imp 2165 1371
imp 3547 89
imp 3548 89
all 3549
imp 3550 89
= 2099 17
imp 3552 89
all 3553
imp 3554 89
imp 3555 89
imp 1377 3556
imp 2097 3557
imp 3558 89
imp 3551 3559
imp 3560 89
imp 3561 89
imp 1341 3562
imp 3563 89
imp 3564 89
imp 2150 3565
imp 3566 89
imp 2766 1270
imp 3567 3568
all 3569
all 3570
all 3571
spec 1399 117 2659
spec 3572 132 3573
spec 3546 17 3574
spec 3504 1 3575
spec 3478 5 3576
mp 1549 3577 2659
mp 1070 3578 2659
mp 571 3457 3579
intro 3580
mp 3456 2659 3581
intro 3582
gen 3583
mp 1551 3452 3584
intro 3585
dne 3586
mp 574 2659 3587
intro 3588
mp 1554 3445 3589
intro 3590
dne 3591
intro 3592
intro 3593
gen 3594
gen 3595
gen 3596
gen 3597
mp 1564 3370 3598
intro 3599
imp 1613 1665
all 3601
imp 1744 445
all 3603
imp 3604 2690
imp 2690 3604
imp 3606 89
imp 3605 3607
imp 3608 89
imp 1628 3609
imp 3602 3610
imp 1377 3611
imp 1622 3612
imp 2766 1531
all 3614
imp 1908 1569
all 3616
= 1577 17
imp 3618 89
all 3619
imp 3620 89
imp 3617 3621
imp 3621 3617
imp 3623 89
imp 3622 3624
imp 3625 89
imp 1926 3626
imp 3615 3627
imp 1538 3628
imp 1919 3629
all 3630
imp 2796 1270
all 3632
imp 2086 574
all 3634
= 1848 17
imp 3636 89
all 3637
imp 3638 89
imp 3635 3639
imp 3639 3635
imp 3641 89
imp 3640 3642
imp 3643 89
imp 2104 3644
imp 3633 3645
imp 1224 3646
imp 2097 3647
all 3648
all 3649
imp 2915 1270
all 3651
imp 1282 2248
all 3653
all 3654
imp 3655 1302
imp 3656 89
imp 3657 89
imp 252 3658
imp 3659 89
imp 3660 89
all 3661
imp 3662 89
imp 3663 89
all 3664
imp 3665 89
imp 3666 574
all 3667
imp 3668 1319
imp 1319 3668
imp 3670 89
imp 3669 3671
imp 3672 89
imp 2297 3673
imp 3652 3674
imp 1224 3675
imp 2290 3676
all 3677
all 3678
all 3679
spec 1332 132 2659
spec 3680 117 3681
spec 3650 17 3682
spec 3631 5 3683
spec 3613 1 3684
mp 1238 3685 2659
mp 1224 3686 2659
imp 1613 1666
imp 3688 89
imp 3689 89
all 3690
imp 3691 89
imp 3692 1674
imp 3693 89
imp 3694 89
imp 1341 3695
imp 3696 89
imp 3697 89
imp 1582 3698
imp 3699 89
imp 3700 3602
imp 3112 3615
all 3702
imp 3141 3633
all 3704
all 3705
spec 1439 132 2659
spec 3706 17 3707
spec 3703 5 3708
spec 3701 1 3709
mp 1493 3710 2659
mp 1272 3687 3711
imp 3700 1673
imp 3112 3103
all 3714
imp 3141 3132
all 3716
all 3717
spec 1444 132 2659
spec 3718 17 3719
spec 3715 5 3720
spec 3713 1 3721
mp 1493 3722 2659
mp 1238 3723 2659
mp 1224 3724 2659
mp 1278 3712 3725
mp 1320 2659 2659
intro 3727
intro 3728
mp 1323 3726 3729
intro 3730
dne 3731
mp 1315 3732 2659
mp 1319 2659 3733
intro 3734
gen 3735
mp 1495 2659 3736
intro 3737
dne 3738
intro 3739
gen 3740
intro 3741
mp 1499 2659 3742
imp 1496 89
all 3744
imp 1664 1408
imp 3746 89
imp 3747 89
all 3748
imp 3749 89
imp 1224 1628
imp 1622 3751
imp 3752 89
imp 3750 3753
imp 3754 89
imp 3755 89
imp 1407 3756
imp 3757 89
imp 3758 89
imp 1649 3759
imp 3760 89
imp 3761 89
all 3762
imp 3763 89
imp 3764 89
all 3765
imp 3766 89
spec 1469 17 2659
spec 3767 1 3768
imp 1530 493
all 3770
mp 1321 2659 2659
intro 3772
intro 3773
mp 1323 3726 3774
intro 3775
dne 3776
imp 3700 89
all 3778
imp 3779 89
imp 3115 2834
spec 3781 5 2659
spec 3778 1 2659
mp 1493 3783 2659
intro 3784
mp 3780 3782 3785
mp 1319 3777 3786
mp 1315 2659 3787
intro 3788
gen 3789
mp 1495 2659 3790
intro 3791
dne 3792
mp 3771 2659 3793
intro 3794
gen 3795
mp 3745 3769 3796
intro 3797
dne 3798
intro 3799
mp 1500 3743 3800
intro 3801
intro 3802
intro 3803
gen 3804
gen 3805
gen 3806
mp 1508 3600 3807
intro 3808
imp 3745 89
imp 456 3810
all 3811
all 3812
= 7 6
imp 3814 89
all 3815
imp 3816 89
= 7 173
imp 3818 89
all 3819
imp 3820 89
imp 3821 3810
imp 456 3767
all 3823
spec 3824 198 2659
spec 3822 1 3825
spec 97 198 2659
mp 3817 3826 3827
gen 3828
intro 3829
all 3822
imp 3812 3831
all 3832
= 7 0
imp 3834 89
all 3835
imp 3836 89
imp 3837 1468
all 3838
ind 3812
spec 186 1 2659
imp 102 191
imp 256 3842
= 742 17
imp 3844 89
all 3845
imp 3846 89
= 742 5
imp 3848 89
all 3849
imp 3850 89
imp 113 3851
imp 3847 3852
all 3853
spec 130 198 2659
spec 3854 0 3855
spec 3843 1 3856
mp 3837 3857 2659
spec 102 1 2659
mp 102 3858 3859
mp 185 3841 3860
intro 3861
dne 3862
intro 3863
gen 3864
mp 3839 3840 3865
= 118 51
imp 3867 89
all 3868
imp 3869 89
imp 3870 89
imp 1217 89
= 0 0
imp 1404 3873
imp 1405 3873
imp 256 1092
all 3876
all 3877
imp 3878 945
imp 3879 89
imp 3880 89
imp 252 3881
imp 3882 89
imp 3883 89
all 3884
imp 3885 89
imp 3886 89
all 3887
imp 3888 89
= 64 17
imp 3890 89
imp 3889 3891
imp 3892 89
imp 3893 89
all 3894
imp 3895 89
imp 1565 1423
imp 1417 3897
imp 3898 89
imp 3896 3899
imp 3900 89
imp 3901 89
imp 3875 3902
imp 3903 89
imp 3904 89
imp 3874 3905
imp 3906 89
imp 3907 89
all 3908
imp 3909 89
spec 3744 0 2659
imp 3870 3873
imp 196 3873
= 64 5
imp 3914 89
imp 3398 3915
imp 3916 89
imp 3917 89
all 3918
imp 3919 89
imp 197 3872
imp 1474 3921
imp 3922 89
imp 3920 3923
imp 3924 89
imp 3925 89
imp 3913 3926
imp 3927 89
imp 3928 89
imp 3912 3929
imp 3930 89
spec 3908 1 2659
refl 0
law 3933
intro 3934
mp 3912 2659 3935
mp 3913 2659 3935
imp 3373 296
imp 3938 89
imp 3939 89
imp 252 3940
imp 3941 89
imp 3942 89
all 3943
imp 3944 89
imp 3945 89
all 3946
imp 3947 89
imp 56 89
imp 3948 3949
imp 3950 89
spec 3918 51 2659
spec 307 17 2659
mp 3948 2659 3953
spec 56 1 2659
mp 56 3954 3955
intro 3956
mp 3951 3952 3957
intro 3958
mp 3920 2659 3959
intro 2659
intro 3961
mp 3922 3960 3962
intro 3963
mp 3925 3937 3964
intro 3965
mp 3928 3936 3966
intro 3967
mp 3931 3932 3968
intro 3969
mp 3910 3911 3970
intro 3971
mp 3810 2659 3972
intro 3973
imp 1685 89
all 3975
imp 3976 89
imp 2766 1408
imp 3978 89
imp 3979 89
all 3980
imp 3981 89
imp 1224 1926
imp 1919 3983
imp 3984 89
imp 3982 3985
imp 3986 89
imp 3987 89
imp 1407 3988
imp 3989 89
imp 3990 89
imp 2808 3991
imp 3992 89
imp 3993 89
all 3994
imp 3995 89
imp 3996 89
all 3997
imp 3998 89
imp 500 3999
spec 4000 1 2659
+ 239 1
= 4002 17
imp 4003 89
all 4004
imp 4005 89
= 7 239
imp 4007 89
all 4008
imp 4009 89
* 51 17
s 4011
= 174 4012
imp 4013 89
all 4014
imp 4015 89
+ 4012 1
= 4017 5
imp 4018 89
all 4019
imp 4020 89
imp 4021 191
imp 4016 4022
s 55
spec 3854 4024 3855
spec 4023 5 4025
= 198 4024
= 6 1
imp 4028 191
spec 115 198 2659
spec 4029 4024 4030
= 1 239
= 239 1
+ 1 51
spec 15 1 2659
spec 14 51 4035
+ 5 51
= 1 4037
= 4037 1
+ 1 0
s 4040
+ 5 0
s 4042
= 4043 198
add0 1
law 4045
refl 4041
law 4047
subst 4044 4040 1 4046 4048
addS 1 0
law 4050
subst 4039 4041 198 4049 4051
refl 4034
law 4053
subst 4038 4034 198 4052 4054
= 239 198
refl 4024
law 4057
subst 4056 55 1 3955 4058
subst 4033 198 4034 4055 4059
subst 4033 4034 309 4036 4060
subst 4032 4024 309 4061 4058
subst 4028 4034 309 4036 4055
subst 4028 309 4024 4062 4063
mp 4027 4031 4064
mp 4010 4026 4065
* 132 5
+ 4067 1
= 4068 17
imp 4069 89
all 4070
imp 4071 89
= 4002 4067
imp 4073 89
all 4074
imp 4075 89
* 272 17
= 4017 4077
imp 4078 89
all 4079
imp 4080 89
+ 4077 1
= 4082 5
imp 4083 89
all 4084
imp 4085 89
imp 4086 4021
imp 4081 4087
* 51 117
s 4089
+ 4090 1
= 4091 17
imp 4092 89
all 4093
imp 4094 89
= 4091 5
imp 4096 89
all 4097
imp 4098 89
imp 113 4099
imp 4095 4100
all 4101
spec 130 4024 2659
spec 4102 331 4103
spec 4088 5 4104
* 272 5
= 4017 4106
imp 4107 89
all 4108
imp 4109 89
imp 113 4110
imp 318 4111
imp 1238 4112
* 589 5
= 4017 4114
imp 4115 89
all 4116
imp 4117 89
imp 113 4118
imp 318 4119
imp 1622 4120
all 4121
= 4017 153
imp 4123 89
all 4124
imp 4125 89
imp 113 4126
imp 318 4127
imp 1474 4128
all 4129
all 4130
spec 1461 51 2659
spec 4131 117 4132
spec 4122 1 4133
spec 4113 1 4134
imp 1404 89
imp 2834 89
= 7 272
imp 4138 89
all 4139
imp 4140 89
imp 4137 4141
spec 636 117 2659
spec 4142 51 4143
mp 4136 4144 2659
mp 1417 4135 4145
= 0 1
imp 4147 89
imp 4148 322
imp 102 4149
spec 215 0 2659
spec 4150 1 4151
mp 102 4152 3859
= 1418 0
subst 3074 1 0 2659 3083
mul0 117
law 4156
subst 4154 0 1 4155 4157
= 1 4067
refl 331
law 4160
subst 4159 331 5 2659 4161
subst 3053 331 0 4158 4162
mp 1405 2659 4163
intro 4164
subst 196 0 1 2659 3934
mp 196 4165 4166
intro 4167
mp 4148 4153 4168
mp 322 4146 4169
spec 97 1 2659
mp 97 4170 4171
mp 4076 4105 4172
= 4067 1
imp 4174 4086
spec 115 331 2659
spec 4175 5 4176
mp 1214 4177 2659
mp 4072 4173 4178
mp 4006 4066 4179
mp 456 4001 4180
imp 3115 89
all 4182
imp 4183 89
imp 1853 1405
imp 2796 3217
imp 4186 89
imp 4187 89
all 4188
imp 4189 89
imp 2623 2104
imp 2097 4191
imp 4192 89
imp 4190 4193
imp 4194 89
imp 4195 89
imp 4185 4196
imp 4197 89
imp 4198 89
imp 2856 4199
imp 4200 89
imp 4201 89
all 4202
imp 4203 89
imp 4204 89
all 4205
imp 4206 89
imp 1797 1405
imp 2915 1800
imp 4209 89
imp 4210 89
all 4211
imp 4212 89
imp 1806 2297
imp 2290 4214
imp 4215 89
imp 4213 4216
imp 4217 89
imp 4218 89
imp 4208 4219
imp 4220 89
imp 4221 89
imp 2901 4222
imp 4223 89
imp 4224 89
all 4225
imp 4226 89
imp 4227 89
all 4228
imp 4229 89
= 376 0
imp 2031 4231
imp 1853 4231
= 174 1881
imp 4234 89
all 4235
imp 4236 89
imp 4237 2055
all 4238
all 4239
s 1286
* 4241 5
s 4242
= 742 4243
imp 4244 89
all 4245
imp 4246 89
* 1 4243
+ 4248 117
= 17 4249
imp 4250 89
all 4251
imp 4252 89
imp 4253 89
imp 4247 4254
imp 4255 89
imp 4256 89
imp 4240 4257
imp 4258 89
imp 4259 89
imp 252 4260
imp 4261 89
imp 4262 89
all 4263
imp 4264 89
imp 4265 89
all 4266
imp 4267 89
imp 4268 3217
imp 4269 89
imp 4270 89
all 4271
imp 4272 89
imp 4273 4193
imp 4274 89
imp 4275 89
imp 4233 4276
imp 4277 89
imp 4278 89
imp 4232 4279
imp 4280 89
imp 4281 89
all 4282
imp 4283 89
spec 4228 173 2659
= 173 0
imp 1852 4286
imp 1518 4286
= 174 1717
imp 4289 89
all 4290
imp 4291 89
imp 4292 1877
all 4293
all 4294
s 866
* 4296 5
s 4297
= 742 4298
imp 4299 89
all 4300
imp 4301 89
* 1 4298
+ 4303 117
= 17 4304
imp 4305 89
all 4306
imp 4307 89
imp 4308 89
imp 4302 4309
imp 4310 89
imp 4311 89
imp 4295 4312
imp 4313 89
imp 4314 89
imp 252 4315
imp 4316 89
imp 4317 89
all 4318
imp 4319 89
imp 4320 89
all 4321
imp 4322 89
= 1369 272
imp 4324 89
imp 4323 4325
imp 4326 89
imp 4327 89
all 4328
imp 4329 89
imp 1538 3531
imp 1919 4331
imp 4332 89
imp 4330 4333
imp 4334 89
imp 4335 89
imp 4288 4336
imp 4337 89
imp 4338 89
imp 4287 4339
imp 4340 89
spec 4282 5 2659
mp 1852 2659 2659
intro 4343
dne 4344
intro 4345
mp 4287 2659 4346
mp 1518 2659 2659
intro 4348
dne 4349
intro 4350
mp 4288 2659 4351
= 174 1286
imp 4353 89
all 4354
imp 4355 89
imp 4356 1599
all 4357
all 4358
* 117 800
s 4360
+ 4361 1
s 640
* 4363 5
s 4364
= 4362 4365
imp 4366 89
all 4367
imp 4368 89
* 1 4365
+ 4370 4360
= 17 4371
imp 4372 89
all 4373
imp 4374 89
imp 4375 89
imp 4369 4376
imp 4377 89
imp 4378 89
imp 4359 4379
imp 4380 89
imp 4381 89
imp 252 4382
imp 4383 89
imp 4384 89
all 4385
imp 4386 89
imp 4387 89
all 4388
imp 4389 89
* 1 589
* 4391 5
= 4392 132
imp 4393 89
imp 4390 4394
imp 4395 89
spec 4328 4391 2659
* 117 1239
s 4398
+ 4399 1
= 4400 4298
imp 4401 89
all 4402
imp 4403 89
+ 4303 4398
= 17 4405
imp 4406 89
all 4407
imp 4408 89
imp 4409 89
imp 4404 4410
imp 4411 89
imp 4412 89
imp 4295 4413
imp 4414 89
imp 4415 89
imp 252 4416
imp 4417 89
imp 4418 89
all 4419
imp 4420 89
imp 4421 89
all 4422
imp 4423 89
imp 3519 4424
imp 870 2055
all 4426
all 4427
* 117 1583
s 4429
+ 4430 1
= 4431 879
imp 4432 89
all 4433
imp 4434 89
+ 884 4429
= 17 4436
imp 4437 89
all 4438
imp 4439 89
imp 4440 89
imp 4435 4441
imp 4442 89
imp 4443 89
imp 4428 4444
imp 4445 89
imp 4446 89
imp 252 4447
imp 4448 89
imp 4449 89
all 4450
imp 4451 89
imp 4452 89
all 4453
imp 4454 89
imp 2554 4455
all 4456
spec 907 589 2659
spec 4457 17 4458
spec 4425 1 4459
mp 1664 4460 2659
mp 4390 2659 4461
* 835 17
= 4463 1
* 589 64
* 5 17
* 596 4466
= 4467 1
* 589 117
= 4467 1921
refl 4465
law 4471
subst 4470 64 117 2659 4472
subst 4468 4469 132 2659 4473
* 1 914
= 1 4467
* 1 4114
* 596 17
* 5 4478
= 4479 59
* 1 596
= 1921 4481
spec 66 589 2659
spec 4482 5 4483
refl 4477
law 4485
subst 4480 4114 914 4484 4486
* 835 1
* 5 1921
= 4488 4489
spec 86 1 2659
spec 85 589 4491
spec 4490 5 4492
* 1623 5
* 596 5
* 4495 17
= 4496 1369
spec 4482 1 4483
refl 4494
law 4499
subst 4497 1623 4391 4498 4500
= 1 4496
* 4495 1
* 596 59
= 4503 4504
* 767 5
* 4506 1
* 767 59
= 4507 4508
all 4509
spec 86 589 2659
spec 4510 1 4511
spec 4505 5 4512
subst 4502 4494 4465 4513 4500
subst 4468 4494 4392 4501 4514
subst 4468 4392 4477 4493 4515
subst 4468 4477 4475 4487 4516
subst 4476 4465 4475 4517 4472
subst 4464 4477 4475 4487 4493
subst 4464 4475 4465 4518 4519
subst 4464 4465 132 4474 4520
mp 4393 4462 4521
intro 4522
mp 4396 4397 4523
intro 4524
mp 4330 2659 4525
mp 1919 2659 2659
= 272 1
= 1921 0
= 1 132
refl 117
law 4531
subst 4530 117 0 2659 4532
mul0 589
law 4534
subst 4529 0 117 4533 4535
* 596 132
= 1 4537
refl 4469
law 4539
subst 4538 4469 132 2659 4540
subst 4528 4469 0 4536 4541
mp 1518 2659 4542
intro 4543
mp 1377 4527 4544
intro 4545
intro 4546
mp 4332 4526 4547
intro 4548
mp 4335 4352 4549
intro 4550
mp 4338 4347 4551
intro 4552
mp 4341 4342 4553
intro 4554
mp 4284 4285 4555
intro 4556
intro 4557
mp 1270 2659 2659
intro 4559
intro 4560
mp 3746 2659 4561
intro 4562
dne 4563
mp 1270 4558 4564
intro 4565
mp 1664 2659 2659
intro 4567
intro 4568
mp 3746 2659 4569
intro 4570
dne 4571
mp 1664 4566 4572
intro 4573
mp 3747 4574 2659
mp 4230 2659 4575
intro 4576
gen 4577
mp 3749 2659 4578
intro 4579
dne 4580
intro 4581
mp 3752 2659 2659
intro 4583
intro 4584
mp 3754 2659 4585
intro 4586
dne 4587
mp 3752 4582 4588
intro 4589
mp 3750 2659 2659
intro 4591
intro 4592
mp 3754 2659 4593
intro 4594
dne 4595
mp 3750 4590 4596
intro 4597
mp 3755 2659 2659
intro 4599
intro 4600
mp 3757 2659 4601
intro 4602
dne 4603
mp 3755 4598 4604
intro 4605
mp 1407 2659 2659
intro 4607
intro 4608
mp 3757 2659 4609
intro 4610
dne 4611
mp 1407 4606 4612
intro 4613
mp 3758 2659 2659
intro 4615
intro 4616
mp 3760 2659 4617
intro 4618
dne 4619
mp 3758 4614 4620
intro 4621
mp 1649 2659 2659
intro 4623
intro 4624
mp 3760 2659 4625
intro 4626
dne 4627
mp 1649 4622 4628
intro 4629
mp 3761 4630 2659
mp 4207 2659 4631
intro 4632
gen 4633
mp 3763 2659 4634
intro 4635
dne 4636
mp 4184 2659 4637
intro 4638
gen 4639
mp 3766 4181 4640
intro 4641
dne 4642
mp 3977 2659 4643
intro 4644
gen 4645
mp 1216 2659 4646
intro 4647
dne 4648
mp 3810 2659 4649
intro 4650
mp 3872 3974 4651
intro 4652
dne 4653
mp 3810 2659 4654
intro 4655
mp 196 2659 2659
intro 4657
dne 4658
intro 4659
intro 4660
mp 3922 3960 4661
intro 4662
mp 3925 3937 4663
intro 4664
mp 3928 3936 4665
intro 4666
mp 3931 3932 4667
intro 4668
mp 3910 3911 4669
intro 4670
mp 3810 2659 4671
intro 4672
mp 197 4656 4673
intro 4674
dne 4675
mp 3810 2659 4676
intro 4677
= 237 51
imp 4679 89
all 4680
imp 4681 89
spec 186 51 2659
= 237 5
imp 4684 89
all 4685
imp 4686 89
imp 712 4687
imp 1417 4688
= 237 17
imp 4690 89
all 4691
imp 4692 89
imp 113 4687
imp 4693 4694
all 4695
spec 130 236 2659
spec 4696 17 4697
spec 4689 51 4698
mp 1474 4699 2659
mp 3870 4700 2659
mp 4682 4683 4701
intro 4702
dne 4703
intro 4704
intro 4705
mp 3922 3960 4706
intro 4707
mp 3925 3937 4708
intro 4709
mp 3928 3936 4710
intro 4711
mp 3931 3932 4712
intro 4713
mp 3910 3911 4714
intro 4715
mp 3810 2659 4716
intro 4717
mp 3871 4678 4718
intro 4719
dne 4720
intro 4721
= 7 132
imp 4723 89
all 4724
imp 4725 89
imp 4726 3999
spec 4727 1 2659
imp 126 191
imp 817 4729
spec 3854 5 3855
spec 4730 17 4731
mp 456 4732 2659
= 742 6
imp 4734 89
all 4735
imp 4736 89
imp 4737 126
spec 345 5 2659
spec 4738 17 4739
mp 663 4740 2659
mp 452 4733 4741
mp 500 4728 4742
intro 4743
gen 4744
mp 3824 4722 4745
intro 4746
gen 4747
intro 4748
gen 4749
mp 3833 3866 4750
mp 3813 3830 4751
gen 4752
mp 1470 3809 4753
intro 4754
* 638 17
+ 4756 1
= 4757 153
imp 4758 89
all 4759
imp 4760 89
= 1451 4756
imp 4762 89
all 4763
imp 4764 89
* 640 117
= 1117 4766
imp 4767 89
all 4768
imp 4769 89
+ 4766 1
= 4771 5
imp 4772 89
all 4773
imp 4774 89
= 1117 5
imp 4776 89
all 4777
imp 4778 89
imp 4775 4779
imp 4770 4780
* 589 132
s 4782
+ 4783 1
= 4784 17
imp 4785 89
all 4786
imp 4787 89
= 4784 5
imp 4789 89
all 4790
imp 4791 89
imp 113 4792
imp 4788 4793
all 4794
s 153
spec 130 4796 2659
spec 4795 3405 4797
spec 4781 70 4798
+ 151 51
+ 4800 1
= 4801 4756
imp 4802 89
all 4803
imp 4804 89
= 1451 4800
imp 4806 89
all 4807
imp 4808 89
+ 1115 51
= 1117 4810
imp 4811 89
all 4812
imp 4813 89
+ 4810 1
= 4815 5
imp 4816 89
all 4817
imp 4818 89
imp 4819 4779
imp 4814 4820
+ 153 51
spec 4795 4822 4797
spec 4821 3405 4823
= 4796 4822
= 1450 1
imp 4826 4779
spec 115 4796 2659
spec 4827 4822 4828
* 5 117
+ 51 4830
= 1 4800
= 4800 1
+ 4830 51
* 17 132
+ 4835 1
+ 1 4835
= 4836 4837
spec 15 4830 2659
spec 4838 51 4839
= 4800 4034
* 1 132
= 1418 4842
spec 66 117 2659
spec 4843 5 4844
refl 4822
law 4846
subst 4841 153 4830 4845 4847
subst 4833 4834 4831 4840 4848
subst 4832 4822 4831 4849 4847
s 4830
+ 4835 51
= 1 4852
= 4852 1
+ 4830 0
s 4855
+ 4835 0
s 4857
= 4858 198
add0 4830
law 4860
refl 4856
law 4862
subst 4859 4855 4830 4861 4863
addS 4830 0
law 4865
subst 4854 4856 4851 4864 4866
refl 4834
law 4868
subst 4853 4834 4851 4867 4869
= 1450 198
refl 4796
law 4872
subst 4871 153 4830 4845 4873
subst 4826 4851 4834 4870 4874
subst 4826 4834 4831 4840 4875
subst 4826 4831 4822 4850 4876
mp 4825 4829 4877
mp 4809 4824 4878
+ 151 17
+ 4880 1
= 4881 4756
imp 4882 89
all 4883
imp 4884 89
= 4801 4880
imp 4886 89
all 4887
imp 4888 89
+ 1115 117
= 4815 4890
imp 4891 89
all 4892
imp 4893 89
+ 4890 1
= 4895 5
imp 4896 89
all 4897
imp 4898 89
imp 4899 4819
imp 4894 4900
+ 4782 51
+ 4902 1
= 4903 17
imp 4904 89
all 4905
imp 4906 89
= 4903 5
imp 4908 89
all 4909
imp 4910 89
imp 113 4911
imp 4907 4912
all 4913
+ 153 5
spec 130 4822 2659
spec 4914 4915 4916
spec 4901 3405 4917
= 152 151
imp 4919 89
all 4920
imp 4921 89
+ 1115 1
= 4923 1115
imp 4924 89
all 4925
imp 4926 89
+ 1115 5
= 4815 4928
imp 4929 89
all 4930
imp 4931 89
imp 322 4932
imp 4927 4933
+ 4782 1
= 4935 4782
imp 4936 89
all 4937
imp 4938 89
+ 4782 17
+ 4940 1
+ 4782 5
= 4941 4942
imp 4943 89
all 4944
imp 4945 89
imp 113 4946
imp 4939 4947
all 4948
* 596 272
+ 4950 1
= 4951 117
imp 4952 89
all 4953
imp 4954 89
+ 4950 17
+ 4956 1
= 4957 140
imp 4958 89
all 4959
imp 4960 89
imp 113 4961
imp 4955 4962
all 4963
all 4964
spec 149 153 2659
spec 4965 153 4966
spec 4949 51 4967
spec 4934 5 4968
spec 97 153 2659
mp 4922 4969 4970
mp 318 4971 2659
mp 4889 4918 4972
= 4915 3405
= 4880 1
imp 4975 4899
spec 115 4915 2659
spec 4976 3405 4977
+ 5 4830
= 1 4756
= 4756 1
+ 51 117
* 4982 5
+ 51 132
* 4984 17
= 4985 1
+ 238 153
+ 4011 151
= 4988 1
+ 5 153
+ 17 151
= 4991 25
refl 4990
law 4993
subst 4992 153 4830 4845 4994
+ 1 151
= 4988 4996
spec 56 5 2659
refl 4987
law 4999
subst 4997 238 5 4998 5000
subst 4989 4990 4979 4995 5001
* 4984 1
+ 55 1418
= 5003 5004
+ 51 5
* 5006 1
+ 55 59
= 5007 5008
all 5009
spec 80 51 2659
spec 5010 117 5011
spec 5005 5 5012
subst 4986 4987 4979 5002 5013
= 4756 1369
= 638 1
+ 117 51
+ 1 132
= 133 5018
spec 15 117 2659
spec 5019 51 5020
+ 132 51
= 1 5022
= 5022 1
+ 117 0
s 5025
+ 132 0
s 5027
= 5028 198
add0 117
law 5030
refl 5026
law 5032
subst 5029 5025 117 5031 5033
addS 117 0
law 5035
subst 5024 5026 376 5034 5036
refl 5017
law 5038
subst 5023 5017 376 5037 5039
subst 5016 5017 4982 5021 5040
refl 3405
law 5042
subst 5015 376 4982 5041 5043
subst 4981 4983 4979 5014 5044
subst 4980 3405 4979 5045 5043
+ 4830 5
spec 4838 5 4839
= 4880 42
refl 4915
law 5050
subst 5049 153 4830 4845 5051
subst 4975 5047 4979 5048 5052
subst 4975 4979 3405 5046 5053
mp 4974 4978 5054
mp 4885 4973 5055
mp 4805 4879 5056
mp 4765 4799 5057
= 1772 132
imp 5059 89
all 5060
imp 5061 89
= 4771 4067
imp 5063 89
all 5064
imp 5065 89
imp 126 5066
imp 5062 5067
= 1947 272
imp 5069 89
all 5070
imp 5071 89
* 866 17
+ 5073 1
= 5074 4106
imp 5075 89
all 5076
imp 5077 89
imp 113 5078
imp 5072 5079
all 5080
= 2125 117
imp 5082 89
all 5083
imp 5084 89
* 1286 17
+ 5086 1
= 5087 153
imp 5088 89
all 5089
imp 5090 89
imp 113 5091
imp 5085 5092
all 5093
all 5094
spec 162 376 2659
spec 5095 17 5096
spec 5081 5 5097
spec 5068 1 5098
mp 1449 5099 2659
mp 113 5100 2659
mp 4761 5058 5101
intro 5102
intro 5103
intro 5104
gen 5105
gen 5106
gen 5107
gen 5108
mp 1462 4755 5109
intro 5110
mp 1417 2659 2659
mp 1224 5112 2659
intro 5113
mp 1425 2659 2659
intro 5115
intro 5116
mp 1427 2659 5117
intro 5118
dne 5119
mp 1425 5114 5120
intro 5121
mp 1413 2659 2659
intro 5123
intro 5124
mp 1427 2659 5125
intro 5126
dne 5127
mp 1413 5122 5128
intro 5129
mp 1428 2659 2659
intro 5131
intro 5132
mp 1430 2659 5133
intro 5134
dne 5135
mp 1428 5130 5136
intro 5137
mp 1430 2659 4609
intro 5139
dne 5140
mp 1407 5138 5141
intro 5142
mp 1431 2659 2659
intro 5144
intro 5145
mp 1433 2659 5146
intro 5147
dne 5148
mp 1431 5143 5149
intro 5150
mp 1406 2659 2659
intro 5152
intro 5153
mp 1433 2659 5154
intro 5155
dne 5156
mp 1406 5151 5157
intro 5158
mp 1434 5159 2659
intro 5160
intro 5161
intro 5162
gen 5163
gen 5164
gen 5165
gen 5166
mp 1445 5111 5167
intro 5168
imp 1581 1340
imp 1518 1340
imp 1282 1599
all 5172
all 5173
imp 5174 1302
imp 5175 89
imp 5176 89
imp 252 5177
imp 5178 89
imp 5179 89
all 5180
imp 5181 89
imp 5182 89
all 5183
imp 5184 89
= 1035 272
imp 5186 89
imp 5185 5187
imp 5188 89
imp 5189 89
all 5190
imp 5191 89
= 1623 117
imp 5193 89
all 5194
imp 5195 89
imp 5196 89
imp 1538 5197
imp 1622 5198
imp 5199 89
imp 5192 5200
imp 5201 89
imp 5202 89
imp 5171 5203
imp 5204 89
imp 5205 89
imp 5170 5206
imp 5207 89
imp 1368 1370
imp 5208 5209
imp 1852 1518
imp 1853 1518
imp 1713 1877
all 5213
all 5214
imp 5215 1733
imp 5216 89
imp 5217 89
imp 252 5218
imp 5219 89
imp 5220 89
all 5221
imp 5222 89
imp 5223 89
all 5224
imp 5225 89
imp 5226 3460
imp 5227 89
imp 5228 89
all 5229
imp 5230 89
imp 2623 3531
imp 1919 5232
imp 5233 89
imp 5231 5234
imp 5235 89
imp 5236 89
imp 5212 5237
imp 5238 89
imp 5239 89
imp 5211 5240
imp 5241 89
imp 5185 1531
imp 5242 5243
all 5244
imp 2165 3480
imp 5246 89
imp 5247 89
all 5248
imp 5249 89
imp 1806 3556
imp 2097 5251
imp 5252 89
imp 5250 5253
imp 5254 89
imp 5255 89
imp 1798 5256
imp 5257 89
imp 5258 89
imp 2150 5259
imp 5260 89
imp 2766 3216
imp 5261 5262
all 5263
all 5264
imp 2357 1371
imp 5266 89
imp 5267 89
all 5268
imp 5269 89
= 2292 17
imp 5271 89
all 5272
imp 5273 89
imp 5274 89
imp 1377 5275
imp 2290 5276
imp 5277 89
imp 5270 5278
imp 5279 89
imp 5280 89
imp 1341 5281
imp 5282 89
imp 5283 89
imp 2342 5284
imp 5285 89
imp 5286 3632
all 5287
all 5288
all 5289
spec 1399 132 2659
spec 5290 117 5291
spec 5265 17 5292
spec 5245 5 5293
spec 5210 1 5294
mp 1393 5295 2659
mp 1201 5296 2659
intro 5297
gen 5298
intro 5299
gen 5300
gen 5301
gen 5302
gen 5303
mp 1440 5169 5304
intro 5305
= 4466 132
imp 1344 1176
imp 5308 89
imp 5309 89
imp 252 5310
imp 5311 89
imp 5312 89
all 5313
imp 5314 89
imp 5315 89
all 5316
imp 5317 89
= 639 1288
imp 5319 89
all 5320
imp 5321 89
+ 1293 132
= 17 5323
imp 5324 89
all 5325
imp 5326 89
imp 5327 89
imp 5322 5328
imp 5329 89
imp 5330 89
imp 5174 5331
imp 5332 89
imp 5333 89
imp 252 5334
imp 5335 89
imp 5336 89
all 5337
imp 5338 89
imp 5339 89
all 5340
imp 5341 89
imp 5185 109
imp 5342 5343
imp 5215 2709
imp 5345 89
imp 5346 89
imp 252 5347
imp 5348 89
imp 5349 89
all 5350
imp 5351 89
imp 5352 89
all 5353
imp 5354 89
imp 5226 109
imp 5355 5356
all 5357
imp 2785 1059
imp 5359 89
imp 5360 89
imp 252 5361
imp 5362 89
imp 5363 89
all 5364
imp 5365 89
imp 5366 89
all 5367
imp 5368 89
imp 2796 109
imp 5369 5370
all 5371
all 5372
spec 1075 272 2659
spec 5373 117 5374
spec 5358 1 5375
spec 5344 5 5376
mp 1368 5377 2659
mp 5318 5378 2659
subst 5186 1 5 5379 2659
intro 5380
mp 1370 2659 2659
intro 5382
intro 5383
mp 1372 2659 5384
intro 5385
dne 5386
mp 1370 5381 5387
intro 5388
mp 1368 2659 2659
intro 5390
intro 5391
mp 1372 2659 5392
intro 5393
dne 5394
mp 1368 5389 5395
intro 5396
mp 1373 5397 2659
mp 5307 2659 5398
intro 5399
gen 5400
mp 1375 2659 5401
intro 5402
dne 5403
intro 5404
mp 1384 2659 2659
intro 5406
intro 5407
mp 1386 2659 5408
intro 5409
dne 5410
mp 1384 5405 5411
intro 5412
mp 1376 2659 2659
intro 5414
intro 5415
mp 1386 2659 5416
intro 5417
dne 5418
mp 1376 5413 5419
intro 5420
mp 1387 2659 2659
intro 5422
intro 5423
mp 1389 2659 5424
intro 5425
dne 5426
mp 1387 5421 5427
intro 5428
mp 1341 2659 2659
intro 5430
intro 5431
mp 1389 2659 5432
intro 5433
dne 5434
mp 1341 5429 5435
intro 5436
mp 1390 2659 2659
intro 5438
intro 5439
mp 1392 2659 5440
intro 5441
dne 5442
mp 1390 5437 5443
intro 5444
mp 1339 2659 2659
intro 5446
intro 5447
mp 1392 2659 5448
intro 5449
dne 5450
mp 1339 5445 5451
intro 5452
mp 1393 5453 2659
intro 5454
intro 5455
gen 5456
gen 5457
gen 5458
gen 5459
gen 5460
mp 1400 5306 5461
intro 5462
imp 1269 89
all 5464
imp 2203 89
all 5466
imp 5467 89
spec 912 132 2659
spec 5468 5 5469
imp 1744 89
all 5471
imp 2395 89
all 5473
imp 5474 89
spec 912 272 2659
spec 5475 132 5476
* 17 596
* 5478 1
= 5479 272
imp 5480 89
all 5481
imp 5482 89
= 1921 117
imp 5484 89
all 5485
imp 5486 89
* 17 117
= 5479 5488
imp 5489 89
all 5490
imp 5491 89
* 117 767
* 5493 1
= 5494 153
imp 5495 89
all 5496
imp 5497 89
imp 5498 2103
imp 1224 5499
* 151 1
= 5501 4067
imp 5502 89
all 5503
imp 5504 89
imp 5505 1205
imp 1377 5506
all 5507
spec 1233 5 2659
spec 5508 589 5509
spec 5500 17 5510
= 1035 0
= 1 17
refl 5
law 5514
subst 5513 5 0 2659 5515
spec 49 17 2659
subst 5512 0 5 5516 5517
= 1 5488
refl 4466
law 5520
subst 5519 4466 132 2659 5521
subst 4528 4466 0 5518 5522
mp 1518 2659 5523
intro 5524
mp 1565 5511 5525
= 5494 5
imp 5527 89
all 5528
imp 5529 89
subst 5530 132 4466 5522 2659
mp 5492 5526 5531
mp 5487 2659 5532
intro 5533
= 5479 5
imp 5535 89
all 5536
imp 5537 89
= 5494 17
imp 5539 89
all 5540
imp 5541 89
imp 1205 5530
imp 5542 5543
* 132 800
* 5545 1
= 5546 17
imp 5547 89
all 5548
imp 5549 89
= 5546 5
imp 5551 89
all 5552
imp 5553 89
imp 1205 5554
imp 5550 5555
all 5556
spec 1221 914 2659
spec 5557 1 5558
spec 5544 132 5559
imp 4292 1599
all 5561
all 5562
s 5545
+ 5564 1
= 5565 4298
imp 5566 89
all 5567
imp 5568 89
+ 4303 5545
= 17 5570
imp 5571 89
all 5572
imp 5573 89
imp 5574 89
imp 5569 5575
imp 5576 89
imp 5577 89
imp 5563 5578
imp 5579 89
imp 5580 89
imp 252 5581
imp 5582 89
imp 5583 89
all 5584
imp 5585 89
imp 5586 89
all 5587
imp 5588 89
= 639 589
imp 5590 89
all 5591
imp 5592 89
= 1772 596
imp 5594 89
all 5595
imp 5596 89
imp 4237 1877
all 5598
all 5599
* 272 1239
s 5601
+ 5602 1
= 5603 4243
imp 5604 89
all 5605
imp 5606 89
+ 4248 5601
= 17 5608
imp 5609 89
all 5610
imp 5611 89
imp 5612 89
imp 5607 5613
imp 5614 89
imp 5615 89
imp 5600 5616
imp 5617 89
imp 5618 89
imp 252 5619
imp 5620 89
imp 5621 89
all 5622
imp 5623 89
imp 5624 89
all 5625
imp 5626 89
imp 1908 5530
imp 5627 5628
imp 5597 5629
= 1947 767
imp 5631 89
all 5632
imp 5633 89
= 174 2059
imp 5635 89
all 5636
imp 5637 89
imp 5638 2055
all 5639
all 5640
s 1717
* 5642 5
s 5643
= 639 5644
imp 5645 89
all 5646
imp 5647 89
* 1 5644
+ 5649 132
= 17 5650
imp 5651 89
all 5652
imp 5653 89
imp 5654 89
imp 5648 5655
imp 5656 89
imp 5657 89
imp 5641 5658
imp 5659 89
imp 5660 89
imp 252 5661
imp 5662 89
imp 5663 89
all 5664
imp 5665 89
imp 5666 89
all 5667
imp 5668 89
imp 2086 1205
imp 5669 5670
imp 5634 5671
all 5672
= 174 2252
imp 5674 89
all 5675
imp 5676 89
imp 5677 2248
all 5678
all 5679
s 1881
* 5681 5
s 5682
= 639 5683
imp 5684 89
all 5685
imp 5686 89
* 1 5683
+ 5688 132
= 17 5689
imp 5690 89
all 5691
imp 5692 89
imp 5693 89
imp 5687 5694
imp 5695 89
imp 5696 89
imp 5680 5697
imp 5698 89
imp 5699 89
imp 252 5700
imp 5701 89
imp 5702 89
all 5703
imp 5704 89
imp 5705 89
all 5706
imp 5707 89
imp 2915 1205
imp 5708 5709
imp 5085 5710
all 5711
all 5712
imp 2505 1176
imp 5714 89
imp 5715 89
imp 252 5716
imp 5717 89
imp 5718 89
all 5719
imp 5720 89
imp 5721 89
all 5722
imp 5723 89
imp 2983 1205
imp 5724 5725
imp 137 5726
all 5727
all 5728
all 5729
spec 1212 589 2659
spec 5730 376 5731
spec 5713 272 5732
spec 5673 914 5733
spec 5630 1 5734
imp 2696 89
= 1848 5
imp 5737 89
all 5738
imp 5739 89
imp 5740 89
= 7 596
imp 5742 89
all 5743
imp 5744 89
imp 5741 5745
spec 636 272 2659
spec 5746 117 5747
mp 5736 5748 2659
mp 5593 5735 5749
imp 1602 1176
imp 5751 89
imp 5752 89
imp 252 5753
imp 5754 89
imp 5755 89
all 5756
imp 5757 89
imp 5758 89
all 5759
imp 5760 89
= 4400 4243
imp 5762 89
all 5763
imp 5764 89
+ 4248 4398
= 17 5766
imp 5767 89
all 5768
imp 5769 89
imp 5770 89
imp 5765 5771
imp 5772 89
imp 5773 89
imp 5600 5774
imp 5775 89
imp 5776 89
imp 252 5777
imp 5778 89
imp 5779 89
all 5780
imp 5781 89
imp 5782 89
all 5783
imp 5784 89
imp 1987 5785
spec 4457 117 4458
spec 5786 5 5787
mp 5761 5788 2659
mp 5589 5750 5789
mp 1744 5790 2659
mp 5538 5560 5791
spec 3616 1 2659
mp 1744 5793 2659
mp 445 5792 5794
mp 5483 5534 5795
intro 5796
imp 1987 5186
spec 5798 5 2659
mp 5761 5799 2659
mp 5307 5797 5800
mp 89 2659 5801
intro 5802
gen 5803
mp 5472 5477 5804
intro 5805
dne 5806
mp 89 2659 5807
intro 5808
gen 5809
mp 5465 5470 5810
intro 5811
dne 5812
intro 5813
dne 5814
intro 5815
mp 1320 2659 5816
imp 1613 89
all 5818
spec 5475 17 5476
= 1418 17
imp 5821 89
all 5822
imp 5823 89
imp 1205 1422
imp 5824 5825
all 5826
spec 1221 5 2659
spec 5827 1 5828
spec 1219 132 5829
= 1848 272
imp 5831 89
all 5832
imp 5833 89
imp 1987 1217
imp 2341 5835
imp 5834 5836
= 2027 589
imp 5838 89
all 5839
imp 5840 89
= 639 2061
imp 5842 89
all 5843
imp 5844 89
+ 2066 132
= 17 5846
imp 5847 89
all 5848
imp 5849 89
imp 5850 89
imp 5845 5851
imp 5852 89
imp 5853 89
imp 2058 5854
imp 5855 89
imp 5856 89
imp 252 5857
imp 5858 89
imp 5859 89
all 5860
imp 5861 89
imp 5862 89
all 5863
imp 5864 89
imp 3255 1205
imp 5865 5866
imp 5841 5867
all 5868
= 2220 117
imp 5870 89
all 5871
imp 5872 89
= 639 2254
imp 5874 89
all 5875
imp 5876 89
+ 2259 132
= 17 5878
imp 5879 89
all 5880
imp 5881 89
imp 5882 89
imp 5877 5883
imp 5884 89
imp 5885 89
imp 2251 5886
imp 5887 89
imp 5888 89
imp 252 5889
imp 5890 89
imp 5891 89
all 5892
imp 5893 89
imp 5894 89
all 5895
imp 5896 89
imp 5897 5709
imp 5873 5898
all 5899
all 5900
spec 5730 272 5731
spec 5901 117 5902
spec 5869 5 5903
spec 5837 1 5904
mp 2696 5905 2659
mp 2720 5906 2659
mp 1613 5907 2659
mp 1205 5830 5908
spec 443 17 2659
spec 5798 1 2659
mp 1613 5911 2659
mp 1370 5910 5912
intro 5913
mp 445 5909 5914
mp 3456 2659 5915
intro 5916
gen 5917
mp 5819 5820 5918
intro 5919
dne 5920
intro 5921
gen 5922
intro 5923
mp 1321 5817 5924
intro 5925
intro 5926
intro 5927
intro 5928
intro 5929
gen 5930
gen 5931
gen 5932
gen 5933
gen 5934
mp 1333 5463 5935
intro 5936
spec 333 1 2659
= 132 198
imp 5939 89
all 5940
spec 203 117 2659
mp 1377 5942 2659
= 153 17
* 153 198
= 5945 225
* 151 198
* 117 198
= 5947 5948
= 151 117
imp 5949 5950
* 1115 198
= 5952 226
= 1115 5
imp 5953 5954
all 5955
spec 234 153 2659
spec 5956 17 5957
spec 5951 1 5958
= 5501 331
* 151 272
= 5961 1
* 132 117
* 5963 5
* 272 132
* 5965 17
= 5966 1
* 1 272
= 1273 5968
spec 66 132 2659
spec 5969 17 5970
subst 5967 151 4835 5971 2659
* 117 132
* 5 5973
= 1 5966
* 5973 5
* 132 272
* 5977 17
= 5978 1
* 5 132
* 117 5980
* 17 272
* 132 5982
= 5983 1
* 4830 132
* 4835 1
* 17 1418
= 5986 5987
* 153 1
* 117 59
= 5989 5990
all 5991
spec 86 5 2659
spec 5992 117 5993
spec 5988 132 5994
* 153 132
= 5961 5968
refl 5996
law 5998
subst 5997 153 4830 4845 5999
= 1 5961
* 132 70
= 5501 6002
* 4106 1
* 272 59
= 6004 6005
all 6006
spec 86 117 2659
spec 6007 5 6008
spec 6003 132 6009
subst 6001 5996 5981 6010 5999
subst 5984 5996 5985 6000 6011
subst 5984 5985 5974 5995 6012
* 117 4067
* 132 4077
= 6015 1418
spec 5969 5 5970
refl 6014
law 6018
subst 6016 4067 5980 6017 6019
* 5977 1
* 132 1273
= 6021 6022
spec 6007 132 6008
spec 6023 5 6024
subst 5979 6014 5981 6020 6025
subst 5979 5981 5974 6013 6026
= 5966 1369
spec 5969 117 5970
refl 5964
law 6030
subst 6028 5963 5973 6029 6031
subst 5967 5976 5974 6027 6032
subst 5975 5964 5974 6033 6031
subst 5962 5985 5974 5995 6000
subst 5962 5974 5964 6034 6035
subst 5962 5964 4835 5972 6036
subst 5960 132 198 2659 6037
mp 5946 5959 6038
mp 5944 2659 6039
intro 6040
gen 6041
mp 5941 5943 6042
intro 6043
dne 6044
mp 1202 5938 6045
intro 6046
mp 335 2659 6047
intro 6048
gen 6049
mp 1228 2659 6050
intro 6051
dne 6052
intro 6053
intro 6054
gen 6055
gen 6056
gen 6057
mp 1234 5937 6058
intro 6059
= 1273 117
imp 6061 89
all 6062
imp 6063 89
* 132 59
= 6065 17
spec 6062 59 2659
* 272 69
= 6068 1
* 4067 1
* 4077 5
= 6071 1
= 6071 64
refl 6070
law 6074
subst 6073 4067 117 2659 6075
subst 6072 331 17 2659 6076
= 1 6071
* 4077 1
* 272 70
= 6079 6080
* 4114 1
* 589 59
= 6082 6083
all 6084
spec 86 132 2659
spec 6085 5 6086
spec 6081 1 6087
subst 6078 6070 6065 6088 6075
subst 6069 6070 17 6077 6089
mp 6066 6067 6090
intro 6091
mp 6064 2659 6092
intro 6093
gen 6094
mp 334 2659 6095
intro 6096
dne 6097
mp 5824 2659 6098
intro 6099
gen 6100
mp 334 2659 6101
intro 6102
dne 6103
intro 6104
intro 6105
gen 6106
gen 6107
gen 6108
mp 1222 6060 6109
intro 6110
spec 5475 1 5476
= 1418 117
imp 6113 89
all 6114
imp 6115 89
= 1772 1288
imp 6117 89
all 6118
imp 6119 89
+ 1293 272
= 17 6121
imp 6122 89
all 6123
imp 6124 89
imp 6125 89
imp 6120 6126
imp 6127 89
imp 6128 89
imp 5174 6129
imp 6130 89
imp 6131 89
imp 252 6132
imp 6133 89
imp 6134 89
all 6135
imp 6136 89
imp 6137 89
all 6138
imp 6139 89
s 4469
+ 6141 1
= 6142 1288
imp 6143 89
all 6144
imp 6145 89
+ 1293 4469
= 17 6147
imp 6148 89
all 6149
imp 6150 89
imp 6151 89
imp 6146 6152
imp 6153 89
imp 6154 89
imp 5174 6155
imp 6156 89
imp 6157 89
imp 252 6158
imp 6159 89
imp 6160 89
all 6161
imp 6162 89
imp 6163 89
all 6164
imp 6165 89
s 4537
+ 6167 1
= 6168 1719
imp 6169 89
all 6170
imp 6171 89
+ 1724 4537
= 17 6173
imp 6174 89
all 6175
imp 6176 89
imp 6177 89
imp 6172 6178
imp 6179 89
imp 6180 89
imp 5215 6181
imp 6182 89
imp 6183 89
imp 252 6184
imp 6185 89
imp 6186 89
all 6187
imp 6188 89
imp 6189 89
all 6190
imp 6191 89
imp 5226 4174
imp 6192 6193
imp 1860 2055
all 6195
all 6196
imp 6197 2741
imp 6198 89
imp 6199 89
imp 252 6200
imp 6201 89
imp 6202 89
all 6203
imp 6204 89
imp 6205 89
all 6206
imp 6207 89
imp 6197 1897
imp 6209 89
imp 6210 89
imp 252 6211
imp 6212 89
imp 6213 89
all 6214
imp 6215 89
imp 6216 89
all 6217
imp 6218 89
imp 6219 109
imp 6208 6220
all 6221
imp 2904 1059
imp 6223 89
imp 6224 89
imp 252 6225
imp 6226 89
imp 6227 89
all 6228
imp 6229 89
imp 6230 89
all 6231
imp 6232 89
imp 2915 109
imp 6233 6234
all 6235
all 6236
spec 1075 589 2659
spec 6237 132 6238
spec 6222 331 6239
spec 6194 17 6240
imp 588 1877
all 6242
all 6243
= 6168 3406
imp 6245 89
all 6246
imp 6247 89
+ 3411 4537
= 17 6249
imp 6250 89
all 6251
imp 6252 89
imp 6253 89
imp 6248 6254
imp 6255 89
imp 6256 89
imp 6244 6257
imp 6258 89
imp 6259 89
imp 252 6260
imp 6261 89
imp 6262 89
all 6263
imp 6264 89
imp 6265 89
all 6266
imp 6267 89
+ 1583 596
= 174 6269
imp 6270 89
all 6271
imp 6272 89
imp 6273 1877
all 6274
all 6275
* 596 117
s 6277
+ 6278 1
+ 800 272
s 6280
* 6281 5
s 6282
= 6279 6283
imp 6284 89
all 6285
imp 6286 89
* 1 6283
+ 6288 6277
= 17 6289
imp 6290 89
all 6291
imp 6292 89
imp 6293 89
imp 6287 6294
imp 6295 89
imp 6296 89
imp 6276 6297
imp 6298 89
imp 6299 89
imp 252 6300
imp 6301 89
imp 6302 89
all 6303
imp 6304 89
imp 6305 89
all 6306
imp 6307 89
imp 2766 6308
+ 1861 589
= 174 6310
imp 6311 89
all 6312
imp 6313 89
imp 6314 2055
all 6315
all 6316
* 767 117
s 6318
+ 6319 1
+ 1239 132
s 6321
* 6322 5
s 6323
= 6320 6324
imp 6325 89
all 6326
imp 6327 89
* 1 6324
+ 6329 6318
= 17 6330
imp 6331 89
all 6332
imp 6333 89
imp 6334 89
imp 6328 6335
imp 6336 89
imp 6337 89
imp 6317 6338
imp 6339 89
imp 6340 89
imp 252 6341
imp 6342 89
imp 6343 89
all 6344
imp 6345 89
imp 6346 89
all 6347
imp 6348 89
imp 2554 6349
all 6350
= 1947 1719
imp 6352 89
all 6353
imp 6354 89
+ 1724 589
= 17 6356
imp 6357 89
all 6358
imp 6359 89
imp 6360 89
imp 6355 6361
imp 6362 89
imp 6363 89
imp 1716 6364
imp 6365 89
imp 6366 89
imp 252 6367
imp 6368 89
imp 6369 89
all 6370
imp 6371 89
imp 6372 89
all 6373
imp 6374 89
imp 760 2248
all 6376
all 6377
imp 6378 854
imp 6379 89
imp 6380 89
imp 252 6381
imp 6382 89
imp 6383 89
all 6384
imp 6385 89
imp 6386 89
all 6387
imp 6388 89
+ 2039 589
= 174 6390
imp 6391 89
all 6392
imp 6393 89
imp 6394 2248
all 6395
all 6396
+ 1583 132
s 6398
* 6399 5
s 6400
= 1117 6401
imp 6402 89
all 6403
imp 6404 89
* 1 6401
+ 6406 1115
= 17 6407
imp 6408 89
all 6409
imp 6410 89
imp 6411 89
imp 6405 6412
imp 6413 89
imp 6414 89
imp 6397 6415
imp 6416 89
imp 6417 89
imp 252 6418
imp 6419 89
imp 6420 89
all 6421
imp 6422 89
imp 6423 89
all 6424
imp 6425 89
imp 6389 6426
all 6427
all 6428
imp 1908 6429
imp 760 2437
all 6431
all 6432
imp 6433 854
imp 6434 89
imp 6435 89
imp 252 6436
imp 6437 89
imp 6438 89
all 6439
imp 6440 89
imp 6441 89
all 6442
imp 6443 89
imp 1111 2437
all 6445
all 6446
imp 6447 1135
imp 6448 89
imp 6449 89
imp 252 6450
imp 6451 89
imp 6452 89
all 6453
imp 6454 89
imp 6455 89
all 6456
imp 6457 89
imp 6444 6458
all 6459
all 6460
imp 2554 6461
all 6462
spec 1152 589 2659
spec 6463 272 6464
spec 6430 117 6465
mp 6375 6466 2659
spec 6351 5 6467
spec 6309 1 6468
mp 2203 6469 2659
subst 6268 552 132 2659 6470
mp 6166 6241 6471
mp 6140 6472 2659
= 331 331
= 1418 4067
imp 6475 89
spec 6476 1 2659
mp 6474 6477 4161
intro 6478
subst 1277 331 17 6473 6479
mp 6116 2659 6480
intro 6481
gen 6482
mp 5467 6112 6483
intro 6484
dne 6485
mp 335 2659 6486
intro 6487
gen 6488
mp 136 2659 6489
intro 6490
dne 6491
intro 6492
intro 6493
intro 6494
gen 6495
gen 6496
gen 6497
gen 6498
gen 6499
mp 1213 6111 6500
intro 6501
imp 870 1092
all 6503
all 6504
imp 6505 973
imp 6506 89
imp 6507 89
imp 252 6508
imp 6509 89
imp 6510 89
all 6511
imp 6512 89
imp 6513 89
all 6514
imp 6515 89
+ 767 866
= 174 6517
imp 6518 89
all 6519
imp 6520 89
imp 6521 1092
all 6522
all 6523
+ 589 638
s 6525
* 6526 5
s 6527
= 1117 6528
imp 6529 89
all 6530
imp 6531 89
* 1 6528
+ 6533 1115
= 17 6534
imp 6535 89
all 6536
imp 6537 89
imp 6538 89
imp 6532 6539
imp 6540 89
imp 6541 89
imp 6524 6542
imp 6543 89
imp 6544 89
imp 252 6545
imp 6546 89
imp 6547 89
all 6548
imp 6549 89
imp 6550 89
all 6551
imp 6552 89
imp 6516 6553
all 6554
imp 1148 6555
all 6556
+ 596 0
= 174 6558
imp 6559 89
all 6560
imp 6561 89
imp 6562 1004
all 6563
all 6564
s 5963
+ 6566 1
+ 272 0
s 6568
* 6569 5
s 6570
= 6567 6571
imp 6572 89
all 6573
imp 6574 89
* 1 6571
+ 6576 5963
= 17 6577
imp 6578 89
all 6579
imp 6580 89
imp 6581 89
imp 6575 6582
imp 6583 89
imp 6584 89
imp 6565 6585
imp 6586 89
imp 6587 89
imp 252 6588
imp 6589 89
imp 6590 89
all 6591
imp 6592 89
imp 6593 89
all 6594
imp 6595 89
imp 3398 6596
all 6597
ind 1148
+ 767 0
= 174 6600
imp 6601 89
all 6602
imp 6603 89
imp 6604 1092
all 6605
all 6606
+ 589 0
s 6608
* 6609 5
s 6610
= 742 6611
imp 6612 89
all 6613
imp 6614 89
* 1 6611
+ 6616 117
= 17 6617
imp 6618 89
all 6619
imp 6620 89
imp 6621 89
imp 6615 6622
imp 6623 89
imp 6624 89
imp 6607 6625
imp 6626 89
imp 6627 89
imp 252 6628
imp 6629 89
imp 6630 89
all 6631
imp 6632 89
imp 6633 89
all 6634
imp 6635 89
= 1 69
= 70 17
imp 3889 957
spec 959 117 2659
spec 6639 1 6640
mp 3398 6641 2659
subst 3074 1 51 6642 3083
spec 53 5 2659
subst 6638 51 1 6643 6644
refl 59
law 6646
subst 6637 59 5 6645 6647
imp 588 1092
all 6649
all 6650
= 1772 3406
imp 6652 89
all 6653
imp 6654 89
+ 3411 272
= 17 6656
imp 6657 89
all 6658
imp 6659 89
imp 6660 89
imp 6655 6661
imp 6662 89
imp 6663 89
imp 6651 6664
imp 6665 89
imp 6666 89
imp 252 6667
imp 6668 89
imp 6669 89
all 6670
imp 6671 89
imp 6672 89
all 6673
imp 6674 89
+ 17 0
= 1 5025
add0 17
law 6678
refl 6676
law 6680
subst 6677 6676 17 6679 6681
subst 6675 17 6676 6682 2659
subst 6636 5 59 6648 6683
intro 6684
gen 6685
mp 6598 6599 6686
= 5 5968
imp 6688 89
imp 1269 6689
imp 6690 89
imp 6691 89
all 6692
imp 4356 1255
all 6694
all 6695
= 742 4365
imp 6697 89
all 6698
imp 6699 89
+ 4370 117
= 17 6701
imp 6702 89
all 6703
imp 6704 89
imp 6705 89
imp 6700 6706
imp 6707 89
imp 6708 89
imp 6696 6709
imp 6710 89
imp 6711 89
imp 252 6712
imp 6713 89
imp 6714 89
all 6715
imp 6716 89
imp 6717 89
all 6718
imp 6719 89
= 5 4391
imp 6721 89
imp 1613 6722
imp 6723 89
imp 6724 89
all 6725
imp 6726 89
imp 6720 6727
imp 870 1599
all 6729
all 6730
imp 6731 973
imp 6732 89
imp 6733 89
imp 252 6734
imp 6735 89
imp 6736 89
all 6737
imp 6738 89
imp 6739 89
all 6740
imp 6741 89
= 5 4481
imp 6743 89
imp 2766 6744
imp 6745 89
imp 6746 89
all 6747
imp 6748 89
imp 6742 6749
all 6750
spec 1045 132 2659
spec 6751 5 6752
spec 6728 1 6753
mp 6516 6754 2659
+ 800 1286
= 174 6756
imp 6757 89
all 6758
imp 6759 89
imp 6760 1255
all 6761
all 6762
+ 596 640
s 6764
* 6765 5
s 6766
= 4784 6767
imp 6768 89
all 6769
imp 6770 89
* 1 6767
+ 6772 4782
= 17 6773
imp 6774 89
all 6775
imp 6776 89
imp 6777 89
imp 6771 6778
imp 6779 89
imp 6780 89
imp 6763 6781
imp 6782 89
imp 6783 89
imp 252 6784
imp 6785 89
imp 6786 89
all 6787
imp 6788 89
imp 6789 89
all 6790
imp 6791 89
+ 1239 1717
= 174 6793
imp 6794 89
all 6795
imp 6796 89
imp 6797 1599
all 6798
all 6799
s 6517
* 6801 5
s 6802
= 742 6803
imp 6804 89
all 6805
imp 6806 89
* 1 6803
+ 6808 117
= 17 6809
imp 6810 89
all 6811
imp 6812 89
imp 6813 89
imp 6807 6814
imp 6815 89
imp 6816 89
imp 6800 6817
imp 6818 89
imp 6819 89
imp 252 6820
imp 6821 89
imp 6822 89
all 6823
imp 6824 89
imp 6825 89
all 6826
imp 6827 89
* 331 272
* 4067 589
= 6830 1
* 117 5968
* 132 914
= 6833 1418
subst 5513 5 5968 2659 5515
refl 6832
law 6836
subst 6834 5968 5 6835 6837
* 1 874
= 1 6833
= 6833 1
* 1035 272
* 5980 1
* 5 1418
= 6843 6844
spec 85 117 4491
spec 6845 272 6846
= 6830 4391
spec 4843 1 4844
refl 6829
law 6850
subst 6848 331 1035 6849 6851
= 1 6830
= 6070 6065
spec 6007 1 6008
spec 6854 272 6855
subst 6853 6829 6832 6856 6851
subst 6841 6829 6842 6852 6857
subst 6841 6842 6839 6847 6858
subst 6840 6832 6839 6859 6837
subst 6831 6842 6839 6847 6852
subst 6831 6839 6832 6860 6861
subst 6831 6832 153 6838 6862
imp 588 1599
all 6864
all 6865
* 4537 800
s 6867
+ 6868 1
= 6869 3406
imp 6870 89
all 6871
imp 6872 89
+ 3411 6867
= 17 6874
imp 6875 89
all 6876
imp 6877 89
imp 6878 89
imp 6873 6879
imp 6880 89
imp 6881 89
imp 6866 6882
imp 6883 89
imp 6884 89
imp 252 6885
imp 6886 89
imp 6887 89
all 6888
imp 6889 89
imp 6890 89
all 6891
imp 6892 89
s 138
+ 132 173
+ 272 117
s 6896
= 6897 1
+ 17 132
+ 51 6899
+ 272 376
= 1 6901
= 6901 1
+ 51 17
+ 132 6904
+ 272 4982
= 6906 1
+ 51 138
+ 51 6896
= 6909 309
+ 1 272
= 1334 6911
spec 15 132 2659
spec 6912 17 6913
refl 6908
law 6915
subst 6910 138 6899 6914 6916
+ 272 309
+ 51 1334
= 6918 6919
+ 589 8
+ 5 1577
= 6921 6922
all 6923
spec 34 132 2659
spec 6924 51 6925
spec 6920 17 6926
subst 6907 6908 6900 6917 6927
= 6901 1334
= 376 1
+ 17 51
+ 1 117
= 118 6932
spec 15 17 2659
spec 6933 51 6934
= 1 5017
= 5017 1
s 6676
= 5026 198
refl 6938
law 6940
subst 6939 6676 17 6679 6941
addS 17 0
law 6943
subst 6937 6938 173 6942 6944
refl 6931
law 6946
subst 6936 6931 173 6945 6947
subst 6930 6931 6904 6935 6948
refl 6895
law 6950
subst 6929 173 6904 6949 6951
subst 6903 6905 6900 6928 6952
subst 6902 6895 6900 6953 6951
+ 6899 51
+ 117 272
+ 6956 51
= 6957 1
+ 17 4984
+ 117 309
+ 51 118
= 6960 6961
+ 132 8
+ 5 133
= 6963 6964
all 6965
spec 34 17 2659
spec 6966 51 6967
spec 6962 132 6968
+ 17 5022
+ 272 51
+ 117 6971
= 6972 118
spec 6912 51 6913
refl 6970
law 6975
subst 6973 5022 4984 6974 6976
+ 6956 1
+ 117 1334
= 6978 6979
+ 132 5
+ 6981 1
= 6982 6963
all 6983
spec 23 17 2659
spec 6984 132 6985
spec 6980 51 6986
subst 6958 6970 6959 6977 6987
subst 6958 6959 6900 6969 6988
s 6899
= 1 6957
+ 6899 0
s 6992
+ 6956 0
s 6994
= 6995 198
add0 6899
law 6997
refl 6993
law 6999
subst 6996 6992 6899 6998 7000
addS 6899 0
law 7002
subst 6958 6993 6990 7001 7003
refl 6955
law 7005
subst 6991 6955 6990 7004 7006
= 6897 198
refl 6894
law 7009
subst 7008 138 6899 6914 7010
subst 6898 6990 6955 7007 7011
subst 6898 6955 6900 6989 7012
subst 6898 6900 6895 6954 7013
+ 800 596
= 174 7015
imp 7016 89
all 7017
imp 7018 89
imp 7019 1255
all 7020
all 7021
+ 596 272
s 7023
* 7024 5
s 7025
= 6142 7026
imp 7027 89
all 7028
imp 7029 89
* 1 7026
+ 7031 4469
= 17 7032
imp 7033 89
all 7034
imp 7035 89
imp 7036 89
imp 7030 7037
imp 7038 89
imp 7039 89
imp 7022 7040
imp 7041 89
imp 7042 89
imp 252 7043
imp 7044 89
imp 7045 89
all 7046
imp 7047 89
imp 7048 89
all 7049
imp 7050 89
+ 1239 767
= 174 7052
imp 7053 89
all 7054
imp 7055 89
imp 7056 1599
all 7057
all 7058
s 1107
* 7060 5
s 7061
= 742 7062
imp 7063 89
all 7064
imp 7065 89
* 1 7062
+ 7067 117
= 17 7068
imp 7069 89
all 7070
imp 7071 89
imp 7072 89
imp 7066 7073
imp 7074 89
imp 7075 89
imp 7059 7076
imp 7077 89
imp 7078 89
imp 252 7079
imp 7080 89
imp 7081 89
all 7082
imp 7083 89
imp 7084 89
all 7085
imp 7086 89
s 7052
= 174 7088
imp 7089 89
all 7090
imp 7091 89
imp 7092 1599
all 7093
all 7094
s 7060
* 7096 5
s 7097
= 4362 7098
imp 7099 89
all 7100
imp 7101 89
* 1 7098
+ 7103 4360
= 17 7104
imp 7105 89
all 7106
imp 7107 89
imp 7108 89
imp 7102 7109
imp 7110 89
imp 7111 89
imp 7095 7112
imp 7113 89
imp 7114 89
imp 252 7115
imp 7116 89
imp 7117 89
all 7118
imp 7119 89
imp 7120 89
all 7121
imp 7122 89
imp 7087 7123
imp 870 1877
all 7125
all 7126
= 4400 879
imp 7128 89
all 7129
imp 7130 89
+ 884 4398
= 17 7132
imp 7133 89
all 7134
imp 7135 89
imp 7136 89
imp 7131 7137
imp 7138 89
imp 7139 89
imp 7127 7140
imp 7141 89
imp 7142 89
imp 252 7143
imp 7144 89
imp 7145 89
all 7146
imp 7147 89
imp 7148 89
all 7149
imp 7150 89
imp 2395 7151
all 7152
spec 907 272 2659
spec 7153 138 7154
spec 7124 331 7155
= 6279 7062
imp 7157 89
all 7158
imp 7159 89
+ 7067 6277
= 17 7161
imp 7162 89
all 7163
imp 7164 89
imp 7165 89
imp 7160 7166
imp 7167 89
imp 7168 89
imp 7059 7169
imp 7170 89
imp 7171 89
imp 252 7172
imp 7173 89
imp 7174 89
all 7175
imp 7176 89
imp 7177 89
all 7178
imp 7179 89
imp 1613 7180
spec 7181 1 2659
mp 1269 7182 2659
mp 7051 7156 7183
subst 6893 6894 6895 7014 7184
subst 6828 6829 153 6863 7185
intro 7186
mp 6688 2659 2659
intro 7188
intro 7189
mp 6690 2659 7190
intro 7191
dne 7192
mp 6688 7187 7193
intro 7194
mp 1269 2659 2659
intro 7196
intro 7197
mp 6690 2659 7198
intro 7199
dne 7200
mp 1269 7195 7201
intro 7202
mp 6691 7203 2659
mp 6792 2659 7204
intro 7205
gen 7206
mp 6693 6755 7207
intro 7208
dne 7209
intro 7210
gen 7211
intro 7212
gen 7213
mp 6557 6687 7214
intro 7215
gen 7216
gen 7217
gen 7218
mp 1153 6502 7219
intro 7220
imp 4356 1004
all 7222
all 7223
= 639 4365
imp 7225 89
all 7226
imp 7227 89
+ 4370 132
= 17 7229
imp 7230 89
all 7231
imp 7232 89
imp 7233 89
imp 7228 7234
imp 7235 89
imp 7236 89
imp 7224 7237
imp 7238 89
imp 7239 89
imp 252 7240
imp 7241 89
imp 7242 89
all 7243
imp 7244 89
imp 7245 89
all 7246
imp 7247 89
imp 7224 6709
imp 7249 89
imp 7250 89
imp 252 7251
imp 7252 89
imp 7253 89
all 7254
imp 7255 89
imp 7256 89
all 7257
imp 7258 89
imp 7259 109
imp 7248 7260
all 7261
all 7262
imp 1074 7263
all 7264
= 639 239
imp 7266 89
all 7267
imp 7268 89
+ 244 132
= 17 7270
imp 7271 89
all 7272
imp 7273 89
imp 7274 89
imp 7269 7275
imp 7276 89
imp 7277 89
imp 3373 7278
imp 7279 89
imp 7280 89
imp 252 7281
imp 7282 89
imp 7283 89
all 7284
imp 7285 89
imp 7286 89
all 7287
imp 7288 89
imp 3384 109
imp 7289 7290
all 7291
all 7292
ind 1074
mp 3384 3401 2659
subst 3074 1 51 7295 3083
spec 3399 5 3400
mp 7289 7297 2659
subst 3053 51 1 7296 7298
intro 7299
intro 7300
gen 7301
gen 7302
mp 7293 7294 7303
= 17 4842
imp 7305 89
imp 1530 7306
imp 7307 89
imp 7308 89
all 7309
imp 4292 1092
all 7311
all 7312
imp 7313 4312
imp 7314 89
imp 7315 89
imp 252 7316
imp 7317 89
imp 7318 89
all 7319
imp 7320 89
imp 7321 89
all 7322
imp 7323 89
imp 1313 6689
imp 7325 89
imp 7326 89
all 7327
imp 7328 89
imp 7324 7329
imp 870 1255
all 7331
all 7332
imp 7333 973
imp 7334 89
imp 7335 89
imp 252 7336
imp 7337 89
imp 7338 89
all 7339
imp 7340 89
imp 7341 89
all 7342
imp 7343 89
imp 1664 6722
imp 7345 89
imp 7346 89
all 7347
imp 7348 89
imp 7344 7349
all 7350
spec 1045 117 2659
spec 7351 17 7352
spec 7330 5 7353
mp 7248 7354 2659
= 17 5968
imp 7356 89
imp 1313 7357
imp 7358 89
imp 7359 89
all 7360
= 639 4298
imp 7362 89
all 7363
imp 7364 89
+ 4303 132
= 17 7366
imp 7367 89
all 7368
imp 7369 89
imp 7370 89
imp 7365 7371
imp 7372 89
imp 7373 89
imp 7313 7374
imp 7375 89
imp 7376 89
imp 252 7377
imp 7378 89
imp 7379 89
all 7380
imp 7381 89
imp 7382 89
all 7383
imp 7384 89
imp 4237 1255
all 7386
all 7387
imp 7388 4257
imp 7389 89
imp 7390 89
imp 252 7391
imp 7392 89
imp 7393 89
all 7394
imp 7395 89
imp 7396 89
all 7397
imp 7398 89
imp 1744 6722
imp 7400 89
imp 7401 89
all 7402
imp 7403 89
imp 7399 7404
spec 6751 117 6752
spec 7405 5 7406
mp 7385 7407 2659
= 117 17
= 132 1
* 17 589
= 7411 1
mp 7356 2659 2659
intro 7413
intro 7414
mp 7358 2659 7415
intro 7416
dne 7417
refl 17
law 7419
subst 1510 17 5968 7418 7420
= 7411 4391
imp 1285 5331
imp 7423 89
imp 7424 89
imp 252 7425
imp 7426 89
imp 7427 89
all 7428
imp 7429 89
imp 7430 89
all 7431
imp 7432 89
= 1772 1719
imp 7434 89
all 7435
imp 7436 89
+ 1724 272
= 17 7438
imp 7439 89
all 7440
imp 7441 89
imp 7442 89
imp 7437 7443
imp 7444 89
imp 7445 89
imp 1716 7446
imp 7447 89
imp 7448 89
imp 252 7449
imp 7450 89
imp 7451 89
all 7452
imp 7453 89
imp 7454 89
all 7455
imp 7456 89
imp 1744 3053
imp 7457 7458
imp 1908 109
imp 2752 7460
all 7461
spec 7462 5 2659
spec 7459 1 7463
= 117 273
imp 7465 89
imp 7433 7466
mp 7433 2659 2659
intro 7468
intro 7469
mp 7467 2659 7470
intro 7471
dne 7472
mp 7433 7464 7473
mp 1313 2659 2659
intro 7475
intro 7476
mp 7358 2659 7477
intro 7478
dne 7479
mp 1313 7474 7480
refl 273
law 7482
subst 7422 5 1 7481 7483
subst 7412 5968 17 7421 7484
mp 7465 2659 2659
intro 7486
intro 7487
mp 7467 2659 7488
intro 7489
dne 7490
subst 7410 273 17 7485 7491
mp 7409 2659 7492
intro 7493
gen 7494
mp 7361 7408 7495
intro 7496
dne 7497
mp 37 2659 7498
intro 7499
gen 7500
mp 7310 7355 7501
intro 7502
dne 7503
intro 7504
intro 7505
gen 7506
gen 7507
intro 7508
gen 7509
mp 7265 7304 7510
gen 7511
mp 1076 7221 7512
intro 7513
imp 7310 89
= 117 5968
imp 7516 89
imp 1313 7517
imp 7518 89
imp 7519 89
all 7520
imp 7521 89
* 640 17
s 7523
= 7 7524
imp 7525 89
all 7526
imp 7527 89
* 1 7524
+ 7529 5
= 117 7530
imp 7531 89
all 7532
imp 7533 89
imp 7534 89
imp 7528 7535
imp 7536 89
imp 7537 89
all 7538
= 272 264
imp 7540 89
all 7541
imp 7542 89
imp 7543 89
imp 262 7544
imp 7545 89
imp 7546 89
all 7547
imp 7548 89
all 7549
spec 413 5 2659
spec 7550 1 7551
spec 411 117 7552
= 132 4391
imp 7554 89
imp 1744 7555
imp 7556 89
imp 7557 89
all 7558
imp 7559 89
spec 7558 1 2659
= 132 245
imp 7562 89
all 7563
imp 7564 89
imp 7565 89
imp 243 7566
imp 7567 89
= 589 264
imp 7569 89
all 7570
imp 7571 89
imp 7572 89
imp 262 7573
imp 7574 89
= 589 1084
imp 7576 89
all 7577
imp 7578 89
imp 7579 89
imp 1083 7580
imp 7581 89
imp 7575 7582
imp 1157 7583
all 7584
all 7585
= 174 1162
imp 7587 89
all 7588
imp 7589 89
+ 1167 17
= 132 7591
imp 7592 89
all 7593
imp 7594 89
imp 7595 89
imp 7590 7596
imp 7597 89
imp 7598 89
imp 7586 7599
imp 7600 89
imp 7601 89
imp 7568 7602
imp 7603 89
imp 7604 89
all 7605
imp 7606 89
spec 1311 17 2659
= 237 4012
imp 7609 89
all 7610
imp 7611 89
* 1 4012
+ 7613 51
= 117 7614
imp 7615 89
all 7616
imp 7617 89
imp 7618 89
imp 7612 7619
imp 7620 89
* 276 132
s 7622
= 991 7623
imp 7624 89
all 7625
imp 7626 89
* 1 7623
+ 7628 989
= 272 7629
imp 7630 89
all 7631
imp 7632 89
imp 7633 89
imp 7627 7634
imp 7635 89
imp 824 7636
imp 988 7637
all 7638
all 7639
imp 7640 7538
imp 7641 89
imp 7642 89
imp 7621 7643
imp 7644 89
spec 7605 5 2659
mp 7621 2659 2659
= 742 1717
imp 7648 89
all 7649
imp 7650 89
= 7 461
imp 7652 89
all 7653
imp 7654 89
* 1 461
+ 7656 5
= 589 7657
imp 7658 89
all 7659
imp 7660 89
imp 7661 89
imp 7655 7662
imp 7663 89
s 376
* 7665 272
s 7666
= 1079 7667
imp 7668 89
all 7669
imp 7670 89
* 1 7667
+ 7672 1077
= 589 7673
imp 7674 89
all 7675
imp 7676 89
imp 7677 89
imp 7671 7678
imp 7679 89
imp 7664 7680
imp 7651 7681
* 276 589
s 7683
= 1242 7684
imp 7685 89
all 7686
imp 7687 89
* 1 7684
+ 7689 1240
= 596 7690
imp 7691 89
all 7692
imp 7693 89
imp 7694 89
imp 7688 7695
imp 7696 89
imp 605 7697
imp 4237 7698
all 7699
spec 7700 5 2659
spec 7682 1 7701
= 1848 1286
imp 7703 89
all 7704
imp 7705 89
= 742 767
imp 7707 89
all 7708
imp 7709 89
= 2027 5
imp 7711 89
all 7712
imp 7713 89
imp 7714 3851
imp 7710 7715
= 639 17
imp 7717 89
all 7718
imp 7719 89
= 639 5
imp 7721 89
all 7722
imp 7723 89
imp 113 7724
imp 7720 7725
all 7726
spec 130 6 2659
spec 7727 589 7728
spec 7716 866 7729
mp 988 7730 2659
spec 107 589 2659
mp 7706 7731 7732
mp 4356 7702 7733
mp 824 7734 2659
intro 7735
intro 7736
gen 7737
gen 7738
mp 7640 2659 7739
mp 7537 7740 2659
intro 7741
mp 7642 7647 7742
intro 7743
mp 7645 7646 7744
intro 7745
mp 7607 7608 7746
intro 7747
mp 1313 2659 7748
* 4363 17
s 7750
= 916 7751
imp 7752 89
all 7753
imp 7754 89
* 1 7751
+ 7756 914
= 117 7757
imp 7758 89
all 7759
imp 7760 89
imp 7761 89
imp 7755 7762
imp 7763 89
= 639 7751
imp 7765 89
all 7766
imp 7767 89
+ 7756 132
= 117 7769
imp 7770 89
all 7771
imp 7772 89
imp 7773 89
imp 7768 7774
imp 7775 89
* 4296 117
s 7777
= 1772 7778
imp 7779 89
all 7780
imp 7781 89
* 1 7778
+ 7783 272
= 132 7784
imp 7785 89
all 7786
imp 7787 89
imp 7788 89
imp 7782 7789
imp 7790 89
= 7 7778
imp 7792 89
all 7793
imp 7794 89
+ 7783 5
= 132 7796
imp 7797 89
all 7798
imp 7799 89
imp 7800 89
imp 7795 7801
imp 7802 89
imp 7803 7410
imp 7791 7804
* 4241 132
s 7806
= 174 7807
imp 7808 89
all 7809
imp 7810 89
* 1 7807
+ 7812 17
= 272 7813
imp 7814 89
all 7815
imp 7816 89
imp 7817 89
imp 7811 7818
imp 7819 89
= 7 7807
imp 7821 89
all 7822
imp 7823 89
+ 7812 5
= 272 7825
imp 7826 89
all 7827
imp 7828 89
imp 7829 89
imp 7824 7830
imp 7831 89
imp 7832 109
imp 7820 7833
all 7834
= 174 461
imp 7836 89
all 7837
imp 7838 89
+ 7656 17
= 589 7840
imp 7841 89
all 7842
imp 7843 89
imp 7844 89
imp 7839 7845
imp 7846 89
imp 7664 109
imp 7847 7848
all 7849
all 7850
= 596 539
imp 7852 89
all 7853
imp 7854 89
imp 7855 89
imp 537 7856
imp 7857 89
= 596 694
imp 7859 89
all 7860
imp 7861 89
imp 7862 89
imp 693 7863
imp 7864 89
imp 7865 109
imp 7858 7866
all 7867
all 7868
all 7869
spec 707 17 2659
spec 7870 5 7871
spec 7851 638 7872
spec 7835 117 7873
spec 7805 5968 7874
mp 7776 7875 2659
= 1772 640
imp 7877 89
all 7878
imp 7879 89
= 1947 866
imp 7881 89
all 7882
imp 7883 89
* 866 117
s 7885
= 7 7886
imp 7887 89
all 7888
imp 7889 89
* 1 7886
+ 7891 5
= 132 7892
imp 7893 89
all 7894
imp 7895 89
imp 7896 89
imp 7890 7897
imp 7898 89
= 837 7778
imp 7900 89
all 7901
imp 7902 89
+ 7783 835
= 132 7904
imp 7905 89
all 7906
imp 7907 89
imp 7908 89
imp 7903 7909
imp 7910 89
imp 7899 7911
imp 7884 7912
imp 4356 7637
all 7914
spec 7915 132 2659
spec 7913 1 7916
spec 97 638 2659
mp 7880 7917 7918
mp 7537 7919 2659
mp 7764 7876 7920
mp 7516 7749 7921
intro 7922
mp 7519 7561 7923
intro 7924
mp 7560 2659 7925
intro 7926
gen 7927
mp 7539 7553 7928
intro 7929
dne 7930
intro 7931
mp 972 2659 2659
intro 7933
intro 7934
mp 974 2659 7935
intro 7936
dne 7937
mp 972 7932 7938
intro 7939
mp 873 2659 2659
intro 7941
intro 7942
mp 974 2659 7943
intro 7944
dne 7945
mp 873 7940 7946
intro 7947
mp 975 2659 2659
intro 7949
intro 7950
mp 977 2659 7951
intro 7952
dne 7953
mp 975 7948 7954
intro 7955
mp 252 2659 2659
intro 7957
intro 7958
mp 977 2659 7959
intro 7960
dne 7961
mp 252 7956 7962
intro 7963
mp 978 7964 2659
mp 7522 2659 7965
intro 7966
gen 7967
mp 980 2659 7968
intro 7969
dne 7970
mp 7515 2659 7971
intro 7972
gen 7973
mp 983 2659 7974
intro 7975
dne 7976
intro 7977
gen 7978
gen 7979
gen 7980
mp 1046 7514 7981
intro 7982
= 5 51
= 17 51
= 639 4012
imp 7986 89
all 7987
imp 7988 89
+ 7613 132
= 117 7990
imp 7991 89
all 7992
imp 7993 89
imp 7994 89
imp 7989 7995
imp 7996 89
= 7 4012
imp 7998 89
all 7999
imp 8000 89
+ 7613 5
= 117 8002
imp 8003 89
all 8004
imp 8005 89
imp 8006 89
imp 8001 8007
imp 8008 89
= 117 1
imp 8009 8010
imp 7997 8011
= 174 4090
imp 8013 89
all 8014
imp 8015 89
* 1 4090
+ 8017 17
= 132 8018
imp 8019 89
all 8020
imp 8021 89
imp 8022 89
imp 8016 8023
imp 8024 89
= 7 4090
imp 8026 89
all 8027
imp 8028 89
+ 8017 5
= 132 8030
imp 8031 89
all 8032
imp 8033 89
imp 8034 89
imp 8029 8035
imp 8036 89
imp 8037 109
imp 8025 8038
all 8039
= 589 539
imp 8041 89
all 8042
imp 8043 89
imp 8044 89
imp 537 8045
imp 8046 89
= 589 694
imp 8048 89
all 8049
imp 8050 89
imp 8051 89
imp 693 8052
imp 8053 89
imp 8054 109
imp 8047 8055
all 8056
all 8057
all 8058
spec 707 5 2659
spec 8059 1 8060
spec 705 0 8061
spec 8040 17 8062
spec 8012 51 8063
mp 944 8064 2659
mp 252 8065 2659
intro 8066
mp 944 2659 2659
intro 8068
intro 8069
mp 946 2659 8070
intro 8071
dne 8072
mp 944 8067 8073
intro 8074
mp 932 2659 2659
intro 8076
intro 8077
mp 946 2659 8078
intro 8079
dne 8080
mp 932 8075 8081
intro 8082
mp 947 2659 2659
intro 8084
intro 8085
mp 949 2659 8086
intro 8087
dne 8088
mp 947 8083 8089
intro 8090
mp 949 2659 7959
intro 8092
dne 8093
mp 252 8091 8094
intro 8095
mp 950 8096 2659
mp 7985 2659 8097
intro 8098
gen 8099
mp 952 2659 8100
intro 8101
dne 8102
mp 7984 2659 8103
intro 8104
gen 8105
mp 955 2659 8106
intro 8107
dne 8108
intro 8109
gen 8110
gen 8111
mp 960 7983 8112
intro 8113
imp 984 89
all 8115
imp 8116 89
imp 911 8117
all 8118
imp 956 89
all 8120
imp 8121 89
ind 911
spec 8120 51 2659
spec 307 1 2659
mp 307 8124 8125
intro 8126
mp 8122 8123 8127
imp 7259 89
all 8129
imp 8130 89
spec 8129 1369 2659
* 117 589
s 8133
+ 8134 1
= 8135 4365
imp 8136 89
all 8137
imp 8138 89
+ 4370 8133
= 17 8140
imp 8141 89
all 8142
imp 8143 89
imp 8144 89
imp 8139 8145
imp 8146 89
imp 8147 89
imp 7224 8148
imp 8149 89
imp 8150 89
imp 252 8151
imp 8152 89
imp 8153 89
all 8154
imp 8155 89
imp 8156 89
all 8157
imp 8158 89
imp 1034 8159
* 117 596
s 8161
+ 8162 1
= 8163 879
imp 8164 89
all 8165
imp 8166 89
+ 884 8161
= 17 8168
imp 8169 89
all 8170
imp 8171 89
imp 8172 89
imp 8167 8173
imp 8174 89
imp 8175 89
imp 6505 8176
imp 8177 89
imp 8178 89
imp 252 8179
imp 8180 89
imp 8181 89
all 8182
imp 8183 89
imp 8184 89
all 8185
imp 8186 89
imp 1106 8187
all 8188
spec 907 17 2659
spec 8189 5 8190
spec 8160 1 8191
mp 865 8192 2659
mp 904 8132 8193
intro 8194
mp 8131 2659 8195
intro 8196
gen 8197
mp 910 2659 8198
intro 8199
dne 8200
intro 8201
gen 8202
mp 8119 8128 8203
gen 8204
mp 913 8114 8205
intro 8206
* 132 589
s 8208
+ 8209 1
= 8210 4365
imp 8211 89
all 8212
imp 8213 89
+ 4370 8208
= 17 8215
imp 8216 89
all 8217
imp 8218 89
imp 8219 89
imp 8214 8220
imp 8221 89
imp 8222 89
imp 7224 8223
imp 8224 89
imp 8225 89
imp 252 8226
imp 8227 89
imp 8228 89
all 8229
imp 8230 89
imp 8231 89
all 8232
imp 8233 89
* 272 596
s 8235
+ 8236 1
= 8237 4298
imp 8238 89
all 8239
imp 8240 89
+ 4303 8235
= 17 8242
imp 8243 89
all 8244
imp 8245 89
imp 8246 89
imp 8241 8247
imp 8248 89
imp 8249 89
imp 7313 8250
imp 8251 89
imp 8252 89
imp 252 8253
imp 8254 89
imp 8255 89
all 8256
imp 8257 89
imp 8258 89
all 8259
imp 8260 89
= 7 458
imp 8262 89
all 8263
imp 8264 89
* 1 458
+ 8266 5
= 589 8267
imp 8268 89
all 8269
imp 8270 89
imp 8271 89
imp 8265 8272
imp 8273 89
imp 8274 271
imp 4292 8275
all 8276
all 8277
imp 8278 89
imp 8249 8279
imp 8280 89
imp 8281 89
all 8282
imp 8283 89
imp 8284 89
all 8285
imp 605 271
imp 4237 8287
all 8288
all 8289
imp 8290 89
imp 4256 8291
imp 8292 89
imp 8293 89
all 8294
imp 8295 89
imp 8296 89
all 8297
imp 8298 89
= 800 769
imp 8300 89
all 8301
imp 8302 89
imp 8303 89
imp 766 8304
imp 8305 89
imp 8306 271
imp 760 8307
all 8308
all 8309
imp 8310 89
imp 756 8311
imp 8312 89
imp 8313 89
all 8314
imp 8315 89
imp 8316 89
all 8317
imp 8318 89
all 8319
all 8320
spec 792 5 2659
spec 8321 1 8322
spec 790 376 8323
spec 8299 4835 8324
* 589 767
s 8326
+ 8327 1
= 8328 4243
imp 8329 89
all 8330
imp 8331 89
+ 4248 8326
= 17 8333
imp 8334 89
all 8335
imp 8336 89
imp 8337 89
imp 8332 8338
imp 8339 89
imp 8340 89
imp 7388 8341
imp 8342 89
imp 8343 89
imp 252 8344
imp 8345 89
imp 8346 89
all 8347
imp 8348 89
imp 8349 89
all 8350
imp 8351 89
imp 5638 1599
all 8353
all 8354
* 596 800
s 8356
+ 8357 1
= 8358 5644
imp 8359 89
all 8360
imp 8361 89
+ 5649 8356
= 17 8363
imp 8364 89
all 8365
imp 8366 89
imp 8367 89
imp 8362 8368
imp 8369 89
imp 8370 89
imp 8355 8371
imp 8372 89
imp 8373 89
imp 252 8374
imp 8375 89
imp 8376 89
all 8377
imp 8378 89
imp 8379 89
all 8380
imp 8381 89
= 117 245
imp 8383 89
all 8384
imp 8385 89
imp 8386 89
imp 243 8387
imp 8388 89
= 272 1247
imp 8390 89
all 8391
imp 8392 89
imp 8393 89
imp 1246 8394
imp 8395 89
imp 7546 8396
imp 4237 8397
all 8398
all 8399
= 117 8333
imp 8401 89
all 8402
imp 8403 89
imp 8404 89
imp 8332 8405
imp 8406 89
imp 8407 89
imp 8400 8408
imp 8409 89
imp 8410 89
imp 8389 8411
imp 8412 89
imp 8413 89
all 8414
imp 8415 89
spec 8380 5 2659
spec 8414 1 2659
= 237 4090
imp 8419 89
all 8420
imp 8421 89
+ 8017 51
= 132 8423
imp 8424 89
all 8425
imp 8426 89
imp 8427 89
imp 8422 8428
imp 8429 89
= 309 866
imp 8431 89
all 8432
imp 8433 89
= 309 1286
imp 8435 89
all 8436
imp 8437 89
* 51 132
s 8439
= 7 8440
imp 8441 89
all 8442
imp 8443 89
* 1 8440
+ 8445 5
= 272 8446
imp 8447 89
all 8448
imp 8449 89
imp 8450 89
imp 8444 8451
imp 8452 89
imp 8453 8009
imp 8438 8454
spec 8277 0 2659
spec 8455 51 8456
spec 313 272 2659
mp 8434 8457 8458
mp 8430 8459 2659
mp 252 2659 8460
= 5 596
imp 8462 89
* 276 272
s 8464
= 1079 8465
imp 8466 89
all 8467
imp 8468 89
* 1 8465
+ 8470 1077
= 589 8471
imp 8472 89
all 8473
imp 8474 89
imp 8475 89
imp 8469 8476
imp 8477 89
+ 276 1
= 8479 1717
imp 8480 89
all 8481
imp 8482 89
+ 7665 1
= 8484 1881
imp 8485 89
all 8486
imp 8487 89
* 7665 589
s 8489
= 7 8490
imp 8491 89
all 8492
imp 8493 89
* 1 8490
+ 8495 5
= 596 8496
imp 8497 89
all 8498
imp 8499 89
imp 8500 89
imp 8494 8501
imp 8502 89
* 7665 132
s 8504
= 7 8505
imp 8506 89
all 8507
imp 8508 89
* 1 8505
+ 8510 5
= 272 8511
imp 8512 89
all 8513
imp 8514 89
imp 8515 89
imp 8509 8516
imp 8517 89
imp 8503 8518
imp 8488 8519
* 1 767
imp 776 8274
imp 5638 8522
all 8523
spec 8524 6 2659
spec 8520 8521 8525
= 8484 6
imp 8527 89
all 8528
imp 8529 89
imp 3851 8530
spec 180 6 2659
spec 8531 596 8532
mp 1157 8533 2659
mp 8483 8526 8534
= 742 800
imp 8536 89
all 8537
imp 8538 89
* 376 589
s 8540
= 7 8541
imp 8542 89
all 8543
imp 8544 89
* 1 8541
+ 8546 5
= 596 8547
imp 8548 89
all 8549
imp 8550 89
imp 8551 89
imp 8545 8552
imp 8553 89
= 1242 8490
imp 8555 89
all 8556
imp 8557 89
+ 8495 1240
= 596 8559
imp 8560 89
all 8561
imp 8562 89
imp 8563 89
imp 8558 8564
imp 8565 89
imp 8554 8566
imp 8539 8567
* 276 596
s 8569
= 1586 8570
imp 8571 89
all 8572
imp 8573 89
* 1 8570
+ 8575 1584
= 767 8576
imp 8577 89
all 8578
imp 8579 89
imp 8580 89
imp 8574 8581
imp 8582 89
imp 776 8583
imp 1713 8584
all 8585
spec 8586 5 2659
spec 8568 1 8587
mp 1157 8588 2659
all 8524
imp 5677 810
all 8591
all 8592
= 742 1881
imp 8594 89
all 8595
imp 8596 89
imp 701 8554
imp 8597 8598
imp 8593 8599
s 1861
= 174 8601
imp 8602 89
all 8603
imp 8604 89
* 173 800
s 8606
= 7 8607
imp 8608 89
all 8609
imp 8610 89
* 1 8607
+ 8612 5
= 1239 8613
imp 8614 89
all 8615
imp 8616 89
imp 8617 89
imp 8611 8618
imp 8619 89
imp 8620 776
imp 8605 8621
all 8622
all 8623
imp 8274 776
imp 5638 8625
imp 8624 8626
all 8627
* 173 1239
s 8629
= 7 8630
imp 8631 89
all 8632
imp 8633 89
* 1 8630
+ 8635 5
= 1583 8636
imp 8637 89
all 8638
imp 8639 89
imp 8640 89
imp 8634 8641
imp 8642 89
imp 8643 809
imp 588 8644
all 8645
all 8646
imp 605 809
imp 817 8648
imp 8647 8649
all 8650
all 8651
* 173 1583
s 8653
= 7 8654
imp 8655 89
all 8656
imp 8657 89
* 1 8654
+ 8659 5
= 1861 8660
imp 8661 89
all 8662
imp 8663 89
imp 8664 89
imp 8658 8665
imp 8666 89
= 1239 598
imp 8668 89
all 8669
imp 8670 89
imp 8671 89
imp 595 8672
imp 8673 89
imp 8667 8674
imp 588 8675
all 8676
all 8677
= 767 720
imp 8679 89
all 8680
imp 8681 89
imp 8682 89
imp 718 8683
imp 8684 89
imp 8685 8620
imp 817 8686
imp 8678 8687
all 8688
all 8689
all 8690
* 173 1861
s 8692
= 7 8693
imp 8694 89
all 8695
imp 8696 89
* 1 8693
+ 8698 5
= 2039 8699
imp 8700 89
all 8701
imp 8702 89
imp 8703 89
imp 8697 8704
imp 8705 89
imp 8706 605
imp 588 8707
all 8708
all 8709
imp 824 8643
imp 817 8711
imp 8710 8712
all 8713
all 8714
all 8715
all 8716
= 2232 802
imp 8718 89
all 8719
imp 8720 89
imp 8721 89
imp 799 8722
imp 8723 89
imp 8724 605
imp 588 8725
all 8726
all 8727
= 1861 598
imp 8729 89
all 8730
imp 8731 89
imp 8732 89
imp 595 8733
imp 8734 89
imp 824 8735
imp 817 8736
imp 8728 8737
all 8738
all 8739
all 8740
all 8741
all 8742
spec 833 272 2659
spec 8743 132 8744
spec 8717 117 8745
spec 8691 17 8746
spec 8652 1286 8747
spec 8628 5 8748
spec 8600 1 8749
mp 8590 8750 2659
mp 4292 8751 2659
mp 271 8752 2659
mp 8274 8589 8753
mp 8478 8535 8754
intro 8755
= 25 767
imp 8757 89
all 8758
imp 8759 89
imp 3053 89
imp 8761 3851
imp 126 8762
spec 215 5 2659
spec 8763 596 8764
spec 4738 596 4739
mp 4292 8766 2659
mp 8760 8765 8767
mp 8463 8768 2659
mp 1157 8756 8769
mp 1091 2659 8770
intro 8771
* 17 1239
s 8773
+ 8774 1
s 6
* 8776 132
s 8777
= 8775 8778
imp 8779 89
all 8780
imp 8781 89
* 1 8778
+ 8783 8773
= 272 8784
imp 8785 89
all 8786
imp 8787 89
imp 8788 89
imp 8782 8789
imp 8790 89
subst 5513 5 596 2659 5515
* 5681 132
s 8793
= 1242 8794
imp 8795 89
all 8796
imp 8797 89
* 1 8794
+ 8799 1240
= 272 8800
imp 8801 89
all 8802
imp 8803 89
imp 8804 89
imp 8798 8805
imp 8806 89
* 1717 117
s 8808
= 7 8809
imp 8810 89
all 8811
imp 8812 89
* 1 8809
+ 8814 5
= 132 8815
imp 8816 89
all 8817
imp 8818 89
imp 8819 89
imp 8813 8820
imp 8821 89
= 2125 8809
imp 8823 89
all 8824
imp 8825 89
+ 8814 596
= 132 8827
imp 8828 89
all 8829
imp 8830 89
imp 8831 89
imp 8826 8832
imp 8833 89
+ 1717 1
* 1881 132
s 8836
= 8835 8837
imp 8838 89
all 8839
imp 8840 89
* 1 8837
+ 8842 767
= 272 8843
imp 8844 89
all 8845
imp 8846 89
imp 8847 89
imp 8841 8848
imp 8849 89
= 7 8837
imp 8851 89
all 8852
imp 8853 89
+ 8842 5
= 272 8855
imp 8856 89
all 8857
imp 8858 89
imp 8859 89
imp 8854 8860
imp 8861 89
= 596 1
imp 8862 8863
imp 8850 8864
* 2059 272
s 8866
= 174 8867
imp 8868 89
all 8869
imp 8870 89
* 1 8867
+ 8872 17
= 589 8873
imp 8874 89
all 8875
imp 8876 89
imp 8877 89
imp 8871 8878
imp 8879 89
= 7 8867
imp 8881 89
all 8882
imp 8883 89
+ 8872 5
= 589 8885
imp 8886 89
all 8887
imp 8888 89
imp 8889 89
imp 8884 8890
imp 8891 89
imp 8892 109
imp 8880 8893
all 8894
= 174 8541
imp 8896 89
all 8897
imp 8898 89
+ 8546 17
= 596 8900
imp 8901 89
all 8902
imp 8903 89
imp 8904 89
imp 8899 8905
imp 8906 89
imp 8554 109
imp 8907 8908
all 8909
all 8910
= 767 539
imp 8912 89
all 8913
imp 8914 89
imp 8915 89
imp 537 8916
imp 8917 89
= 767 694
imp 8919 89
all 8920
imp 8921 89
imp 8922 89
imp 693 8923
imp 8924 89
imp 8925 109
imp 8918 8926
all 8927
all 8928
all 8929
spec 707 117 2659
spec 8930 17 8931
spec 8911 596 8932
spec 8895 589 8933
spec 8865 1 8934
* 1717 272
s 8936
= 2125 8937
imp 8938 89
all 8939
imp 8940 89
* 1 8937
+ 8942 596
= 589 8943
imp 8944 89
all 8945
imp 8946 89
imp 8947 89
imp 8941 8948
imp 8949 89
= 8835 1717
imp 8951 89
all 8952
imp 8953 89
+ 1881 1
= 8955 1881
imp 8956 89
all 8957
imp 8958 89
* 1881 589
s 8960
= 7 8961
imp 8962 89
all 8963
imp 8964 89
* 1 8961
+ 8966 5
= 596 8967
imp 8968 89
all 8969
imp 8970 89
imp 8971 89
imp 8965 8972
imp 8973 89
imp 8974 8862
imp 8959 8975
spec 8524 596 2659
spec 8976 589 8977
spec 97 1286 2659
mp 8954 8978 8979
mp 8950 8980 2659
mp 8834 8935 8981
= 174 502
imp 8983 89
all 8984
imp 8985 89
* 1 502
+ 8987 17
= 272 8988
imp 8989 89
all 8990
imp 8991 89
imp 8992 89
imp 8986 8993
imp 8994 89
subst 8995 5 596 2659 2659
mp 8822 8982 8996
subst 8807 589 1 8997 2659
subst 8791 596 5 8792 8998
mp 1091 2659 8999
intro 9000
mp 8463 8772 9001
intro 9002
dne 9003
intro 9004
intro 9005
gen 9006
gen 9007
mp 7313 2659 9008
mp 8249 9009 2659
intro 9010
mp 8252 8461 9011
intro 9012
mp 8255 8418 9013
intro 9014
mp 8416 8417 9015
intro 9016
intro 9017
mp 8278 2659 2659
intro 9019
intro 9020
mp 8280 2659 9021
intro 9022
dne 9023
mp 8278 9018 9024
intro 9025
mp 8249 2659 2659
intro 9027
intro 9028
mp 8280 2659 9029
intro 9030
dne 9031
mp 8249 9026 9032
intro 9033
mp 8281 9034 2659
mp 8382 2659 9035
intro 9036
gen 9037
mp 8283 2659 9038
intro 9039
dne 9040
mp 8352 2659 9041
intro 9042
gen 9043
mp 8286 8325 9044
intro 9045
dne 9046
intro 9047
mp 756 2659 2659
intro 9049
intro 9050
mp 855 2659 9051
intro 9052
dne 9053
mp 756 9048 9054
intro 9055
mp 853 2659 2659
intro 9057
intro 9058
mp 855 2659 9059
intro 9060
dne 9061
mp 853 9056 9062
intro 9063
mp 856 2659 2659
intro 9065
intro 9066
mp 858 2659 9067
intro 9068
dne 9069
mp 856 9064 9070
intro 9071
mp 858 2659 7959
intro 9073
dne 9074
mp 252 9072 9075
intro 9076
mp 859 9077 2659
mp 8261 2659 9078
intro 9079
gen 9080
mp 861 2659 9081
intro 9082
dne 9083
mp 8234 2659 9084
intro 9085
gen 9086
mp 864 2659 9087
intro 9088
dne 9089
intro 9090
gen 9091
gen 9092
gen 9093
mp 908 8207 9094
intro 9095
* 376 596
s 9097
= 7 9098
imp 9099 89
all 9100
imp 9101 89
* 1 9098
+ 9103 5
= 767 9104
imp 9105 89
all 9106
imp 9107 89
imp 9108 89
imp 9102 9109
imp 9110 89
imp 9111 89
all 9112
imp 809 89
all 9114
imp 9115 89
= 1239 264
imp 9117 89
all 9118
imp 9119 89
imp 9120 89
imp 262 9121
imp 9122 89
imp 9123 89
all 9124
imp 9125 89
all 9126
spec 413 589 2659
spec 9127 272 9128
spec 9116 5 9129
= 174 9098
imp 9131 89
all 9132
imp 9133 89
+ 9103 17
= 767 9135
imp 9136 89
all 9137
imp 9138 89
imp 9139 89
imp 9134 9140
imp 9141 89
* 638 767
s 9143
= 7 9144
imp 9145 89
all 9146
imp 9147 89
* 1 9144
+ 9149 5
= 800 9150
imp 9151 89
all 9152
imp 9153 89
imp 9154 89
imp 9148 9155
imp 9156 89
* 638 589
s 9158
= 174 9159
imp 9160 89
all 9161
imp 9162 89
* 1 9159
+ 9164 17
= 596 9165
imp 9166 89
all 9167
imp 9168 89
imp 9169 89
imp 9163 9170
imp 9171 89
= 7 9159
imp 9173 89
all 9174
imp 9175 89
+ 9164 5
= 596 9177
imp 9178 89
all 9179
imp 9180 89
imp 9181 89
imp 9176 9182
imp 9183 89
imp 9184 109
imp 9172 9185
* 640 596
s 9187
= 174 9188
imp 9189 89
all 9190
imp 9191 89
* 1 9188
+ 9193 17
= 767 9194
imp 9195 89
all 9196
imp 9197 89
imp 9198 89
imp 9192 9199
imp 9200 89
= 7 9188
imp 9202 89
all 9203
imp 9204 89
+ 9193 5
= 767 9206
imp 9207 89
all 9208
imp 9209 89
imp 9210 89
imp 9205 9211
imp 9212 89
imp 9213 109
imp 9201 9214
all 9215
* 376 767
s 9217
= 174 9218
imp 9219 89
all 9220
imp 9221 89
* 1 9218
+ 9223 17
= 800 9224
imp 9225 89
all 9226
imp 9227 89
imp 9228 89
imp 9222 9229
imp 9230 89
= 7 9218
imp 9232 89
all 9233
imp 9234 89
+ 9223 5
= 800 9236
imp 9237 89
all 9238
imp 9239 89
imp 9240 89
imp 9235 9241
imp 9242 89
imp 9243 109
imp 9231 9244
all 9245
all 9246
= 1239 539
imp 9248 89
all 9249
imp 9250 89
imp 9251 89
imp 537 9252
imp 9253 89
= 1239 694
imp 9255 89
all 9256
imp 9257 89
imp 9258 89
imp 693 9259
imp 9260 89
imp 9261 109
imp 9254 9262
all 9263
all 9264
all 9265
spec 707 272 2659
spec 9266 132 9267
spec 9247 17 9268
spec 9216 1 9269
spec 9186 5 9270
= 742 132
imp 9272 89
all 9273
imp 9274 89
= 639 272
imp 9276 89
all 9277
imp 9278 89
imp 9157 9184
imp 9279 9280
imp 760 8621
all 9282
spec 9283 17 2659
spec 9281 1 9284
mp 9275 9285 2659
mp 9111 9286 2659
mp 7664 9271 9287
mp 7847 9288 2659
subst 9157 1 5 9289 2659
mp 9142 2659 9290
intro 9291
gen 9292
mp 9113 9130 9293
intro 9294
dne 9295
intro 9296
intro 9297
intro 9298
gen 9299
gen 9300
gen 9301
gen 9302
gen 9303
gen 9304
gen 9305
mp 834 9096 9306
intro 9307
imp 441 361
imp 322 9309
all 9310
+ 272 17
+ 9312 1
= 9313 5
imp 9314 89
all 9315
imp 9316 89
imp 9317 89
imp 9311 9318
imp 9319 89
imp 9320 89
imp 322 9321
imp 9322 89
imp 9323 89
all 9324
+ 589 117
+ 9326 1
= 9327 5
imp 9328 89
all 9329
imp 9330 89
imp 9331 89
imp 364 9332
imp 9333 89
imp 9334 89
imp 322 9335
imp 9336 89
imp 9337 89
all 9338
imp 9339 89
spec 374 118 2659
spec 9340 5 9341
imp 809 271
imp 988 9343
all 9344
all 9345
imp 9346 89
imp 1058 9347
imp 9348 89
imp 9349 89
all 9350
imp 9351 89
imp 9352 89
all 9353
imp 9354 89
imp 776 727
imp 760 9356
all 9357
all 9358
imp 9359 89
all 9360
= 8 272
imp 9362 89
all 9363
imp 9364 89
imp 9365 361
imp 322 9366
all 9367
= 1577 5
imp 9369 89
all 9370
imp 9371 89
imp 809 727
imp 988 9373
all 9374
all 9375
imp 9376 89
all 9377
imp 9378 89
imp 9372 9379
imp 9368 9380
imp 322 9381
imp 8620 727
imp 588 9383
all 9384
all 9385
imp 9386 89
all 9387
imp 9388 89
imp 5740 9389
imp 364 9390
imp 322 9391
all 9392
= 1583 598
imp 9394 89
all 9395
imp 9396 89
imp 9397 89
imp 595 9398
imp 9399 89
imp 9400 727
imp 588 9401
all 9402
all 9403
imp 9404 89
all 9405
imp 9406 89
imp 7714 9407
imp 364 9408
imp 322 9409
all 9410
all 9411
spec 740 132 2659
spec 9412 117 9413
spec 9393 17 9414
spec 9382 1 9415
mp 322 9416 2659
mp 9311 9417 2659
= 1334 9312
imp 9419 89
all 9420
imp 9421 89
= 1577 9326
imp 9423 89
all 9424
imp 9425 89
imp 9331 9372
imp 9426 9427
imp 113 5740
imp 3639 9429
all 9430
spec 130 132 2659
spec 9431 6981 9432
spec 9428 1 9433
= 6981 6981
spec 9420 5 2659
refl 6981
law 9437
mp 9435 9436 9438
intro 9439
mp 9422 9434 9440
mp 9317 9441 2659
mp 2834 9418 9442
imp 8620 271
imp 1157 9444
all 9445
all 9446
imp 9447 89
imp 1784 9448
imp 9449 89
imp 9450 89
all 9451
imp 9452 89
imp 9453 89
all 9454
imp 9455 89
s 4766
= 639 9457
imp 9458 89
all 9459
imp 9460 89
* 1 9457
+ 9462 132
= 5 9463
imp 9464 89
all 9465
imp 9466 89
imp 9467 89
imp 9461 9468
imp 9469 89
= 132 8267
imp 9471 89
all 9472
imp 9473 89
imp 9474 89
imp 8265 9475
imp 9476 89
= 117 8267
imp 9478 89
all 9479
imp 9480 89
imp 9481 89
imp 8265 9482
imp 9483 89
imp 9477 9484
imp 988 9485
all 9486
all 9487
imp 9488 89
imp 9470 9489
imp 9490 89
imp 9491 89
all 9492
imp 9365 493
imp 322 9494
all 9495
= 8 589
imp 9497 89
all 9498
imp 9499 89
imp 9500 574
imp 322 9501
all 9502
* 866 132
s 9504
= 174 9505
imp 9506 89
all 9507
imp 9508 89
* 1 9505
+ 9510 17
= 5 9511
imp 9512 89
all 9513
imp 9514 89
imp 9515 89
imp 9509 9516
imp 9517 89
= 272 598
imp 9519 89
all 9520
imp 9521 89
imp 9522 89
imp 595 9523
imp 9524 89
imp 9525 612
imp 1157 9526
all 9527
all 9528
imp 9529 89
imp 9518 9530
imp 9531 89
imp 9532 89
all 9533
imp 9534 89
imp 357 9535
imp 9503 9536
imp 570 9537
imp 357 445
imp 322 9539
all 9540
= 5 7840
imp 9542 89
all 9543
imp 9544 89
imp 9545 89
imp 7839 9546
imp 9547 89
= 589 769
imp 9549 89
all 9550
imp 9551 89
imp 9552 89
imp 766 9553
imp 9554 89
= 117 769
imp 9556 89
all 9557
imp 9558 89
imp 9559 89
imp 766 9560
imp 9561 89
imp 9555 9562
imp 588 9563
all 9564
all 9565
imp 9566 89
imp 9548 9567
imp 9568 89
imp 9569 89
all 9570
imp 9571 89
imp 441 9572
imp 9541 9573
imp 437 9574
all 9575
spec 628 1 2659
spec 627 5 9577
spec 9576 117 9578
spec 9538 17 9579
mp 318 9580 2659
mp 9496 9581 2659
= 9327 17
imp 9583 89
all 9584
imp 9585 89
= 118 9326
imp 9587 89
all 9588
imp 9589 89
+ 596 132
= 133 9591
imp 9592 89
all 9593
imp 9594 89
+ 9591 1
= 9596 5
imp 9597 89
all 9598
imp 9599 89
imp 9600 712
imp 9595 9601
= 1334 17
imp 9603 89
all 9604
imp 9605 89
imp 113 2834
imp 9606 9607
all 9608
spec 130 17 2659
spec 9609 9312 9610
spec 9602 5 9611
+ 17 272
= 9613 9312
spec 9588 272 2659
spec 6933 272 6934
mp 9614 9615 9616
intro 9617
mp 9590 9612 9618
mp 9586 9619 2659
mp 122 9582 9620
imp 8643 271
imp 1282 9622
all 9623
all 9624
imp 9625 89
imp 1959 9626
imp 9627 89
imp 9628 89
all 9629
imp 9630 89
imp 9631 89
all 9632
imp 9633 89
spec 9632 1 2659
imp 809 9484
imp 988 9636
all 9637
all 9638
imp 9639 89
imp 9470 9640
imp 9641 89
spec 9451 17 2659
mp 9470 2659 2659
= 272 8547
imp 9645 89
all 9646
imp 9647 89
imp 9648 89
imp 8545 9649
imp 9650 89
= 132 8547
imp 9652 89
all 9653
imp 9654 89
imp 9655 89
imp 8545 9656
imp 9657 89
imp 9651 9658
imp 7710 9659
= 272 769
imp 9661 89
all 9662
imp 9663 89
imp 9664 89
imp 766 9665
imp 9666 89
imp 9555 9667
imp 1282 9668
all 9669
spec 9670 5 2659
spec 9660 1 9671
mp 988 9672 2659
* 376 800
s 9674
= 7 9675
imp 9676 89
all 9677
imp 9678 89
* 1 9675
+ 9680 5
= 1239 9681
imp 9682 89
all 9683
imp 9684 89
imp 9685 89
imp 9679 9686
imp 9687 89
imp 9688 9651
imp 7710 9689
imp 8643 9555
imp 1282 9691
all 9692
spec 9693 5 2659
spec 9690 1 9694
mp 988 9695 2659
mp 809 9696 2659
mp 9477 9673 9697
intro 9698
intro 9699
gen 9700
gen 9701
mp 9639 9644 9702
intro 9703
mp 9642 9643 9704
intro 9705
mp 9453 9635 9706
intro 9707
intro 9708
mp 9488 2659 2659
intro 9710
intro 9711
mp 9490 2659 9712
intro 9713
dne 9714
mp 9488 9709 9715
intro 9716
intro 9644
intro 9718
mp 9490 2659 9719
intro 9720
dne 9721
mp 9470 9717 9722
intro 9723
mp 9491 9724 2659
mp 9634 2659 9725
intro 9726
gen 9727
mp 9493 9621 9728
intro 9729
dne 9730
mp 9456 2659 9731
intro 9732
gen 9733
mp 9361 9443 9734
intro 9735
dne 9736
intro 9737
mp 9317 2659 2659
intro 9739
intro 9740
mp 9319 2659 9741
intro 9742
dne 9743
mp 9317 9738 9744
intro 9745
mp 9311 2659 2659
intro 9747
intro 9748
mp 9319 2659 9749
intro 9750
dne 9751
mp 9311 9746 9752
intro 9753
mp 9320 2659 2659
intro 9755
intro 9756
mp 9322 2659 9757
intro 9758
dne 9759
mp 9320 9754 9760
intro 9761
mp 322 2659 2659
intro 9763
intro 9764
mp 9322 2659 9765
intro 9766
dne 9767
mp 322 9762 9768
intro 9769
mp 9323 9770 2659
mp 9355 2659 9771
intro 9772
gen 9773
mp 9325 9342 9774
intro 9775
dne 9776
gen 9777
gen 9778
gen 9779
gen 9780
mp 793 9308 9781
intro 9782
= 174 132
imp 9784 89
all 9785
imp 9786 89
imp 776 9484
imp 9787 9788
all 9789
all 9790
imp 9791 89
all 9792
imp 9793 89
imp 357 9794
all 9795
= 25 17
imp 9797 89
all 9798
imp 9799 89
spec 9795 5 2659
spec 97 5 2659
mp 9800 9801 9802
intro 9803
= 174 638
imp 9805 89
all 9806
imp 9807 89
imp 9808 9788
all 9809
all 9810
imp 9811 89
all 9812
imp 9813 89
imp 500 9814
imp 9795 9815
all 9816
= 2 17
imp 9818 89
all 9819
imp 9820 89
imp 256 728
all 9822
all 9823
imp 9824 89
all 9825
imp 9826 89
imp 9821 9827
ind 9795
= 0 264
imp 9830 89
all 9831
imp 9832 89
imp 9833 89
imp 262 9834
imp 9835 89
imp 8274 9836
imp 256 9837
all 9838
all 9839
spec 9825 0 2659
= 174 17
imp 9842 89
all 9843
imp 9844 89
spec 186 5 2659
= 742 0
imp 9847 89
all 9848
imp 9849 89
imp 102 3851
imp 9850 9851
spec 7727 0 7728
spec 9852 5 9853
mp 256 9854 2659
spec 102 5 2659
mp 9821 9855 9856
mp 9845 9846 9857
intro 9858
dne 9859
intro 9860
intro 9861
gen 9862
gen 9863
mp 9840 9841 9864
intro 9865
intro 9866
mp 9828 9829 9867
mp 357 2659 2659
= 174 640
imp 9870 89
all 9871
imp 9872 89
imp 809 612
imp 9873 9874
all 9875
all 9876
imp 9877 89
all 9878
imp 9879 89
imp 8554 89
all 9881
imp 776 89
all 9883
imp 9884 89
= 800 264
imp 9886 89
all 9887
imp 9888 89
imp 9889 89
imp 262 9890
imp 9891 89
imp 9892 89
all 9893
imp 9894 89
all 9895
spec 413 272 2659
spec 9896 132 9897
spec 9885 5 9898
imp 8620 9562
imp 870 9900
all 9901
all 9902
imp 9903 89
all 9904
imp 9905 89
* 638 272
s 9907
= 174 9908
imp 9909 89
all 9910
imp 9911 89
* 1 9908
+ 9913 17
= 5 9914
imp 9915 89
all 9916
imp 9917 89
imp 9918 89
imp 9912 9919
imp 9920 89
imp 9667 9562
imp 760 9922
all 9923
all 9924
imp 9925 89
imp 9921 9926
imp 9927 89
imp 9928 89
all 9929
= 309 272
imp 9931 89
all 9932
imp 9933 89
imp 9365 1569
imp 322 9935
all 9936
* 640 589
s 9938
= 174 9939
imp 9940 89
all 9941
imp 9942 89
* 1 9939
+ 9944 17
= 5 9945
imp 9946 89
all 9947
imp 9948 89
imp 9949 89
imp 9943 9950
imp 9951 89
= 589 802
imp 9953 89
all 9954
imp 9955 89
imp 9956 89
imp 799 9957
imp 9958 89
= 117 802
imp 9960 89
all 9961
imp 9962 89
imp 9963 89
imp 799 9964
imp 9965 89
imp 9959 9966
imp 988 9967
all 9968
all 9969
imp 9970 89
imp 9952 9971
imp 9972 89
imp 9973 89
all 9974
imp 9975 89
imp 9365 9976
imp 9937 9977
imp 9934 9978
= 309 589
imp 9980 89
all 9981
imp 9982 89
imp 357 1840
imp 322 9984
all 9985
= 5 9135
imp 9987 89
all 9988
imp 9989 89
imp 9990 89
imp 9134 9991
imp 9992 89
= 596 8613
imp 9994 89
all 9995
imp 9996 89
imp 9997 89
imp 8611 9998
imp 9999 89
= 117 8613
imp 10001 89
all 10002
imp 10003 89
imp 10004 89
imp 8611 10005
imp 10006 89
imp 10000 10007
imp 588 10008
all 10009
all 10010
imp 10011 89
imp 9993 10012
imp 10013 89
imp 10014 89
all 10015
imp 10016 89
imp 9500 10017
imp 9986 10018
imp 9983 10019
all 10020
= 767 598
imp 10022 89
all 10023
imp 10024 89
imp 10025 89
imp 595 10026
imp 10027 89
imp 10028 612
imp 588 10029
all 10030
all 10031
imp 10032 89
imp 584 10033
imp 10034 89
imp 10035 89
all 10036
imp 10037 89
imp 357 10038
imp 577 10039
imp 570 10040
all 10041
all 10042
spec 628 5 2659
spec 10043 117 10044
spec 10021 17 10045
spec 9979 1 10046
mp 437 10047 2659
= 8 596
imp 10049 89
all 10050
imp 10051 89
imp 10052 1569
imp 322 10053
spec 10054 1 2659
mp 322 10055 2659
= 133 589
imp 10057 89
all 10058
imp 10059 89
= 25 272
imp 10061 89
all 10062
imp 10063 89
imp 2834 113
imp 10064 10065
spec 130 1 2659
spec 129 117 10067
spec 10066 272 10068
mp 441 10069 2659
mp 10060 10070 2659
mp 9500 10056 10071
intro 10072
intro 10073
gen 10074
mp 448 10048 10075
= 1848 132
imp 10077 89
all 10078
imp 10079 89
imp 7714 113
imp 8760 10081
spec 129 589 10067
spec 10082 117 10083
* 638 596
s 10085
= 7 10086
imp 10087 89
all 10088
imp 10089 89
* 1 10086
+ 10091 5
= 767 10092
imp 10093 89
all 10094
imp 10095 89
imp 10096 89
imp 10090 10097
imp 10098 89
= 8 767
imp 10100 89
all 10101
imp 10102 89
imp 10099 10103
= 8 800
imp 10105 89
all 10106
imp 10107 89
imp 809 10108
all 10109
= 8 1239
imp 10111 89
all 10112
imp 10113 89
imp 9123 10114
all 10115
all 10116
spec 633 589 2659
spec 10117 272 10118
spec 10110 17 10119
spec 10104 1 10120
mp 8554 10121 2659
mp 10052 10084 10122
mp 10080 10123 2659
mp 441 10076 10124
imp 8643 9966
imp 4356 10126
all 10127
all 10128
imp 10129 89
all 10130
imp 10131 89
spec 10130 1 2659
= 5 272
imp 10134 89
= 742 596
imp 10136 89
all 10137
imp 10138 89
= 589 9236
imp 10140 89
all 10141
imp 10142 89
imp 10143 89
imp 9235 10144
imp 10145 89
= 132 9236
imp 10147 89
all 10148
imp 10149 89
imp 10150 89
imp 9235 10151
imp 10152 89
imp 10146 10153
imp 10139 10154
= 272 8613
imp 10156 89
all 10157
imp 10158 89
imp 10159 89
imp 8611 10160
imp 10161 89
imp 10000 10162
imp 1157 10163
all 10164
spec 10165 5 2659
spec 10155 1 10166
mp 760 10167 2659
* 376 1239
s 10169
= 7 10170
imp 10171 89
all 10172
imp 10173 89
* 1 10170
+ 10175 5
= 1583 10176
imp 10177 89
all 10178
imp 10179 89
imp 10180 89
imp 10174 10181
imp 10182 89
imp 10183 10146
imp 10139 10184
imp 8667 10000
imp 1157 10186
all 10187
spec 10188 5 2659
spec 10185 1 10189
mp 760 10190 2659
mp 8620 10191 2659
mp 9667 10168 10192
intro 10193
= 25 589
imp 10195 89
all 10196
imp 10197 89
spec 8763 272 8764
spec 4738 272 4739
mp 870 10200 2659
mp 10198 10199 10201
mp 10135 10202 2659
mp 760 10194 10203
mp 9562 2659 10204
intro 10205
* 6 767
s 10207
= 174 10208
imp 10209 89
all 10210
imp 10211 89
* 1 10208
+ 10213 17
= 132 10214
imp 10215 89
all 10216
imp 10217 89
imp 10218 89
imp 10212 10219
imp 10220 89
subst 5513 5 272 2659 5515
* 866 800
s 10223
= 7 10224
imp 10225 89
all 10226
imp 10227 89
* 1 10224
+ 10229 5
= 1239 10230
imp 10231 89
all 10232
imp 10233 89
imp 10234 89
imp 10228 10235
imp 10236 89
* 1286 767
s 10238
= 7 10239
imp 10240 89
all 10241
imp 10242 89
* 1 10239
+ 10244 5
= 132 10245
imp 10246 89
all 10247
imp 10248 89
imp 10249 89
imp 10243 10250
imp 10251 89
= 639 10224
imp 10253 89
all 10254
imp 10255 89
+ 10229 132
= 1239 10257
imp 10258 89
all 10259
imp 10260 89
imp 10261 89
imp 10256 10262
imp 10263 89
* 1286 1239
s 10265
= 1772 10266
imp 10267 89
all 10268
imp 10269 89
* 1 10266
+ 10271 272
= 1583 10272
imp 10273 89
all 10274
imp 10275 89
imp 10276 89
imp 10270 10277
imp 10278 89
= 7 10266
imp 10280 89
all 10281
imp 10282 89
+ 10271 5
= 1583 10284
imp 10285 89
all 10286
imp 10287 89
imp 10288 89
imp 10283 10289
imp 10290 89
imp 10291 7410
imp 10279 10292
* 1717 1583
s 10294
= 174 10295
imp 10296 89
all 10297
imp 10298 89
* 1 10295
+ 10300 17
= 1861 10301
imp 10302 89
all 10303
imp 10304 89
imp 10305 89
imp 10299 10306
imp 10307 89
= 7 10295
imp 10309 89
all 10310
imp 10311 89
+ 10300 5
= 1861 10313
imp 10314 89
all 10315
imp 10316 89
imp 10317 89
imp 10312 10318
imp 10319 89
imp 10320 109
imp 10308 10321
all 10322
* 376 1861
s 10324
= 174 10325
imp 10326 89
all 10327
imp 10328 89
* 1 10325
+ 10330 17
= 2039 10331
imp 10332 89
all 10333
imp 10334 89
imp 10335 89
imp 10329 10336
imp 10337 89
= 7 10325
imp 10339 89
all 10340
imp 10341 89
+ 10330 5
= 2039 10343
imp 10344 89
all 10345
imp 10346 89
imp 10347 89
imp 10342 10348
imp 10349 89
imp 10350 109
imp 10338 10351
all 10352
all 10353
= 2232 539
imp 10355 89
all 10356
imp 10357 89
imp 10358 89
imp 537 10359
imp 10360 89
= 2232 694
imp 10362 89
all 10363
imp 10364 89
imp 10365 89
imp 693 10366
imp 10367 89
imp 10368 109
imp 10361 10369
all 10370
all 10371
all 10372
spec 707 800 2659
spec 10373 767 10374
spec 10354 272 10375
spec 10323 117 10376
spec 10293 1 10377
mp 10264 10378 2659
mp 10237 10379 2659
subst 10252 117 1 10380 2659
intro 10381
* 6 1239
s 10383
= 174 10384
imp 10385 89
all 10386
imp 10387 89
* 1 10384
+ 10389 17
= 1583 10390
imp 10391 89
all 10392
imp 10393 89
imp 10394 89
imp 10388 10395
imp 10396 89
refl 272
law 10398
subst 1841 272 5 10222 10399
subst 10397 5 272 10400 2659
mp 10237 10382 10401
subst 10221 272 5 10222 10402
mp 9562 2659 10403
intro 10404
mp 10135 10206 10405
intro 10406
dne 10407
intro 10408
intro 10409
gen 10410
gen 10411
mp 9903 10133 10412
intro 10413
intro 10414
mp 9925 2659 2659
intro 10416
intro 10417
mp 9927 2659 10418
intro 10419
dne 10420
mp 9925 10415 10421
intro 10422
mp 9921 2659 2659
intro 10424
intro 10425
mp 9927 2659 10426
intro 10427
dne 10428
mp 9921 10423 10429
intro 10430
mp 9928 10431 2659
mp 10132 2659 10432
intro 10433
gen 10434
mp 9930 10125 10435
intro 10436
dne 10437
mp 9906 2659 10438
intro 10439
gen 10440
mp 9882 9899 10441
intro 10442
dne 10443
mp 9880 2659 10444
intro 10445
gen 10446
mp 9793 9869 10447
intro 10448
dne 10449
intro 10450
= 25 173
imp 10452 89
all 10453
imp 10454 89
imp 191 113
imp 10455 10456
spec 129 198 10067
spec 10457 17 10458
spec 107 1 2659
mp 107 10459 10460
mp 500 10461 2659
mp 357 10451 10462
intro 10463
intro 10464
gen 10465
mp 9817 9868 10466
mp 9796 9804 10467
intro 10468
intro 10469
intro 10470
gen 10471
gen 10472
gen 10473
gen 10474
mp 741 9783 10475
intro 10476
+ 547 5
= 10478 272
imp 10479 89
all 10480
imp 10481 89
imp 10482 89
imp 693 10483
imp 10484 89
+ 547 17
= 10486 272
imp 10487 89
all 10488
imp 10489 89
imp 10490 89
imp 537 10491
imp 10492 89
= 742 9908
imp 10494 89
all 10495
imp 10496 89
* 9908 1
+ 10498 117
= 10499 589
imp 10500 89
all 10501
imp 10502 89
imp 10503 89
imp 10497 10504
imp 10505 89
= 7 9908
imp 10507 89
all 10508
imp 10509 89
+ 10498 5
= 10511 589
imp 10512 89
all 10513
imp 10514 89
imp 10515 89
imp 10510 10516
imp 10517 89
imp 10518 3053
imp 10506 10519
* 9939 1
+ 10521 17
= 10522 596
imp 10523 89
all 10524
imp 10525 89
imp 10526 89
imp 9943 10527
imp 10528 89
= 7 9939
imp 10530 89
all 10531
imp 10532 89
+ 10521 5
= 10534 596
imp 10535 89
all 10536
imp 10537 89
imp 10538 89
imp 10533 10539
imp 10540 89
imp 10541 109
imp 10529 10542
all 10543
= 664 767
imp 10545 89
all 10546
imp 10547 89
imp 10548 89
imp 663 10549
imp 10550 89
= 382 767
imp 10552 89
all 10553
imp 10554 89
imp 10555 89
imp 380 10556
imp 10557 89
imp 10558 109
imp 10551 10559
all 10560
all 10561
spec 683 132 2659
spec 10562 257 10563
spec 10544 5 10564
spec 10520 1 10565
+ 9913 5
= 589 10567
imp 10568 89
all 10569
imp 10570 89
imp 10571 89
imp 10510 10572
imp 10573 89
imp 10574 10518
* 591 1
+ 10576 5
= 10577 596
imp 10578 89
all 10579
imp 10580 89
imp 10581 89
imp 595 10582
imp 10583 89
imp 605 10584
all 10585
= 767 264
imp 10587 89
all 10588
imp 10589 89
imp 10590 89
imp 262 10591
imp 10592 89
= 396 767
imp 10594 89
all 10595
imp 10596 89
imp 10597 89
imp 262 10598
imp 10599 89
imp 10593 10600
all 10601
all 10602
spec 688 132 2659
spec 10603 117 10604
spec 10586 17 10605
spec 10575 5 10606
mp 546 10607 2659
mp 10493 10566 10608
spec 10575 1 10606
mp 701 10610 2659
mp 10485 10609 10611
intro 10612
intro 10613
gen 10614
gen 10615
gen 10616
gen 10617
gen 10618
mp 708 10477 10619
intro 10620
mp 262 2659 2659
intro 10622
intro 10623
mp 270 2659 10624
intro 10625
dne 10626
mp 262 2659 10627
mp 268 2659 2659
intro 10629
intro 10630
mp 270 2659 10631
intro 10632
dne 10633
spec 10488 1 2659
* 505 5
+ 10636 17
= 10637 1
refl 132
law 10639
subst 1570 132 264 2659 10640
= 10637 42
= 547 538
spec 66 258 2659
spec 10643 1 10644
refl 396
law 10646
subst 10642 395 263 10645 10647
subst 10638 264 132 10641 10648
mp 397 10635 10649
intro 10650
mp 10490 2659 10651
intro 10652
gen 10653
mp 267 10634 10654
intro 10655
dne 10656
mp 400 10628 10657
intro 10658
intro 10659
gen 10660
gen 10661
gen 10662
gen 10663
mp 689 10621 10664
intro 10665
imp 650 89
all 10667
+ 645 17
= 646 10669
= 5018 6932
= 132 117
imp 10671 10672
= 6911 13
= 272 5
imp 10674 10675
all 10676
spec 46 117 2659
spec 10677 17 10678
spec 10673 645 10679
+ 7523 132
= 10681 1
= 589 1
* 640 1
+ 10684 117
+ 7523 117
= 10685 10686
imp 357 3053
imp 126 10688
spec 219 5 2659
spec 10689 1 10690
= 742 640
imp 10692 89
all 10693
imp 10694 89
= 639 866
imp 10696 89
all 10697
imp 10698 89
+ 1008 117
= 10700 589
+ 10684 132
= 10702 589
imp 10703 209
imp 10701 10704
imp 10699 10705
= 1772 1286
imp 10707 89
all 10708
imp 10709 89
+ 1161 132
= 10711 596
* 866 1
+ 10713 272
= 10714 596
imp 10715 209
imp 10712 10716
imp 10710 10717
all 10718
= 1947 1717
imp 10720 89
all 10721
imp 10722 89
+ 1287 272
= 10724 767
* 1286 1
+ 10726 17
= 10727 767
imp 10728 209
imp 10725 10729
imp 10723 10730
all 10731
all 10732
= 639 1881
imp 10734 89
all 10735
imp 10736 89
+ 1718 117
= 10738 800
* 1717 1
+ 10740 17
= 10741 800
imp 10742 209
imp 10739 10743
imp 10737 10744
all 10745
all 10746
all 10747
= 646 1239
= 649 1239
imp 10750 209
imp 10749 10751
imp 644 10752
all 10753
all 10754
all 10755
all 10756
spec 658 272 2659
spec 10757 132 10758
spec 10748 17 10759
spec 10733 117 10760
spec 10719 1 10761
spec 10706 5 10762
mp 10695 10763 2659
mp 650 10764 2659
mp 647 10765 2659
mp 113 10691 10766
= 1772 866
imp 10768 89
all 10769
imp 10770 89
= 10681 589
= 10685 589
imp 10773 357
imp 10772 10774
imp 10771 10775
= 1947 1286
imp 10777 89
all 10778
imp 10779 89
+ 1161 272
= 10781 596
+ 10713 132
= 10783 596
imp 10784 209
imp 10782 10785
imp 10780 10786
all 10787
= 2125 1717
imp 10789 89
all 10790
imp 10791 89
+ 1287 589
= 10793 767
imp 10794 10729
imp 10792 10795
all 10796
all 10797
spec 10748 117 10759
spec 10798 17 10799
spec 10788 5 10800
spec 10776 1 10801
mp 644 10802 2659
mp 647 10803 2659
mp 650 10804 2659
mp 209 10767 10805
subst 5513 5 1 10806 5515
subst 3074 1 5 10807 3083
refl 10669
law 10809
subst 10687 5 1 10808 10810
= 1 10700
refl 649
law 10813
subst 10812 649 272 2659 10814
subst 10683 649 10669 10811 10815
subst 10682 272 10669 10816 2659
mp 10670 10680 10817
mp 7409 2659 10818
intro 10819
gen 10820
mp 10668 2659 10821
intro 10822
dne 10823
mp 37 2659 10824
intro 10825
gen 10826
mp 667 2659 10827
intro 10828
dne 10829
intro 10830
mp 675 2659 2659
intro 10832
intro 10833
mp 677 2659 10834
intro 10835
dne 10836
mp 675 10831 10837
intro 10838
mp 380 2659 2659
intro 10840
intro 10841
mp 677 2659 10842
intro 10843
dne 10844
mp 380 10839 10845
intro 10846
mp 678 10847 2659
intro 10848
mp 668 2659 2659
intro 10850
intro 10851
mp 670 2659 10852
intro 10853
dne 10854
mp 668 10849 10855
intro 10856
mp 663 2659 2659
intro 10858
intro 10859
mp 670 2659 10860
intro 10861
dne 10862
mp 663 10857 10863
intro 10864
mp 671 10865 2659
intro 10866
intro 10867
gen 10868
gen 10869
gen 10870
gen 10871
mp 684 10666 10872
intro 10873
s 10681
+ 10875 1
= 10876 10681
imp 10877 89
all 10878
imp 10879 89
spec 186 646 2659
+ 10700 1
= 10882 10681
imp 10883 89
all 10884
imp 10885 89
= 10876 10700
imp 10887 89
all 10888
imp 10889 89
+ 7885 272
s 10891
+ 10892 1
+ 5073 132
= 10893 10894
imp 10895 89
all 10896
imp 10897 89
+ 10894 1
= 10899 5
imp 10900 89
all 10901
imp 10902 89
= 10893 5
imp 10904 89
all 10905
imp 10906 89
imp 10903 10907
imp 10898 10908
* 1286 132
+ 10910 589
s 10911
+ 10912 1
= 10913 17
imp 10914 89
all 10915
imp 10916 89
= 10913 5
imp 10918 89
all 10919
imp 10920 89
imp 113 10921
imp 10917 10922
all 10923
s 646
spec 130 10925 2659
spec 10924 649 10926
spec 10909 646 10927
+ 7523 640
+ 10929 1
= 10930 10700
imp 10931 89
all 10932
imp 10933 89
= 10876 10929
imp 10935 89
all 10936
imp 10937 89
+ 7885 866
= 10893 10939
imp 10940 89
all 10941
imp 10942 89
+ 10939 1
= 10944 5
imp 10945 89
all 10946
imp 10947 89
imp 10948 10907
imp 10943 10949
+ 645 638
spec 10924 10951 10926
spec 10950 649 10952
+ 7523 638
+ 10954 1
= 10955 10929
imp 10956 89
all 10957
imp 10958 89
= 10876 10954
imp 10960 89
all 10961
imp 10962 89
+ 7885 640
= 10893 10964
imp 10965 89
all 10966
imp 10967 89
+ 10964 1
= 10969 5
imp 10970 89
all 10971
imp 10972 89
imp 10973 10907
imp 10968 10974
+ 645 376
spec 10924 10976 10926
spec 10975 10951 10977
= 10925 10976
= 10875 1
imp 10980 10907
spec 115 10925 2659
spec 10981 10976 10982
= 1 10954
addS 645 117
law 10985
refl 10976
law 10987
subst 10984 10976 10925 10986 10988
mp 10979 10983 10989
mp 10963 10978 10990
+ 7523 1
= 10992 7523
imp 10993 89
all 10994
imp 10995 89
+ 7885 1
= 10997 7885
imp 10998 89
all 10999
imp 11000 89
= 1772 5
imp 11002 89
all 11003
imp 11004 89
+ 7885 5
= 10969 11006
imp 11007 89
all 11008
imp 11009 89
imp 11005 11010
imp 11001 11011
+ 10910 1
= 11013 10910
imp 11014 89
all 11015
imp 11016 89
+ 10910 17
+ 11018 1
+ 10910 5
= 11019 11020
imp 11021 89
all 11022
imp 11023 89
imp 113 11024
imp 11017 11025
all 11026
+ 8936 1
= 11028 117
imp 11029 89
all 11030
imp 11031 89
+ 8936 17
+ 11033 1
= 11034 140
imp 11035 89
all 11036
imp 11037 89
imp 113 11038
imp 11032 11039
all 11040
all 11041
spec 149 645 2659
spec 11042 645 11043
spec 11027 376 11044
spec 11012 638 11045
spec 97 645 2659
mp 10996 11046 11047
mp 644 11048 2659
mp 10959 10991 11049
mp 10938 10953 11050
+ 1008 1
= 11052 10700
imp 11053 89
all 11054
imp 11055 89
= 10930 1008
imp 11057 89
all 11058
imp 11059 89
= 10944 5073
imp 11061 89
all 11062
imp 11063 89
= 5074 5
imp 11065 89
all 11066
imp 11067 89
imp 11068 10948
imp 11064 11069
+ 10910 1286
+ 11071 1
= 11072 17
imp 11073 89
all 11074
imp 11075 89
= 11072 5
imp 11077 89
all 11078
imp 11079 89
imp 113 11080
imp 11076 11081
all 11082
spec 130 10951 2659
spec 11083 648 11084
spec 11070 649 11085
* 640 173
+ 11087 1
= 11088 1008
imp 11089 89
all 11090
imp 11091 89
= 10930 11087
imp 11093 89
all 11094
imp 11095 89
* 866 376
= 10944 11097
imp 11098 89
all 11099
imp 11100 89
+ 11097 1
= 11102 5
imp 11103 89
all 11104
imp 11105 89
imp 11106 10948
imp 11101 11107
* 638 6
spec 11083 11109 11084
spec 11108 648 11110
= 10951 11109
= 10929 1
imp 11113 10948
spec 115 10951 2659
spec 11114 11109 11115
= 1 11087
mulS 638 5
law 11118
refl 11109
law 11120
subst 11117 11109 10951 11119 11121
mp 11112 11116 11122
mp 11096 11111 11123
= 11102 1161
imp 11125 89
all 11126
imp 11127 89
imp 3851 11128
imp 7884 11129
= 2125 1286
imp 11131 89
all 11132
imp 11133 89
= 5087 1287
imp 11135 89
all 11136
imp 11137 89
imp 113 11138
imp 11134 11139
all 11140
= 8835 117
imp 11142 89
all 11143
imp 11144 89
* 1717 17
+ 11146 1
= 11147 153
imp 11148 89
all 11149
imp 11150 89
imp 113 11151
imp 11145 11152
all 11153
all 11154
spec 162 638 2659
spec 11155 638 11156
spec 11141 6 11157
spec 11130 1 11158
mp 7880 11159 7918
mp 191 11160 2659
mp 11092 11124 11161
mp 11060 11086 11162
= 649 649
spec 11054 17 2659
mp 11164 11165 10814
intro 11166
mp 11056 11163 11167
mp 10934 11051 11168
mp 10890 10928 11169
= 649 646
= 10700 1
imp 11172 10903
spec 115 649 2659
spec 11173 646 11174
= 1 10681
refl 646
law 11177
subst 11176 646 272 2659 11178
subst 11172 272 646 11179 2659
mp 11171 11175 11180
mp 10886 11170 11181
mp 10880 10881 11182
intro 11183
imp 209 89
spec 636 1 2659
spec 635 5 11186
mp 11185 11187 2659
mp 191 11184 11188
intro 11189
dne 11190
intro 11191
intro 11192
intro 11193
gen 11194
gen 11195
gen 11196
gen 11197
gen 11198
gen 11199
mp 659 10874 11200
intro 11201
imp 3074 89
spec 215 1 2659
spec 214 5 11204
imp 365 357
spec 211 5 2659
spec 11206 1 11207
mp 205 11208 2659
mp 209 11205 11209
subst 3074 1 5 2659 3083
mp 109 3073 11211
mp 113 2659 11212
intro 11213
mp 11203 11210 11214
intro 11215
gen 11216
gen 11217
mp 637 11202 11218
intro 11219
+ 5 263
= 11221 132
spec 10062 263 2659
* 5 505
+ 17 11224
= 11225 1
= 25 42
spec 15 5 2659
spec 11227 263 11228
subst 11226 264 132 10641 11229
mp 11222 11223 11230
intro 11231
mp 10064 2659 11232
intro 11233
gen 11234
mp 267 10634 11235
intro 11236
dne 11237
intro 11238
gen 11239
gen 11240
gen 11241
gen 11242
mp 634 11220 11243
intro 11244
* 6 272
s 11246
* 11247 1
* 9908 17
s 11249
= 11248 11250
imp 11251 89
all 11252
imp 11253 89
imp 4726 11254
all 11255
imp 11256 89
all 11257
imp 209 445
imp 322 11259
all 11260
* 6 589
s 11262
* 11263 1
* 8541 17
s 11265
= 11264 11266
imp 11267 89
all 11268
imp 11269 89
imp 500 11270
all 11271
imp 11272 89
all 11273
imp 11274 89
imp 11261 11275
imp 437 11276
spec 519 17 2659
spec 11277 5 11278
mp 570 11279 2659
mp 577 11280 2659
+ 9913 117
= 5 11282
imp 11283 89
all 11284
imp 11285 89
imp 11286 89
imp 10497 11287
imp 11288 89
imp 776 9562
imp 760 11290
all 11291
all 11292
imp 11293 89
imp 11289 11294
imp 11295 89
imp 11296 89
all 11297
imp 11298 89
s 10636
* 504 272
+ 11301 17
* 11300 11302
+ 272 11303
= 11304 539
imp 11305 89
all 11306
imp 11307 89
imp 11308 89
imp 537 11309
imp 11310 89
* 9939 117
s 11312
* 9938 596
+ 11314 132
* 11313 11315
+ 596 11316
= 11317 598
imp 11318 89
all 11319
imp 11320 89
imp 11321 89
imp 595 11322
imp 11323 89
imp 605 11324
imp 588 11325
all 11326
all 11327
imp 11328 89
imp 11311 11329
imp 11330 89
s 395
* 257 132
+ 11333 5
* 11332 11334
+ 132 11335
spec 11297 11336 2659
= 25 504
imp 11338 89
all 11339
imp 11340 89
imp 126 4737
spec 180 5 2659
spec 11342 257 11343
= 133 504
imp 11345 89
all 11346
imp 11347 89
= 25 132
imp 11349 89
all 11350
imp 11351 89
= 118 272
imp 11353 89
all 11354
imp 11355 89
imp 2834 126
imp 11356 11357
imp 113 712
imp 1319 11359
all 11360
spec 130 5 2659
spec 11361 117 11362
spec 11358 257 11363
mp 11352 11364 2659
+ 8439 1
= 11366 504
imp 11367 89
all 11368
imp 11369 89
= 133 8439
imp 11371 89
all 11372
imp 11373 89
* 51 272
= 1334 11375
imp 11376 89
all 11377
imp 11378 89
+ 11375 1
= 11380 5
imp 11381 89
all 11382
imp 11383 89
imp 11384 2834
imp 11379 11385
imp 113 9372
imp 3621 11387
all 11388
spec 130 117 2659
spec 11389 4089 11390
spec 11386 257 11391
= 117 4089
imp 7410 2834
spec 115 117 2659
spec 11394 4089 11395
= 1 8439
spec 56 117 2659
refl 4089
law 11399
subst 11397 4089 117 11398 11400
mp 11393 11396 11401
mp 11374 11392 11402
= 133 132
imp 11404 89
all 11405
imp 11406 89
= 309 376
imp 11408 89
all 11409
imp 11410 89
= 309 638
imp 11412 89
all 11413
imp 11414 89
= 11380 645
imp 11416 89
all 11417
imp 11418 89
imp 2834 11419
imp 11415 11420
= 309 640
imp 11422 89
all 11423
imp 11424 89
+ 4011 1
= 11426 1008
imp 11427 89
all 11428
imp 11429 89
imp 113 11430
imp 11425 11431
all 11432
= 11426 153
imp 11434 89
all 11435
imp 11436 89
imp 113 11437
imp 570 11438
all 11439
all 11440
spec 162 51 2659
spec 11441 173 11442
spec 11433 117 11443
spec 11421 117 11444
spec 313 17 2659
mp 11411 11445 11446
spec 97 117 2659
mp 11407 11447 11448
mp 11370 11403 11449
mp 11348 11365 11450
mp 11341 11344 11451
mp 537 2659 11452
* 1 11334
+ 11454 132
* 11455 258
+ 11456 5
= 11336 11457
spec 11306 11455 2659
s 547
* 11460 11302
+ 272 11461
* 1 11302
+ 11463 272
* 11464 505
+ 11465 17
= 11462 11466
s 10498
* 9907 589
+ 11469 5
* 11468 11470
+ 589 11471
* 1 11470
+ 11473 589
* 11474 9908
+ 11475 5
= 11472 11476
all 11477
s 10521
* 9938 17
+ 11480 5
* 11479 11481
+ 17 11482
* 1 11481
+ 11484 17
* 11485 9939
+ 11486 5
= 11483 11487
all 11488
all 11489
spec 532 257 2659
spec 11490 132 11491
spec 11478 5 11492
spec 11467 1 11493
mp 11458 11459 11494
intro 11495
mp 11308 11453 11496
intro 11497
mp 11311 2659 11498
= 10576 11316
imp 11500 89
all 11501
imp 11502 89
* 9098 1
= 11504 5
imp 11505 89
all 11506
imp 11507 89
+ 767 5
= 11509 9135
imp 11510 89
all 11511
imp 11512 89
imp 11513 89
imp 9134 11514
imp 11515 89
imp 11508 11516
imp 9142 11517
+ 11469 117
* 11250 11519
= 174 9144
imp 11521 89
all 11522
imp 11523 89
+ 9149 17
= 800 11525
imp 11526 89
all 11527
imp 11528 89
imp 11529 89
imp 11524 11530
imp 11531 89
* 9144 1
= 11533 5
imp 11534 89
all 11535
imp 11536 89
+ 800 5
= 11538 11525
imp 11539 89
all 11540
imp 11541 89
imp 11542 89
imp 11524 11543
imp 11544 89
imp 11537 11545
imp 11532 11546
all 11547
= 174 9675
imp 11549 89
all 11550
imp 11551 89
+ 9680 17
= 1239 11553
imp 11554 89
all 11555
imp 11556 89
imp 11557 89
imp 11552 11558
imp 11559 89
* 9675 1
= 11561 5
imp 11562 89
all 11563
imp 11564 89
+ 1239 5
= 11566 11553
imp 11567 89
all 11568
imp 11569 89
imp 11570 89
imp 11552 11571
imp 11572 89
imp 11565 11573
imp 11560 11574
all 11575
all 11576
= 1583 539
imp 11578 89
all 11579
imp 11580 89
imp 11581 89
imp 537 11582
imp 11583 89
+ 1583 5
= 11585 539
imp 11586 89
all 11587
imp 11588 89
imp 11589 89
imp 537 11590
imp 11591 89
imp 551 11592
imp 11584 11593
all 11594
all 11595
all 11596
spec 565 589 2659
spec 11597 272 11598
spec 11577 5 11599
spec 11548 1 11600
spec 11518 11520 11601
mp 605 11602 2659
= 10576 11313
imp 11604 89
all 11605
imp 11606 89
* 866 596
s 11608
* 11609 132
s 11610
= 11504 11611
imp 11612 89
all 11613
imp 11614 89
* 11611 5
= 11504 11616
imp 11617 89
all 11618
imp 11619 89
imp 11615 11620
= 11533 17
imp 11622 89
all 11623
imp 11624 89
= 11533 69
imp 11626 89
all 11627
imp 11628 89
imp 11625 11629
all 11630
spec 342 11247 2659
spec 11631 11250 11632
spec 11621 11519 11633
= 7 589
imp 11635 89
all 11636
imp 11637 89
* 6 596
s 11639
* 11640 1
= 11641 11611
imp 11642 89
all 11643
imp 11644 89
imp 11638 11645
spec 11646 5 2659
mp 588 11647 2659
mp 11607 11634 11648
mp 11503 11603 11649
intro 11650
intro 11651
gen 11652
gen 11653
mp 11328 11499 11654
intro 11655
mp 11331 11337 11656
intro 11657
mp 11299 2659 11658
intro 11659
gen 11660
mp 11258 11281 11661
intro 11662
dne 11663
intro 11664
intro 11665
intro 11666
gen 11667
gen 11668
gen 11669
gen 11670
mp 629 11245 11671
intro 11672
mp 537 2659 2659
intro 11674
intro 11675
mp 545 2659 11676
intro 11677
dne 11678
mp 537 2659 11679
mp 543 2659 2659
intro 11681
intro 11682
mp 545 2659 11683
intro 11684
dne 11685
+ 589 17
= 11687 11282
imp 11688 89
all 11689
imp 11690 89
= 10498 17
imp 11692 89
all 11693
+ 596 117
+ 9944 132
= 11695 11696
imp 11697 89
all 11698
imp 11699 89
* 8 9908
+ 11701 117
= 11687 11702
spec 11698 8 2659
* 18 9939
+ 11705 132
= 6932 11706
* 5 9908
+ 11708 117
refl 589
law 11710
subst 2020 589 11709 2659 11711
* 17 9939
+ 11713 132
+ 11714 1
= 11715 11706
* 9939 5
= 1 11717
refl 10498
law 11719
subst 11718 10498 17 2659 11720
subst 1510 17 10498 11721 7420
+ 11714 11717
= 11723 1
* 1 5977
* 5 5977
+ 273 117
+ 11726 11727
+ 5 11728
+ 5968 11729
+ 11725 11730
+ 1 11731
= 1 11706
= 11706 1
+ 11726 273
+ 5 11735
+ 5968 11736
+ 11725 11737
+ 1 11738
+ 11739 117
* 272 589
* 5 11741
* 17 11741
+ 11743 7411
+ 17 11744
+ 914 11745
+ 11742 11746
+ 5 11747
+ 11748 132
= 11749 1
+ 11738 117
+ 1 11751
+ 11747 132
+ 5 11753
= 11754 8
= 11753 1
+ 11737 117
+ 11725 11757
+ 11746 132
+ 11742 11759
+ 11742 1
= 11760 11761
= 11759 1
+ 11736 117
+ 5968 11764
+ 11745 132
+ 914 11766
+ 914 1
= 11767 11768
= 11766 1
+ 11735 117
+ 5 11771
+ 11744 132
+ 17 11773
= 11774 25
+ 11744 1
+ 7411 1
+ 11743 11777
= 11776 11778
* 589 596
* 117 11780
+ 11781 5
+ 11782 1
+ 11781 8
= 11783 11784
all 11785
spec 23 11726 2659
spec 11786 273 11787
spec 11779 117 11788
refl 11772
law 11790
subst 11775 11771 11728 11789 11791
+ 11745 1
+ 17 11776
= 11793 11794
+ 117 8
= 164 11796
all 11797
spec 23 5 2659
spec 11798 11735 11799
spec 11795 117 11800
subst 11770 11772 11729 11792 11801
refl 11765
law 11803
subst 11769 11764 11729 11802 11804
+ 11746 1
+ 914 11793
= 11806 11807
+ 5478 5
+ 11809 1
+ 5478 8
= 11810 11811
all 11812
spec 23 5968 2659
spec 11813 11736 11814
spec 11808 117 11815
subst 11763 11765 11730 11805 11816
refl 11758
law 11818
subst 11762 11757 11730 11817 11819
+ 11747 1
+ 11742 11806
= 11821 11822
* 17 11780
+ 11824 5
+ 11825 1
+ 11824 8
= 11826 11827
all 11828
spec 23 11725 2659
spec 11829 11737 11830
spec 11823 117 11831
subst 11756 11758 11731 11820 11832
refl 11752
law 11834
subst 11755 11751 11731 11833 11835
+ 11748 1
+ 5 11821
= 11837 11838
spec 23 1 2659
spec 22 11738 11840
spec 11839 117 11841
subst 11750 11752 11732 11836 11842
= 11706 5018
= 11705 1
+ 5977 272
+ 51 11846
* 13 11847
+ 5 17
+ 11741 589
+ 51 11850
* 11849 11851
= 11852 1
+ 11725 5968
+ 1 11854
+ 11855 11736
+ 11742 914
+ 5 11857
+ 11858 11745
= 11859 1
+ 11854 11736
+ 1 11861
+ 11857 11745
+ 5 11863
= 11864 8
+ 11857 1
+ 11742 11768
= 11866 11867
spec 11829 5968 11830
spec 11868 11736 11869
refl 11862
law 11871
subst 11865 11861 11738 11870 11872
+ 11858 1
+ 5 11866
= 11874 11875
spec 22 11854 11840
spec 11876 11736 11877
subst 11860 11862 11739 11873 11878
* 1 11847
* 5 11847
+ 11880 11881
* 5 11851
* 17 11851
+ 11883 11884
= 11885 1
+ 11855 11881
+ 11858 11884
= 11888 11874
= 11884 1
* 5 51
* 5 11846
+ 11891 11892
* 17 51
* 17 11850
+ 11894 11895
= 11896 1
+ 5 11892
+ 17 11895
= 11899 25
+ 11741 1
* 17 11901
+ 11743 70
= 11902 11903
* 117 8
+ 153 331
= 11905 11906
all 11907
spec 74 5 2659
spec 11908 5977 11909
spec 11904 272 11910
refl 11898
law 11912
subst 11900 11892 11735 11911 11913
+ 1 11895
= 11896 11915
refl 11893
law 11917
subst 11916 11891 5 6644 11918
subst 11897 11898 11736 11914 11919
* 17 309
+ 11894 70
= 11921 11922
spec 11908 51 11909
spec 11923 11846 11924
subst 11890 11893 11736 11920 11925
refl 11887
law 11927
subst 11889 11881 11736 11926 11928
+ 1 11884
= 11885 11930
= 11883 1
* 1 11846
+ 52 11933
* 5 11850
+ 11891 11935
= 11936 1
+ 1 11933
+ 5 11935
= 11939 8
* 5 11901
+ 11742 59
= 11941 11942
spec 74 1 2659
spec 73 5977 11944
spec 11943 272 11945
refl 11938
law 11947
subst 11940 11933 11854 11946 11948
+ 1 11935
= 11936 11950
spec 53 1 2659
refl 11934
law 11953
subst 11951 52 1 11952 11954
subst 11937 11938 11855 11949 11955
* 5 309
+ 11891 59
= 11957 11958
spec 73 51 11944
spec 11959 11846 11960
subst 11932 11934 11855 11956 11961
refl 11882
law 11963
subst 11931 11880 11855 11962 11964
subst 11886 11887 11856 11929 11965
* 11849 1
+ 59 70
= 11967 11968
spec 80 1 2659
spec 79 5 11970
spec 11969 11847 11971
subst 11853 11882 11856 11966 11972
subst 11853 11856 11739 11879 11973
* 13 9908
* 11849 9939
= 11976 11967
= 9939 1
+ 11846 51
+ 11850 51
= 11980 1
+ 51 272
+ 5977 11982
+ 11741 309
+ 51 11901
= 11984 11985
+ 11780 8
+ 11780 1
+ 5 11988
= 11987 11989
all 11990
spec 34 5977 2659
spec 11991 51 11992
spec 11986 272 11993
+ 5977 6971
+ 589 51
+ 11741 11996
= 11997 11901
+ 1 589
= 1577 11999
spec 15 272 2659
spec 12000 51 12001
refl 11995
law 12003
subst 11998 6971 11982 12002 12004
+ 11850 1
+ 11741 1577
= 12006 12007
+ 11780 5
+ 12009 1
= 12010 11987
all 12011
spec 23 5977 2659
spec 12012 272 12013
spec 12008 51 12014
subst 11981 11995 11983 12005 12015
subst 11981 11983 11847 11994 12016
s 11846
= 1 11980
+ 11846 0
s 12020
+ 11850 0
s 12022
= 12023 198
add0 11846
law 12025
refl 12021
law 12027
subst 12024 12020 11846 12026 12028
addS 11846 0
law 12030
subst 11981 12021 12018 12029 12031
refl 11979
law 12033
subst 12019 11979 12018 12032 12034
= 9939 198
= 9938 1
* 4984 272
* 11982 589
= 12039 1
+ 272 5977
spec 12000 5977 12001
+ 11375 5977
* 51 589
+ 12044 11741
+ 1 11741
= 12045 12046
spec 56 272 2659
refl 12043
law 12049
subst 12047 11375 272 12048 12050
* 11982 1
+ 55 1273
= 12052 12053
spec 5010 132 5011
spec 12054 272 12055
subst 12040 12043 12041 12051 12056
subst 12040 12041 11846 12042 12057
= 9938 4391
= 640 1
= 1 6971
= 6971 1
= 6569 198
add0 132
law 12064
refl 5028
law 12066
subst 12063 5027 132 12065 12067
addS 132 0
law 12069
subst 12062 5028 638 12068 12070
refl 5022
law 12072
subst 12061 5022 638 12071 12073
subst 12060 5022 4984 6974 12074
refl 9907
law 12076
subst 12059 638 4984 12075 12077
subst 12037 12038 11846 12058 12078
refl 9908
law 12080
subst 12036 9907 11846 12079 12081
subst 11978 12018 11979 12035 12082
subst 11978 11979 11847 12017 12083
refl 11975
law 12085
subst 11977 9908 11847 12084 12086
= 11705 9944
spec 11227 1 11228
refl 11701
law 12090
subst 12088 8 13 12089 12091
subst 11845 11975 11848 12087 12092
subst 11845 11848 11739 11974 12093
refl 11702
law 12095
subst 11844 11701 11739 12094 12096
subst 11734 11740 11732 11843 12097
subst 11733 11702 11732 12098 12096
+ 11729 11855
+ 7411 132
+ 11743 12101
+ 17 12102
+ 12103 11858
= 12104 1
+ 5968 11728
+ 11725 12106
+ 1 12107
+ 5 12108
+ 914 12102
+ 11742 12110
+ 5 12111
+ 17 12112
= 12113 1
+ 5 12107
+ 1 12115
+ 17 12111
+ 5 12117
= 12118 8
= 12117 1
+ 5 12106
+ 11725 12121
+ 17 12110
+ 11742 12123
= 12124 11761
+ 17 11768
+ 914 25
= 12126 12127
+ 5 118
= 11796 12129
all 12130
spec 34 5 2659
spec 12131 5968 12132
spec 12128 11728 12133
refl 12122
law 12135
subst 12125 12121 11730 12134 12136
+ 17 11761
+ 11742 25
= 12138 12139
spec 12131 11725 12132
spec 12140 12106 12141
subst 12120 12122 11731 12137 12142
refl 12116
law 12144
subst 12119 12115 11731 12143 12145
spec 12131 1 12132
spec 32 12107 12147
subst 12114 12116 11732 12146 12148
+ 11728 11855
+ 5 12150
+ 12102 11858
+ 17 12152
= 12153 25
= 12152 1
+ 5968 11727
+ 11725 12156
+ 1 12157
+ 11726 12158
+ 914 12101
+ 11742 12160
+ 5 12161
+ 11743 12162
= 12163 1
+ 11726 12157
+ 1 12165
+ 11743 12161
+ 5 12167
= 12168 8
= 12167 1
+ 11726 12156
+ 11725 12171
+ 11743 12160
+ 11742 12173
= 12174 11761
+ 11743 11768
+ 11743 1
+ 914 12177
= 12176 12178
+ 11781 1
+ 5 12180
= 11784 12181
all 12182
spec 34 11726 2659
spec 12183 5968 12184
spec 12179 11727 12185
refl 12172
law 12187
subst 12175 12171 12106 12186 12188
+ 11743 11761
+ 11742 12177
= 12190 12191
spec 12183 11725 12184
spec 12192 12156 12193
subst 12170 12172 12107 12189 12194
refl 12166
law 12196
subst 12169 12165 12107 12195 12197
+ 11743 8
+ 5 12177
= 12199 12200
spec 12183 1 12184
spec 12201 12157 12202
subst 12164 12166 12108 12198 12203
+ 11727 11855
+ 11726 12205
+ 12101 11858
+ 11743 12207
= 12208 12177
= 12207 1
+ 5968 117
+ 11725 12211
+ 1 12212
+ 273 12213
+ 914 132
+ 11742 12215
+ 5 12216
+ 7411 12217
= 12218 1
+ 273 12212
+ 1 12220
+ 7411 12216
+ 5 12222
= 12223 8
= 12222 1
+ 273 12211
+ 11725 12226
+ 7411 12215
+ 11742 12228
= 12229 11761
+ 7411 11768
+ 914 11777
= 12231 12232
+ 8161 8
+ 8161 1
+ 5 12235
= 12234 12236
all 12237
spec 34 273 2659
spec 12238 5968 12239
spec 12233 117 12240
refl 12227
law 12242
subst 12230 12226 12156 12241 12243
+ 7411 11761
+ 11742 11777
= 12245 12246
spec 12238 11725 12239
spec 12247 12211 12248
subst 12225 12227 12157 12244 12249
refl 12221
law 12251
subst 12224 12220 12157 12250 12252
+ 7411 8
+ 5 11777
= 12254 12255
spec 12238 1 12239
spec 12256 12212 12257
subst 12219 12221 12158 12253 12258
+ 117 11855
+ 273 12260
+ 132 11858
+ 7411 12262
= 12263 11777
= 12262 1
+ 117 11854
+ 1 12266
+ 132 11857
+ 5 12268
= 12269 8
= 12268 1
+ 117 5968
+ 11725 12272
+ 132 914
+ 11742 12274
= 12275 11761
spec 5019 5968 5020
refl 12273
law 12278
subst 12276 12272 12211 12277 12279
+ 132 11761
+ 11742 133
= 12281 12282
+ 272 8
+ 5 1334
= 12284 12285
all 12286
spec 34 117 2659
spec 12287 11725 12288
spec 12283 5968 12289
subst 12271 12273 12212 12280 12290
refl 12267
law 12292
subst 12270 12266 12212 12291 12293
spec 12287 1 12288
spec 6965 11854 12295
subst 12265 12267 12213 12294 12296
refl 12261
law 12298
subst 12264 12260 12213 12297 12299
+ 12101 1
+ 7411 133
= 12301 12302
+ 8161 5
+ 12304 1
= 12305 12234
all 12306
spec 23 273 2659
spec 12307 117 12308
spec 12303 11855 12309
subst 12210 12261 12214 12300 12310
subst 12210 12214 12158 12259 12311
refl 12206
law 12313
subst 12209 12205 12158 12312 12314
+ 12102 1
+ 11743 12301
= 12316 12317
spec 11786 11727 11787
spec 12318 11855 12319
subst 12155 12206 12159 12315 12320
subst 12155 12159 12108 12204 12321
refl 12151
law 12323
subst 12154 12150 12108 12322 12324
+ 12103 1
+ 17 12316
= 12326 12327
spec 11798 11728 11799
spec 12328 11855 12329
subst 12105 12151 12109 12325 12330
subst 12105 12109 11732 12149 12331
+ 11729 10498
+ 12103 11717
= 12334 12326
= 11717 1
* 11847 1
* 11851 5
= 12338 1
* 11846 1
+ 55 12340
* 11850 5
+ 238 12342
= 12343 1
+ 1 12340
+ 5 12342
= 12346 8
= 12342 1
+ 6021 1273
* 11741 5
+ 12350 4114
= 12351 1
+ 11725 1273
+ 11742 4114
= 12354 11761
= 1623 4391
spec 66 272 2659
spec 12356 1 12357
refl 12353
law 12359
subst 12355 1273 5968 12358 12360
+ 1 4114
= 12351 12362
= 12350 1
* 132 5968
* 272 914
= 12366 1
* 4842 272
* 273 1
* 5 1273
= 12369 12370
spec 85 132 4491
spec 12371 272 12372
* 1418 272
* 4106 589
= 12375 4391
spec 5969 1 5970
refl 12374
law 12378
subst 12376 1418 4842 12377 12379
= 1 12375
spec 6085 1 6086
spec 6006 272 12382
subst 12381 12374 12365 12383 12379
subst 12367 12374 12368 12380 12384
subst 12367 12368 11725 12373 12385
* 272 4114
= 12387 1273
refl 6022
law 12389
subst 12388 1273 5968 12358 12390
* 11741 1
* 272 1623
= 12392 12393
spec 6085 272 6086
spec 12394 1 12395
subst 12364 6022 12365 12391 12396
subst 12364 12365 11725 12386 12397
refl 12349
law 12399
subst 12363 6021 11725 12398 12400
subst 12352 12353 11854 12361 12401
* 11850 1
+ 12392 1623
= 12403 12404
* 12009 1
* 11780 1
+ 12407 59
= 12406 12408
all 12409
spec 80 5977 2659
spec 12410 272 12411
spec 12405 1 12412
subst 12348 12349 11854 12402 12413
refl 12345
law 12415
subst 12347 12340 11854 12414 12416
+ 1 12342
= 12343 12418
refl 12341
law 12420
subst 12419 55 1 3955 12421
subst 12344 12345 11855 12417 12422
* 11851 1
+ 55 12403
= 12424 12425
spec 5010 11846 5011
spec 12426 1 12427
subst 12339 12341 11855 12423 12428
= 11717 64
subst 12430 9908 11847 12084 11720
subst 12336 12337 11855 12429 12431
refl 12333
law 12433
subst 12335 10498 11855 12432 12434
+ 1 11717
= 11723 12436
= 11714 1
= 11714 5018
= 11713 1
= 11713 70
refl 11708
law 12442
subst 12441 9908 11847 12084 12443
subst 12440 11881 11736 11926 12444
refl 11709
law 12446
subst 12439 11708 11736 12445 12447
subst 12438 11764 11729 11802 12448
+ 11709 10498
refl 12450
law 12451
subst 12437 11709 11729 12449 12452
subst 11724 12333 12100 12435 12453
subst 11724 12100 11732 12332 12454
subst 11724 11732 11702 12099 12455
subst 11716 10498 17 11722 12456
subst 11707 11709 589 11712 12457
mp 11703 11704 12458
intro 12459
mp 11700 2659 12460
intro 12461
gen 12462
mp 11694 2659 12463
intro 12464
dne 12465
mp 11691 2659 12466
intro 12467
gen 12468
mp 542 11686 12469
intro 12470
dne 12471
mp 556 11680 12472
intro 12473
intro 12474
intro 12475
gen 12476
gen 12477
gen 12478
gen 12479
gen 12480
mp 566 11673 12481
intro 12482
+ 5963 17
* 743 12484
+ 117 12485
= 12486 1
* 1 4830
* 1 5488
* 117 117
* 17 12490
* 1 12491
+ 17 5488
+ 5 12493
+ 12492 12494
+ 12489 12495
+ 12488 12496
+ 64 12497
* 5 12484
+ 12499 117
* 12500 638
+ 12501 17
= 1 12502
= 12502 1
+ 12492 12493
+ 12489 12505
+ 12488 12506
+ 64 12507
+ 12508 5
* 5 4835
* 132 132
* 117 12511
* 5 12512
+ 117 5973
+ 12513 12514
+ 5974 12515
+ 12510 12516
+ 4466 12517
+ 12518 17
= 12519 1
+ 12507 5
+ 64 12521
+ 12517 17
+ 4466 12523
+ 4466 1
= 12524 12525
= 12523 1
+ 12506 5
+ 12488 12528
+ 12516 17
+ 12510 12530
+ 12510 1
= 12531 12532
= 12530 1
+ 12505 5
+ 12489 12535
+ 12515 17
+ 5974 12537
+ 5974 1
= 12538 12539
= 12537 1
+ 12493 5
+ 12492 12542
+ 12514 17
+ 12513 12544
+ 12513 1
= 12545 12546
= 12544 1
+ 5 5488
+ 17 12549
+ 117 25
+ 17 118
= 12551 12552
spec 6966 5 6967
spec 12553 5488 12554
+ 5488 5
+ 17 12556
+ 5973 17
+ 117 12558
= 12559 118
+ 5973 1
+ 1 5973
= 12561 12562
spec 15 5488 2659
spec 12563 5 12564
refl 12557
law 12566
subst 12560 12556 12549 12565 12567
+ 12514 1
+ 117 12561
= 12569 12570
spec 6984 5488 6985
spec 12571 5 12572
subst 12548 12557 12550 12568 12573
subst 12548 12550 12494 12555 12574
refl 12543
law 12576
subst 12547 12542 12494 12575 12577
+ 12515 1
+ 12513 12569
= 12579 12580
* 272 272
* 132 12582
* 17 12583
+ 12584 5
+ 12585 1
+ 12584 8
= 12586 12587
all 12588
spec 23 12492 2659
spec 12589 12493 12590
spec 12581 5 12591
subst 12541 12543 12495 12578 12592
refl 12536
law 12594
subst 12540 12535 12495 12593 12595
+ 12516 1
+ 5974 12579
= 12597 12598
* 17 5977
+ 12600 5
+ 12601 1
+ 12600 8
= 12602 12603
all 12604
spec 23 12489 2659
spec 12605 12505 12606
spec 12599 5 12607
subst 12534 12536 12496 12596 12608
refl 12529
law 12610
subst 12533 12528 12496 12609 12611
+ 12517 1
+ 12510 12597
= 12613 12614
* 17 874
+ 12616 5
+ 12617 1
+ 12616 8
= 12618 12619
all 12620
spec 23 12488 2659
spec 12621 12506 12622
spec 12615 5 12623
subst 12527 12529 12497 12612 12624
refl 12522
law 12626
subst 12526 12521 12497 12625 12627
+ 12518 1
+ 4466 12613
= 12629 12630
+ 12556 1
+ 5488 8
= 12632 12633
all 12634
spec 23 64 2659
spec 12635 12507 12636
spec 12631 5 12637
subst 12520 12522 12498 12628 12638
= 12502 42
= 12501 1
+ 12489 17
+ 64 12642
* 12643 4982
+ 5974 117
+ 4466 12645
* 12646 4984
= 12647 1
+ 64 12488
+ 12649 12506
+ 4466 12510
+ 12651 1
+ 4466 12532
= 12652 12653
spec 12635 12488 12636
spec 12654 12506 12655
* 64 4982
* 12642 4982
+ 12657 12658
* 4466 4984
* 12645 4984
+ 12660 12661
= 12662 1
+ 12649 12658
+ 12651 12661
= 12665 12652
= 12661 1
+ 12489 12492
+ 12668 12493
+ 5974 12513
+ 12670 1
+ 5974 12546
= 12671 12672
spec 12605 12492 12606
spec 12673 12493 12674
* 12489 4982
* 17 4982
+ 12676 12677
* 5974 4984
* 117 4984
+ 12679 12680
= 12681 1
+ 12668 12677
+ 12670 12680
= 12684 12671
= 12680 1
+ 11894 5488
* 117 51
+ 12688 5973
= 12689 12562
spec 53 17 2659
refl 12687
law 12692
subst 12690 11894 17 12691 12693
* 117 309
+ 12688 331
= 12695 12696
* 132 8
+ 4067 1418
= 12698 12699
all 12700
spec 74 17 2659
spec 12701 51 12702
spec 12697 117 12703
subst 12686 12687 12493 12694 12704
refl 12683
law 12706
subst 12685 12677 12493 12705 12707
+ 1 12680
= 12681 12709
= 12679 1
* 12489 51
* 12489 117
+ 12712 12713
* 5974 51
* 5974 132
+ 12715 12716
= 12717 1
+ 12489 12713
+ 5974 12716
= 12720 12539
= 12716 1
* 5488 117
* 1 12723
* 5973 132
* 5 12725
= 12726 59
* 5973 1
* 117 1418
= 12728 12729
all 6854
spec 86 17 2659
spec 12731 117 12732
spec 12730 117 12733
refl 12724
law 12735
subst 12727 12723 12491 12734 12736
* 5974 1
* 5 12728
= 12738 12739
spec 85 5488 4491
spec 12740 117 12741
subst 12722 12724 12492 12737 12742
refl 12719
law 12744
subst 12721 12713 12492 12743 12745
+ 1 12716
= 12717 12747
spec 53 12489 2659
refl 12714
law 12750
subst 12748 12712 12489 12749 12751
subst 12718 12719 12668 12746 12752
* 5974 309
+ 12715 12738
= 12754 12755
* 12600 8
* 12600 5
* 12600 1
+ 12758 12759
= 12757 12760
all 12761
spec 74 12489 2659
spec 12762 51 12763
spec 12756 117 12764
subst 12711 12714 12668 12753 12765
refl 12678
law 12767
subst 12710 12676 12668 12766 12768
subst 12682 12683 12669 12708 12769
* 12645 1
+ 12738 331
= 12771 12772
* 12601 1
+ 12759 59
= 12774 12775
all 12776
spec 80 12489 2659
spec 12777 17 12778
spec 12773 4982 12779
subst 12667 12678 12669 12770 12780
subst 12667 12669 12506 12675 12781
refl 12664
law 12783
subst 12666 12658 12506 12782 12784
+ 1 12661
= 12662 12786
= 12660 1
* 64 51
* 64 117
+ 12789 12790
* 4466 51
* 4466 132
+ 12792 12793
= 12794 1
+ 64 12790
+ 4466 12793
= 12797 12525
* 4466 1
* 5 70
= 12799 12800
spec 85 5 4491
spec 12801 117 12802
refl 12796
law 12804
subst 12798 12790 12488 12803 12805
+ 1 12793
= 12794 12807
spec 53 64 2659
refl 12791
law 12810
subst 12808 12789 64 12809 12811
subst 12795 12796 12649 12806 12812
* 4466 309
+ 12792 12799
= 12814 12815
* 5488 8
* 5488 5
* 5488 1
+ 12818 12819
= 12817 12820
all 12821
spec 74 64 2659
spec 12822 51 12823
spec 12816 117 12824
subst 12788 12791 12649 12813 12825
refl 12659
law 12827
subst 12787 12657 12649 12826 12828
subst 12663 12664 12650 12785 12829
* 12646 1
+ 12799 12771
= 12831 12832
* 12556 1
+ 12819 59
= 12834 12835
all 12836
spec 80 64 2659
spec 12837 12642 12838
spec 12833 4982 12839
subst 12648 12659 12650 12830 12840
subst 12648 12650 12508 12656 12841
* 12643 376
* 12646 638
= 12844 12831
refl 12843
law 12846
subst 12845 376 4982 5041 12847
* 1 638
= 12501 12849
= 12500 1
+ 64 12489
+ 12852 17
+ 4466 5974
+ 12854 1
+ 4466 12539
= 12855 12856
spec 12635 12489 12636
spec 12857 17 12858
= 12500 6932
= 12499 1
* 1 12549
* 5 25
+ 4466 59
= 12863 12864
spec 73 5 11944
spec 12865 5488 12866
= 12499 59
= 12484 1
= 12484 42
spec 4843 17 4844
refl 522
law 12872
subst 12870 426 5488 12871 12873
subst 12869 12556 12549 12565 12874
refl 525
law 12876
subst 12868 522 12549 12875 12877
subst 12861 12862 12852 12867 12878
refl 526
law 12880
subst 12860 525 12852 12879 12881
subst 12851 12853 12643 12859 12882
refl 527
law 12884
subst 12850 526 12643 12883 12885
subst 12641 12843 12644 12848 12886
subst 12641 12644 12508 12842 12887
refl 528
law 12889
subst 12640 527 12508 12888 12890
subst 12504 12509 12498 12639 12891
subst 12503 528 12498 12892 12890
+ 12492 12549
+ 12489 12894
+ 12488 12895
+ 64 12896
+ 17 12897
+ 17 5973
+ 12513 12899
+ 5974 12900
+ 12510 12901
+ 4466 12902
+ 117 12903
= 12904 1
+ 17 12896
+ 64 12906
+ 117 12902
+ 4466 12908
= 12909 12525
= 12908 1
+ 17 12895
+ 12488 12912
+ 117 12901
+ 12510 12914
= 12915 12532
= 12914 1
+ 17 12894
+ 12489 12918
+ 117 12900
+ 5974 12920
= 12921 12539
= 12920 1
+ 12492 12550
+ 117 12899
+ 12513 12925
= 12926 12546
refl 12924
law 12928
subst 12927 12550 12494 12555 12929
+ 117 12546
+ 12513 118
= 12931 12932
spec 6966 12492 6967
spec 12933 12549 12934
subst 12923 12924 12495 12930 12935
refl 12919
law 12937
subst 12922 12918 12495 12936 12938
+ 117 12539
+ 5974 118
= 12940 12941
spec 6966 12489 6967
spec 12942 12894 12943
subst 12917 12919 12496 12939 12944
refl 12913
law 12946
subst 12916 12912 12496 12945 12947
+ 117 12532
+ 12510 118
= 12949 12950
spec 6966 12488 6967
spec 12951 12895 12952
subst 12911 12913 12497 12948 12953
refl 12907
law 12955
subst 12910 12906 12497 12954 12956
+ 117 12525
+ 4466 118
= 12958 12959
spec 6966 64 6967
spec 12960 12896 12961
subst 12905 12907 12498 12957 12962
= 12486 118
= 12485 1
+ 1 1035
+ 51 12966
* 12967 12549
+ 5 5980
+ 51 12969
* 12970 12899
= 12971 1
+ 12488 12668
+ 64 12973
+ 12549 12974
+ 12510 12670
+ 4466 12976
+ 12899 12977
= 12978 1
+ 12492 5488
+ 12489 12980
+ 12488 12981
+ 64 12982
+ 5 12983
+ 12513 5973
+ 5974 12985
+ 12510 12986
+ 4466 12987
+ 17 12988
= 12989 1
+ 5 12982
+ 64 12991
+ 17 12987
+ 4466 12993
= 12994 12525
= 12993 1
+ 5 12981
+ 12488 12997
+ 17 12986
+ 12510 12999
= 13000 12532
= 12999 1
+ 5 12980
+ 12489 13003
+ 17 12985
+ 5974 13005
= 13006 12539
+ 17 12546
+ 12513 25
= 13008 13009
spec 12131 12492 12132
spec 13010 5488 13011
refl 13004
law 13013
subst 13007 13003 12894 13012 13014
+ 17 12539
+ 5974 25
= 13016 13017
spec 12131 12489 12132
spec 13018 12980 13019
subst 13002 13004 12895 13015 13020
refl 12998
law 13022
subst 13001 12997 12895 13021 13023
+ 17 12532
+ 12510 25
= 13025 13026
spec 12131 12488 12132
spec 13027 12981 13028
subst 12996 12998 12896 13024 13029
refl 12992
law 13031
subst 12995 12991 12896 13030 13032
+ 17 12525
+ 4466 25
= 13034 13035
spec 12131 64 12132
spec 13036 12982 13037
subst 12990 12992 12897 13033 13038
+ 5488 12974
+ 5 13040
+ 5973 12977
+ 17 13042
= 13043 25
= 13042 1
+ 5488 12973
+ 64 13046
+ 5973 12976
+ 4466 13048
= 13049 12525
= 13048 1
+ 5488 12668
+ 12488 13052
+ 5973 12670
+ 12510 13054
= 13055 12532
= 13054 1
+ 5488 12492
+ 12489 13058
+ 5973 12513
+ 5974 13060
= 13061 12539
spec 12563 12492 12564
refl 13059
law 13064
subst 13062 13058 12980 13063 13065
+ 5973 12539
+ 5974 12561
= 13067 13068
+ 5977 8
+ 5977 1
+ 5 13071
= 13070 13072
all 13073
spec 34 5488 2659
spec 13074 12489 13075
spec 13069 12492 13076
subst 13057 13059 12981 13066 13077
refl 13053
law 13079
subst 13056 13052 12981 13078 13080
+ 5973 12532
+ 12510 12561
= 13082 13083
spec 13074 12488 13075
spec 13084 12668 13085
subst 13051 13053 12982 13081 13086
refl 13047
law 13088
subst 13050 13046 12982 13087 13089
+ 5973 12525
+ 4466 12561
= 13091 13092
spec 13074 64 13075
spec 13093 12973 13094
subst 13045 13047 12983 13090 13095
refl 13041
law 13097
subst 13044 13040 12983 13096 13098
+ 12899 1
+ 17 12561
= 13100 13101
spec 11798 5488 11799
spec 13102 12974 13103
subst 12979 13041 12984 13099 13104
subst 12979 12984 12897 13039 13105
* 51 12549
* 12966 12549
+ 13107 13108
* 51 12899
* 12969 12899
+ 13110 13111
= 13112 1
+ 12549 13108
+ 12899 13111
= 13115 13100
= 13111 1
+ 12488 12492
+ 12852 13118
+ 12510 12513
+ 12854 13120
= 13121 1
+ 12489 13118
+ 64 13123
+ 5974 13120
+ 4466 13125
= 13126 12525
+ 5974 12532
+ 12510 12539
= 13128 13129
+ 12600 1
+ 5 13131
= 12603 13132
all 13133
spec 34 12489 2659
spec 13134 12488 13135
spec 13130 12492 13136
refl 13124
law 13138
subst 13127 13123 12973 13137 13139
spec 12857 13118 12858
subst 13122 13124 12974 13140 13141
* 1035 12549
+ 12862 13143
* 5 12899
* 5980 12899
+ 13145 13146
= 13147 1
+ 12852 13143
+ 12854 13146
= 13150 12855
= 13146 1
* 1035 5
* 1035 5488
+ 13153 13154
* 5980 17
* 5980 5973
+ 13156 13157
= 13158 1
+ 12488 13154
+ 12510 13157
= 13161 12532
= 13157 1
* 117 5488
* 1 13164
* 132 5973
* 5 13166
= 13167 59
= 13166 1
* 426 117
* 5963 132
= 13171 4842
refl 13170
law 13173
subst 13172 426 5488 12871 13174
= 1 13171
* 5963 1
* 132 331
= 13177 13178
spec 6007 17 6008
spec 13179 117 13180
subst 13176 13170 13164 13181 13174
subst 13169 13170 12723 13175 13182
subst 13169 12723 12491 12734 13183
refl 13165
law 13185
subst 13168 13164 12491 13184 13186
spec 6845 5488 6846
subst 13163 13165 12492 13187 13188
refl 13160
law 13190
subst 13162 13154 12492 13189 13191
+ 1 13157
= 13158 13193
= 13156 1
* 1 153
* 5 151
= 13197 59
refl 13196
law 13199
subst 13198 153 4830 4845 13200
spec 6845 5 6846
subst 13195 13196 12488 13201 13202
refl 13155
law 13204
subst 13194 13153 12488 13203 13205
subst 13159 13160 13118 13192 13206
* 5980 25
+ 13156 6843
= 13208 13209
* 5982 8
* 5982 5
* 5982 1
+ 13212 13213
= 13211 13214
all 13215
spec 74 1035 2659
spec 13216 5 13217
spec 13210 5488 13218
subst 13152 13155 13118 13207 13219
refl 13149
law 13221
subst 13151 13143 13118 13220 13222
+ 1 13146
= 13147 13224
refl 13144
law 13226
subst 13225 12862 12852 12867 13227
subst 13148 13149 13119 13223 13228
* 12969 1
+ 59 6843
= 13230 13231
spec 79 1035 11970
spec 13232 12549 13233
subst 13117 13144 13119 13229 13234
subst 13117 13119 12974 13142 13235
refl 13114
law 13237
subst 13116 13108 12974 13236 13238
+ 1 13111
= 13112 13240
= 13110 1
* 51 5488
+ 238 13243
* 51 5973
+ 4011 13245
= 13246 1
+ 5 13243
+ 17 13245
= 13249 25
spec 56 5488 2659
refl 13248
law 13252
subst 13250 13243 5488 13251 13253
+ 1 13245
= 13246 13255
refl 13244
law 13257
subst 13256 238 5 4998 13258
subst 13247 13248 12549 13254 13259
* 51 25
+ 4011 55
= 13261 13262
* 51 8
+ 238 55
= 13264 13265
all 13266
spec 74 51 2659
spec 13267 5 13268
spec 13263 5488 13269
subst 13242 13244 12549 13260 13270
refl 13109
law 13272
subst 13241 13107 12549 13271 13273
subst 13113 13114 12975 13239 13274
* 12970 1
+ 55 13230
= 13276 13277
spec 5010 12966 5011
spec 13278 12549 13279
subst 12972 13109 12975 13275 13280
subst 12972 12975 12897 13106 13281
* 12967 522
* 12970 12484
= 13284 13276
refl 13283
law 13286
subst 13285 522 12549 12875 13287
* 1 12484
= 12485 13289
= 743 1
+ 12966 51
+ 12969 51
= 13293 1
+ 51 1035
+ 1 13295
+ 5 309
+ 51 8
= 13297 13298
spec 34 1 2659
spec 33 51 13300
spec 13299 1035 13301
+ 1035 51
+ 1 13303
+ 5980 51
+ 5 13305
= 13306 8
+ 5980 1
+ 1 5980
= 13308 13309
spec 15 1035 2659
spec 13310 51 13311
refl 13304
law 13313
subst 13307 13303 13295 13312 13314
+ 12969 1
+ 5 13308
= 13316 13317
spec 22 1035 11840
spec 13318 51 13319
subst 13294 13304 13296 13315 13320
subst 13294 13296 12967 13302 13321
s 12966
= 1 13293
+ 12966 0
s 13325
+ 12969 0
s 13327
= 13328 198
add0 12966
law 13330
refl 13326
law 13332
subst 13329 13325 12966 13331 13333
addS 12966 0
law 13335
subst 13294 13326 13323 13334 13336
refl 13292
law 13338
subst 13324 13292 13323 13337 13339
= 743 198
= 645 1
* 4982 1
* 4984 5
= 13344 1
+ 55 331
+ 238 4067
= 13347 1
+ 1 331
+ 5 4067
= 13350 8
refl 13349
law 13352
subst 13351 331 1035 6849 13353
+ 1 4067
= 13347 13355
refl 13346
law 13357
subst 13356 55 1 3955 13358
subst 13348 13349 12966 13354 13359
spec 5005 1 5012
subst 13345 13346 12966 13360 13361
= 645 64
refl 381
law 13364
subst 13363 376 4982 5041 13365
subst 13342 13343 12966 13362 13366
refl 521
law 13368
subst 13341 381 12966 13367 13369
subst 13291 13323 13292 13340 13370
subst 13291 13292 12967 13322 13371
refl 523
law 13373
subst 13290 521 12967 13372 13374
subst 12965 13283 12968 13288 13375
subst 12965 12968 12897 13282 13376
refl 524
law 13378
subst 12964 523 12897 13377 13379
subst 12487 12898 12498 12963 13380
subst 12487 12498 528 12893 13381
gen 13382
gen 13383
gen 13384
gen 13385
mp 533 12483 13386
intro 13387
imp 500 11254
all 13389
imp 13390 89
all 13391
imp 13392 89
imp 209 13393
all 13394
spec 13394 1 2659
mp 97 13396 4171
intro 13397
imp 380 11254
all 13399
imp 13400 89
all 13401
imp 13402 89
imp 456 13403
imp 13394 13404
all 13405
imp 3837 511
all 13407
imp 13408 89
all 13409
imp 13410 89
imp 102 13411
ind 13394
* 6 117
s 13414
* 13415 1
* 258 0
s 13417
= 13416 13418
imp 13419 89
all 13420
imp 13421 89
imp 3837 13422
all 13423
spec 13409 0 2659
mp 13424 13425 3865
intro 13426
intro 13427
mp 13412 13413 13428
spec 10457 5 10458
mp 107 13430 10460
mp 456 13431 2659
mp 209 2659 13432
= 7 638
imp 13434 89
all 13435
imp 13436 89
* 9939 17
s 13438
= 11264 13439
imp 13440 89
all 13441
imp 13442 89
imp 13437 13443
all 13444
imp 13445 89
all 13446
imp 13447 89
* 461 5
= 13449 11468
imp 13450 89
all 13451
imp 13452 89
imp 13453 89
all 13454
= 118 117
imp 13456 89
all 13457
imp 13458 89
* 591 5
= 13460 11479
imp 13461 89
all 13462
imp 13463 89
imp 13464 89
all 13465
imp 13466 89
imp 4726 13467
imp 11407 13468
imp 9937 13469
imp 9934 13470
imp 9500 1840
imp 322 13472
all 13473
* 762 5
s 11504
= 13475 13476
imp 13477 89
all 13478
imp 13479 89
imp 13480 89
all 13481
imp 13482 89
imp 456 13483
imp 10064 13484
imp 13474 13485
imp 9983 13486
all 13487
= 309 596
imp 13489 89
all 13490
imp 13491 89
imp 441 2019
imp 322 13493
all 13494
* 795 5
* 9218 1
s 13497
= 13496 13498
imp 13499 89
all 13500
imp 13501 89
imp 13502 89
all 13503
imp 13504 89
imp 456 13505
imp 452 13506
imp 13495 13507
imp 13492 13508
all 13509
all 13510
spec 477 117 2659
spec 13511 17 13512
spec 13488 17 13513
spec 13471 5 13514
mp 437 13515 2659
mp 448 13516 2659
spec 97 17 2659
mp 13459 13517 13518
mp 817 13519 2659
= 7 640
imp 13521 89
all 13522
imp 13523 89
* 11609 17
s 13525
= 11641 13526
imp 13527 89
all 13528
imp 13529 89
imp 13524 13530
all 13531
imp 13532 89
all 13533
imp 13534 89
= 7 866
imp 13536 89
all 13537
imp 13538 89
* 10208 1
* 10239 17
s 13541
= 13540 13542
imp 13543 89
all 13544
imp 13545 89
imp 13539 13546
all 13547
imp 13548 89
all 13549
imp 13550 89
* 132 13526
+ 13552 17
* 11609 13553
s 13554
= 11641 13555
imp 13556 89
all 13557
imp 13558 89
imp 13524 13559
all 13560
* 17 11468
+ 13562 1
spec 13549 13563 2659
* 795 1
= 13565 5
imp 13566 89
all 13567
imp 13568 89
s 11717
* 11313 13570
* 117 13570
+ 13572 5
* 9939 13573
s 13574
= 1 13555
* 11609 1
s 13577
* 132 13578
+ 13579 1
* 11609 13580
s 13581
* 11611 13578
= 13582 13583
* 10239 1
s 13585
* 5 13586
+ 13587 1
* 10239 13588
s 13589
* 10239 5
s 13591
* 13592 13586
= 13590 13593
all 13594
spec 488 9939 2659
spec 13595 117 13596
spec 13584 5 13597
refl 13575
law 13599
subst 13576 13575 13571 13598 13600
imp 4530 89
* 11611 13526
= 11641 13603
imp 13604 89
all 13605
imp 13606 89
* 10239 272
s 13608
= 13565 13609
imp 13610 89
all 13611
imp 13612 89
* 13609 5
= 13565 13614
imp 13615 89
all 13616
imp 13617 89
imp 13613 13618
= 11561 17
imp 13620 89
all 13621
imp 13622 89
= 11561 69
imp 13624 89
all 13625
imp 13626 89
imp 13623 13627
all 13628
* 198 589
s 13630
spec 342 13631 2659
spec 13629 11313 13632
spec 13619 13570 13633
= 13540 13609
imp 13635 89
all 13636
imp 13637 89
imp 11638 13638
spec 13639 1 2659
spec 214 132 11204
spec 345 1 2659
spec 344 132 13642
mp 13524 13643 2659
mp 9365 13641 13644
mp 13602 13645 2659
mp 4141 13640 13646
mp 11645 13634 13647
mp 13607 2659 13648
intro 13649
* 10239 117
s 13651
* 13609 13652
= 13540 13653
imp 13654 89
all 13655
imp 13656 89
subst 3074 1 132 2659 3083
* 866 767
s 13659
* 13660 1
= 13661 5
imp 13662 89
all 13663
imp 13664 89
* 13570 11313
= 1 13603
* 11611 1
* 1 11611
= 13668 13669
spec 66 11313 2659
spec 13670 13570 13671
refl 13571
law 13673
subst 13667 13571 13666 13672 13674
* 9188 1
= 13676 13526
imp 13677 89
all 13678
imp 13679 89
= 13661 13652
imp 13681 89
all 13682
imp 13683 89
* 13652 5
= 13661 13685
imp 13686 89
all 13687
imp 13688 89
imp 13684 13689
* 1286 800
s 13691
* 13692 1
= 13693 17
imp 13694 89
all 13695
imp 13696 89
= 13693 69
imp 13698 89
all 13699
imp 13700 89
imp 13697 13701
all 13702
spec 342 9159 2659
spec 13703 13570 13704
spec 13690 11313 13705
* 9159 17
= 13707 13570
spec 13678 17 2659
mp 13708 13709 2659
intro 13710
mp 13680 13706 13711
subst 13665 13666 13571 13675 13712
subst 13657 132 1 13658 13713
mp 13607 2659 13714
intro 13715
mp 13602 13650 13716
intro 13717
dne 13718
subst 13569 13571 13575 13601 13719
intro 13720
gen 13721
mp 13561 13564 13722
intro 13723
mp 13551 2659 13724
intro 13725
gen 13726
mp 13452 2659 13727
intro 13728
dne 13729
mp 13535 2659 13730
intro 13731
gen 13732
mp 13455 13520 13733
intro 13734
dne 13735
mp 13448 2659 13736
intro 13737
gen 13738
mp 13392 13433 13739
intro 13740
dne 13741
intro 13742
intro 13743
gen 13744
mp 13406 13429 13745
mp 13395 13398 13746
intro 13747
intro 13748
gen 13749
gen 13750
mp 520 13388 13751
intro 13752
* 17 4796
+ 13754 5
* 117 13755
s 13756
= 13757 1
* 17 17
* 5 13759
* 1 13760
+ 1369 4466
+ 13761 13762
+ 51 13763
s 426
* 13765 4796
= 1 13766
= 13766 1
+ 51 4466
+ 51 1369
* 13769 13770
+ 51 5488
* 13772 4831
= 13773 1
+ 13761 4466
+ 13770 13775
* 5 12491
+ 13777 5488
+ 4831 13778
= 13779 1
+ 1369 13775
+ 51 13781
+ 4830 13778
+ 51 13783
= 13784 309
+ 13777 1
+ 4830 13786
+ 4830 1
+ 13777 13788
= 13787 13789
+ 4835 8
+ 5 4836
= 13791 13792
all 13793
spec 34 1369 2659
spec 13794 13761 13795
spec 13790 4466 13796
refl 13782
law 13798
subst 13785 13781 13763 13797 13799
+ 4831 1
+ 51 13788
= 13801 13802
+ 5006 1
= 13804 13298
all 13805
spec 23 51 2659
spec 13806 1369 13807
spec 13803 13775 13808
subst 13780 13782 13764 13800 13809
* 51 13770
* 4466 13770
+ 13811 13812
* 51 4831
* 5488 4831
+ 13814 13815
= 13816 1
+ 13770 13812
+ 4831 13815
= 13819 13801
= 13815 1
+ 4466 13761
+ 5488 1
+ 1 5488
= 13823 13824
spec 15 4466 2659
spec 13825 13761 13826
* 4466 1369
+ 12792 13828
* 5488 51
* 5488 4830
+ 13830 13831
= 13832 1
+ 4466 13828
+ 5488 13831
= 13835 13823
= 13831 1
* 1 13759
* 5 13838
* 5 12490
* 17 13840
= 13841 1
* 64 13759
spec 12801 13759 12802
* 59 13759
* 69 12490
* 1 12490
= 13846 13847
= 70 1369
spec 66 5 2659
spec 13849 1 13850
refl 13845
law 13852
subst 13848 59 64 13851 13853
= 1 13846
spec 5992 1 5993
spec 84 13759 13856
subst 13855 13845 13839 13857 13853
subst 13842 13845 13843 13854 13858
subst 13842 13843 13761 13844 13859
* 17 1369
* 5 13861
* 117 4830
* 17 13863
= 13864 70
= 13863 1
* 1369 17
* 4830 1
* 5 331
= 13868 13869
spec 85 17 4491
spec 13870 17 13871
* 70 17
* 153 117
= 13874 1035
= 331 1035
spec 66 17 2659
spec 13876 1 13877
refl 13873
law 13879
subst 13875 70 1369 13878 13880
= 1 13874
spec 12731 1 12732
spec 5991 17 13883
subst 13882 13873 13861 13884 13880
subst 13866 13873 13867 13881 13885
subst 13866 13867 13838 13872 13886
refl 13862
law 13888
subst 13865 13861 13838 13887 13889
* 17 331
= 12819 13891
spec 5992 17 5993
spec 13892 1369 13893
subst 13837 13862 13839 13890 13894
subst 13837 13839 13761 13860 13895
refl 13834
law 13897
subst 13836 13828 13761 13896 13898
+ 1 13831
= 13832 13900
spec 53 4466 2659
refl 13829
law 13903
subst 13901 12792 4466 13902 13904
subst 13833 13834 13822 13899 13905
* 5488 309
+ 13830 12819
= 13907 13908
* 5973 8
+ 5976 12728
= 13910 13911
all 13912
spec 74 4466 2659
spec 13913 51 13914
spec 13909 1369 13915
subst 13821 13829 13822 13906 13916
subst 13821 13822 13775 13827 13917
refl 13818
law 13919
subst 13820 13812 13775 13918 13920
+ 1 13815
= 13816 13922
= 13814 1
* 51 51
* 51 1369
+ 13925 13926
* 51 4830
+ 13925 13928
= 13929 1
+ 51 13926
+ 51 13928
= 13932 309
spec 56 1369 2659
refl 13931
law 13935
subst 13933 13926 1369 13934 13936
+ 1 13928
= 13929 13938
spec 56 51 2659
refl 13927
law 13941
subst 13939 13925 51 13940 13942
subst 13930 13931 13770 13937 13943
* 51 309
+ 13925 55
= 13945 13946
spec 13267 51 13268
spec 13947 1369 13948
subst 13924 13927 13770 13944 13949
refl 13813
law 13951
subst 13923 13811 13770 13950 13952
subst 13817 13818 13776 13921 13953
* 13772 1
+ 55 12819
= 13955 13956
spec 5010 4466 5011
spec 13957 13770 13958
subst 13774 13813 13776 13954 13959
subst 13774 13776 13764 13810 13960
* 13769 479
* 13772 4796
= 13963 13955
= 4796 1
+ 1369 51
+ 1 4830
= 13788 13967
spec 15 1369 2659
spec 13968 51 13969
s 1369
= 1 4834
= 4834 1
+ 1369 0
s 13974
= 4856 198
add0 1369
law 13977
refl 13975
law 13979
subst 13976 13974 1369 13978 13980
addS 1369 0
law 13982
subst 13973 13975 13971 13981 13983
refl 13966
law 13985
subst 13972 13966 13971 13984 13986
= 4796 198
refl 479
law 13989
subst 13988 70 1369 13878 13990
subst 13965 13971 13966 13987 13991
subst 13965 13966 13770 13970 13992
refl 13962
law 13994
subst 13964 479 13770 13993 13995
* 1 4796
= 13766 13997
= 13765 1
+ 4466 51
spec 13825 51 13826
s 4466
+ 5488 51
= 1 14003
= 14003 1
+ 4466 0
s 14006
+ 5488 0
s 14008
= 14009 198
add0 4466
law 14011
refl 14007
law 14013
subst 14010 14006 4466 14012 14014
addS 4466 0
law 14016
subst 14005 14007 14002 14015 14017
refl 14000
law 14019
subst 14004 14000 14002 14018 14020
= 13765 198
spec 13876 5 13877
refl 484
law 14024
subst 14022 69 4466 14023 14025
subst 13999 14002 14000 14021 14026
subst 13999 14000 13769 14001 14027
refl 485
law 14029
subst 13998 484 13769 14028 14030
subst 13768 13962 13771 13996 14031
subst 13768 13771 13764 13961 14032
subst 13767 485 13764 14033 14030
+ 13763 51
+ 4830 5488
+ 13777 14036
+ 14037 51
= 14038 1
+ 51 13762
+ 13761 14040
+ 13777 309
+ 51 13786
= 14042 14043
* 17 12512
+ 14045 8
+ 14045 1
+ 5 14047
= 14046 14048
all 14049
spec 34 13761 2659
spec 14050 51 14051
spec 14044 13762 14052
+ 13762 51
+ 13761 14054
+ 14036 51
+ 13777 14056
= 14057 13786
= 14056 1
+ 1369 13769
+ 4830 309
= 14061 13802
spec 13794 51 13795
spec 14062 4466 14063
+ 1369 14000
+ 4830 14003
= 14066 13788
refl 14065
law 14068
subst 14067 14000 13769 14001 14069
+ 14036 1
+ 4830 13823
= 14071 14072
+ 4835 5
+ 14074 1
= 14075 13791
all 14076
spec 23 1369 2659
spec 14077 4466 14078
spec 14073 51 14079
subst 14059 14065 14060 14070 14080
subst 14059 14060 14040 14064 14081
refl 14055
law 14083
subst 14058 14054 14040 14082 14084
+ 14037 1
+ 13777 14071
= 14086 14087
+ 14045 5
+ 14089 1
= 14090 14046
all 14091
spec 23 13761 2659
spec 14092 13762 14093
spec 14088 51 14094
subst 14039 14055 14041 14085 14095
subst 14039 14041 13764 14053 14096
s 13763
= 1 14038
+ 13763 0
s 14100
+ 14037 0
s 14102
= 14103 198
add0 13763
law 14105
refl 14101
law 14107
subst 14104 14100 13763 14106 14108
addS 13763 0
law 14110
subst 14039 14101 14098 14109 14111
refl 14035
law 14113
subst 14099 14035 14098 14112 14114
= 13757 198
= 13756 1
* 1 4466
+ 14118 5
+ 1 14119
* 17 14120
* 5 5488
+ 14122 17
+ 5 14123
* 117 14124
= 14125 1
* 17 14119
+ 70 14127
* 117 14123
+ 153 14129
= 14130 1
+ 1369 14127
+ 4830 14129
= 14133 13788
= 14129 1
* 17 14118
+ 14136 69
* 117 14122
+ 14138 426
= 14139 1
+ 13761 69
+ 13777 426
= 14142 13786
refl 14141
law 14144
subst 14143 69 4466 14023 14145
+ 1 426
= 14139 14147
= 14138 1
* 17 4466
* 1 14150
* 5 13164
= 14152 59
= 13164 1
* 4466 17
spec 13892 17 13893
* 69 17
= 13170 1035
refl 14157
law 14159
subst 14158 69 4466 14023 14160
= 1 13170
* 117 70
= 1225 14163
spec 12731 5 12732
spec 14164 17 14165
subst 14162 14157 14150 14166 14160
subst 14154 14157 14155 14161 14167
subst 14154 14155 13760 14156 14168
refl 14151
law 14170
subst 14153 14150 13760 14169 14171
* 1369 4466
spec 13870 4466 13871
* 70 4466
* 153 5488
= 14176 12489
refl 14175
law 14178
subst 14177 70 1369 13878 14179
= 1 14176
spec 5991 4466 13883
subst 14181 14175 14136 14182 14179
subst 14149 14175 14173 14180 14183
subst 14149 14173 14151 14174 14184
subst 14149 14151 13761 14172 14185
refl 14137
law 14187
subst 14148 14136 13761 14186 14188
subst 14140 14141 13775 14146 14189
+ 14122 1
* 117 14191
+ 14138 331
= 14192 14193
spec 12701 14118 12702
spec 14194 5 14195
subst 14135 14137 13775 14190 14196
refl 14132
law 14198
subst 14134 14127 13775 14197 14199
+ 1 14129
= 14130 14201
refl 14128
law 14203
subst 14202 70 1369 13878 14204
subst 14131 14132 13781 14200 14205
spec 12701 1 12702
spec 11907 14119 14207
subst 14126 14128 13781 14206 14208
subst 14126 13781 13763 13797 14209
= 13756 331
= 13755 1
+ 14119 1
+ 14123 5
= 14214 1
+ 14118 13
+ 14122 8
+ 5 14191
= 14217 14218
* 17 5973
+ 14220 8
+ 14220 1
+ 5 14222
= 14221 14223
all 14224
spec 34 14118 2659
spec 14225 1 14226
spec 14219 5 14227
+ 14118 8
+ 14122 18
= 14230 14191
refl 14229
law 14232
subst 14231 8 13 12089 14233
+ 14123 1
+ 14122 25
= 14235 14236
+ 14220 5
+ 14238 1
= 14239 14221
all 14240
spec 23 14118 2659
spec 14241 5 14242
spec 14237 1 14243
subst 14215 14229 14216 14234 14244
subst 14215 14216 14120 14228 14245
= 13755 13
= 13754 1
* 5 13770
* 17 4831
= 14250 1
+ 5 14118
spec 11227 14118 11228
* 5 1369
+ 11891 14254
* 17 4830
+ 11894 14256
= 14257 1
+ 5 14254
+ 17 14256
= 14260 25
= 14256 1
* 64 17
spec 12801 17 12802
* 59 17
* 69 117
= 14266 1035
refl 14265
law 14268
subst 14267 59 64 13851 14269
= 1 14266
spec 84 17 13856
subst 14271 14265 14254 14272 14269
subst 14262 14265 14263 14270 14273
subst 14262 14263 14118 14264 14274
refl 14259
law 14276
subst 14261 14254 14118 14275 14277
+ 1 14256
= 14257 14279
refl 14255
law 14281
subst 14280 11891 5 6644 14282
subst 14258 14259 14252 14278 14283
spec 11923 1369 11924
subst 14251 14255 14252 14284 14285
subst 14251 14252 14119 14253 14286
= 13754 70
refl 480
law 14289
subst 14288 479 13770 13993 14290
subst 14248 14249 14119 14287 14291
refl 481
law 14293
subst 14247 480 14119 14292 14294
subst 14212 14213 14120 14246 14295
refl 482
law 14297
subst 14211 481 14120 14296 14298
subst 14117 14121 13763 14210 14299
refl 483
law 14301
subst 14116 482 13763 14300 14302
subst 13758 14098 14035 14115 14303
subst 13758 14035 13764 14097 14304
subst 13758 13764 485 14034 14305
gen 14306
gen 14307
gen 14308
mp 489 13753 14309
intro 14310
* 8541 5
* 9159 1
s 14313
= 14312 14314
imp 14315 89
all 14316
imp 14317 89
imp 14318 89
all 14319
imp 14320 89
= 58 272
imp 14322 89
all 14323
spec 9936 198 2659
spec 313 1 2659
mp 313 14325 14326
= 118 132
imp 14328 89
all 14329
imp 14330 89
imp 712 191
imp 9787 14332
spec 3854 17 3855
spec 14333 117 14334
+ 198 5
= 14336 17
spec 498 5 2659
+ 6 17
= 14339 1
+ 51 13
+ 173 5
= 1 14342
= 14342 1
+ 6904 5
= 14345 1
+ 51 18
= 14347 309
refl 13298
law 14349
subst 14348 8 13 12089 14350
+ 6904 1
+ 51 25
= 14352 14353
spec 13806 5 13807
spec 14354 1 14355
subst 14346 13298 14341 14351 14356
= 14342 13
= 173 1
spec 11227 51 11228
= 1 6931
= 6931 1
= 6938 198
add0 5
law 14364
refl 4043
law 14366
subst 14363 4042 5 14365 14367
addS 5 0
law 14369
subst 14362 4043 6 14368 14370
refl 4037
law 14372
subst 14361 4037 6 14371 14373
subst 14359 4037 5006 14360 14374
refl 7
law 14376
subst 14358 6 5006 14375 14377
subst 14344 13804 14341 14357 14378
subst 14343 7 14341 14379 14377
+ 309 5
spec 13806 1 13807
spec 13805 5 14382
= 14339 42
refl 14336
law 14385
subst 14384 198 309 4063 14386
subst 14340 14381 14341 14383 14387
subst 14340 14341 7 14380 14388
subst 14340 7 17 2659 14389
mp 14337 14338 14390
intro 14391
mp 500 14335 14392
mp 14331 14393 2659
mp 4726 14327 14394
* 10086 5
s 13676
= 14396 14397
imp 14398 89
all 14399
imp 14400 89
imp 14401 89
all 14402
imp 14403 89
* 8541 1
* 8540 8540
* 8540 14406
s 14407
= 14405 14408
imp 14409 89
all 14410
= 309 8540
imp 14412 89
all 14413
imp 14414 89
spec 424 457 2659
= 309 645
imp 14417 89
all 14418
imp 14419 89
imp 322 14420
imp 11415 14421
spec 329 173 2659
spec 14422 272 14423
mp 11411 14424 11446
mp 9983 14425 2659
mp 14415 14416 14426
* 640 767
s 14428
* 14429 5
s 13661
= 14430 14431
imp 14432 89
all 14433
imp 14434 89
imp 14435 89
all 14436
imp 14437 89
* 638 10085
* 4756 14439
+ 14440 5
* 10086 14441
= 14442 14397
imp 14443 89
all 14444
imp 14445 89
* 376 8540
* 3405 14447
+ 14448 1
spec 14436 14449 2659
* 8541 14449
* 9159 14448
s 14452
= 14451 14453
spec 14444 14448 2659
= 14442 1
* 8541 14448
+ 14457 14405
* 10086 14440
+ 14459 14396
= 14460 1
+ 14457 14408
* 10085 10085
* 10085 14463
s 14464
+ 14459 14465
= 14466 1
* 590 14448
s 14468
+ 14457 14469
* 9097 14440
s 14471
+ 14459 14472
= 14473 1
+ 8541 590
* 14475 14448
s 14476
+ 10086 9097
* 14478 14440
s 14479
* 1 14440
s 14481
= 14480 14482
= 1 9188
= 9188 1
+ 376 173
* 14486 589
s 14487
+ 638 376
* 14489 596
s 14490
= 14491 1
+ 8540 590
s 14493
= 1 14478
+ 10086 1
+ 10085 1
s 14497
= 14496 14498
spec 11 8540 2659
spec 14499 590 14500
refl 14475
law 14502
subst 14495 14475 14494 14501 14503
= 14491 198
* 14489 1
+ 648 381
= 14506 14507
+ 640 5
* 14509 1
+ 10684 59
= 14510 14511
all 14512
spec 80 376 2659
spec 14513 173 14514
spec 14508 589 14515
refl 14488
law 14517
subst 14505 14487 14493 14516 14518
subst 14492 14494 14475 14504 14519
s 4481
= 9188 14521
+ 376 17
s 14523
= 1 14489
addS 376 17
law 14526
refl 14486
law 14528
subst 14525 14486 14524 14527 14529
= 640 198
+ 638 117
= 1 14532
refl 14523
law 14534
subst 14533 14523 132 2659 14535
refl 638
law 14537
subst 14531 132 14523 14536 14538
subst 12060 14524 14486 14530 14539
refl 9159
law 14541
subst 14522 638 14486 14540 14542
subst 14485 14488 14475 14520 14543
subst 14484 9159 14475 14544 14542
refl 14477
law 14546
subst 14483 14475 9159 14545 14547
+ 14457 14468
s 14549
+ 14459 14471
s 14551
= 14552 198
= 1 14479
* 14478 1
* 10086 1
* 9097 1
+ 14556 14557
= 14555 14558
+ 14429 5
* 14560 1
* 14429 1
+ 14562 59
= 14561 14563
all 14564
spec 80 8541 2659
spec 14565 590 14566
spec 14559 14448 14567
refl 14476
law 14569
subst 14554 14476 14549 14568 14570
refl 14550
law 14572
subst 14553 14549 14476 14571 14573
addS 14457 14468
law 14575
subst 14474 14550 14477 14574 14576
subst 14474 14477 14453 14548 14577
+ 14459 198
= 14466 14579
= 1 14471
= 14471 1
* 173 3405
* 589 14447
* 14583 14584
* 596 14439
* 1 14586
= 14587 14464
* 376 4756
= 1 14589
= 14589 1
* 173 5
* 376 14592
* 376 17
* 638 14594
= 14595 648
refl 14593
law 14597
subst 14596 14592 589 2659 14598
+ 14122 4830
+ 4466 14600
+ 5 14601
= 1 14595
= 14595 1
+ 5 4466
* 4982 14605
* 4984 12493
= 14607 1
+ 14605 14600
+ 12493 1
+ 17 13823
= 14610 14611
spec 11798 4466 11799
spec 14612 14600 14613
* 51 14605
* 117 14605
+ 14615 14616
* 51 12493
* 132 12493
+ 14618 14619
= 14620 1
+ 14605 14616
+ 12493 14619
= 14623 14610
= 14619 1
+ 4830 14122
spec 4838 14122 4839
* 117 4466
+ 153 14628
* 132 5488
+ 151 14630
= 14631 1
+ 4830 14628
+ 4835 14630
= 14634 4836
= 14630 1
* 5 426
* 17 5963
= 14638 70
refl 14637
law 14640
subst 14639 426 5488 12871 14641
* 4830 17
spec 5988 17 5994
* 153 17
* 151 117
= 14646 1035
refl 14645
law 14648
subst 14647 153 4830 4845 14649
= 1 14646
spec 6003 17 6009
subst 14651 14645 14628 14652 14649
subst 14636 14645 14643 14650 14653
subst 14636 14643 14637 14644 14654
subst 14636 14637 14122 14642 14655
refl 14633
law 14657
subst 14635 14628 14122 14656 14658
+ 1 14630
= 14631 14660
refl 14629
law 14662
subst 14661 153 4830 4845 14663
subst 14632 14633 14626 14659 14664
* 132 25
+ 151 1418
= 14666 14667
* 272 8
+ 4106 1273
= 14669 14670
all 14671
spec 74 117 2659
spec 14672 5 14673
spec 14668 4466 14674
subst 14625 14629 14626 14665 14675
subst 14625 14626 14600 14627 14676
refl 14622
law 14678
subst 14624 14616 14600 14677 14679
+ 1 14619
= 14620 14681
= 14618 1
* 51 4466
+ 238 14684
+ 4011 13243
= 14686 1
+ 5 14684
+ 17 13243
= 14689 25
spec 56 4466 2659
refl 14688
law 14692
subst 14690 14684 4466 14691 14693
+ 1 13243
= 14686 14695
refl 14685
law 14697
subst 14696 238 5 4998 14698
subst 14687 14688 14605 14694 14699
spec 13263 4466 13269
subst 14683 14685 14605 14700 14701
refl 14617
law 14703
subst 14682 14615 14605 14702 14704
subst 14621 14622 14609 14680 14705
spec 5005 14605 5012
subst 14608 14617 14609 14706 14707
subst 14608 14609 14602 14614 14708
* 4982 14592
* 4984 14594
= 14711 5003
= 14594 1
* 6904 5
* 4982 17
= 14715 1
+ 238 69
+ 4011 426
= 14718 1
+ 5 69
+ 17 426
= 14721 25
refl 14720
law 14723
subst 14722 69 4466 14023 14724
= 14718 14147
refl 14717
law 14727
subst 14726 238 5 4998 14728
subst 14719 14720 14605 14725 14729
= 13343 13346
spec 5010 17 5011
spec 14731 5 14732
subst 14716 14717 14605 14730 14733
= 14594 1369
refl 14592
law 14736
subst 14735 173 6904 6949 14737
subst 14713 14714 14605 14734 14738
refl 14710
law 14740
subst 14712 14592 14605 14739 14741
* 1 14594
= 14595 14743
subst 14744 376 4982 5041 14598
subst 14604 14710 14606 14742 14745
subst 14604 14606 14602 14709 14746
subst 14603 14593 14602 14747 14598
* 6904 4979
+ 17 4835
* 4982 14750
= 14751 1
+ 4466 14122
+ 4979 14753
+ 5488 14220
+ 14750 14755
= 14756 1
+ 4830 14753
+ 5 14758
+ 4835 14755
+ 17 14760
= 14761 25
= 14760 1
+ 4466 14626
+ 4835 14220
+ 5488 14765
= 14766 13823
refl 14764
law 14768
subst 14767 14626 14600 14627 14769
+ 4835 13823
+ 5488 4836
= 14771 14772
+ 874 8
+ 874 1
+ 5 14775
= 14774 14776
all 14777
spec 34 4830 2659
spec 14778 4466 14779
spec 14773 14122 14780
subst 14763 14764 14601 14770 14781
refl 14759
law 14783
subst 14762 14758 14601 14782 14784
+ 14750 1
+ 17 4836
= 14786 14787
spec 11798 4830 11799
spec 14788 14753 14789
subst 14757 14759 14602 14785 14790
* 51 4979
* 17 4979
+ 14792 14793
* 51 14750
* 117 14750
+ 14795 14796
= 14797 1
+ 4979 14793
+ 14750 14796
= 14800 14786
= 14796 1
+ 69 14256
* 117 4835
+ 426 14804
= 14805 1
+ 4466 14256
+ 5488 14804
= 14808 13823
= 14804 1
* 4466 117
spec 13892 117 13893
* 426 132
= 14813 4842
refl 14266
law 14815
subst 14814 69 4466 14023 14816
= 1 14813
spec 14164 117 14165
subst 14818 14266 14256 14819 14816
subst 14810 14266 14811 14817 14820
subst 14810 14811 14122 14812 14821
refl 14807
law 14823
subst 14809 14256 14122 14822 14824
+ 1 14804
= 14805 14826
refl 14803
law 14828
subst 14827 69 4466 14023 14829
subst 14806 14807 14753 14825 14830
* 117 25
+ 426 331
= 14832 14833
spec 12701 5 12702
spec 14834 4830 14835
subst 14802 14803 14753 14831 14836
refl 14799
law 14838
subst 14801 14793 14753 14837 14839
+ 1 14796
= 14797 14841
= 14795 1
+ 238 13928
* 51 4835
+ 4011 14845
= 14846 1
+ 5 13928
+ 17 14845
= 14849 25
spec 56 4830 2659
refl 14848
law 14852
subst 14850 13928 4830 14851 14853
+ 1 14845
= 14846 14855
refl 14844
law 14857
subst 14856 238 5 4998 14858
subst 14847 14848 4979 14854 14859
spec 13263 4830 13269
subst 14843 14844 4979 14860 14861
refl 14794
law 14863
subst 14842 14792 4979 14862 14864
subst 14798 14799 14754 14840 14865
spec 14731 4979 14732
subst 14752 14794 14754 14866 14867
subst 14752 14754 14602 14791 14868
* 6904 3405
* 4982 4756
= 14871 13343
refl 14870
law 14873
subst 14872 3405 4979 5045 14874
* 1 4756
= 14589 14876
refl 14583
law 14878
subst 14877 173 6904 6949 14879
subst 14591 14870 14749 14875 14880
subst 14591 14749 14602 14869 14881
subst 14591 14602 14593 14748 14882
subst 14591 14593 8540 14599 14883
subst 14590 14583 8540 14884 14879
* 10085 1
= 14886 14464
= 1 14586
= 14586 1
* 589 376
* 14890 8540
* 596 638
* 14892 10085
* 1 10085
= 14893 14894
spec 4482 376 4483
refl 14891
law 14897
subst 14895 14890 8540 14896 14898
= 1 14893
* 14892 1
* 596 648
= 14901 14902
spec 4510 376 4511
spec 14903 8540 14904
subst 14900 14891 14584 14905 14898
subst 14889 14891 14406 14899 14906
refl 14584
law 14908
subst 14888 14584 14406 14907 14909
refl 14407
law 14911
subst 14887 14406 14584 14910 14912
subst 14588 8540 14583 14885 14913
* 4756 1
* 9097 14915
* 14589 1921
= 14916 14917
* 9143 59
* 645 2099
= 14919 14920
all 14921
* 7523 59
* 1008 70
= 14923 14924
all 14925
all 14926
spec 432 173 2659
spec 14927 589 14928
spec 14922 3405 14929
spec 14918 14447 14930
subst 14582 14585 14407 14914 14931
refl 14468
law 14933
subst 14581 14468 14407 14932 14934
refl 14462
law 14936
subst 14580 14407 14468 14935 14937
subst 14467 14470 14453 14578 14938
+ 14459 1
= 14460 14940
refl 14458
law 14942
subst 14941 14405 14408 2659 14943
subst 14461 14462 14453 14939 14944
+ 14440 1
* 10086 14946
+ 14459 14556
= 14947 14948
* 14429 8
+ 14430 14562
= 14950 14951
all 14952
spec 74 8541 2659
spec 14953 14448 14954
spec 14949 1 14955
subst 14456 14458 14453 14945 14956
mp 14454 14455 14957
intro 14958
mp 14446 14450 14959
intro 14960
mp 14438 2659 14961
intro 14962
gen 14963
mp 14411 14427 14964
intro 14965
dne 14966
mp 14404 2659 14967
intro 14968
gen 14969
mp 14324 14395 14970
intro 14971
dne 14972
mp 14321 2659 14973
intro 14974
gen 14975
mp 455 2659 14976
intro 14977
dne 14978
intro 14979
intro 14980
intro 14981
intro 14982
gen 14983
gen 14984
gen 14985
gen 14986
mp 478 14311 14987
intro 14988
* 5963 69
= 14990 1
* 117 83
* 117 69
* 132 14993
= 14994 1
* 117 12800
* 151 153
= 1 14997
spec 6003 70 6009
refl 428
law 15000
subst 14998 428 14996 14999 15001
= 14994 1418
= 14993 1
* 17 153
= 1 15005
= 15005 1
= 15005 70
refl 12800
law 15009
subst 15008 70 1369 13878 15010
subst 15007 14254 14118 14275 15011
subst 15006 12800 14118 15012 15010
* 17 64
= 14628 1
* 1 69
= 14637 59
refl 15016
law 15018
subst 15017 69 4466 14023 15019
* 1369 5
spec 13870 5 13871
* 70 5
= 14645 1369
refl 15023
law 15025
subst 15024 70 1369 13878 15026
= 1 14645
spec 5991 5 13883
subst 15028 15023 15014 15029 15026
subst 15015 15023 15021 15027 15030
subst 15015 15021 15016 15022 15031
subst 15015 15016 14118 15020 15032
= 14993 331
refl 83
law 15035
subst 15034 59 64 13851 15036
subst 15004 15014 14118 15033 15037
subst 15004 14118 12800 15013 15038
refl 14992
law 15040
subst 15003 83 12800 15039 15041
subst 14995 14996 428 15002 15042
spec 13179 59 13180
subst 14991 14992 428 15043 15044
gen 15045
gen 15046
gen 15047
gen 15048
mp 433 14989 15049
intro 15050
spec 415 1 2659
mp 322 15052 2659
* 173 1
* 17 13759
s 15055
= 15054 15056
imp 15057 89
all 15058
imp 15059 89
s 59
* 6 15061
= 15062 419
spec 15058 15061 2659
s 64
* 198 15065
* 1 1
* 1 15067
s 15068
= 15066 15069
subst 5513 5 198 2659 5515
* 6 5
s 15072
* 8776 15073
= 15074 1
+ 15067 15068
+ 15067 15076
+ 15067 15077
+ 1 15078
+ 1 15079
+ 1 15080
+ 51 15081
+ 51 15082
* 198 198
* 198 15084
s 15085
* 6 6
* 6 15087
s 15088
= 1 15089
= 15089 1
+ 15082 51
+ 417 418
+ 417 15093
+ 417 15094
+ 5 15095
+ 5 15096
+ 5 15097
+ 51 15098
+ 15099 51
= 15100 1
+ 15081 51
+ 51 15102
+ 15098 51
+ 51 15104
= 15105 309
= 15104 1
+ 51 15080
+ 1 15108
spec 13299 15080 13301
+ 15080 51
+ 1 15111
+ 15097 51
+ 5 15113
= 15114 8
= 15113 1
+ 51 15079
+ 1 15117
spec 13299 15079 13301
+ 15079 51
+ 1 15120
+ 15096 51
+ 5 15122
= 15123 8
= 15122 1
+ 51 15078
+ 1 15126
spec 13299 15078 13301
+ 15078 51
+ 1 15129
+ 15095 51
+ 5 15131
= 15132 8
= 15131 1
+ 51 15077
+ 15067 15135
+ 417 309
+ 417 1
+ 51 15138
= 15137 15139
+ 13759 8
+ 13759 1
+ 5 15142
= 15141 15143
all 15144
spec 34 15067 2659
spec 15145 51 15146
spec 15140 15077 15147
+ 15077 51
+ 15067 15149
+ 15094 51
+ 417 15151
= 15152 15138
= 15151 1
+ 51 15076
+ 15067 15155
spec 15140 15076 15147
+ 15076 51
+ 15067 15158
+ 15093 51
+ 417 15160
= 15161 15138
= 15160 1
+ 51 15068
+ 15067 15164
spec 15140 15068 15147
+ 15068 51
+ 15067 15167
+ 418 51
+ 417 15169
= 15170 15138
+ 418 1
+ 1 418
= 15172 15173
spec 15 15068 2659
spec 15174 51 15175
refl 15168
law 15177
subst 15171 15167 15164 15176 15178
+ 15093 1
+ 417 15172
= 15180 15181
+ 13759 5
+ 15183 1
= 15184 15141
all 15185
spec 23 15067 2659
spec 15186 15068 15187
spec 15182 51 15188
subst 15163 15168 15165 15179 15189
subst 15163 15165 15155 15166 15190
refl 15159
law 15192
subst 15162 15158 15155 15191 15193
+ 15094 1
+ 417 15180
= 15195 15196
spec 15186 15076 15187
spec 15197 51 15198
subst 15154 15159 15156 15194 15199
subst 15154 15156 15135 15157 15200
refl 15150
law 15202
subst 15153 15149 15135 15201 15203
+ 15095 1
+ 417 15195
= 15205 15206
spec 15186 15077 15187
spec 15207 51 15208
subst 15134 15150 15136 15204 15209
subst 15134 15136 15126 15148 15210
refl 15130
law 15212
subst 15133 15129 15126 15211 15213
+ 15096 1
+ 5 15205
= 15215 15216
spec 22 15078 11840
spec 15217 51 15218
subst 15125 15130 15127 15214 15219
subst 15125 15127 15117 15128 15220
refl 15121
law 15222
subst 15124 15120 15117 15221 15223
+ 15097 1
+ 5 15215
= 15225 15226
spec 22 15079 11840
spec 15227 51 15228
subst 15116 15121 15118 15224 15229
subst 15116 15118 15108 15119 15230
refl 15112
law 15232
subst 15115 15111 15108 15231 15233
+ 15098 1
+ 5 15225
= 15235 15236
spec 22 15080 11840
spec 15237 51 15238
subst 15107 15112 15109 15234 15239
subst 15107 15109 15082 15110 15240
refl 15103
law 15242
subst 15106 15102 15082 15241 15243
+ 15099 1
+ 51 15235
= 15245 15246
spec 13806 15081 13807
spec 15247 51 15248
subst 15101 15103 15083 15244 15249
s 15082
= 1 15100
+ 15082 0
s 15253
+ 15099 0
s 15255
= 15256 198
add0 15082
law 15258
refl 15254
law 15260
subst 15257 15253 15082 15259 15261
addS 15082 0
law 15263
subst 15101 15254 15251 15262 15264
refl 15092
law 15266
subst 15252 15092 15251 15265 15267
= 15089 198
= 15088 1
+ 1 15067
+ 1 15271
+ 51 15272
* 309 15273
+ 5 417
+ 5 15275
+ 51 15276
* 5006 15277
= 15278 1
+ 1 15077
+ 15273 15280
+ 5 15094
+ 15277 15282
= 15283 1
+ 15272 15280
+ 51 15285
+ 15276 15282
+ 51 15287
= 15288 309
= 15287 1
+ 15271 15280
+ 1 15291
+ 15275 15282
+ 5 15293
= 15294 8
= 15293 1
+ 15067 15280
+ 1 15297
+ 417 15282
+ 5 15299
= 15300 8
+ 417 8
+ 5 15138
= 15302 15303
spec 15145 1 15146
spec 15304 15077 15305
refl 15298
law 15307
subst 15301 15297 15079 15306 15308
+ 15275 1
= 15310 15303
spec 22 15067 11840
spec 15311 15280 15312
subst 15296 15298 15080 15309 15313
refl 15292
law 15315
subst 15295 15291 15080 15314 15316
+ 15276 1
+ 5 15310
= 15318 15319
spec 22 15271 11840
spec 15320 15280 15321
subst 15290 15292 15081 15317 15322
refl 15286
law 15324
subst 15289 15285 15081 15323 15325
+ 15277 1
+ 51 15318
= 15327 15328
spec 13806 15272 13807
spec 15329 15280 15330
subst 15284 15286 15082 15326 15331
* 51 15273
* 1 15273
+ 15333 15334
* 51 15277
* 5 15277
+ 15336 15337
= 15338 1
+ 15273 15334
+ 15277 15337
= 15341 15327
= 15337 1
* 1 15272
+ 52 15344
* 5 15276
+ 11891 15346
= 15347 1
+ 1 15344
+ 5 15346
= 15350 8
= 15346 1
* 1 15271
+ 15067 15353
* 5 15275
+ 417 15355
= 15356 15138
* 5 8
+ 417 59
= 15358 15359
spec 73 1 11944
spec 15360 15067 15361
refl 15354
law 15363
subst 15357 15353 15076 15362 15364
spec 15360 15271 15361
subst 15352 15354 15077 15365 15366
refl 15349
law 15368
subst 15351 15344 15077 15367 15369
+ 1 15346
= 15347 15371
refl 15345
law 15373
subst 15372 52 1 11952 15374
subst 15348 15349 15280 15370 15375
spec 11959 15272 11960
subst 15343 15345 15280 15376 15377
refl 15340
law 15379
subst 15342 15334 15280 15378 15380
+ 1 15337
= 15338 15382
= 15336 1
* 51 15272
+ 13925 15385
* 51 15276
+ 13925 15387
= 15388 1
+ 51 15385
+ 51 15387
= 15391 309
= 15387 1
* 51 15271
+ 55 15394
* 51 15275
+ 238 15396
= 15397 1
+ 1 15394
+ 5 15396
= 15400 8
= 15396 1
* 51 15067
+ 55 15403
* 51 417
+ 238 15405
= 15406 1
+ 1 15403
+ 5 15405
= 15409 8
spec 56 15067 2659
refl 15408
law 15412
subst 15410 15403 15067 15411 15413
+ 1 15405
= 15406 15415
refl 15404
law 15417
subst 15416 55 1 3955 15418
subst 15407 15408 15271 15414 15419
spec 13267 1 13268
spec 13266 15067 15421
subst 15402 15404 15271 15420 15422
refl 15399
law 15424
subst 15401 15394 15271 15423 15425
+ 1 15396
= 15397 15427
refl 15395
law 15429
subst 15428 55 1 3955 15430
subst 15398 15399 15272 15426 15431
spec 13266 15271 15421
subst 15393 15395 15272 15432 15433
refl 15390
law 15435
subst 15392 15385 15272 15434 15436
+ 1 15387
= 15388 15438
refl 15386
law 15440
subst 15439 13925 51 13940 15441
subst 15389 15390 15273 15437 15442
spec 13947 15272 13948
subst 15384 15386 15273 15443 15444
refl 15335
law 15446
subst 15383 15333 15273 15445 15447
subst 15339 15340 15281 15381 15448
spec 5010 1 5011
spec 5009 15273 15450
subst 15279 15335 15281 15449 15451
subst 15279 15281 15082 15332 15452
* 309 15084
* 5006 15087
= 15455 5007
= 15087 1
* 309 309
* 5006 5006
= 15459 1
+ 309 15271
spec 13805 15271 14382
* 1 309
+ 13945 15463
* 51 5006
* 5 5006
+ 15465 15466
= 15467 1
+ 309 15463
+ 5006 15466
= 15470 13804
= 15466 1
+ 52 15067
+ 11891 417
+ 1 417
= 15474 15475
refl 15473
law 15477
subst 15476 52 1 11952 15478
spec 11959 1 11960
subst 15472 15473 15271 15479 15480
refl 15469
law 15482
subst 15471 15463 15271 15481 15483
+ 1 15466
= 15467 15485
= 15465 1
+ 13925 238
= 15488 1
+ 51 55
+ 51 238
= 15491 309
refl 15490
law 15493
subst 15492 55 1 3955 15494
+ 1 238
= 15488 15496
refl 13946
law 15498
subst 15497 13925 51 13940 15499
subst 15489 15490 309 15495 15500
spec 13947 1 13948
subst 15487 13946 309 15501 15502
refl 15464
law 15504
subst 15486 13945 309 15503 15505
subst 15468 15469 15461 15484 15506
spec 5009 309 15450
subst 15460 15464 15461 15507 15508
subst 15460 15461 15273 15462 15509
* 309 198
* 5006 6
= 15512 5007
refl 15511
law 15514
subst 15513 198 309 4063 15515
* 1 6
= 15087 15517
refl 15084
law 15519
subst 15518 198 309 4063 15520
subst 15457 15511 15458 15516 15521
subst 15457 15458 15273 15510 15522
refl 15454
law 15524
subst 15456 15084 15273 15523 15525
* 1 15087
= 15088 15527
refl 15085
law 15529
subst 15528 198 309 4063 15530
subst 15270 15454 15274 15526 15531
subst 15270 15274 15082 15453 15532
refl 15086
law 15534
subst 15269 15085 15082 15533 15535
subst 15091 15251 15092 15268 15536
subst 15091 15092 15083 15250 15537
subst 15090 15086 15083 15538 15535
+ 51 309
+ 51 15271
* 15540 15541
+ 51 5006
+ 51 15275
* 15543 15544
= 15545 1
+ 1 15280
+ 51 15547
+ 15541 15548
+ 5 15282
+ 51 15550
+ 15544 15551
= 15552 1
+ 15271 15548
+ 51 15554
+ 15275 15551
+ 51 15556
= 15557 309
= 15556 1
+ 15067 15548
+ 1 15560
+ 417 15551
+ 5 15562
= 15563 8
= 15562 1
+ 15067 15547
+ 51 15566
+ 417 15550
+ 51 15568
= 15569 309
= 15568 1
spec 15304 15280 15305
subst 15571 15298 15080 15309 15572
refl 15567
law 15574
subst 15570 15566 15080 15573 15575
spec 15140 15547 15147
subst 15565 15567 15108 15576 15577
refl 15561
law 15579
subst 15564 15560 15108 15578 15580
spec 15311 15548 15312
subst 15559 15561 15109 15581 15582
subst 15559 15109 15082 15110 15583
refl 15555
law 15585
subst 15558 15554 15082 15584 15586
+ 15544 1
+ 51 15310
= 15588 15589
spec 13806 15271 13807
spec 15590 15548 15591
subst 15553 15555 15083 15587 15592
* 51 15541
* 309 15541
+ 15594 15595
* 51 15544
* 5006 15544
+ 15597 15598
= 15599 1
+ 15541 15595
+ 15544 15598
= 15602 15588
= 15598 1
+ 1 15076
+ 15541 15605
+ 5 15093
+ 15544 15607
= 15608 1
+ 15271 15605
+ 51 15610
+ 15275 15607
+ 51 15612
= 15613 309
= 15612 1
+ 15067 15605
+ 1 15616
+ 417 15607
+ 5 15618
= 15619 8
spec 15304 15076 15305
refl 15617
law 15622
subst 15620 15616 15280 15621 15623
spec 15311 15605 15312
subst 15615 15617 15547 15624 15625
refl 15611
law 15627
subst 15614 15610 15547 15626 15628
spec 15590 15605 15591
subst 15609 15611 15548 15629 15630
* 1 15541
+ 15594 15632
* 5 15544
+ 15597 15634
= 15635 1
+ 15541 15632
+ 15544 15634
= 15638 15588
= 15634 1
+ 52 15353
+ 11891 15355
= 15642 1
+ 1 15353
+ 5 15355
= 15645 8
refl 15644
law 15647
subst 15646 15353 15076 15362 15648
+ 1 15355
= 15642 15650
refl 15641
law 15652
subst 15651 52 1 11952 15653
subst 15643 15644 15605 15649 15654
spec 11959 15271 11960
subst 15640 15641 15605 15655 15656
refl 15637
law 15658
subst 15639 15632 15605 15657 15659
+ 1 15634
= 15635 15661
= 15597 1
+ 13925 15394
+ 13925 15396
= 15665 1
+ 51 15394
+ 51 15396
= 15668 309
refl 15667
law 15670
subst 15669 15394 15271 15423 15671
= 15665 15427
refl 15664
law 15674
subst 15673 13925 51 13940 15675
subst 15666 15667 15541 15672 15676
spec 13947 15271 13948
subst 15663 15664 15541 15677 15678
refl 15633
law 15680
subst 15662 15594 15541 15679 15681
subst 15636 15637 15606 15660 15682
spec 5009 15541 15450
subst 15604 15633 15606 15683 15684
subst 15604 15606 15548 15631 15685
refl 15601
law 15687
subst 15603 15595 15548 15686 15688
+ 1 15598
= 15599 15690
refl 15596
law 15692
subst 15691 15594 15541 15679 15693
subst 15600 15601 15549 15689 15694
* 15543 1
+ 55 5007
= 15696 15697
spec 5010 309 5011
spec 15698 15541 15699
subst 15546 15596 15549 15695 15700
subst 15546 15549 15083 15593 15701
* 198 1
s 15703
* 15540 15704
* 15543 15073
= 15706 15696
= 15073 1
+ 15271 51
+ 15275 51
= 15710 1
+ 51 15067
+ 1 15712
spec 13299 15067 13301
+ 15067 51
+ 1 15715
+ 417 51
+ 5 15717
= 15718 8
= 15138 15475
spec 15 15067 2659
spec 15720 51 15721
refl 15716
law 15723
subst 15719 15715 15712 15722 15724
spec 15311 51 15312
subst 15711 15716 15713 15725 15726
subst 15711 15713 15541 15714 15727
s 15271
= 1 15710
+ 15271 0
s 15731
+ 15275 0
s 15733
= 15734 198
add0 15271
law 15736
refl 15732
law 15738
subst 15735 15731 15271 15737 15739
addS 15271 0
law 15741
subst 15711 15732 15729 15740 15742
refl 15709
law 15744
subst 15730 15709 15729 15743 15745
= 15073 198
= 15072 1
* 309 1
* 5006 5
= 15750 1
+ 55 15067
+ 238 417
= 15753 15475
refl 15752
law 15755
subst 15754 55 1 3955 15756
spec 5009 1 15450
subst 15751 15752 15271 15757 15758
= 15072 64
refl 15703
law 15761
subst 15760 198 309 4063 15762
subst 15748 15749 15271 15759 15763
refl 15704
law 15765
subst 15747 15703 15271 15764 15766
subst 15708 15729 15709 15746 15767
subst 15708 15709 15541 15728 15768
refl 15705
law 15770
subst 15707 15704 15541 15769 15771
* 1 15073
= 15074 15773
s 198
= 8776 1
+ 309 51
+ 5006 51
= 15778 1
+ 51 4034
+ 51 4037
= 15781 309
refl 15780
law 15783
subst 15782 4034 309 4036 15784
spec 13805 51 14382
subst 15779 15780 15540 15785 15786
s 309
= 1 15778
+ 309 0
s 15790
+ 5006 0
s 15792
= 15793 198
add0 309
law 15795
refl 15791
law 15797
subst 15794 15790 309 15796 15798
addS 309 0
law 15800
subst 15779 15791 15788 15799 15801
refl 15777
law 15803
subst 15789 15777 15788 15802 15804
= 8776 198
refl 15775
law 15807
subst 15806 198 309 4063 15808
subst 15776 15788 15777 15805 15809
subst 15776 15777 15540 15787 15810
* 15775 15704
refl 15812
law 15813
subst 15774 15775 15540 15811 15814
subst 15075 15705 15542 15772 15815
subst 15075 15542 15083 15702 15816
subst 15075 15083 15086 15539 15817
subst 15070 198 5 15071 15818
mp 15063 15064 15819
intro 15820
mp 15060 2659 15821
intro 15822
gen 15823
mp 201 15053 15824
intro 15825
dne 15826
intro 15827
gen 15828
mp 425 15051 15829
intro 15830
spec 203 1 2659
imp 322 4148
spec 194 0 2659
spec 15833 1 15834
mp 322 15835 2659
mp 4147 15836 4155
intro 15837
mp 197 15832 15838
intro 15839
gen 15840
mp 416 15831 15841
intro 15842
imp 403 89
all 15844
= 10478 17
imp 15846 89
all 15847
imp 15848 89
imp 15849 89
imp 693 15850
imp 15851 89
imp 15852 89
all 15853
imp 15854 89
* 198 5
spec 393 15856 2659
spec 15855 17 15857
imp 701 89
all 15859
imp 15860 89
spec 15859 1 2659
imp 10485 701
* 458 1
+ 15864 5
= 15865 589
imp 15866 89
all 15867
imp 15868 89
imp 15869 89
imp 8265 15870
imp 15871 89
imp 15872 8274
all 15873
= 396 596
imp 15875 89
all 15876
imp 15877 89
imp 15878 89
imp 262 15879
imp 15880 89
= 596 264
imp 15882 89
all 15883
imp 15884 89
imp 15885 89
imp 262 15886
imp 15887 89
imp 15881 15888
all 15889
all 15890
spec 407 117 2659
spec 15891 17 15892
spec 15874 5 15893
spec 15863 1 15894
mp 403 15895 2659
mp 271 15862 15896
intro 15897
mp 15861 2659 15898
intro 15899
gen 15900
mp 15845 15858 15901
intro 15902
dne 15903
gen 15904
gen 15905
gen 15906
mp 414 15843 15907
intro 15908
mp 402 2659 10624
intro 15910
dne 15911
mp 262 2659 15912
mp 400 2659 2659
intro 15914
intro 15915
mp 402 2659 15916
intro 15917
dne 15918
spec 541 1 2659
= 1 10637
subst 15921 396 132 2659 10647
subst 4528 396 264 10648 15922
mp 265 15920 15923
intro 15924
mp 543 2659 15925
intro 15926
gen 15927
mp 399 15919 15928
intro 15929
dne 15930
mp 268 15913 15931
intro 15932
intro 15933
gen 15934
gen 15935
gen 15936
gen 15937
mp 408 15909 15938
intro 15939
= 382 173
imp 15941 89
all 15942
imp 15943 89
imp 15944 89
imp 380 15945
imp 15946 89
imp 15947 89
all 15948
imp 15949 89
imp 392 15950
all 15951
+ 15054 5
= 15953 0
imp 15954 89
all 15955
imp 15956 89
imp 15957 89
imp 3821 15958
imp 15959 89
imp 15960 89
all 15961
imp 15962 89
ind 392
+ 58 0
= 15965 0
imp 15966 89
all 15967
imp 15968 89
imp 15969 89
imp 313 15970
imp 15971 89
spec 15961 0 2659
mp 313 2659 14326
* 198 0
+ 15975 0
= 15976 0
spec 15967 0 2659
* 6 0
+ 15979 0
= 15980 1
mul0 198
law 15982
add0 15975
law 15984
subst 15981 15975 0 15983 15985
mp 15977 15978 15986
intro 15987
mp 15969 15974 15988
intro 15989
mp 15972 15973 15990
intro 15991
mp 15963 15964 15992
+ 648 5
= 15994 376
imp 15995 89
all 15996
imp 15997 89
imp 15998 89
imp 13437 15999
imp 16000 89
imp 16001 89
all 16002
imp 16003 89
mp 386 2659 2659
intro 16005
intro 16006
mp 388 2659 16007
intro 16008
dne 16009
+ 10684 5
= 16011 638
imp 16012 89
all 16013
imp 16014 89
imp 16015 89
imp 13524 16016
imp 16017 89
imp 16018 89
all 16019
imp 16020 89
= 6 376
imp 16022 89
= 8479 638
imp 16024 89
all 16025
imp 16026 89
+ 648 173
= 16028 376
imp 16029 89
all 16030
imp 16031 89
imp 16032 89
imp 16027 16033
imp 16034 89
spec 16019 6 2659
imp 14359 89
= 8484 5
imp 16038 89
all 16039
imp 16040 89
imp 16037 16041
imp 3851 16042
spec 215 6 2659
spec 16043 376 16044
mp 9808 16045 2659
mp 16023 16046 2659
mp 16027 2659 16047
+ 381 6
= 16049 173
spec 16030 1 2659
+ 645 173
= 16052 1
s 382
s 10669
= 16055 198
refl 16054
law 16057
subst 16056 382 17 2659 16058
addS 381 5
law 16060
subst 16053 16054 173 16059 16061
mp 16050 16051 16062
intro 16063
mp 16032 16048 16064
intro 16065
mp 16035 16036 16066
intro 16067
mp 16021 2659 16068
intro 16069
+ 648 0
= 16071 376
imp 16072 89
all 16073
imp 16074 89
imp 16075 89
imp 11415 16076
imp 16077 89
spec 16019 0 2659
spec 313 117 2659
mp 11415 2659 16080
* 376 198
+ 16082 0
= 16083 173
spec 16073 198 2659
+ 11109 0
= 16086 1
+ 381 376
= 10951 1
+ 64 1
+ 64 173
= 16090 16091
= 1 638
= 1 173
refl 6
law 16095
subst 16094 6 376 2659 16096
refl 376
law 16098
subst 16093 376 6 16097 16099
+ 58 6
refl 16101
law 16102
subst 16092 6 376 16100 16103
subst 16089 16049 173 16062 16104
mulS 376 1
law 16106
add0 16082
law 16108
subst 16087 16082 16088 16107 16109
subst 16087 16088 173 16105 16110
mp 16084 16085 16111
intro 16112
mp 16075 16081 16113
intro 16114
mp 16078 16079 16115
intro 16116
mp 16021 2659 16117
intro 16118
mp 16023 16070 16119
intro 16120
dne 16121
mp 16021 2659 16122
intro 16123
gen 16124
mp 385 16010 16125
intro 16126
dne 16127
intro 16128
mp 388 2659 10842
intro 16130
dne 16131
mp 380 16129 16132
mp 16004 2659 16133
intro 16134
gen 16135
mp 391 2659 16136
intro 16137
dne 16138
intro 16139
gen 16140
mp 15952 15993 16141
gen 16142
mp 394 15940 16143
intro 16144
= 8 376
imp 16146 89
all 16147
imp 16148 89
imp 16149 361
imp 322 16150
all 16151
imp 16152 365
imp 16153 89
imp 16154 89
imp 322 16155
imp 16156 89
imp 16157 89
all 16158
imp 16159 89
imp 373 16160
all 16161
imp 221 89
all 16163
imp 16164 89
imp 16165 361
imp 322 16166
all 16167
imp 16168 205
imp 16169 89
imp 16170 89
imp 322 16171
imp 16172 89
imp 16173 89
all 16174
imp 16175 89
ind 373
= 59 173
imp 16178 89
all 16179
imp 16180 89
imp 16165 16181
imp 322 16182
all 16183
imp 107 89
imp 16184 16185
imp 16186 89
imp 16187 89
imp 313 16188
imp 16189 89
spec 16174 198 2659
= 309 0
imp 16192 89
all 16193
imp 16194 89
spec 186 0 2659
imp 113 322
imp 318 16197
all 16198
spec 130 51 2659
spec 16199 1 16200
spec 16198 0 16201
mp 322 16202 2659
mp 16165 16203 2659
mp 16195 16196 16204
intro 16205
dne 16206
intro 16207
intro 16208
gen 16209
mp 16184 2659 16210
mp 107 16211 10460
intro 16212
mp 16187 15974 16213
intro 16214
mp 16190 16191 16215
intro 16216
mp 16176 16177 16217
= 8 638
imp 16219 89
all 16220
imp 16221 89
imp 16222 361
imp 322 16223
all 16224
imp 712 89
imp 16225 16226
imp 16227 89
imp 16228 89
imp 322 16229
imp 16230 89
imp 16231 89
all 16232
imp 16233 89
* 5 173
= 309 16235
imp 16236 89
all 16237
imp 16238 89
* 17 376
= 59 16240
imp 16241 89
all 16242
imp 16243 89
imp 16149 16244
imp 322 16245
all 16246
= 118 16235
imp 16248 89
all 16249
imp 16250 89
imp 16251 89
imp 16247 16252
imp 16253 89
imp 16254 89
imp 16239 16255
imp 16256 89
spec 16232 15517 2659
= 309 173
imp 16259 89
all 16260
imp 16261 89
spec 329 1 2659
spec 328 6 16263
mp 322 16264 2659
spec 313 5 2659
mp 16262 16265 16266
mp 16239 2659 16267
imp 16094 89
= 70 117
imp 16270 89
all 16271
imp 16272 89
= 70 153
imp 16274 89
all 16275
imp 16276 89
imp 16273 16277
spec 342 1 2659
spec 341 5 16279
spec 16278 173 16280
imp 441 493
imp 322 16282
spec 16283 1 2659
mp 322 16284 2659
spec 344 17 13642
spec 214 173 11204
mp 16149 16287 2659
mp 16269 16288 2659
mp 380 16286 16289
mp 357 16285 16290
mp 361 16281 16291
mp 16244 2659 16292
intro 16293
= 64 16235
spec 16242 5 2659
= 1369 16240
subst 3074 1 173 2659 3083
* 1 376
= 381 16299
spec 66 173 2659
spec 16300 5 16301
subst 16297 173 1 16298 16302
mp 16295 16296 16303
intro 16304
mp 16244 2659 16305
intro 16306
mp 16269 16294 16307
intro 16308
dne 16309
intro 16310
intro 16311
gen 16312
mp 16247 2659 16313
= 8 16235
imp 16315 89
all 16316
imp 16317 89
spec 9609 1 9610
spec 11360 15517 16319
mp 126 16320 2659
spec 352 1 2659
spec 351 6 16322
mp 16262 16323 16266
mp 16318 16321 16324
mp 16251 16314 16325
intro 16326
mp 16254 16268 16327
intro 16328
mp 16257 16258 16329
intro 16330
intro 16331
mp 126 2659 2659
intro 16333
intro 16334
mp 366 2659 16335
intro 16336
dne 16337
mp 126 16332 16338
intro 16339
mp 364 2659 2659
intro 16341
intro 16342
mp 366 2659 16343
intro 16344
dne 16345
mp 364 16340 16346
intro 16347
mp 367 2659 2659
intro 16349
intro 16350
mp 369 2659 16351
intro 16352
dne 16353
mp 367 16348 16354
intro 16355
mp 369 2659 9765
intro 16357
dne 16358
mp 322 16356 16359
intro 16360
mp 370 16361 2659
mp 16234 2659 16362
intro 16363
gen 16364
mp 372 2659 16365
intro 16366
dne 16367
intro 16368
gen 16369
mp 16162 16218 16370
gen 16371
mp 375 16145 16372
intro 16373
+ 11894 1
= 16375 69
imp 16376 89
all 16377
imp 16378 89
= 25 11894
imp 16380 89
all 16381
imp 16382 89
= 118 12688
imp 16384 89
all 16385
imp 16386 89
+ 12688 1
= 16388 5
imp 16389 89
all 16390
imp 16391 89
imp 16392 126
imp 16387 16393
spec 11361 11891 11362
spec 16394 59 16395
= 5 11891
spec 3071 11891 3072
= 1 11894
refl 11891
law 16400
subst 16399 11891 5 6644 16401
mp 16397 16398 16402
mp 16383 16396 16403
= 16388 153
imp 16405 89
all 16406
imp 16407 89
imp 322 16408
imp 13459 16409
= 152 4067
imp 16411 89
all 16412
imp 16413 89
imp 113 16414
imp 11407 16415
all 16416
= 4082 153
imp 16418 89
all 16419
imp 16420 89
imp 113 16421
imp 2690 16422
all 16423
all 16424
spec 162 5 2659
spec 16425 5 16426
spec 16417 51 16427
spec 16410 1 16428
mp 9800 16429 9802
mp 322 16430 2659
mp 16379 16404 16431
intro 16432
gen 16433
gen 16434
mp 353 16374 16435
intro 16436
+ 6931 1
= 16438 4037
imp 16439 89
all 16440
imp 16441 89
= 6982 18
imp 16443 89
all 16444
imp 16445 89
imp 16446 1319
all 16447
spec 171 5 2659
spec 16448 1 16449
spec 169 51 16450
= 174 4037
imp 16452 89
all 16453
imp 16454 89
= 16438 173
imp 16456 89
all 16457
imp 16458 89
+ 5017 1
= 16460 376
imp 16461 89
all 16462
imp 16463 89
= 16460 5
imp 16465 89
all 16466
imp 16467 89
imp 3851 16468
imp 16464 16469
+ 5022 1
= 16471 17
imp 16472 89
all 16473
imp 16474 89
= 16471 5
imp 16476 89
all 16477
imp 16478 89
imp 113 16479
imp 16475 16480
all 16481
spec 130 4037 2659
spec 16482 6 16483
spec 16470 4034 16484
= 4037 6
imp 14362 16468
spec 115 4037 2659
spec 16487 6 16488
subst 16094 6 5006 14375 16096
subst 14362 5006 6 16490 14360
mp 16486 16489 16491
mp 16459 16485 16492
= 7 4037
imp 16494 89
all 16495
imp 16496 89
= 742 173
imp 16498 89
all 16499
imp 16500 89
imp 191 3851
imp 16501 16502
spec 7727 198 7728
spec 16503 4034 16504
mp 178 16505 2659
= 198 4034
spec 4029 4034 4030
subst 4038 4034 309 4036 4054
subst 4028 309 4034 16509 4063
mp 16507 16508 16510
mp 16497 16506 16511
mp 16455 16493 16512
mp 16442 16451 16513
intro 16514
gen 16515
gen 16516
mp 346 16437 16517
intro 16518
= 1418 426
imp 16520 89
all 16521
imp 16522 89
* 117 64
= 16524 69
spec 16521 64 2659
* 132 4466
= 16527 1
* 331 5
* 4067 17
= 16530 1369
refl 16529
law 16532
subst 16531 331 17 2659 16533
= 1 16530
spec 6854 5 6855
subst 16535 16529 16524 16536 16533
subst 16528 16529 69 16534 16537
mp 16525 16526 16538
intro 16539
mp 16523 2659 16540
intro 16541
gen 16542
mp 334 2659 16543
intro 16544
dne 16545
intro 16546
gen 16547
gen 16548
gen 16549
mp 343 16519 16550
intro 16551
+ 13925 1
= 16553 69
imp 16554 89
all 16555
imp 16556 89
= 309 13925
imp 16558 89
all 16559
imp 16560 89
= 16553 5
imp 16562 89
all 16563
imp 16564 89
imp 16565 322
imp 16561 16566
spec 16199 13925 16200
spec 16567 59 16568
= 51 13925
= 51 1
imp 16571 322
spec 115 51 2659
spec 16572 13925 16573
= 1 13925
refl 13925
law 16576
subst 16575 13925 51 13940 16577
mp 16570 16574 16578
mp 16561 16569 16579
= 16553 153
imp 16581 89
all 16582
imp 16583 89
imp 322 16584
imp 570 16585
= 11426 4067
imp 16587 89
all 16588
imp 16589 89
imp 113 16590
imp 437 16591
all 16592
spec 11441 5 11442
spec 16593 51 16594
spec 16586 1 16595
mp 318 16596 2659
mp 322 16597 2659
mp 16557 16580 16598
intro 16599
intro 16600
gen 16601
gen 16602
mp 330 16552 16603
intro 16604
imp 102 313
spec 180 0 2659
spec 16606 1 16607
mp 102 16608 3859
gen 16609
mp 314 16605 16610
intro 16611
= 51 245
imp 16613 89
all 16614
imp 16615 89
imp 16616 89
imp 243 16617
imp 16618 89
= 51 264
imp 16620 89
all 16621
imp 16622 89
imp 16623 89
imp 262 16624
imp 16625 89
s 5980
+ 16627 1
= 16628 278
imp 16629 89
all 16630
imp 16631 89
+ 283 5980
= 51 16633
imp 16634 89
all 16635
imp 16636 89
imp 16637 89
imp 16632 16638
imp 16639 89
imp 16626 16640
imp 256 16641
all 16642
all 16643
imp 16619 89
imp 16644 16645
imp 16646 89
imp 16647 89
imp 16619 16648
imp 16649 89
imp 16650 89
all 16651
imp 16652 89
spec 305 51 2659
s 13925
= 237 16655
imp 16656 89
all 16657
imp 16658 89
* 1 16655
+ 16660 51
= 51 16661
imp 16662 89
all 16663
imp 16664 89
imp 16665 89
imp 16659 16666
imp 16667 89
* 173 51
s 16669
= 7 16670
imp 16671 89
all 16672
imp 16673 89
* 1 16670
+ 16675 5
= 51 16676
imp 16677 89
all 16678
imp 16679 89
imp 16680 89
imp 16674 16681
imp 16682 89
+ 4851 1
* 276 51
s 16685
= 16684 16686
imp 16687 89
all 16688
imp 16689 89
* 1 16686
+ 16691 4830
= 51 16692
imp 16693 89
all 16694
imp 16695 89
imp 16696 89
imp 16690 16697
imp 16698 89
imp 16683 16699
imp 256 16700
all 16701
all 16702
imp 16668 89
imp 16703 16704
imp 16705 89
imp 16706 89
imp 16668 16707
imp 16708 89
spec 16651 51 2659
+ 236 0
= 16711 16655
spec 16657 0 2659
= 16711 1
+ 51 51
= 1 16655
= 16655 1
= 1 16715
= 16715 1
+ 51 0
s 16720
= 16721 198
add0 51
law 16723
refl 16721
law 16725
subst 16722 16720 51 16724 16726
addS 51 0
law 16728
subst 16719 16721 236 16727 16729
refl 16715
law 16731
subst 16718 16715 236 16730 16732
= 16655 198
refl 16655
law 16735
subst 16734 13925 51 13940 16736
subst 16717 236 16715 16733 16737
subst 16716 16655 16715 16738 16736
+ 16715 0
add0 16715
law 16741
= 16711 4040
refl 16711
law 16744
subst 16743 236 16715 16733 16745
subst 16714 16740 16715 16742 16746
subst 16714 16715 16655 16739 16747
mp 16712 16713 16748
intro 16749
mp 16659 2659 16750
* 0 16655
+ 16752 51
= 51 16753
spec 16663 0 2659
= 1 16753
= 16753 1
+ 0 51
spec 3 51 2659
= 16753 4034
= 16752 1
* 0 16715
spec 49 16715 2659
= 16752 48
refl 16752
law 16765
subst 16764 16655 16715 16738 16766
subst 16761 16762 0 16763 16767
refl 16753
law 16769
subst 16760 16752 0 16768 16770
subst 16757 16758 51 16759 16771
subst 16756 16753 51 16772 16770
mp 16754 16755 16773
intro 16774
mp 16665 16751 16775
intro 16776
mp 16668 2659 16777
mp 16703 2659 9864
mp 16668 16779 16777
intro 16780
mp 16706 16778 16781
intro 16782
mp 16709 16710 16783
intro 16784
mp 16653 16654 16785
intro 16786
gen 16787
mp 308 16612 16788
intro 16789
imp 122 89
= 226 225
= 225 5948
= 17 117
imp 16793 16794
imp 14331 16795
= 5948 226
= 117 5
imp 16797 16798
imp 1319 16799
all 16800
spec 231 5 2659
spec 16801 17 16802
spec 16796 1 16803
imp 16226 441
spec 211 17 2659
spec 16805 5 16806
mp 16791 16807 2659
mp 452 16804 16808
* 117 6
= 1 16810
refl 225
law 16812
subst 16811 225 226 2659 16813
mp 16792 16809 16814
subst 5513 5 17 16815 5515
mp 37 2659 16816
intro 16817
= 5948 225
imp 16819 7409
imp 137 16820
* 132 198
= 16822 226
= 132 5
imp 16823 16824
imp 9606 16825
all 16826
spec 231 17 2659
spec 16827 5 16828
spec 16821 1 16829
mp 122 16830 2659
mp 227 16831 2659
mp 37 2659 16832
intro 16833
mp 16791 16818 16834
intro 16835
dne 16836
intro 16837
gen 16838
gen 16839
gen 16840
mp 235 16790 16841
intro 16842
= 15517 0
= 132 133
= 1 5027
refl 5025
law 16847
subst 16846 5025 117 5031 16848
subst 16845 0 1 4155 16849
subst 7410 118 17 2659 16850
intro 16851
= 16090 0
= 12525 0
imp 16854 196
spec 223 64 2659
spec 16855 1 16856
+ 4466 5
= 16858 1
= 1 16235
mulS 1 5
law 16861
refl 15517
law 16863
subst 16860 15517 16090 16862 16864
subst 16859 15517 0 2659 16865
mp 16853 16857 16866
mp 196 16852 16867
intro 16868
+ 16810 15517
+ 16810 0
= 16870 16871
+ 1 16235
= 16873 4040
= 16235 0
imp 16874 16875
+ 1 16240
= 16877 13
= 16240 5
imp 16878 16879
all 16880
spec 46 15517 2659
spec 16881 0 16882
spec 16876 16810 16883
* 132 173
+ 16885 16235
= 16886 1
* 118 6
* 6981 173
= 16889 1
* 17 6
* 117 173
= 16892 1
+ 16885 0
= 1 16894
add0 16810
law 16896
refl 16871
law 16898
subst 16895 16871 16810 16897 16899
= 1 16885
refl 16810
law 16902
subst 16901 16810 16891 2659 16903
subst 16893 16810 16871 16900 16904
* 1 173
= 16889 16906
refl 16888
law 16908
subst 16907 118 17 2659 16909
subst 16890 16891 16871 16905 16910
+ 4830 117
+ 64 16912
+ 1 16913
= 1 16889
* 6932 5006
+ 5 132
* 16917 6904
= 16918 1
+ 1 64
+ 16920 16912
+ 14605 1
+ 5 12525
= 16922 16923
spec 22 64 11840
spec 16924 16912 16925
* 1 5006
* 117 5006
+ 16927 16928
* 5 6904
* 132 6904
+ 16930 16931
= 16932 1
+ 16920 16928
+ 14605 16931
= 16935 16922
= 16931 1
+ 117 4830
spec 5019 4830 5020
+ 12688 153
* 132 51
+ 16941 151
= 16942 1
+ 117 153
+ 132 151
= 16945 133
refl 16944
law 16947
subst 16946 153 4830 4845 16948
= 16942 4996
spec 53 117 2659
refl 16940
law 16952
subst 16950 12688 117 16951 16953
subst 16943 16944 16938 16949 16954
* 132 309
+ 16941 1418
= 16956 16957
spec 14672 51 14673
spec 16958 5 16959
subst 16937 16940 16938 16955 16960
subst 16937 16938 16912 16939 16961
refl 16934
law 16963
subst 16936 16928 16912 16962 16964
+ 1 16931
= 16932 16966
= 16930 1
+ 52 64
+ 11891 4466
+ 1 4466
= 16970 16971
refl 16969
law 16973
subst 16972 52 1 11952 16974
spec 11959 5 11960
subst 16968 16969 16920 16975 16976
refl 16929
law 16978
subst 16967 16927 16920 16977 16979
subst 16933 16934 16921 16965 16980
* 16917 1
+ 59 1418
= 16982 16983
spec 79 117 11970
spec 16984 5006 16985
subst 16919 16929 16921 16981 16986
subst 16919 16921 16914 16926 16987
* 6932 6
* 16917 173
= 16990 16982
refl 16989
law 16992
subst 16991 6 5006 14375 16993
spec 5019 1 5020
subst 16907 118 6932 16995 16909
subst 16890 16989 16916 16994 16996
subst 16890 16916 16914 16988 16997
subst 16915 16888 16914 16998 16909
+ 16912 16920
+ 4835 132
+ 17001 14605
= 17002 1
+ 64 117
+ 1 17004
+ 4830 17005
+ 4466 132
+ 5 17007
+ 4835 17008
= 17009 1
+ 4830 17004
+ 1 17011
+ 4835 17007
+ 5 17013
= 17014 8
+ 4835 12525
+ 4466 4836
= 17016 17017
spec 14778 64 14779
spec 17018 117 17019
refl 17012
law 17021
subst 17015 17011 16913 17020 17022
spec 14778 1 14779
spec 13793 17004 17024
subst 17010 17012 16914 17023 17025
+ 117 16920
+ 4830 17027
+ 132 14605
+ 4835 17029
= 17030 4836
= 17029 1
+ 117 64
+ 1 17033
+ 132 4466
+ 5 17035
= 17036 8
spec 5019 64 5020
refl 17034
law 17039
subst 17037 17033 17004 17038 17040
spec 6965 64 12295
subst 17032 17034 17005 17041 17042
refl 17028
law 17044
subst 17031 17027 17005 17043 17045
+ 17001 1
+ 4835 133
= 17047 17048
+ 874 5
+ 17050 1
= 17051 14774
all 17052
spec 23 4830 2659
spec 17053 117 17054
spec 17049 16920 17055
subst 17003 17028 17006 17046 17056
subst 17003 17006 16914 17026 17057
+ 16912 15517
+ 17001 16235
= 17060 17047
= 16235 1
= 16235 59
subst 17063 6 5006 14375 16864
subst 17062 16927 16920 16977 17064
refl 17059
law 17066
subst 17061 15517 16920 17065 17067
= 16886 16873
= 16885 1
= 16885 1418
subst 17071 6 5006 14375 16903
subst 17070 16928 16912 16962 17072
refl 16870
law 17074
subst 17069 16810 16912 17073 17075
subst 16887 17059 17000 17068 17076
subst 16887 17000 16914 17058 17077
subst 16887 16914 16888 16999 17078
subst 16887 16888 16871 16911 17079
mp 16872 16884 17080
mp 16844 16869 17081
mp 7409 2659 17082
intro 17083
gen 17084
mp 121 2659 17085
intro 17086
dne 17087
intro 17088
intro 17089
gen 17090
gen 17091
gen 17092
mp 232 16843 17093
intro 17094
+ 5 198
= 17096 0
= 198 0
imp 17097 17098
imp 222 17099
all 17100
= 4040 0
imp 17102 3873
ind 222
mp 17103 17104 3935
= 9 0
nz 8
law 17107
s 18
= 17109 1
+ 17 6
= 1 17111
addS 5 1
law 17113
refl 17096
law 17115
subst 17112 17096 9 17114 17116
subst 17110 17096 0 2659 17117
mp 17106 17108 17118
intro 17119
dne 17120
intro 17121
intro 17122
gen 17123
mp 17101 17105 17124
gen 17125
mp 224 17095 17126
intro 17127
spec 7727 1 7728
spec 3853 5 17129
spec 8763 1 8764
mp 113 17131 2659
mp 192 17132 2659
mp 191 17130 17133
mp 209 17134 2659
mp 9845 9846 17135
intro 17136
dne 17137
intro 17138
intro 17139
gen 17140
gen 17141
mp 220 17128 17142
intro 17143
mp 197 15832 2659
spec 1447 1 2659
+ 638 5
= 17147 1
= 1 138
refl 140
law 17150
subst 17149 140 17 2659 17151
subst 1510 17 140 17152 7420
= 17147 133
+ 51 6932
+ 117 198
+ 132 6
= 1 17157
= 17157 1
+ 132 5006
= 17160 1
+ 51 6981
= 17162 309
refl 6961
law 17164
subst 17163 118 6932 16995 17165
+ 132 309
+ 51 133
= 17167 17168
spec 12287 51 12288
spec 17169 1 17170
subst 17161 6961 17155 17166 17171
= 17157 133
refl 17156
law 17174
subst 17173 198 309 4063 17175
subst 17159 6960 17155 17172 17176
subst 17158 17156 17155 17177 17175
+ 4982 1
+ 4984 5
= 17180 1
+ 4984 1
= 17182 17168
spec 13806 117 13807
spec 17183 1 17184
subst 17181 6961 17155 17166 17185
= 17147 13
refl 742
law 17188
subst 17187 376 4982 5041 17189
subst 17148 17179 17155 17186 17190
subst 17148 17155 17156 17178 17191
subst 17154 198 5 15071 17192
subst 17148 140 17 17153 17193
mp 3844 17146 17194
intro 17195
mp 1449 2659 17196
intro 17197
gen 17198
mp 201 17145 17199
intro 17200
dne 17201
mp 3847 2659 17202
intro 17203
= 117 118
subst 17205 0 1 4155 6682
subst 8010 25 5 2659 17206
mp 37 2659 17207
intro 17208
dne 17209
mp 3847 2659 17210
intro 17211
mp 197 17204 17212
intro 17213
dne 17214
mp 3847 2659 17215
intro 17216
gen 17217
mp 112 2659 17218
intro 17219
dne 17220
intro 17221
intro 17222
gen 17223
gen 17224
mp 216 17144 17225
intro 17226
imp 191 89
= 8 173
imp 17229 89
all 17230
imp 17231 89
imp 17228 17232
all 17233
imp 211 17234
all 17235
imp 102 89
imp 17237 16165
all 17238
ind 211
mp 102 2659 3859
intro 17241
dne 17242
intro 17243
gen 17244
mp 17239 17240 17245
= 25 376
imp 17247 89
all 17248
imp 17249 89
spec 180 1 2659
spec 179 17 17251
spec 16805 1 2659
= 639 6
imp 17254 89
all 17255
imp 17256 89
imp 712 17257
spec 180 17 2659
spec 17258 1 17259
mp 126 17260 2659
subst 7724 198 5 15071 17261
mp 3847 2659 17262
intro 17263
mp 365 17253 17264
mp 357 17252 17265
subst 16222 198 5 15071 17266
mp 17250 2659 17267
intro 17268
gen 17269
mp 201 17145 17270
intro 17271
dne 17272
mp 17232 2659 17273
intro 17274
spec 102 6 2659
subst 16149 0 1 4155 17276
mp 17232 2659 17277
intro 17278
mp 197 17275 17279
intro 17280
dne 17281
intro 17282
gen 17283
intro 17284
gen 17285
mp 17236 17246 17286
mp 212 17227 17287
intro 17288
imp 17098 89
= 6 198
imp 17291 89
all 17292
imp 17293 89
imp 17290 17294
imp 203 17295
all 17296
imp 3873 89
= 0 198
imp 17299 89
all 17300
imp 17301 89
imp 17298 17302
ind 203
mp 3873 2659 3934
intro 17305
dne 17306
intro 17307
mp 17303 17304 17308
= 198 198
spec 17292 1 2659
refl 198
law 17312
mp 17310 17311 17313
intro 17314
intro 17315
intro 17316
gen 17317
mp 17297 17309 17318
mp 204 17289 17319
intro 17320
mp 191 17130 2659
spec 115 1 2659
spec 114 5 17323
subst 5513 5 1 2659 5515
mp 3074 17324 17325
mp 209 17322 17326
mp 9845 9846 17327
intro 17328
intro 17329
gen 17330
gen 17331
mp 195 17321 17332
intro 17333
nz 1
law 17335
= 17096 4042
+ 1 6
= 17338 4040
= 6 0
imp 17339 17340
+ 1 173
= 17342 13
= 173 5
imp 17343 17344
all 17345
spec 46 198 2659
spec 17346 0 17347
spec 17341 5 17348
= 17111 1
= 1 6676
refl 4042
law 17352
subst 17351 4042 5 14365 17353
subst 14344 5 4042 17354 2659
+ 17 5006
= 17356 1
+ 17 309
= 17358 14353
spec 12131 51 12132
spec 17359 1 17360
subst 17357 13298 14341 14351 17361
= 17111 25
subst 17363 198 309 4063 17116
subst 17350 13297 14341 17362 17364
subst 17350 14341 7 14380 17365
subst 17350 7 4042 17355 17366
mp 17337 17349 17367
mp 17098 17336 17368
mp 89 2659 17369
intro 17370
gen 17371
mp 184 2659 17372
intro 17373
dne 17374
intro 17375
gen 17376
mp 187 17334 17377
intro 17378
spec 16499 1 2659
+ 376 5
= 17381 198
= 1 140
refl 25
law 17384
subst 17383 25 5 2659 17385
subst 5513 5 25 17386 5515
= 17381 1
+ 51 42
s 25
s 140
= 1 17391
= 17391 1
+ 42 51
+ 5 117
+ 17395 51
= 17396 1
+ 1 6904
spec 13299 17 13301
+ 1 6931
+ 5 5017
= 17401 8
refl 17400
law 17403
subst 17402 6931 6904 6935 17404
+ 17395 1
= 17406 12129
spec 22 17 11840
spec 17407 51 17408
subst 17397 17400 17398 17405 17409
subst 17397 17398 17389 17399 17410
s 42
= 1 17396
+ 42 0
s 17414
+ 17395 0
s 17416
= 17417 198
add0 42
law 17419
refl 17415
law 17421
subst 17418 17414 42 17420 17422
addS 42 0
law 17424
subst 17397 17415 17412 17423 17425
refl 17394
law 17427
subst 17413 17394 17412 17426 17428
= 17391 198
spec 6933 1 6934
refl 17390
law 17432
subst 17430 25 42 17431 17433
subst 17393 17412 17394 17429 17434
subst 17393 17394 17389 17411 17435
subst 17392 17390 17389 17436 17433
+ 4982 5
= 17438 1
+ 51 140
= 17440 309
refl 14353
law 17442
subst 17441 25 42 17431 17443
= 17179 6961
spec 13806 17 13807
spec 17445 1 17446
subst 17439 14353 17389 17444 17447
= 17381 13
refl 174
law 17450
subst 17449 173 6904 6949 17451
subst 17388 14352 17389 17448 17452
subst 17388 17389 17390 17437 17453
subst 17382 25 5 17387 17454
mp 175 17380 17455
intro 17456
mp 16501 2659 17457
intro 17458
gen 17459
mp 112 2659 17460
intro 17461
dne 17462
intro 17463
gen 17464
gen 17465
mp 181 17379 17466
intro 17467
spec 135 1 2659
+ 118 5
= 17470 18
= 6982 118
= 6981 117
imp 17472 17473
= 9313 8
= 9312 5
imp 17475 17476
all 17477
spec 40 118 2659
spec 17478 17 17479
spec 17474 5 17480
+ 6981 17
= 17482 1
+ 1 17395
+ 138 5
= 1 17485
= 17485 1
+ 6899 5
= 17488 1
+ 5 6932
spec 32 117 12147
+ 17 6981
= 17492 25
refl 12129
law 17494
subst 17493 118 6932 16995 17495
+ 6899 1
+ 17 133
= 17497 17498
spec 11798 117 11799
spec 17499 1 17500
subst 17489 12129 17490 17496 17501
subst 17489 17490 17484 17491 17502
= 17485 13
spec 5019 5 5020
refl 164
law 17506
subst 17504 140 17395 17505 17507
subst 17487 17406 17484 17503 17508
subst 17486 164 17484 17509 17507
+ 6932 5
+ 16917 17
= 17512 1
+ 1 140
+ 5 138
= 17515 8
refl 17514
law 17517
subst 17516 140 17395 17505 17518
+ 16917 1
= 17520 6964
spec 22 117 11840
spec 17521 5 17522
subst 17513 17514 17484 17519 17523
= 17482 42
refl 17470
law 17526
subst 17525 118 6932 16995 17527
subst 17483 17511 17484 17524 17528
subst 17483 17484 164 17510 17529
subst 17483 164 18 2659 17530
mp 17471 17481 17531
mp 119 17469 17532
intro 17533
mp 137 2659 17534
intro 17535
gen 17536
mp 167 2659 17537
intro 17538
dne 17539
intro 17540
gen 17541
gen 17542
gen 17543
mp 172 17468 17544
intro 17545
= 4923 151
imp 17547 89
all 17548
imp 17549 89
= 4935 1115
imp 17551 89
all 17552
imp 17553 89
+ 4830 1418
+ 1115 17555
= 17556 151
spec 17552 17555 2659
+ 4835 64
+ 4782 17559
= 17560 1035
= 1 11687
refl 552
law 17563
subst 17562 552 132 2659 17564
subst 1570 132 552 17565 10640
* 11687 5
+ 4835 17567
+ 4782 17568
* 11687 1
= 17569 17570
= 1 6981
refl 118
law 17573
subst 17572 118 17 2659 17574
subst 1510 17 118 17575 7420
= 17569 1
+ 4830 874
+ 5968 17578
+ 64 17579
* 552 118
* 11687 6981
= 1 17582
= 17582 1
+ 5 272
* 17585 6932
+ 17 589
* 17587 16917
= 17588 1
+ 64 4830
+ 5968 874
+ 17590 17591
+ 4466 4835
+ 914 8208
+ 17593 17594
= 17595 1
+ 4830 17591
+ 64 17597
+ 4835 17594
+ 4466 17599
= 17600 12525
+ 4835 11768
+ 914 4836
= 17602 17603
spec 14778 5968 14779
spec 17604 874 17605
refl 17598
law 17607
subst 17601 17597 17579 17606 17608
+ 17593 1
= 17610 17017
spec 12635 4830 12636
spec 17611 17591 17612
subst 17596 17598 17580 17609 17613
* 5 6932
* 272 6932
+ 17615 17616
* 17 16917
* 589 16917
+ 17618 17619
= 17620 1
+ 17590 17616
+ 17593 17619
= 17623 17610
= 17619 1
+ 1273 1115
+ 4114 4782
= 17627 1
+ 5968 1115
+ 914 4782
= 17630 11768
spec 12356 117 12357
refl 17629
law 17633
subst 17631 1115 874 17632 17634
+ 1 4782
= 17627 17636
refl 17626
law 17638
subst 17637 1273 5968 12358 17639
subst 17628 17629 17591 17635 17640
* 589 8
+ 4114 1623
= 17642 17643
* 596 8
+ 4495 1921
= 17645 17646
all 17647
spec 74 272 2659
spec 17648 1 17649
spec 17644 117 17650
subst 17625 17626 17591 17641 17651
refl 17622
law 17653
subst 17624 17616 17591 17652 17654
+ 1 17619
= 17620 17656
= 17618 1
+ 59 4830
+ 69 4835
= 17660 4837
refl 17659
law 17662
subst 17661 59 64 13851 17663
spec 11908 1 11909
spec 72 117 17665
subst 17658 17659 17590 17664 17666
refl 17617
law 17668
subst 17657 17615 17590 17667 17669
subst 17621 17622 17592 17655 17670
* 17587 1
+ 70 1623
= 17672 17673
* 140 1
+ 331 59
= 17675 17676
all 17677
spec 80 5 2659
spec 17678 272 17679
spec 17674 6932 17680
subst 17589 17617 17592 17671 17681
subst 17589 17592 17580 17614 17682
* 17585 118
* 17587 6981
= 17685 17672
refl 17684
law 17687
subst 17686 118 6932 16995 17688
* 1 6981
= 17582 17690
spec 12000 5 12001
refl 17581
law 17693
subst 17691 552 17585 17692 17694
subst 17584 17684 17586 17689 17695
subst 17584 17586 17580 17683 17696
subst 17583 17581 17580 17697 17694
+ 5968 4830
+ 64 17699
+ 874 17700
+ 914 4835
+ 4466 17702
+ 8208 17703
= 17704 1
+ 874 17699
+ 64 17706
+ 8208 17702
+ 4466 17708
= 17709 12525
= 17708 1
+ 874 4830
+ 5968 17712
+ 8208 4835
+ 914 17714
= 17715 11768
+ 8208 1
+ 1 8208
= 17717 17718
spec 15 874 2659
spec 17719 4830 17720
refl 17713
law 17722
subst 17716 17712 17578 17721 17723
+ 8208 11768
+ 914 17717
= 17725 17726
+ 8235 8
+ 8235 1
+ 5 17729
= 17728 17730
all 17731
spec 34 874 2659
spec 17732 5968 17733
spec 17727 4830 17734
subst 17711 17713 17579 17724 17735
refl 17707
law 17737
subst 17710 17706 17579 17736 17738
+ 8208 12525
+ 4466 17717
= 17740 17741
spec 17732 64 17733
spec 17742 17699 17743
subst 17705 17707 17580 17739 17744
* 552 1
+ 4830 17746
+ 874 17747
+ 8208 17568
= 17749 17717
= 17568 1
+ 64 5968
+ 4830 17752
+ 4466 914
+ 4835 17754
= 17755 1
+ 4830 5968
+ 64 17757
+ 4835 914
+ 4466 17759
= 17760 12525
spec 4838 5968 4839
refl 17758
law 17763
subst 17761 17757 17699 17762 17764
spec 17018 5968 17019
subst 17756 17758 17700 17765 17766
= 17568 4836
= 17567 1
* 17585 1
* 17587 5
= 17771 1
+ 59 1273
+ 69 4114
= 17774 1
+ 64 1273
+ 4466 4114
= 17777 12525
refl 17776
law 17779
subst 17778 1273 5968 12358 17780
= 17774 12362
refl 17773
law 17783
subst 17782 59 64 13851 17784
subst 17775 17776 17752 17781 17785
spec 17674 1 17680
subst 17772 17773 17752 17786 17787
= 17567 64
refl 17746
law 17790
subst 17789 552 17585 17692 17791
subst 17769 17770 17752 17788 17792
refl 17747
law 17794
subst 17768 17746 17752 17793 17795
subst 17751 17753 17700 17767 17796
refl 17748
law 17798
subst 17750 17747 17700 17797 17799
+ 1 17568
= 17569 17801
+ 1115 17747
refl 17803
law 17804
subst 17802 1115 874 17632 17805
subst 17577 17748 17701 17800 17806
subst 17577 17701 17580 17745 17807
subst 17577 17580 17581 17698 17808
subst 17571 118 17 17576 17809
subst 17561 552 132 17566 17810
mp 17557 17558 17811
intro 17812
mp 17554 2659 17813
intro 17814
gen 17815
mp 121 2659 17816
intro 17817
dne 17818
mp 17550 2659 17819
intro 17820
gen 17821
mp 136 2659 17822
intro 17823
dne 17824
intro 17825
intro 17826
gen 17827
gen 17828
gen 17829
gen 17830
mp 163 17546 17831
intro 17832
+ 6896 1
= 17834 138
imp 17835 89
all 17836
imp 17837 89
+ 1118 1
= 17839 6896
imp 17840 89
all 17841
imp 17842 89
+ 6896 8
= 17844 138
spec 17841 8 2659
+ 1118 18
= 17847 6932
+ 11687 1
= 17847 17849
= 17847 1
+ 5 6956
+ 1 17852
+ 552 118
+ 11687 6981
= 1 17855
= 17855 1
+ 17585 6932
+ 17587 16917
= 17859 1
+ 1 6956
+ 5 17861
spec 32 6956 12147
+ 272 6932
+ 5 17864
+ 589 16917
+ 17 17866
= 17867 25
= 17866 1
+ 1 6896
+ 5 1118
= 17871 8
spec 12000 117 12001
refl 17870
law 17874
subst 17872 6896 6956 17873 17875
+ 596 8
+ 5 1848
= 17877 17878
all 17879
spec 34 272 2659
spec 17880 1 17881
spec 6923 117 17882
subst 17869 17870 17861 17876 17883
refl 17865
law 17885
subst 17868 17864 17861 17884 17886
+ 17587 1
+ 17 1577
= 17888 17889
spec 11798 272 11799
spec 17890 6932 17891
subst 17860 17865 17862 17887 17892
subst 17860 17862 17853 17863 17893
+ 17585 118
+ 17587 6981
= 17896 17888
refl 17895
law 17898
subst 17897 118 6932 16995 17899
+ 1 6981
= 17855 17901
refl 17854
law 17903
subst 17902 552 17585 17692 17904
subst 17857 17895 17858 17900 17905
subst 17857 17858 17853 17894 17906
subst 17856 17854 17853 17907 17904
+ 6956 13
+ 132 589
+ 17910 11849
= 17911 1
+ 1 17585
+ 117 17913
+ 5 17587
+ 132 17915
= 17916 1
+ 117 17585
+ 1 17918
+ 132 17587
+ 5 17920
= 17921 8
+ 132 25
= 17923 17498
spec 12287 5 12288
spec 17924 272 17925
refl 17919
law 17927
subst 17922 17918 17852 17926 17928
spec 6965 17585 12295
subst 17917 17919 17853 17929 17930
+ 272 13
+ 117 17932
+ 589 11849
+ 132 17934
= 17935 133
= 17934 1
+ 1 552
+ 5 11687
= 17939 8
refl 17938
law 17941
subst 17940 552 17585 17692 17942
spec 6923 5 17882
subst 17937 17938 17913 17943 17944
refl 17933
law 17946
subst 17936 17932 17913 17945 17947
+ 17910 1
+ 132 1577
= 17949 17950
+ 552 1
= 17952 12284
all 17953
spec 23 117 2659
spec 17954 272 17955
spec 17951 13 17956
subst 17912 17933 17914 17948 17957
subst 17912 17914 17853 17931 17958
+ 6956 8
+ 17910 18
= 17961 17949
refl 17960
law 17963
subst 17962 8 13 12089 17964
+ 1 18
= 17847 17966
refl 17844
law 17968
subst 17967 6896 6956 17873 17969
subst 17851 17960 17909 17965 17970
subst 17851 17909 17853 17959 17971
subst 17851 17853 17854 17908 17972
subst 17850 118 17 17576 17973
subst 17848 552 132 17566 17974
mp 17845 17846 17975
intro 17976
mp 17843 2659 17977
intro 17978
gen 17979
mp 121 2659 17980
intro 17981
dne 17982
mp 17838 2659 17983
intro 17984
gen 17985
mp 136 2659 17986
intro 17987
dne 17988
intro 17989
intro 17990
gen 17991
gen 17992
gen 17993
gen 17994
mp 150 17833 17995
intro 17996
= 6963 17
spec 2688 8 2659
+ 272 18
= 18000 1
= 18000 13
= 1 9312
subst 18003 6981 117 2659 9438
subst 4530 117 6981 18004 4532
+ 1 16917
+ 9312 5
= 1 18007
= 18007 1
+ 9613 5
= 18010 1
+ 5 5018
spec 32 132 12147
+ 17 552
= 18014 25
spec 6912 1 6913
refl 6964
law 18017
subst 18015 133 5018 18016 18018
+ 9613 1
+ 17 1334
= 18020 18021
spec 11798 132 11799
spec 18022 1 18023
subst 18011 6964 18012 18019 18024
subst 18011 18012 18006 18013 18025
= 18007 13
spec 6912 5 6913
refl 6982
law 18029
subst 18027 6981 16917 18028 18030
subst 18009 17520 18006 18026 18031
subst 18008 6982 18006 18032 18030
+ 132 13
+ 272 11849
= 18035 1
+ 5 9312
= 18037 8
refl 17901
law 18039
subst 18038 6981 16917 18028 18040
spec 6924 1 6925
spec 12286 5 18042
subst 18036 17901 18006 18041 18043
= 18000 1334
refl 6963
law 18046
subst 18045 8 13 12089 18047
subst 18001 18034 18006 18044 18048
subst 18001 18006 6982 18033 18049
subst 18002 6981 117 18005 18050
subst 18001 118 17 17576 18051
mp 17998 17999 18052
intro 18053
mp 2690 2659 18054
intro 18055
gen 18056
mp 121 2659 18057
intro 18058
dne 18059
mp 1319 2659 18060
intro 18061
gen 18062
mp 121 2659 18063
intro 18064
dne 18065
intro 18066
intro 18067
gen 18068
gen 18069
gen 18070
mp 131 17997 18071
intro 18072
= 4042 1
spec 111 0 2659
= 6676 1
subst 18076 5 1 2659 14365
mp 18074 18075 18077
intro 18078
intro 18079
gen 18080
gen 18081
mp 116 18073 18082
intro 18083
= 4034 198
spec 105 51 2659
= 1 6
subst 18087 198 309 4063 17313
subst 4039 309 198 18088 4036
mp 18085 18086 18089
intro 18090
gen 18091
mp 108 18084 18092
intro 18093
spec 100 1 2659
spec 3 1 2659
mp 3 18095 18096
intro 18097
gen 18098
mp 103 18094 18099
intro 18100
= 4040 1
spec 95 0 2659
mp 18102 18103 4046
intro 18104
gen 18105
mp 98 18101 18106
intro 18107
spec 90 1 2659
mp 56 18109 3955
intro 18110
gen 18111
mp 93 18108 18112
intro 18113
* 69 198
* 17 226
= 18115 18116
imp 84 18117
all 18118
* 59 0
* 1 0
* 5 18121
= 18120 18122
ind 84
* 69 0
= 18125 1
* 5 0
* 17 0
= 18128 70
= 1 18127
mul0 1
law 18131
refl 18121
law 18133
subst 18130 18121 0 18132 18134
refl 18127
law 18136
subst 18129 0 18121 18135 18137
= 1 18128
mul0 5
law 18140
subst 18139 18127 0 18141 18137
subst 4147 18127 18122 18138 18142
mul0 59
law 18144
subst 18126 0 18122 18143 18145
mp 18123 18124 18146
* 426 6
= 18148 1
+ 82 69
* 426 5
+ 18151 426
= 18152 1
+ 83 69
+ 14993 426
= 18155 1
+ 59 5
* 17 18157
+ 69 17
* 117 18159
= 18160 331
= 1 16891
mulS 5 1
law 18163
refl 226
law 18165
subst 18162 226 18157 18164 18166
refl 18158
law 18168
subst 18161 18157 226 18167 18169
= 1 18160
+ 69 1
* 117 18172
+ 14993 331
= 18173 18174
spec 12701 59 12702
spec 18175 5 18176
subst 18171 18158 18154 18177 18169
subst 18156 18158 18116 18170 18178
= 18152 14147
refl 18150
law 18181
subst 18180 82 83 2659 18182
subst 18153 18154 18116 18179 18183
mulS 69 1
law 18185
subst 18149 18150 18116 18184 18186
intro 18187
gen 18188
mp 18119 18147 18189
gen 18190
gen 18191
mp 87 18114 18192
intro 18193
+ 117 17
* 18195 5
= 18196 1
* 1 18
* 5 18195
= 18199 1
+ 1369 64
+ 4830 4466
= 18202 1
+ 70 64
+ 153 4466
+ 153 1
= 18205 18206
spec 66 1 2659
spec 65 5 18208
refl 18204
law 18210
subst 18207 64 59 18209 18211
= 18202 16971
spec 65 17 18208
refl 18201
law 18215
subst 18213 1369 70 18214 18216
subst 18203 18204 77 18212 18217
* 5 118
+ 4830 59
= 18219 18220
spec 73 17 11944
spec 18221 5 18222
subst 18200 18201 77 18218 18223
* 18195 1
* 1 18195
= 18225 18226
spec 66 18 2659
spec 18227 1 18228
subst 18197 18198 77 18224 18229
gen 18230
gen 18231
gen 18232
mp 81 18194 18233
intro 18234
* 17 17096
+ 69 225
= 18236 18237
imp 72 18238
all 18239
* 5 4040
+ 59 18127
= 18241 18242
ind 72
* 17 4042
= 18245 1
= 69 1
+ 59 0
+ 69 0
= 18249 18172
refl 18248
law 18251
subst 18250 0 18127 18142 18252
= 1 18249
add0 59
law 18255
subst 18254 18248 59 18256 18252
subst 18247 18248 18242 18253 18257
= 18245 70
refl 18241
law 18260
subst 18259 4040 1 4046 18261
subst 18246 59 18242 18258 18262
mp 18243 18244 18263
* 117 17111
= 18265 1
* 17 9
* 117 17109
= 18268 1
+ 68 17
* 117 18
+ 18271 117
= 18272 1
+ 71 17
+ 426 153
+ 18275 117
= 18276 1
+ 70 17
+ 69 18278
+ 153 117
+ 426 18280
+ 426 1
= 18281 18282
mulS 17 1
law 18284
subst 16811 225 18278 18285 16813
refl 18279
law 18287
subst 18283 18278 225 18286 18288
+ 18275 1
+ 426 18206
= 18290 18291
+ 5963 5
+ 18293 1
+ 5963 8
= 18294 18295
all 18296
spec 23 69 2659
spec 18297 70 18298
spec 18292 17 18299
subst 18277 18279 18237 18289 18300
= 18272 6932
refl 18270
law 18303
subst 18302 68 71 2659 18304
subst 18273 18274 18237 18301 18305
mulS 17 8
law 18307
subst 18269 18270 18237 18306 18308
= 18265 331
refl 18236
law 18311
subst 18310 17096 9 17114 18312
subst 18266 18267 18237 18309 18313
intro 18314
gen 18315
mp 18240 18264 18316
gen 18317
gen 18318
mp 75 18235 18319
intro 18320
= 226 15856
imp 65 18322
all 18323
= 18121 48
ind 65
= 18127 1
subst 3056 48 0 3054 3058
subst 18327 0 48 18328 18132
mp 18325 18326 18329
= 16891 1
= 18159 1
+ 64 5
* 6 17
= 1 18334
spec 62 1 2659
spec 61 5 18336
refl 15856
law 18338
subst 18335 15856 18333 18337 18339
= 18159 42
refl 18157
law 18342
subst 18341 59 64 2659 18343
subst 18332 18333 15856 18340 18344
subst 18331 18157 15856 18345 18164
intro 18346
gen 18347
mp 18324 18330 18348
gen 18349
mp 67 18321 18350
intro 18351
* 6 198
+ 226 198
= 18353 18354
imp 61 18355
all 18356
+ 18121 0
= 15975 18358
ind 61
= 15979 1
+ 18127 0
= 1 18362
add0 18121
law 18364
refl 18358
law 18366
subst 18363 18358 18121 18365 18367
subst 4147 18121 18358 18368 18135
subst 18361 0 18358 18369 15983
mp 18359 18360 18370
* 173 6
= 18372 1
+ 14592 173
= 18374 1
+ 60 6
+ 69 5
+ 18377 173
= 18378 1
+ 60 5
s 18380
+ 18377 17
s 18382
= 18383 1
+ 18157 1
s 18385
+ 18159 5
s 18387
= 18388 1
+ 18157 198
+ 18159 6
= 18391 17338
refl 18390
law 18393
subst 18392 18157 226 18167 18394
= 1 18391
addS 18157 1
law 18397
subst 18396 18390 18386 18398 18394
subst 18389 18390 18354 18395 18399
= 18383 198
+ 18377 1
+ 18172 5
= 18402 18403
+ 522 1
+ 18282 5
= 18405 18406
all 18407
spec 29 59 2659
spec 18408 1 18409
spec 18404 5 18410
refl 18381
law 18412
subst 18401 18380 18385 18411 18413
subst 18384 18386 18354 18400 18414
addS 60 5
law 18416
subst 18379 18381 18354 18415 18417
= 18374 17342
subst 18419 58 60 2659 16103
subst 18375 18376 18354 18418 18420
mulS 6 1
law 18422
subst 18373 16101 18354 18421 18423
intro 18424
gen 18425
mp 18357 18371 18426
gen 18427
mp 63 18352 18428
intro 18429
* 51 198
= 18431 198
imp 56 18432
all 18433
* 51 0
= 18435 0
ind 56
mul0 51
law 18438
mp 18436 18437 18439
* 51 6
= 18441 1
+ 55 51
+ 238 51
= 18444 1
+ 55 0
s 18446
+ 238 0
s 18448
= 18449 1
subst 4056 55 1 2659 4058
= 18449 198
add0 55
law 18453
refl 18447
law 18455
subst 18452 18446 55 18454 18456
subst 18450 4024 198 18451 18457
addS 55 0
law 18459
subst 18445 18447 198 18458 18460
mulS 51 1
law 18462
subst 18442 18443 198 18461 18463
intro 18464
gen 18465
mp 18434 18440 18466
mp 57 18430 18467
intro 18468
= 11891 1
+ 18121 1
+ 18127 5
= 18472 1
= 18472 13
refl 18471
law 18475
subst 18474 18121 0 18132 18476
subst 18473 2 1 18096 18477
mulS 1 0
law 18479
subst 18470 18471 1 18478 18480
gen 18481
mp 54 18469 18482
intro 18483
* 0 198
= 18485 0
imp 49 18486
all 18487
* 0 0
= 18489 0
ind 49
mul0 0
law 18492
mp 18490 18491 18493
* 0 6
= 18495 1
+ 48 0
+ 3055 0
= 18498 1
add0 48
law 18500
subst 18499 48 0 2659 18501
mulS 0 1
law 18503
subst 18496 18497 0 18502 18504
intro 18505
gen 18506
mp 18488 18494 18507
mp 50 18484 18508
intro 18509
= 118 25
imp 18511 7409
= 133 8
imp 18513 16824
all 18514
spec 40 17 2659
spec 18515 5 18516
spec 18512 1 18517
= 140 1
= 17395 1
spec 14 5 4035
subst 18520 13 8 18521 2659
subst 18519 42 8 18522 17431
mp 36 18518 18523
intro 18524
gen 18525
gen 18526
gen 18527
mp 47 18510 18528
intro 18529
+ 17 198
= 18531 17096
imp 18532 37
imp 38 18533
all 18534
= 4042 4040
imp 18536 109
ind 38
subst 18076 4040 1 4046 2659
subst 3053 4042 1 18539 17354
intro 18540
mp 18537 18538 18541
= 17390 9
inj 25 8
law 18544
+ 117 6
= 18546 1
subst 18547 17096 9 17114 2659
= 1 18546
addS 17 1
law 18550
refl 18531
law 18552
subst 18549 18531 17390 18551 18553
subst 17393 18531 9 18548 18554
mp 18543 18545 18555
mp 36 2659 18556
intro 18557
intro 18558
gen 18559
mp 18535 18542 18560
gen 18561
gen 18562
mp 41 18530 18563
intro 18564
+ 117 18
= 18566 1
+ 18195 5
= 18568 1
+ 11849 1
+ 17 117
+ 18571 1
= 18572 12552
spec 11798 17 11799
spec 18573 1 18574
= 18568 13
spec 6933 5 6934
refl 19
law 18578
subst 18576 18 11849 18577 18579
subst 18569 18570 31 18575 18580
= 1 18568
+ 18195 1
= 18583 12551
spec 6984 5 6985
spec 18584 1 18585
subst 18582 19 20 18586 18579
subst 18567 19 31 18581 18587
gen 18588
gen 18589
gen 18590
mp 35 18565 18591
intro 18592
+ 17 13
+ 140 17
= 1 18595
spec 6984 1 6985
spec 11797 5 18597
refl 26
law 18599
subst 18596 26 18594 18598 18600
= 18566 118
refl 20
law 18603
subst 18602 8 13 12089 18604
subst 18567 18594 26 18601 18605
subst 18569 20 26 18606 18586
gen 18607
gen 18608
gen 18609
mp 30 18593 18610
intro 18611
+ 18 198
+ 17 17096
= 18613 18614
imp 21 18615
all 18616
+ 8 0
+ 5 4040
= 18618 18619
ind 21
+ 18 0
= 18622 1
= 18 25
= 1 4042
refl 4040
law 18626
subst 18625 4040 1 4046 18627
refl 8
law 18629
subst 18624 1 4040 18628 18630
add0 8
law 18632
subst 18623 8 18619 18631 18633
mp 18620 18621 18634
+ 18195 6
= 18636 1
s 19
s 18568
= 18639 1
s 20
s 18566
= 18642 1
+ 17 9
+ 117 17109
= 18645 118
refl 18644
law 18647
subst 18646 9 17096 17117 18648
= 1 18645
addS 17 8
law 18651
subst 18650 18644 18641 18652 18648
subst 18643 18644 18614 18649 18653
= 18639 198
refl 18638
law 18656
subst 18655 19 20 2659 18657
subst 18640 18641 18614 18654 18658
addS 18 1
law 18660
subst 18637 18638 18614 18659 18661
intro 18662
gen 18663
mp 18617 18635 18664
gen 18665
gen 18666
mp 24 18612 18667
intro 18668
= 17096 14336
imp 14 18670
all 18671
= 4040 2
ind 14
+ 0 5
= 1 18675
refl 2
law 18677
subst 18676 2 1 18096 18678
subst 18074 1 2 18679 4046
mp 18673 18674 18680
s 13
= 1 14339
spec 11 1 2659
spec 10 5 18684
subst 18683 14336 18682 18685 14386
= 17109 198
refl 9
law 18688
subst 18687 8 13 2659 18689
subst 17110 18682 14336 18686 18690
subst 17350 9 14336 18691 17114
intro 18692
gen 18693
mp 18672 18681 18694
gen 18695
mp 16 18669 18696
intro 18697
+ 6 198
s 17096
= 18699 18700
imp 10 18701
all 18702
+ 198 0
= 18704 4041
ind 10
+ 6 0
= 18707 1
subst 17291 1 4040 18628 17313
add0 198
law 18710
subst 18708 198 4041 18709 18711
mp 18705 18706 18712
+ 173 6
= 18714 1
s 7
s 14342
= 18717 1
s 9
s 17109
= 18720 198
refl 18719
law 18722
subst 18721 9 17096 17117 18723
= 18717 198
refl 18716
law 18726
subst 18725 7 9 2659 18727
subst 18718 18719 18700 18724 18728
addS 6 1
law 18730
subst 18715 18716 18700 18729 18731
intro 18732
gen 18733
mp 18703 18713 18734
gen 18735
mp 12 18698 18736
intro 18737
+ 0 198
= 18739 198
imp 3 18740
all 18741
+ 0 0
= 18743 0
ind 3
add0 0
law 18746
mp 18744 18745 18747
+ 0 6
= 18749 1
s 2
s 18675
= 18752 198
refl 18751
law 18754
subst 18753 2 1 2659 18755
addS 0 1
law 18757
subst 18750 18751 198 18756 18758
intro 18759
gen 18760
mp 18742 18748 18761
mp 4 18738 18762"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 7
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 7
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 3
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 3
theorem result11 : part11.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part11.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 7 result9
    (link Peanis.Theory.pa target part9.rest 3 result10
    (link Peanis.Theory.pa target part10.rest 3 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n1 = 0) → False) → (((∀ n3 : Nat, (((n0 * n3) = n1) → False)) → False) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n2) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n2) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n2)))) → False)) → False) → ((∀ n7 : Nat, ((((((∀ n8 : Nat, (((n2 + n8) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n0 = 0) → (n3 = 0)) → (((((∀ n8 : Nat, (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n3) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 * n2)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n3) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n3) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n8 * n7) = n0) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n2) → False)) → False) → (((n0 = 0) → False) → (((∀ n8 : Nat, (((n2 * n8) = n7) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n2) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n2) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n2)))) → False)) → False) → False) → (n3 = 0)) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n3) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n2) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n2) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n2)))) → False)) → False) → ((∀ n7 : Nat, ((((((∀ n8 : Nat, (((n2 + n8) = (Nat.succ 0)) → False)) → False) → (n5 = 0)) → (((((n1 = 0) → (n5 = 0)) → (((((∀ n8 : Nat, (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 * n2)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n8 * n7) = n1) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n2) → False)) → False) → (((n1 = 0) → False) → (((∀ n8 : Nat, (((n2 * n8) = n7) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n2) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n2) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n2)))) → False)) → False) → False) → (n5 = 0)) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((n4 * n7) = n6) → False)) → False)))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n1 = 0) → False) → ((∃ n3 : Nat, ((n0 * n3) = n1)) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n2)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n2)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n2))))) → (∃ n7 : Nat, (((∃ n8 : Nat, ((n2 + n8) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n0 = 0) → (n3 = 0)) ∧ ((∃ n8 : Nat, ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n3)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 * n2)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n2))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n3) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n3) * n10))) + n8)))))))) ∧ ((n8 * n7) = n0))) ∧ ((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n2)) → (((n0 = 0) → False) → ((∃ n8 : Nat, ((n2 * n8) = n7)) → False)))))))) ∧ ((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n2)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n2)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n2))))) → False) → (n3 = 0))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n3)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n4)))))))) → (((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n2)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n2)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n2))))) → (∃ n7 : Nat, (((∃ n8 : Nat, ((n2 + n8) = (Nat.succ 0))) → (n5 = 0)) ∧ (((n1 = 0) → (n5 = 0)) ∧ ((∃ n8 : Nat, ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 * n2)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n2))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ ((n8 * n7) = n1))) ∧ ((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n2)) → (((n1 = 0) → False) → ((∃ n8 : Nat, ((n2 * n8) = n7)) → False)))))))) ∧ ((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n2)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n2)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n2))))) → False) → (n5 = 0))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) → (∃ n7 : Nat, ((n4 * n7) = n6))))))))))))))) :=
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
