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
v n8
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
v n6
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
s 50
+ 91 3
s 67
* 93 5
s 94
= 92 95
imp 96 7
all 97
imp 98 7
* 3 95
+ 100 50
= 12 101
imp 102 7
all 103
imp 104 7
imp 105 7
imp 99 106
imp 107 7
imp 108 7
imp 90 109
imp 110 7
imp 111 7
imp 40 112
imp 113 7
imp 114 7
all 115
imp 116 7
imp 117 7
all 118
imp 119 7
= 11 50
imp 121 7
all 122
imp 123 7
imp 120 124
all 125
v n17
= 42 127
imp 128 7
all 129
imp 130 7
v n15
* 5 132
s 133
+ 134 3
= 135 73
imp 136 7
all 137
imp 138 7
+ 78 133
= 57 140
imp 141 7
all 142
imp 143 7
imp 144 7
imp 139 145
imp 146 7
imp 66 147
imp 131 148
all 149
all 150
v n12
s 152
+ 153 3
s 132
* 155 5
s 156
= 154 157
imp 158 7
all 159
imp 160 7
* 3 157
+ 162 152
= 12 163
imp 164 7
all 165
imp 166 7
imp 167 7
imp 161 168
imp 169 7
imp 170 7
imp 151 171
imp 172 7
imp 173 7
imp 40 174
imp 175 7
imp 176 7
all 177
imp 178 7
imp 179 7
all 180
imp 181 7
v n9
= 183 0
= 43 0
imp 184 185
+ 1 3
v n10
= 187 188
imp 189 7
all 190
imp 191 7
v n11
= 49 193
imp 194 7
all 195
imp 196 7
* 188 183
+ 198 3
= 199 152
imp 200 7
imp 197 201
imp 202 7
imp 203 7
all 204
imp 205 7
imp 192 206
imp 207 7
imp 186 208
imp 209 7
s 188
+ 211 3
= 212 157
imp 213 7
all 214
imp 215 7
+ 162 188
= 12 217
imp 218 7
all 219
imp 220 7
imp 221 7
imp 216 222
imp 223 7
imp 224 7
imp 151 225
imp 226 7
imp 227 7
imp 40 228
imp 229 7
imp 230 7
all 231
imp 232 7
imp 233 7
all 234
imp 235 7
v n7
= 237 0
= 67 0
imp 238 239
= 187 43
imp 241 7
all 242
imp 243 7
= 49 183
imp 245 7
all 246
imp 247 7
* 43 237
+ 249 3
= 250 152
imp 251 7
imp 248 252
imp 253 7
imp 254 7
all 255
imp 256 7
imp 244 257
imp 258 7
imp 240 259
imp 260 7
= 4 193
imp 262 7
all 263
imp 264 7
= 11 152
imp 266 7
all 267
imp 268 7
= 3 193
imp 18 270
imp 269 271
all 272
imp 273 7
imp 265 274
imp 275 7
+ 152 3
= 277 1
imp 278 7
all 279
imp 280 7
imp 281 239
= 42 152
imp 283 7
all 284
imp 285 7
* 5 127
s 287
+ 288 3
= 289 73
imp 290 7
all 291
imp 292 7
+ 78 287
= 57 294
imp 295 7
all 296
imp 297 7
imp 298 7
imp 293 299
imp 300 7
imp 66 301
imp 286 302
all 303
all 304
* 211 5
s 306
= 92 307
imp 308 7
all 309
imp 310 7
* 3 307
+ 312 50
= 12 313
imp 314 7
all 315
imp 316 7
imp 317 7
imp 311 318
imp 319 7
imp 320 7
imp 305 321
imp 322 7
imp 323 7
imp 40 324
imp 325 7
imp 326 7
all 327
imp 328 7
imp 329 7
all 330
imp 331 7
* 3 5
= 333 43
imp 334 7
imp 332 335
imp 336 7
imp 337 7
all 338
imp 339 7
= 4 152
imp 341 7
all 342
imp 343 7
imp 238 7
* 152 3
= 346 5
imp 347 7
all 348
imp 349 7
imp 350 7
imp 345 351
imp 344 352
imp 353 7
imp 340 354
imp 355 7
imp 356 7
imp 240 357
imp 358 7
imp 359 7
imp 282 360
imp 361 7
imp 362 7
all 363
imp 364 7
imp 276 365
imp 276 7
v n5
= 368 0
imp 367 369
imp 370 7
imp 366 371
imp 372 7
= 42 188
imp 374 7
all 375
imp 376 7
imp 377 148
all 378
all 379
s 237
+ 381 3
s 43
* 383 5
s 384
= 382 385
imp 386 7
all 387
imp 388 7
* 3 385
+ 390 237
= 12 391
imp 392 7
all 393
imp 394 7
imp 395 7
imp 389 396
imp 397 7
imp 398 7
imp 380 399
imp 400 7
imp 401 7
imp 40 402
imp 403 7
imp 404 7
all 405
imp 406 7
imp 407 7
all 408
imp 409 7
= 57 0
= 50 0
imp 411 412
= 187 368
imp 414 7
all 415
imp 416 7
= 49 67
imp 418 7
all 419
imp 420 7
* 368 57
+ 422 3
= 423 183
imp 424 7
imp 421 425
imp 426 7
imp 427 7
all 428
imp 429 7
imp 417 430
imp 431 7
imp 413 432
imp 433 7
imp 281 412
= 152 0
imp 436 412
= 42 183
imp 438 7
all 439
imp 440 7
imp 441 302
all 442
all 443
* 381 5
s 445
= 92 446
imp 447 7
all 448
imp 449 7
* 3 446
+ 451 50
= 12 452
imp 453 7
all 454
imp 455 7
imp 456 7
imp 450 457
imp 458 7
imp 459 7
imp 444 460
imp 461 7
imp 462 7
imp 40 463
imp 464 7
imp 465 7
all 466
imp 467 7
imp 468 7
all 469
imp 470 7
v n13
= 333 472
imp 473 7
imp 471 474
imp 475 7
imp 476 7
all 477
imp 478 7
imp 436 7
imp 480 351
imp 344 481
imp 482 7
imp 479 483
imp 484 7
imp 485 7
imp 437 486
imp 487 7
imp 488 7
imp 435 489
imp 490 7
imp 491 7
all 492
imp 493 7
imp 276 494
= 12 0
imp 367 496
imp 497 7
imp 495 498
imp 499 7
= 42 237
imp 501 7
all 502
imp 503 7
imp 504 148
all 505
all 506
s 57
+ 508 3
s 368
* 510 5
s 511
= 509 512
imp 513 7
all 514
imp 515 7
* 3 512
+ 517 57
= 12 518
imp 519 7
all 520
imp 521 7
imp 522 7
imp 516 523
imp 524 7
imp 525 7
imp 507 526
imp 527 7
imp 528 7
imp 40 529
imp 530 7
imp 531 7
all 532
imp 533 7
imp 534 7
all 535
imp 536 7
= 5 0
= 3 0
imp 538 539
= 187 12
imp 541 7
all 542
imp 543 7
= 49 50
imp 545 7
all 546
imp 547 7
* 12 5
+ 549 3
= 550 152
imp 551 7
imp 548 552
imp 553 7
imp 554 7
all 555
imp 556 7
imp 544 557
imp 558 7
imp 540 559
imp 560 7
= 50 3
imp 561 562
imp 537 563
imp 500 564
imp 434 565
imp 410 566
imp 373 567
imp 261 568
imp 236 569
imp 210 570
imp 182 571
all 572
all 573
all 574
all 575
all 576
all 577
all 578
all 579
all 580
all 581
imp 126 582
imp 25 583
all 584
all 585
all 586"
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
imp 250 212
all 251
= 7 17
imp 253 89
all 254
imp 255 89
imp 215 256
all 257
all 258
s 142
+ 260 1
v n5
s 262
= 261 263
imp 264 89
all 265
imp 266 89
* 260 5
+ 268 127
= 269 262
* 260 1
+ 271 17
= 272 262
imp 273 219
imp 270 274
imp 267 275
all 276
all 277
all 278
all 279
all 280
all 281
s 127
+ 283 1
= 284 262
imp 285 89
all 286
imp 287 89
* 142 127
+ 289 17
= 290 262
imp 291 89
imp 288 292
imp 293 89
= 7 262
imp 295 89
all 296
imp 297 89
* 142 5
+ 299 1
= 300 262
imp 301 89
imp 298 302
imp 303 89
= 127 5
= 17 1
imp 306 89
imp 305 307
imp 308 89
imp 304 309
imp 294 310
all 311
all 312
all 313
all 314
all 315
all 316
= 17 0
= 5 0
imp 318 319
= 246 127
imp 321 89
all 322
imp 323 89
= 7 142
imp 325 89
all 326
imp 327 89
* 127 17
+ 329 1
= 330 142
imp 331 89
imp 328 332
imp 333 89
imp 334 89
all 335
imp 336 89
imp 324 337
imp 338 89
imp 320 339
imp 340 89
imp 318 206
+ 163 1
= 343 142
imp 344 89
imp 328 345
imp 346 89
imp 347 89
all 348
imp 349 89
imp 324 350
imp 351 89
imp 342 352
imp 353 89
imp 354 119
imp 341 355
all 356
all 357
all 358
all 359
= 7 127
imp 361 89
all 362
imp 363 89
+ 69 1
= 365 127
imp 366 89
imp 364 367
imp 368 89
imp 369 341
all 370
all 371
all 372
all 373
= 184 283
imp 375 89
all 376
imp 377 89
* 283 1
+ 379 17
= 380 142
imp 381 89
all 382
imp 383 89
imp 384 89
imp 378 385
imp 386 89
= 7 283
imp 388 89
all 389
imp 390 89
+ 379 5
= 392 142
imp 393 89
all 394
imp 395 89
imp 396 89
imp 391 397
imp 398 89
imp 399 119
imp 387 400
all 401
all 402
all 403
all 404
* 183 127
s 406
= 7 407
imp 408 89
all 409
imp 410 89
* 1 407
+ 412 5
= 142 413
imp 414 89
all 415
imp 416 89
imp 417 89
imp 411 418
imp 419 89
* 407 1
+ 421 5
= 422 142
imp 423 89
all 424
imp 425 89
imp 426 89
imp 411 427
imp 428 89
imp 420 429
all 430
all 431
all 432
all 433
* 283 142
s 435
= 184 436
imp 437 89
all 438
imp 439 89
* 1 436
+ 441 17
= 262 442
imp 443 89
all 444
imp 445 89
imp 446 89
imp 440 447
imp 448 89
= 7 436
imp 450 89
all 451
imp 452 89
+ 441 5
= 262 454
imp 455 89
all 456
imp 457 89
imp 458 89
imp 453 459
imp 460 89
imp 461 119
imp 449 462
all 463
all 464
all 465
all 466
all 467
s 51
+ 469 1
* 51 5
s 471
= 470 472
imp 473 89
all 474
imp 475 89
* 1 472
+ 477 51
= 17 478
imp 479 89
all 480
imp 481 89
imp 482 89
imp 476 483
imp 484 89
= 184 0
imp 486 89
all 487
imp 488 89
v n6
* 5 490
s 491
+ 492 1
s 183
* 494 127
s 495
= 493 496
imp 497 89
all 498
imp 499 89
* 1 496
+ 501 491
= 142 502
imp 503 89
all 504
imp 505 89
imp 506 89
imp 500 507
imp 508 89
imp 420 509
imp 489 510
all 511
all 512
= 284 472
imp 514 89
all 515
imp 516 89
+ 477 127
= 17 518
imp 519 89
all 520
imp 521 89
imp 522 89
imp 517 523
imp 524 89
imp 525 89
imp 513 526
imp 527 89
imp 528 89
imp 485 529
imp 530 89
imp 531 89
all 532
imp 533 89
imp 534 89
all 535
imp 536 89
= 1 51
imp 537 538
all 539
all 540
= 246 6
imp 542 89
all 543
imp 544 89
all 545
= 392 17
imp 547 89
all 548
imp 549 89
imp 550 89
imp 391 551
imp 552 89
imp 553 89
all 554
imp 555 89
all 556
all 557
imp 429 420
all 559
all 560
all 561
all 562
imp 420 89
all 564
imp 565 89
all 566
all 567
all 568
s 490
= 184 570
imp 571 89
all 572
imp 573 89
v n7
* 5 575
s 576
+ 577 1
= 578 496
imp 579 89
all 580
imp 581 89
+ 501 576
= 142 583
imp 584 89
all 585
imp 586 89
imp 587 89
imp 582 588
imp 589 89
imp 420 590
imp 574 591
all 592
all 593
s 260
* 595 5
s 596
= 284 597
imp 598 89
all 599
imp 600 89
* 1 597
+ 602 127
= 17 603
imp 604 89
all 605
imp 606 89
imp 607 89
imp 601 608
imp 609 89
imp 610 89
imp 594 611
imp 612 89
imp 613 89
imp 485 614
imp 615 89
imp 616 89
all 617
imp 618 89
imp 619 89
all 620
imp 621 89
= 184 575
imp 623 89
all 624
imp 625 89
v n8
* 5 627
s 628
+ 629 1
= 630 496
imp 631 89
all 632
imp 633 89
+ 501 628
= 142 635
imp 636 89
all 637
imp 638 89
imp 639 89
imp 634 640
imp 641 89
imp 420 642
imp 626 643
all 644
all 645
* 263 5
s 647
= 284 648
imp 649 89
all 650
imp 651 89
* 1 648
+ 653 127
= 17 654
imp 655 89
all 656
imp 657 89
imp 658 89
imp 652 659
imp 660 89
imp 661 89
imp 646 662
imp 663 89
imp 664 89
imp 485 665
imp 666 89
imp 667 89
all 668
imp 669 89
imp 670 89
all 671
imp 672 89
* 1 127
= 5 674
imp 675 89
imp 673 676
imp 677 89
imp 678 89
all 679
imp 680 89
imp 622 681
all 682
all 683
all 684
= 246 17
imp 686 89
all 687
imp 688 89
= 246 69
imp 690 89
all 691
imp 692 89
imp 250 693
imp 689 694
all 695
all 696
= 184 490
imp 698 89
all 699
imp 700 89
imp 701 591
all 702
all 703
s 268
= 284 705
imp 706 89
all 707
imp 708 89
* 1 705
+ 710 127
= 17 711
imp 712 89
all 713
imp 714 89
imp 715 89
imp 709 716
imp 717 89
imp 718 89
imp 704 719
imp 720 89
imp 721 89
imp 485 722
imp 723 89
imp 724 89
all 725
imp 726 89
imp 727 89
all 728
imp 729 89
imp 730 250
all 731
all 732
imp 250 733
all 734
imp 188 123
all 736
all 737
* 5 262
s 739
+ 740 1
= 741 496
imp 742 89
all 743
imp 744 89
+ 501 739
= 142 746
imp 747 89
all 748
imp 749 89
imp 750 89
imp 745 751
imp 752 89
imp 420 753
imp 489 754
all 755
all 756
imp 485 89
imp 757 758
imp 759 89
imp 760 89
imp 485 761
imp 762 89
imp 763 89
all 764
imp 765 89
imp 766 89
all 767
imp 768 89
all 769
= 261 127
imp 771 89
all 772
imp 773 89
s 161
+ 775 1
= 776 163
imp 777 89
all 778
imp 779 89
imp 123 780
imp 689 781
imp 774 782
all 783
all 784
all 785
all 786
* 127 1
= 788 17
imp 789 89
all 790
imp 791 89
= 788 69
imp 793 89
all 794
imp 795 89
imp 792 796
all 797
all 798
all 799
= 25 69
imp 801 89
all 802
imp 803 89
imp 250 804
all 805
all 806
= 8 127
imp 808 89
all 809
imp 810 89
= 59 17
imp 812 89
all 813
imp 814 89
imp 811 815
imp 250 816
all 817
imp 136 89
imp 818 819
imp 820 89
imp 821 89
imp 250 822
imp 823 89
imp 824 89
all 825
imp 826 89
all 827
all 828
* 5 5
* 5 830
s 831
= 58 832
imp 833 89
all 834
imp 835 89
imp 250 836
all 837
* 329 59
* 163 70
= 839 840
all 841
all 842
all 843
all 844
= 246 142
imp 846 89
all 847
imp 848 89
= 8 142
imp 850 89
all 851
imp 852 89
= 59 262
imp 854 89
all 855
imp 856 89
imp 853 857
imp 250 858
all 859
= 25 127
imp 861 89
all 862
imp 863 89
* 183 262
s 865
* 866 5
* 283 262
s 868
* 869 1
s 870
= 867 871
imp 872 89
all 873
imp 874 89
imp 875 89
all 876
imp 877 89
imp 256 878
imp 864 879
imp 860 880
imp 849 881
all 882
all 883
all 884
all 885
s 70
* 5 887
+ 888 1
* 17 889
s 890
s 69
* 892 887
= 891 893
all 894
all 895
all 896
= 59 127
imp 898 89
all 899
imp 900 89
imp 219 901
imp 250 902
all 903
* 6 142
s 905
* 906 1
* 436 17
s 908
= 907 909
imp 910 89
all 911
imp 912 89
imp 364 913
all 914
imp 915 89
all 916
imp 917 89
imp 904 918
imp 689 919
all 920
all 921
s 379
+ 329 5
* 923 924
+ 17 925
* 1 924
+ 927 17
* 928 283
+ 929 5
= 926 930
all 931
all 932
all 933
all 934
* 436 1
= 936 5
imp 937 89
all 938
imp 939 89
+ 262 5
= 941 442
imp 942 89
all 943
imp 944 89
imp 945 89
imp 440 946
imp 947 89
imp 940 948
imp 449 949
all 950
all 951
all 952
all 953
all 954
= 59 142
imp 956 89
all 957
imp 958 89
imp 811 959
imp 250 960
all 961
= 5 442
imp 963 89
all 964
imp 965 89
imp 966 89
imp 440 967
imp 968 89
= 184 262
imp 970 89
all 971
imp 972 89
* 183 490
s 974
= 7 975
imp 976 89
all 977
imp 978 89
* 1 975
+ 980 5
= 575 981
imp 982 89
all 983
imp 984 89
imp 985 89
imp 979 986
imp 987 89
= 127 981
imp 989 89
all 990
imp 991 89
imp 992 89
imp 979 993
imp 994 89
imp 988 995
imp 973 996
all 997
all 998
imp 999 89
imp 969 1000
imp 1001 89
imp 1002 89
all 1003
imp 1004 89
imp 811 1005
imp 962 1006
imp 324 1007
all 1008
all 1009
all 1010
all 1011
imp 420 853
all 1013
all 1014
all 1015
all 1016
= 143 5
imp 1018 89
all 1019
imp 1020 89
* 183 142
s 1022
= 7 1023
imp 1024 89
all 1025
imp 1026 89
* 1 1023
+ 1028 5
= 127 1029
imp 1030 89
all 1031
imp 1032 89
imp 1033 89
imp 1027 1034
imp 1035 89
imp 988 1036
imp 973 1037
all 1038
all 1039
imp 1040 89
all 1041
imp 1042 89
imp 1021 1043
imp 818 1044
imp 250 1045
all 1046
all 1047
all 1048
all 1049
* 183 575
s 1051
= 7 1052
imp 1053 89
all 1054
imp 1055 89
* 1 1052
+ 1057 5
= 627 1058
imp 1059 89
all 1060
imp 1061 89
imp 1062 89
imp 1056 1063
imp 1064 89
imp 1065 420
imp 701 1066
all 1067
all 1068
imp 1069 89
imp 718 1070
imp 1071 89
imp 1072 89
all 1073
imp 1074 89
imp 1075 89
all 1076
imp 1077 89
all 1078
all 1079
all 1080
all 1081
* 183 627
s 1083
= 7 1084
imp 1085 89
all 1086
imp 1087 89
v n9
* 1 1084
+ 1090 5
= 1089 1091
imp 1092 89
all 1093
imp 1094 89
imp 1095 89
imp 1088 1096
imp 1097 89
imp 1098 988
imp 973 1099
all 1100
all 1101
= 184 127
imp 1103 89
all 1104
imp 1105 89
= 262 1029
imp 1107 89
all 1108
imp 1109 89
imp 1110 89
imp 1027 1111
imp 1112 89
imp 1113 988
imp 1106 1114
imp 1102 1115
all 1116
all 1117
all 1118
all 1119
all 1120
all 1121
all 1122
* 127 262
s 1124
+ 1125 1
= 1126 597
imp 1127 89
all 1128
imp 1129 89
+ 602 1124
= 17 1131
imp 1132 89
all 1133
imp 1134 89
imp 1135 89
imp 1130 1136
imp 1137 89
imp 1138 89
imp 594 1139
imp 1140 89
imp 1141 89
imp 485 1142
imp 1143 89
imp 1144 89
all 1145
imp 1146 89
imp 1147 89
all 1148
imp 1149 89
imp 730 1150
all 1151
all 1152
all 1153
= 143 51
imp 1155 89
all 1156
imp 1157 89
imp 1158 319
* 5 1089
s 1160
+ 1161 1
= 1162 496
imp 1163 89
all 1164
imp 1165 89
+ 501 1160
= 142 1167
imp 1168 89
all 1169
imp 1170 89
imp 1171 89
imp 1166 1172
imp 1173 89
imp 420 1174
imp 626 1175
all 1176
all 1177
imp 1178 662
imp 1179 89
imp 1180 89
imp 485 1181
imp 1182 89
imp 1183 89
all 1184
imp 1185 89
imp 1186 89
all 1187
imp 1188 89
= 64 127
imp 1190 89
imp 1189 1191
imp 1192 89
imp 1193 89
all 1194
imp 1195 89
= 470 142
imp 1197 89
all 1198
imp 1199 89
imp 318 89
* 142 1
= 1202 5
imp 1203 89
all 1204
imp 1205 89
imp 1206 89
imp 1201 1207
imp 1200 1208
imp 1209 89
imp 1196 1210
imp 1211 89
imp 1212 89
imp 320 1213
imp 1214 89
imp 1215 89
imp 1159 1216
imp 1217 89
imp 1218 89
all 1219
imp 1220 89
imp 1221 89
all 1222
imp 1223 89
all 1224
all 1225
= 470 17
imp 1227 89
all 1228
imp 1229 89
imp 538 89
= 1 17
imp 1231 1232
imp 901 1233
all 1234
imp 1235 89
imp 1230 1236
imp 1237 89
= 128 51
imp 1239 89
all 1240
imp 1241 89
imp 1242 319
= 127 0
imp 1244 319
= 64 142
imp 1246 89
imp 673 1247
imp 1248 89
imp 1249 89
all 1250
imp 1251 89
= 470 127
imp 1253 89
all 1254
imp 1255 89
imp 1244 89
= 788 5
imp 1258 89
all 1259
imp 1260 89
imp 1261 89
imp 1257 1262
imp 1256 1263
imp 1264 89
imp 1252 1265
imp 1266 89
imp 1267 89
imp 1245 1268
imp 1269 89
imp 1270 89
imp 1243 1271
imp 1272 89
imp 1273 89
all 1274
imp 1275 89
imp 1238 1276
imp 1238 89
imp 1278 206
imp 1279 89
imp 1277 1280
imp 1281 89
imp 1282 89
all 1283
imp 1284 89
all 1285
all 1286
imp 730 89
all 1288
imp 1289 89
all 1290
all 1291
imp 369 89
all 1293
imp 1294 89
imp 1295 89
all 1296
imp 1297 89
imp 250 1298
all 1299
all 1300
imp 319 206
imp 689 1295
imp 1303 89
imp 1302 1304
imp 1305 89
imp 1306 89
all 1307
imp 1308 89
all 1309
all 1310
= 1 127
imp 1231 1312
imp 959 1313
all 1314
imp 1315 89
imp 1256 1316
imp 1317 89
imp 1158 318
= 142 0
imp 1320 318
= 184 627
imp 1322 89
all 1323
imp 1324 89
imp 1325 1175
all 1326
all 1327
* 570 5
s 1329
= 284 1330
imp 1331 89
all 1332
imp 1333 89
* 1 1330
+ 1335 127
= 17 1336
imp 1337 89
all 1338
imp 1339 89
imp 1340 89
imp 1334 1341
imp 1342 89
imp 1343 89
imp 1328 1344
imp 1345 89
imp 1346 89
imp 485 1347
imp 1348 89
imp 1349 89
all 1350
imp 1351 89
imp 1352 89
all 1353
imp 1354 89
= 64 262
imp 1356 89
imp 1355 1357
imp 1358 89
imp 1359 89
all 1360
imp 1361 89
imp 1320 89
imp 1363 1207
imp 1200 1364
imp 1365 89
imp 1362 1366
imp 1367 89
imp 1368 89
imp 1321 1369
imp 1370 89
imp 1371 89
imp 1319 1372
imp 1373 89
imp 1374 89
all 1375
imp 1376 89
imp 1318 1377
imp 1318 89
imp 1379 319
imp 1380 89
imp 1378 1381
imp 1382 89
imp 1383 731
all 1384
all 1385
all 1386
all 1387
= 261 648
imp 1389 89
all 1390
imp 1391 89
+ 653 142
= 17 1393
imp 1394 89
all 1395
imp 1396 89
imp 1397 89
imp 1392 1398
imp 1399 89
imp 1400 89
imp 646 1401
imp 1402 89
imp 1403 89
imp 485 1404
imp 1405 89
imp 1406 89
all 1407
imp 1408 89
imp 1409 89
all 1410
imp 1411 89
imp 673 119
imp 1412 1413
all 1414
all 1415
all 1416
all 1417
+ 262 1
= 1419 51
imp 1420 89
all 1421
imp 1422 89
imp 1423 318
imp 1244 318
v n10
* 5 1426
s 1427
+ 1428 1
= 1429 496
imp 1430 89
all 1431
imp 1432 89
+ 501 1427
= 142 1434
imp 1435 89
all 1436
imp 1437 89
imp 1438 89
imp 1433 1439
imp 1440 89
imp 420 1441
imp 1325 1442
all 1443
all 1444
imp 1445 1344
imp 1446 89
imp 1447 89
imp 485 1448
imp 1449 89
imp 1450 89
all 1451
imp 1452 89
imp 1453 89
all 1454
imp 1455 89
* 1 17
= 1457 142
imp 1458 89
imp 1456 1459
imp 1460 89
imp 1461 89
all 1462
imp 1463 89
= 470 262
imp 1465 89
all 1466
imp 1467 89
* 262 1
= 1469 17
imp 1470 89
all 1471
imp 1472 89
imp 1473 89
imp 1257 1474
imp 1468 1475
imp 1476 89
imp 1464 1477
imp 1478 89
imp 1479 89
imp 1425 1480
imp 1481 89
imp 1482 89
imp 1424 1483
imp 1484 89
imp 1189 1190
imp 1485 1486
all 1487
all 1488
all 1489
all 1490
all 1491
imp 730 959
imp 1383 1493
all 1494
all 1495
all 1496
all 1497
= 1 142
imp 1231 1499
imp 857 1500
all 1501
imp 1502 89
imp 1200 1503
imp 1504 89
imp 1423 1244
= 262 0
imp 1507 1244
= 184 1089
imp 1509 89
all 1510
imp 1511 89
imp 1512 1442
all 1513
all 1514
s 575
* 1516 5
s 1517
= 284 1518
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
imp 485 1535
imp 1536 89
imp 1537 89
all 1538
imp 1539 89
imp 1540 89
all 1541
imp 1542 89
= 64 490
imp 1544 89
imp 1543 1545
imp 1546 89
imp 1547 89
all 1548
imp 1549 89
imp 1507 89
= 1469 5
imp 1552 89
all 1553
imp 1554 89
imp 1555 89
imp 1551 1556
imp 1468 1557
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
imp 1572 318
imp 1573 89
imp 1571 1574
imp 1575 89
= 365 262
imp 1577 89
imp 364 1578
imp 1579 89
imp 1580 89
all 1581
imp 1582 89
imp 689 1583
imp 1584 89
imp 1302 1585
imp 1586 89
imp 1587 956
imp 1412 1588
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
imp 1599 1261
imp 792 1600
all 1601
all 1602
all 1603
imp 701 1175
all 1605
all 1606
imp 1607 719
imp 1608 89
imp 1609 89
imp 485 1610
imp 1611 89
imp 1612 89
all 1613
imp 1614 89
imp 1615 89
all 1616
imp 1617 89
+ 627 490
= 184 1619
imp 1620 89
all 1621
imp 1622 89
imp 1623 1175
all 1624
all 1625
* 262 127
s 1627
+ 1628 1
+ 490 142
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
imp 485 1650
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
imp 730 1661
all 1662
all 1663
all 1664
= 261 1330
imp 1666 89
all 1667
imp 1668 89
+ 1335 142
= 17 1670
imp 1671 89
all 1672
imp 1673 89
imp 1674 89
imp 1669 1675
imp 1676 89
imp 1677 89
imp 1328 1678
imp 1679 89
imp 1680 89
imp 485 1681
imp 1682 89
imp 1683 89
all 1684
imp 1685 89
imp 1686 89
all 1687
imp 1688 89
imp 1189 1599
imp 1689 1690
imp 147 1691
all 1692
all 1693
all 1694
all 1695
all 1696
* 329 1
= 1698 163
imp 1699 89
all 1700
imp 1701 89
imp 1702 1599
imp 1201 1703
all 1704
all 1705
all 1706
imp 626 1442
all 1708
all 1709
imp 1710 662
imp 1711 89
imp 1712 89
imp 485 1713
imp 1714 89
imp 1715 89
all 1716
imp 1717 89
imp 1718 89
all 1719
imp 1720 89
imp 1721 1190
all 1722
imp 1543 959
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
imp 1201 1736
imp 1468 1737
all 1738
all 1739
all 1740
all 1741
all 1742
all 1486
imp 1218 1744
all 1745
all 1746
all 1747
all 1748
imp 1218 1209
all 1750
all 1751
all 1752
all 1753
imp 1189 959
all 1755
imp 1218 1756
all 1757
all 1758
all 1759
all 1760
= 0 0
imp 1762 319
= 64 0
imp 1764 89
imp 673 1765
imp 1766 89
imp 1767 89
all 1768
imp 1769 89
imp 1762 89
imp 1771 1262
imp 1256 1772
imp 1773 89
imp 1770 1774
imp 1775 89
imp 1776 89
imp 1763 1777
imp 1778 89
imp 1779 89
imp 1243 1780
imp 1781 89
imp 1782 319
all 1783
all 1784
all 1785
imp 1218 1159
all 1787
all 1788
all 1789
all 1790
+ 490 1
= 1792 51
imp 1793 89
all 1794
imp 1795 89
imp 1796 1244
imp 1320 1244
v n11
* 5 1799
s 1800
+ 1801 1
= 1802 496
imp 1803 89
all 1804
imp 1805 89
+ 501 1800
= 142 1807
imp 1808 89
all 1809
imp 1810 89
imp 1811 89
imp 1806 1812
imp 1813 89
imp 420 1814
imp 1512 1815
all 1816
all 1817
imp 1818 1532
imp 1819 89
imp 1820 89
imp 485 1821
imp 1822 89
imp 1823 89
all 1824
imp 1825 89
imp 1826 89
all 1827
imp 1828 89
= 674 262
imp 1830 89
imp 1829 1831
imp 1832 89
imp 1833 89
all 1834
imp 1835 89
= 470 490
imp 1837 89
all 1838
imp 1839 89
* 490 1
= 1841 127
imp 1842 89
all 1843
imp 1844 89
imp 1845 89
imp 1363 1846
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
imp 1796 319
imp 1320 319
imp 626 1815
all 1860
all 1861
imp 1862 662
imp 1863 89
imp 1864 89
imp 485 1865
imp 1866 89
imp 1867 89
all 1868
imp 1869 89
imp 1870 89
all 1871
imp 1872 89
imp 1873 1357
imp 1874 89
imp 1875 89
all 1876
imp 1877 89
= 1841 5
imp 1879 89
all 1880
imp 1881 89
imp 1882 89
imp 1363 1883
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
imp 1894 305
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
imp 1905 1232
all 1906
imp 1218 1907
all 1908
all 1909
all 1910
all 1911
imp 231 89
all 1913
imp 1914 89
imp 1915 206
all 1916
imp 815 815
imp 102 1918
all 1919
imp 1920 89
imp 92 1921
imp 1922 89
imp 1923 89
imp 102 1924
imp 1925 89
all 1926
imp 318 1312
+ 788 5
= 1929 142
imp 1930 89
all 1931
imp 1932 89
imp 1933 89
imp 364 1934
imp 1935 89
imp 324 1936
imp 1937 89
imp 1928 1938
imp 1939 89
imp 369 1940
all 1941
all 1942
all 1943
all 1944
imp 319 1232
+ 70 5
= 1947 127
imp 1948 89
all 1949
imp 1950 89
imp 1951 89
imp 256 1952
imp 1953 89
imp 689 1954
imp 1955 89
imp 1946 1956
imp 1957 89
imp 1958 89
all 1959
imp 1960 89
all 1961
all 1962
imp 901 815
imp 959 1964
all 1965
imp 1966 89
imp 815 1967
imp 1968 89
imp 1969 89
imp 901 1970
imp 1971 89
imp 959 815
imp 901 1973
all 1974
imp 1975 89
imp 901 1976
imp 1977 89
imp 1978 89
imp 815 1979
imp 1980 89
imp 1972 1981
all 1982
all 1983
all 1984
= 788 18
imp 1986 89
all 1987
imp 1988 89
imp 1989 1261
imp 792 1990
all 1991
all 1992
all 1993
imp 1989 792
imp 1261 1995
all 1996
all 1997
all 1998
+ 17 163
+ 0 788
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
* 262 5
+ 142 2012
+ 127 1469
= 2013 2014
imp 2015 89
all 2016
imp 2017 89
imp 2018 89
all 2019
imp 2020 89
+ 127 2012
+ 17 1469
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
+ 127 299
+ 17 1202
= 2044 2045
imp 2046 89
all 2047
imp 2048 89
imp 2049 89
all 2050
imp 2051 89
+ 17 299
+ 127 1202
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
= 1202 127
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
imp 857 815
imp 959 2079
all 2080
imp 2081 89
imp 959 2082
imp 2083 89
imp 2084 89
imp 901 2085
imp 2086 89
imp 901 2079
all 2088
imp 2089 89
imp 959 2090
imp 2091 89
imp 2092 89
imp 815 2093
imp 2094 89
imp 2087 2095
imp 2021 2096
all 2097
all 2098
all 2099
all 2100
imp 1940 369
imp 341 2102
imp 324 2103
all 2104
all 2105
all 2106
all 2107
imp 1940 366
imp 341 2109
all 2110
all 2111
all 2112
all 2113
+ 142 788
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
imp 1244 2127
= 184 142
imp 2129 89
all 2130
imp 2131 89
+ 1202 17
= 2133 127
imp 2134 89
all 2135
imp 2136 89
imp 2137 89
imp 2132 2138
imp 2139 89
imp 849 2140
imp 2141 89
imp 2128 2142
imp 2143 89
imp 857 1973
all 2145
imp 2146 89
imp 901 2147
imp 2148 89
imp 2149 89
imp 959 2150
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
imp 864 2161
all 2162
all 2163
all 2164
all 2161
all 2166
imp 1599 1702
all 2168
all 2169
all 2170
= 788 262
imp 2172 89
all 2173
imp 2174 89
= 788 142
imp 2176 89
all 2177
imp 2178 89
= 59 490
imp 2180 89
all 2181
imp 2182 89
imp 857 959
imp 2183 2184
all 2185
imp 2186 89
imp 2179 2187
imp 2188 89
imp 2189 89
imp 2175 2190
imp 2191 89
* 17 262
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
imp 815 538
imp 901 2219
all 2220
= 55 17
imp 2222 89
all 2223
imp 2224 89
= 59 51
imp 2226 89
all 2227
imp 2228 89
imp 815 2229
imp 901 2230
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
imp 901 538
imp 815 2242
all 2243
= 59 329
imp 2245 89
all 2246
imp 2247 89
imp 2248 901
imp 901 2248
imp 2250 89
imp 2249 2251
imp 2252 89
imp 2244 2253
all 2254
all 2255
all 2256
imp 959 538
imp 815 2258
all 2259
imp 2248 815
imp 815 2248
imp 2262 89
imp 2261 2263
imp 2264 89
imp 2260 2265
all 2266
all 2267
all 2268
imp 792 89
imp 796 89
imp 1262 2271
imp 2270 2272
imp 1318 2273
all 2274
all 2275
all 2276
= 470 575
imp 2278 89
all 2279
imp 2280 89
= 59 627
imp 2282 89
all 2283
imp 2284 89
= 1 575
imp 1231 2286
imp 2285 2287
all 2288
imp 2289 89
imp 2281 2290
imp 2291 89
+ 575 1
= 2293 51
imp 2294 89
all 2295
imp 2296 89
imp 2297 1244
v n12
* 5 2299
s 2300
+ 2301 1
= 2302 496
imp 2303 89
all 2304
imp 2305 89
+ 501 2300
= 142 2307
imp 2308 89
all 2309
imp 2310 89
imp 2311 89
imp 2306 2312
imp 2313 89
imp 420 2314
imp 1512 2315
all 2316
all 2317
imp 2318 1532
imp 2319 89
imp 2320 89
imp 485 2321
imp 2322 89
imp 2323 89
all 2324
imp 2325 89
imp 2326 89
all 2327
imp 2328 89
= 1457 490
imp 2330 89
imp 2329 2331
imp 2332 89
imp 2333 89
all 2334
imp 2335 89
* 575 1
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
imp 2297 318
imp 1325 2315
all 2355
all 2356
imp 2357 1344
imp 2358 89
imp 2359 89
imp 485 2360
imp 2361 89
imp 2362 89
all 2363
imp 2364 89
imp 2365 89
all 2366
imp 2367 89
imp 2368 1357
imp 2369 89
imp 2370 89
all 2371
imp 2372 89
= 2337 5
imp 2374 89
all 2375
imp 2376 89
imp 2377 89
imp 1363 2378
imp 2281 2379
imp 2380 89
imp 2373 2381
imp 2382 89
imp 2383 89
imp 1321 2384
imp 2385 89
imp 2386 89
imp 2354 2387
imp 2388 89
+ 127 17
= 2390 0
imp 2297 2391
* 262 142
= 2393 0
imp 2394 2391
+ 1089 627
= 184 2396
imp 2397 89
all 2398
imp 2399 89
imp 2400 2315
all 2401
all 2402
+ 575 490
s 2404
* 2405 5
s 2406
= 284 2407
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
imp 485 2424
imp 2425 89
imp 2426 89
all 2427
imp 2428 89
imp 2429 89
all 2430
imp 2431 89
* 1 69
* 490 262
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
imp 1363 2460
imp 1551 2461
imp 2292 2462
all 2463
all 2464
all 2465
all 2466
all 2467
all 2468
all 2469
imp 319 89
imp 2394 1244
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
imp 1507 318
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
imp 2297 319
imp 626 2315
all 2515
all 2516
imp 2517 662
imp 2518 89
imp 2519 89
imp 485 2520
imp 2521 89
imp 2522 89
all 2523
imp 2524 89
imp 2525 89
all 2526
imp 2527 89
imp 2528 1357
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
imp 1318 2553
all 2554
all 2555
all 2556
= 59 575
imp 2558 89
all 2559
imp 2560 89
= 1 490
imp 1231 2562
imp 2561 2563
all 2564
imp 2565 89
imp 1840 2566
imp 2567 89
imp 2568 2493
imp 2568 89
imp 2570 318
imp 2571 89
imp 2569 2572
imp 2573 89
imp 2568 2513
imp 2570 319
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
imp 1412 2596
imp 1576 2597
imp 1320 2598
all 2599
all 2600
all 2601
all 2602
all 2603
= 470 1426
imp 2605 89
all 2606
imp 2607 89
= 59 1799
imp 2609 89
all 2610
imp 2611 89
= 1 1426
imp 1231 2613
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
= 1089 0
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
= 2638 496
imp 2639 89
all 2640
imp 2641 89
+ 501 2636
= 142 2643
imp 2644 89
all 2645
imp 2646 89
imp 2647 89
imp 2642 2648
imp 2649 89
imp 420 2650
imp 2634 2651
all 2652
all 2653
v n13
s 2655
* 2656 5
s 2657
= 284 2658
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
imp 485 2675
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
= 470 1799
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
= 627 0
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
= 2731 496
imp 2732 89
all 2733
imp 2734 89
+ 501 2729
= 142 2736
imp 2737 89
all 2738
imp 2739 89
imp 2740 89
imp 2735 2741
imp 2742 89
imp 420 2743
imp 2727 2744
all 2745
all 2746
s 1426
+ 2748 1
s 1799
* 2750 5
s 2751
= 2749 2752
imp 2753 89
all 2754
imp 2755 89
* 1 2752
+ 2757 1426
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
imp 485 2769
imp 2770 89
imp 2771 89
all 2772
imp 2773 89
imp 2774 89
all 2775
imp 2776 89
= 575 0
= 490 0
imp 2778 2779
= 246 627
imp 2781 89
all 2782
imp 2783 89
= 7 1089
imp 2785 89
all 2786
imp 2787 89
* 627 575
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
= 284 2813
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
imp 485 2830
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
= 184 1426
imp 2866 89
all 2867
imp 2868 89
imp 2869 2744
all 2870
all 2871
+ 1516 1
s 627
* 2874 5
s 2875
= 2873 2876
imp 2877 89
all 2878
imp 2879 89
* 1 2876
+ 2881 575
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
imp 485 2893
imp 2894 89
imp 2895 89
all 2896
imp 2897 89
imp 2898 89
all 2899
imp 2900 89
= 246 262
imp 2902 89
all 2903
imp 2904 89
= 7 490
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
imp 2624 1244
= 1799 0
imp 2923 1244
imp 1512 2651
all 2925
all 2926
imp 2927 1532
imp 2928 89
imp 2929 89
imp 485 2930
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
imp 2718 318
imp 2962 89
imp 2961 2963
imp 2964 89
imp 626 2744
all 2966
all 2967
imp 2968 1401
imp 2969 89
imp 2970 89
imp 485 2971
imp 2972 89
imp 2973 89
all 2974
imp 2975 89
imp 2976 89
all 2977
imp 2978 89
= 365 1799
imp 2980 89
imp 364 2981
imp 2982 89
imp 2983 89
all 2984
imp 2985 89
imp 689 2986
imp 2987 89
imp 1302 2988
imp 2989 89
= 490 788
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
imp 815 119
imp 1599 3023
all 3024
all 3025
imp 2229 538
all 3027
imp 206 319
= 52 5
imp 3030 89
imp 673 3031
imp 3032 89
imp 3033 89
all 3034
imp 3035 89
= 788 51
imp 3037 89
all 3038
imp 3039 89
imp 3040 89
imp 207 3041
imp 1256 3042
imp 3043 89
imp 3036 3044
imp 3045 89
imp 3046 89
imp 3029 3047
imp 3048 89
imp 3049 89
imp 1243 3050
imp 3051 89
imp 730 3052
imp 1256 3053
all 3054
all 3055
all 3056
imp 1423 319
imp 1721 1191
imp 3059 89
imp 3060 89
all 3061
imp 3062 89
imp 1201 1556
imp 1468 3064
imp 3065 89
imp 3063 3066
imp 3067 89
imp 3068 89
imp 320 3069
imp 3070 89
imp 3071 89
imp 3058 3072
imp 3073 89
imp 3074 89
all 3075
imp 3076 89
imp 3077 1232
imp 1412 3078
all 3079
all 3080
imp 1230 3081
all 3082
all 3083
imp 1282 1276
imp 1238 3085
all 3086
all 3087
all 3088
imp 1505 3077
imp 1572 206
imp 3091 89
imp 3090 3092
imp 3093 89
imp 3094 1232
imp 1412 3095
all 3096
all 3097
imp 1238 3098
all 3099
all 3100
+ 570 1
= 3102 1518
imp 3103 89
all 3104
imp 3105 89
+ 1523 490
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
imp 485 3118
imp 3119 89
imp 3120 89
all 3121
imp 3122 89
imp 3123 89
all 3124
imp 3125 89
imp 2329 1357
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
imp 1710 1401
imp 3146 89
imp 3147 89
imp 485 3148
imp 3149 89
imp 3150 89
all 3151
imp 3152 89
imp 3153 89
all 3154
imp 3155 89
= 365 142
imp 3157 89
imp 364 3158
imp 3159 89
imp 3160 89
all 3161
imp 3162 89
imp 689 3163
imp 3164 89
imp 1302 3165
imp 3166 89
imp 3167 538
imp 3156 3168
imp 3145 3169
imp 3126 3170
all 3171
all 3172
all 3173
all 3174
imp 1238 3175
all 3176
all 3177
= 470 5
imp 3179 89
all 3180
imp 3181 89
= 1 5
imp 1231 3183
imp 815 3184
all 3185
imp 3186 89
imp 3182 3187
imp 3188 89
imp 2727 2315
all 3190
all 3191
s 1089
+ 3193 1
= 3194 2752
imp 3195 89
all 3196
imp 3197 89
+ 2757 1089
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
imp 485 3210
imp 3211 89
imp 3212 89
all 3213
imp 3214 89
imp 3215 89
all 3216
imp 3217 89
= 470 627
imp 3219 89
all 3220
imp 3221 89
= 59 1089
imp 3223 89
all 3224
imp 3225 89
= 1 627
imp 1231 3227
imp 3226 3228
all 3229
imp 3230 89
imp 3222 3231
imp 3232 89
+ 1089 1
= 3234 51
imp 3235 89
all 3236
imp 3237 89
imp 3238 2779
* 575 1426
= 3240 0
imp 3241 2779
imp 2808 2744
all 3243
all 3244
imp 3245 2827
imp 3246 89
imp 3247 89
imp 485 3248
imp 3249 89
imp 3250 89
all 3251
imp 3252 89
imp 3253 89
all 3254
imp 3255 89
* 627 1799
= 64 3257
imp 3258 89
imp 3256 3259
imp 3260 89
imp 3261 89
all 3262
imp 3263 89
= 470 1089
imp 3265 89
all 3266
imp 3267 89
imp 3241 89
* 1089 1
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
imp 485 3301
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
imp 3238 1244
= 1426 0
imp 3322 1244
imp 1512 2744
all 3324
all 3325
imp 3326 1532
imp 3327 89
imp 3328 89
imp 485 3329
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
imp 3291 318
imp 3361 89
imp 3360 3362
imp 3363 89
imp 2517 1401
imp 3365 89
imp 3366 89
imp 485 3367
imp 3368 89
imp 3369 89
all 3370
imp 3371 89
imp 3372 89
all 3373
imp 3374 89
= 365 1426
imp 3376 89
imp 364 3377
imp 3378 89
imp 3379 89
all 3380
imp 3381 89
imp 689 3382
imp 3383 89
imp 1302 3384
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
imp 1325 510
all 3406
all 3407
imp 3408 1344
imp 3409 89
imp 3410 89
imp 485 3411
imp 3412 89
imp 3413 89
all 3414
imp 3415 89
imp 3416 89
all 3417
imp 3418 89
imp 3419 901
all 3420
* 5 2655
s 3422
+ 3423 1
= 3424 496
imp 3425 89
all 3426
imp 3427 89
+ 501 3422
= 142 3429
imp 3430 89
all 3431
imp 3432 89
imp 3433 89
imp 3428 3434
imp 3435 89
imp 420 3436
imp 2634 3437
all 3438
all 3439
= 2749 2658
imp 3441 89
all 3442
imp 3443 89
+ 2663 1426
= 17 3445
imp 3446 89
all 3447
imp 3448 89
imp 3449 89
imp 3444 3450
imp 3451 89
imp 3452 89
imp 3440 3453
imp 3454 89
imp 3455 89
imp 485 3456
imp 3457 89
imp 3458 89
all 3459
imp 3460 89
imp 3461 89
all 3462
imp 3463 89
= 2790 1426
imp 3465 89
imp 2788 3466
imp 3467 89
imp 3468 89
all 3469
imp 3470 89
imp 2784 3471
imp 3472 89
imp 2780 3473
imp 3474 89
= 59 1426
imp 3476 89
all 3477
imp 3478 89
= 1 1089
imp 1231 3480
imp 3479 3481
all 3482
imp 3483 89
imp 3268 3484
imp 3485 89
+ 1426 1
= 3487 51
imp 3488 89
all 3489
imp 3490 89
imp 3491 2779
* 5 2630
s 3493
+ 3494 1
= 3495 496
imp 3496 89
all 3497
imp 3498 89
+ 501 3493
= 142 3500
imp 3501 89
all 3502
imp 3503 89
imp 3504 89
imp 3499 3505
imp 3506 89
imp 420 3507
imp 2808 3508
all 3509
all 3510
imp 3511 2827
imp 3512 89
imp 3513 89
imp 485 3514
imp 3515 89
imp 3516 89
all 3517
imp 3518 89
imp 3519 89
all 3520
imp 3521 89
= 64 627
imp 3523 89
imp 3522 3524
imp 3525 89
imp 3526 89
all 3527
imp 3528 89
imp 2778 89
* 1426 1
= 3531 5
imp 3532 89
all 3533
imp 3534 89
imp 3535 89
imp 3530 3536
imp 2608 3537
imp 3538 89
imp 3529 3539
imp 3540 89
imp 3541 89
imp 2780 3542
imp 3543 89
imp 3544 89
imp 3492 3545
imp 3546 89
imp 3547 89
all 3548
imp 3549 89
imp 3486 3550
imp 3486 89
imp 3552 1507
imp 3553 89
imp 3551 3554
imp 3555 89
imp 2869 3437
all 3557
all 3558
imp 3559 2890
imp 3560 89
imp 3561 89
imp 485 3562
imp 3563 89
imp 3564 89
all 3565
imp 3566 89
imp 3567 89
all 3568
imp 3569 89
= 2910 575
imp 3571 89
imp 2909 3572
imp 3573 89
imp 3574 89
all 3575
imp 3576 89
imp 2905 3577
imp 3578 89
imp 1798 3579
imp 3580 89
imp 3491 1244
imp 1512 3508
all 3583
all 3584
imp 3585 1532
imp 3586 89
imp 3587 89
imp 485 3588
imp 3589 89
imp 3590 89
all 3591
imp 3592 89
imp 3593 89
all 3594
imp 3595 89
imp 3596 3339
imp 3597 89
imp 3598 89
all 3599
imp 3600 89
imp 3345 3536
imp 2608 3602
imp 3603 89
imp 3601 3604
imp 3605 89
imp 3606 89
imp 3323 3607
imp 3608 89
imp 3609 89
imp 3582 3610
imp 3611 89
imp 3612 89
all 3613
imp 3614 89
imp 3486 3615
imp 3552 318
imp 3617 89
imp 3616 3618
imp 3619 89
imp 626 3437
all 3621
all 3622
imp 3623 1401
imp 3624 89
imp 3625 89
imp 485 3626
imp 3627 89
imp 3628 89
all 3629
imp 3630 89
imp 3631 89
all 3632
imp 3633 89
imp 3634 3388
imp 3620 3635
imp 3581 3636
imp 3570 3637
imp 3556 3638
imp 3475 3639
imp 3464 3640
all 3641
all 3642
all 3643
all 3644
all 3645
all 3646
all 3647
all 3648
imp 3421 3649
imp 3189 3650
all 3651
all 3652
all 3653
= 365 2299
imp 3655 89
imp 364 3656
imp 3657 89
imp 3658 89
all 3659
imp 3660 89
imp 689 3661
imp 3662 89
imp 1302 3663
imp 3664 89
imp 626 3508
all 3666
all 3667
imp 3668 1401
imp 3669 89
imp 3670 89
imp 485 3671
imp 3672 89
imp 3673 89
all 3674
imp 3675 89
imp 3676 89
all 3677
imp 3678 89
= 59 2299
imp 3680 89
all 3681
imp 3682 89
= 1 1799
imp 1231 3684
imp 3683 3685
all 3686
imp 3687 89
imp 2695 3688
imp 3689 89
+ 2299 1
= 3691 51
imp 3692 89
all 3693
imp 3694 89
imp 3695 1244
imp 2803 1244
v n17
* 5 3698
s 3699
+ 3700 1
= 3701 496
imp 3702 89
all 3703
imp 3704 89
+ 501 3699
= 142 3706
imp 3707 89
all 3708
imp 3709 89
imp 3710 89
imp 3705 3711
imp 3712 89
imp 420 3713
imp 1512 3714
all 3715
all 3716
imp 3717 1532
imp 3718 89
imp 3719 89
imp 485 3720
imp 3721 89
imp 3722 89
all 3723
imp 3724 89
imp 3725 89
all 3726
imp 3727 89
imp 3728 2840
imp 3729 89
imp 3730 89
all 3731
imp 3732 89
= 470 2299
imp 3734 89
all 3735
imp 3736 89
* 2299 1
= 3738 5
imp 3739 89
all 3740
imp 3741 89
imp 3742 89
imp 2846 3743
imp 3737 3744
imp 3745 89
imp 3733 3746
imp 3747 89
imp 3748 89
imp 3697 3749
imp 3750 89
imp 3751 89
imp 3696 3752
imp 3753 89
imp 3754 89
all 3755
imp 3756 89
imp 3690 3757
imp 3690 89
imp 3759 318
imp 3760 89
imp 3758 3761
imp 3762 89
imp 2869 3508
all 3764
all 3765
imp 3766 2890
imp 3767 89
imp 3768 89
imp 485 3769
imp 3770 89
imp 3771 89
all 3772
imp 3773 89
imp 3774 89
all 3775
imp 3776 89
imp 3695 2779
imp 2808 3714
all 3779
all 3780
imp 3781 2827
imp 3782 89
imp 3783 89
imp 485 3784
imp 3785 89
imp 3786 89
all 3787
imp 3788 89
imp 3789 89
all 3790
imp 3791 89
imp 3792 3524
imp 3793 89
imp 3794 89
all 3795
imp 3796 89
imp 3530 3743
imp 3737 3798
imp 3799 89
imp 3797 3800
imp 3801 89
imp 3802 89
imp 2780 3803
imp 3804 89
imp 3805 89
imp 3778 3806
imp 3807 89
imp 3808 89
all 3809
imp 3810 89
imp 3690 3811
imp 3759 1507
imp 3813 89
imp 3812 3814
imp 3815 89
= 2790 2299
imp 3817 89
imp 2788 3818
imp 3819 89
imp 3820 89
all 3821
imp 3822 89
imp 2784 3823
imp 3824 89
imp 2780 3825
imp 3826 89
= 184 3698
imp 3828 89
all 3829
imp 3830 89
imp 3831 3508
all 3832
all 3833
s 2630
* 3835 5
s 3836
= 2749 3837
imp 3838 89
all 3839
imp 3840 89
* 1 3837
+ 3842 1426
= 17 3843
imp 3844 89
all 3845
imp 3846 89
imp 3847 89
imp 3841 3848
imp 3849 89
imp 3850 89
imp 3834 3851
imp 3852 89
imp 3853 89
imp 485 3854
imp 3855 89
imp 3856 89
all 3857
imp 3858 89
imp 3859 89
all 3860
imp 3861 89
v n18
= 184 3863
imp 3864 89
all 3865
imp 3866 89
imp 3867 2651
all 3868
all 3869
+ 2750 1
s 2635
* 3872 5
s 3873
= 3871 3874
imp 3875 89
all 3876
imp 3877 89
* 1 3874
+ 3879 1799
= 17 3880
imp 3881 89
all 3882
imp 3883 89
imp 3884 89
imp 3878 3885
imp 3886 89
imp 3887 89
imp 3870 3888
imp 3889 89
imp 3890 89
imp 485 3891
imp 3892 89
imp 3893 89
all 3894
imp 3895 89
imp 3896 89
all 3897
imp 3898 89
imp 2719 2778
= 246 1089
imp 3901 89
all 3902
imp 3903 89
= 7 1426
imp 3905 89
all 3906
imp 3907 89
* 1089 627
+ 3909 1
= 3910 2655
imp 3911 89
imp 3908 3912
imp 3913 89
imp 3914 89
all 3915
imp 3916 89
imp 3904 3917
imp 3918 89
imp 3900 3919
imp 3920 89
= 59 2655
imp 3922 89
all 3923
imp 3924 89
= 1 2299
imp 1231 3926
imp 3925 3927
all 3928
imp 3929 89
imp 3737 3930
imp 3931 89
+ 2655 1
= 3933 51
imp 3934 89
all 3935
imp 3936 89
imp 3937 2778
* 5 3863
s 3939
+ 3940 1
= 3941 496
imp 3942 89
all 3943
imp 3944 89
+ 501 3939
= 142 3946
imp 3947 89
all 3948
imp 3949 89
imp 3950 89
imp 3945 3951
imp 3952 89
imp 420 3953
imp 2727 3954
all 3955
all 3956
= 284 2752
imp 3958 89
all 3959
imp 3960 89
+ 2757 127
= 17 3962
imp 3963 89
all 3964
imp 3965 89
imp 3966 89
imp 3961 3967
imp 3968 89
imp 3969 89
imp 3957 3970
imp 3971 89
imp 3972 89
imp 485 3973
imp 3974 89
imp 3975 89
all 3976
imp 3977 89
imp 3978 89
all 3979
imp 3980 89
= 64 1089
imp 3982 89
imp 3981 3983
imp 3984 89
imp 3985 89
all 3986
imp 3987 89
= 470 2655
imp 3989 89
all 3990
imp 3991 89
imp 2719 89
* 2655 1
= 3994 5
imp 3995 89
all 3996
imp 3997 89
imp 3998 89
imp 3993 3999
imp 3992 4000
imp 4001 89
imp 3988 4002
imp 4003 89
imp 4004 89
imp 3900 4005
imp 4006 89
imp 4007 89
imp 3938 4008
imp 4009 89
imp 4010 89
all 4011
imp 4012 89
imp 3932 4013
imp 3932 89
imp 4015 2779
imp 4016 89
imp 4014 4017
imp 4018 89
= 184 1799
imp 4020 89
all 4021
imp 4022 89
imp 4023 2651
all 4024
all 4025
+ 2874 1
* 3193 5
s 4028
= 4027 4029
imp 4030 89
all 4031
imp 4032 89
* 1 4029
+ 4034 627
= 17 4035
imp 4036 89
all 4037
imp 4038 89
imp 4039 89
imp 4033 4040
imp 4041 89
imp 4042 89
imp 4026 4043
imp 4044 89
imp 4045 89
imp 485 4046
imp 4047 89
imp 4048 89
all 4049
imp 4050 89
imp 4051 89
all 4052
imp 4053 89
imp 1507 1320
= 246 490
imp 4056 89
all 4057
imp 4058 89
= 7 575
imp 4060 89
all 4061
imp 4062 89
+ 2434 1
= 4064 627
imp 4065 89
imp 4063 4066
imp 4067 89
imp 4068 89
all 4069
imp 4070 89
imp 4059 4071
imp 4072 89
imp 4055 4073
imp 4074 89
imp 3937 1320
= 2655 0
imp 4077 1320
imp 2869 3954
all 4079
all 4080
= 284 2876
imp 4082 89
all 4083
imp 4084 89
+ 2881 127
= 17 4086
imp 4087 89
all 4088
imp 4089 89
imp 4090 89
imp 4085 4091
imp 4092 89
imp 4093 89
imp 4081 4094
imp 4095 89
imp 4096 89
imp 485 4097
imp 4098 89
imp 4099 89
all 4100
imp 4101 89
imp 4102 89
all 4103
imp 4104 89
= 64 2728
imp 4106 89
imp 4105 4107
imp 4108 89
imp 4109 89
all 4110
imp 4111 89
imp 4077 89
imp 4113 3999
imp 3992 4114
imp 4115 89
imp 4112 4116
imp 4117 89
imp 4118 89
imp 4078 4119
imp 4120 89
imp 4121 89
imp 4076 4122
imp 4123 89
imp 4124 89
all 4125
imp 4126 89
imp 3932 4127
imp 4015 1244
imp 4129 89
imp 4128 4130
imp 4131 89
imp 1325 2651
all 4133
all 4134
+ 263 1
= 4136 1330
imp 4137 89
all 4138
imp 4139 89
+ 1335 262
= 17 4141
imp 4142 89
all 4143
imp 4144 89
imp 4145 89
imp 4140 4146
imp 4147 89
imp 4148 89
imp 4135 4149
imp 4150 89
imp 4151 89
imp 485 4152
imp 4153 89
imp 4154 89
all 4155
imp 4156 89
imp 4157 89
all 4158
imp 4159 89
= 343 2655
imp 4161 89
imp 328 4162
imp 4163 89
imp 4164 89
all 4165
imp 4166 89
imp 324 4167
imp 4168 89
imp 342 4169
imp 4170 89
= 142 1
imp 4171 4172
imp 4160 4173
imp 4132 4174
imp 4075 4175
imp 4054 4176
imp 4019 4177
imp 3921 4178
imp 3899 4179
v n19
= 184 4181
imp 4182 89
all 4183
imp 4184 89
imp 4185 3714
all 4186
all 4187
s 2299
+ 4189 1
s 3698
* 4191 5
s 4192
= 4190 4193
imp 4194 89
all 4195
imp 4196 89
* 1 4193
+ 4198 2299
= 17 4199
imp 4200 89
all 4201
imp 4202 89
imp 4203 89
imp 4197 4204
imp 4205 89
imp 4206 89
imp 4188 4207
imp 4208 89
imp 4209 89
imp 485 4210
imp 4211 89
imp 4212 89
all 4213
imp 4214 89
imp 4215 89
all 4216
imp 4217 89
imp 2625 2719
= 246 1426
imp 4220 89
all 4221
imp 4222 89
= 7 1799
imp 4224 89
all 4225
imp 4226 89
* 1426 1089
+ 4228 1
= 4229 2728
imp 4230 89
imp 4227 4231
imp 4232 89
imp 4233 89
all 4234
imp 4235 89
imp 4223 4236
imp 4237 89
imp 4219 4238
imp 4239 89
= 59 2728
imp 4241 89
all 4242
imp 4243 89
= 1 2655
imp 1231 4245
imp 4244 4246
all 4247
imp 4248 89
imp 3992 4249
imp 4250 89
+ 2728 1
= 4252 51
imp 4253 89
all 4254
imp 4255 89
imp 4256 2719
= 184 2728
imp 4258 89
all 4259
imp 4260 89
* 5 4181
s 4262
+ 4263 1
= 4264 496
imp 4265 89
all 4266
imp 4267 89
+ 501 4262
= 142 4269
imp 4270 89
all 4271
imp 4272 89
imp 4273 89
imp 4268 4274
imp 4275 89
imp 420 4276
imp 4261 4277
all 4278
all 4279
* 4189 5
s 4281
= 284 4282
imp 4283 89
all 4284
imp 4285 89
* 1 4282
+ 4287 127
= 17 4288
imp 4289 89
all 4290
imp 4291 89
imp 4292 89
imp 4286 4293
imp 4294 89
imp 4295 89
imp 4280 4296
imp 4297 89
imp 4298 89
imp 485 4299
imp 4300 89
imp 4301 89
all 4302
imp 4303 89
imp 4304 89
all 4305
imp 4306 89
= 64 1426
imp 4308 89
imp 4307 4309
imp 4310 89
imp 4311 89
all 4312
imp 4313 89
= 470 2728
imp 4315 89
all 4316
imp 4317 89
imp 2625 89
* 2728 1
= 4320 5
imp 4321 89
all 4322
imp 4323 89
imp 4324 89
imp 4319 4325
imp 4318 4326
imp 4327 89
imp 4314 4328
imp 4329 89
imp 4330 89
imp 4219 4331
imp 4332 89
imp 4333 89
imp 4257 4334
imp 4335 89
imp 4336 89
all 4337
imp 4338 89
imp 4251 4339
imp 4251 89
imp 4341 2778
imp 4342 89
imp 4340 4343
imp 4344 89
= 3194 2813
imp 4346 89
all 4347
imp 4348 89
+ 2818 1089
= 17 4350
imp 4351 89
all 4352
imp 4353 89
imp 4354 89
imp 4349 4355
imp 4356 89
imp 4357 89
imp 3781 4358
imp 4359 89
imp 4360 89
imp 485 4361
imp 4362 89
imp 4363 89
all 4364
imp 4365 89
imp 4366 89
all 4367
imp 4368 89
imp 2779 1507
= 246 575
imp 4371 89
all 4372
imp 4373 89
= 7 627
imp 4375 89
all 4376
imp 4377 89
* 575 490
+ 4379 1
= 4380 1089
imp 4381 89
imp 4378 4382
imp 4383 89
imp 4384 89
all 4385
imp 4386 89
imp 4374 4387
imp 4388 89
imp 4370 4389
imp 4390 89
imp 4256 1507
= 2728 0
imp 4393 1507
imp 4023 4277
all 4395
all 4396
= 284 4029
imp 4398 89
all 4399
imp 4400 89
+ 4034 127
= 17 4402
imp 4403 89
all 4404
imp 4405 89
imp 4406 89
imp 4401 4407
imp 4408 89
imp 4409 89
imp 4397 4410
imp 4411 89
imp 4412 89
imp 485 4413
imp 4414 89
imp 4415 89
all 4416
imp 4417 89
imp 4418 89
all 4419
imp 4420 89
= 64 2630
imp 4422 89
imp 4421 4423
imp 4424 89
imp 4425 89
all 4426
imp 4427 89
imp 4393 89
imp 4429 4325
imp 4318 4430
imp 4431 89
imp 4428 4432
imp 4433 89
imp 4434 89
imp 4394 4435
imp 4436 89
imp 4437 89
imp 4392 4438
imp 4439 89
imp 4440 89
all 4441
imp 4442 89
imp 4251 4443
imp 4341 1320
imp 4445 89
imp 4444 4446
imp 4447 89
= 261 1518
imp 4449 89
all 4450
imp 4451 89
+ 1523 142
= 17 4453
imp 4454 89
all 4455
imp 4456 89
imp 4457 89
imp 4452 4458
imp 4459 89
imp 4460 89
imp 3717 4461
imp 4462 89
imp 4463 89
imp 485 4464
imp 4465 89
imp 4466 89
all 4467
imp 4468 89
imp 4469 89
all 4470
imp 4471 89
= 365 2728
imp 4473 89
imp 364 4474
imp 4475 89
imp 4476 89
all 4477
imp 4478 89
imp 689 4479
imp 4480 89
imp 1302 4481
imp 4482 89
= 262 1
imp 4483 4484
imp 4472 4485
imp 4448 4486
imp 4391 4487
imp 4369 4488
imp 4345 4489
imp 4240 4490
imp 4218 4491
all 4492
v n20
= 184 4494
imp 4495 89
all 4496
imp 4497 89
imp 4498 3954
all 4499
all 4500
+ 2656 1
s 3863
* 4503 5
s 4504
= 4502 4505
imp 4506 89
all 4507
imp 4508 89
* 1 4505
+ 4510 2655
= 17 4511
imp 4512 89
all 4513
imp 4514 89
imp 4515 89
imp 4509 4516
imp 4517 89
imp 4518 89
imp 4501 4519
imp 4520 89
imp 4521 89
imp 485 4522
imp 4523 89
imp 4524 89
all 4525
imp 4526 89
imp 4527 89
all 4528
imp 4529 89
imp 3322 2625
= 246 1799
imp 4532 89
all 4533
imp 4534 89
= 7 2299
imp 4536 89
all 4537
imp 4538 89
* 1799 1426
+ 4540 1
= 4541 2630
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
= 59 2630
imp 4553 89
all 4554
imp 4555 89
= 1 2728
imp 1231 4557
imp 4556 4558
all 4559
imp 4560 89
imp 4318 4561
imp 4562 89
+ 2630 1
= 4564 51
imp 4565 89
all 4566
imp 4567 89
imp 4568 2625
* 5 4494
s 4570
+ 4571 1
= 4572 496
imp 4573 89
all 4574
imp 4575 89
+ 501 4570
= 142 4577
imp 4578 89
all 4579
imp 4580 89
imp 4581 89
imp 4576 4582
imp 4583 89
imp 420 4584
imp 2634 4585
all 4586
all 4587
imp 4588 2672
imp 4589 89
imp 4590 89
imp 485 4591
imp 4592 89
imp 4593 89
all 4594
imp 4595 89
imp 4596 89
all 4597
imp 4598 89
imp 4599 3339
imp 4600 89
imp 4601 89
all 4602
imp 4603 89
= 470 2630
imp 4605 89
all 4606
imp 4607 89
* 2630 1
= 4609 5
imp 4610 89
all 4611
imp 4612 89
imp 4613 89
imp 3345 4614
imp 4608 4615
imp 4616 89
imp 4604 4617
imp 4618 89
imp 4619 89
imp 4531 4620
imp 4621 89
imp 4622 89
imp 4569 4623
imp 4624 89
imp 4625 89
all 4626
imp 4627 89
imp 4563 4628
imp 4563 89
imp 4630 2719
imp 4631 89
imp 4629 4632
imp 4633 89
imp 3957 2766
imp 4635 89
imp 4636 89
imp 485 4637
imp 4638 89
imp 4639 89
all 4640
imp 4641 89
imp 4642 89
all 4643
imp 4644 89
imp 4568 1244
= 2630 0
imp 4647 1244
imp 1512 4585
all 4649
all 4650
imp 4651 1532
imp 4652 89
imp 4653 89
imp 485 4654
imp 4655 89
imp 4656 89
all 4657
imp 4658 89
imp 4659 89
all 4660
imp 4661 89
= 64 2635
imp 4663 89
imp 4662 4664
imp 4665 89
imp 4666 89
all 4667
imp 4668 89
imp 4647 89
imp 4670 4614
imp 4608 4671
imp 4672 89
imp 4669 4673
imp 4674 89
imp 4675 89
imp 4648 4676
imp 4677 89
imp 4678 89
imp 4646 4679
imp 4680 89
imp 4681 89
all 4682
imp 4683 89
imp 4563 4684
imp 4630 318
imp 4686 89
imp 4685 4687
imp 4688 89
imp 626 3954
all 4690
all 4691
imp 4692 1401
imp 4693 89
imp 4694 89
imp 485 4695
imp 4696 89
imp 4697 89
all 4698
imp 4699 89
imp 4700 89
all 4701
imp 4702 89
= 365 2630
imp 4704 89
imp 364 4705
imp 4706 89
imp 4707 89
all 4708
imp 4709 89
imp 689 4710
imp 4711 89
imp 1302 4712
imp 4713 89
= 490 1
imp 4714 4715
imp 4703 4716
imp 4689 4717
imp 3475 4718
imp 4645 4719
imp 4634 4720
imp 4552 4721
imp 4530 4722
all 4723
all 4724
v n21
= 184 4726
imp 4727 89
all 4728
imp 4729 89
imp 4730 4277
all 4731
all 4732
s 2728
+ 4734 1
s 4181
* 4736 5
s 4737
= 4735 4738
imp 4739 89
all 4740
imp 4741 89
* 1 4738
+ 4743 2728
= 17 4744
imp 4745 89
all 4746
imp 4747 89
imp 4748 89
imp 4742 4749
imp 4750 89
imp 4751 89
imp 4733 4752
imp 4753 89
imp 4754 89
imp 485 4755
imp 4756 89
imp 4757 89
all 4758
imp 4759 89
imp 4760 89
all 4761
imp 4762 89
imp 2923 3322
= 246 2299
imp 4765 89
all 4766
imp 4767 89
= 7 2655
imp 4769 89
all 4770
imp 4771 89
+ 2627 1
= 4773 2635
imp 4774 89
imp 4772 4775
imp 4776 89
imp 4777 89
all 4778
imp 4779 89
imp 4768 4780
imp 4781 89
imp 4764 4782
imp 4783 89
= 59 2635
imp 4785 89
all 4786
imp 4787 89
= 1 2630
imp 1231 4789
imp 4788 4790
all 4791
imp 4792 89
imp 4608 4793
imp 4794 89
+ 2635 1
= 4796 51
imp 4797 89
all 4798
imp 4799 89
imp 4800 3322
= 184 2635
imp 4802 89
all 4803
imp 4804 89
* 5 4726
s 4806
+ 4807 1
= 4808 496
imp 4809 89
all 4810
imp 4811 89
+ 501 4806
= 142 4813
imp 4814 89
all 4815
imp 4816 89
imp 4817 89
imp 4812 4818
imp 4819 89
imp 420 4820
imp 4805 4821
all 4822
all 4823
* 4734 5
s 4825
= 284 4826
imp 4827 89
all 4828
imp 4829 89
* 1 4826
+ 4831 127
= 17 4832
imp 4833 89
all 4834
imp 4835 89
imp 4836 89
imp 4830 4837
imp 4838 89
imp 4839 89
imp 4824 4840
imp 4841 89
imp 4842 89
imp 485 4843
imp 4844 89
imp 4845 89
all 4846
imp 4847 89
imp 4848 89
all 4849
imp 4850 89
imp 4851 2940
imp 4852 89
imp 4853 89
all 4854
imp 4855 89
= 470 2635
imp 4857 89
all 4858
imp 4859 89
* 2635 1
= 4861 5
imp 4862 89
all 4863
imp 4864 89
imp 4865 89
imp 2946 4866
imp 4860 4867
imp 4868 89
imp 4856 4869
imp 4870 89
imp 4871 89
imp 4764 4872
imp 4873 89
imp 4874 89
imp 4801 4875
imp 4876 89
imp 4877 89
all 4878
imp 4879 89
imp 4795 4880
imp 4795 89
imp 4882 2625
imp 4883 89
imp 4881 4884
imp 4885 89
= 3871 4282
imp 4887 89
all 4888
imp 4889 89
+ 4287 1799
= 17 4891
imp 4892 89
all 4893
imp 4894 89
imp 4895 89
imp 4890 4896
imp 4897 89
imp 4898 89
imp 4280 4899
imp 4900 89
imp 4901 89
imp 485 4902
imp 4903 89
imp 4904 89
all 4905
imp 4906 89
imp 4907 89
all 4908
imp 4909 89
imp 2719 1244
* 1089 142
+ 4912 1
= 4913 1799
imp 4914 89
imp 3908 4915
imp 4916 89
imp 4917 89
all 4918
imp 4919 89
imp 3904 4920
imp 4921 89
imp 4911 4922
imp 4923 89
imp 4800 1244
= 2635 0
imp 4926 1244
imp 1512 4821
all 4928
all 4929
imp 4930 1532
imp 4931 89
imp 4932 89
imp 485 4933
imp 4934 89
imp 4935 89
all 4936
imp 4937 89
imp 4938 89
all 4939
imp 4940 89
= 64 3698
imp 4942 89
imp 4941 4943
imp 4944 89
imp 4945 89
all 4946
imp 4947 89
imp 4926 89
imp 4949 4866
imp 4860 4950
imp 4951 89
imp 4948 4952
imp 4953 89
imp 4954 89
imp 4927 4955
imp 4956 89
imp 4957 89
imp 4925 4958
imp 4959 89
imp 4960 89
all 4961
imp 4962 89
imp 4795 4963
imp 4882 318
imp 4965 89
imp 4964 4966
imp 4967 89
imp 626 4277
all 4969
all 4970
imp 4971 1401
imp 4972 89
imp 4973 89
imp 485 4974
imp 4975 89
imp 4976 89
all 4977
imp 4978 89
imp 4979 89
all 4980
imp 4981 89
= 365 2635
imp 4983 89
imp 364 4984
imp 4985 89
imp 4986 89
all 4987
imp 4988 89
imp 689 4989
imp 4990 89
imp 1302 4991
imp 4992 89
imp 4993 3387
imp 4982 4994
imp 4968 4995
imp 4924 4996
imp 4910 4997
imp 4886 4998
imp 4784 4999
imp 4763 5000
all 5001
all 5002
all 5003
v n22
= 184 5005
imp 5006 89
all 5007
imp 5008 89
imp 5009 4585
all 5010
all 5011
+ 3835 1
s 4494
* 5014 5
s 5015
= 5013 5016
imp 5017 89
all 5018
imp 5019 89
* 1 5016
+ 5021 2630
= 17 5022
imp 5023 89
all 5024
imp 5025 89
imp 5026 89
imp 5020 5027
imp 5028 89
imp 5029 89
imp 5012 5030
imp 5031 89
imp 5032 89
imp 485 5033
imp 5034 89
imp 5035 89
all 5036
imp 5037 89
imp 5038 89
all 5039
imp 5040 89
imp 2803 2923
= 246 2655
imp 5043 89
all 5044
imp 5045 89
= 7 2728
imp 5047 89
all 5048
imp 5049 89
+ 2684 1
= 5051 3698
imp 5052 89
imp 5050 5053
imp 5054 89
imp 5055 89
all 5056
imp 5057 89
imp 5046 5058
imp 5059 89
imp 5042 5060
imp 5061 89
= 59 3698
imp 5063 89
all 5064
imp 5065 89
= 1 2635
imp 1231 5067
imp 5066 5068
all 5069
imp 5070 89
imp 4860 5071
imp 5072 89
+ 3698 1
= 5074 51
imp 5075 89
all 5076
imp 5077 89
imp 5078 2923
* 5 5005
s 5080
+ 5081 1
= 5082 496
imp 5083 89
all 5084
imp 5085 89
+ 501 5080
= 142 5087
imp 5088 89
all 5089
imp 5090 89
imp 5091 89
imp 5086 5092
imp 5093 89
imp 420 5094
imp 3831 5095
all 5096
all 5097
= 284 3837
imp 5099 89
all 5100
imp 5101 89
+ 3842 127
= 17 5103
imp 5104 89
all 5105
imp 5106 89
imp 5107 89
imp 5102 5108
imp 5109 89
imp 5110 89
imp 5098 5111
imp 5112 89
imp 5113 89
imp 485 5114
imp 5115 89
imp 5116 89
all 5117
imp 5118 89
imp 5119 89
all 5120
imp 5121 89
imp 5122 2840
imp 5123 89
imp 5124 89
all 5125
imp 5126 89
= 470 3698
imp 5128 89
all 5129
imp 5130 89
* 3698 1
= 5132 5
imp 5133 89
all 5134
imp 5135 89
imp 5136 89
imp 2846 5137
imp 5131 5138
imp 5139 89
imp 5127 5140
imp 5141 89
imp 5142 89
imp 5042 5143
imp 5144 89
imp 5145 89
imp 5079 5146
imp 5147 89
imp 5148 89
all 5149
imp 5150 89
imp 5073 5151
imp 5073 89
imp 5153 3322
imp 5154 89
imp 5152 5155
imp 5156 89
= 2873 2658
imp 5158 89
all 5159
imp 5160 89
+ 2663 575
= 17 5162
imp 5163 89
all 5164
imp 5165 89
imp 5166 89
imp 5161 5167
imp 5168 89
imp 5169 89
imp 4588 5170
imp 5171 89
imp 5172 89
imp 485 5173
imp 5174 89
imp 5175 89
all 5176
imp 5177 89
imp 5178 89
all 5179
imp 5180 89
imp 5078 1244
= 3698 0
imp 5183 1244
imp 1512 5095
all 5185
all 5186
imp 5187 1532
imp 5188 89
imp 5189 89
imp 485 5190
imp 5191 89
imp 5192 89
all 5193
imp 5194 89
imp 5195 89
all 5196
imp 5197 89
= 64 3863
imp 5199 89
imp 5198 5200
imp 5201 89
imp 5202 89
all 5203
imp 5204 89
imp 5183 89
imp 5206 5137
imp 5131 5207
imp 5208 89
imp 5205 5209
imp 5210 89
imp 5211 89
imp 5184 5212
imp 5213 89
imp 5214 89
imp 5182 5215
imp 5216 89
imp 5217 89
all 5218
imp 5219 89
imp 5073 5220
imp 5153 318
imp 5222 89
imp 5221 5223
imp 5224 89
imp 626 4585
all 5226
all 5227
imp 5228 1401
imp 5229 89
imp 5230 89
imp 485 5231
imp 5232 89
imp 5233 89
all 5234
imp 5235 89
imp 5236 89
all 5237
imp 5238 89
= 365 3698
imp 5240 89
imp 364 5241
imp 5242 89
imp 5243 89
all 5244
imp 5245 89
imp 689 5246
imp 5247 89
imp 1302 5248
imp 5249 89
imp 5250 3387
imp 5239 5251
imp 5225 5252
imp 2921 5253
imp 5181 5254
imp 5157 5255
imp 5062 5256
imp 5041 5257
all 5258
all 5259
all 5260
all 5261
v n23
= 184 5263
imp 5264 89
all 5265
imp 5266 89
imp 5267 4821
all 5268
all 5269
+ 3872 1
s 4726
* 5272 5
s 5273
= 5271 5274
imp 5275 89
all 5276
imp 5277 89
* 1 5274
+ 5279 2635
= 17 5280
imp 5281 89
all 5282
imp 5283 89
imp 5284 89
imp 5278 5285
imp 5286 89
imp 5287 89
imp 5270 5288
imp 5289 89
imp 5290 89
imp 485 5291
imp 5292 89
imp 5293 89
all 5294
imp 5295 89
imp 5296 89
all 5297
imp 5298 89
imp 4077 2803
= 246 2728
imp 5301 89
all 5302
imp 5303 89
= 7 2630
imp 5305 89
all 5306
imp 5307 89
* 2728 2655
+ 5309 1
= 5310 3863
imp 5311 89
imp 5308 5312
imp 5313 89
imp 5314 89
all 5315
imp 5316 89
imp 5304 5317
imp 5318 89
imp 5300 5319
imp 5320 89
= 59 3863
imp 5322 89
all 5323
imp 5324 89
= 1 3698
imp 1231 5326
imp 5325 5327
all 5328
imp 5329 89
imp 5131 5330
imp 5331 89
+ 3863 1
= 5333 51
imp 5334 89
all 5335
imp 5336 89
imp 5337 2779
imp 4077 2779
* 5 5263
s 5340
+ 5341 1
= 5342 496
imp 5343 89
all 5344
imp 5345 89
+ 501 5340
= 142 5347
imp 5348 89
all 5349
imp 5350 89
imp 5351 89
imp 5346 5352
imp 5353 89
imp 420 5354
imp 2808 5355
all 5356
all 5357
imp 5358 2827
imp 5359 89
imp 5360 89
imp 485 5361
imp 5362 89
imp 5363 89
all 5364
imp 5365 89
imp 5366 89
all 5367
imp 5368 89
imp 5369 4107
imp 5370 89
imp 5371 89
all 5372
imp 5373 89
= 470 3863
imp 5375 89
all 5376
imp 5377 89
* 3863 1
= 5379 5
imp 5380 89
all 5381
imp 5382 89
imp 5383 89
imp 4113 5384
imp 5378 5385
imp 5386 89
imp 5374 5387
imp 5388 89
imp 5389 89
imp 5339 5390
imp 5391 89
imp 5392 89
imp 5338 5393
imp 5394 89
imp 5395 89
all 5396
imp 5397 89
imp 5332 5398
imp 5332 89
imp 5400 1507
imp 5401 89
imp 5399 5402
imp 5403 89
imp 2869 4821
all 5405
all 5406
imp 5407 2890
imp 5408 89
imp 5409 89
imp 485 5410
imp 5411 89
imp 5412 89
all 5413
imp 5414 89
imp 5415 89
all 5416
imp 5417 89
= 2910 2655
imp 5419 89
imp 2909 5420
imp 5421 89
imp 5422 89
all 5423
imp 5424 89
imp 2905 5425
imp 5426 89
imp 1798 5427
imp 5428 89
imp 5337 1244
= 3863 0
imp 5431 1244
imp 1512 5355
all 5433
all 5434
imp 5435 1532
imp 5436 89
imp 5437 89
imp 485 5438
imp 5439 89
imp 5440 89
all 5441
imp 5442 89
imp 5443 89
all 5444
imp 5445 89
= 64 4181
imp 5447 89
imp 5446 5448
imp 5449 89
imp 5450 89
all 5451
imp 5452 89
imp 5431 89
imp 5454 5384
imp 5378 5455
imp 5456 89
imp 5453 5457
imp 5458 89
imp 5459 89
imp 5432 5460
imp 5461 89
imp 5462 89
imp 5430 5463
imp 5464 89
imp 5465 89
all 5466
imp 5467 89
imp 5332 5468
imp 5400 318
imp 5470 89
imp 5469 5471
imp 5472 89
imp 626 4821
all 5474
all 5475
imp 5476 1401
imp 5477 89
imp 5478 89
imp 485 5479
imp 5480 89
imp 5481 89
all 5482
imp 5483 89
imp 5484 89
all 5485
imp 5486 89
= 365 3863
imp 5488 89
imp 364 5489
imp 5490 89
imp 5491 89
all 5492
imp 5493 89
imp 689 5494
imp 5495 89
imp 1302 5496
imp 5497 89
imp 5498 3387
imp 5487 5499
imp 5473 5500
imp 5429 5501
imp 5418 5502
imp 5404 5503
imp 5321 5504
imp 5299 5505
all 5506
all 5507
all 5508
all 5509
all 5510
v n24
= 184 5512
imp 5513 89
all 5514
imp 5515 89
imp 5516 5095
all 5517
all 5518
+ 4191 1
s 5005
* 5521 5
s 5522
= 5520 5523
imp 5524 89
all 5525
imp 5526 89
* 1 5523
+ 5528 3698
= 17 5529
imp 5530 89
all 5531
imp 5532 89
imp 5533 89
imp 5527 5534
imp 5535 89
imp 5536 89
imp 5519 5537
imp 5538 89
imp 5539 89
imp 485 5540
imp 5541 89
imp 5542 89
all 5543
imp 5544 89
imp 5545 89
all 5546
imp 5547 89
imp 4393 2779
= 246 2630
imp 5550 89
all 5551
imp 5552 89
= 7 2635
imp 5554 89
all 5555
imp 5556 89
* 2630 575
+ 5558 1
= 5559 4181
imp 5560 89
imp 5557 5561
imp 5562 89
imp 5563 89
all 5564
imp 5565 89
imp 5553 5566
imp 5567 89
imp 5549 5568
imp 5569 89
= 59 4181
imp 5571 89
all 5572
imp 5573 89
= 1 3863
imp 1231 5575
imp 5574 5576
all 5577
imp 5578 89
imp 5378 5579
imp 5580 89
+ 4181 1
= 5582 51
imp 5583 89
all 5584
imp 5585 89
imp 5586 2779
* 5 5512
s 5588
+ 5589 1
= 5590 496
imp 5591 89
all 5592
imp 5593 89
+ 501 5588
= 142 5595
imp 5596 89
all 5597
imp 5598 89
imp 5599 89
imp 5594 5600
imp 5601 89
imp 420 5602
imp 2808 5603
all 5604
all 5605
imp 5606 2827
imp 5607 89
imp 5608 89
imp 485 5609
imp 5610 89
imp 5611 89
all 5612
imp 5613 89
imp 5614 89
all 5615
imp 5616 89
imp 5617 3524
imp 5618 89
imp 5619 89
all 5620
imp 5621 89
= 470 4181
imp 5623 89
all 5624
imp 5625 89
* 4181 1
= 5627 5
imp 5628 89
all 5629
imp 5630 89
imp 5631 89
imp 3530 5632
imp 5626 5633
imp 5634 89
imp 5622 5635
imp 5636 89
imp 5637 89
imp 2780 5638
imp 5639 89
imp 5640 89
imp 5587 5641
imp 5642 89
imp 5643 89
all 5644
imp 5645 89
imp 5581 5646
imp 5581 89
imp 5648 1507
imp 5649 89
imp 5647 5650
imp 5651 89
imp 2869 5095
all 5653
all 5654
imp 5655 2890
imp 5656 89
imp 5657 89
imp 485 5658
imp 5659 89
imp 5660 89
all 5661
imp 5662 89
imp 5663 89
all 5664
imp 5665 89
imp 5586 1244
= 4181 0
imp 5668 1244
imp 1512 5603
all 5670
all 5671
imp 5672 1532
imp 5673 89
imp 5674 89
imp 485 5675
imp 5676 89
imp 5677 89
all 5678
imp 5679 89
imp 5680 89
all 5681
imp 5682 89
= 64 4494
imp 5684 89
imp 5683 5685
imp 5686 89
imp 5687 89
all 5688
imp 5689 89
imp 5668 89
imp 5691 5632
imp 5626 5692
imp 5693 89
imp 5690 5694
imp 5695 89
imp 5696 89
imp 5669 5697
imp 5698 89
imp 5699 89
imp 5667 5700
imp 5701 89
imp 5702 89
all 5703
imp 5704 89
imp 5581 5705
imp 5648 318
imp 5707 89
imp 5706 5708
imp 5709 89
imp 626 5095
all 5711
all 5712
imp 5713 1401
imp 5714 89
imp 5715 89
imp 485 5716
imp 5717 89
imp 5718 89
all 5719
imp 5720 89
imp 5721 89
all 5722
imp 5723 89
= 365 4181
imp 5725 89
imp 364 5726
imp 5727 89
imp 5728 89
all 5729
imp 5730 89
imp 689 5731
imp 5732 89
imp 1302 5733
imp 5734 89
imp 5735 3387
imp 5724 5736
imp 5710 5737
imp 3581 5738
imp 5666 5739
imp 5652 5740
imp 5570 5741
imp 5548 5742
all 5743
all 5744
all 5745
all 5746
all 5747
all 5748
v n25
= 184 5750
imp 5751 89
all 5752
imp 5753 89
imp 5754 5355
all 5755
all 5756
s 5263
* 5758 5
s 5759
= 2749 5760
imp 5761 89
all 5762
imp 5763 89
* 1 5760
+ 5765 1426
= 17 5766
imp 5767 89
all 5768
imp 5769 89
imp 5770 89
imp 5764 5771
imp 5772 89
imp 5773 89
imp 5757 5774
imp 5775 89
imp 5776 89
imp 485 5777
imp 5778 89
imp 5779 89
all 5780
imp 5781 89
imp 5782 89
all 5783
imp 5784 89
= 2790 4494
imp 5786 89
imp 2788 5787
imp 5788 89
imp 5789 89
all 5790
imp 5791 89
imp 2784 5792
imp 5793 89
imp 2780 5794
imp 5795 89
= 59 4494
imp 5797 89
all 5798
imp 5799 89
= 1 4181
imp 1231 5801
imp 5800 5802
all 5803
imp 5804 89
imp 5626 5805
imp 5806 89
+ 4494 1
= 5808 51
imp 5809 89
all 5810
imp 5811 89
imp 5812 2779
* 5 5750
s 5814
+ 5815 1
= 5816 496
imp 5817 89
all 5818
imp 5819 89
+ 501 5814
= 142 5821
imp 5822 89
all 5823
imp 5824 89
imp 5825 89
imp 5820 5826
imp 5827 89
imp 420 5828
imp 2808 5829
all 5830
all 5831
imp 5832 2827
imp 5833 89
imp 5834 89
imp 485 5835
imp 5836 89
imp 5837 89
all 5838
imp 5839 89
imp 5840 89
all 5841
imp 5842 89
imp 5843 3524
imp 5844 89
imp 5845 89
all 5846
imp 5847 89
= 470 4494
imp 5849 89
all 5850
imp 5851 89
* 4494 1
= 5853 5
imp 5854 89
all 5855
imp 5856 89
imp 5857 89
imp 3530 5858
imp 5852 5859
imp 5860 89
imp 5848 5861
imp 5862 89
imp 5863 89
imp 2780 5864
imp 5865 89
imp 5866 89
imp 5813 5867
imp 5868 89
imp 5869 89
all 5870
imp 5871 89
imp 5807 5872
imp 5807 89
imp 5874 1507
imp 5875 89
imp 5873 5876
imp 5877 89
imp 2869 5355
all 5879
all 5880
imp 5881 2890
imp 5882 89
imp 5883 89
imp 485 5884
imp 5885 89
imp 5886 89
all 5887
imp 5888 89
imp 5889 89
all 5890
imp 5891 89
imp 5812 1244
= 4494 0
imp 5894 1244
imp 1512 5829
all 5896
all 5897
imp 5898 1532
imp 5899 89
imp 5900 89
imp 485 5901
imp 5902 89
imp 5903 89
all 5904
imp 5905 89
imp 5906 89
all 5907
imp 5908 89
= 64 4726
imp 5910 89
imp 5909 5911
imp 5912 89
imp 5913 89
all 5914
imp 5915 89
imp 5894 89
imp 5917 5858
imp 5852 5918
imp 5919 89
imp 5916 5920
imp 5921 89
imp 5922 89
imp 5895 5923
imp 5924 89
imp 5925 89
imp 5893 5926
imp 5927 89
imp 5928 89
all 5929
imp 5930 89
imp 5807 5931
imp 5874 318
imp 5933 89
imp 5932 5934
imp 5935 89
imp 626 5355
all 5937
all 5938
imp 5939 1401
imp 5940 89
imp 5941 89
imp 485 5942
imp 5943 89
imp 5944 89
all 5945
imp 5946 89
imp 5947 89
all 5948
imp 5949 89
= 365 4494
imp 5951 89
imp 364 5952
imp 5953 89
imp 5954 89
all 5955
imp 5956 89
imp 689 5957
imp 5958 89
imp 1302 5959
imp 5960 89
imp 5961 3387
imp 5950 5962
imp 5936 5963
imp 3581 5964
imp 5892 5965
imp 5878 5966
imp 5796 5967
imp 5785 5968
all 5969
all 5970
all 5971
all 5972
all 5973
all 5974
all 5975
= 284 3874
imp 5977 89
all 5978
imp 5979 89
+ 3879 127
= 17 5981
imp 5982 89
all 5983
imp 5984 89
imp 5985 89
imp 5980 5986
imp 5987 89
imp 5988 89
imp 3870 5989
imp 5990 89
imp 5991 89
imp 485 5992
imp 5993 89
imp 5994 89
all 5995
imp 5996 89
imp 5997 89
all 5998
imp 5999 89
imp 6000 3925
all 6001
imp 4185 510
all 6003
all 6004
= 284 4193
imp 6006 89
all 6007
imp 6008 89
+ 4198 127
= 17 6010
imp 6011 89
all 6012
imp 6013 89
imp 6014 89
imp 6009 6015
imp 6016 89
imp 6017 89
imp 6005 6018
imp 6019 89
imp 6020 89
imp 485 6021
imp 6022 89
imp 6023 89
all 6024
imp 6025 89
imp 6026 89
all 6027
imp 6028 89
imp 6029 4244
all 6030
v n26
= 184 6032
imp 6033 89
all 6034
imp 6035 89
imp 6036 3437
all 6037
all 6038
s 5512
* 6040 5
s 6041
= 2749 6042
imp 6043 89
all 6044
imp 6045 89
* 1 6042
+ 6047 1426
= 17 6048
imp 6049 89
all 6050
imp 6051 89
imp 6052 89
imp 6046 6053
imp 6054 89
imp 6055 89
imp 6039 6056
imp 6057 89
imp 6058 89
imp 485 6059
imp 6060 89
imp 6061 89
all 6062
imp 6063 89
imp 6064 89
all 6065
imp 6066 89
= 2790 4726
imp 6068 89
imp 2788 6069
imp 6070 89
imp 6071 89
all 6072
imp 6073 89
imp 2784 6074
imp 6075 89
imp 2780 6076
imp 6077 89
= 4726 0
imp 6079 1244
= 64 5005
imp 6081 89
imp 3596 6082
imp 6083 89
imp 6084 89
all 6085
imp 6086 89
imp 6079 89
imp 6088 3536
imp 2608 6089
imp 6090 89
imp 6087 6091
imp 6092 89
imp 6093 89
imp 6080 6094
imp 6095 89
imp 6096 89
imp 3582 6097
imp 6098 89
imp 6099 89
all 6100
imp 6101 89
imp 3486 6102
imp 6103 3618
imp 6104 89
= 365 4726
imp 6106 89
imp 364 6107
imp 6108 89
imp 6109 89
all 6110
imp 6111 89
imp 689 6112
imp 6113 89
imp 1302 6114
imp 6115 89
imp 6116 3387
imp 3634 6117
imp 6105 6118
imp 3581 6119
imp 3570 6120
imp 3556 6121
imp 6078 6122
imp 6067 6123
all 6124
all 6125
all 6126
all 6127
all 6128
all 6129
all 6130
all 6131
imp 6031 6132
imp 3189 6133
imp 4498 510
all 6135
all 6136
= 284 4505
imp 6138 89
all 6139
imp 6140 89
+ 4510 127
= 17 6142
imp 6143 89
all 6144
imp 6145 89
imp 6146 89
imp 6141 6147
imp 6148 89
imp 6149 89
imp 6137 6150
imp 6151 89
imp 6152 89
imp 485 6153
imp 6154 89
imp 6155 89
all 6156
imp 6157 89
imp 6158 89
all 6159
imp 6160 89
imp 6161 901
all 6162
v n27
= 184 6164
imp 6165 89
all 6166
imp 6167 89
imp 6168 3437
all 6169
all 6170
s 5750
* 6172 5
s 6173
= 2749 6174
imp 6175 89
all 6176
imp 6177 89
* 1 6174
+ 6179 1426
= 17 6180
imp 6181 89
all 6182
imp 6183 89
imp 6184 89
imp 6178 6185
imp 6186 89
imp 6187 89
imp 6171 6188
imp 6189 89
imp 6190 89
imp 485 6191
imp 6192 89
imp 6193 89
all 6194
imp 6195 89
imp 6196 89
all 6197
imp 6198 89
imp 6199 3640
all 6200
all 6201
all 6202
all 6203
all 6204
all 6205
all 6206
all 6207
imp 6163 6208
imp 3189 6209
all 6210
hyp
spec 3653 2299 6212
spec 6211 1799 6213
spec 6134 1426 6214
mp 3690 6215 6212
mp 6002 6216 6212
spec 5976 575 6217
spec 5749 490 6218
spec 5511 262 6219
spec 5262 142 6220
spec 5004 127 6221
spec 4725 17 6222
spec 4493 5 6223
spec 4180 1 6224
mp 3862 6225 6212
mp 3827 6226 6212
mp 3816 6227 6212
mp 3777 6228 6212
= 4064 5
imp 6230 89
imp 4063 6231
imp 6232 89
imp 6233 89
all 6234
imp 6235 89
imp 4059 6236
imp 6237 89
imp 4055 6238
imp 6239 89
imp 2778 2719
* 627 1089
+ 6242 1
= 6243 2299
imp 6244 89
imp 2788 6245
imp 6246 89
imp 6247 89
all 6248
imp 6249 89
imp 2784 6250
imp 6251 89
imp 6241 6252
imp 6253 89
imp 2719 2625
* 1089 1426
+ 6256 1
= 6257 2655
imp 6258 89
imp 3908 6259
imp 6260 89
imp 6261 89
all 6262
imp 6263 89
imp 3904 6264
imp 6265 89
imp 6255 6266
imp 6267 89
imp 2719 206
* 1089 5
+ 6270 1
= 6271 2655
imp 6272 89
imp 3908 6273
imp 6274 89
imp 6275 89
all 6276
imp 6277 89
imp 3904 6278
imp 6279 89
imp 6269 6280
imp 6281 89
= 1089 1
imp 6282 6283
imp 6268 6284
imp 2625 319
* 1426 17
+ 6287 1
= 6288 2728
imp 6289 89
imp 4227 6290
imp 6291 89
imp 6292 89
all 6293
imp 6294 89
imp 4223 6295
imp 6296 89
imp 6286 6297
imp 6298 89
imp 2625 206
* 1426 5
+ 6301 1
= 6302 2728
imp 6303 89
imp 4227 6304
imp 6305 89
imp 6306 89
all 6307
imp 6308 89
imp 4223 6309
imp 6310 89
imp 6300 6311
imp 6312 89
imp 6313 119
imp 6299 6314
all 6315
= 330 2630
imp 6317 89
imp 328 6318
imp 6319 89
imp 6320 89
all 6321
imp 6322 89
imp 324 6323
imp 6324 89
imp 320 6325
imp 6326 89
= 343 2630
imp 6328 89
imp 328 6329
imp 6330 89
imp 6331 89
all 6332
imp 6333 89
imp 324 6334
imp 6335 89
imp 342 6336
imp 6337 89
imp 6338 119
imp 6327 6339
all 6340
all 6341
spec 359 1799 6212
spec 6342 575 6343
spec 6316 627 6344
spec 6285 490 6345
imp 206 2625
+ 1427 1
= 6348 2655
imp 6349 89
imp 256 6350
imp 6351 89
imp 6352 89
all 6353
imp 6354 89
imp 250 6355
imp 6356 89
imp 6347 6357
imp 6358 89
= 4190 3837
imp 6360 89
all 6361
imp 6362 89
+ 3842 2299
= 17 6364
imp 6365 89
all 6366
imp 6367 89
imp 6368 89
imp 6363 6369
imp 6370 89
imp 6371 89
imp 3834 6372
imp 6373 89
imp 6374 89
imp 485 6375
imp 6376 89
imp 6377 89
all 6378
imp 6379 89
imp 6380 89
all 6381
imp 6382 89
= 4502 3874
imp 6384 89
all 6385
imp 6386 89
+ 3879 2655
= 17 6388
imp 6389 89
all 6390
imp 6391 89
imp 6392 89
imp 6387 6393
imp 6394 89
imp 6395 89
imp 3870 6396
imp 6397 89
imp 6398 89
imp 485 6399
imp 6400 89
imp 6401 89
all 6402
imp 6403 89
imp 6404 89
all 6405
imp 6406 89
= 1426 1
imp 6000 6408
imp 6407 6409
= 261 4193
imp 6411 89
all 6412
imp 6413 89
+ 4198 142
= 17 6415
imp 6416 89
all 6417
imp 6418 89
imp 6419 89
imp 6414 6420
imp 6421 89
imp 6422 89
imp 4188 6423
imp 6424 89
imp 6425 89
imp 485 6426
imp 6427 89
imp 6428 89
all 6429
imp 6430 89
imp 6431 89
all 6432
imp 6433 89
imp 4188 6018
imp 6435 89
imp 6436 89
imp 485 6437
imp 6438 89
imp 6439 89
all 6440
imp 6441 89
imp 6442 89
all 6443
imp 6444 89
imp 6445 119
imp 6434 6446
all 6447
imp 4692 662
imp 6449 89
imp 6450 89
imp 485 6451
imp 6452 89
imp 6453 89
all 6454
imp 6455 89
imp 6456 89
all 6457
imp 6458 89
imp 6459 119
imp 4703 6460
all 6461
all 6462
spec 1417 1426 6212
spec 6463 2299 6464
spec 6448 1089 6465
spec 6410 575 6466
mp 6383 6467 6212
mp 3862 6468 6212
subst 6359 1089 575 6469 6212
mp 6254 6346 6470
mp 3827 6471 6212
subst 6240 627 490 6472 6212
mp 3581 6229 6473
mp 3763 6474 6212
mp 3679 6475 6212
mp 3665 6476 6212
intro 6477
intro 6478
intro 6479
intro 6480
intro 6481
intro 6482
intro 6483
intro 6484
intro 6485
intro 6486
gen 6487
gen 6488
gen 6489
gen 6490
gen 6491
gen 6492
gen 6493
gen 6494
gen 6495
gen 6496
intro 6497
intro 6498
gen 6499
gen 6500
gen 6501
intro 6502
= 1089 4379
= 365 2789
imp 6505 89
imp 364 6506
imp 6507 89
imp 6508 89
all 6509
imp 6510 89
imp 689 6511
imp 6512 89
imp 1302 6513
imp 6514 89
= 2789 0
imp 6516 1244
= 64 3909
imp 6518 89
imp 3596 6519
imp 6520 89
imp 6521 89
all 6522
imp 6523 89
imp 6516 89
imp 6525 3536
imp 2608 6526
imp 6527 89
imp 6524 6528
imp 6529 89
imp 6530 89
imp 6517 6531
imp 6532 89
imp 6533 89
imp 3582 6534
imp 6535 89
imp 6536 89
all 6537
imp 6538 89
imp 3486 6539
imp 6540 3618
imp 6541 89
imp 4805 2744
all 6543
all 6544
= 3871 4826
imp 6546 89
all 6547
imp 6548 89
+ 4831 1799
= 17 6550
imp 6551 89
all 6552
imp 6553 89
imp 6554 89
imp 6549 6555
imp 6556 89
imp 6557 89
imp 6545 6558
imp 6559 89
imp 6560 89
imp 485 6561
imp 6562 89
imp 6563 89
all 6564
imp 6565 89
imp 6566 89
all 6567
imp 6568 89
imp 2624 1320
= 3909 0
imp 6571 1320
imp 2869 2651
all 6573
all 6574
imp 6575 4094
imp 6576 89
imp 6577 89
imp 485 6578
imp 6579 89
imp 6580 89
all 6581
imp 6582 89
imp 6583 89
all 6584
imp 6585 89
= 64 4228
imp 6587 89
imp 6586 6588
imp 6589 89
imp 6590 89
all 6591
imp 6592 89
imp 6571 89
imp 6594 2702
imp 2695 6595
imp 6596 89
imp 6593 6597
imp 6598 89
imp 6599 89
imp 6572 6600
imp 6601 89
imp 6602 89
imp 6570 6603
imp 6604 89
imp 6605 89
all 6606
imp 6607 89
imp 2619 6608
imp 2718 1244
imp 6610 89
imp 6609 6611
imp 6612 89
imp 1325 2744
all 6614
all 6615
imp 6616 4149
imp 6617 89
imp 6618 89
imp 485 6619
imp 6620 89
imp 6621 89
all 6622
imp 6623 89
imp 6624 89
all 6625
imp 6626 89
= 330 3909
imp 6628 89
imp 328 6629
imp 6630 89
imp 6631 89
all 6632
imp 6633 89
imp 324 6634
imp 6635 89
imp 320 6636
imp 6637 89
imp 2624 2778
imp 2727 2651
all 6640
all 6641
imp 6642 3970
imp 6643 89
imp 6644 89
imp 485 6645
imp 6646 89
imp 6647 89
all 6648
imp 6649 89
imp 6650 89
all 6651
imp 6652 89
imp 6653 3983
imp 6654 89
imp 6655 89
all 6656
imp 6657 89
imp 3993 2702
imp 2695 6659
imp 6660 89
imp 6658 6661
imp 6662 89
imp 6663 89
imp 3900 6664
imp 6665 89
imp 6666 89
imp 6639 6667
imp 6668 89
imp 6669 89
all 6670
imp 6671 89
imp 2619 6672
imp 2718 2779
imp 6674 89
imp 6673 6675
imp 6676 89
imp 4023 2744
all 6678
all 6679
imp 6680 4043
imp 6681 89
imp 6682 89
imp 485 6683
imp 6684 89
imp 6685 89
all 6686
imp 6687 89
imp 6688 89
all 6689
imp 6690 89
imp 1507 206
* 490 5
+ 6693 1
= 6694 627
imp 6695 89
imp 4063 6696
imp 6697 89
imp 6698 89
all 6699
imp 6700 89
imp 4059 6701
imp 6702 89
imp 6692 6703
imp 6704 89
imp 6705 119
imp 6691 6706
imp 6677 6707
imp 6638 6708
imp 6627 6709
imp 6613 6710
imp 6569 6711
imp 3695 1507
= 4228 0
imp 6714 1507
imp 4023 3714
all 6716
all 6717
imp 6718 4410
imp 6719 89
imp 6720 89
imp 485 6721
imp 6722 89
imp 6723 89
all 6724
imp 6725 89
imp 6726 89
all 6727
imp 6728 89
= 64 4540
imp 6730 89
imp 6729 6731
imp 6732 89
imp 6733 89
all 6734
imp 6735 89
imp 6714 89
imp 6737 3743
imp 3737 6738
imp 6739 89
imp 6736 6740
imp 6741 89
imp 6742 89
imp 6715 6743
imp 6744 89
imp 6745 89
imp 6713 6746
imp 6747 89
imp 6748 89
all 6749
imp 6750 89
imp 3690 6751
imp 3759 1320
imp 6753 89
imp 6752 6754
imp 6755 89
imp 3585 3115
imp 6757 89
imp 6758 89
imp 485 6759
imp 6760 89
imp 6761 89
all 6762
imp 6763 89
imp 6764 89
all 6765
imp 6766 89
+ 289 1
= 6768 4228
imp 6769 89
imp 298 6770
imp 6771 89
imp 6772 89
all 6773
imp 6774 89
imp 849 6775
imp 6776 89
imp 1425 6777
imp 6778 89
imp 3695 2719
imp 4261 3714
all 6781
all 6782
imp 6783 4296
imp 6784 89
imp 6785 89
imp 485 6786
imp 6787 89
imp 6788 89
all 6789
imp 6790 89
imp 6791 89
all 6792
imp 6793 89
imp 6794 4309
imp 6795 89
imp 6796 89
all 6797
imp 6798 89
imp 4319 3743
imp 3737 6800
imp 6801 89
imp 6799 6802
imp 6803 89
imp 6804 89
imp 4219 6805
imp 6806 89
imp 6807 89
imp 6780 6808
imp 6809 89
imp 6810 89
all 6811
imp 6812 89
imp 3690 6813
imp 3759 2778
imp 6815 89
imp 6814 6816
imp 6817 89
= 261 2813
imp 6819 89
all 6820
imp 6821 89
+ 2818 142
= 17 6823
imp 6824 89
all 6825
imp 6826 89
imp 6827 89
imp 6822 6828
imp 6829 89
imp 6830 89
imp 3511 6831
imp 6832 89
imp 6833 89
imp 485 6834
imp 6835 89
imp 6836 89
all 6837
imp 6838 89
imp 6839 89
all 6840
imp 6841 89
= 365 1089
imp 6843 89
imp 364 6844
imp 6845 89
imp 6846 89
all 6847
imp 6848 89
imp 689 6849
imp 6850 89
imp 1302 6851
imp 6852 89
imp 6853 306
imp 6842 6854
imp 6818 6855
imp 6779 6856
imp 6767 6857
imp 6756 6858
imp 6383 6859
all 6860
imp 3937 2779
= 4540 0
imp 6863 2779
imp 2808 3954
all 6865
all 6866
imp 6867 2827
imp 6868 89
imp 6869 89
imp 485 6870
imp 6871 89
imp 6872 89
all 6873
imp 6874 89
imp 6875 89
all 6876
imp 6877 89
= 64 2627
imp 6879 89
imp 6878 6880
imp 6881 89
imp 6882 89
all 6883
imp 6884 89
imp 6863 89
imp 6886 3999
imp 3992 6887
imp 6888 89
imp 6885 6889
imp 6890 89
imp 6891 89
imp 6864 6892
imp 6893 89
imp 6894 89
imp 6862 6895
imp 6896 89
imp 6897 89
all 6898
imp 6899 89
imp 3932 6900
imp 4015 1507
imp 6902 89
imp 6901 6903
imp 6904 89
imp 6575 2890
imp 6906 89
imp 6907 89
imp 485 6908
imp 6909 89
imp 6910 89
all 6911
imp 6912 89
imp 6913 89
all 6914
imp 6915 89
= 2910 4540
imp 6917 89
imp 2909 6918
imp 6919 89
imp 6920 89
all 6921
imp 6922 89
imp 2905 6923
imp 6924 89
imp 1798 6925
imp 6926 89
imp 3937 1244
imp 1512 3954
all 6929
all 6930
imp 6931 1532
imp 6932 89
imp 6933 89
imp 485 6934
imp 6935 89
imp 6936 89
all 6937
imp 6938 89
imp 6939 89
all 6940
imp 6941 89
imp 6942 3339
imp 6943 89
imp 6944 89
all 6945
imp 6946 89
imp 3345 3999
imp 3992 6948
imp 6949 89
imp 6947 6950
imp 6951 89
imp 6952 89
imp 3323 6953
imp 6954 89
imp 6955 89
imp 6928 6956
imp 6957 89
imp 6958 89
all 6959
imp 6960 89
imp 3932 6961
imp 4015 318
imp 6963 89
imp 6962 6964
imp 6965 89
imp 626 2651
all 6967
all 6968
imp 6969 1401
imp 6970 89
imp 6971 89
imp 485 6972
imp 6973 89
imp 6974 89
all 6975
imp 6976 89
imp 6977 89
all 6978
imp 6979 89
imp 6980 3388
imp 6966 6981
imp 6927 6982
imp 6916 6983
imp 6905 6984
imp 6407 6985
all 6986
all 6987
= 4735 4193
imp 6989 89
all 6990
imp 6991 89
+ 4198 2728
= 17 6993
imp 6994 89
all 6995
imp 6996 89
imp 6997 89
imp 6992 6998
imp 6999 89
imp 7000 89
imp 4188 7001
imp 7002 89
imp 7003 89
imp 485 7004
imp 7005 89
imp 7006 89
all 7007
imp 7008 89
imp 7009 89
all 7010
imp 7011 89
imp 4256 2778
imp 2628 2778
imp 2727 4277
all 7015
all 7016
imp 7017 3970
imp 7018 89
imp 7019 89
imp 485 7020
imp 7021 89
imp 7022 89
all 7023
imp 7024 89
imp 7025 89
all 7026
imp 7027 89
imp 7028 2686
imp 7029 89
imp 7030 89
all 7031
imp 7032 89
imp 2696 4325
imp 4318 7034
imp 7035 89
imp 7033 7036
imp 7037 89
imp 7038 89
imp 7014 7039
imp 7040 89
imp 7041 89
imp 7013 7042
imp 7043 89
imp 7044 89
all 7045
imp 7046 89
imp 4251 7047
imp 4341 2779
imp 7049 89
imp 7048 7050
imp 7051 89
imp 6718 4043
imp 7053 89
imp 7054 89
imp 485 7055
imp 7056 89
imp 7057 89
all 7058
imp 7059 89
imp 7060 89
all 7061
imp 7062 89
* 490 142
+ 7064 1
= 7065 2627
imp 7066 89
imp 4063 7067
imp 7068 89
imp 7069 89
all 7070
imp 7071 89
imp 4059 7072
imp 7073 89
imp 1508 7074
imp 7075 89
imp 4256 1244
imp 1512 4277
all 7078
all 7079
imp 7080 1532
imp 7081 89
imp 7082 89
imp 485 7083
imp 7084 89
imp 7085 89
all 7086
imp 7087 89
imp 7088 89
all 7089
imp 7090 89
imp 7091 2940
imp 7092 89
imp 7093 89
all 7094
imp 7095 89
imp 2946 4325
imp 4318 7097
imp 7098 89
imp 7096 7099
imp 7100 89
imp 7101 89
imp 2924 7102
imp 7103 89
imp 7104 89
imp 7077 7105
imp 7106 89
imp 7107 89
all 7108
imp 7109 89
imp 4251 7110
imp 4341 318
imp 7112 89
imp 7111 7113
imp 7114 89
imp 626 3714
all 7116
all 7117
imp 7118 1401
imp 7119 89
imp 7120 89
imp 485 7121
imp 7122 89
imp 7123 89
all 7124
imp 7125 89
imp 7126 89
all 7127
imp 7128 89
imp 2990 3387
imp 7129 7130
imp 7115 7131
imp 7076 7132
imp 7063 7133
imp 7052 7134
imp 7012 7135
all 7136
all 7137
all 7138
= 5013 4505
imp 7140 89
all 7141
imp 7142 89
+ 4510 2630
= 17 7144
imp 7145 89
all 7146
imp 7147 89
imp 7148 89
imp 7143 7149
imp 7150 89
imp 7151 89
imp 4501 7152
imp 7153 89
imp 7154 89
imp 485 7155
imp 7156 89
imp 7157 89
all 7158
imp 7159 89
imp 7160 89
all 7161
imp 7162 89
imp 4568 2719
= 2684 0
imp 7165 2719
imp 4261 4585
all 7167
all 7168
imp 7169 4296
imp 7170 89
imp 7171 89
imp 485 7172
imp 7173 89
imp 7174 89
all 7175
imp 7176 89
imp 7177 89
all 7178
imp 7179 89
= 64 5309
imp 7181 89
imp 7180 7182
imp 7183 89
imp 7184 89
all 7185
imp 7186 89
imp 7165 89
imp 7188 4614
imp 4608 7189
imp 7190 89
imp 7187 7191
imp 7192 89
imp 7193 89
imp 7166 7194
imp 7195 89
imp 7196 89
imp 7164 7197
imp 7198 89
imp 7199 89
all 7200
imp 7201 89
imp 4563 7202
imp 4630 2778
imp 7204 89
imp 7203 7205
imp 7206 89
= 2873 2813
imp 7208 89
all 7209
imp 7210 89
+ 2818 575
= 17 7212
imp 7213 89
all 7214
imp 7215 89
imp 7216 89
imp 7211 7217
imp 7218 89
imp 7219 89
imp 6867 7220
imp 7221 89
imp 7222 89
imp 485 7223
imp 7224 89
imp 7225 89
all 7226
imp 7227 89
imp 7228 89
all 7229
imp 7230 89
= 2910 2684
imp 7232 89
imp 2909 7233
imp 7234 89
imp 7235 89
all 7236
imp 7237 89
imp 2905 7238
imp 7239 89
imp 1798 7240
imp 7241 89
imp 4662 2840
imp 7243 89
imp 7244 89
all 7245
imp 7246 89
imp 2846 4614
imp 4608 7248
imp 7249 89
imp 7247 7250
imp 7251 89
imp 7252 89
imp 3697 7253
imp 7254 89
imp 7255 89
imp 4646 7256
imp 7257 89
imp 7258 89
all 7259
imp 7260 89
imp 4563 7261
imp 7262 4687
imp 7263 89
imp 3665 3387
imp 4703 7265
imp 7264 7266
imp 7242 7267
imp 7231 7268
imp 7207 7269
imp 7163 7270
all 7271
all 7272
all 7273
all 7274
= 5271 4738
imp 7276 89
all 7277
imp 7278 89
+ 4743 2635
= 17 7280
imp 7281 89
all 7282
imp 7283 89
imp 7284 89
imp 7279 7285
imp 7286 89
imp 7287 89
imp 4733 7288
imp 7289 89
imp 7290 89
imp 485 7291
imp 7292 89
imp 7293 89
all 7294
imp 7295 89
imp 7296 89
all 7297
imp 7298 89
imp 4800 2779
= 5309 0
imp 7301 2779
imp 2808 4821
all 7303
all 7304
imp 7305 2827
imp 7306 89
imp 7307 89
imp 485 7308
imp 7309 89
imp 7310 89
all 7311
imp 7312 89
imp 7313 89
all 7314
imp 7315 89
* 2630 2728
= 64 7317
imp 7318 89
imp 7316 7319
imp 7320 89
imp 7321 89
all 7322
imp 7323 89
imp 7301 89
imp 7325 4866
imp 4860 7326
imp 7327 89
imp 7324 7328
imp 7329 89
imp 7330 89
imp 7302 7331
imp 7332 89
imp 7333 89
imp 7300 7334
imp 7335 89
imp 7336 89
all 7337
imp 7338 89
imp 4795 7339
imp 4882 1507
imp 7341 89
imp 7340 7342
imp 7343 89
imp 2869 4277
all 7345
all 7346
imp 7347 2890
imp 7348 89
imp 7349 89
imp 485 7350
imp 7351 89
imp 7352 89
all 7353
imp 7354 89
imp 7355 89
all 7356
imp 7357 89
= 2910 5309
imp 7359 89
imp 2909 7360
imp 7361 89
imp 7362 89
all 7363
imp 7364 89
imp 2905 7365
imp 7366 89
imp 1798 7367
imp 7368 89
imp 4077 1244
imp 4941 4107
imp 7371 89
imp 7372 89
all 7373
imp 7374 89
imp 4113 4866
imp 4860 7376
imp 7377 89
imp 7375 7378
imp 7379 89
imp 7380 89
imp 7370 7381
imp 7382 89
imp 7383 89
imp 4925 7384
imp 7385 89
imp 7386 89
all 7387
imp 7388 89
imp 4795 7389
imp 7390 4966
imp 7391 89
= 365 2655
imp 7393 89
imp 364 7394
imp 7395 89
imp 7396 89
all 7397
imp 7398 89
imp 689 7399
imp 7400 89
imp 1302 7401
imp 7402 89
imp 7403 3387
imp 4982 7404
imp 7392 7405
imp 7369 7406
imp 7358 7407
imp 7344 7408
imp 7299 7409
all 7410
all 7411
all 7412
all 7413
all 7414
= 3194 5016
imp 7416 89
all 7417
imp 7418 89
+ 5021 1089
= 17 7420
imp 7421 89
all 7422
imp 7423 89
imp 7424 89
imp 7419 7425
imp 7426 89
imp 7427 89
imp 5012 7428
imp 7429 89
imp 7430 89
imp 485 7431
imp 7432 89
imp 7433 89
all 7434
imp 7435 89
imp 7436 89
all 7437
imp 7438 89
imp 5078 2779
* 575 2728
= 7441 0
imp 7442 2779
imp 2808 5095
all 7444
all 7445
imp 7446 2827
imp 7447 89
imp 7448 89
imp 485 7449
imp 7450 89
imp 7451 89
all 7452
imp 7453 89
imp 7454 89
all 7455
imp 7456 89
* 627 2630
= 64 7458
imp 7459 89
imp 7457 7460
imp 7461 89
imp 7462 89
all 7463
imp 7464 89
imp 7442 89
imp 7466 5137
imp 5131 7467
imp 7468 89
imp 7465 7469
imp 7470 89
imp 7471 89
imp 7443 7472
imp 7473 89
imp 7474 89
imp 7440 7475
imp 7476 89
imp 7477 89
all 7478
imp 7479 89
imp 5073 7480
imp 5153 1507
imp 7482 89
imp 7481 7483
imp 7484 89
imp 2869 4585
all 7486
all 7487
imp 7488 2890
imp 7489 89
imp 7490 89
imp 485 7491
imp 7492 89
imp 7493 89
all 7494
imp 7495 89
imp 7496 89
all 7497
imp 7498 89
= 2910 7441
imp 7500 89
imp 2909 7501
imp 7502 89
imp 7503 89
all 7504
imp 7505 89
imp 2905 7506
imp 7507 89
imp 1798 7508
imp 7509 89
imp 4393 1244
imp 5198 4423
imp 7512 89
imp 7513 89
all 7514
imp 7515 89
imp 4429 5137
imp 5131 7517
imp 7518 89
imp 7516 7519
imp 7520 89
imp 7521 89
imp 7511 7522
imp 7523 89
imp 7524 89
imp 5182 7525
imp 7526 89
imp 7527 89
all 7528
imp 7529 89
imp 5073 7530
imp 7531 5223
imp 7532 89
imp 4483 3387
imp 5239 7534
imp 7533 7535
imp 7510 7536
imp 7499 7537
imp 7485 7538
imp 7439 7539
all 7540
all 7541
all 7542
all 7543
all 7544
all 7545
imp 5267 2315
all 7547
all 7548
= 3194 5274
imp 7550 89
all 7551
imp 7552 89
+ 5279 1089
= 17 7554
imp 7555 89
all 7556
imp 7557 89
imp 7558 89
imp 7553 7559
imp 7560 89
imp 7561 89
imp 7549 7562
imp 7563 89
imp 7564 89
imp 485 7565
imp 7566 89
imp 7567 89
all 7568
imp 7569 89
imp 7570 89
all 7571
imp 7572 89
* 575 2630
= 7574 0
imp 7575 2779
* 627 2635
= 64 7577
imp 7578 89
imp 3256 7579
imp 7580 89
imp 7581 89
all 7582
imp 7583 89
imp 7575 89
imp 7585 3275
imp 3268 7586
imp 7587 89
imp 7584 7588
imp 7589 89
imp 7590 89
imp 7576 7591
imp 7592 89
imp 7593 89
imp 3239 7594
imp 7595 89
imp 7596 89
all 7597
imp 7598 89
imp 3233 7599
imp 7600 3293
imp 7601 89
= 2910 7574
imp 7603 89
imp 2909 7604
imp 7605 89
imp 7606 89
all 7607
imp 7608 89
imp 2905 7609
imp 7610 89
imp 1798 7611
imp 7612 89
imp 3337 4664
imp 7614 89
imp 7615 89
all 7616
imp 7617 89
imp 4670 3275
imp 3268 7619
imp 7620 89
imp 7618 7621
imp 7622 89
imp 7623 89
imp 4648 7624
imp 7625 89
imp 7626 89
imp 3321 7627
imp 7628 89
imp 7629 89
all 7630
imp 7631 89
imp 3233 7632
imp 7633 3362
imp 7634 89
imp 4714 3387
imp 3375 7636
imp 7635 7637
imp 7613 7638
imp 3309 7639
imp 7602 7640
imp 7573 7641
all 7642
all 7643
all 7644
all 7645
all 7646
all 7647
all 7648
imp 3189 7649
* 575 2635
= 7651 0
imp 7652 2779
* 627 3698
= 64 7654
imp 7655 89
imp 3256 7656
imp 7657 89
imp 7658 89
all 7659
imp 7660 89
imp 7652 89
imp 7662 3275
imp 3268 7663
imp 7664 89
imp 7661 7665
imp 7666 89
imp 7667 89
imp 7653 7668
imp 7669 89
imp 7670 89
imp 3239 7671
imp 7672 89
imp 7673 89
all 7674
imp 7675 89
imp 3233 7676
imp 7677 3293
imp 7678 89
= 2910 7651
imp 7680 89
imp 2909 7681
imp 7682 89
imp 7683 89
all 7684
imp 7685 89
imp 2905 7686
imp 7687 89
imp 1798 7688
imp 7689 89
imp 3337 4943
imp 7691 89
imp 7692 89
all 7693
imp 7694 89
imp 4949 3275
imp 3268 7696
imp 7697 89
imp 7695 7698
imp 7699 89
imp 7700 89
imp 4927 7701
imp 7702 89
imp 7703 89
imp 3321 7704
imp 7705 89
imp 7706 89
all 7707
imp 7708 89
imp 3233 7709
imp 7710 3362
imp 7711 89
imp 3375 4994
imp 7712 7713
imp 7690 7714
imp 3309 7715
imp 7679 7716
imp 3218 7717
all 7718
all 7719
all 7720
all 7721
all 7722
all 7723
all 7724
imp 3189 7725
all 7726
spec 3404 490 6212
spec 7727 1426 7728
spec 7650 627 7729
mp 3486 7730 6212
spec 7546 575 7731
spec 7415 17 7732
spec 7275 5 7733
spec 7139 1 7734
spec 6988 262 7735
spec 6861 142 7736
spec 6712 127 7737
mp 3464 7738 6212
imp 319 1320
= 64 17
imp 7741 89
imp 6586 7742
imp 7743 89
imp 7744 89
all 7745
imp 7746 89
imp 2471 2702
imp 2695 7748
imp 7749 89
imp 7747 7750
imp 7751 89
imp 7752 89
imp 7740 7753
imp 7754 89
imp 7755 89
imp 6570 7756
imp 7757 89
imp 7758 89
all 7759
imp 7760 89
imp 2619 7761
imp 7762 6611
imp 7763 89
subst 7764 1089 4379 6212 6212
mp 6542 7739 7765
mp 3634 7766 6212
= 330 5
imp 7768 89
imp 328 7769
imp 7770 89
imp 7771 89
all 7772
imp 7773 89
imp 324 7774
imp 7775 89
imp 320 7776
imp 7777 89
subst 7778 1089 4379 6212 6212
mp 6515 7767 7779
mp 3556 7780 6212
mp 3570 7781 6212
mp 3581 7782 6212
refl 1
law 7784
subst 3183 1 127 7783 7785
intro 7786
* 627 1
= 7788 1426
imp 7789 89
all 7790
imp 6545 4840
imp 7792 89
imp 7793 89
imp 485 7794
imp 7795 89
imp 7796 89
all 7797
imp 7798 89
imp 7799 89
all 7800
imp 7801 89
imp 7802 2612
spec 7803 575 6212
mp 3464 7804 6212
= 1426 2789
= 1799 1
= 6270 3270
= 6271 1799
imp 7809 89
imp 3908 7810
imp 7811 89
imp 7812 89
all 7813
imp 7814 89
imp 3904 7815
imp 7816 89
imp 6269 7817
imp 7818 89
= 3910 1799
imp 7820 89
imp 3908 7821
imp 7822 89
imp 7823 89
all 7824
imp 7825 89
imp 3904 7826
imp 7827 89
imp 3900 7828
imp 7829 89
= 4229 2299
imp 7831 89
imp 4227 7832
imp 7833 89
imp 7834 89
all 7835
imp 7836 89
imp 4223 7837
imp 7838 89
imp 4219 7839
imp 7840 89
= 6302 2299
imp 7842 89
imp 4227 7843
imp 7844 89
imp 7845 89
all 7846
imp 7847 89
imp 4223 7848
imp 7849 89
imp 6300 7850
imp 7851 89
= 627 1
imp 7852 7853
imp 7841 7854
imp 3322 319
* 1799 17
+ 7857 1
= 7858 2655
imp 7859 89
imp 4539 7860
imp 7861 89
imp 7862 89
all 7863
imp 7864 89
imp 4535 7865
imp 7866 89
imp 7856 7867
imp 7868 89
imp 3322 206
* 1799 5
+ 7871 1
= 7872 2655
imp 7873 89
imp 4539 7874
imp 7875 89
imp 7876 89
all 7877
imp 7878 89
imp 4535 7879
imp 7880 89
imp 7870 7881
imp 7882 89
imp 7883 119
imp 7869 7884
all 7885
= 330 2728
imp 7887 89
imp 328 7888
imp 7889 89
imp 7890 89
all 7891
imp 7892 89
imp 324 7893
imp 7894 89
imp 320 7895
imp 7896 89
= 343 2728
imp 7898 89
imp 328 7899
imp 7900 89
imp 7901 89
all 7902
imp 7903 89
imp 324 7904
imp 7905 89
imp 342 7906
imp 7907 89
imp 7908 119
imp 7897 7909
all 7910
all 7911
spec 359 1426 6212
spec 7912 627 7913
spec 7886 575 7914
spec 7855 1 7915
mp 7830 7916 6212
+ 7788 0
= 7918 1426
imp 7919 89
imp 3904 7920
imp 7921 89
= 6288 2299
imp 7923 89
imp 4227 7924
imp 7925 89
imp 7926 89
all 7927
imp 7928 89
imp 4223 7929
imp 7930 89
imp 6286 7931
imp 7932 89
imp 7812 7933
imp 7845 7869
all 7935
imp 7396 7897
all 7937
all 7938
spec 373 1426 6212
spec 7939 627 7940
spec 7936 1 7941
spec 7934 0 7942
imp 3834 5111
imp 7944 89
imp 7945 89
imp 485 7946
imp 7947 89
imp 7948 89
all 7949
imp 7950 89
imp 7951 89
all 7952
imp 7953 89
imp 7954 250
imp 701 2651
all 7956
all 7957
imp 7958 719
imp 7959 89
imp 7960 89
imp 485 7961
imp 7962 89
imp 7963 89
all 7964
imp 7965 89
imp 7966 89
all 7967
imp 7968 89
imp 7969 250
all 7970
spec 734 1089 6212
= 246 469
imp 7973 89
all 7974
imp 7975 89
imp 3182 250
imp 7976 7977
imp 123 250
imp 689 7979
all 7980
spec 140 51 6212
spec 7981 469 7982
spec 7978 1089 7983
spec 117 51 6212
mp 7976 7984 7985
mp 2608 6212 6212
intro 7987
intro 7988
mp 2618 6212 7989
intro 7990
dne 7991
mp 2608 7986 7992
mp 4223 7972 7993
spec 7971 1799 7994
spec 7955 627 7995
mp 6569 7996 6212
mp 3904 6212 7997
+ 6270 0
= 7999 1
* 1 627
= 1 6270
* 1 1089
= 3270 8003
spec 66 627 6212
spec 8004 1 8005
refl 7788
law 8007
subst 8002 7788 8001 8006 8008
+ 8001 0
add0 8001
law 8011
+ 1 0
= 7999 8013
refl 7918
law 8015
subst 8014 7788 8001 8006 8016
subst 8000 8010 8001 8012 8017
subst 8000 8001 7788 8009 8018
subst 8000 7788 1426 6212 8019
mp 7919 7998 8020
intro 8021
mp 7922 7943 8022
mp 7819 7917 8023
refl 575
law 8025
subst 3227 575 1 8024 8026
subst 7808 1 575 8027 8008
subst 8002 7788 1426 6212 8008
subst 7807 7788 2789 8028 8029
mp 7806 6212 8030
intro 8031
gen 8032
mp 7791 7805 8033
intro 8034
dne 8035
mp 6504 7787 8036
intro 8037
intro 8038
intro 8039
intro 8040
intro 8041
intro 8042
intro 8043
intro 8044
gen 8045
gen 8046
gen 8047
gen 8048
gen 8049
gen 8050
gen 8051
gen 8052
intro 8053
intro 8054
gen 8055
gen 8056
gen 8057
mp 3654 6503 8058
intro 8059
imp 3491 319
imp 2719 319
imp 3668 662
imp 8063 89
imp 8064 89
imp 485 8065
imp 8066 89
imp 8067 89
all 8068
imp 8069 89
imp 8070 89
all 8071
imp 8072 89
imp 8073 3983
imp 8074 89
imp 8075 89
all 8076
imp 8077 89
imp 3993 3536
imp 2608 8079
imp 8080 89
imp 8078 8081
imp 8082 89
imp 8083 89
imp 8062 8084
imp 8085 89
imp 8086 89
imp 8061 8087
imp 8088 89
imp 8089 89
all 8090
imp 8091 89
imp 3486 8092
imp 3552 206
imp 8094 89
imp 8093 8095
imp 8096 89
imp 8097 89
all 8098
imp 673 4309
imp 8100 89
imp 8101 89
all 8102
imp 8103 89
imp 4319 1262
imp 1256 8105
imp 8106 89
imp 8104 8107
imp 8108 89
imp 8109 89
imp 6286 8110
imp 8111 89
imp 8112 89
imp 1243 8113
imp 8114 89
imp 8115 89
all 8116
imp 8117 89
imp 1238 8118
imp 8119 1280
imp 8120 89
imp 8121 89
all 8122
imp 8123 89
spec 1286 490 6212
spec 8124 575 8125
= 142 5
imp 701 2744
all 8128
all 8129
imp 8130 719
imp 8131 89
imp 8132 89
imp 485 8133
imp 8134 89
imp 8135 89
all 8136
imp 8137 89
imp 8138 89
all 8139
imp 8140 89
imp 8141 89
all 8142
imp 701 3508
all 8144
all 8145
imp 8146 719
imp 8147 89
imp 8148 89
imp 485 8149
imp 8150 89
imp 8151 89
all 8152
imp 8153 89
imp 8154 89
all 8155
imp 8156 89
imp 8157 89
all 8158
imp 8159 89
spec 1291 627 6212
spec 8160 1 8161
= 262 17
imp 3386 89
all 8164
imp 2990 89
all 8166
imp 8167 89
spec 1310 627 6212
spec 8168 1 8169
= 490 127
= 575 1
* 1 142
= 8173 142
imp 3728 3339
imp 8175 89
imp 8176 89
all 8177
imp 8178 89
imp 3345 3743
imp 3737 8180
imp 8181 89
imp 8179 8182
imp 8183 89
imp 8184 89
imp 3323 8185
imp 8186 89
imp 8187 89
imp 3696 8188
imp 8189 89
imp 8190 89
all 8191
imp 8192 89
imp 3690 8193
imp 8194 3761
imp 8195 89
imp 4805 3508
all 8197
all 8198
= 4190 4826
imp 8200 89
all 8201
imp 8202 89
+ 4831 2299
= 17 8204
imp 8205 89
all 8206
imp 8207 89
imp 8208 89
imp 8203 8209
imp 8210 89
imp 8211 89
imp 8199 8212
imp 8213 89
imp 8214 89
imp 485 8215
imp 8216 89
imp 8217 89
all 8218
imp 8219 89
imp 8220 89
all 8221
imp 8222 89
imp 3831 2651
all 8224
all 8225
= 4502 3837
imp 8227 89
all 8228
imp 8229 89
+ 3842 2655
= 17 8231
imp 8232 89
all 8233
imp 8234 89
imp 8235 89
imp 8230 8236
imp 8237 89
imp 8238 89
imp 8226 8239
imp 8240 89
imp 8241 89
imp 485 8242
imp 8243 89
imp 8244 89
all 8245
imp 8246 89
imp 8247 89
all 8248
imp 8249 89
imp 2923 1320
imp 4105 2940
imp 8252 89
imp 8253 89
all 8254
imp 8255 89
imp 2946 3999
imp 3992 8257
imp 8258 89
imp 8256 8259
imp 8260 89
imp 8261 89
imp 8251 8262
imp 8263 89
imp 8264 89
imp 4076 8265
imp 8266 89
imp 8267 89
all 8268
imp 8269 89
imp 3932 8270
imp 8271 4130
imp 8272 89
= 343 1799
imp 8274 89
imp 328 8275
imp 8276 89
imp 8277 89
all 8278
imp 8279 89
imp 324 8280
imp 8281 89
imp 342 8282
imp 8283 89
imp 8284 538
imp 4160 8285
imp 8273 8286
imp 8250 8287
imp 3867 3714
all 8289
all 8290
= 4735 3874
imp 8292 89
all 8293
imp 8294 89
+ 3879 2728
= 17 8296
imp 8297 89
all 8298
imp 8299 89
imp 8300 89
imp 8295 8301
imp 8302 89
imp 8303 89
imp 8291 8304
imp 8305 89
imp 8306 89
imp 485 8307
imp 8308 89
imp 8309 89
all 8310
imp 8311 89
imp 8312 89
all 8313
imp 8314 89
imp 2803 1507
imp 4421 2840
imp 8317 89
imp 8318 89
all 8319
imp 8320 89
imp 2846 4325
imp 4318 8322
imp 8323 89
imp 8321 8324
imp 8325 89
imp 8326 89
imp 8316 8327
imp 8328 89
imp 8329 89
imp 4392 8330
imp 8331 89
imp 8332 89
all 8333
imp 8334 89
imp 4251 8335
imp 8336 4446
imp 8337 89
imp 3665 538
imp 4472 8339
imp 8338 8340
imp 8315 8341
all 8342
imp 4185 3954
all 8344
all 8345
= 5013 4193
imp 8347 89
all 8348
imp 8349 89
+ 4198 2630
= 17 8351
imp 8352 89
all 8353
imp 8354 89
imp 8355 89
imp 8350 8356
imp 8357 89
imp 8358 89
imp 8346 8359
imp 8360 89
imp 8361 89
imp 485 8362
imp 8363 89
imp 8364 89
all 8365
imp 8366 89
imp 8367 89
all 8368
imp 8369 89
imp 4662 4107
imp 8371 89
imp 8372 89
all 8373
imp 8374 89
imp 4113 4614
imp 4608 8376
imp 8377 89
imp 8375 8378
imp 8379 89
imp 8380 89
imp 7370 8381
imp 8382 89
imp 8383 89
imp 4646 8384
imp 8385 89
imp 8386 89
all 8387
imp 8388 89
imp 4563 8389
imp 8390 4687
imp 8391 89
imp 7403 538
imp 4703 8393
imp 8392 8394
imp 8370 8395
all 8396
all 8397
imp 4498 4277
all 8399
all 8400
= 3102 4505
imp 8402 89
all 8403
imp 8404 89
+ 4510 490
= 17 8406
imp 8407 89
all 8408
imp 8409 89
imp 8410 89
imp 8405 8411
imp 8412 89
imp 8413 89
imp 8401 8414
imp 8415 89
imp 8416 89
imp 485 8417
imp 8418 89
imp 8419 89
all 8420
imp 8421 89
imp 8422 89
all 8423
imp 8424 89
imp 4941 1357
imp 8426 89
imp 8427 89
all 8428
imp 8429 89
imp 1363 4866
imp 4860 8431
imp 8432 89
imp 8430 8433
imp 8434 89
imp 8435 89
imp 1798 8436
imp 8437 89
imp 8438 89
imp 4925 8439
imp 8440 89
imp 8441 89
all 8442
imp 8443 89
imp 4795 8444
imp 8445 4966
imp 8446 89
imp 4982 3168
imp 8447 8448
imp 8425 8449
all 8450
all 8451
all 8452
imp 4651 3115
imp 8454 89
imp 8455 89
imp 485 8456
imp 8457 89
imp 8458 89
all 8459
imp 8460 89
imp 8461 89
all 8462
imp 8463 89
imp 5198 1357
imp 8465 89
imp 8466 89
all 8467
imp 8468 89
imp 1363 5137
imp 5131 8470
imp 8471 89
imp 8469 8472
imp 8473 89
imp 8474 89
imp 1798 8475
imp 8476 89
imp 8477 89
imp 5182 8478
imp 8479 89
imp 8480 89
all 8481
imp 8482 89
imp 5073 8483
imp 8484 5223
imp 8485 89
imp 5239 3168
imp 8486 8487
imp 8464 8488
all 8489
all 8490
all 8491
all 8492
imp 3932 8493
spec 3177 1426 6212
spec 8494 1799 8495
mp 3690 8496 6212
spec 8453 1089 8497
spec 8398 17 8498
spec 8343 5 8499
spec 8288 1 8500
mp 8223 8501 6212
mp 8196 8502 6212
mp 3679 8503 6212
mp 3386 8504 6212
subst 3183 1 51 8505 7785
spec 56 127 6212
subst 8174 51 1 8506 8507
imp 3792 4107
imp 8509 89
imp 8510 89
all 8511
imp 8512 89
imp 4113 3743
imp 3737 8514
imp 8515 89
imp 8513 8516
imp 8517 89
imp 8518 89
imp 5339 8519
imp 8520 89
imp 8521 89
imp 3778 8522
imp 8523 89
imp 8524 89
all 8525
imp 8526 89
imp 3690 8527
imp 8528 3814
imp 8529 89
* 1426 2655
= 2790 8531
imp 8532 89
imp 2788 8533
imp 8534 89
imp 8535 89
all 8536
imp 8537 89
imp 2784 8538
imp 8539 89
imp 2780 8540
imp 8541 89
imp 2727 3508
all 8543
all 8544
imp 8545 2766
imp 8546 89
imp 8547 89
imp 485 8548
imp 8549 89
imp 8550 89
all 8551
imp 8552 89
imp 8553 89
all 8554
imp 8555 89
imp 3695 2625
= 8531 0
imp 8558 2625
imp 2634 3714
all 8560
all 8561
imp 8562 2672
imp 8563 89
imp 8564 89
imp 485 8565
imp 8566 89
imp 8567 89
all 8568
imp 8569 89
imp 8570 89
all 8571
imp 8572 89
* 1799 2728
= 64 8574
imp 8575 89
imp 8573 8576
imp 8577 89
imp 8578 89
all 8579
imp 8580 89
imp 8558 89
imp 8582 3743
imp 3737 8583
imp 8584 89
imp 8581 8585
imp 8586 89
imp 8587 89
imp 8559 8588
imp 8589 89
imp 8590 89
imp 8557 8591
imp 8592 89
imp 8593 89
all 8594
imp 8595 89
imp 3690 8596
imp 3759 2719
imp 8598 89
imp 8597 8599
imp 8600 89
imp 3937 3322
= 8574 0
imp 8603 3322
imp 4805 3954
all 8605
all 8606
imp 8607 4840
imp 8608 89
imp 8609 89
imp 485 8610
imp 8611 89
imp 8612 89
all 8613
imp 8614 89
imp 8615 89
all 8616
imp 8617 89
* 2299 2630
= 64 8619
imp 8620 89
imp 8618 8621
imp 8622 89
imp 8623 89
all 8624
imp 8625 89
imp 8603 89
imp 8627 3999
imp 3992 8628
imp 8629 89
imp 8626 8630
imp 8631 89
imp 8632 89
imp 8604 8633
imp 8634 89
imp 8635 89
imp 8602 8636
imp 8637 89
imp 8638 89
all 8639
imp 8640 89
imp 3932 8641
imp 4015 2625
imp 8643 89
imp 8642 8644
imp 8645 89
imp 4261 2651
all 8647
all 8648
imp 8649 4899
imp 8650 89
imp 8651 89
imp 485 8652
imp 8653 89
imp 8654 89
all 8655
imp 8656 89
imp 8657 89
all 8658
imp 8659 89
= 3910 8574
imp 8661 89
imp 3908 8662
imp 8663 89
imp 8664 89
all 8665
imp 8666 89
imp 3904 8667
imp 8668 89
imp 3900 8669
imp 8670 89
= 330 1799
imp 8672 89
imp 328 8673
imp 8674 89
imp 8675 89
all 8676
imp 8677 89
imp 324 8678
imp 8679 89
imp 320 8680
imp 8681 89
imp 4393 2778
imp 3981 4423
imp 8684 89
imp 8685 89
all 8686
imp 8687 89
imp 4429 3999
imp 3992 8689
imp 8690 89
imp 8688 8691
imp 8692 89
imp 8693 89
imp 8683 8694
imp 8695 89
imp 8696 89
imp 3938 8697
imp 8698 89
imp 8699 89
all 8700
imp 8701 89
imp 3932 8702
imp 8703 4017
imp 8704 89
= 6694 2728
imp 8706 89
imp 4063 8707
imp 8708 89
imp 8709 89
all 8710
imp 8711 89
imp 4059 8712
imp 8713 89
imp 6692 8714
imp 8715 89
= 575 59
imp 8716 8717
imp 4054 8718
imp 8705 8719
imp 8682 8720
imp 4160 8721
imp 8273 8722
imp 8671 8723
imp 8660 8724
imp 8646 8725
imp 4256 2923
= 8619 0
imp 8728 2923
imp 3831 4277
all 8730
all 8731
imp 8732 5111
imp 8733 89
imp 8734 89
imp 485 8735
imp 8736 89
imp 8737 89
all 8738
imp 8739 89
imp 8740 89
all 8741
imp 8742 89
* 2655 2635
= 64 8744
imp 8745 89
imp 8743 8746
imp 8747 89
imp 8748 89
all 8749
imp 8750 89
imp 8728 89
imp 8752 4325
imp 4318 8753
imp 8754 89
imp 8751 8755
imp 8756 89
imp 8757 89
imp 8729 8758
imp 8759 89
imp 8760 89
imp 8727 8761
imp 8762 89
imp 8763 89
all 8764
imp 8765 89
imp 4251 8766
imp 4341 3322
imp 8768 89
imp 8767 8769
imp 8770 89
= 4190 2658
imp 8772 89
all 8773
imp 8774 89
+ 2663 2299
= 17 8776
imp 8777 89
all 8778
imp 8779 89
imp 8780 89
imp 8775 8781
imp 8782 89
imp 8783 89
imp 8562 8784
imp 8785 89
imp 8786 89
imp 485 8787
imp 8788 89
imp 8789 89
all 8790
imp 8791 89
imp 8792 89
all 8793
imp 8794 89
= 4229 8619
imp 8796 89
imp 4227 8797
imp 8798 89
imp 8799 89
all 8800
imp 8801 89
imp 4223 8802
imp 8803 89
imp 4219 8804
imp 8805 89
imp 3717 3115
imp 8807 89
imp 8808 89
imp 485 8809
imp 8810 89
imp 8811 89
all 8812
imp 8813 89
imp 8814 89
all 8815
imp 8816 89
= 6768 2299
imp 8818 89
imp 298 8819
imp 8820 89
imp 8821 89
all 8822
imp 8823 89
imp 849 8824
imp 8825 89
imp 1425 8826
imp 8827 89
imp 4647 2719
imp 4307 4664
imp 8830 89
imp 8831 89
all 8832
imp 8833 89
imp 4670 4325
imp 4318 8835
imp 8836 89
imp 8834 8837
imp 8838 89
imp 8839 89
imp 8829 8840
imp 8841 89
imp 8842 89
imp 4257 8843
imp 8844 89
imp 8845 89
all 8846
imp 8847 89
imp 4251 8848
imp 8849 4343
imp 8850 89
imp 3781 6831
imp 8852 89
imp 8853 89
imp 485 8854
imp 8855 89
imp 8856 89
all 8857
imp 8858 89
imp 8859 89
all 8860
imp 8861 89
= 627 70
imp 4714 8863
imp 8862 8864
imp 8851 8865
imp 8828 8866
imp 8817 8867
imp 8338 8868
imp 8806 8869
imp 8795 8870
imp 8771 8871
all 8872
imp 4568 2803
= 8744 0
imp 8875 2803
imp 3867 4585
all 8877
all 8878
imp 8879 5989
imp 8880 89
imp 8881 89
imp 485 8882
imp 8883 89
imp 8884 89
all 8885
imp 8886 89
imp 8887 89
all 8888
imp 8889 89
* 2728 3698
= 64 8891
imp 8892 89
imp 8890 8893
imp 8894 89
imp 8895 89
all 8896
imp 8897 89
imp 8875 89
imp 8899 4614
imp 4608 8900
imp 8901 89
imp 8898 8902
imp 8903 89
imp 8904 89
imp 8876 8905
imp 8906 89
imp 8907 89
imp 8874 8908
imp 8909 89
imp 8910 89
all 8911
imp 8912 89
imp 4563 8913
imp 4630 2923
imp 8915 89
imp 8914 8916
imp 8917 89
= 4502 4826
imp 8919 89
all 8920
imp 8921 89
+ 4831 2655
= 17 8923
imp 8924 89
all 8925
imp 8926 89
imp 8927 89
imp 8922 8928
imp 8929 89
imp 8930 89
imp 8607 8931
imp 8932 89
imp 8933 89
imp 485 8934
imp 8935 89
imp 8936 89
all 8937
imp 8938 89
imp 8939 89
all 8940
imp 8941 89
= 4541 8744
imp 8943 89
imp 4539 8944
imp 8945 89
imp 8946 89
all 8947
imp 8948 89
imp 4535 8949
imp 8950 89
imp 4531 8951
imp 8952 89
imp 4568 2779
imp 2808 4585
all 8955
all 8956
imp 8957 2827
imp 8958 89
imp 8959 89
imp 485 8960
imp 8961 89
imp 8962 89
all 8963
imp 8964 89
imp 8965 89
all 8966
imp 8967 89
imp 8968 4107
imp 8969 89
imp 8970 89
all 8971
imp 8972 89
imp 8973 8378
imp 8974 89
imp 8975 89
imp 5339 8976
imp 8977 89
imp 8978 89
imp 8954 8979
imp 8980 89
imp 8981 89
all 8982
imp 8983 89
imp 4563 8984
imp 4630 1507
imp 8986 89
imp 8985 8987
imp 8988 89
imp 4081 2890
imp 8990 89
imp 8991 89
imp 485 8992
imp 8993 89
imp 8994 89
all 8995
imp 8996 89
imp 8997 89
all 8998
imp 8999 89
imp 4662 4943
imp 9001 89
imp 9002 89
all 9003
imp 9004 89
imp 4949 4614
imp 4608 9006
imp 9007 89
imp 9005 9008
imp 9009 89
imp 9010 89
imp 4927 9011
imp 9012 89
imp 9013 89
imp 4646 9014
imp 9015 89
imp 9016 89
all 9017
imp 9018 89
imp 4563 9019
imp 9020 4687
imp 9021 89
= 1089 788
imp 4993 9023
imp 4703 9024
imp 9022 9025
imp 5429 9026
imp 9000 9027
imp 8989 9028
imp 8953 9029
imp 8942 9030
imp 8918 9031
all 9032
all 9033
imp 4800 4077
= 8891 0
imp 9036 4077
imp 4185 4821
all 9038
all 9039
imp 9040 6018
imp 9041 89
imp 9042 89
imp 485 9043
imp 9044 89
imp 9045 89
all 9046
imp 9047 89
imp 9048 89
all 9049
imp 9050 89
* 2630 3863
= 64 9052
imp 9053 89
imp 9051 9054
imp 9055 89
imp 9056 89
all 9057
imp 9058 89
imp 9036 89
imp 9060 4866
imp 4860 9061
imp 9062 89
imp 9059 9063
imp 9064 89
imp 9065 89
imp 9037 9066
imp 9067 89
imp 9068 89
imp 9035 9069
imp 9070 89
imp 9071 89
all 9072
imp 9073 89
imp 4795 9074
imp 4882 2803
imp 9076 89
imp 9075 9077
imp 9078 89
= 4735 3837
imp 9080 89
all 9081
imp 9082 89
+ 3842 2728
= 17 9084
imp 9085 89
all 9086
imp 9087 89
imp 9088 89
imp 9083 9089
imp 9090 89
imp 9091 89
imp 8732 9092
imp 9093 89
imp 9094 89
imp 485 9095
imp 9096 89
imp 9097 89
all 9098
imp 9099 89
imp 9100 89
all 9101
imp 9102 89
= 4773 8891
imp 9104 89
imp 4772 9105
imp 9106 89
imp 9107 89
all 9108
imp 9109 89
imp 4768 9110
imp 9111 89
imp 4764 9112
imp 9113 89
imp 4800 2778
imp 2727 4821
all 9116
all 9117
imp 9118 3970
imp 9119 89
imp 9120 89
imp 485 9121
imp 9122 89
imp 9123 89
all 9124
imp 9125 89
imp 9126 89
all 9127
imp 9128 89
imp 9129 4423
imp 9130 89
imp 9131 89
all 9132
imp 9133 89
imp 4429 4866
imp 4860 9135
imp 9136 89
imp 9134 9137
imp 9138 89
imp 9139 89
imp 8683 9140
imp 9141 89
imp 9142 89
imp 9115 9143
imp 9144 89
imp 9145 89
all 9146
imp 9147 89
imp 4795 9148
imp 4882 2779
imp 9150 89
imp 9149 9151
imp 9152 89
imp 4397 4043
imp 9154 89
imp 9155 89
imp 485 9156
imp 9157 89
imp 9158 89
all 9159
imp 9160 89
imp 9161 89
all 9162
imp 9163 89
= 7065 2728
imp 9165 89
imp 4063 9166
imp 9167 89
imp 9168 89
all 9169
imp 9170 89
imp 4059 9171
imp 9172 89
imp 1508 9173
imp 9174 89
imp 4941 5200
imp 9176 89
imp 9177 89
all 9178
imp 9179 89
imp 5206 4866
imp 4860 9181
imp 9182 89
imp 9180 9183
imp 9184 89
imp 9185 89
imp 5184 9186
imp 9187 89
imp 9188 89
imp 4925 9189
imp 9190 89
imp 9191 89
all 9192
imp 9193 89
imp 4795 9194
imp 9195 4966
imp 9196 89
= 1426 788
imp 5250 9198
imp 4982 9199
imp 9197 9200
imp 9175 9201
imp 9164 9202
imp 9153 9203
imp 9114 9204
imp 9103 9205
imp 9079 9206
all 9207
all 9208
all 9209
imp 5078 4393
= 9052 0
imp 9212 4393
imp 4498 5095
all 9214
all 9215
imp 9216 6150
imp 9217 89
imp 9218 89
imp 485 9219
imp 9220 89
imp 9221 89
all 9222
imp 9223 89
imp 9224 89
all 9225
imp 9226 89
* 2635 4181
= 64 9228
imp 9229 89
imp 9227 9230
imp 9231 89
imp 9232 89
all 9233
imp 9234 89
imp 9212 89
imp 9236 5137
imp 5131 9237
imp 9238 89
imp 9235 9239
imp 9240 89
imp 9241 89
imp 9213 9242
imp 9243 89
imp 9244 89
imp 9211 9245
imp 9246 89
imp 9247 89
all 9248
imp 9249 89
imp 5073 9250
imp 5153 4077
imp 9252 89
imp 9251 9253
imp 9254 89
= 5013 3874
imp 9256 89
all 9257
imp 9258 89
+ 3879 2630
= 17 9260
imp 9261 89
all 9262
imp 9263 89
imp 9264 89
imp 9259 9265
imp 9266 89
imp 9267 89
imp 8879 9268
imp 9269 89
imp 9270 89
imp 485 9271
imp 9272 89
imp 9273 89
all 9274
imp 9275 89
imp 9276 89
all 9277
imp 9278 89
= 5051 9052
imp 9280 89
imp 5050 9281
imp 9282 89
imp 9283 89
all 9284
imp 9285 89
imp 5046 9286
imp 9287 89
imp 5042 9288
imp 9289 89
imp 5078 2719
imp 4261 5095
all 9292
all 9293
imp 9294 4296
imp 9295 89
imp 9296 89
imp 485 9297
imp 9298 89
imp 9299 89
all 9300
imp 9301 89
imp 9302 89
all 9303
imp 9304 89
imp 9305 4664
imp 9306 89
imp 9307 89
all 9308
imp 9309 89
imp 4670 5137
imp 5131 9311
imp 9312 89
imp 9310 9313
imp 9314 89
imp 9315 89
imp 8829 9316
imp 9317 89
imp 9318 89
imp 9291 9319
imp 9320 89
imp 9321 89
all 9322
imp 9323 89
imp 5073 9324
imp 5153 2778
imp 9326 89
imp 9325 9327
imp 9328 89
imp 8957 7220
imp 9330 89
imp 9331 89
imp 485 9332
imp 9333 89
imp 9334 89
all 9335
imp 9336 89
imp 9337 89
all 9338
imp 9339 89
= 2910 2630
imp 9341 89
imp 2909 9342
imp 9343 89
imp 9344 89
all 9345
imp 9346 89
imp 2905 9347
imp 9348 89
imp 1798 9349
imp 9350 89
imp 5198 5448
imp 9352 89
imp 9353 89
all 9354
imp 9355 89
imp 5454 5137
imp 5131 9357
imp 9358 89
imp 9356 9359
imp 9360 89
imp 9361 89
imp 5432 9362
imp 9363 89
imp 9364 89
imp 5182 9365
imp 9366 89
imp 9367 89
all 9368
imp 9369 89
imp 5073 9370
imp 9371 5223
imp 9372 89
= 1799 788
imp 5498 9374
imp 5239 9375
imp 9373 9376
imp 9351 9377
imp 9340 9378
imp 9329 9379
imp 9290 9380
imp 9279 9381
imp 9255 9382
all 9383
all 9384
all 9385
all 9386
imp 5337 4647
= 9228 0
imp 9389 4647
imp 4730 5355
all 9391
all 9392
= 284 4738
imp 9394 89
all 9395
imp 9396 89
+ 4743 127
= 17 9398
imp 9399 89
all 9400
imp 9401 89
imp 9402 89
imp 9397 9403
imp 9404 89
imp 9405 89
imp 9393 9406
imp 9407 89
imp 9408 89
imp 485 9409
imp 9410 89
imp 9411 89
all 9412
imp 9413 89
imp 9414 89
all 9415
imp 9416 89
* 3698 4494
= 64 9418
imp 9419 89
imp 9417 9420
imp 9421 89
imp 9422 89
all 9423
imp 9424 89
imp 9389 89
imp 9426 5384
imp 5378 9427
imp 9428 89
imp 9425 9429
imp 9430 89
imp 9431 89
imp 9390 9432
imp 9433 89
imp 9434 89
imp 9388 9435
imp 9436 89
imp 9437 89
all 9438
imp 9439 89
imp 5332 9440
imp 5400 4393
imp 9442 89
imp 9441 9443
imp 9444 89
= 5271 4193
imp 9446 89
all 9447
imp 9448 89
+ 4198 2635
= 17 9450
imp 9451 89
all 9452
imp 9453 89
imp 9454 89
imp 9449 9455
imp 9456 89
imp 9457 89
imp 9040 9458
imp 9459 89
imp 9460 89
imp 485 9461
imp 9462 89
imp 9463 89
all 9464
imp 9465 89
imp 9466 89
all 9467
imp 9468 89
= 5310 9228
imp 9470 89
imp 5308 9471
imp 9472 89
imp 9473 89
all 9474
imp 9475 89
imp 5304 9476
imp 9477 89
imp 5300 9478
imp 9479 89
imp 4926 2779
imp 5369 4943
imp 9482 89
imp 9483 89
all 9484
imp 9485 89
imp 4949 5384
imp 5378 9487
imp 9488 89
imp 9486 9489
imp 9490 89
imp 9491 89
imp 9481 9492
imp 9493 89
imp 9494 89
imp 5338 9495
imp 9496 89
imp 9497 89
all 9498
imp 9499 89
imp 5332 9500
imp 9501 5402
imp 9502 89
= 2910 2635
imp 9504 89
imp 2909 9505
imp 9506 89
imp 9507 89
all 9508
imp 9509 89
imp 2905 9510
imp 9511 89
imp 1798 9512
imp 9513 89
imp 5446 5685
imp 9515 89
imp 9516 89
all 9517
imp 9518 89
imp 5691 5384
imp 5378 9520
imp 9521 89
imp 9519 9522
imp 9523 89
imp 9524 89
imp 5669 9525
imp 9526 89
imp 9527 89
imp 5430 9528
imp 9529 89
imp 9530 89
all 9531
imp 9532 89
imp 5332 9533
imp 9534 5471
imp 9535 89
= 2299 788
imp 5735 9537
imp 5487 9538
imp 9536 9539
imp 9514 9540
imp 5418 9541
imp 9503 9542
imp 9480 9543
imp 9469 9544
imp 9445 9545
all 9546
all 9547
all 9548
all 9549
all 9550
imp 5586 4926
= 9418 0
imp 9553 4926
imp 5009 5603
all 9555
all 9556
= 284 5016
imp 9558 89
all 9559
imp 9560 89
+ 5021 127
= 17 9562
imp 9563 89
all 9564
imp 9565 89
imp 9566 89
imp 9561 9567
imp 9568 89
imp 9569 89
imp 9557 9570
imp 9571 89
imp 9572 89
imp 485 9573
imp 9574 89
imp 9575 89
all 9576
imp 9577 89
imp 9578 89
all 9579
imp 9580 89
* 3863 4726
= 64 9582
imp 9583 89
imp 9581 9584
imp 9585 89
imp 9586 89
all 9587
imp 9588 89
imp 9553 89
imp 9590 5632
imp 5626 9591
imp 9592 89
imp 9589 9593
imp 9594 89
imp 9595 89
imp 9554 9596
imp 9597 89
imp 9598 89
imp 9552 9599
imp 9600 89
imp 9601 89
all 9602
imp 9603 89
imp 5581 9604
imp 5648 4647
imp 9606 89
imp 9605 9607
imp 9608 89
= 5520 4505
imp 9610 89
all 9611
imp 9612 89
+ 4510 3698
= 17 9614
imp 9615 89
all 9616
imp 9617 89
imp 9618 89
imp 9613 9619
imp 9620 89
imp 9621 89
imp 9216 9622
imp 9623 89
imp 9624 89
imp 485 9625
imp 9626 89
imp 9627 89
all 9628
imp 9629 89
imp 9630 89
all 9631
imp 9632 89
= 5559 9418
imp 9634 89
imp 5557 9635
imp 9636 89
imp 9637 89
all 9638
imp 9639 89
imp 5553 9640
imp 9641 89
imp 5549 9642
imp 9643 89
imp 5183 2779
imp 5617 5200
imp 9646 89
imp 9647 89
all 9648
imp 9649 89
imp 5206 5632
imp 5626 9651
imp 9652 89
imp 9650 9653
imp 9654 89
imp 9655 89
imp 9645 9656
imp 9657 89
imp 9658 89
imp 5587 9659
imp 9660 89
imp 9661 89
all 9662
imp 9663 89
imp 5581 9664
imp 9665 5650
imp 9666 89
= 2910 3698
imp 9668 89
imp 2909 9669
imp 9670 89
imp 9671 89
all 9672
imp 9673 89
imp 2905 9674
imp 9675 89
imp 1798 9676
imp 9677 89
imp 5683 5911
imp 9679 89
imp 9680 89
all 9681
imp 9682 89
imp 5917 5632
imp 5626 9684
imp 9685 89
imp 9683 9686
imp 9687 89
imp 9688 89
imp 5895 9689
imp 9690 89
imp 9691 89
imp 5667 9692
imp 9693 89
imp 9694 89
all 9695
imp 9696 89
imp 5581 9697
imp 9698 5708
imp 9699 89
imp 5961 2991
imp 5724 9701
imp 9700 9702
imp 9678 9703
imp 5666 9704
imp 9667 9705
imp 9644 9706
imp 9633 9707
imp 9609 9708
all 9709
all 9710
all 9711
all 9712
all 9713
all 9714
imp 5812 5183
= 9582 0
imp 9717 5183
imp 5267 5829
all 9719
all 9720
= 284 5274
imp 9722 89
all 9723
imp 9724 89
+ 5279 127
= 17 9726
imp 9727 89
all 9728
imp 9729 89
imp 9730 89
imp 9725 9731
imp 9732 89
imp 9733 89
imp 9721 9734
imp 9735 89
imp 9736 89
imp 485 9737
imp 9738 89
imp 9739 89
all 9740
imp 9741 89
imp 9742 89
all 9743
imp 9744 89
* 4181 5005
= 64 9746
imp 9747 89
imp 9745 9748
imp 9749 89
imp 9750 89
all 9751
imp 9752 89
imp 9717 89
imp 9754 5858
imp 5852 9755
imp 9756 89
imp 9753 9757
imp 9758 89
imp 9759 89
imp 9718 9760
imp 9761 89
imp 9762 89
imp 9716 9763
imp 9764 89
imp 9765 89
all 9766
imp 9767 89
imp 5807 9768
imp 5874 4926
imp 9770 89
imp 9769 9771
imp 9772 89
= 2749 4738
imp 9774 89
all 9775
imp 9776 89
+ 4743 1426
= 17 9778
imp 9779 89
all 9780
imp 9781 89
imp 9782 89
imp 9777 9783
imp 9784 89
imp 9785 89
imp 9393 9786
imp 9787 89
imp 9788 89
imp 485 9789
imp 9790 89
imp 9791 89
all 9792
imp 9793 89
imp 9794 89
all 9795
imp 9796 89
= 2790 9582
imp 9798 89
imp 2788 9799
imp 9800 89
imp 9801 89
all 9802
imp 9803 89
imp 2784 9804
imp 9805 89
imp 2780 9806
imp 9807 89
imp 5431 2779
imp 5843 5448
imp 9810 89
imp 9811 89
all 9812
imp 9813 89
imp 5454 5858
imp 5852 9815
imp 9816 89
imp 9814 9817
imp 9818 89
imp 9819 89
imp 9809 9820
imp 9821 89
imp 9822 89
imp 5813 9823
imp 9824 89
imp 9825 89
all 9826
imp 9827 89
imp 5807 9828
imp 9829 5876
imp 9830 89
= 2910 3863
imp 9832 89
imp 2909 9833
imp 9834 89
imp 9835 89
all 9836
imp 9837 89
imp 2905 9838
imp 9839 89
imp 1798 9840
imp 9841 89
imp 5909 6082
imp 9843 89
imp 9844 89
all 9845
imp 9846 89
imp 6088 5858
imp 5852 9848
imp 9849 89
imp 9847 9850
imp 9851 89
imp 9852 89
imp 6080 9853
imp 9854 89
imp 9855 89
imp 5893 9856
imp 9857 89
imp 9858 89
all 9859
imp 9860 89
imp 5807 9861
imp 9862 5934
imp 9863 89
imp 6116 2991
imp 5950 9865
imp 9864 9866
imp 9842 9867
imp 5892 9868
imp 9831 9869
imp 9808 9870
imp 9797 9871
imp 9773 9872
all 9873
all 9874
all 9875
all 9876
all 9877
all 9878
all 9879
= 59 4726
imp 9881 89
all 9882
imp 9883 89
= 1 4494
imp 1231 9885
imp 9884 9886
all 9887
imp 9888 89
imp 5852 9889
imp 9890 89
+ 4726 1
= 9892 51
imp 9893 89
all 9894
imp 9895 89
imp 9896 2625
= 9746 0
imp 9898 2625
* 5 6032
s 9900
+ 9901 1
= 9902 496
imp 9903 89
all 9904
imp 9905 89
+ 501 9900
= 142 9907
imp 9908 89
all 9909
imp 9910 89
imp 9911 89
imp 9906 9912
imp 9913 89
imp 420 9914
imp 2634 9915
all 9916
all 9917
imp 9918 2672
imp 9919 89
imp 9920 89
imp 485 9921
imp 9922 89
imp 9923 89
all 9924
imp 9925 89
imp 9926 89
all 9927
imp 9928 89
* 4494 5263
= 64 9930
imp 9931 89
imp 9929 9932
imp 9933 89
imp 9934 89
all 9935
imp 9936 89
= 470 4726
imp 9938 89
all 9939
imp 9940 89
imp 9898 89
* 4726 1
= 9943 5
imp 9944 89
all 9945
imp 9946 89
imp 9947 89
imp 9942 9948
imp 9941 9949
imp 9950 89
imp 9937 9951
imp 9952 89
imp 9953 89
imp 9899 9954
imp 9955 89
imp 9956 89
imp 9897 9957
imp 9958 89
imp 9959 89
all 9960
imp 9961 89
imp 9891 9962
imp 9891 89
imp 9964 2719
imp 9965 89
imp 9963 9966
imp 9967 89
imp 2727 5603
all 9969
all 9970
imp 9971 2766
imp 9972 89
imp 9973 89
imp 485 9974
imp 9975 89
imp 9976 89
all 9977
imp 9978 89
imp 9979 89
all 9980
imp 9981 89
= 2790 9746
imp 9983 89
imp 2788 9984
imp 9985 89
imp 9986 89
all 9987
imp 9988 89
imp 2784 9989
imp 9990 89
imp 2780 9991
imp 9992 89
imp 9896 2779
imp 5668 2779
imp 2808 9915
all 9996
all 9997
imp 9998 2827
imp 9999 89
imp 10000 89
imp 485 10001
imp 10002 89
imp 10003 89
all 10004
imp 10005 89
imp 10006 89
all 10007
imp 10008 89
imp 10009 5685
imp 10010 89
imp 10011 89
all 10012
imp 10013 89
imp 5691 9948
imp 9941 10015
imp 10016 89
imp 10014 10017
imp 10018 89
imp 10019 89
imp 9995 10020
imp 10021 89
imp 10022 89
imp 9994 10023
imp 10024 89
imp 10025 89
all 10026
imp 10027 89
imp 9891 10028
imp 9964 1507
imp 10030 89
imp 10029 10031
imp 10032 89
imp 2869 5603
all 10034
all 10035
imp 10036 2890
imp 10037 89
imp 10038 89
imp 485 10039
imp 10040 89
imp 10041 89
all 10042
imp 10043 89
imp 10044 89
all 10045
imp 10046 89
= 2910 4181
imp 10048 89
imp 2909 10049
imp 10050 89
imp 10051 89
all 10052
imp 10053 89
imp 2905 10054
imp 10055 89
imp 1798 10056
imp 10057 89
imp 9896 1244
= 5005 0
imp 10060 1244
imp 1512 9915
all 10062
all 10063
imp 10064 1532
imp 10065 89
imp 10066 89
imp 485 10067
imp 10068 89
imp 10069 89
all 10070
imp 10071 89
imp 10072 89
all 10073
imp 10074 89
= 64 5263
imp 10076 89
imp 10075 10077
imp 10078 89
imp 10079 89
all 10080
imp 10081 89
imp 10060 89
imp 10083 9948
imp 9941 10084
imp 10085 89
imp 10082 10086
imp 10087 89
imp 10088 89
imp 10061 10089
imp 10090 89
imp 10091 89
imp 10059 10092
imp 10093 89
imp 10094 89
all 10095
imp 10096 89
imp 9891 10097
imp 9964 318
imp 10099 89
imp 10098 10100
imp 10101 89
imp 626 5603
all 10103
all 10104
imp 10105 1401
imp 10106 89
imp 10107 89
imp 485 10108
imp 10109 89
imp 10110 89
all 10111
imp 10112 89
imp 10113 89
all 10114
imp 10115 89
= 365 5005
imp 10117 89
imp 364 10118
imp 10119 89
imp 10120 89
all 10121
imp 10122 89
imp 689 10123
imp 10124 89
imp 1302 10125
imp 10126 89
imp 10127 2991
imp 10116 10128
imp 10102 10129
imp 10058 10130
imp 10047 10131
imp 10033 10132
imp 9993 10133
imp 9982 10134
imp 9968 10135
all 10136
all 10137
all 10138
all 10139
all 10140
all 10141
all 10142
all 10143
= 9930 0
imp 10145 2625
* 4726 5512
= 64 10147
imp 10148 89
imp 2683 10149
imp 10150 89
imp 10151 89
all 10152
imp 10153 89
imp 10145 89
imp 10155 2702
imp 2695 10156
imp 10157 89
imp 10154 10158
imp 10159 89
imp 10160 89
imp 10146 10161
imp 10162 89
imp 10163 89
imp 2626 10164
imp 10165 89
imp 10166 89
all 10167
imp 10168 89
imp 2619 10169
imp 10170 2721
imp 10171 89
= 2790 9930
imp 10173 89
imp 2788 10174
imp 10175 89
imp 10176 89
all 10177
imp 10178 89
imp 2784 10179
imp 10180 89
imp 2780 10181
imp 10182 89
imp 5894 2779
imp 2838 5911
imp 10185 89
imp 10186 89
all 10187
imp 10188 89
imp 5917 2702
imp 2695 10190
imp 10191 89
imp 10189 10192
imp 10193 89
imp 10194 89
imp 10184 10195
imp 10196 89
imp 10197 89
imp 2802 10198
imp 10199 89
imp 10200 89
all 10201
imp 10202 89
imp 2619 10203
imp 10204 2863
imp 10205 89
= 2910 4494
imp 10207 89
imp 2909 10208
imp 10209 89
imp 10210 89
all 10211
imp 10212 89
imp 2905 10213
imp 10214 89
imp 1798 10215
imp 10216 89
= 5263 0
imp 10218 1244
= 64 5512
imp 10220 89
imp 2938 10221
imp 10222 89
imp 10223 89
all 10224
imp 10225 89
imp 10218 89
imp 10227 2702
imp 2695 10228
imp 10229 89
imp 10226 10230
imp 10231 89
imp 10232 89
imp 10219 10233
imp 10234 89
imp 10235 89
imp 2922 10236
imp 10237 89
imp 10238 89
all 10239
imp 10240 89
imp 2619 10241
imp 10242 2963
imp 10243 89
= 365 5263
imp 10245 89
imp 364 10246
imp 10247 89
imp 10248 89
all 10249
imp 10250 89
imp 689 10251
imp 10252 89
imp 1302 10253
imp 10254 89
imp 10255 2991
imp 2979 10256
imp 10244 10257
imp 10217 10258
imp 2901 10259
imp 10206 10260
imp 10183 10261
imp 2777 10262
imp 10172 10263
all 10264
all 10265
all 10266
all 10267
all 10268
all 10269
all 10270
all 10271
all 10272
* 4726 1799
= 10274 0
imp 10275 2625
* 5005 2299
= 64 10277
imp 10278 89
imp 2683 10279
imp 10280 89
imp 10281 89
all 10282
imp 10283 89
imp 10275 89
imp 10285 2702
imp 2695 10286
imp 10287 89
imp 10284 10288
imp 10289 89
imp 10290 89
imp 10276 10291
imp 10292 89
imp 10293 89
imp 2626 10294
imp 10295 89
imp 10296 89
all 10297
imp 10298 89
imp 2619 10299
imp 10300 2721
imp 10301 89
= 2790 10274
imp 10303 89
imp 2788 10304
imp 10305 89
imp 10306 89
all 10307
imp 10308 89
imp 2784 10309
imp 10310 89
imp 2780 10311
imp 10312 89
imp 6079 2779
imp 2838 6082
imp 10315 89
imp 10316 89
all 10317
imp 10318 89
imp 6088 2702
imp 2695 10320
imp 10321 89
imp 10319 10322
imp 10323 89
imp 10324 89
imp 10314 10325
imp 10326 89
imp 10327 89
imp 2802 10328
imp 10329 89
imp 10330 89
all 10331
imp 10332 89
imp 2619 10333
imp 10334 2863
imp 10335 89
= 2910 4726
imp 10337 89
imp 2909 10338
imp 10339 89
imp 10340 89
all 10341
imp 10342 89
imp 2905 10343
imp 10344 89
imp 1798 10345
imp 10346 89
imp 10347 2994
imp 2901 10348
imp 10336 10349
imp 10313 10350
imp 2777 10351
imp 10302 10352
all 10353
all 10354
all 10355
all 10356
all 10357
all 10358
all 10359
all 10360
all 10361
all 10362
spec 3011 1089 6212
spec 10363 2299 10364
spec 10273 1426 10365
spec 10144 627 10366
spec 9880 575 10367
spec 9715 490 10368
spec 9551 17 10369
spec 9387 5 10370
spec 9210 1 10371
spec 9034 262 10372
spec 8873 142 10373
spec 8726 127 10374
mp 8601 10375 6212
mp 8556 10376 6212
mp 8542 10377 6212
mp 8196 10378 6212
mp 3679 10379 6212
mp 3386 10380 6212
mp 8530 10381 6212
mp 3777 10382 6212
mp 5429 10383 6212
subst 8172 674 127 8508 10384
mp 8171 6212 10385
intro 10386
gen 10387
mp 8165 8170 10388
intro 10389
dne 10390
mp 8163 6212 10391
intro 10392
gen 10393
mp 8143 8162 10394
intro 10395
dne 10396
mp 8127 6212 10397
intro 10398
gen 10399
mp 8099 8126 10400
intro 10401
dne 10402
intro 10403
intro 10404
intro 10405
intro 10406
intro 10407
intro 10408
intro 10409
gen 10410
gen 10411
gen 10412
gen 10413
gen 10414
gen 10415
gen 10416
intro 10417
gen 10418
gen 10419
gen 10420
mp 3405 8060 10421
intro 10422
= 17 208
imp 10424 89
all 10425
spec 213 5 6212
= 0 5
= 0 1
imp 10429 89
imp 250 10430
spec 204 0 6212
spec 10431 5 10432
+ 627 1
= 10434 51
imp 10435 89
all 10436
imp 10437 89
imp 10438 1320
imp 3559 4094
imp 10440 89
imp 10441 89
imp 485 10442
imp 10443 89
imp 10444 89
all 10445
imp 10446 89
imp 10447 89
all 10448
imp 10449 89
imp 10450 1545
imp 10451 89
imp 10452 89
all 10453
imp 10454 89
= 7788 5
imp 10456 89
all 10457
imp 10458 89
imp 10459 89
imp 1551 10460
imp 3222 10461
imp 10462 89
imp 10455 10463
imp 10464 89
imp 10465 89
imp 4055 10466
imp 10467 89
imp 10468 89
imp 10439 10469
imp 10470 89
imp 10471 89
all 10472
imp 10473 89
imp 2292 10474
imp 2292 89
imp 10476 1244
imp 10477 89
imp 10475 10478
imp 10479 89
imp 1325 1815
all 10481
all 10482
imp 10483 1344
imp 10484 89
imp 10485 89
imp 485 10486
imp 10487 89
imp 10488 89
all 10489
imp 10490 89
imp 10491 89
all 10492
imp 10493 89
imp 10494 250
imp 10480 10495
imp 3238 318
imp 2779 318
imp 6616 1344
imp 10499 89
imp 10500 89
imp 485 10501
imp 10502 89
imp 10503 89
all 10504
imp 10505 89
imp 10506 89
all 10507
imp 10508 89
= 64 575
imp 10510 89
imp 10509 10511
imp 10512 89
imp 10513 89
all 10514
imp 10515 89
imp 2779 89
imp 10517 3275
imp 3268 10518
imp 10519 89
imp 10516 10520
imp 10521 89
imp 10522 89
imp 10498 10523
imp 10524 89
imp 10525 89
imp 10497 10526
imp 10527 89
imp 10528 89
all 10529
imp 10530 89
imp 3233 10531
imp 3291 319
imp 10533 89
imp 10532 10534
imp 10535 89
imp 701 2315
all 10537
all 10538
imp 10539 719
imp 10540 89
imp 10541 89
imp 485 10542
imp 10543 89
imp 10544 89
all 10545
imp 10546 89
imp 10547 89
all 10548
imp 10549 89
imp 10550 250
imp 10536 10551
all 10552
imp 2778 318
imp 1355 3524
imp 10555 89
imp 10556 89
all 10557
imp 10558 89
imp 3530 1207
imp 1200 10560
imp 10561 89
imp 10559 10562
imp 10563 89
imp 10564 89
imp 10554 10565
imp 10566 89
imp 10567 89
imp 1319 10568
imp 10569 89
imp 10570 89
all 10571
imp 10572 89
imp 1318 10573
imp 10574 1381
imp 10575 89
imp 10576 731
all 10577
all 10578
spec 1387 127 6212
spec 10579 262 10580
spec 10553 17 10581
spec 10496 5 10582
mp 3145 10583 6212
mp 3156 10584 6212
mp 689 10433 10585
refl 5
law 10587
subst 1232 5 0 6212 10588
mp 10428 10586 10589
intro 10590
mp 2471 10427 10591
= 5 51
* 51 208
= 236 10594
= 235 10594
= 17 51
imp 10596 10597
* 127 208
= 10599 236
imp 10600 305
all 10601
spec 244 5 6212
spec 10602 51 10603
spec 10598 1 10604
= 70 55
= 2203 1
* 51 17
= 329 1
* 51 127
= 1 10610
spec 56 17 6212
refl 10608
law 10613
subst 10611 10608 17 10612 10614
imp 2869 1815
all 10616
all 10617
imp 10618 2890
imp 10619 89
imp 10620 89
imp 485 10621
imp 10622 89
imp 10623 89
all 10624
imp 10625 89
imp 10626 89
all 10627
imp 10628 89
= 4136 2876
imp 10630 89
all 10631
imp 10632 89
+ 2881 262
= 17 10634
imp 10635 89
all 10636
imp 10637 89
imp 10638 89
imp 10633 10639
imp 10640 89
imp 10641 89
imp 10618 10642
imp 10643 89
imp 10644 89
imp 485 10645
imp 10646 89
imp 10647 89
all 10648
imp 10649 89
imp 10650 89
all 10651
imp 10652 89
imp 4023 2315
all 10654
all 10655
= 3102 4029
imp 10657 89
all 10658
imp 10659 89
+ 4034 490
= 17 10661
imp 10662 89
all 10663
imp 10664 89
imp 10665 89
imp 10660 10666
imp 10667 89
imp 10668 89
imp 10656 10669
imp 10670 89
imp 10671 89
imp 485 10672
imp 10673 89
imp 10674 89
all 10675
imp 10676 89
imp 10677 89
all 10678
imp 10679 89
imp 10656 4410
imp 10681 89
imp 10682 89
imp 485 10683
imp 10684 89
imp 10685 89
all 10686
imp 10687 89
imp 10688 89
all 10689
imp 10690 89
imp 10691 3387
imp 10680 10692
imp 2808 3437
all 10694
all 10695
imp 10696 6831
imp 10697 89
imp 10698 89
imp 485 10699
imp 10700 89
imp 10701 89
all 10702
imp 10703 89
imp 10704 89
all 10705
imp 10706 89
imp 10696 2827
imp 10708 89
imp 10709 89
imp 485 10710
imp 10711 89
imp 10712 89
all 10713
imp 10714 89
imp 10715 89
all 10716
imp 10717 89
imp 10718 119
imp 10707 10719
all 10720
imp 2968 662
imp 10722 89
imp 10723 89
imp 485 10724
imp 10725 89
imp 10726 89
all 10727
imp 10728 89
imp 10729 89
all 10730
imp 10731 89
imp 10732 119
imp 2979 10733
all 10734
all 10735
spec 1417 490 6212
spec 10736 262 10737
spec 10721 17 10738
spec 10693 142 10739
imp 973 2315
all 10741
all 10742
* 283 5
s 10744
= 3102 10745
imp 10746 89
all 10747
imp 10748 89
* 1 10745
+ 10750 490
= 17 10751
imp 10752 89
all 10753
imp 10754 89
imp 10755 89
imp 10749 10756
imp 10757 89
imp 10758 89
imp 10743 10759
imp 10760 89
imp 10761 89
imp 485 10762
imp 10763 89
imp 10764 89
all 10765
imp 10766 89
imp 10767 89
all 10768
imp 10769 89
imp 10656 4043
imp 10771 89
imp 10772 89
imp 485 10773
imp 10774 89
imp 10775 89
all 10776
imp 10777 89
imp 10778 89
all 10779
imp 10780 89
imp 3238 319
imp 2779 319
imp 10732 10511
imp 10784 89
imp 10785 89
all 10786
imp 10787 89
imp 10788 10520
imp 10789 89
imp 10790 89
imp 10783 10791
imp 10792 89
imp 10793 89
imp 10782 10794
imp 10795 89
imp 10796 89
all 10797
imp 10798 89
imp 3233 10799
imp 3291 206
imp 10801 89
imp 10800 10802
imp 10803 89
imp 10804 2562
imp 10781 10805
imp 8073 1191
imp 10807 89
imp 10808 89
all 10809
imp 10810 89
imp 1201 3536
imp 2608 10812
imp 10813 89
imp 10811 10814
imp 10815 89
imp 10816 89
imp 320 10817
imp 10818 89
imp 10819 89
imp 8061 10820
imp 10821 89
imp 10822 89
all 10823
imp 10824 89
imp 3486 10825
imp 10826 8095
imp 10827 89
imp 10828 2286
imp 10707 10829
all 10830
imp 2624 319
imp 6969 662
imp 10833 89
imp 10834 89
imp 485 10835
imp 10836 89
imp 10837 89
all 10838
imp 10839 89
imp 10840 89
all 10841
imp 10842 89
imp 10843 1191
imp 10844 89
imp 10845 89
all 10846
imp 10847 89
imp 1201 2702
imp 2695 10849
imp 10850 89
imp 10848 10851
imp 10852 89
imp 10853 89
imp 320 10854
imp 10855 89
imp 10856 89
imp 10832 10857
imp 10858 89
imp 10859 89
all 10860
imp 10861 89
imp 2619 10862
imp 2718 206
imp 10864 89
imp 10863 10865
imp 10866 89
imp 10867 1232
imp 2979 10868
all 10869
all 10870
imp 3233 10871
spec 3100 490 6212
spec 10872 262 10873
mp 2292 10874 6212
spec 10831 142 10875
spec 10806 127 10876
mp 10629 10877 6212
mp 10480 10878 6212
subst 10770 127 262 10879 6212
mp 10653 10740 10880
mp 10629 10881 6212
refl 17
law 10883
subst 1312 17 142 10882 10884
subst 4484 17 10608 10615 10885
= 330 262
imp 10887 89
imp 328 10888
imp 10889 89
imp 10890 89
all 10891
imp 10892 89
imp 324 10893
imp 10894 89
imp 320 10895
imp 10896 89
imp 10483 4149
imp 10898 89
imp 10899 89
imp 485 10900
imp 10901 89
imp 10902 89
all 10903
imp 10904 89
imp 10905 89
all 10906
imp 10907 89
imp 3238 1507
imp 6680 4410
imp 10910 89
imp 10911 89
imp 485 10912
imp 10913 89
imp 10914 89
all 10915
imp 10916 89
imp 10917 89
all 10918
imp 10919 89
imp 10920 10511
imp 10921 89
imp 10922 89
all 10923
imp 10924 89
imp 10925 10520
imp 10926 89
imp 10927 89
imp 4370 10928
imp 10929 89
imp 10930 89
imp 10909 10931
imp 10932 89
imp 10933 89
all 10934
imp 10935 89
imp 3233 10936
imp 3291 1320
imp 10938 89
imp 10937 10939
imp 10940 89
imp 2318 3115
imp 10942 89
imp 10943 89
imp 485 10944
imp 10945 89
imp 10946 89
all 10947
imp 10948 89
imp 10949 89
all 10950
imp 10951 89
imp 1244 206
= 300 490
imp 10954 89
imp 298 10955
imp 10956 89
imp 10957 89
all 10958
imp 10959 89
imp 849 10960
imp 10961 89
imp 10953 10962
imp 10963 89
imp 10964 2172
imp 10952 10965
imp 10941 10966
= 261 2876
imp 10968 89
all 10969
imp 10970 89
+ 2881 142
= 17 10972
imp 10973 89
all 10974
imp 10975 89
imp 10976 89
imp 10971 10977
imp 10978 89
imp 10979 89
imp 3559 10980
imp 10981 89
imp 10982 89
imp 485 10983
imp 10984 89
imp 10985 89
all 10986
imp 10987 89
imp 10988 89
all 10989
imp 10990 89
= 365 575
imp 10992 89
imp 364 10993
imp 10994 89
imp 10995 89
all 10996
imp 10997 89
imp 689 10998
imp 10999 89
imp 1302 11000
imp 11001 89
imp 11002 2180
imp 10991 11003
imp 3556 11004
all 11005
imp 2938 3983
imp 11007 89
imp 11008 89
all 11009
imp 11010 89
imp 11011 6661
imp 11012 89
imp 11013 89
imp 4911 11014
imp 11015 89
imp 11016 89
imp 2922 11017
imp 11018 89
imp 11019 89
all 11020
imp 11021 89
imp 2619 11022
imp 11023 2963
imp 11024 89
= 365 627
imp 11026 89
imp 364 11027
imp 11028 89
imp 11029 89
all 11030
imp 11031 89
imp 689 11032
imp 11033 89
imp 1302 11034
imp 11035 89
imp 11036 2558
imp 2979 11037
imp 11025 11038
all 11039
all 11040
imp 2625 1244
imp 1543 4309
imp 11043 89
imp 11044 89
all 11045
imp 11046 89
imp 4319 1556
imp 1468 11048
imp 11049 89
imp 11047 11050
imp 11051 89
imp 11052 89
imp 11042 11053
imp 11054 89
imp 11055 89
imp 1506 11056
imp 11057 89
imp 11058 89
all 11059
imp 11060 89
imp 1505 11061
imp 11062 1574
imp 11063 89
imp 6853 2282
imp 1412 11065
imp 11064 11066
all 11067
all 11068
all 11069
spec 1594 142 6212
spec 11070 490 11071
spec 11041 127 11072
spec 11006 17 11073
spec 10967 5 11074
mp 10480 11075 6212
mp 10908 11076 6212
mp 10897 11077 6212
subst 10609 142 10608 10886 11078
= 1 329
* 5 17
= 788 674
spec 66 17 6212
spec 11082 5 11083
refl 69
law 11085
subst 11080 69 11081 11084 11086
subst 10607 69 10608 11079 11087
subst 10606 17 208 6212 11088
mp 10595 10605 11089
mp 10593 6212 11090
intro 11091
gen 11092
mp 10426 10592 11093
intro 11094
dne 11095
intro 11096
intro 11097
intro 11098
intro 11099
gen 11100
gen 11101
gen 11102
gen 11103
intro 11104
gen 11105
gen 11106
mp 3178 10423 11107
intro 11108
imp 1328 4149
imp 11110 89
imp 11111 89
imp 485 11112
imp 11113 89
imp 11114 89
all 11115
imp 11116 89
imp 11117 89
all 11118
imp 11119 89
imp 1873 1247
imp 11121 89
imp 11122 89
all 11123
imp 11124 89
imp 1257 1883
imp 1840 11126
imp 11127 89
imp 11125 11128
imp 11129 89
imp 11130 89
imp 1245 11131
imp 11132 89
imp 11133 89
imp 1858 11134
imp 11135 89
imp 11136 89
all 11137
imp 11138 89
imp 11139 1312
imp 11120 11140
imp 1515 4461
imp 11142 89
imp 11143 89
imp 485 11144
imp 11145 89
imp 11146 89
all 11147
imp 11148 89
imp 11149 89
all 11150
imp 11151 89
imp 2528 1191
imp 11153 89
imp 11154 89
all 11155
imp 11156 89
imp 1201 2378
imp 2281 11158
imp 11159 89
imp 11157 11160
imp 11161 89
imp 11162 89
imp 320 11163
imp 11164 89
imp 11165 89
imp 2514 11166
imp 11167 89
imp 11168 89
all 11169
imp 11170 89
imp 11171 1499
imp 11152 11172
all 11173
imp 1862 1401
imp 11175 89
imp 11176 89
imp 485 11177
imp 11178 89
imp 11179 89
all 11180
imp 11181 89
imp 11182 89
all 11183
imp 11184 89
imp 10438 319
imp 3623 662
imp 11187 89
imp 11188 89
imp 485 11189
imp 11190 89
imp 11191 89
all 11192
imp 11193 89
imp 11194 89
all 11195
imp 11196 89
imp 11197 1191
imp 11198 89
imp 11199 89
all 11200
imp 11201 89
imp 1201 10460
imp 3222 11203
imp 11204 89
imp 11202 11205
imp 11206 89
imp 11207 89
imp 320 11208
imp 11209 89
imp 11210 89
imp 11186 11211
imp 11212 89
imp 11213 89
all 11214
imp 11215 89
imp 11216 1232
imp 11185 11217
all 11218
all 11219
imp 1468 11220
spec 3083 127 6212
spec 11221 17 11222
mp 1200 6212 6212
intro 11224
intro 11225
mp 1504 6212 11226
intro 11227
dne 11228
mp 1200 11223 11229
spec 11174 5 11230
spec 11141 1 11231
mp 1412 11232 6212
= 1 262
imp 1231 11234
imp 2183 11235
all 11236
imp 11237 89
imp 1468 11238
imp 11239 89
imp 11240 11139
imp 11240 89
imp 11242 206
imp 11243 89
imp 11241 11244
imp 11245 89
imp 11246 11139
imp 11240 11247
imp 673 1357
imp 11249 89
imp 11250 89
all 11251
imp 11252 89
imp 1363 1262
imp 1256 11254
imp 11255 89
imp 11253 11256
imp 11257 89
imp 11258 89
imp 1859 11259
imp 11260 89
imp 11261 89
imp 1243 11262
imp 11263 89
imp 11264 89
all 11265
imp 11266 89
imp 1238 11267
imp 11268 1280
imp 11269 89
imp 11270 11267
imp 1238 11271
all 11272
spec 3088 5 6212
spec 11273 127 11274
spec 11248 1 11275
mp 1505 11276 6212
mp 3094 11277 6212
mp 3077 11233 11278
intro 11279
intro 11280
gen 11281
gen 11282
intro 11283
gen 11284
gen 11285
mp 3101 11109 11286
intro 11287
mp 1277 6212 6212
intro 11289
intro 11290
mp 1281 6212 11291
intro 11292
dne 11293
mp 1238 11294 6212
intro 11295
intro 11296
gen 11297
gen 11298
gen 11299
mp 3089 11288 11300
intro 11301
imp 319 318
= 52 17
imp 11304 89
imp 1355 11305
imp 11306 89
imp 11307 89
all 11308
imp 11309 89
= 1202 51
imp 11311 89
all 11312
imp 11313 89
imp 11314 89
imp 2471 11315
imp 1200 11316
imp 11317 89
imp 11310 11318
imp 11319 89
imp 11320 89
imp 11303 11321
imp 11322 89
imp 11323 89
imp 1319 11324
imp 11325 89
imp 318 1244
imp 1543 1191
imp 11328 89
imp 11329 89
all 11330
imp 11331 89
imp 11332 3066
imp 11333 89
imp 11334 89
imp 11327 11335
imp 11336 89
imp 11337 89
imp 1506 11338
imp 11339 89
imp 2544 1499
all 11341
imp 11340 11342
imp 1507 319
imp 11197 1545
imp 11345 89
imp 11346 89
all 11347
imp 11348 89
imp 11349 10463
imp 11350 89
imp 11351 89
imp 11344 11352
imp 11353 89
imp 11354 89
imp 11186 11355
imp 11356 89
imp 11357 89
all 11358
imp 11359 89
imp 11360 1232
all 11361
imp 11136 11362
all 11363
imp 10732 1357
imp 11365 89
imp 11366 89
all 11367
imp 11368 89
imp 1363 3275
imp 3268 11370
imp 11371 89
imp 11369 11372
imp 11373 89
imp 11374 89
imp 1859 11375
imp 11376 89
imp 11377 89
imp 10782 11378
imp 11379 89
imp 11380 89
all 11381
imp 11382 89
imp 11383 1232
all 11384
imp 11168 11385
all 11386
all 11387
spec 1911 127 6212
spec 11388 5 11389
spec 11364 17 11390
spec 11343 51 11391
imp 206 1244
imp 1543 3031
imp 11394 89
imp 11395 89
all 11396
imp 11397 89
= 1469 51
imp 11399 89
all 11400
imp 11401 89
imp 11402 89
imp 207 11403
imp 1468 11404
imp 11405 89
imp 11398 11406
imp 11407 89
imp 11408 89
imp 11393 11409
imp 11410 89
imp 11411 89
imp 1506 11412
imp 11413 89
imp 1355 11414
imp 1468 11415
imp 701 1442
all 11417
all 11418
imp 11419 719
imp 11420 89
imp 11421 89
imp 485 11422
imp 11423 89
imp 11424 89
all 11425
imp 11426 89
imp 11427 89
all 11428
imp 11429 89
imp 1873 3031
imp 11431 89
imp 11432 89
all 11433
imp 11434 89
= 1841 51
imp 11436 89
all 11437
imp 11438 89
imp 11439 89
imp 207 11440
imp 1840 11441
imp 11442 89
imp 11435 11443
imp 11444 89
imp 11445 89
imp 3029 11446
imp 11447 89
imp 11448 89
imp 1858 11449
imp 11450 89
imp 11430 11451
imp 1840 11452
all 11453
spec 3056 127 6212
spec 11454 17 11455
spec 11416 5 11456
mp 1200 11457 6212
mp 1412 11458 6212
mp 11326 11392 11459
spec 11140 1 11460
mp 3077 11461 6212
intro 11462
intro 11463
gen 11464
gen 11465
intro 11466
gen 11467
gen 11468
mp 3084 11302 11469
intro 11470
= 470 51
imp 11472 89
all 11473
imp 11474 89
spec 196 51 6212
imp 1021 3182
imp 1200 11477
imp 123 3182
imp 1230 11479
all 11480
spec 140 469 6212
spec 11481 17 11482
spec 11478 51 11483
mp 1256 11484 6212
mp 1242 11485 6212
mp 11475 11476 11486
intro 11487
dne 11488
intro 11489
mp 1243 6212 11490
spec 10431 1 10432
imp 673 250
imp 1618 250
all 11494
spec 734 17 6212
spec 7978 17 7983
mp 7976 11497 7985
mp 1256 11498 6212
mp 324 11496 11499
spec 11495 5 11500
spec 11493 1 11501
mp 730 11502 6212
mp 250 11492 11503
subst 3183 1 0 6212 7785
mp 10429 11504 11505
intro 11506
mp 206 11507 6212
intro 11508
dne 11509
intro 11510
mp 3029 6212 11511
imp 53 89
imp 730 11513
imp 11514 89
spec 3034 1 6212
mp 730 6212 6212
spec 53 1 6212
mp 53 11517 11518
intro 11519
mp 11515 11516 11520
intro 11521
mp 3036 6212 11522
= 51 17
= 51 1
imp 11525 89
imp 3182 11526
spec 204 51 6212
spec 11527 17 11528
mp 1256 11529 6212
subst 1312 17 51 6212 10884
mp 11524 11530 11531
intro 11532
spec 3027 17 6212
mp 3040 11534 6212
mp 10597 11533 11535
intro 11536
intro 11537
intro 11538
mp 3043 11523 11539
intro 11540
mp 3046 11512 11541
intro 11542
mp 3049 11491 11543
intro 11544
intro 11545
intro 11546
gen 11547
gen 11548
gen 11549
mp 3057 11471 11550
intro 11551
spec 3025 1 6212
spec 3024 51 11553
mp 2229 11554 6212
spec 97 1 6212
mp 97 11555 11556
intro 11557
gen 11558
mp 3028 11552 11559
intro 11560
imp 811 306
imp 136 11562
spec 229 5 6212
spec 11563 1 11564
imp 207 136
imp 1261 11566
spec 3015 5 6212
spec 11567 1 11568
mp 1599 11569 6212
mp 207 11570 6212
mp 123 11565 11571
spec 3015 1 6212
spec 3014 5 11573
mp 815 11574 6212
mp 2471 11575 6212
mp 219 11572 11576
mp 119 6212 11577
intro 11578
subst 119 0 5 10589 6212
intro 11580
= 48 17
imp 11582 89
all 11583
imp 11584 89
spec 3021 5 6212
subst 901 1 0 6212 6212
mp 11585 11586 11587
mp 319 11581 11588
subst 3183 1 5 11589 7785
mp 119 6212 11590
intro 11591
mp 207 11579 11592
intro 11593
dne 11594
mp 119 6212 11595
intro 11596
subst 306 0 1 11505 6212
intro 11598
spec 3021 1 6212
subst 815 5 0 6212 6212
mp 3020 11600 11601
mp 206 11599 11602
mp 119 6212 11603
intro 11604
mp 2471 11597 11605
intro 11606
dne 11607
intro 11608
intro 11609
gen 11610
gen 11611
mp 3026 11561 11612
intro 11613
spec 49 1 6212
* 0 5
= 1 11616
refl 48
law 11618
subst 11617 48 5 6212 11619
subst 306 48 0 11615 11620
mp 319 6212 11621
intro 11622
gen 11623
mp 3019 6212 11624
intro 11625
dne 11626
intro 11627
gen 11628
mp 3022 11614 11629
intro 11630
= 343 17
imp 11632 89
all 11633
imp 11634 89
= 128 163
imp 11636 89
all 11637
imp 11638 89
= 143 161
imp 11640 89
all 11641
imp 11642 89
= 162 5
imp 11644 89
all 11645
imp 11646 89
imp 11647 1021
imp 11643 11648
= 1419 17
imp 11650 89
all 11651
imp 11652 89
= 1419 5
imp 11654 89
all 11655
imp 11656 89
imp 123 11657
imp 11653 11658
all 11659
spec 140 17 6212
spec 11660 70 11661
spec 11649 5 11662
= 143 299
imp 11664 89
all 11665
imp 11666 89
imp 250 11667
spec 806 17 6212
spec 11668 1 11669
imp 10430 250
imp 112 11671
spec 225 0 6212
spec 11672 1 11673
spec 112 1 6212
mp 112 11674 11675
refl 0
law 11677
subst 206 0 1 6212 11678
mp 206 6212 11679
intro 11680
mp 10430 11676 11681
mp 250 11670 11682
mp 11639 11663 11683
= 163 1
imp 11685 11647
spec 125 70 6212
spec 11686 5 11687
mp 1596 11688 6212
mp 11635 11684 11689
intro 11690
* 17 0
mul0 17
law 11693
= 163 788
refl 70
law 11696
subst 11695 1 0 6212 11697
subst 11685 11692 0 11694 11698
= 1 163
subst 11700 70 5 6212 11697
subst 306 70 0 11699 11701
mp 319 6212 11702
intro 11703
mp 207 11691 11704
mp 132 6212 11705
intro 11706
gen 11707
mp 1598 6212 11708
intro 11709
dne 11710
intro 11711
intro 11712
gen 11713
gen 11714
mp 3016 11631 11715
intro 11716
= 627 208
imp 11718 89
all 11719
spec 213 575 6212
= 0 575
spec 10431 575 10432
imp 3695 3322
imp 7165 3322
imp 4805 3714
all 11726
all 11727
imp 11728 4840
imp 11729 89
imp 11730 89
imp 485 11731
imp 11732 89
imp 11733 89
all 11734
imp 11735 89
imp 11736 89
all 11737
imp 11738 89
imp 11739 7182
imp 11740 89
imp 11741 89
all 11742
imp 11743 89
imp 7188 3743
imp 3737 11745
imp 11746 89
imp 11744 11747
imp 11748 89
imp 11749 89
imp 11725 11750
imp 11751 89
imp 11752 89
imp 11724 11753
imp 11754 89
imp 11755 89
all 11756
imp 11757 89
imp 3690 11758
imp 3759 2625
imp 11760 89
imp 11759 11761
imp 11762 89
imp 4261 3508
all 11764
all 11765
imp 11766 4296
imp 11767 89
imp 11768 89
imp 485 11769
imp 11770 89
imp 11771 89
all 11772
imp 11773 89
imp 11774 89
all 11775
imp 11776 89
imp 11777 250
imp 11763 11778
imp 3937 318
imp 7301 318
imp 1325 3954
all 11782
all 11783
imp 11784 1344
imp 11785 89
imp 11786 89
imp 485 11787
imp 11788 89
imp 11789 89
all 11790
imp 11791 89
imp 11792 89
all 11793
imp 11794 89
imp 11795 7319
imp 11796 89
imp 11797 89
all 11798
imp 11799 89
imp 7325 3999
imp 3992 11801
imp 11802 89
imp 11800 11803
imp 11804 89
imp 11805 89
imp 11781 11806
imp 11807 89
imp 11808 89
imp 11780 11809
imp 11810 89
imp 11811 89
all 11812
imp 11813 89
imp 3932 11814
imp 4015 319
imp 11816 89
imp 11815 11817
imp 11818 89
imp 11819 7970
all 11820
= 7317 0
imp 11822 318
* 2635 2630
= 64 11824
imp 11825 89
imp 1355 11826
imp 11827 89
imp 11828 89
all 11829
imp 11830 89
imp 11822 89
imp 11832 1207
imp 1200 11833
imp 11834 89
imp 11831 11835
imp 11836 89
imp 11837 89
imp 11823 11838
imp 11839 89
imp 11840 89
imp 1319 11841
imp 11842 89
imp 11843 89
all 11844
imp 11845 89
imp 1318 11846
imp 11847 1381
imp 11848 89
imp 11849 731
all 11850
all 11851
spec 1387 4540 6212
spec 11852 1089 11853
spec 11821 627 11854
spec 11779 575 11855
mp 2723 11856 6212
mp 2777 11857 6212
mp 2784 11723 11858
subst 3227 575 0 6212 8026
mp 11722 11859 11860
intro 11861
mp 3530 11721 11862
= 575 299
* 575 208
* 299 208
= 11865 11866
* 627 208
* 262 17
* 11869 208
= 11868 11870
= 627 11869
imp 11871 11872
* 1089 208
= 11874 236
= 1089 5
imp 11875 11876
all 11877
spec 244 575 6212
spec 11878 299 11879
spec 11873 1 11880
* 11869 1
= 7788 11882
= 6242 1
* 299 627
= 3909 1
= 2684 1
* 2393 69
* 2434 329
= 11889 1
* 11869 299
* 490 127
* 11892 11869
= 11893 1
* 627 299
* 1089 11869
= 11896 1
* 142 627
* 5 11898
* 11869 1089
= 1 11900
= 11900 1
* 5 142
* 11903 627
* 2193 1
* 17 1469
= 11905 11906
* 163 1
* 127 59
= 11908 11909
all 11910
spec 86 5 6212
spec 11911 142 11912
spec 11907 627 11913
= 11900 8003
* 1 262
= 1469 11916
spec 66 142 6212
spec 11917 5 11918
refl 11885
law 11920
subst 11915 299 11903 11919 11921
subst 11902 11904 11899 11914 11922
subst 11901 11885 11899 11923 11921
* 627 11903
* 1089 2193
= 11926 1
* 627 142
* 5 11928
* 1089 262
* 17 11930
= 11931 70
spec 8004 142 8005
refl 11929
law 11934
subst 11932 11928 11898 11933 11935
* 628 142
* 17 1089
* 11938 1
* 17 3270
= 11939 11940
spec 11911 627 11912
spec 11941 142 11942
* 627 5
* 11944 142
* 1089 17
* 11946 262
= 11947 11916
spec 8004 5 8005
refl 11945
law 11950
subst 11948 11944 628 11949 11951
= 1 11947
* 11946 1
* 1089 70
= 11954 11955
* 6301 1
* 1426 59
= 11957 11958
all 11959
spec 86 627 6212
spec 11960 5 11961
spec 11956 142 11962
subst 11953 11945 11925 11963 11951
subst 11927 11945 11937 11952 11964
subst 11927 11937 11929 11943 11965
subst 11927 11929 11899 11936 11966
= 11896 3270
refl 11895
law 11969
subst 11968 299 11903 11919 11970
subst 11897 11925 11899 11967 11971
subst 11897 11899 11885 11924 11972
* 1 11869
= 11893 11974
+ 1799 627
= 184 11976
imp 11977 89
all 11978
imp 11979 89
imp 11980 3508
all 11981
all 11982
* 627 262
s 11984
+ 11985 1
+ 1089 490
s 11987
* 11988 5
s 11989
= 11986 11990
imp 11991 89
all 11992
imp 11993 89
* 1 11990
+ 11995 11984
= 17 11996
imp 11997 89
all 11998
imp 11999 89
imp 12000 89
imp 11994 12001
imp 12002 89
imp 12003 89
imp 11983 12004
imp 12005 89
imp 12006 89
imp 485 12007
imp 12008 89
imp 12009 89
all 12010
imp 12011 89
imp 12012 89
all 12013
imp 12014 89
= 3871 11990
imp 12016 89
all 12017
imp 12018 89
+ 11995 1799
= 17 12020
imp 12021 89
all 12022
imp 12023 89
imp 12024 89
imp 12019 12025
imp 12026 89
imp 12027 89
imp 11983 12028
imp 12029 89
imp 12030 89
imp 485 12031
imp 12032 89
imp 12033 89
all 12034
imp 12035 89
imp 12036 89
all 12037
imp 12038 89
+ 2299 1089
= 184 12040
imp 12041 89
all 12042
imp 12043 89
imp 12044 2651
all 12045
all 12046
+ 1426 575
s 12048
* 12049 5
s 12050
= 4190 12051
imp 12052 89
all 12053
imp 12054 89
* 1 12051
+ 12056 2299
= 17 12057
imp 12058 89
all 12059
imp 12060 89
imp 12061 89
imp 12055 12062
imp 12063 89
imp 12064 89
imp 12047 12065
imp 12066 89
imp 12067 89
imp 485 12068
imp 12069 89
imp 12070 89
all 12071
imp 12072 89
imp 12073 89
all 12074
imp 12075 89
= 284 12051
imp 12077 89
all 12078
imp 12079 89
+ 12056 127
= 17 12081
imp 12082 89
all 12083
imp 12084 89
imp 12085 89
imp 12080 12086
imp 12087 89
imp 12088 89
imp 12047 12089
imp 12090 89
imp 12091 89
imp 485 12092
imp 12093 89
imp 12094 89
all 12095
imp 12096 89
imp 12097 89
all 12098
imp 12099 89
imp 12100 6283
imp 12076 12101
+ 2655 1426
= 184 12103
imp 12104 89
all 12105
imp 12106 89
imp 12107 3714
all 12108
all 12109
s 11976
* 12111 5
s 12112
= 261 12113
imp 12114 89
all 12115
imp 12116 89
* 1 12113
+ 12118 142
= 17 12119
imp 12120 89
all 12121
imp 12122 89
imp 12123 89
imp 12117 12124
imp 12125 89
imp 12126 89
imp 12110 12127
imp 12128 89
imp 12129 89
imp 485 12130
imp 12131 89
imp 12132 89
all 12133
imp 12134 89
imp 12135 89
all 12136
imp 12137 89
= 284 12113
imp 12139 89
all 12140
imp 12141 89
+ 12118 127
= 17 12143
imp 12144 89
all 12145
imp 12146 89
imp 12147 89
imp 12142 12148
imp 12149 89
imp 12150 89
imp 12110 12151
imp 12152 89
imp 12153 89
imp 485 12154
imp 12155 89
imp 12156 89
all 12157
imp 12158 89
imp 12159 89
all 12160
imp 12161 89
imp 12162 119
imp 12138 12163
all 12164
+ 490 127
spec 6463 12166 6464
spec 12165 627 12167
spec 12102 11869 12168
imp 973 2651
all 12170
all 12171
= 4190 10745
imp 12173 89
all 12174
imp 12175 89
+ 10750 2299
= 17 12177
imp 12178 89
all 12179
imp 12180 89
imp 12181 89
imp 12176 12182
imp 12183 89
imp 12184 89
imp 12172 12185
imp 12186 89
imp 12187 89
imp 485 12188
imp 12189 89
imp 12190 89
all 12191
imp 12192 89
imp 12193 89
all 12194
imp 12195 89
imp 3695 1320
imp 2803 1320
imp 2869 3714
all 12199
all 12200
imp 12201 4094
imp 12202 89
imp 12203 89
imp 485 12204
imp 12205 89
imp 12206 89
all 12207
imp 12208 89
imp 12209 89
all 12210
imp 12211 89
imp 12212 2840
imp 12213 89
imp 12214 89
all 12215
imp 12216 89
imp 12217 3746
imp 12218 89
imp 12219 89
imp 12198 12220
imp 12221 89
imp 12222 89
imp 12197 12223
imp 12224 89
imp 12225 89
all 12226
imp 12227 89
imp 3690 12228
imp 3759 1244
imp 12230 89
imp 12229 12231
imp 12232 89
imp 3695 2778
imp 4077 2778
imp 2727 3714
all 12236
all 12237
imp 12238 3970
imp 12239 89
imp 12240 89
imp 485 12241
imp 12242 89
imp 12243 89
all 12244
imp 12245 89
imp 12246 89
all 12247
imp 12248 89
imp 12249 4107
imp 12250 89
imp 12251 89
all 12252
imp 12253 89
imp 12254 8516
imp 12255 89
imp 12256 89
imp 12235 12257
imp 12258 89
imp 12259 89
imp 12234 12260
imp 12261 89
imp 12262 89
all 12263
imp 12264 89
imp 3690 12265
imp 3759 2779
imp 12267 89
imp 12266 12268
imp 12269 89
imp 3937 2923
imp 7301 2923
imp 3831 3954
all 12273
all 12274
imp 12275 5111
imp 12276 89
imp 12277 89
imp 485 12278
imp 12279 89
imp 12280 89
all 12281
imp 12282 89
imp 12283 89
all 12284
imp 12285 89
imp 12286 7319
imp 12287 89
imp 12288 89
all 12289
imp 12290 89
imp 12291 11803
imp 12292 89
imp 12293 89
imp 12272 12294
imp 12295 89
imp 12296 89
imp 12271 12297
imp 12298 89
imp 12299 89
all 12300
imp 12301 89
imp 3932 12302
imp 4015 3322
imp 12304 89
imp 12303 12305
imp 12306 89
imp 3937 2719
imp 4393 2719
imp 4261 3954
all 12310
all 12311
imp 12312 4296
imp 12313 89
imp 12314 89
imp 485 12315
imp 12316 89
imp 12317 89
all 12318
imp 12319 89
imp 12320 89
all 12321
imp 12322 89
imp 12323 4423
imp 12324 89
imp 12325 89
all 12326
imp 12327 89
imp 12328 8691
imp 12329 89
imp 12330 89
imp 12309 12331
imp 12332 89
imp 12333 89
imp 12308 12334
imp 12335 89
imp 12336 89
all 12337
imp 12338 89
imp 3932 12339
imp 4015 2778
imp 12341 89
imp 12340 12342
imp 12343 89
imp 3937 319
imp 4077 319
imp 6459 4107
imp 12347 89
imp 12348 89
all 12349
imp 12350 89
imp 12351 4116
imp 12352 89
imp 12353 89
imp 12346 12354
imp 12355 89
imp 12356 89
imp 12345 12357
imp 12358 89
imp 12359 89
all 12360
imp 12361 89
imp 3932 12362
imp 4015 206
imp 12364 89
imp 12363 12365
imp 12366 89
= 1426 2293
imp 12367 12368
imp 12344 12369
imp 12307 12370
imp 4256 2803
imp 11822 2803
imp 3867 4277
all 12374
all 12375
imp 12376 5989
imp 12377 89
imp 12378 89
imp 485 12379
imp 12380 89
imp 12381 89
all 12382
imp 12383 89
imp 12384 89
all 12385
imp 12386 89
imp 12387 11826
imp 12388 89
imp 12389 89
all 12390
imp 12391 89
imp 11832 4325
imp 4318 12393
imp 12394 89
imp 12392 12395
imp 12396 89
imp 12397 89
imp 12373 12398
imp 12399 89
imp 12400 89
imp 12372 12401
imp 12402 89
imp 12403 89
all 12404
imp 12405 89
imp 4251 12406
imp 4341 2923
imp 12408 89
imp 12407 12409
imp 12410 89
imp 4256 318
imp 4647 318
imp 1325 4277
all 12414
all 12415
imp 12416 1344
imp 12417 89
imp 12418 89
imp 485 12419
imp 12420 89
imp 12421 89
all 12422
imp 12423 89
imp 12424 89
all 12425
imp 12426 89
imp 12427 4664
imp 12428 89
imp 12429 89
all 12430
imp 12431 89
imp 12432 8837
imp 12433 89
imp 12434 89
imp 12413 12435
imp 12436 89
imp 12437 89
imp 12412 12438
imp 12439 89
imp 12440 89
all 12441
imp 12442 89
imp 4251 12443
imp 4341 319
imp 12445 89
imp 12444 12446
imp 12447 89
imp 4256 319
imp 4393 319
imp 4971 662
imp 12451 89
imp 12452 89
imp 485 12453
imp 12454 89
imp 12455 89
all 12456
imp 12457 89
imp 12458 89
all 12459
imp 12460 89
imp 12461 4423
imp 12462 89
imp 12463 89
all 12464
imp 12465 89
imp 12466 4432
imp 12467 89
imp 12468 89
imp 12450 12469
imp 12470 89
imp 12471 89
imp 12449 12472
imp 12473 89
imp 12474 89
all 12475
imp 12476 89
imp 4251 12477
imp 4341 206
imp 12479 89
imp 12478 12480
imp 12481 89
= 1799 8
imp 12482 12483
imp 12448 12484
imp 12411 12485
all 12486
= 11824 0
imp 12488 1244
* 3698 2635
= 64 12490
imp 12491 89
imp 4662 12492
imp 12493 89
imp 12494 89
all 12495
imp 12496 89
imp 12488 89
imp 12498 4614
imp 4608 12499
imp 12500 89
imp 12497 12501
imp 12502 89
imp 12503 89
imp 12489 12504
imp 12505 89
imp 12506 89
imp 4646 12507
imp 12508 89
imp 12509 89
all 12510
imp 12511 89
imp 4563 12512
imp 12513 4687
imp 12514 89
imp 4568 318
imp 4926 318
imp 1325 4585
all 12518
all 12519
imp 12520 1344
imp 12521 89
imp 12522 89
imp 485 12523
imp 12524 89
imp 12525 89
all 12526
imp 12527 89
imp 12528 89
all 12529
imp 12530 89
imp 12531 4943
imp 12532 89
imp 12533 89
all 12534
imp 12535 89
imp 12536 9008
imp 12537 89
imp 12538 89
imp 12517 12539
imp 12540 89
imp 12541 89
imp 12516 12542
imp 12543 89
imp 12544 89
all 12545
imp 12546 89
imp 4563 12547
imp 4630 319
imp 12549 89
imp 12548 12550
imp 12551 89
imp 4568 319
imp 4647 319
imp 5228 662
imp 12555 89
imp 12556 89
imp 485 12557
imp 12558 89
imp 12559 89
all 12560
imp 12561 89
imp 12562 89
all 12563
imp 12564 89
imp 12565 4664
imp 12566 89
imp 12567 89
all 12568
imp 12569 89
imp 12570 4673
imp 12571 89
imp 12572 89
imp 12554 12573
imp 12574 89
imp 12575 89
imp 12553 12576
imp 12577 89
imp 12578 89
all 12579
imp 12580 89
imp 4563 12581
imp 4630 206
imp 12583 89
imp 12582 12584
imp 12585 89
imp 12586 2545
imp 12552 12587
imp 12515 12588
all 12589
all 12590
* 3698 142
= 12592 0
imp 12593 1244
* 3863 262
= 64 12595
imp 12596 89
imp 4941 12597
imp 12598 89
imp 12599 89
all 12600
imp 12601 89
imp 12593 89
imp 12603 4866
imp 4860 12604
imp 12605 89
imp 12602 12606
imp 12607 89
imp 12608 89
imp 12594 12609
imp 12610 89
imp 12611 89
imp 4925 12612
imp 12613 89
imp 12614 89
all 12615
imp 12616 89
imp 4795 12617
imp 12618 4966
imp 12619 89
imp 4800 318
imp 5183 318
imp 1325 4821
all 12623
all 12624
imp 12625 1344
imp 12626 89
imp 12627 89
imp 485 12628
imp 12629 89
imp 12630 89
all 12631
imp 12632 89
imp 12633 89
all 12634
imp 12635 89
imp 12636 5200
imp 12637 89
imp 12638 89
all 12639
imp 12640 89
imp 12641 9183
imp 12642 89
imp 12643 89
imp 12622 12644
imp 12645 89
imp 12646 89
imp 12621 12647
imp 12648 89
imp 12649 89
all 12650
imp 12651 89
imp 4795 12652
imp 4882 319
imp 12654 89
imp 12653 12655
imp 12656 89
imp 4800 319
imp 5476 662
imp 12659 89
imp 12660 89
imp 485 12661
imp 12662 89
imp 12663 89
all 12664
imp 12665 89
imp 12666 89
all 12667
imp 12668 89
imp 12669 1357
imp 12670 89
imp 12671 89
all 12672
imp 12673 89
imp 12674 8433
imp 12675 89
imp 12676 89
imp 1859 12677
imp 12678 89
imp 12679 89
imp 12658 12680
imp 12681 89
imp 12682 89
all 12683
imp 12684 89
imp 4795 12685
imp 4882 206
imp 12687 89
imp 12686 12688
imp 12689 89
imp 12690 2545
imp 12657 12691
imp 12620 12692
all 12693
all 12694
all 12695
imp 207 12696
imp 4113 12697
imp 5198 2474
imp 12699 89
imp 12700 89
all 12701
imp 12702 89
imp 2442 5137
imp 5131 12704
imp 12705 89
imp 12703 12706
imp 12707 89
imp 12708 89
imp 2472 12709
imp 12710 89
imp 12711 89
imp 5182 12712
imp 12713 89
imp 12714 89
all 12715
imp 12716 89
imp 5073 12717
imp 12718 5223
imp 12719 89
imp 5078 318
imp 1325 5095
all 12722
all 12723
imp 12724 1344
imp 12725 89
imp 12726 89
imp 485 12727
imp 12728 89
imp 12729 89
all 12730
imp 12731 89
imp 12732 89
all 12733
imp 12734 89
imp 12735 1545
imp 12736 89
imp 12737 89
all 12738
imp 12739 89
imp 1551 5137
imp 5131 12741
imp 12742 89
imp 12740 12743
imp 12744 89
imp 12745 89
imp 2494 12746
imp 12747 89
imp 12748 89
imp 12721 12749
imp 12750 89
imp 12751 89
all 12752
imp 12753 89
imp 5073 12754
imp 5153 319
imp 12756 89
imp 12755 12757
imp 12758 89
imp 5078 319
imp 5713 662
imp 12761 89
imp 12762 89
imp 485 12763
imp 12764 89
imp 12765 89
all 12766
imp 12767 89
imp 12768 89
all 12769
imp 12770 89
imp 12771 1357
imp 12772 89
imp 12773 89
all 12774
imp 12775 89
imp 12776 8472
imp 12777 89
imp 12778 89
imp 1859 12779
imp 12780 89
imp 12781 89
imp 12760 12782
imp 12783 89
imp 12784 89
all 12785
imp 12786 89
imp 5073 12787
imp 5153 206
imp 12789 89
imp 12788 12790
imp 12791 89
imp 12792 2545
imp 12759 12793
imp 12720 12794
all 12795
all 12796
all 12797
imp 207 12798
imp 2471 12799
all 12800
spec 2594 1426 6212
spec 12801 2299 12802
spec 12698 1799 12803
mp 2846 12804 6212
mp 2946 12805 6212
spec 12591 1089 12806
spec 12487 490 12807
spec 12371 127 12808
mp 11763 12809 6212
mp 12270 12810 6212
mp 12233 12811 6212
subst 12196 1089 12166 12812 6212
mp 12039 12169 12813
imp 1325 3508
all 12815
all 12816
imp 12817 4149
imp 12818 89
imp 12819 89
imp 485 12820
imp 12821 89
imp 12822 89
all 12823
imp 12824 89
imp 12825 89
all 12826
imp 12827 89
* 1089 127
s 12829
+ 12830 1
= 12831 12051
imp 12832 89
all 12833
imp 12834 89
+ 12056 12829
= 17 12836
imp 12837 89
all 12838
imp 12839 89
imp 12840 89
imp 12835 12841
imp 12842 89
imp 12843 89
imp 12047 12844
imp 12845 89
imp 12846 89
imp 485 12847
imp 12848 89
imp 12849 89
all 12850
imp 12851 89
imp 12852 89
all 12853
imp 12854 89
imp 2938 12855
imp 701 3714
all 12857
all 12858
imp 12859 719
imp 12860 89
imp 12861 89
imp 485 12862
imp 12863 89
imp 12864 89
all 12865
imp 12866 89
imp 12867 89
all 12868
imp 12869 89
+ 2655 490
= 184 12871
imp 12872 89
all 12873
imp 12874 89
imp 12875 3714
all 12876
all 12877
* 1426 127
s 12879
+ 12880 1
+ 1799 142
s 12882
* 12883 5
s 12884
= 12881 12885
imp 12886 89
all 12887
imp 12888 89
* 1 12885
+ 12890 12879
= 17 12891
imp 12892 89
all 12893
imp 12894 89
imp 12895 89
imp 12889 12896
imp 12897 89
imp 12898 89
imp 12878 12899
imp 12900 89
imp 12901 89
imp 485 12902
imp 12903 89
imp 12904 89
all 12905
imp 12906 89
imp 12907 89
all 12908
imp 12909 89
imp 12870 12910
all 12911
imp 4023 3508
all 12913
all 12914
imp 12915 4043
imp 12916 89
imp 12917 89
imp 485 12918
imp 12919 89
imp 12920 89
all 12921
imp 12922 89
imp 12923 89
all 12924
imp 12925 89
imp 701 3954
all 12927
all 12928
imp 12929 719
imp 12930 89
imp 12931 89
imp 485 12932
imp 12933 89
imp 12934 89
all 12935
imp 12936 89
imp 12937 89
all 12938
imp 12939 89
+ 2728 490
= 184 12941
imp 12942 89
all 12943
imp 12944 89
imp 12945 3954
all 12946
all 12947
+ 2299 142
s 12949
* 12950 5
s 12951
= 1629 12952
imp 12953 89
all 12954
imp 12955 89
* 1 12952
+ 12957 1627
= 17 12958
imp 12959 89
all 12960
imp 12961 89
imp 12962 89
imp 12956 12963
imp 12964 89
imp 12965 89
imp 12948 12966
imp 12967 89
imp 12968 89
imp 485 12969
imp 12970 89
imp 12971 89
all 12972
imp 12973 89
imp 12974 89
all 12975
imp 12976 89
imp 12940 12977
all 12978
all 12979
imp 2838 12980
imp 701 4277
all 12982
all 12983
imp 12984 719
imp 12985 89
imp 12986 89
imp 485 12987
imp 12988 89
imp 12989 89
all 12990
imp 12991 89
imp 12992 89
all 12993
imp 12994 89
imp 1623 4277
all 12996
all 12997
imp 12998 1647
imp 12999 89
imp 13000 89
imp 485 13001
imp 13002 89
imp 13003 89
all 13004
imp 13005 89
imp 13006 89
all 13007
imp 13008 89
imp 12995 13009
all 13010
all 13011
imp 12870 13012
all 13013
spec 1664 1426 6212
spec 13014 490 13015
spec 12981 262 13016
mp 12926 13017 6212
spec 12912 127 13018
spec 12856 17 13019
mp 12828 13020 6212
mp 12015 12814 13021
refl 627
law 13023
subst 3480 627 11869 13022 13024
refl 11891
law 13026
subst 11975 11869 627 13025 13027
subst 11894 11895 11885 11973 13028
* 142 262
* 17 13030
* 5 13031
= 1 11893
* 2193 11903
* 127 490
* 13035 2193
= 13036 1
* 5 13030
* 17 13038
* 262 490
* 17 13040
* 127 13041
= 13042 1
* 11081 13030
* 2203 1
* 17 788
= 13045 13046
spec 11911 17 11912
spec 13047 13030 13048
* 69 13030
* 329 13040
* 1 13040
= 13051 13052
refl 13050
law 13054
subst 13053 69 11081 11084 13055
= 1 13051
* 127 70
= 1698 13058
* 299 1
* 142 59
= 13060 13061
all 13062
spec 86 17 6212
spec 13063 5 13064
spec 13059 13030 13065
subst 13057 13050 13039 13066 13055
subst 13043 13050 13044 13056 13067
subst 13043 13044 13032 13049 13068
* 262 11903
* 17 13070
* 490 2193
* 127 13072
= 13073 788
= 13072 1
* 5 2393
* 17 2434
= 13077 70
* 1 490
= 1841 13079
spec 66 262 6212
spec 13080 142 13081
refl 13076
law 13083
subst 13078 2393 13030 13082 13084
* 739 142
* 17 490
* 13087 1
* 17 1841
= 13088 13089
spec 11911 262 11912
spec 13090 142 13091
* 2012 142
* 490 17
* 13094 262
= 13095 11916
spec 13080 5 13081
refl 13093
law 13098
subst 13096 2012 739 13097 13099
= 1 13095
* 13094 1
* 490 70
= 13102 13103
* 575 5
* 13105 1
* 575 59
= 13106 13107
all 13108
spec 86 262 6212
spec 13109 5 13110
spec 13104 142 13111
subst 13101 13093 13070 13112 13099
subst 13075 13093 13086 13100 13113
subst 13075 13086 13076 13092 13114
subst 13075 13076 13038 13085 13115
refl 13071
law 13117
subst 13074 13070 13038 13116 13118
* 13035 1
* 127 1841
= 13120 13121
spec 13063 262 13064
spec 13122 11903 13123
subst 13037 13071 13039 13119 13124
subst 13037 13039 13032 13069 13125
* 2193 299
* 13035 11869
= 13128 13120
refl 13127
law 13130
subst 13129 299 11903 11919 13131
spec 13080 17 13081
subst 11975 11869 2193 13133 13027
subst 11894 13127 13034 13132 13134
subst 11894 13034 13032 13126 13135
subst 13033 11891 13032 13136 13027
* 13030 11081
* 13040 2203
= 13139 1
* 5 2193
* 142 13141
* 17 13035
* 262 13143
= 13144 1
* 142 2193
* 5 13146
* 262 13035
* 17 13148
= 13149 70
= 13148 1
* 2198 262
* 1124 1
* 127 1469
= 13153 13154
spec 13063 142 13064
spec 13155 262 13156
* 161 262
* 1627 490
= 13159 13079
spec 11917 17 11918
refl 13158
law 13162
subst 13160 161 2198 13161 13163
= 1 13159
* 1627 1
* 262 788
= 13166 13167
* 6693 1
* 490 59
= 13169 13170
all 13171
spec 86 142 6212
spec 13172 17 13173
spec 13168 262 13174
subst 13165 13158 13146 13175 13163
subst 13151 13158 13152 13164 13176
subst 13151 13152 13031 13157 13177
refl 13147
law 13179
subst 13150 13146 13031 13178 13180
* 11903 2193
spec 11907 2193 11913
* 299 2193
* 11869 13035
* 1 13035
= 13185 13186
refl 13184
law 13188
subst 13187 299 11903 11919 13189
= 1 13185
* 262 70
= 11882 13192
spec 13172 5 13173
spec 13193 2193 13194
subst 13191 13184 13142 13195 13189
subst 13145 13184 13182 13190 13196
subst 13145 13182 13147 13183 13197
subst 13145 13147 13032 13181 13198
* 262 11081
* 142 13200
* 490 2203
* 262 13202
= 13203 1469
= 13202 1
* 5 11869
* 17 11892
= 13207 70
refl 13206
law 13209
subst 13208 11869 2193 13133 13210
* 739 17
spec 13090 17 13091
* 2012 17
* 13094 127
= 13215 674
refl 13214
law 13217
subst 13216 2012 739 13097 13218
= 1 13215
spec 13104 17 13111
subst 13220 13214 13200 13221 13218
subst 13205 13214 13212 13219 13222
subst 13205 13212 13206 13213 13223
subst 13205 13206 13141 13211 13224
refl 13201
law 13226
subst 13204 13200 13141 13225 13227
* 13040 1
* 262 1841
= 13229 13230
spec 13172 262 13173
spec 13231 11081 13232
subst 13140 13201 13142 13228 13233
subst 13140 13142 13032 13199 13234
* 13030 69
* 13040 329
= 13237 13229
refl 13236
law 13239
subst 13238 69 11081 11084 13240
* 1 329
= 11889 13242
refl 11888
law 13244
subst 13243 2393 13030 13082 13245
subst 11890 13236 13138 13241 13246
subst 11890 13138 13032 13235 13247
subst 11890 13032 11891 13137 13248
subst 11890 11891 11885 13029 13249
= 2684 13242
= 1 2434
= 4064 2655
imp 13253 89
imp 4063 13254
imp 13255 89
imp 13256 89
all 13257
imp 13258 89
imp 4059 13259
imp 13260 89
imp 4055 13261
imp 13262 89
imp 2811 4358
imp 13264 89
imp 13265 89
imp 485 13266
imp 13267 89
imp 13268 89
all 13269
imp 13270 89
imp 13271 89
all 13272
imp 13273 89
imp 2779 206
+ 13105 1
= 13276 2728
imp 13277 89
imp 4378 13278
imp 13279 89
imp 13280 89
all 13281
imp 13282 89
imp 4374 13283
imp 13284 89
imp 13275 13285
imp 13286 89
= 1841 2655
imp 13287 13288
imp 13274 13289
imp 12344 13290
imp 4256 2625
imp 4647 2625
imp 2634 4277
all 13294
all 13295
imp 13296 2672
imp 13297 89
imp 13298 89
imp 485 13299
imp 13300 89
imp 13301 89
all 13302
imp 13303 89
imp 13304 89
all 13305
imp 13306 89
imp 13307 4664
imp 13308 89
imp 13309 89
all 13310
imp 13311 89
imp 13312 8837
imp 13313 89
imp 13314 89
imp 13293 13315
imp 13316 89
imp 13317 89
imp 13292 13318
imp 13319 89
imp 13320 89
all 13321
imp 13322 89
imp 4251 13323
imp 4341 2719
imp 13325 89
imp 13324 13326
imp 13327 89
= 261 2752
imp 13329 89
all 13330
imp 13331 89
+ 2757 142
= 17 13333
imp 13334 89
all 13335
imp 13336 89
imp 13337 89
imp 13332 13338
imp 13339 89
imp 13340 89
imp 12238 13341
imp 13342 89
imp 13343 89
imp 485 13344
imp 13345 89
imp 13346 89
all 13347
imp 13348 89
imp 13349 89
all 13350
imp 13351 89
imp 4714 4241
imp 13352 13353
imp 13328 13354
all 13355
imp 4993 4553
imp 4703 13357
imp 9022 13358
all 13359
all 13360
imp 1543 5200
imp 13362 89
imp 13363 89
all 13364
imp 13365 89
imp 5206 1556
imp 1468 13367
imp 13368 89
imp 13366 13369
imp 13370 89
imp 13371 89
imp 5184 13372
imp 13373 89
imp 13374 89
imp 1506 13375
imp 13376 89
imp 13377 89
all 13378
imp 13379 89
imp 1505 13380
imp 13381 1574
imp 13382 89
imp 5250 4785
imp 1412 13384
imp 13383 13385
all 13386
all 13387
all 13388
spec 1594 2299 6212
spec 13389 1426 13390
spec 13361 490 13391
spec 13356 262 13392
spec 13291 142 13393
mp 12270 13394 6212
mp 12926 13395 6212
mp 13263 13396 6212
refl 2393
law 13398
subst 13252 2393 2299 13397 13399
= 2684 3994
= 330 2299
imp 13402 89
imp 328 13403
imp 13404 89
imp 13405 89
all 13406
imp 13407 89
imp 324 13408
imp 13409 89
imp 320 13410
imp 13411 89
imp 3937 1507
imp 4077 1507
imp 4023 3954
all 13415
all 13416
imp 13417 4410
imp 13418 89
imp 13419 89
imp 485 13420
imp 13421 89
imp 13422 89
all 13423
imp 13424 89
imp 13425 89
all 13426
imp 13427 89
imp 13428 4107
imp 13429 89
imp 13430 89
all 13431
imp 13432 89
imp 13433 4116
imp 13434 89
imp 13435 89
imp 13414 13436
imp 13437 89
imp 13438 89
imp 13413 13439
imp 13440 89
imp 13441 89
all 13442
imp 13443 89
imp 3932 13444
imp 4015 1320
imp 13446 89
imp 13445 13447
imp 13448 89
imp 2927 3115
imp 13450 89
imp 13451 89
imp 485 13452
imp 13453 89
imp 13454 89
all 13455
imp 13456 89
imp 13457 89
all 13458
imp 13459 89
= 300 2655
imp 13461 89
imp 298 13462
imp 13463 89
imp 13464 89
all 13465
imp 13466 89
imp 849 13467
imp 13468 89
imp 10953 13469
imp 13470 89
= 788 2299
imp 13471 13472
imp 13460 13473
imp 13449 13474
imp 4256 2779
imp 2808 4277
all 13477
all 13478
imp 13479 2827
imp 13480 89
imp 13481 89
imp 485 13482
imp 13483 89
imp 13484 89
all 13485
imp 13486 89
imp 13487 89
all 13488
imp 13489 89
imp 13490 4423
imp 13491 89
imp 13492 89
all 13493
imp 13494 89
imp 13495 4432
imp 13496 89
imp 13497 89
imp 5549 13498
imp 13499 89
imp 13500 89
imp 13476 13501
imp 13502 89
imp 13503 89
all 13504
imp 13505 89
imp 4251 13506
imp 4341 1507
imp 13508 89
imp 13507 13509
imp 13510 89
imp 12201 10980
imp 13512 89
imp 13513 89
imp 485 13514
imp 13515 89
imp 13516 89
all 13517
imp 13518 89
imp 13519 89
all 13520
imp 13521 89
imp 4483 3922
imp 13522 13523
imp 13511 13524
all 13525
imp 4703 13353
imp 4689 13527
all 13528
all 13529
imp 1543 4943
imp 13531 89
imp 13532 89
all 13533
imp 13534 89
imp 4949 1556
imp 1468 13536
imp 13537 89
imp 13535 13538
imp 13539 89
imp 13540 89
imp 4927 13541
imp 13542 89
imp 13543 89
imp 1506 13544
imp 13545 89
imp 13546 89
all 13547
imp 13548 89
imp 1505 13549
imp 13550 1574
imp 13551 89
imp 1412 13357
imp 13552 13553
all 13554
all 13555
all 13556
spec 1594 1799 6212
spec 13557 1426 13558
spec 13530 127 13559
spec 13526 17 13560
spec 13475 5 13561
mp 12233 13562 6212
mp 12828 13563 6212
mp 13412 13564 6212
subst 11080 69 1799 13565 11086
refl 2627
law 13567
subst 13401 1799 69 13566 13568
subst 13251 2299 2393 13400 13569
subst 11887 11888 11885 13250 13570
= 3910 2684
imp 13572 89
imp 3908 13573
imp 13574 89
imp 13575 89
all 13576
imp 13577 89
imp 3904 13578
imp 13579 89
imp 3900 13580
imp 13581 89
imp 11766 4899
imp 13583 89
imp 13584 89
imp 485 13585
imp 13586 89
imp 13587 89
all 13588
imp 13589 89
imp 13590 89
all 13591
imp 13592 89
imp 2654 8784
imp 13594 89
imp 13595 89
imp 485 13596
imp 13597 89
imp 13598 89
all 13599
imp 13600 89
imp 13601 89
all 13602
imp 13603 89
= 6302 5309
imp 13605 89
imp 4227 13606
imp 13607 89
imp 13608 89
all 13609
imp 13610 89
imp 4223 13611
imp 13612 89
imp 6300 13613
imp 13614 89
= 3270 2684
imp 13615 13616
imp 13604 13617
imp 12307 13618
= 261 4826
imp 13620 89
all 13621
imp 13622 89
+ 4831 142
= 17 13624
imp 13625 89
all 13626
imp 13627 89
imp 13628 89
imp 13623 13629
imp 13630 89
imp 13631 89
imp 11728 13632
imp 13633 89
imp 13634 89
imp 485 13635
imp 13636 89
imp 13637 89
all 13638
imp 13639 89
imp 13640 89
all 13641
imp 13642 89
= 365 7317
imp 13644 89
imp 364 13645
imp 13646 89
imp 13647 89
all 13648
imp 13649 89
imp 689 13650
imp 13651 89
imp 1302 13652
imp 13653 89
= 59 5309
imp 13654 13655
imp 13643 13656
imp 12411 13657
all 13658
= 365 11824
imp 13660 89
imp 364 13661
imp 13662 89
imp 13663 89
all 13664
imp 13665 89
imp 689 13666
imp 13667 89
imp 1302 13668
imp 13669 89
= 59 7317
imp 13670 13671
imp 4703 13672
imp 12515 13673
all 13674
all 13675
= 12490 0
imp 13677 1244
* 3863 3698
= 64 13679
imp 13680 89
imp 1543 13681
imp 13682 89
imp 13683 89
all 13684
imp 13685 89
imp 13677 89
imp 13687 1556
imp 1468 13688
imp 13689 89
imp 13686 13690
imp 13691 89
imp 13692 89
imp 13678 13693
imp 13694 89
imp 13695 89
imp 1506 13696
imp 13697 89
imp 13698 89
all 13699
imp 13700 89
imp 1505 13701
imp 13702 1574
imp 13703 89
= 365 12490
imp 13705 89
imp 364 13706
imp 13707 89
imp 13708 89
all 13709
imp 13710 89
imp 689 13711
imp 13712 89
imp 1302 13713
imp 13714 89
= 59 11824
imp 13715 13716
imp 1412 13717
imp 13704 13718
all 13719
all 13720
all 13721
spec 1594 2627 6212
spec 13722 1426 13723
spec 13676 1089 13724
spec 13659 627 13725
spec 13619 575 13726
mp 11763 13727 6212
mp 13593 13728 6212
mp 13582 13729 6212
subst 11886 2627 11885 13571 13730
= 1 3909
* 575 627
spec 8004 575 8005
refl 2789
law 13735
subst 13732 2789 13733 13734 13736
subst 11884 2789 11885 13731 13737
subst 11883 627 208 6212 13738
mp 11867 11881 13739
mp 11864 6212 13740
intro 13741
gen 13742
mp 11720 11863 13743
intro 13744
dne 13745
mp 2991 6212 13746
intro 13747
= 1 299
= 1202 0
= 343 2299
imp 13751 89
imp 328 13752
imp 13753 89
imp 13754 89
all 13755
imp 13756 89
imp 324 13757
imp 13758 89
imp 342 13759
imp 13760 89
imp 13761 206
imp 12828 13762
imp 12233 13763
imp 2923 13764
imp 2927 4461
imp 13766 89
imp 13767 89
imp 485 13768
imp 13769 89
imp 13770 89
all 13771
imp 13772 89
imp 13773 89
all 13774
imp 13775 89
imp 7403 206
imp 13776 13777
imp 13449 13778
imp 2803 13779
all 13780
imp 7091 4423
imp 13782 89
imp 13783 89
all 13784
imp 13785 89
imp 13786 4432
imp 13787 89
imp 13788 89
imp 7511 13789
imp 13790 89
imp 13791 89
imp 7077 13792
imp 13793 89
imp 13794 89
all 13795
imp 13796 89
imp 4251 13797
imp 13798 7113
imp 13799 89
imp 4483 206
imp 7129 13801
imp 13800 13802
imp 4077 13803
all 13804
all 13805
imp 1543 4664
imp 13807 89
imp 13808 89
all 13809
imp 13810 89
imp 4670 1556
imp 1468 13812
imp 13813 89
imp 13811 13814
imp 13815 89
imp 13816 89
imp 4648 13817
imp 13818 89
imp 13819 89
imp 1506 13820
imp 13821 89
imp 13822 89
all 13823
imp 13824 89
imp 1505 13825
imp 13826 1574
imp 13827 89
imp 4714 206
imp 1412 13829
imp 13828 13830
imp 4393 13831
all 13832
all 13833
all 13834
spec 2603 1426 6212
spec 13835 1089 13836
spec 13806 17 13837
spec 13781 5 13838
spec 13765 1 13839
mp 3322 13840 6212
mp 2965 13841 6212
mp 2979 13842 6212
mp 2990 13843 6212
subst 3183 1 0 13844 7785
mul0 127
law 13846
subst 13750 0 1 13845 13847
refl 788
law 13849
subst 13749 788 0 13848 13850
= 6271 2684
imp 13852 89
imp 3908 13853
imp 13854 89
imp 13855 89
all 13856
imp 13857 89
imp 3904 13858
imp 13859 89
imp 6269 13860
imp 13861 89
imp 13862 206
imp 13593 13863
imp 11763 13864
imp 2628 13865
= 261 2658
imp 13867 89
all 13868
imp 13869 89
+ 2663 142
= 17 13871
imp 13872 89
all 13873
imp 13874 89
imp 13875 89
imp 13870 13876
imp 13877 89
imp 13878 89
imp 2654 13879
imp 13880 89
imp 13881 89
imp 485 13882
imp 13883 89
imp 13884 89
all 13885
imp 13886 89
imp 13887 89
all 13888
imp 13889 89
= 365 5309
imp 13891 89
imp 364 13892
imp 13893 89
imp 13894 89
all 13895
imp 13896 89
imp 689 13897
imp 13898 89
imp 1302 13899
imp 13900 89
imp 13901 206
imp 13890 13902
imp 12307 13903
imp 7165 13904
all 13905
imp 11822 1244
imp 7091 11826
imp 13908 89
imp 13909 89
all 13910
imp 13911 89
imp 13912 12395
imp 13913 89
imp 13914 89
imp 13907 13915
imp 13916 89
imp 13917 89
imp 7077 13918
imp 13919 89
imp 13920 89
all 13921
imp 13922 89
imp 4251 13923
imp 13924 7113
imp 13925 89
imp 13654 206
imp 7129 13927
imp 13926 13928
imp 7301 13929
all 13930
all 13931
imp 1543 12492
imp 13933 89
imp 13934 89
all 13935
imp 13936 89
imp 12498 1556
imp 1468 13938
imp 13939 89
imp 13937 13940
imp 13941 89
imp 13942 89
imp 12489 13943
imp 13944 89
imp 13945 89
imp 1506 13946
imp 13947 89
imp 13948 89
all 13949
imp 13950 89
imp 1505 13951
imp 13952 1574
imp 13953 89
imp 13670 206
imp 1412 13955
imp 13954 13956
imp 11822 13957
all 13958
all 13959
all 13960
spec 2603 4540 6212
spec 13961 1089 13962
spec 13932 627 13963
spec 13906 575 13964
spec 13866 490 13965
= 3738 0
refl 1426
law 13968
subst 3684 1426 0 6212 13969
mul0 1799
law 13971
subst 13967 0 1426 13970 13972
mp 6863 13966 13973
mp 2723 13974 6212
mp 2777 13975 6212
mp 2801 13976 6212
subst 8172 0 788 13851 13977
mp 2991 6212 13978
intro 13979
mp 3345 13748 13980
intro 13981
dne 13982
mp 2991 6212 13983
intro 13984
= 6694 2655
imp 13986 89
imp 4063 13987
imp 13988 89
imp 13989 89
all 13990
imp 13991 89
imp 4059 13992
imp 13993 89
imp 6692 13994
imp 13995 89
imp 13996 206
imp 12926 13997
imp 12270 13998
imp 2803 13999
imp 2811 6831
imp 14001 89
imp 14002 89
imp 485 14003
imp 14004 89
imp 14005 89
all 14006
imp 14007 89
imp 14008 89
all 14009
imp 14010 89
imp 14011 13801
imp 12344 14012
imp 4077 14013
all 14014
imp 7091 4664
imp 14016 89
imp 14017 89
all 14018
imp 14019 89
imp 14020 8837
imp 14021 89
imp 14022 89
imp 4648 14023
imp 14024 89
imp 14025 89
imp 7077 14026
imp 14027 89
imp 14028 89
all 14029
imp 14030 89
imp 4251 14031
imp 14032 7113
imp 14033 89
imp 7129 13829
imp 14034 14035
imp 4393 14036
all 14037
all 14038
imp 4993 206
imp 1412 14040
imp 13552 14041
imp 4647 14042
all 14043
all 14044
all 14045
spec 2603 1799 6212
spec 14046 1089 14047
spec 14039 262 14048
spec 14015 142 14049
spec 14000 127 14050
mp 2923 14051 6212
mp 2865 14052 6212
mp 2901 14053 6212
mp 2921 14054 6212
refl 127
law 14056
subst 1499 127 0 14055 14057
subst 1764 0 127 14058 11615
subst 13749 788 0 14059 13850
* 1 1799
= 14061 0
refl 1799
law 14063
subst 3926 1799 0 6212 14064
spec 49 1426 6212
subst 14062 0 1799 14065 14066
mp 6863 13966 14067
mp 2723 14068 6212
mp 2777 14069 6212
mp 2801 14070 6212
subst 8172 0 788 14060 14071
mp 2991 6212 14072
intro 14073
mp 2946 13985 14074
intro 14075
dne 14076
intro 14077
intro 14078
intro 14079
intro 14080
intro 14081
intro 14082
intro 14083
intro 14084
intro 14085
gen 14086
gen 14087
gen 14088
gen 14089
gen 14090
gen 14091
gen 14092
gen 14093
gen 14094
gen 14095
gen 14096
gen 14097
mp 3012 11717 14098
intro 14099
imp 1796 1320
imp 2779 1320
imp 10618 4094
imp 14103 89
imp 14104 89
imp 485 14105
imp 14106 89
imp 14107 89
all 14108
imp 14109 89
imp 14110 89
all 14111
imp 14112 89
imp 14113 10511
imp 14114 89
imp 14115 89
all 14116
imp 14117 89
imp 10517 1883
imp 1840 14119
imp 14120 89
imp 14118 14121
imp 14122 89
imp 14123 89
imp 14102 14124
imp 14125 89
imp 14126 89
imp 14101 14127
imp 14128 89
imp 14129 89
all 14130
imp 14131 89
imp 11240 14132
imp 11242 1244
imp 14134 89
imp 14133 14135
imp 14136 89
imp 1355 250
imp 14137 14138
imp 2368 3524
imp 14140 89
imp 14141 89
all 14142
imp 14143 89
imp 3530 2378
imp 2281 14145
imp 14146 89
imp 14144 14147
imp 14148 89
imp 14149 89
imp 10554 14150
imp 14151 89
imp 14152 89
imp 2354 14153
imp 14154 89
imp 14155 89
all 14156
imp 14157 89
imp 2568 14158
imp 14159 2577
imp 14160 89
imp 11430 250
imp 14161 14162
all 14163
imp 2719 318
imp 1355 3983
imp 14166 89
imp 14167 89
all 14168
imp 14169 89
imp 3993 1207
imp 1200 14171
imp 14172 89
imp 14170 14173
imp 14174 89
imp 14175 89
imp 14165 14176
imp 14177 89
imp 14178 89
imp 1319 14179
imp 14180 89
imp 14181 89
all 14182
imp 14183 89
imp 1318 14184
imp 14185 1381
imp 14186 89
imp 14187 731
all 14188
all 14189
spec 1387 142 6212
spec 14190 127 14191
spec 14164 17 14192
spec 14139 5 14193
mp 1576 14194 6212
mp 1412 14195 6212
mp 689 10433 14196
mp 10428 14197 10589
intro 14198
mp 2471 10427 14199
* 0 208
= 236 14201
= 235 14201
imp 14203 318
spec 10602 0 10603
spec 14204 1 14205
= 70 48
* 0 17
* 0 127
= 1 14209
spec 49 17 6212
refl 14208
law 14212
subst 14210 14208 0 14211 14213
subst 4715 0 14208 14214 6212
= 330 490
imp 14216 89
imp 328 14217
imp 14218 89
imp 14219 89
all 14220
imp 14221 89
imp 324 14222
imp 14223 89
imp 320 14224
imp 14225 89
imp 2297 1507
imp 2778 1507
imp 10691 3524
imp 14229 89
imp 14230 89
all 14231
imp 14232 89
imp 14233 14147
imp 14234 89
imp 14235 89
imp 14228 14236
imp 14237 89
imp 14238 89
imp 14227 14239
imp 14240 89
imp 14241 89
all 14242
imp 14243 89
imp 2568 14244
imp 2570 1320
imp 14246 89
imp 14245 14247
imp 14248 89
= 300 575
imp 14250 89
imp 298 14251
imp 14252 89
imp 14253 89
all 14254
imp 14255 89
imp 849 14256
imp 14257 89
imp 10953 14258
imp 14259 89
= 788 490
imp 14260 14261
imp 3126 14262
imp 14249 14263
imp 10438 2779
imp 2719 2779
imp 10718 3983
imp 14267 89
imp 14268 89
all 14269
imp 14270 89
imp 3993 10460
imp 3222 14272
imp 14273 89
imp 14271 14274
imp 14275 89
imp 14276 89
imp 14266 14277
imp 14278 89
imp 14279 89
imp 14265 14280
imp 14281 89
imp 14282 89
all 14283
imp 14284 89
imp 2292 14285
imp 10476 1507
imp 14287 89
imp 14286 14288
imp 14289 89
imp 10618 10980
imp 14291 89
imp 14292 89
imp 485 14293
imp 14294 89
imp 14295 89
all 14296
imp 14297 89
imp 14298 89
all 14299
imp 14300 89
imp 14301 11037
imp 14290 14302
all 14303
imp 3337 4309
imp 14305 89
imp 14306 89
all 14307
imp 14308 89
imp 4319 3275
imp 3268 14310
imp 14311 89
imp 14309 14312
imp 14313 89
imp 14314 89
imp 11042 14315
imp 14316 89
imp 14317 89
imp 3321 14318
imp 14319 89
imp 14320 89
all 14321
imp 14322 89
imp 3233 14323
imp 14324 3362
imp 14325 89
imp 3375 11065
imp 14326 14327
all 14328
all 14329
imp 1543 3339
imp 14331 89
imp 14332 89
all 14333
imp 14334 89
imp 3345 1556
imp 1468 14336
imp 14337 89
imp 14335 14338
imp 14339 89
imp 14340 89
imp 3323 14341
imp 14342 89
imp 14343 89
imp 1506 14344
imp 14345 89
imp 14346 89
all 14347
imp 14348 89
imp 1505 14349
imp 14350 1574
imp 14351 89
imp 3386 3223
imp 1412 14353
imp 14352 14354
all 14355
all 14356
all 14357
spec 1594 262 6212
spec 14358 142 14359
spec 14330 127 14360
spec 14304 17 14361
spec 14264 5 14362
mp 14137 14363 6212
mp 11120 14364 6212
mp 14226 14365 6212
subst 10609 262 14208 14215 14366
subst 10607 69 14208 14367 11087
subst 14207 17 208 6212 14368
mp 14202 14206 14369
mp 319 6212 14370
intro 14371
gen 14372
mp 10426 14200 14373
intro 14374
dne 14375
intro 14376
intro 14377
intro 14378
intro 14379
gen 14380
gen 14381
gen 14382
gen 14383
gen 14384
mp 2604 14100 14385
intro 14386
= 1 18
= 13 0
mp 2576 6212 6212
intro 14390
intro 14391
mp 2578 6212 14392
intro 14393
dne 14394
mp 2570 14395 6212
subst 1232 5 0 14396 10588
= 2 0
mp 2581 6212 6212
intro 14399
intro 14400
mp 2583 6212 14401
intro 14402
dne 14403
mp 2570 14404 6212
subst 3183 1 0 14405 7785
add0 0
law 14407
subst 14398 0 1 14406 14408
subst 14389 0 5 14397 14409
refl 8
law 14411
subst 14388 8 0 14410 14412
mp 2571 6212 6212
intro 14414
intro 14415
mp 2573 6212 14416
intro 14417
dne 14418
mp 2570 14419 6212
subst 3387 0 8 14413 14420
mp 2545 6212 14421
intro 14422
= 2434 0
imp 14424 1320
= 64 4379
imp 14426 89
imp 10450 14427
imp 14428 89
imp 14429 89
all 14430
imp 14431 89
imp 14424 89
imp 14433 10460
imp 3222 14434
imp 14435 89
imp 14432 14436
imp 14437 89
imp 14438 89
imp 14425 14439
imp 14440 89
imp 14441 89
imp 10439 14442
imp 14443 89
imp 14444 89
all 14445
imp 14446 89
imp 10438 1244
imp 2779 1244
imp 1512 3437
all 14450
all 14451
imp 14452 1532
imp 14453 89
imp 14454 89
imp 485 14455
imp 14456 89
imp 14457 89
all 14458
imp 14459 89
imp 14460 89
all 14461
imp 14462 89
imp 14463 10511
imp 14464 89
imp 14465 89
all 14466
imp 14467 89
imp 10517 10460
imp 3222 14469
imp 14470 89
imp 14468 14471
imp 14472 89
imp 14473 89
imp 14449 14474
imp 14475 89
imp 14476 89
imp 14448 14477
imp 14478 89
imp 14479 89
all 14480
imp 14481 89
= 127 25
imp 11360 14483
imp 14482 14484
imp 14447 14485
= 4379 0
imp 14487 1507
= 64 2789
imp 14489 89
imp 10920 14490
imp 14491 89
imp 14492 89
all 14493
imp 14494 89
imp 14487 89
imp 14496 3275
imp 3268 14497
imp 14498 89
imp 14495 14499
imp 14500 89
imp 14501 89
imp 14488 14502
imp 14503 89
imp 14504 89
imp 10909 14505
imp 14506 89
imp 14507 89
all 14508
imp 14509 89
imp 10509 3524
imp 14511 89
imp 14512 89
all 14513
imp 14514 89
imp 3530 3275
imp 3268 14516
imp 14517 89
imp 14515 14518
imp 14519 89
imp 14520 89
imp 10554 14521
imp 14522 89
imp 14523 89
imp 10497 14524
imp 14525 89
imp 14526 89
all 14527
imp 14528 89
= 142 8
imp 10799 14530
imp 14529 14531
imp 14510 14532
all 14533
imp 3491 318
imp 12817 1344
imp 14536 89
imp 14537 89
imp 485 14538
imp 14539 89
imp 14540 89
all 14541
imp 14542 89
imp 14543 89
all 14544
imp 14545 89
imp 14546 3983
imp 14547 89
imp 14548 89
all 14549
imp 14550 89
imp 14551 8081
imp 14552 89
imp 14553 89
imp 14165 14554
imp 14555 89
imp 14556 89
imp 14535 14557
imp 14558 89
imp 14559 89
all 14560
imp 14561 89
imp 2778 319
imp 8073 3524
imp 14564 89
imp 14565 89
all 14566
imp 14567 89
imp 14568 3539
imp 14569 89
imp 14570 89
imp 14563 14571
imp 14572 89
imp 14573 89
imp 8061 14574
imp 14575 89
imp 14576 89
all 14577
imp 14578 89
imp 14579 2545
imp 14562 14580
imp 6539 14581
all 14582
all 14583
= 4912 0
imp 14585 1244
* 1426 262
= 64 14587
imp 14588 89
imp 2938 14589
imp 14590 89
imp 14591 89
all 14592
imp 14593 89
imp 14585 89
imp 14595 2702
imp 2695 14596
imp 14597 89
imp 14594 14598
imp 14599 89
imp 14600 89
imp 14586 14601
imp 14602 89
imp 14603 89
imp 2922 14604
imp 14605 89
imp 14606 89
all 14607
imp 14608 89
imp 2624 318
imp 2625 318
imp 4135 1344
imp 14612 89
imp 14613 89
imp 485 14614
imp 14615 89
imp 14616 89
all 14617
imp 14618 89
imp 14619 89
all 14620
imp 14621 89
imp 14622 4309
imp 14623 89
imp 14624 89
all 14625
imp 14626 89
imp 4319 2702
imp 2695 14628
imp 14629 89
imp 14627 14630
imp 14631 89
imp 14632 89
imp 14611 14633
imp 14634 89
imp 14635 89
imp 14610 14636
imp 14637 89
imp 14638 89
all 14639
imp 14640 89
imp 10843 1357
imp 14642 89
imp 14643 89
all 14644
imp 14645 89
imp 1363 2702
imp 2695 14647
imp 14648 89
imp 14646 14649
imp 14650 89
imp 14651 89
imp 1859 14652
imp 14653 89
imp 14654 89
imp 10832 14655
imp 14656 89
imp 14657 89
all 14658
imp 14659 89
imp 14660 2545
imp 14641 14661
imp 14609 14662
all 14663
all 14664
all 14665
imp 207 14666
imp 1551 14667
imp 2292 14668
imp 3728 2474
imp 14670 89
imp 14671 89
all 14672
imp 14673 89
imp 2442 3743
imp 3737 14675
imp 14676 89
imp 14674 14677
imp 14678 89
imp 14679 89
imp 2472 14680
imp 14681 89
imp 14682 89
imp 3696 14683
imp 14684 89
imp 14685 89
all 14686
imp 14687 89
imp 3695 318
imp 1325 3714
all 14690
all 14691
imp 14692 1344
imp 14693 89
imp 14694 89
imp 485 14695
imp 14696 89
imp 14697 89
all 14698
imp 14699 89
imp 14700 89
all 14701
imp 14702 89
imp 14703 1545
imp 14704 89
imp 14705 89
all 14706
imp 14707 89
imp 1551 3743
imp 3737 14709
imp 14710 89
imp 14708 14711
imp 14712 89
imp 14713 89
imp 2494 14714
imp 14715 89
imp 14716 89
imp 14689 14717
imp 14718 89
imp 14719 89
all 14720
imp 14721 89
imp 3695 319
imp 7118 662
imp 14724 89
imp 14725 89
imp 485 14726
imp 14727 89
imp 14728 89
all 14729
imp 14730 89
imp 14731 89
all 14732
imp 14733 89
imp 14734 1357
imp 14735 89
imp 14736 89
all 14737
imp 14738 89
imp 1363 3743
imp 3737 14740
imp 14741 89
imp 14739 14742
imp 14743 89
imp 14744 89
imp 1859 14745
imp 14746 89
imp 14747 89
imp 14723 14748
imp 14749 89
imp 14750 89
all 14751
imp 14752 89
imp 14753 2545
imp 14722 14754
imp 14688 14755
all 14756
all 14757
all 14758
imp 207 14759
imp 2471 14760
imp 3233 14761
all 14762
spec 2556 262 6212
spec 14763 142 14764
spec 14669 127 14765
mp 2568 14766 6212
mp 1363 14767 6212
mp 1257 14768 6212
spec 14584 17 14769
spec 14534 5 14770
spec 14486 1 14771
mp 2569 6212 6212
intro 14773
intro 14774
mp 2573 6212 14775
intro 14776
dne 14777
mp 2568 14778 6212
mp 2493 14772 14779
mp 2575 6212 6212
intro 14781
intro 14782
mp 2578 6212 14783
intro 14784
dne 14785
mp 2568 14786 6212
mp 2513 14780 14787
mp 2580 6212 6212
intro 14789
intro 14790
mp 2583 6212 14791
intro 14792
dne 14793
mp 2568 14794 6212
mp 2544 14788 14795
mp 2545 6212 14796
intro 14797
mp 2570 14423 14798
intro 14799
dne 14800
intro 14801
intro 14802
intro 14803
gen 14804
gen 14805
gen 14806
intro 14807
intro 14808
gen 14809
gen 14810
gen 14811
mp 2595 14387 14812
intro 14813
= 127 18
imp 10438 318
imp 1325 3437
all 14817
all 14818
imp 14819 1344
imp 14820 89
imp 14821 89
imp 485 14822
imp 14823 89
imp 14824 89
all 14825
imp 14826 89
imp 14827 89
all 14828
imp 14829 89
imp 14830 1545
imp 14831 89
imp 14832 89
all 14833
imp 14834 89
imp 14835 10463
imp 14836 89
imp 14837 89
imp 2494 14838
imp 14839 89
imp 14840 89
imp 14816 14841
imp 14842 89
imp 14843 89
all 14844
= 142 2390
imp 6516 319
imp 8073 6519
imp 14848 89
imp 14849 89
all 14850
imp 14851 89
imp 14852 6528
imp 14853 89
imp 14854 89
imp 14847 14855
imp 14856 89
imp 14857 89
imp 8061 14858
imp 14859 89
imp 14860 89
all 14861
imp 14862 89
+ 142 127
= 1 14864
imp 14863 14865
imp 10438 2391
imp 14424 2391
imp 2400 3437
all 14869
all 14870
imp 14871 2421
imp 14872 89
imp 14873 89
imp 485 14874
imp 14875 89
imp 14876 89
all 14877
imp 14878 89
imp 14879 89
all 14880
imp 14881 89
= 2433 4379
imp 14883 89
imp 14882 14884
imp 14885 89
imp 14886 89
all 14887
imp 14888 89
= 7788 69
imp 14890 89
all 14891
imp 14892 89
imp 14893 89
imp 14433 14894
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
= 14864 0
imp 3238 14906
imp 14487 14906
+ 1426 1089
= 184 14909
imp 14910 89
all 14911
imp 14912 89
imp 14913 2744
all 14914
all 14915
+ 627 575
s 14917
* 14918 5
s 14919
= 284 14920
imp 14921 89
all 14922
imp 14923 89
* 1 14920
+ 14925 127
= 17 14926
imp 14927 89
all 14928
imp 14929 89
imp 14930 89
imp 14924 14931
imp 14932 89
imp 14933 89
imp 14916 14934
imp 14935 89
imp 14936 89
imp 485 14937
imp 14938 89
imp 14939 89
all 14940
imp 14941 89
imp 14942 89
all 14943
imp 14944 89
imp 14945 14490
imp 14946 89
imp 14947 89
all 14948
imp 14949 89
imp 14950 14499
imp 14951 89
imp 14952 89
imp 14908 14953
imp 14954 89
imp 14955 89
imp 14907 14956
imp 14957 89
imp 6571 319
imp 10843 6588
imp 14960 89
imp 14961 89
all 14962
imp 14963 89
imp 14964 6597
imp 14965 89
imp 14966 89
imp 14959 14967
imp 14968 89
imp 14969 89
imp 10832 14970
imp 14971 89
imp 14972 89
all 14973
imp 14974 89
+ 262 142
= 1 14976
imp 14975 14977
all 14978
imp 14958 14979
imp 6714 319
imp 14734 6731
imp 14982 89
imp 14983 89
all 14984
imp 14985 89
imp 14986 6740
imp 14987 89
imp 14988 89
imp 14981 14989
imp 14990 89
imp 14991 89
imp 14723 14992
imp 14993 89
imp 14994 89
all 14995
imp 14996 89
imp 14997 1232
all 14998
imp 14860 14999
all 15000
imp 6459 1357
imp 15002 89
imp 15003 89
all 15004
imp 15005 89
imp 1363 3999
imp 3992 15007
imp 15008 89
imp 15006 15009
imp 15010 89
imp 15011 89
imp 1859 15012
imp 15013 89
imp 15014 89
imp 12345 15015
imp 15016 89
imp 15017 89
all 15018
imp 15019 89
imp 15020 1232
all 15021
imp 10859 15022
all 15023
all 15024
spec 1911 575 6212
spec 15025 2434 15026
spec 15001 2390 15027
spec 14980 59 15028
= 1457 575
imp 15030 89
imp 14463 15031
imp 15032 89
imp 15033 89
all 15034
imp 15035 89
= 7788 17
imp 15037 89
all 15038
imp 15039 89
imp 15040 89
imp 10517 15041
imp 3222 15042
imp 15043 89
imp 15036 15044
imp 15045 89
imp 15046 89
imp 14449 15047
imp 15048 89
imp 15049 89
imp 14448 15050
imp 15051 89
imp 3238 1320
imp 2778 1320
imp 2872 4094
imp 15055 89
imp 15056 89
imp 485 15057
imp 15058 89
imp 15059 89
all 15060
imp 15061 89
imp 15062 89
all 15063
imp 15064 89
= 674 627
imp 15066 89
imp 15065 15067
imp 15068 89
imp 15069 89
all 15070
imp 15071 89
= 3270 127
imp 15073 89
all 15074
imp 15075 89
imp 15076 89
imp 3530 15077
imp 3268 15078
imp 15079 89
imp 15072 15080
imp 15081 89
imp 15082 89
imp 15054 15083
imp 15084 89
imp 15085 89
imp 15053 15086
imp 15087 89
imp 3337 10511
imp 15089 89
imp 15090 89
all 15091
imp 15092 89
imp 15093 10520
imp 15094 89
imp 15095 89
imp 14449 15096
imp 15097 89
imp 15098 89
imp 3321 15099
imp 15100 89
* 1 163
= 15102 2789
imp 15103 89
imp 14945 15104
imp 15105 89
imp 15106 89
all 15107
imp 15108 89
= 3270 163
imp 15110 89
all 15111
imp 15112 89
imp 15113 89
imp 14496 15114
imp 3268 15115
imp 15116 89
imp 15109 15117
imp 15118 89
imp 15119 89
imp 14908 15120
imp 15121 89
imp 15122 89
imp 14907 15123
imp 15124 89
imp 15101 15125
imp 15088 15126
imp 10517 15127
imp 3530 15128
imp 3486 15129
imp 3491 1507
imp 2719 1507
imp 12915 4410
imp 15133 89
imp 15134 89
imp 485 15135
imp 15136 89
imp 15137 89
all 15138
imp 15139 89
imp 15140 89
all 15141
imp 15142 89
= 1457 1089
imp 15144 89
imp 15143 15145
imp 15146 89
imp 15147 89
all 15148
imp 15149 89
= 3531 17
imp 15151 89
all 15152
imp 15153 89
imp 15154 89
imp 3993 15155
imp 2608 15156
imp 15157 89
imp 15150 15158
imp 15159 89
imp 15160 89
imp 15132 15161
imp 15162 89
imp 15163 89
imp 15131 15164
imp 15165 89
imp 3491 1320
imp 3766 4094
imp 15168 89
imp 15169 89
imp 485 15170
imp 15171 89
imp 15172 89
all 15173
imp 15174 89
imp 15175 89
all 15176
imp 15177 89
imp 15178 3524
imp 15179 89
imp 15180 89
all 15181
imp 15182 89
imp 15183 3539
imp 15184 89
imp 15185 89
imp 15054 15186
imp 15187 89
imp 15188 89
imp 15167 15189
imp 15190 89
= 14976 0
imp 3491 15192
imp 6516 15192
+ 1799 1426
= 184 15195
imp 15196 89
all 15197
imp 15198 89
imp 15199 3508
all 15200
all 15201
s 2396
* 15203 5
s 15204
= 284 15205
imp 15206 89
all 15207
imp 15208 89
* 1 15205
+ 15210 127
= 17 15211
imp 15212 89
all 15213
imp 15214 89
imp 15215 89
imp 15209 15216
imp 15217 89
imp 15218 89
imp 15202 15219
imp 15220 89
imp 15221 89
imp 485 15222
imp 15223 89
imp 15224 89
all 15225
imp 15226 89
imp 15227 89
all 15228
imp 15229 89
= 2433 3909
imp 15231 89
imp 15230 15232
imp 15233 89
imp 15234 89
all 15235
imp 15236 89
= 3531 69
imp 15238 89
all 15239
imp 15240 89
imp 15241 89
imp 6525 15242
imp 2608 15243
imp 15244 89
imp 15237 15245
imp 15246 89
imp 15247 89
imp 15194 15248
imp 15249 89
imp 15250 89
imp 15193 15251
imp 15252 89
imp 15191 15253
imp 15166 15254
imp 3530 15255
imp 3993 15256
imp 2619 15257
all 15258
imp 2625 2779
= 1457 1426
imp 15261 89
imp 2838 15262
imp 15263 89
imp 15264 89
all 15265
imp 15266 89
= 2697 17
imp 15268 89
all 15269
imp 15270 89
imp 15271 89
imp 4319 15272
imp 2695 15273
imp 15274 89
imp 15267 15275
imp 15276 89
imp 15277 89
imp 15260 15278
imp 15279 89
imp 15280 89
imp 2802 15281
imp 15282 89
imp 14622 3983
imp 15284 89
imp 15285 89
all 15286
imp 15287 89
imp 15288 6661
imp 15289 89
imp 15290 89
imp 14165 15291
imp 15292 89
imp 15293 89
imp 14610 15294
imp 15295 89
+ 490 17
= 15297 0
imp 2624 15298
imp 6571 15298
+ 2299 627
= 184 15301
imp 15302 89
all 15303
imp 15304 89
imp 15305 2651
all 15306
all 15307
+ 1426 490
s 15309
* 15310 5
s 15311
= 284 15312
imp 15313 89
all 15314
imp 15315 89
* 1 15312
+ 15317 127
= 17 15318
imp 15319 89
all 15320
imp 15321 89
imp 15322 89
imp 15316 15323
imp 15324 89
imp 15325 89
imp 15308 15326
imp 15327 89
imp 15328 89
imp 485 15329
imp 15330 89
imp 15331 89
all 15332
imp 15333 89
imp 15334 89
all 15335
imp 15336 89
= 2433 4228
imp 15338 89
imp 15337 15339
imp 15340 89
imp 15341 89
all 15342
imp 15343 89
= 2697 69
imp 15345 89
all 15346
imp 15347 89
imp 15348 89
imp 6594 15349
imp 2695 15350
imp 15351 89
imp 15344 15352
imp 15353 89
imp 15354 89
imp 15300 15355
imp 15356 89
imp 15357 89
imp 15299 15358
imp 15359 89
imp 15296 15360
imp 15283 15361
imp 3993 15362
imp 4319 15363
imp 3690 15364
all 15365
all 15366
= 1457 1799
imp 15368 89
imp 3728 15369
imp 15370 89
imp 15371 89
all 15372
imp 15373 89
= 3738 17
imp 15375 89
all 15376
imp 15377 89
imp 15378 89
imp 3345 15379
imp 3737 15380
imp 15381 89
imp 15374 15382
imp 15383 89
imp 15384 89
imp 3323 15385
imp 15386 89
imp 15387 89
imp 3696 15388
imp 15389 89
imp 14703 4309
imp 15391 89
imp 15392 89
all 15393
imp 15394 89
imp 15395 6802
imp 15396 89
imp 15397 89
imp 14611 15398
imp 15399 89
imp 15400 89
imp 14689 15401
imp 15402 89
imp 3695 2391
imp 6714 2391
imp 2400 3714
all 15406
all 15407
imp 15408 2421
imp 15409 89
imp 15410 89
imp 485 15411
imp 15412 89
imp 15413 89
all 15414
imp 15415 89
imp 15416 89
all 15417
imp 15418 89
= 2433 4540
imp 15420 89
imp 15419 15421
imp 15422 89
imp 15423 89
all 15424
imp 15425 89
= 3738 69
imp 15427 89
all 15428
imp 15429 89
imp 15430 89
imp 6737 15431
imp 3737 15432
imp 15433 89
imp 15426 15434
imp 15435 89
imp 15436 89
imp 15405 15437
imp 15438 89
imp 15439 89
imp 15404 15440
imp 15441 89
imp 15403 15442
imp 15390 15443
imp 4319 15444
imp 3345 15445
imp 3932 15446
all 15447
all 15448
all 15449
= 1457 2299
imp 15451 89
imp 6942 15452
imp 15453 89
imp 15454 89
all 15455
imp 15456 89
= 3994 17
imp 15458 89
all 15459
imp 15460 89
imp 15461 89
imp 2946 15462
imp 3992 15463
imp 15464 89
imp 15457 15465
imp 15466 89
imp 15467 89
imp 2924 15468
imp 15469 89
imp 15470 89
imp 6928 15471
imp 15472 89
imp 11795 1357
imp 15474 89
imp 15475 89
all 15476
imp 15477 89
imp 15478 15009
imp 15479 89
imp 15480 89
imp 1321 15481
imp 15482 89
imp 15483 89
imp 11780 15484
imp 15485 89
imp 3937 2391
* 1799 142
= 15488 0
imp 15489 2391
imp 2400 3954
all 15491
all 15492
imp 15493 2421
imp 15494 89
imp 15495 89
imp 485 15496
imp 15497 89
imp 15498 89
all 15499
imp 15500 89
imp 15501 89
all 15502
imp 15503 89
* 2299 262
= 2433 15505
imp 15506 89
imp 15504 15507
imp 15508 89
imp 15509 89
all 15510
imp 15511 89
imp 15489 89
= 3994 69
imp 15514 89
all 15515
imp 15516 89
imp 15517 89
imp 15513 15518
imp 3992 15519
imp 15520 89
imp 15512 15521
imp 15522 89
imp 15523 89
imp 15490 15524
imp 15525 89
imp 15526 89
imp 15487 15527
imp 15528 89
imp 15486 15529
imp 15473 15530
imp 1363 15531
imp 2946 15532
imp 4251 15533
all 15534
all 15535
all 15536
all 15537
imp 7091 2331
imp 15539 89
imp 15540 89
all 15541
imp 15542 89
= 4320 17
imp 15544 89
all 15545
imp 15546 89
imp 15547 89
imp 1551 15548
imp 4318 15549
imp 15550 89
imp 15543 15551
imp 15552 89
imp 15553 89
imp 1508 15554
imp 15555 89
imp 15556 89
imp 7077 15557
imp 15558 89
imp 12427 1357
imp 15560 89
imp 15561 89
all 15562
imp 15563 89
imp 1363 4325
imp 4318 15565
imp 15566 89
imp 15564 15567
imp 15568 89
imp 15569 89
imp 1321 15570
imp 15571 89
imp 15572 89
imp 12412 15573
imp 15574 89
imp 4256 2391
imp 2400 4277
all 15577
all 15578
imp 15579 2421
imp 15580 89
imp 15581 89
imp 485 15582
imp 15583 89
imp 15584 89
all 15585
imp 15586 89
imp 15587 89
all 15588
imp 15589 89
imp 15590 2436
imp 15591 89
imp 15592 89
all 15593
imp 15594 89
= 4320 69
imp 15596 89
all 15597
imp 15598 89
imp 15599 89
imp 2442 15600
imp 4318 15601
imp 15602 89
imp 15595 15603
imp 15604 89
imp 15605 89
imp 2395 15606
imp 15607 89
imp 15608 89
imp 15576 15609
imp 15610 89
imp 15575 15611
imp 15559 15612
imp 1363 15613
imp 1551 15614
imp 4563 15615
all 15616
all 15617
all 15618
all 15619
all 15620
spec 2469 575 6212
spec 15621 490 15622
spec 15538 262 15623
spec 15450 127 15624
spec 15367 17 15625
spec 15259 5 15626
spec 15130 1 15627
mp 3233 15628 6212
mp 10517 15629 6212
mp 1551 15630 6212
mp 15052 15631 6212
mp 14843 15632 6212
mp 14905 15029 15633
spec 14866 142 15634
mp 14510 15635 6212
mp 14846 6212 15636
intro 15637
gen 15638
mp 14845 6212 15639
intro 15640
dne 15641
mp 14815 6212 15642
intro 15643
gen 15644
mp 2512 6212 15645
intro 15646
dne 15647
intro 15648
intro 15649
intro 15650
gen 15651
gen 15652
gen 15653
intro 15654
intro 15655
intro 15656
gen 15657
gen 15658
gen 15659
mp 2557 14814 15660
intro 15661
imp 10438 14906
imp 14424 14906
imp 14913 3437
all 15665
all 15666
imp 15667 14934
imp 15668 89
imp 15669 89
imp 485 15670
imp 15671 89
imp 15672 89
all 15673
imp 15674 89
imp 15675 89
all 15676
imp 15677 89
= 13242 4379
imp 15679 89
imp 15678 15680
imp 15681 89
imp 15682 89
all 15683
imp 15684 89
= 7788 329
imp 15686 89
all 15687
imp 15688 89
imp 15689 89
imp 14433 15690
imp 3222 15691
imp 15692 89
imp 15685 15693
imp 15694 89
imp 15695 89
imp 15664 15696
imp 15697 89
imp 15698 89
imp 15663 15699
imp 15700 89
imp 14463 2331
imp 15702 89
imp 15703 89
all 15704
imp 15705 89
imp 1551 15041
imp 3222 15707
imp 15708 89
imp 15706 15709
imp 15710 89
imp 15711 89
imp 1508 15712
imp 15713 89
imp 15714 89
imp 14448 15715
imp 15716 89
imp 3238 15192
imp 14487 15192
imp 15199 2744
all 15720
all 15721
imp 15722 15219
imp 15723 89
imp 15724 89
imp 485 15725
imp 15726 89
imp 15727 89
all 15728
imp 15729 89
imp 15730 89
all 15731
imp 15732 89
* 1 289
= 15734 2789
imp 15735 89
imp 15733 15736
imp 15737 89
imp 15738 89
all 15739
imp 15740 89
= 3270 289
imp 15742 89
all 15743
imp 15744 89
imp 15745 89
imp 14496 15746
imp 3268 15747
imp 15748 89
imp 15741 15749
imp 15750 89
imp 15751 89
imp 15719 15752
imp 15753 89
imp 15754 89
imp 15718 15755
imp 15756 89
= 3487 5
imp 15758 89
all 15759
imp 15760 89
imp 15761 3182
imp 2608 15762
spec 11481 627 11482
spec 15763 51 15764
mp 3268 6212 6212
intro 15766
intro 15767
mp 3485 6212 15768
intro 15769
dne 15770
mp 3268 15765 15771
mp 3238 15772 6212
mp 11475 11476 15773
intro 15774
dne 15775
intro 15776
mp 15718 6212 15777
= 0 4379
= 246 2789
imp 15780 89
all 15781
imp 15782 89
spec 10431 4379 10432
= 246 6270
imp 15785 89
all 15786
imp 15787 89
imp 250 15788
imp 3904 15789
spec 696 575 6212
spec 15790 490 15791
imp 11722 89
= 2 627
imp 15794 89
all 15795
imp 15796 89
spec 11672 575 11673
spec 112 575 6212
mp 15797 15798 15799
subst 206 0 575 6212 11678
mp 2778 6212 15801
intro 15802
mp 15793 15800 15803
mp 2784 15792 15804
= 0 490
imp 15806 89
= 2 575
imp 15808 89
all 15809
imp 15810 89
spec 11672 490 11673
spec 112 490 6212
mp 15811 15812 15813
subst 206 0 490 6212 11678
mp 2779 6212 15815
intro 15816
mp 15807 15814 15817
mp 4374 15805 15818
mp 15783 15784 15819
= 1 2789
refl 4379
law 15822
subst 15821 4379 0 6212 15823
mp 15779 15820 15824
intro 15825
mp 14487 15826 6212
intro 15827
dne 15828
intro 15829
mp 15719 6212 15830
s 289
+ 15832 1
= 15833 14920
imp 15834 89
all 15835
imp 15836 89
+ 14925 289
= 17 15838
imp 15839 89
all 15840
imp 15841 89
imp 15842 89
imp 15837 15843
imp 15844 89
imp 15845 89
imp 15667 15846
imp 15847 89
imp 15848 89
imp 485 15849
imp 15850 89
imp 15851 89
all 15852
imp 15853 89
imp 15854 89
all 15855
imp 15856 89
* 59 329
= 15858 4379
imp 15859 89
imp 15857 15860
imp 15861 89
spec 15739 59 6212
= 1629 15205
imp 15864 89
all 15865
imp 15866 89
+ 15210 1627
= 17 15868
imp 15869 89
all 15870
imp 15871 89
imp 15872 89
imp 15867 15873
imp 15874 89
imp 15875 89
imp 15722 15876
imp 15877 89
imp 15878 89
imp 485 15879
imp 15880 89
imp 15881 89
all 15882
imp 15883 89
imp 15884 89
all 15885
imp 15886 89
imp 15065 15887
+ 2299 490
= 184 15889
imp 15890 89
all 15891
imp 15892 89
imp 15893 3508
all 15894
all 15895
s 11892
+ 15897 1
+ 1426 142
s 15899
* 15900 5
s 15901
= 15898 15902
imp 15903 89
all 15904
imp 15905 89
* 1 15902
+ 15907 11892
= 17 15908
imp 15909 89
all 15910
imp 15911 89
imp 15912 89
imp 15906 15913
imp 15914 89
imp 15915 89
imp 15896 15916
imp 15917 89
imp 15918 89
imp 485 15919
imp 15920 89
imp 15921 89
all 15922
imp 15923 89
imp 15924 89
all 15925
imp 15926 89
imp 8157 15927
all 15928
imp 12875 2651
all 15930
all 15931
= 1629 12885
imp 15933 89
all 15934
imp 15935 89
+ 12890 1627
= 17 15937
imp 15938 89
all 15939
imp 15940 89
imp 15941 89
imp 15936 15942
imp 15943 89
imp 15944 89
imp 15932 15945
imp 15946 89
imp 15947 89
imp 485 15948
imp 15949 89
imp 15950 89
all 15951
imp 15952 89
imp 15953 89
all 15954
imp 15955 89
imp 7969 15956
all 15957
all 15958
imp 10920 15959
imp 1623 3714
all 15961
all 15962
imp 15963 1647
imp 15964 89
imp 15965 89
imp 485 15966
imp 15967 89
imp 15968 89
all 15969
imp 15970 89
imp 15971 89
all 15972
imp 15973 89
imp 12870 15974
all 15975
all 15976
imp 8157 15977
all 15978
spec 1664 627 6212
spec 15979 262 15980
spec 15960 5 15981
mp 10991 15982 6212
spec 15929 142 15983
spec 15888 1 15984
mp 14463 15985 6212
mp 15857 6212 15986
* 69 289
= 15988 1
* 5 127
* 15990 1457
* 2198 15990
= 15992 1
* 575 1457
* 627 15990
= 15995 7788
refl 15994
law 15997
subst 15996 1457 490 6212 15998
* 1 15990
= 15992 16000
refl 15991
law 16002
subst 16001 15990 575 6212 16003
subst 15993 15994 4379 15999 16004
* 5 2203
* 1 16006
= 1 15992
* 1 2203
* 5 16009
* 127 142
* 5 16011
* 17 16012
= 16013 1
* 64 2203
* 11081 1
* 5 70
= 16016 16017
spec 86 1 6212
spec 85 5 16019
spec 16018 2203 16020
* 59 2203
* 69 16011
* 1 16011
= 16023 16024
= 70 1457
spec 66 5 6212
spec 16026 1 16027
refl 16022
law 16029
subst 16025 59 64 16028 16030
= 1 16023
spec 11911 1 11912
spec 84 2203 16033
subst 16032 16022 16010 16034 16030
subst 16014 16022 16015 16031 16035
subst 16014 16015 16007 16021 16036
* 127 1457
* 5 16038
* 142 15990
* 17 16040
= 16041 70
= 16040 1
* 5 289
= 16044 59
= 1202 8173
spec 66 127 6212
spec 16046 17 16047
refl 13242
law 16049
subst 16045 329 2203 16048 16050
* 674 17
* 11903 1
* 5 1202
= 16053 16054
spec 85 127 16019
spec 16055 17 16056
* 788 17
* 299 127
= 16059 674
spec 16046 1 16047
refl 16058
law 16062
subst 16060 788 674 16061 16063
= 1 16059
* 2012 1
* 262 59
= 16066 16067
all 16068
spec 86 127 6212
spec 16069 1 16070
spec 13062 17 16071
subst 16065 16058 16038 16072 16063
subst 16043 16058 16052 16064 16073
subst 16043 16052 13242 16057 16074
subst 16043 13242 16009 16051 16075
refl 16039
law 16077
subst 16042 16038 16009 16076 16078
* 2198 1
* 17 1202
= 16080 16081
spec 11911 127 11912
spec 16082 1457 16083
subst 15993 16039 16010 16079 16084
subst 15993 16010 16007 16037 16085
subst 16008 15991 16007 16086 16003
* 64 329
* 11081 289
= 16089 16016
refl 16088
law 16091
subst 16090 329 2203 16048 16092
= 15988 15734
refl 15858
law 16095
subst 16094 59 64 16028 16096
subst 15989 16088 16015 16093 16097
subst 15989 16015 16007 16021 16098
subst 15989 16007 15991 16087 16099
subst 15989 15991 4379 16005 16100
mp 15859 15987 16101
intro 16102
mp 15862 15863 16103
intro 16104
mp 15741 6212 16105
= 3270 142
imp 16107 89
all 16108
imp 16109 89
imp 16110 89
= 3531 262
imp 16112 89
all 16113
imp 16114 89
imp 16115 89
= 3531 2012
imp 16117 89
all 16118
imp 16119 89
imp 16120 89
imp 3536 16121
imp 16116 16122
imp 2619 16123
imp 2702 15349
imp 15272 16125
imp 3690 16126
all 16127
spec 2276 627 6212
spec 16128 127 16129
spec 16124 17 16130
mp 3486 16131 6212
= 8173 627
imp 16133 89
imp 10920 16134
imp 16135 89
imp 16136 89
all 16137
imp 16138 89
imp 3530 16111
imp 3268 16140
imp 16141 89
imp 16139 16142
imp 16143 89
imp 16144 89
imp 14228 16145
imp 16146 89
imp 16147 89
imp 10909 16148
imp 16149 89
imp 3522 3983
imp 16151 89
imp 16152 89
all 16153
imp 16154 89
imp 16155 8081
imp 16156 89
imp 16157 89
imp 14266 16158
imp 16159 89
imp 16160 89
imp 3492 16161
imp 16162 89
imp 16163 8080
imp 10843 4309
imp 16165 89
imp 16166 89
all 16167
imp 16168 89
imp 16169 14630
imp 16170 89
imp 16171 89
imp 6286 16172
imp 16173 89
imp 16174 89
imp 10832 16175
imp 16176 89
imp 16177 14629
all 16178
imp 14734 1191
imp 16180 89
imp 16181 89
all 16182
imp 16183 89
imp 1201 3743
imp 3737 16185
imp 16186 89
imp 16184 16187
imp 16188 89
imp 16189 89
imp 320 16190
imp 16191 89
imp 16192 89
imp 14723 16193
imp 16194 89
imp 16195 16186
all 16196
all 16197
spec 1753 627 6212
spec 16198 575 16199
spec 16179 262 16200
spec 16164 127 16201
mp 16150 16202 6212
mp 3268 16203 15771
mp 3530 16204 6212
mp 16111 16132 16205
= 674 575
imp 16207 89
imp 15065 16208
imp 16209 89
imp 16210 89
all 16211
imp 16212 89
imp 10517 15077
imp 3268 16214
imp 16215 89
imp 16213 16216
imp 16217 89
imp 16218 89
imp 14102 16219
imp 16220 89
imp 16221 89
imp 15053 16222
imp 16223 89
imp 15143 3524
imp 16225 89
imp 16226 89
all 16227
imp 16228 89
imp 16229 3539
imp 16230 89
imp 16231 89
imp 14228 16232
imp 16233 89
imp 16234 89
imp 15131 16235
imp 16236 89
imp 16237 3538
imp 10843 3983
imp 16239 89
imp 16240 89
all 16241
imp 16242 89
imp 16243 6661
imp 16244 89
imp 16245 89
imp 8062 16246
imp 16247 89
imp 16248 89
imp 10832 16249
imp 16250 89
imp 16251 6660
all 16252
spec 16198 490 16199
spec 16253 142 16254
spec 16238 17 16255
mp 16224 16256 6212
mp 3268 16257 15771
mp 10517 16258 6212
mp 15077 16206 16259
intro 16260
intro 16261
mp 15748 16106 16262
intro 16263
mp 15751 15831 16264
intro 16265
mp 15754 15778 16266
intro 16267
intro 16268
mp 2330 6212 6212
intro 16270
intro 16271
mp 15702 6212 16272
intro 16273
dne 16274
mp 2330 16269 16275
intro 16276
mp 14463 6212 6212
intro 16278
intro 16279
mp 15702 6212 16280
intro 16281
dne 16282
mp 14463 16277 16283
intro 16284
mp 15703 16285 6212
mp 15757 6212 16286
intro 16287
gen 16288
mp 15705 6212 16289
intro 16290
dne 16291
intro 16292
mp 15708 6212 6212
intro 16294
intro 16295
mp 15710 6212 16296
intro 16297
dne 16298
mp 15708 16293 16299
intro 16300
mp 15706 6212 6212
intro 16302
intro 16303
mp 15710 6212 16304
intro 16305
dne 16306
mp 15706 16301 16307
intro 16308
mp 15711 6212 6212
intro 16310
intro 16311
mp 15713 6212 16312
intro 16313
dne 16314
mp 15711 16309 16315
intro 16316
mp 1508 6212 6212
intro 16318
intro 16319
mp 15713 6212 16320
intro 16321
dne 16322
mp 1508 16317 16323
intro 16324
mp 15714 6212 6212
intro 16326
intro 16327
mp 15716 6212 16328
intro 16329
dne 16330
mp 15714 16325 16331
intro 16332
mp 14448 6212 6212
intro 16334
intro 16335
mp 15716 6212 16336
intro 16337
dne 16338
mp 14448 16333 16339
intro 16340
mp 15717 16341 6212
intro 16342
mp 2332 6212 16272
intro 16344
dne 16345
mp 2330 16343 16346
intro 16347
mp 2329 6212 6212
intro 16349
intro 16350
mp 2332 6212 16351
intro 16352
dne 16353
mp 2329 16348 16354
intro 16355
mp 2333 16356 6212
mp 15701 6212 16357
intro 16358
gen 16359
mp 2335 6212 16360
intro 16361
dne 16362
intro 16363
mp 2344 6212 6212
intro 16365
intro 16366
mp 2346 6212 16367
intro 16368
dne 16369
mp 2344 16364 16370
intro 16371
mp 2336 6212 6212
intro 16373
intro 16374
mp 2346 6212 16375
intro 16376
dne 16377
mp 2336 16372 16378
intro 16379
mp 2347 6212 6212
intro 16381
intro 16382
mp 2349 6212 16383
intro 16384
dne 16385
mp 2347 16380 16386
intro 16387
mp 2349 6212 16320
intro 16389
dne 16390
mp 1508 16388 16391
intro 16392
mp 2350 6212 6212
intro 16394
intro 16395
mp 2352 6212 16396
intro 16397
dne 16398
mp 2350 16393 16399
intro 16400
mp 2298 6212 6212
intro 16402
intro 16403
mp 2352 6212 16404
intro 16405
dne 16406
mp 2298 16401 16407
intro 16408
mp 2353 16409 6212
intro 16410
intro 16411
intro 16412
intro 16413
intro 16414
gen 16415
gen 16416
gen 16417
gen 16418
gen 16419
gen 16420
gen 16421
mp 2470 15662 16422
intro 16423
imp 796 1261
imp 1261 796
imp 16426 89
imp 16425 16427
imp 959 2242
all 16429
imp 857 538
imp 815 16431
all 16432
= 59 161
imp 16434 89
all 16435
imp 16436 89
imp 16437 815
imp 815 16437
imp 16439 89
imp 16438 16440
imp 16441 89
imp 16433 16442
all 16443
spec 2268 5 6212
spec 16444 1 16445
spec 2266 17 16446
mp 1502 6212 6212
intro 16448
intro 16449
mp 1504 6212 16450
intro 16451
dne 16452
spec 1501 1 16453
mp 959 16454 6212
mp 1231 16455 6212
subst 959 1 127 16456 6212
mp 2069 6212 16457
intro 16458
dne 16459
intro 16460
intro 16461
gen 16462
mp 16430 16447 16463
mp 16425 6212 6212
intro 16465
intro 16466
mp 16428 16464 16467
intro 16468
dne 16469
mp 796 16470 6212
mp 1261 6212 16471
intro 16472
intro 16473
intro 16474
intro 16475
gen 16476
gen 16477
gen 16478
mp 2277 16424 16479
intro 16480
imp 2207 815
imp 815 2207
imp 16483 89
imp 16482 16484
= 59 16011
imp 16486 89
all 16487
imp 16488 89
imp 16489 901
imp 901 16489
imp 16491 89
imp 16490 16492
imp 16493 89
imp 16433 16494
imp 16437 959
imp 959 16437
imp 16497 89
imp 16496 16498
imp 16499 89
imp 2244 16500
all 16501
spec 2256 5 6212
spec 16502 17 16503
spec 16495 1 16504
mp 2260 16505 6212
mp 16482 6212 6212
intro 16507
intro 16508
mp 16485 16506 16509
intro 16510
dne 16511
subst 1599 69 11081 11084 6212
mp 2207 16512 16513
intro 16514
mp 2261 6212 16515
= 70 127
imp 16517 89
all 16518
imp 16519 89
= 70 163
imp 16521 89
all 16522
imp 16523 89
imp 16520 16524
spec 799 1 6212
spec 798 5 16526
spec 16525 17 16527
mp 815 16528 6212
subst 1599 11081 69 11087 16529
intro 16530
mp 2262 16516 16531
intro 16532
intro 16533
gen 16534
gen 16535
gen 16536
mp 2269 16481 16537
intro 16538
* 17 51
spec 53 17 6212
= 59 163
imp 16542 89
all 16543
imp 16544 89
imp 901 2229
imp 815 16546
all 16547
imp 16548 89
imp 2225 16549
imp 16550 89
imp 16551 89
imp 97 16552
imp 16553 89
= 55 127
imp 16555 89
all 16556
imp 16557 89
imp 959 2229
imp 901 16559
all 16560
imp 16561 89
imp 16558 16562
imp 16563 89
imp 16564 89
imp 2225 16565
imp 16566 89
= 59 289
imp 16568 89
all 16569
imp 16570 89
* 142 51
= 59 16572
imp 16573 89
all 16574
imp 16575 89
imp 16571 16576
imp 16437 16577
imp 16567 16578
= 55 142
imp 16580 89
all 16581
imp 16582 89
imp 857 2229
imp 959 16584
all 16585
imp 16586 89
imp 16583 16587
imp 16588 89
imp 16589 89
imp 16558 16590
imp 16591 89
= 59 16540
imp 16593 89
all 16594
imp 16595 89
imp 2202 16596
imp 2207 16597
imp 16592 16598
all 16599
imp 2183 959
imp 857 16601
all 16602
imp 16603 89
imp 2175 16604
imp 16605 89
imp 16606 89
imp 2179 16607
imp 16608 89
imp 2197 2207
imp 2202 16610
imp 16609 16611
all 16612
all 16613
spec 2214 1 6212
spec 2213 5 16615
spec 16614 51 16616
spec 16600 17 16617
spec 16579 1 16618
spec 2240 1 6212
spec 2239 5 16620
mp 2244 16621 6212
mp 16554 16619 16622
= 1457 70
spec 16543 17 6212
spec 11082 1 11083
subst 11700 70 1457 16626 11697
mp 16624 16625 16627
intro 16628
mp 16545 16623 16629
mp 2248 16630 6212
subst 1599 16540 17 16541 16631
intro 16632
mp 2249 6212 16633
= 70 142
imp 16635 89
all 16636
imp 16637 89
= 70 299
imp 16639 89
all 16640
imp 16641 89
imp 16638 16642
spec 798 17 16526
spec 16643 5 16644
mp 901 16645 6212
intro 16646
mp 2250 16634 16647
intro 16648
intro 16649
gen 16650
gen 16651
gen 16652
mp 2257 16539 16653
intro 16654
spec 97 5 6212
mp 2225 6212 16656
mp 97 6212 11556
spec 2217 1 6212
spec 2216 51 16659
spec 16429 1 6212
mp 901 16661 6212
mp 815 16662 6212
mp 538 16660 16663
intro 16664
intro 16665
gen 16666
mp 2232 16658 16667
intro 16668
mp 2235 16657 16669
intro 16670
intro 16671
gen 16672
gen 16673
mp 2241 16655 16674
intro 16675
spec 92 5 6212
subst 1261 5 1 6212 16677
intro 16678
gen 16679
gen 16680
mp 2218 16676 16681
intro 16682
= 59 13035
imp 16684 89
all 16685
imp 16686 89
= 59 1124
imp 16688 89
all 16689
imp 16690 89
* 142 575
= 59 16692
imp 16693 89
all 16694
imp 16695 89
* 142 490
= 59 16697
imp 16698 89
all 16699
imp 16700 89
imp 16701 815
imp 16696 16702
all 16703
imp 16704 89
imp 16691 16705
imp 16706 89
imp 16707 89
imp 16687 16708
imp 16709 89
imp 16710 89
all 16711
* 262 627
= 59 16713
imp 16714 89
all 16715
imp 16716 89
imp 16717 1964
all 16718
imp 16719 89
imp 815 16720
imp 16721 89
imp 16722 89
imp 16696 16723
imp 16724 89
imp 16725 89
all 16726
imp 16727 89
spec 2166 11903 6212
spec 16728 15990 16729
= 70 16011
imp 16731 89
all 16732
imp 16733 89
= 788 1124
imp 16735 89
all 16736
imp 16737 89
= 788 13035
imp 16739 89
all 16740
imp 16741 89
mp 16707 6212 6212
intro 16743
intro 16744
mp 16709 6212 16745
intro 16746
dne 16747
mp 16704 6212 6212
intro 16749
intro 16750
mp 16706 16748 16751
intro 16752
dne 16753
spec 16703 17 16754
= 2193 2193
spec 16740 262 6212
refl 2193
law 16758
mp 16756 16757 16759
intro 16760
mp 16742 16755 16761
= 2198 2198
spec 16736 142 6212
refl 2198
law 16765
mp 16763 16764 16766
intro 16767
mp 16738 16762 16768
= 788 13030
imp 16770 89
all 16771
imp 16772 89
= 70 13030
imp 16774 89
all 16775
imp 16776 89
imp 1261 1206
imp 2069 16778
imp 1599 1555
imp 1473 16780
all 16781
spec 1603 17 6212
spec 16782 5 16783
spec 16779 16011 16784
= 788 16697
imp 16786 89
all 16787
imp 16788 89
= 788 16692
imp 16790 89
all 16791
imp 16792 89
* 262 575
= 59 16794
imp 16795 89
all 16796
imp 16797 89
imp 16798 901
imp 16717 16799
= 70 16697
imp 16801 89
all 16802
imp 16803 89
all 16800
imp 16805 89
imp 16804 16806
= 70 16692
imp 16808 89
all 16809
imp 16810 89
imp 16807 89
imp 16812 89
imp 16811 16813
mp 16812 6212 6212
intro 16815
intro 16816
mp 16814 6212 16817
intro 16818
dne 16819
mp 16805 6212 6212
intro 16821
intro 16822
mp 16807 16820 16823
intro 16824
dne 16825
spec 16800 17 16826
mp 16793 16827 6212
mp 16789 16828 6212
mp 792 16785 16829
= 59 13040
imp 16831 89
all 16832
imp 16833 89
= 11882 2012
imp 16835 89
all 16836
imp 16837 89
imp 1599 16838
= 13102 6693
imp 16840 89
all 16841
imp 16842 89
imp 1599 16843
all 16844
spec 2170 127 6212
spec 16845 1 16846
spec 16839 142 16847
imp 2561 2183
imp 2285 16849
= 1469 490
imp 16851 89
all 16852
imp 16853 89
all 16850
imp 16855 89
imp 16854 16856
= 1469 575
imp 16858 89
all 16859
imp 16860 89
imp 16857 89
imp 16862 89
imp 16861 16863
mp 16862 6212 6212
intro 16865
intro 16866
mp 16864 6212 16867
intro 16868
dne 16869
mp 16855 6212 6212
intro 16871
intro 16872
mp 16857 16870 16873
intro 16874
dne 16875
spec 16850 1 16876
= 13060 16692
imp 16878 89
all 16879
imp 16880 89
imp 16838 1599
imp 1363 16882
imp 16843 1599
imp 1551 16884
all 16885
spec 1706 127 6212
spec 16886 1 16887
spec 16883 490 16888
mp 1257 16889 6212
subst 13749 788 5 6212 13850
mp 16811 6212 6212
intro 16892
intro 16893
mp 16814 6212 16894
intro 16895
dne 16896
subst 16717 5 788 16891 16897
mp 16881 16890 16898
mp 2561 16877 16899
= 13060 16697
imp 16901 89
all 16902
imp 16903 89
spec 16883 262 16888
mp 1257 16905 6212
mp 16804 6212 6212
intro 16907
intro 16908
mp 16807 16820 16909
intro 16910
dne 16911
subst 16798 5 788 16891 16912
mp 16904 16906 16913
mp 2183 16900 16914
mp 857 16848 16915
subst 16834 788 5 6212 16916
mp 16777 16830 16917
mp 16773 6212 16918
intro 16919
gen 16920
mp 1260 16769 16921
intro 16922
dne 16923
mp 16734 6212 16924
intro 16925
gen 16926
mp 16712 16730 16927
intro 16928
dne 16929
mp 2207 6212 16930
intro 16931
= 1 2203
= 674 0
subst 16934 0 5 10589 14211
refl 11081
law 16936
subst 16933 11081 0 16935 16937
spec 102 1 6212
subst 1599 0 11081 16938 16939
mp 2207 6212 16940
intro 16941
mp 2471 16932 16942
intro 16943
dne 16944
intro 16945
intro 16946
intro 16947
gen 16948
gen 16949
gen 16950
gen 16951
gen 16952
mp 2215 16683 16953
intro 16954
* 289 1
= 16956 161
imp 16957 89
all 16958
imp 16959 89
spec 16958 1 6212
* 289 5
= 16962 1
* 142 163
= 16964 1202
refl 13058
law 16966
subst 16965 70 5 6212 16967
= 1 16964
= 16964 1
subst 16965 70 1457 16626 16967
subst 16970 16038 16009 16076 16971
subst 16969 13058 16009 16972 16967
* 16011 5
= 16974 1
* 17 674
* 127 11903
= 16977 1
* 1457 127
* 15990 1
* 5 788
= 16980 16981
spec 85 17 16019
spec 16982 127 16983
* 70 127
* 163 142
= 16986 8173
refl 16985
law 16988
subst 16987 70 1457 16626 16989
= 1 16986
spec 13063 1 13064
spec 11910 127 16992
subst 16991 16985 16976 16993 16989
subst 16978 16985 16979 16990 16994
subst 16978 16979 16009 16984 16995
* 127 299
= 16997 788
refl 13046
law 16999
subst 16998 788 674 16061 17000
* 16011 1
* 127 1202
= 17002 17003
spec 13063 127 13064
spec 17004 1 17005
subst 16975 13046 16976 17001 17006
subst 16975 16976 16009 16996 17007
= 16962 64
refl 1698
law 17010
subst 17009 329 2203 16048 17011
subst 16963 13045 16009 17008 17012
subst 16963 16009 13058 16973 17013
subst 16963 13058 163 16968 17014
mp 1699 16961 17015
intro 17016
mp 16960 6212 17017
intro 17018
gen 17019
mp 1598 6212 17020
intro 17021
dne 17022
intro 17023
gen 17024
gen 17025
gen 17026
mp 2171 16955 17027
intro 17028
= 25 17
imp 17030 89
all 17031
imp 17032 89
= 128 127
imp 17034 89
all 17035
imp 17036 89
imp 857 1964
all 17038
imp 17039 89
imp 815 17040
imp 17041 89
imp 17042 89
imp 959 17043
imp 17044 89
imp 17045 89
all 17046
imp 17047 89
imp 17037 17048
= 25 142
imp 17050 89
all 17051
imp 17052 89
imp 17053 2161
all 17054
spec 2164 5 6212
spec 17055 5 17056
spec 17049 1 17057
spec 107 5 6212
mp 17033 17058 17059
gen 17060
gen 17061
mp 2167 17029 17062
intro 17063
= 25 283
imp 17065 89
all 17066
imp 17067 89
imp 17068 2161
all 17069
all 17070
imp 2164 17071
all 17072
= 25 0
imp 17074 89
all 17075
imp 17076 89
imp 17077 2161
all 17078
all 17079
ind 2164
imp 901 1918
all 17082
imp 17083 89
imp 92 17084
imp 17085 89
imp 17086 89
imp 815 17087
imp 17088 89
spec 2159 1 6212
= 70 17
imp 17091 89
all 17092
imp 17093 89
imp 901 901
imp 815 17095
all 17096
imp 17097 89
imp 17094 17098
imp 17099 89
imp 17100 89
imp 1599 17101
imp 17102 89
spec 1916 5 6212
mp 17077 17104 6212
subst 1232 5 0 17105 10588
spec 1926 1 6212
subst 17103 0 5 17106 17107
mp 17089 17090 17108
intro 17109
intro 17110
gen 17111
gen 17112
mp 17080 17081 17113
imp 318 3183
= 1929 17
imp 17116 89
all 17117
imp 17118 89
imp 17119 89
imp 364 17120
imp 17121 89
imp 324 17122
imp 17123 89
imp 17115 17124
imp 17125 89
imp 17126 89
all 17127
spec 1962 1 6212
spec 1961 5 17129
imp 2152 89
all 17131
imp 17132 89
imp 2095 89
all 17134
= 25 262
imp 17136 89
all 17137
imp 17138 89
imp 17139 2161
= 25 490
imp 17141 89
all 17142
imp 17143 89
imp 17144 2161
all 17145
spec 17146 1 6212
spec 17140 17 17147
= 7 260
imp 17149 89
all 17150
imp 17151 89
spec 737 1 6212
spec 736 127 17153
= 128 260
imp 17155 89
all 17156
imp 17157 89
imp 1021 201
imp 2132 17159
= 284 17
imp 17161 89
all 17162
imp 17163 89
= 284 5
imp 17165 89
all 17166
imp 17167 89
imp 123 17168
imp 17164 17169
all 17170
spec 140 208 6212
spec 17171 17 17172
spec 17160 283 17173
mp 17123 6212 6212
intro 17175
intro 17176
mp 17125 6212 17177
intro 17178
dne 17179
= 0 17
imp 17181 89
= 2 127
imp 17183 89
all 17184
imp 17185 89
spec 11672 17 11673
spec 112 17 6212
mp 17186 17187 17188
subst 206 0 17 6212 11678
mp 318 6212 17190
intro 17191
mp 17182 17189 17192
mp 324 17180 17193
mp 364 6212 6212
intro 17195
intro 17196
mp 17121 17194 17197
intro 17198
dne 17199
mp 364 17174 17200
mp 17158 17201 6212
mp 17152 17154 17202
mp 853 17148 17203
imp 2183 2079
all 17205
imp 17206 89
imp 959 17207
imp 17208 89
imp 17209 89
imp 857 17210
imp 17211 89
imp 17212 89
all 17213
imp 17214 89
spec 17213 1 6212
= 17 127
imp 1320 17217
+ 1469 127
= 17219 142
imp 17220 89
all 17221
imp 17222 89
imp 17223 89
imp 288 17224
imp 17225 89
imp 2905 17226
imp 17227 89
imp 17218 17228
imp 17229 89
imp 2183 815
imp 959 17231
all 17232
imp 17233 89
imp 857 17234
imp 17235 89
imp 17236 89
imp 901 17237
imp 17238 89
imp 17239 17212
imp 17230 17240
= 5 142
imp 1507 17242
+ 1841 17
= 17244 262
imp 17245 89
all 17246
imp 17247 89
imp 17248 89
imp 701 17249
imp 17250 89
imp 4059 17251
imp 17252 89
imp 17243 17253
imp 17254 89
imp 2561 815
imp 901 17256
all 17257
imp 17258 89
imp 2183 17259
imp 17260 89
imp 17261 89
imp 815 17262
imp 17263 89
imp 2561 17231
all 17265
imp 17266 89
imp 857 17267
imp 17268 89
imp 17269 89
imp 2183 17270
imp 17271 89
imp 17264 17272
imp 17255 17273
all 17274
imp 2779 2127
+ 2337 17
= 17277 127
imp 17278 89
all 17279
imp 17280 89
imp 17281 89
imp 626 17282
imp 17283 89
imp 4374 17284
imp 17285 89
imp 17276 17286
imp 17287 89
imp 2285 815
imp 901 17289
all 17290
imp 17291 89
imp 2561 17292
imp 17293 89
imp 17294 89
imp 815 17295
imp 17296 89
imp 2285 1973
all 17298
imp 17299 89
imp 901 17300
imp 17301 89
imp 17302 89
imp 2561 17303
imp 17304 89
imp 17297 17305
imp 17288 17306
all 17307
all 17308
spec 2157 127 6212
spec 17309 17 17310
spec 17275 5 17311
spec 17241 1 17312
mp 2144 17313 6212
mp 2095 17314 6212
mp 2152 17216 17315
intro 17316
mp 17215 6212 17317
intro 17318
gen 17319
mp 17135 17204 17320
intro 17321
dne 17322
mp 17133 6212 17323
intro 17324
gen 17325
mp 17128 17130 17326
intro 17327
dne 17328
mp 2161 6212 17329
intro 17330
subst 17103 0 5 10589 17107
mp 17089 17090 17332
intro 17333
mp 2161 6212 17334
intro 17335
mp 2471 17331 17336
intro 17337
dne 17338
intro 17339
gen 17340
gen 17341
intro 17342
gen 17343
mp 17073 17114 17344
mp 2165 17064 17345
intro 17346
imp 857 17231
all 17348
imp 17349 89
imp 857 17350
imp 17351 89
imp 17352 89
imp 959 17353
imp 17354 89
imp 17355 17212
imp 2183 1964
all 17357
imp 17358 89
imp 815 17359
imp 17360 89
imp 17361 89
imp 857 17362
imp 17363 89
imp 901 17231
all 17365
imp 17366 89
imp 857 17367
imp 17368 89
imp 17369 89
imp 815 17370
imp 17371 89
imp 17364 17372
all 17373
spec 1984 17 6212
spec 17374 127 17375
spec 17356 1 17376
+ 142 1469
= 2022 17378
imp 17379 89
all 17380
imp 17381 89
imp 17382 89
all 17383
imp 17384 89
+ 142 6693
+ 262 1841
= 17386 17387
imp 17388 89
all 17389
imp 17390 89
imp 17391 89
all 17392
imp 17393 89
imp 17239 17355
imp 17394 17395
+ 262 13105
+ 127 2337
= 17397 17398
imp 17399 89
all 17400
imp 17401 89
imp 17402 89
all 17403
imp 17404 89
imp 857 17256
all 17406
imp 17407 89
imp 2183 17408
imp 17409 89
imp 17410 89
imp 959 17411
imp 17412 89
imp 17413 17264
imp 17405 17414
all 17415
+ 142 11944
+ 127 7788
= 17417 17418
imp 17419 89
all 17420
imp 17421 89
imp 17422 89
all 17423
imp 17424 89
imp 959 17289
all 17426
imp 17427 89
imp 2561 17428
imp 17429 89
imp 17430 89
imp 901 17431
imp 17432 89
imp 17433 17297
imp 17425 17434
all 17435
all 17436
spec 2100 127 6212
spec 17437 5 17438
spec 17416 17 17439
spec 17396 1 17440
imp 1320 1312
+ 1469 5
= 17443 142
imp 17444 89
all 17445
imp 17446 89
imp 17447 89
imp 298 17448
imp 17449 89
imp 2905 17450
imp 17451 89
imp 17442 17452
imp 17453 89
+ 17 6693
= 17455 17387
imp 17456 89
all 17457
imp 17458 89
imp 17459 89
all 17460
imp 17461 89
imp 17454 17462
imp 319 1499
= 1947 262
imp 17465 89
all 17466
imp 17467 89
imp 17468 89
imp 256 17469
imp 17470 89
imp 689 17471
imp 17472 89
imp 17464 17473
imp 17474 89
+ 490 788
= 2000 17476
imp 17477 89
all 17478
imp 17479 89
imp 17480 89
all 17481
imp 17482 89
imp 17475 17483
all 17484
spec 2125 17 6212
spec 17485 127 17486
spec 17463 5 17487
mp 2144 17488 6212
mp 17385 17441 17489
mp 2095 17490 6212
mp 2087 17377 17491
intro 17492
intro 17493
gen 17494
gen 17495
gen 17496
gen 17497
mp 2158 17347 17498
intro 17499
imp 354 89
all 17501
imp 1587 89
all 17503
imp 17504 89
spec 1310 17 6212
spec 17505 5 17506
+ 262 1202
= 2044 17508
imp 17509 89
all 17510
imp 17511 89
imp 17512 89
all 17513
imp 17514 89
spec 17513 1 6212
+ 5 70
+ 127 11692
= 17517 17518
spec 2117 0 6212
= 2000 1
+ 163 17
= 17522 1
* 127 0
+ 142 17524
= 1 17525
= 17525 1
+ 127 0
add0 127
law 17529
= 17525 143
refl 17518
law 17532
subst 17531 11692 0 11694 17533
subst 17527 17528 127 17530 17534
subst 17526 17518 127 17535 17533
= 5 127
imp 318 17537
+ 788 17
= 17539 142
imp 17540 89
all 17541
imp 17542 89
imp 17543 89
imp 1106 17544
imp 17545 89
imp 324 17546
imp 17547 89
imp 17538 17548
imp 17549 89
= 162 262
imp 17551 89
imp 298 17552
imp 17553 89
imp 17554 89
all 17555
imp 17556 89
imp 849 17557
imp 17558 89
imp 1245 17559
imp 17560 89
imp 1244 1499
+ 1202 5
= 17563 262
imp 17564 89
all 17565
imp 17566 89
imp 17567 89
imp 328 17568
imp 17569 89
imp 849 17570
imp 17571 89
imp 17562 17572
imp 17573 89
imp 17574 344
imp 17561 17575
+ 11869 1
= 17577 490
imp 17578 89
imp 2909 17579
imp 17580 89
imp 17581 89
all 17582
imp 17583 89
imp 2905 17584
imp 17585 89
imp 1859 17586
imp 17587 89
imp 1320 11234
= 17443 490
imp 17590 89
all 17591
imp 17592 89
imp 17593 89
imp 298 17594
imp 17595 89
imp 2905 17596
imp 17597 89
imp 17589 17598
imp 17599 89
imp 17600 301
imp 17588 17601
all 17602
= 330 575
imp 17604 89
imp 328 17605
imp 17606 89
imp 17607 89
all 17608
imp 17609 89
imp 324 17610
imp 17611 89
imp 320 17612
imp 17613 89
imp 318 2562
= 1929 575
imp 17616 89
all 17617
imp 17618 89
imp 17619 89
imp 364 17620
imp 17621 89
imp 324 17622
imp 17623 89
imp 17615 17624
imp 17625 89
= 365 490
imp 17626 17627
imp 17614 17628
all 17629
all 17630
spec 2113 127 6212
spec 17631 17 17632
spec 17603 1 17633
spec 17576 5 17634
mp 354 17635 6212
mp 17550 17636 6212
subst 17523 127 17518 17536 17637
+ 1457 5
= 1 17522
= 17522 42
refl 1947
law 17642
subst 17641 70 1457 16626 17643
subst 17640 1947 17639 17644 17643
+ 5 1457
= 25 42
spec 15 5 6212
spec 17647 1457 17648
= 2000 25
refl 17517
law 17651
subst 17650 70 1457 16626 17652
subst 17521 17646 17639 17649 17653
subst 17521 17639 1947 17645 17654
subst 17521 1947 17518 17638 17655
mp 17519 17520 17656
intro 17657
mp 2119 17516 17658
intro 17659
mp 17515 6212 17660
intro 17661
gen 17662
mp 17502 17507 17663
intro 17664
dne 17665
intro 17666
gen 17667
gen 17668
gen 17669
mp 2126 17500 17670
intro 17671
= 6768 262
imp 17673 89
imp 298 17674
imp 17675 89
imp 17676 89
all 17677
imp 17678 89
imp 849 17679
imp 17680 89
imp 1425 17681
imp 17682 89
imp 17574 334
imp 17683 17684
imp 849 17685
imp 17600 304
imp 17588 17687
imp 2905 17688
all 17689
imp 17627 89
imp 364 17691
imp 17692 89
imp 17626 17693
imp 17614 17694
imp 324 17695
all 17696
all 17697
spec 2107 127 6212
spec 17698 17 17699
spec 17690 5 17700
spec 17686 1 17701
mp 324 17702 17193
mp 341 17703 6212
mp 1940 17704 6212
mp 366 6212 6212
intro 17706
intro 17707
mp 368 17705 17708
intro 17709
dne 17710
mp 366 6212 17711
intro 17712
= 924 1
mp 1928 6212 6212
intro 17715
intro 17716
mp 1939 6212 17717
intro 17718
dne 17719
mp 318 17720 6212
spec 3 1 6212
= 924 13
spec 49 5 6212
= 329 1457
subst 17725 17 0 6212 11086
subst 10609 11616 0 17724 17726
refl 365
law 17728
subst 17723 69 0 17727 17729
subst 17714 2 1 17722 17730
subst 17714 1 127 17721 17731
mp 366 6212 17732
intro 17733
mp 1201 17713 17734
intro 17735
dne 17736
intro 17737
intro 17738
gen 17739
gen 17740
gen 17741
gen 17742
mp 2114 17672 17743
intro 17744
mp 338 6212 6212
intro 17746
intro 17747
mp 340 6212 17748
intro 17749
dne 17750
mp 324 17751 6212
= 924 142
imp 17753 89
imp 2132 17754
imp 17755 89
= 2133 262
imp 17757 89
all 17758
imp 17759 89
imp 17760 89
imp 2132 17761
imp 17762 89
imp 288 17758
imp 17764 89
= 2910 490
imp 17766 89
imp 2909 17767
imp 17768 89
imp 2127 89
imp 3387 17770
+ 289 5
= 17772 262
imp 17773 89
imp 973 17774
imp 17775 89
= 284 490
imp 17777 89
all 17778
imp 17779 89
+ 2393 17
= 17781 490
imp 17782 89
imp 17780 17783
imp 17784 89
+ 2012 1
= 17786 490
imp 17787 89
imp 2909 17788
imp 17789 89
imp 8127 307
imp 17791 89
imp 17790 17792
imp 17785 17793
= 261 575
imp 17795 89
all 17796
imp 17797 89
+ 2434 127
= 17799 575
imp 17800 89
imp 17798 17801
imp 17802 89
= 6694 575
imp 17804 89
imp 4063 17805
imp 17806 89
= 262 5
imp 3387 89
imp 17808 17809
imp 17810 89
imp 17807 17811
imp 17803 17812
all 17813
= 284 627
imp 17815 89
all 17816
imp 17817 89
+ 4379 17
= 17819 627
imp 17820 89
imp 17818 17821
imp 17822 89
= 13276 627
imp 17824 89
imp 4378 17825
imp 17826 89
= 490 5
imp 17828 307
imp 17829 89
imp 17827 17830
imp 17823 17831
all 17832
all 17833
= 284 1089
imp 17835 89
all 17836
imp 17837 89
* 627 127
+ 17839 17
= 17840 1089
imp 17841 89
imp 17838 17842
imp 17843 89
+ 11944 1
= 17845 1089
imp 17846 89
imp 2788 17847
imp 17848 89
imp 17849 309
imp 17844 17850
all 17851
all 17852
all 17853
= 290 1426
imp 17855 89
imp 288 17856
imp 17857 89
= 300 1426
imp 17859 89
imp 298 17860
imp 17861 89
imp 17862 309
imp 17858 17863
all 17864
all 17865
all 17866
all 17867
spec 316 262 6212
spec 17868 142 17869
spec 17854 127 17870
spec 17834 5 17871
spec 17814 1 17872
spec 17794 17 17873
mp 17776 17874 6212
mp 17765 17875 6212
mp 2127 6212 6212
intro 17877
intro 17878
mp 17771 17876 17879
intro 17880
dne 17881
subst 17769 5 17 17882 6212
intro 17883
mp 288 6212 6212
mp 17757 17885 6212
intro 17886
mp 17765 17884 17887
mp 294 6212 17888
intro 17889
gen 17890
mp 17759 6212 17891
intro 17892
dne 17893
intro 17894
mp 17760 6212 6212
intro 17896
intro 17897
mp 17762 6212 17898
intro 17899
dne 17900
mp 17760 17895 17901
intro 17902
mp 2132 6212 6212
intro 17904
intro 17905
mp 17762 6212 17906
intro 17907
dne 17908
mp 2132 17903 17909
intro 17910
imp 1244 17242
imp 849 17763
imp 17913 89
imp 17912 17914
mp 17913 6212 6212
intro 17916
intro 17917
mp 17915 6212 17918
intro 17919
dne 17920
mp 849 17921 6212
mp 17763 17911 17922
intro 17923
mp 331 6212 6212
intro 17925
intro 17926
mp 333 6212 17927
intro 17928
dne 17929
mp 331 17924 17930
intro 17931
mp 328 6212 6212
intro 17933
intro 17934
mp 333 6212 17935
intro 17936
dne 17937
mp 328 17932 17938
intro 17939
mp 334 17940 6212
mp 17756 6212 17941
intro 17942
gen 17943
mp 336 17752 17944
intro 17945
dne 17946
intro 17947
intro 17948
intro 17949
gen 17950
gen 17951
gen 17952
gen 17953
mp 2108 17745 17954
intro 17955
+ 127 69
+ 0 70
= 17957 17958
imp 17959 89
all 17960
imp 17961 89
imp 17962 89
all 17963
imp 17964 89
spec 2010 1 6212
spec 2009 5 17966
+ 142 69
= 17968 17958
imp 17969 89
all 17970
imp 17971 89
imp 17972 89
all 17973
imp 17974 89
+ 142 70
= 17957 17976
imp 17977 89
all 17978
imp 17979 89
imp 17980 89
all 17981
imp 17982 89
+ 142 163
+ 262 788
= 17984 17985
imp 17986 89
all 17987
imp 17988 89
imp 17989 89
all 17990
imp 17991 89
+ 262 163
+ 17 788
= 17993 17994
imp 17995 89
all 17996
imp 17997 89
imp 17998 89
all 17999
imp 18000 89
= 17984 17994
imp 18002 89
all 18003
imp 18004 89
imp 18005 89
all 18006
imp 18007 89
imp 18001 18008
imp 17992 18009
+ 262 299
= 18011 2054
imp 18012 89
all 18013
imp 18014 89
imp 18015 89
all 18016
imp 18017 89
= 18011 2045
imp 18019 89
all 18020
imp 18021 89
imp 18022 89
all 18023
imp 18024 89
imp 2052 18025
imp 18018 18026
all 18027
spec 2042 1 6212
spec 2041 5 18029
spec 18028 17 18030
spec 18010 0 18031
+ 127 70
= 17968 18033
imp 18034 89
all 18035
imp 18036 89
imp 18037 89
all 18038
imp 18039 89
= 2000 17985
imp 18041 89
all 18042
imp 18043 89
imp 18044 89
all 18045
imp 18046 89
imp 18001 18047
spec 2064 1 6212
spec 2063 17 18049
spec 18048 5 18050
= 70 262
imp 18052 89
all 18053
imp 18054 89
+ 262 6693
+ 17 1841
= 18056 18057
imp 18058 89
all 18059
imp 18060 89
imp 18061 89
all 18062
imp 18063 89
imp 18064 18001
imp 18055 18065
imp 14261 89
all 18067
imp 18068 89
+ 127 13105
+ 17 2337
= 18070 18071
imp 18072 89
all 18073
imp 18074 89
imp 18075 89
all 18076
imp 18077 89
imp 18078 2052
imp 18069 18079
all 18080
spec 2074 1 6212
spec 2073 127 18082
spec 18081 17 18083
spec 18066 5 18084
mp 2084 6212 6212
intro 18086
intro 18087
mp 2086 6212 18088
intro 18089
dne 18090
mp 959 6212 6212
intro 18092
intro 18093
mp 2083 18091 18094
intro 18095
dne 18096
mp 959 18085 18097
mp 2021 18098 6212
mp 18040 18051 18099
mp 17983 18032 18100
spec 2077 1 6212
spec 2076 17 18102
mp 901 6212 6212
intro 18104
intro 18105
mp 2086 6212 18106
intro 18107
dne 18108
mp 901 18103 18109
mp 17975 18101 18110
mp 17965 17967 18111
mp 815 6212 18112
mp 959 6212 18097
imp 2183 901
imp 857 18115
all 18116
imp 18117 89
imp 18055 18118
imp 18119 89
imp 18120 89
imp 16638 18121
mp 18120 6212 6212
intro 18123
intro 18124
mp 18122 6212 18125
intro 18126
dne 18127
mp 18117 6212 6212
intro 18129
intro 18130
mp 18119 18128 18131
intro 18132
dne 18133
spec 18116 1 18134
+ 262 69
= 18136 17958
imp 18137 89
all 18138
imp 18139 89
imp 18140 89
all 18141
imp 18142 89
spec 2009 127 17966
= 18136 17976
imp 18145 89
all 18146
imp 18147 89
imp 18148 89
all 18149
imp 18150 89
+ 490 163
= 18152 17985
imp 18153 89
all 18154
imp 18155 89
imp 18156 89
all 18157
imp 18158 89
= 18152 17994
imp 18160 89
all 18161
imp 18162 89
imp 18163 89
all 18164
imp 18165 89
imp 18001 18166
imp 18159 18167
+ 575 299
= 18169 2054
imp 18170 89
all 18171
imp 18172 89
imp 18173 89
all 18174
imp 18175 89
= 18169 2045
imp 18177 89
all 18178
imp 18179 89
imp 18180 89
all 18181
imp 18182 89
imp 2052 18183
imp 18176 18184
all 18185
spec 2041 127 18029
spec 18186 17 18187
spec 18168 0 18188
+ 262 70
= 17968 18190
imp 18191 89
all 18192
imp 18193 89
imp 18194 89
all 18195
imp 18196 89
spec 18048 127 18050
= 70 490
imp 18199 89
all 18200
imp 18201 89
= 17397 18071
imp 18203 89
all 18204
imp 18205 89
imp 18206 89
all 18207
imp 18208 89
imp 18209 18001
imp 18202 18210
= 788 575
imp 18212 89
all 18213
imp 18214 89
+ 127 11944
+ 17 7788
= 18216 18217
imp 18218 89
all 18219
imp 18220 89
imp 18221 89
all 18222
imp 18223 89
imp 18224 2052
imp 18215 18225
all 18226
spec 2073 142 18082
spec 18227 17 18228
spec 18211 127 18229
mp 857 18230 6212
+ 142 1841
= 18056 18232
imp 18233 89
all 18234
imp 18235 89
imp 18236 89
all 18237
imp 18238 89
+ 490 13105
= 18240 18071
imp 18241 89
all 18242
imp 18243 89
imp 18244 89
all 18245
imp 18246 89
+ 17 13105
+ 490 2337
= 18248 18249
imp 18250 89
all 18251
imp 18252 89
imp 18253 89
all 18254
imp 18255 89
imp 18247 18256
+ 17 11944
= 18258 17418
imp 18259 89
all 18260
imp 18261 89
imp 18262 89
all 18263
imp 18264 89
imp 18224 18265
all 18266
spec 2064 142 6212
spec 18267 127 18268
spec 18257 17 18269
mp 18239 18270 6212
mp 17394 18231 18271
mp 18197 18198 18272
mp 18151 18189 18273
mp 901 18103 6212
mp 17975 18274 18275
mp 18143 18144 18276
mp 959 18135 18277
mp 857 18278 6212
intro 18279
intro 18280
gen 18281
mp 2089 18114 18282
intro 18283
mp 2092 18113 18284
intro 18285
intro 18286
intro 18287
gen 18288
gen 18289
gen 18290
gen 18291
mp 2101 17956 18292
intro 18293
+ 0 1202
= 2044 18295
imp 18296 89
all 18297
imp 18298 89
imp 18299 89
all 18300
imp 18301 89
+ 17 17524
= 18303 2001
imp 18304 89
all 18305
imp 18306 89
spec 18300 0 6212
+ 5 11692
= 18309 17958
spec 18305 1 6212
= 18303 1
+ 0 163
= 1 18313
= 18313 1
+ 0 1457
spec 3 1457 6212
= 18313 2
refl 17958
law 18319
subst 18318 70 1457 16626 18320
subst 18315 18316 1457 18317 18321
subst 18314 17958 1457 18322 18320
subst 11685 1457 17958 18323 16626
subst 306 70 17958 18324 11701
+ 5 0
add0 5
law 18327
= 18303 25
refl 18309
law 18330
subst 18329 11692 0 11694 18331
subst 18312 18326 5 18328 18332
subst 18312 5 17958 18325 18333
mp 18310 18311 18334
intro 18335
mp 18307 18308 18336
intro 18337
mp 18302 6212 18338
intro 18339
gen 18340
mp 1598 6212 18341
intro 18342
dne 18343
intro 18344
gen 18345
gen 18346
mp 2078 18294 18347
intro 18348
+ 127 1841
= 17386 18350
imp 18351 89
all 18352
imp 18353 89
imp 18354 89
all 18355
imp 18356 89
+ 142 2337
= 17397 18358
imp 18359 89
all 18360
imp 18361 89
imp 18362 89
all 18363
imp 18364 89
+ 490 11944
+ 262 7788
= 18366 18367
imp 18368 89
all 18369
imp 18370 89
imp 18371 89
all 18372
imp 18373 89
* 575 329
+ 262 18375
= 18376 18358
imp 18377 89
all 18378
imp 18379 89
spec 18372 69 6212
* 490 69
+ 142 18382
+ 127 13103
= 18383 18384
spec 18378 70 6212
= 18376 1
* 13094 5
+ 142 18388
* 575 127
* 18390 17
+ 262 18391
= 18392 1
+ 262 13094
= 18394 1
= 17386 1
+ 127 13102
* 18390 5
+ 142 18398
= 18399 1
* 1 13087
+ 18401 127
* 575 163
+ 142 18403
= 1 18404
= 18404 1
+ 127 18401
+ 1 142
= 143 18408
spec 15 127 6212
spec 18409 18401 18410
= 18404 143
= 18403 1
* 490 1457
* 575 15990
= 18415 1
* 1 13094
* 5 18390
= 18418 59
* 1 575
= 2337 18420
spec 66 490 6212
spec 18421 17 18422
refl 18417
law 18424
subst 18419 13094 13087 18423 18425
* 13079 17
* 576 1
* 5 2337
= 18428 18429
spec 85 490 16019
spec 18430 17 18431
* 1841 17
* 13105 127
= 18434 674
spec 18421 1 18422
refl 18433
law 18437
subst 18435 1841 13079 18436 18438
= 1 18434
* 11944 1
* 627 59
= 18441 18442
all 18443
spec 86 490 6212
spec 18444 1 18445
spec 13108 17 18446
subst 18440 18433 18414 18447 18438
subst 18416 18433 18427 18439 18448
subst 18416 18427 18417 18432 18449
subst 18416 18417 18401 18426 18450
= 18403 2337
refl 13103
law 18453
subst 18452 70 1457 16626 18454
subst 18413 18414 18401 18451 18455
refl 18384
law 18457
subst 18412 13103 18401 18456 18458
subst 18406 18407 18402 18411 18459
subst 18405 18384 18402 18460 18458
= 18399 143
= 18398 1
* 127 575
* 18464 5
= 18465 1
* 17 13079
* 127 576
= 18468 1
* 1457 490
spec 16982 490 16983
* 70 490
* 163 575
= 18473 18420
refl 18472
law 18475
subst 18474 70 1457 16626 18476
= 1 18473
spec 11910 490 16992
subst 18478 18472 18467 18479 18476
subst 18469 18472 18470 18477 18480
subst 18469 18470 18401 18471 18481
* 127 13105
= 18483 788
refl 13089
law 18485
subst 18484 1841 13079 18436 18486
* 18464 1
* 127 2337
= 18488 18489
spec 13063 490 13064
spec 18490 1 18491
subst 18466 13089 18467 18487 18492
subst 18466 18467 18401 18482 18493
= 18398 64
refl 13102
law 18496
subst 18495 13094 13087 18423 18497
subst 18463 13088 18401 18494 18498
refl 18397
law 18500
subst 18462 13102 18401 18499 18501
subst 18400 18407 18402 18411 18502
subst 18400 18402 18384 18461 18503
+ 142 64
= 17386 18505
= 1 18390
refl 13094
law 18508
subst 18507 13094 262 6212 18509
refl 2014
law 18511
subst 18506 262 13094 18510 18512
subst 18396 18397 18384 18504 18513
subst 18395 2014 18384 18514 6212
+ 262 1457
= 18392 18516
refl 18389
law 18518
subst 18517 13094 262 6212 18519
subst 18393 2013 18384 18515 18520
* 5 13087
+ 18522 142
= 1 18392
+ 142 18522
+ 1 262
= 1419 18526
spec 15 142 6212
spec 18527 18522 18528
= 18392 1419
= 18391 1
* 13087 5
* 18464 17
= 18533 1
* 17 491
* 17 575
* 127 18536
= 18537 1
* 11081 490
spec 13047 490 13048
* 69 490
* 329 575
= 18542 18420
refl 18541
law 18544
subst 18543 69 11081 11084 18545
= 1 18542
spec 13059 490 13065
subst 18547 18541 18535 18548 18545
subst 18538 18541 18539 18546 18549
subst 18538 18539 18522 18540 18550
* 17 6693
* 575 17
* 127 18553
= 18554 788
spec 18421 5 18422
refl 18552
law 18557
subst 18555 6693 491 18556 18558
spec 18490 5 18491
subst 18534 18552 18535 18559 18560
subst 18534 18535 18522 18551 18561
= 18391 1457
refl 18388
law 18564
subst 18563 13094 13087 18423 18565
subst 18531 18532 18522 18562 18566
subst 18530 18388 18522 18567 18519
subst 18393 18525 18523 18529 18568
subst 18524 18389 18523 18569 18519
= 18376 1419
= 18375 1
* 490 11081
* 575 2203
= 18574 1
* 5 13094
* 17 18390
= 18577 70
refl 18576
law 18579
subst 18578 13094 13087 18423 18580
* 491 17
* 18536 1
* 17 2337
= 18583 18584
spec 11911 490 11912
spec 18585 17 18586
* 6693 17
* 18553 127
= 18589 674
refl 18588
law 18591
subst 18590 6693 491 18556 18592
= 1 18589
* 18553 1
* 575 70
= 18595 18596
spec 18444 5 18445
spec 18597 17 18598
subst 18594 18588 18573 18599 18592
subst 18575 18588 18582 18593 18600
subst 18575 18582 18576 18587 18601
subst 18575 18576 18522 18581 18602
= 18375 2337
refl 18382
law 18605
subst 18604 69 11081 11084 18606
subst 18572 18573 18522 18603 18607
refl 18383
law 18609
subst 18571 18382 18522 18608 18610
subst 18387 18525 18523 18529 18611
subst 18387 18523 18389 18570 18612
subst 18387 18389 18384 18521 18613
mp 18385 18386 18614
intro 18615
mp 18380 18381 18616
intro 18617
mp 18374 6212 18618
intro 18619
gen 18620
mp 2017 6212 18621
intro 18622
dne 18623
mp 18365 6212 18624
intro 18625
gen 18626
mp 2020 6212 18627
intro 18628
dne 18629
mp 18357 6212 18630
intro 18631
gen 18632
mp 2068 6212 18633
intro 18634
dne 18635
intro 18636
intro 18637
gen 18638
gen 18639
gen 18640
gen 18641
mp 2075 18349 18642
intro 18643
spec 17392 1 6212
= 2045 2044
spec 17380 5 6212
+ 142 11869
= 1 18648
refl 2044
law 18650
subst 18649 2044 2045 6212 18651
mp 18646 18647 18652
intro 18653
mp 17382 18645 18654
intro 18655
mp 17394 6212 18656
intro 18657
gen 18658
mp 2048 6212 18659
intro 18660
dne 18661
mp 17385 6212 18662
intro 18663
gen 18664
mp 2051 6212 18665
intro 18666
dne 18667
intro 18668
gen 18669
gen 18670
gen 18671
mp 2065 18644 18672
intro 18673
= 18056 18350
imp 18675 89
all 18676
imp 18677 89
imp 18678 89
all 18679
imp 18680 89
= 18240 18358
imp 18682 89
all 18683
imp 18684 89
imp 18685 89
all 18686
imp 18687 89
+ 575 11944
= 18689 18367
imp 18690 89
all 18691
imp 18692 89
imp 18693 89
all 18694
imp 18695 89
+ 627 6270
+ 490 3270
= 18697 18698
imp 18699 89
all 18700
imp 18701 89
imp 18702 89
all 18703
imp 18704 89
* 627 148
+ 575 18706
= 18707 18367
imp 18708 89
all 18709
imp 18710 89
spec 18703 150 6212
* 575 150
+ 490 18713
* 575 25
+ 142 18715
= 18714 18716
spec 18709 25 6212
= 18707 1
+ 490 18390
+ 18720 13105
+ 575 11928
* 627 17
+ 18722 18723
= 18724 1
+ 262 18553
+ 18726 13105
+ 490 17839
+ 18728 18723
= 18729 1
+ 17397 18553
+ 490 18723
+ 18732 17839
= 18733 1
+ 18358 18553
+ 262 11944
+ 18736 17839
= 18737 1
+ 18536 142
+ 18420 18739
* 627 150
+ 262 18741
= 1 18742
= 18742 1
+ 18420 18536
+ 142 18745
* 127 627
+ 628 18747
+ 262 18748
= 18749 1
+ 142 18536
+ 18420 18751
+ 262 18747
+ 628 18753
+ 628 1
= 18754 18755
spec 18527 18536 18528
refl 18752
law 18758
subst 18756 18751 18739 18757 18759
+ 262 18755
+ 628 1419
= 18761 18762
+ 490 8
+ 5 1792
= 18764 18765
all 18766
spec 34 142 6212
spec 18767 18420 18768
spec 18763 18536 18769
subst 18750 18752 18740 18760 18770
= 18742 1419
= 18741 1
* 575 42
+ 5 127
* 627 18775
= 18776 1
+ 2337 18553
+ 11944 17839
= 18779 1
+ 18420 18553
+ 628 17839
= 18782 18755
= 7788 8001
spec 66 575 6212
spec 18784 17 18785
refl 18781
law 18787
subst 18783 18553 18536 18786 18788
+ 1 17839
= 18779 18790
spec 18784 1 18785
refl 18778
law 18793
subst 18791 2337 18420 18792 18794
subst 18780 18781 18745 18789 18795
* 627 8
+ 11944 7788
= 18797 18798
* 1089 8
+ 6270 3270
= 18800 18801
all 18802
spec 74 575 6212
spec 18803 1 18804
spec 18799 17 18805
subst 18777 18778 18745 18796 18806
= 18741 7788
+ 1 127
= 128 18809
spec 15 17 6212
spec 18810 1 18811
refl 18715
law 18813
subst 18808 25 42 18812 18814
subst 18773 18774 18745 18807 18815
refl 18716
law 18817
subst 18772 18715 18745 18816 18818
subst 18744 18746 18740 18771 18819
subst 18743 18716 18740 18820 18818
+ 18420 142
+ 18822 18536
+ 628 262
+ 18824 18747
= 18825 1
+ 18824 1
= 18827 18762
+ 11938 5
+ 18829 1
+ 11938 8
= 18830 18831
all 18832
spec 23 18420 6212
spec 18833 142 18834
spec 18828 18536 18835
subst 18826 18752 18740 18760 18836
+ 18822 18553
+ 18824 17839
= 18839 18827
refl 18838
law 18841
subst 18840 18553 18536 18786 18842
= 18737 18790
= 18736 1
+ 142 18420
spec 18527 18420 18528
= 18736 1419
refl 18358
law 18849
subst 18848 2337 18420 18792 18850
subst 18845 18846 18822 18847 18851
refl 18735
law 18853
subst 18844 18358 18822 18852 18854
subst 18738 18838 18823 18843 18855
subst 18738 18823 18740 18837 18856
subst 18738 18740 18716 18821 18857
= 18733 18790
refl 18731
law 18860
subst 18859 17397 18358 6212 18861
subst 18734 18735 18716 18858 18862
+ 18536 262
+ 576 18864
= 1 18733
+ 576 262
+ 18867 18536
* 17 627
+ 18869 490
+ 18870 18747
= 18871 1
+ 262 18536
+ 576 18873
+ 490 18747
+ 18869 18875
+ 18869 1
= 18876 18877
+ 1 490
= 1792 18879
spec 15 262 6212
spec 18880 18536 18881
refl 18874
law 18883
subst 18878 18873 18864 18882 18884
+ 18870 1
+ 18869 1792
= 18886 18887
* 127 1089
+ 18889 5
+ 18890 1
+ 18889 8
= 18891 18892
all 18893
spec 23 576 6212
spec 18894 262 18895
spec 18888 18536 18896
subst 18872 18874 18865 18885 18897
+ 18867 18553
+ 18870 17839
= 18900 18886
refl 18899
law 18902
subst 18901 18553 18536 18786 18903
= 18732 1
+ 262 576
spec 18880 576 18881
= 18732 1792
spec 18784 5 18785
refl 17397
law 18910
subst 18908 13105 576 18909 18911
subst 18905 18906 18867 18907 18912
subst 18859 17397 18867 18913 18861
subst 18734 18899 18868 18904 18914
subst 18734 18868 18865 18898 18915
subst 18866 18731 18865 18916 18861
+ 18864 576
+ 18747 490
+ 18919 18869
= 18920 1
+ 18536 18867
+ 18747 18877
+ 18747 1
+ 18869 18924
= 18923 18925
* 142 1089
+ 18927 8
+ 18927 1
+ 5 18929
= 18928 18930
all 18931
spec 34 18536 6212
spec 18932 576 18933
spec 18926 262 18934
+ 18536 18906
+ 490 18869
+ 18747 18937
= 18938 18924
refl 18936
law 18940
subst 18939 18906 18867 18907 18941
+ 18919 1
+ 18747 1792
= 18943 18944
+ 18927 5
+ 18946 1
= 18947 18928
all 18948
spec 23 18536 6212
spec 18949 262 18950
spec 18945 576 18951
subst 18921 18936 18922 18942 18952
subst 18921 18922 18865 18935 18953
+ 18864 13105
+ 18919 18723
= 18956 18943
refl 18955
law 18958
subst 18957 13105 576 18909 18959
+ 1 18723
= 18729 18961
= 18728 1
= 18728 1792
refl 18726
law 18965
subst 18964 18553 18536 18786 18966
subst 18963 18873 18864 18882 18967
refl 18727
law 18969
subst 18962 18726 18864 18968 18970
subst 18730 18955 18918 18960 18971
subst 18730 18918 18865 18954 18972
subst 18730 18865 18731 18917 18973
subst 18730 18731 18716 18863 18974
= 18724 18961
refl 18721
law 18977
subst 18976 18720 18726 6212 18978
subst 18725 18727 18716 18975 18979
+ 18464 490
+ 576 18981
= 1 18724
+ 18981 576
+ 11898 575
+ 18985 18869
= 18986 1
+ 576 490
+ 18464 18988
+ 11898 18877
+ 11898 1
+ 18869 18991
= 18990 18992
* 262 1089
+ 18994 8
+ 18994 1
+ 5 18996
= 18995 18997
all 18998
spec 34 18464 6212
spec 18999 576 19000
spec 18993 490 19001
+ 490 576
+ 18464 19003
+ 575 18869
+ 11898 19005
= 19006 18991
+ 1 575
= 2293 19008
spec 15 490 6212
spec 19009 576 19010
refl 19004
law 19012
subst 19007 19003 18988 19011 19013
+ 18985 1
+ 11898 2293
= 19015 19016
+ 18994 5
+ 19018 1
= 19019 18995
all 19020
spec 23 18464 6212
spec 19021 490 19022
spec 19017 576 19023
subst 18987 19004 18989 19014 19024
subst 18987 18989 18982 19002 19025
+ 18981 13105
+ 18985 18723
= 19028 19015
refl 19027
law 19030
subst 19029 13105 576 18909 19031
= 18722 1
+ 490 18464
spec 19009 18464 19010
= 18722 2293
spec 18784 127 18785
refl 18720
law 19038
subst 19036 18390 18464 19037 19039
subst 19033 19034 18981 19035 19040
subst 18976 18720 18981 19041 18978
subst 18725 19027 18984 19032 19042
subst 18725 18984 18982 19026 19043
subst 18983 18721 18982 19044 18978
+ 576 18464
+ 490 19046
+ 18869 11898
+ 575 19048
= 19049 1
+ 576 19034
+ 575 11898
+ 18869 19052
= 19053 18877
refl 19051
law 19055
subst 19054 19034 18981 19035 19056
+ 575 18877
+ 18869 2293
= 19058 19059
+ 627 8
+ 5 10434
= 19061 19062
all 19063
spec 34 490 6212
spec 19064 576 19065
spec 19060 18464 19066
subst 19050 19051 18982 19057 19067
= 18707 2293
= 18706 1
* 575 18775
+ 17 142
* 627 19072
= 19073 1
+ 13105 18390
+ 18723 11928
= 19076 1
+ 576 18390
+ 18869 11928
= 19079 18877
refl 19078
law 19081
subst 19080 18390 18464 19037 19082
+ 1 11928
= 19076 19084
refl 19075
law 19086
subst 19085 13105 576 18909 19087
subst 19077 19078 19046 19083 19088
* 627 25
+ 18723 7788
= 19090 19091
spec 18803 5 18804
spec 19092 127 19093
subst 19074 19075 19046 19089 19094
= 18706 7788
spec 18409 5 18410
refl 18713
law 19098
subst 19096 150 18775 19097 19099
subst 19070 19071 19046 19095 19100
refl 18714
law 19102
subst 19069 18713 19046 19101 19103
subst 18719 19047 18982 19068 19104
subst 18719 18982 18721 19045 19105
subst 18719 18721 18716 18980 19106
mp 18717 18718 19107
intro 19108
mp 18711 18712 19109
intro 19110
mp 18705 6212 19111
intro 19112
gen 19113
mp 18361 6212 19114
intro 19115
dne 19116
mp 18696 6212 19117
intro 19118
gen 19119
mp 18364 6212 19120
intro 19121
dne 19122
mp 18688 6212 19123
intro 19124
gen 19125
mp 2017 6212 19126
intro 19127
dne 19128
mp 18681 6212 19129
intro 19130
gen 19131
mp 2020 6212 19132
intro 19133
dne 19134
intro 19135
intro 19136
gen 19137
gen 19138
gen 19139
gen 19140
mp 2043 18674 19141
intro 19142
+ 127 161
= 1202 19144
imp 19145 89
all 19146
imp 19147 89
= 1202 161
imp 19149 89
all 19150
imp 19151 89
+ 142 5
= 1469 19153
imp 19154 89
all 19155
imp 19156 89
= 1469 142
imp 19158 89
all 19159
imp 19160 89
imp 19157 19161
imp 1555 19162
= 1841 18
imp 19164 89
all 19165
imp 19166 89
= 1841 17
imp 19168 89
all 19169
imp 19170 89
imp 19167 19171
imp 1882 19172
all 19173
spec 1998 127 6212
spec 19174 17 19175
spec 19163 163 19176
= 163 163
spec 19150 5 6212
refl 163
law 19180
mp 19178 19179 19181
intro 19182
mp 19152 19177 19183
= 788 2000
spec 19146 1 6212
= 299 1
= 1 19144
refl 2000
law 19189
subst 19188 2000 2001 6212 19190
+ 0 299
= 1 19192
= 19192 1
+ 0 674
spec 3 674 6212
= 19192 2
refl 2001
law 19198
subst 19197 788 674 16061 19199
subst 19194 19195 674 19196 19200
subst 19193 2001 674 19201 19199
subst 19187 674 2001 19202 16061
subst 19187 2001 2000 19191 19203
mp 19185 19186 19204
intro 19205
mp 19148 19184 19206
mp 2069 6212 19207
intro 19208
gen 19209
mp 2004 6212 19210
intro 19211
dne 19212
mp 792 6212 19213
intro 19214
gen 19215
mp 2007 6212 19216
intro 19217
dne 19218
intro 19219
gen 19220
gen 19221
mp 2011 19143 19222
intro 19223
+ 5 17
= 788 19225
imp 19226 89
all 19227
imp 19228 89
= 1202 17
imp 19230 89
all 19231
imp 19232 89
= 1202 18
imp 19234 89
all 19235
imp 19236 89
imp 19237 1206
imp 19233 19238
= 1469 18
imp 19240 89
all 19241
imp 19242 89
imp 19243 1555
imp 1473 19244
all 19245
spec 1993 17 6212
spec 19246 1 19247
spec 19239 5 19248
mp 1261 19249 6212
spec 17647 1 17648
subst 1206 8 13 19251 6212
mp 19229 19250 19252
intro 19253
intro 19254
gen 19255
gen 19256
gen 19257
mp 1999 19224 19258
intro 19259
= 1202 2390
imp 19261 89
all 19262
= 1469 127
imp 19264 89
all 19265
imp 19266 89
+ 14864 1
= 19268 142
imp 19269 89
all 19270
imp 19271 89
subst 1312 17 0 6212 10884
spec 102 142 6212
subst 1882 0 17 19273 19274
intro 19275
= 128 0
imp 19277 89
all 19278
imp 19279 89
spec 1916 17 6212
+ 127 142
+ 19282 1
+ 0 142
= 19283 19284
imp 19285 89
all 19286
imp 19287 89
+ 19153 1
+ 0 5
= 19289 19290
imp 19291 89
all 19292
imp 19293 89
= 143 0
imp 19295 89
all 19296
imp 19297 89
imp 19294 19298
+ 941 1
= 19300 18
imp 19301 89
all 19302
imp 19303 89
imp 19304 11653
all 19305
spec 181 17 6212
spec 19306 0 19307
spec 19299 127 19308
= 19268 19284
imp 19310 89
all 19311
imp 19312 89
= 19283 14864
imp 19314 89
all 19315
imp 19316 89
+ 142 262
+ 19318 1
= 19319 14976
imp 19320 89
all 19321
imp 19322 89
+ 14976 1
= 19324 5
imp 19325 89
all 19326
imp 19327 89
= 19319 5
imp 19329 89
all 19330
imp 19331 89
imp 19328 19332
imp 19323 19333
+ 0 127
+ 262 490
+ 19336 1
= 19337 17
imp 19338 89
all 19339
imp 19340 89
= 19337 5
imp 19342 89
all 19343
imp 19344 89
imp 123 19345
imp 19341 19346
all 19347
+ 17 127
spec 140 19349 6212
spec 19348 2390 19350
spec 19334 19335 19351
= 19349 2390
= 19282 1
imp 19354 19332
spec 125 19349 6212
spec 19355 2390 19356
spec 18409 17 18410
refl 2390
law 19359
subst 14865 2390 19349 19358 19360
mp 19353 19357 19361
mp 19317 19352 19362
= 143 19284
imp 19364 89
all 19365
imp 19366 89
= 19324 262
imp 19368 89
all 19369
imp 19370 89
imp 11657 19328
imp 19371 19372
+ 490 262
+ 19374 1
= 19375 17
imp 19376 89
all 19377
imp 19378 89
= 19375 5
imp 19380 89
all 19381
imp 19382 89
imp 123 19383
imp 19379 19384
all 19385
spec 140 2390 6212
spec 19386 127 19387
spec 19373 19335 19388
mp 19272 19389 6212
= 127 19335
imp 4172 11657
spec 125 127 6212
spec 19392 19335 19393
= 1 19284
spec 3 127 6212
refl 19335
law 19397
subst 19395 19335 127 19396 19398
mp 19391 19394 19399
mp 19367 19390 19400
mp 19313 19363 19401
mp 19288 19309 19402
mp 19280 19281 19403
mp 318 19276 19404
intro 19405
= 17786 142
imp 19407 89
all 19408
imp 19409 89
= 19268 2012
imp 19411 89
all 19412
imp 19413 89
= 19324 13094
imp 19415 89
all 19416
imp 19417 89
+ 13094 1
= 19419 5
imp 19420 89
all 19421
imp 19422 89
imp 19423 19328
imp 19418 19424
spec 19386 1202 19387
spec 19425 127 19426
= 2390 1202
= 14864 1
imp 19429 19328
spec 125 2390 6212
spec 19430 1202 19431
= 1 2012
refl 1202
law 19434
subst 19433 1202 2390 6212 19435
mp 19428 19432 19436
mp 19414 19427 19437
= 17577 142
imp 19439 89
all 19440
imp 19441 89
= 17786 11869
imp 19443 89
all 19444
imp 19445 89
= 19419 11892
imp 19447 89
all 19448
imp 19449 89
+ 11892 1
= 19451 5
imp 19452 89
all 19453
imp 19454 89
imp 19455 19423
imp 19450 19456
+ 18390 1
= 19458 17
imp 19459 89
all 19460
imp 19461 89
= 19458 5
imp 19463 89
all 19464
imp 19465 89
imp 123 19466
imp 19462 19467
all 19468
spec 140 1202 6212
spec 19469 299 19470
spec 19457 127 19471
= 1419 262
imp 19473 89
all 19474
imp 19475 89
= 1792 490
imp 19477 89
all 19478
imp 19479 89
= 19419 6693
imp 19481 89
all 19482
imp 19483 89
imp 123 19484
imp 19480 19485
= 2293 575
imp 19487 89
all 19488
imp 19489 89
+ 18553 1
= 19491 13105
imp 19492 89
all 19493
imp 19494 89
imp 123 19495
imp 19490 19496
all 19497
= 10434 127
imp 19499 89
all 19500
imp 19501 89
+ 18723 1
= 19503 163
imp 19504 89
all 19505
imp 19506 89
imp 123 19507
imp 19502 19508
all 19509
all 19510
spec 172 142 6212
spec 19511 142 19512
spec 19498 1 19513
spec 19486 5 19514
spec 107 142 6212
mp 19476 19515 19516
imp 819 811
spec 221 5 6212
spec 19518 1 19519
mp 215 19520 6212
mp 219 19517 19521
mp 19446 19472 19522
= 299 127
= 11869 1
imp 19525 19455
spec 125 299 6212
spec 19526 127 19527
mp 19524 19528 6212
mp 19442 19523 19529
mp 19410 19438 19530
mp 19272 19406 19531
mp 19267 6212 19532
intro 19533
= 1841 142
imp 19535 89
all 19536
imp 19537 89
spec 19536 1 6212
= 17378 14864
+ 1 6693
= 19541 18408
= 6693 142
imp 19542 19543
+ 1 18553
= 19545 13
= 18553 5
imp 19546 19547
all 19548
spec 46 1469 6212
spec 19549 127 19550
spec 19544 142 19551
= 18056 1
+ 11869 1469
+ 11892 6693
= 19555 1
* 262 25
* 490 150
= 19558 1
= 19558 1841
refl 19557
law 19561
subst 19560 25 5 6212 19562
subst 19559 2012 14864 6212 19563
= 1 19558
* 490 128
+ 11892 1841
= 19566 19567
* 575 8
+ 13105 2337
= 19569 19570
all 19571
spec 74 262 6212
spec 19572 17 19573
spec 19568 1 19574
subst 19565 19557 19554 19575 19562
subst 19556 19557 14864 19564 19576
= 18056 19541
= 1 11892
refl 11869
law 19580
subst 19579 11869 142 6212 19581
refl 17378
law 19583
subst 19578 142 11869 19582 19584
subst 19553 19554 14864 19577 19585
mp 19540 19552 19586
mp 19264 19539 19587
intro 19588
mp 19538 6212 19589
intro 19590
gen 19591
mp 122 6212 19592
intro 19593
dne 19594
mp 19267 6212 19595
intro 19596
mp 215 19534 19597
intro 19598
dne 19599
mp 19267 6212 19600
intro 19601
gen 19602
mp 19263 6212 19603
intro 19604
dne 19605
mp 19233 6212 19606
intro 19607
gen 19608
mp 791 6212 19609
intro 19610
dne 19611
intro 19612
intro 19613
gen 19614
gen 19615
gen 19616
mp 1994 19260 19617
intro 19618
mp 1969 6212 6212
intro 19620
intro 19621
mp 1971 6212 19622
intro 19623
dne 19624
mp 815 6212 6212
intro 19626
intro 19627
mp 1968 19625 19628
intro 19629
dne 19630
mp 815 6212 19631
mp 1971 6212 18106
intro 19633
dne 19634
mp 901 6212 19635
imp 959 901
imp 857 19637
all 19638
imp 19639 89
imp 16520 19640
imp 19641 89
imp 19642 89
imp 16638 19643
mp 19642 6212 6212
intro 19645
intro 19646
mp 19644 6212 19647
intro 19648
dne 19649
mp 19639 6212 6212
intro 19651
intro 19652
mp 19641 19650 19653
intro 19654
dne 19655
spec 19638 1 19656
mp 959 19657 6212
mp 901 19658 6212
intro 19659
intro 19660
gen 19661
mp 1975 19636 19662
intro 19663
mp 1978 19632 19664
intro 19665
intro 19666
gen 19667
gen 19668
gen 19669
mp 1985 19619 19670
intro 19671
imp 3163 89
all 19673
imp 19674 89
imp 250 19675
spec 1300 5 6212
spec 19676 1 19677
mp 250 19678 11682
imp 1940 89
all 19680
imp 19681 89
imp 17574 89
all 19683
imp 19684 89
spec 19683 1 6212
imp 334 17574
imp 304 17600
all 19688
imp 17693 17626
all 19690
all 19691
spec 1944 127 6212
spec 19692 17 19693
spec 19689 5 19694
spec 19687 1 19695
mp 369 19696 6212
mp 1940 19686 19697
intro 19698
mp 19685 6212 19699
intro 19700
gen 19701
mp 1294 6212 19702
intro 19703
dne 19704
mp 19682 6212 19705
intro 19706
gen 19707
mp 1297 19679 19708
intro 19709
dne 19710
mp 1961 6212 19711
intro 19712
= 5 5
imp 206 19714
+ 59 17
= 19716 17
imp 19717 89
all 19718
imp 19719 89
imp 19720 89
imp 201 19721
imp 19722 89
imp 250 19723
imp 19724 89
imp 19715 19725
imp 19726 89
spec 1959 5 6212
intro 10588
mp 19715 6212 19729
mp 250 11492 6212
mp 10429 19731 11505
intro 19732
dne 19733
intro 19734
mp 19724 19730 19735
intro 19736
mp 19727 19728 19737
intro 19738
mp 1961 6212 19739
intro 19740
mp 207 19713 19741
intro 19742
dne 19743
gen 19744
gen 19745
mp 1963 19672 19746
intro 19747
spec 10431 17 10432
= 246 183
imp 19750 89
all 19751
imp 19752 89
imp 201 250
imp 19753 19754
spec 7981 208 7982
spec 19755 17 19756
imp 112 545
spec 190 0 6212
spec 19758 1 19759
mp 112 19760 11675
mp 545 19757 19761
mp 368 6212 17197
intro 19763
dne 19764
mp 364 19762 19765
mp 324 19749 19766
mp 17181 19767 19273
intro 19768
dne 19769
intro 19770
mp 1928 6212 19771
mp 364 6212 19765
spec 1931 5 6212
mp 368 6212 17708
intro 19775
dne 19776
mp 366 19774 19777
intro 19778
mp 1933 19773 19779
intro 19780
intro 19781
mp 1937 19772 19782
intro 19783
intro 19784
gen 19785
gen 19786
gen 19787
gen 19788
mp 1945 19748 19789
intro 19790
mp 102 6212 16939
spec 92 1 6212
mp 92 6212 19793
intro 6212
intro 19795
gen 19796
mp 1920 19794 19797
intro 19798
mp 1923 19792 19799
intro 19800
gen 19801
mp 1927 19791 19802
intro 19803
spec 229 1 6212
spec 228 0 19805
mp 1915 19806 6212
mp 112 19807 11675
intro 19808
gen 19809
mp 1917 19804 19810
intro 19811
imp 2368 2331
imp 19813 89
imp 19814 89
all 19815
imp 19816 89
imp 19817 2345
imp 19818 89
imp 19819 89
imp 2494 19820
imp 19821 89
imp 19822 89
imp 2354 19823
imp 19824 89
imp 2297 1320
imp 3298 4094
imp 19827 89
imp 19828 89
imp 485 19829
imp 19830 89
imp 19831 89
all 19832
imp 19833 89
imp 19834 89
all 19835
imp 19836 89
imp 19837 1545
imp 19838 89
imp 19839 89
all 19840
imp 19841 89
imp 19842 2502
imp 19843 89
imp 19844 89
imp 4055 19845
imp 19846 89
imp 19847 89
imp 19826 19848
imp 19849 89
= 17 142
imp 19850 19851
imp 19825 19852
imp 14463 16208
imp 19854 89
imp 19855 89
all 19856
imp 19857 89
= 7788 127
imp 19859 89
all 19860
imp 19861 89
imp 19862 89
imp 10517 19863
imp 3222 19864
imp 19865 89
imp 19858 19866
imp 19867 89
imp 19868 89
imp 14449 19869
imp 19870 89
imp 19871 89
imp 14448 19872
imp 19873 89
imp 11197 10511
imp 19875 89
imp 19876 89
all 19877
imp 19878 89
imp 19879 14471
imp 19880 89
imp 19881 89
imp 10783 19882
imp 19883 89
imp 19884 89
imp 11186 19885
imp 19886 89
imp 19887 305
imp 19874 19888
all 19889
imp 10732 3524
imp 19891 89
imp 19892 89
all 19893
imp 19894 89
imp 19895 14518
imp 19896 89
imp 19897 89
imp 14563 19898
imp 19899 89
imp 19900 89
imp 10782 19901
imp 19902 89
imp 19903 8127
imp 15088 19904
all 19905
all 19906
= 674 1089
imp 19908 89
imp 3596 19909
imp 19910 89
imp 19911 89
all 19912
imp 19913 89
= 3531 127
imp 19915 89
all 19916
imp 19917 89
imp 19918 89
imp 3993 19919
imp 2608 19920
imp 19921 89
imp 19914 19922
imp 19923 89
imp 19924 89
imp 4911 19925
imp 19926 89
imp 19927 89
imp 3582 19928
imp 19929 89
imp 8089 305
imp 19930 19931
all 19932
all 19933
all 19934
imp 2938 1831
imp 19936 89
imp 19937 89
all 19938
imp 19939 89
= 2697 127
imp 19941 89
all 19942
imp 19943 89
imp 19944 89
imp 1363 19945
imp 2695 19946
imp 19947 89
imp 19940 19948
imp 19949 89
imp 19950 89
imp 1798 19951
imp 19952 89
imp 19953 89
imp 2922 19954
imp 19955 89
imp 14657 305
imp 19956 19957
all 19958
all 19959
all 19960
all 19961
spec 1901 262 6212
spec 19962 142 19963
spec 19935 5 19964
spec 19907 1 19965
spec 19890 127 19966
spec 19853 17 19967
mp 1894 19968 6212
mp 1857 19969 6212
mp 17537 6212 19970
intro 19971
gen 19972
mp 1904 6212 19973
intro 19974
dne 19975
intro 19976
gen 19977
intro 19978
gen 19979
gen 19980
gen 19981
gen 19982
mp 1912 19812 19983
intro 19984
imp 1796 89
= 8 262
imp 19987 89
all 19988
imp 19989 89
imp 19990 4172
imp 11657 19991
spec 229 127 6212
spec 19992 5 19993
imp 1829 2183
all 19995
imp 19996 1729
imp 1729 19996
imp 19998 89
imp 19997 19999
imp 1873 1356
all 20001
imp 2368 1544
all 20003
imp 19837 2561
all 20005
= 1419 127
imp 20007 89
all 20008
imp 20009 89
imp 20006 20010
imp 20010 20006
imp 20012 89
imp 20011 20013
imp 20014 89
imp 2378 20015
imp 20004 20016
imp 1551 20017
imp 2281 20018
imp 11197 10510
all 20020
imp 4023 3437
all 20022
all 20023
imp 20024 4410
imp 20025 89
imp 20026 89
imp 485 20027
imp 20028 89
imp 20029 89
all 20030
imp 20031 89
imp 20032 89
all 20033
imp 20034 89
imp 20035 2285
all 20036
= 1792 17
imp 20038 89
all 20039
imp 20040 89
imp 20037 20041
imp 20041 20037
imp 20043 89
imp 20042 20044
imp 20045 89
imp 10460 20046
imp 20021 20047
imp 10517 20048
imp 3222 20049
all 20050
imp 10732 1190
all 20052
imp 3256 959
all 20054
= 2293 17
imp 20056 89
all 20057
imp 20058 89
imp 20055 20059
imp 20059 20055
imp 20061 89
imp 20060 20062
imp 20063 89
imp 3275 20064
imp 20053 20065
imp 1201 20066
imp 3268 20067
all 20068
all 20069
imp 8073 1190
all 20071
imp 3596 959
all 20073
imp 20074 1729
imp 1729 20074
imp 20076 89
imp 20075 20077
imp 20078 89
imp 3536 20079
imp 20072 20080
imp 1201 20081
imp 2608 20082
all 20083
all 20084
all 20085
spec 1742 262 6212
spec 20086 127 20087
spec 20070 142 20088
spec 20051 5 20089
spec 20019 1 20090
= 2293 5
imp 20092 89
all 20093
imp 20094 89
imp 20095 89
imp 20096 4063
spec 258 262 6212
spec 20097 51 20098
mp 19986 20099 6212
mp 1840 20091 20100
mp 1363 20101 6212
imp 2510 20004
imp 19887 20021
all 20104
imp 10732 1191
imp 20106 89
imp 20107 89
all 20108
imp 20109 89
imp 1201 3275
imp 3268 20111
imp 20112 89
imp 20110 20113
imp 20114 89
imp 20115 89
imp 320 20116
imp 20117 89
imp 20118 89
imp 10782 20119
imp 20120 89
imp 20121 20053
all 20122
all 20123
spec 1748 262 6212
spec 20124 142 20125
spec 20105 5 20126
spec 20103 1 20127
mp 1894 20128 6212
mp 20002 20102 20129
imp 2510 2501
imp 19887 14470
all 20132
imp 20121 20112
all 20134
all 20135
spec 1753 262 6212
spec 20136 142 20137
spec 20133 5 20138
spec 20131 1 20139
mp 1894 20140 6212
mp 1840 20141 20100
mp 1363 20142 6212
mp 1883 20130 20143
mp 19997 6212 6212
intro 20145
intro 20146
mp 20000 20144 20147
intro 20148
dne 20149
imp 19850 20006
imp 11197 2285
all 20152
imp 19887 20153
all 20154
imp 10732 959
all 20156
imp 20121 20157
all 20158
all 20159
spec 1760 262 6212
spec 20160 142 20161
spec 20155 127 20162
spec 20151 17 20163
mp 1857 20164 6212
mp 19996 20150 20165
mp 1729 19994 20166
imp 1873 2183
all 20168
imp 20169 17053
imp 17053 20169
imp 20171 89
imp 20170 20172
imp 1829 1830
all 20174
imp 19837 1544
all 20176
imp 2368 2561
all 20178
= 128 262
imp 20180 89
all 20181
imp 20182 89
imp 20179 20183
imp 20183 20179
imp 20185 89
imp 20184 20186
imp 20187 89
imp 2378 20188
imp 20177 20189
imp 1551 20190
imp 2281 20191
imp 14463 2285
all 20193
imp 20194 1729
imp 1729 20194
imp 20196 89
imp 20195 20197
imp 20198 89
imp 10460 20199
imp 20021 20200
imp 10517 20201
imp 3222 20202
all 20203
imp 15065 959
all 20205
imp 20206 11653
imp 11653 20206
imp 20208 89
imp 20207 20209
imp 20210 89
imp 3275 20211
imp 20053 20212
imp 1201 20213
imp 3268 20214
all 20215
all 20216
spec 20086 5 20087
spec 20217 142 20218
spec 20204 127 20219
spec 20192 17 20220
mp 1840 20221 20100
mp 1363 20222 6212
imp 19850 20177
spec 20105 127 20126
spec 20224 17 20225
mp 1857 20226 6212
mp 20175 20223 20227
imp 19850 2501
spec 20133 127 20138
spec 20229 17 20230
mp 1857 20231 6212
mp 1840 20232 20100
mp 1363 20233 6212
mp 1846 20228 20234
mp 20170 6212 6212
intro 20236
intro 20237
mp 20173 20235 20238
intro 20239
dne 20240
imp 2510 20179
spec 20155 5 20162
spec 20242 1 20243
mp 1894 20244 6212
mp 20169 20241 20245
mp 17053 20167 20246
mp 305 6212 20247
intro 20248
imp 1873 1765
imp 20250 89
imp 20251 89
all 20252
imp 20253 89
imp 1771 1883
imp 1840 20255
imp 20256 89
imp 20254 20257
imp 20258 89
imp 20259 89
imp 1763 20260
imp 20261 89
imp 20262 89
imp 1858 20263
imp 20264 89
imp 1762 318
imp 2368 1765
imp 20267 89
imp 20268 89
all 20269
imp 20270 89
imp 1771 2378
imp 2281 20272
imp 20273 89
imp 20271 20274
imp 20275 89
imp 20276 89
imp 20266 20277
imp 20278 89
imp 20279 89
imp 2354 20280
imp 20281 89
imp 20282 318
imp 11197 1765
imp 20284 89
imp 20285 89
all 20286
imp 20287 89
imp 1771 10460
imp 3222 20289
imp 20290 89
imp 20288 20291
imp 20292 89
imp 20293 89
imp 1763 20294
imp 20295 89
imp 20296 89
imp 11186 20297
imp 20298 89
imp 20299 319
all 20300
spec 1785 262 6212
spec 20301 5 20302
spec 20283 1 20303
imp 206 318
= 1457 5
imp 20306 89
imp 2368 20307
imp 20308 89
imp 20309 89
all 20310
imp 20311 89
imp 207 2342
imp 2281 20313
imp 20314 89
imp 20312 20315
imp 20316 89
imp 20317 89
imp 20305 20318
imp 20319 89
imp 20320 89
imp 2354 20321
imp 20322 89
subst 20323 142 0 6212 6212
mp 20265 20304 20324
subst 1232 5 0 20325 10588
imp 1762 1244
imp 16934 89
imp 1829 20328
imp 20329 89
imp 20330 89
all 20331
imp 20332 89
imp 1771 1846
imp 1840 20334
imp 20335 89
imp 20333 20336
imp 20337 89
imp 20338 89
imp 20327 20339
imp 20340 89
imp 20341 89
imp 1797 20342
imp 20343 89
imp 1762 1320
imp 19837 1765
imp 20346 89
imp 20347 89
all 20348
imp 20349 89
imp 20350 20274
imp 20351 89
imp 20352 89
imp 20345 20353
imp 20354 89
imp 20355 89
imp 19826 20356
imp 20357 89
imp 20358 1320
spec 20301 127 20302
spec 20359 17 20360
imp 206 1320
= 8173 5
imp 20363 89
imp 19837 20364
imp 20365 89
imp 20366 89
all 20367
imp 20368 89
= 2337 142
imp 20370 89
all 20371
imp 20372 89
imp 20373 89
imp 207 20374
imp 2281 20375
imp 20376 89
imp 20369 20377
imp 20378 89
imp 20379 89
imp 20362 20380
imp 20381 89
imp 20382 89
imp 19826 20383
imp 20384 89
subst 20385 142 0 6212 6212
mp 20344 20361 20386
subst 4172 0 5 20326 20387
mp 305 6212 20388
intro 20389
mp 1363 20249 20390
intro 20391
dne 20392
mp 305 6212 20393
intro 20394
imp 2510 2354
imp 19887 11186
all 20397
imp 20121 10782
all 20399
all 20400
spec 1790 262 6212
spec 20401 142 20402
spec 20398 5 20403
spec 20396 1 20404
mp 1894 20405 6212
mp 1796 20406 6212
subst 1232 5 0 20407 10588
imp 19850 19826
spec 20398 127 20403
spec 20409 17 20410
mp 1857 20411 6212
mp 1796 20412 6212
subst 4172 0 5 20408 20413
mp 305 6212 20414
intro 20415
mp 19986 20395 20416
intro 20417
dne 20418
intro 20419
intro 20420
gen 20421
gen 20422
gen 20423
gen 20424
gen 20425
gen 20426
mp 1902 19985 20427
intro 20428
mp 1158 6212 6212
intro 20430
mp 1209 6212 6212
intro 20432
intro 20433
mp 1211 6212 20434
intro 20435
dne 20436
mp 1209 20431 20437
intro 20438
mp 1196 6212 6212
intro 20440
intro 20441
mp 1211 6212 20442
intro 20443
dne 20444
mp 1196 20439 20445
intro 20446
mp 1212 6212 6212
intro 20448
intro 20449
mp 1214 6212 20450
intro 20451
dne 20452
mp 1212 20447 20453
intro 20454
mp 320 6212 6212
intro 20456
intro 20457
mp 1214 6212 20458
intro 20459
dne 20460
mp 320 20455 20461
intro 20462
mp 1215 6212 6212
intro 20464
intro 20465
mp 1217 6212 20466
intro 20467
dne 20468
mp 1215 20463 20469
intro 20470
mp 1159 6212 6212
intro 20472
intro 20473
mp 1217 6212 20474
intro 20475
dne 20476
mp 1159 20471 20477
intro 20478
mp 1218 20479 6212
intro 20480
intro 20481
gen 20482
gen 20483
gen 20484
gen 20485
mp 1791 20429 20486
intro 20487
mp 1762 6212 11678
intro 20489
mp 1773 6212 6212
intro 20491
intro 20492
mp 1775 6212 20493
intro 20494
dne 20495
mp 1773 20490 20496
intro 20497
mp 1770 6212 6212
intro 20499
intro 20500
mp 1775 6212 20501
intro 20502
dne 20503
mp 1770 20498 20504
intro 20505
mp 1776 6212 6212
intro 20507
intro 20508
mp 1778 6212 20509
intro 20510
dne 20511
mp 1776 20506 20512
intro 20513
mp 1763 6212 6212
intro 20515
intro 20516
mp 1778 6212 20517
intro 20518
dne 20519
mp 1763 20514 20520
intro 20521
mp 1779 6212 6212
intro 20523
intro 20524
mp 1781 6212 20525
intro 20526
dne 20527
mp 1779 20522 20528
intro 20529
mp 1243 6212 6212
intro 20531
intro 20532
mp 1781 6212 20533
intro 20534
dne 20535
mp 1243 20530 20536
intro 20537
mp 1782 20538 6212
intro 20539
gen 20540
gen 20541
gen 20542
mp 1786 20488 20543
intro 20544
spec 957 5 6212
imp 1456 1458
imp 1857 20547
imp 19837 2331
imp 20549 89
imp 20550 89
all 20551
imp 20552 89
imp 20553 2345
imp 20554 89
imp 20555 89
imp 4055 20556
imp 20557 89
imp 20558 89
imp 19826 20559
imp 20560 89
imp 1829 1356
imp 20561 20562
all 20563
imp 14830 15031
imp 20565 89
imp 20566 89
all 20567
imp 20568 89
imp 20569 15044
imp 20570 89
imp 20571 89
imp 10498 20572
imp 20573 89
imp 20574 89
imp 14816 20575
imp 20576 89
imp 2528 1544
imp 20577 20578
all 20579
all 20580
imp 10509 1459
imp 20582 89
imp 20583 89
all 20584
imp 20585 89
= 3270 17
imp 20587 89
all 20588
imp 20589 89
imp 20590 89
imp 1257 20591
imp 3268 20592
imp 20593 89
imp 20586 20594
imp 20595 89
imp 20596 89
imp 1425 20597
imp 20598 89
imp 20599 89
imp 10497 20600
imp 20601 89
imp 11197 1190
imp 20602 20603
all 20604
all 20605
all 20606
spec 1491 142 6212
spec 20607 127 20608
spec 20581 17 20609
spec 20564 5 20610
spec 20548 1 20611
mp 1485 20612 6212
mp 1189 20613 6212
mp 1190 20546 20614
intro 20615
intro 20616
gen 20617
intro 20618
gen 20619
gen 20620
gen 20621
gen 20622
mp 1761 20545 20623
intro 20624
mp 1201 11224 6212
intro 20626
mp 1209 20627 20437
intro 20628
mp 1196 20629 20445
intro 20630
mp 1212 20631 20453
intro 20632
mp 320 20633 20461
intro 20634
mp 1215 20635 20469
intro 20636
mp 1159 20637 20477
intro 20638
mp 1218 20639 6212
intro 20640
intro 20641
intro 20642
gen 20643
gen 20644
gen 20645
gen 20646
mp 1754 20625 20647
intro 20648
intro 20614
gen 20650
intro 20651
gen 20652
gen 20653
gen 20654
gen 20655
mp 1749 20649 20656
intro 20657
imp 1721 89
all 20659
imp 701 1815
all 20661
all 20662
imp 20663 719
imp 20664 89
imp 20665 89
imp 485 20666
imp 20667 89
imp 20668 89
all 20669
imp 20670 89
imp 20671 89
all 20672
imp 20673 89
imp 20674 89
all 20675
imp 20676 89
spec 1291 142 6212
spec 20677 5 20678
imp 14113 89
all 20680
imp 10550 89
all 20682
imp 20683 89
spec 1291 262 6212
spec 20684 142 20685
= 11081 142
= 18583 262
imp 20688 89
all 20689
imp 20690 89
= 2337 127
imp 20692 89
all 20693
imp 20694 89
= 18583 2203
imp 20696 89
all 20697
imp 20698 89
* 18747 1
= 20700 163
imp 20701 89
all 20702
imp 20703 89
imp 20704 10459
imp 1201 20705
* 161 1
= 20707 299
imp 20708 89
all 20709
imp 20710 89
imp 20711 1599
imp 1257 20712
all 20713
spec 1706 5 6212
spec 20714 490 20715
spec 20706 17 20716
subst 16933 11081 142 6212 16937
subst 4484 11081 0 16935 20718
mp 1320 6212 20719
intro 20720
mp 2471 20717 20721
= 20700 5
imp 20723 89
all 20724
imp 20725 89
subst 20726 142 11081 20718 6212
mp 20699 20722 20727
mp 20695 6212 20728
intro 20729
= 18583 5
imp 20731 89
all 20732
imp 20733 89
= 20700 17
imp 20735 89
all 20736
imp 20737 89
imp 1599 20726
imp 20738 20739
* 18927 1
= 20741 17
imp 20742 89
all 20743
imp 20744 89
= 20741 5
imp 20746 89
all 20747
imp 20748 89
imp 1599 20749
imp 20745 20750
all 20751
spec 1603 491 6212
spec 20752 1 20753
spec 20740 142 20754
= 184 2874
imp 20756 89
all 20757
imp 20758 89
imp 20759 1815
all 20760
all 20761
s 18927
+ 20763 1
s 570
* 20765 5
s 20766
= 20764 20767
imp 20768 89
all 20769
imp 20770 89
* 1 20767
+ 20772 18927
= 17 20773
imp 20774 89
all 20775
imp 20776 89
imp 20777 89
imp 20771 20778
imp 20779 89
imp 20780 89
imp 20762 20781
imp 20782 89
imp 20783 89
imp 485 20784
imp 20785 89
imp 20786 89
all 20787
imp 20788 89
imp 20789 89
all 20790
imp 20791 89
= 261 490
imp 20793 89
all 20794
imp 20795 89
= 4136 575
imp 20797 89
all 20798
imp 20799 89
= 184 3193
imp 20801 89
all 20802
imp 20803 89
imp 20804 2315
all 20805
all 20806
* 262 1426
s 20808
+ 20809 1
s 1516
* 20811 5
s 20812
= 20810 20813
imp 20814 89
all 20815
imp 20816 89
* 1 20813
+ 20818 20808
= 17 20819
imp 20820 89
all 20821
imp 20822 89
imp 20823 89
imp 20817 20824
imp 20825 89
imp 20826 89
imp 20807 20827
imp 20828 89
imp 20829 89
imp 485 20830
imp 20831 89
imp 20832 89
all 20833
imp 20834 89
imp 20835 89
all 20836
imp 20837 89
imp 10691 20726
imp 20838 20839
imp 20800 20840
= 3102 627
imp 20842 89
all 20843
imp 20844 89
= 184 2748
imp 20846 89
all 20847
imp 20848 89
imp 20849 3437
all 20850
all 20851
s 2874
* 20853 5
s 20854
= 261 20855
imp 20856 89
all 20857
imp 20858 89
* 1 20855
+ 20860 142
= 17 20861
imp 20862 89
all 20863
imp 20864 89
imp 20865 89
imp 20859 20866
imp 20867 89
imp 20868 89
imp 20852 20869
imp 20870 89
imp 20871 89
imp 485 20872
imp 20873 89
imp 20874 89
all 20875
imp 20876 89
imp 20877 89
all 20878
imp 20879 89
imp 10718 1599
imp 20880 20881
imp 20845 20882
all 20883
= 2873 127
imp 20885 89
all 20886
imp 20887 89
= 184 2750
imp 20889 89
all 20890
imp 20891 89
imp 20892 2744
all 20893
all 20894
s 3193
* 20896 5
s 20897
= 261 20898
imp 20899 89
all 20900
imp 20901 89
* 1 20898
+ 20903 142
= 17 20904
imp 20905 89
all 20906
imp 20907 89
imp 20908 89
imp 20902 20909
imp 20910 89
imp 20911 89
imp 20895 20912
imp 20913 89
imp 20914 89
imp 485 20915
imp 20916 89
imp 20917 89
all 20918
imp 20919 89
imp 20920 89
all 20921
imp 20922 89
imp 10732 1599
imp 20923 20924
imp 20888 20925
all 20926
all 20927
imp 12817 1678
imp 20929 89
imp 20930 89
imp 485 20931
imp 20932 89
imp 20933 89
all 20934
imp 20935 89
imp 20936 89
all 20937
imp 20938 89
imp 8073 1599
imp 20939 20940
imp 147 20941
all 20942
all 20943
all 20944
spec 1696 490 6212
spec 20945 283 20946
spec 20928 262 20947
spec 20884 491 20948
spec 20841 1 20949
= 1792 142
imp 20951 89
all 20952
imp 20953 89
imp 20954 89
spec 20097 127 20098
mp 20955 20956 6212
mp 20796 20950 20957
imp 10483 1678
imp 20959 89
imp 20960 89
imp 485 20961
imp 20962 89
imp 20963 89
all 20964
imp 20965 89
imp 20966 89
all 20967
imp 20968 89
* 127 1426
s 20970
+ 20971 1
= 20972 20813
imp 20973 89
all 20974
imp 20975 89
+ 20818 20970
= 17 20977
imp 20978 89
all 20979
imp 20980 89
imp 20981 89
imp 20976 20982
imp 20983 89
imp 20984 89
imp 20807 20985
imp 20986 89
imp 20987 89
imp 485 20988
imp 20989 89
imp 20990 89
all 20991
imp 20992 89
imp 20993 89
all 20994
imp 20995 89
imp 2329 20996
imp 701 3437
all 20998
all 20999
imp 21000 719
imp 21001 89
imp 21002 89
imp 485 21003
imp 21004 89
imp 21005 89
all 21006
imp 21007 89
imp 21008 89
all 21009
imp 21010 89
imp 574 3437
all 21012
all 21013
* 127 1799
s 21015
+ 21016 1
= 21017 597
imp 21018 89
all 21019
imp 21020 89
+ 602 21015
= 17 21022
imp 21023 89
all 21024
imp 21025 89
imp 21026 89
imp 21021 21027
imp 21028 89
imp 21029 89
imp 21014 21030
imp 21031 89
imp 21032 89
imp 485 21033
imp 21034 89
imp 21035 89
all 21036
imp 21037 89
imp 21038 89
all 21039
imp 21040 89
imp 21011 21041
all 21042
spec 1153 490 6212
spec 21043 127 21044
spec 20997 5 21045
mp 20969 21046 6212
mp 20792 20958 21047
mp 14113 21048 6212
mp 20734 20755 21049
imp 10691 2183
spec 21051 1 6212
mp 14113 21052 6212
mp 857 21050 21053
mp 20691 20730 21054
intro 21055
imp 2329 1830
spec 21057 5 6212
mp 20969 21058 6212
mp 20687 21056 21059
mp 89 6212 21060
intro 21061
gen 21062
mp 20681 20686 21063
intro 21064
dne 21065
mp 89 6212 21066
intro 21067
gen 21068
mp 20660 20679 21069
intro 21070
dne 21071
intro 21072
dne 21073
intro 21074
mp 1730 6212 21075
imp 10494 89
all 21077
spec 20684 17 20685
imp 1599 1206
imp 19233 21080
all 21081
spec 1603 5 6212
spec 21082 1 21083
spec 1601 142 21084
= 2293 262
imp 21086 89
all 21087
imp 21088 89
= 4136 4029
imp 21090 89
all 21091
imp 21092 89
+ 4034 262
= 17 21094
imp 21095 89
all 21096
imp 21097 89
imp 21098 89
imp 21093 21099
imp 21100 89
imp 21101 89
imp 10656 21102
imp 21103 89
imp 21104 89
imp 485 21105
imp 21106 89
imp 21107 89
all 21108
imp 21109 89
imp 21110 89
all 21111
imp 21112 89
imp 2329 1261
imp 21113 21114
imp 21089 21115
= 10434 490
imp 21117 89
all 21118
imp 21119 89
imp 10450 1599
imp 10707 21121
imp 21120 21122
all 21123
= 3234 127
imp 21125 89
all 21126
imp 21127 89
imp 2747 13341
imp 21129 89
imp 21130 89
imp 485 21131
imp 21132 89
imp 21133 89
all 21134
imp 21135 89
imp 21136 89
all 21137
imp 21138 89
imp 21139 20924
imp 21128 21140
all 21141
all 21142
spec 20945 262 20946
spec 21143 127 21144
spec 21124 5 21145
spec 21116 1 21146
mp 20954 21147 6212
mp 14301 21148 6212
mp 10494 21149 6212
mp 1599 21085 21150
spec 855 17 6212
spec 21057 1 6212
mp 10494 21153 6212
mp 1458 21152 21154
intro 21155
mp 857 21151 21156
mp 18055 6212 21157
intro 21158
gen 21159
mp 21078 21079 21160
intro 21161
dne 21162
intro 21163
gen 21164
intro 21165
mp 1731 21076 21166
intro 21167
intro 21168
intro 21169
intro 21170
intro 21171
gen 21172
gen 21173
gen 21174
gen 21175
gen 21176
mp 1743 20658 21177
intro 21178
spec 790 1 6212
= 142 208
imp 21181 89
all 21182
spec 213 127 6212
mp 1257 21184 6212
= 163 17
* 163 208
= 21187 235
* 161 208
= 21189 10599
= 161 127
imp 21190 21191
* 1627 208
= 21193 236
= 1627 5
imp 21194 21195
all 21196
spec 244 163 6212
spec 21197 17 21198
spec 21192 1 21199
= 20707 788
= 13158 1
* 2393 17
= 21203 1
subst 21204 161 2198 13161 6212
= 1 21203
* 13030 17
= 21207 1
= 13146 1
* 15990 142
spec 16082 142 16083
= 13158 11916
spec 16046 5 16047
refl 16986
law 21214
subst 21212 163 15990 21213 21215
= 1 13158
* 142 70
= 20707 21218
spec 16069 5 16070
spec 21219 142 21220
subst 21217 16986 16977 21221 21215
subst 21209 16986 21210 21216 21222
subst 21209 21210 16012 21211 21223
* 142 11869
= 21225 1202
refl 16997
law 21227
subst 21226 299 11903 11919 21228
* 13030 1
* 142 1469
= 21230 21231
spec 16069 142 16070
spec 21232 5 21233
subst 21208 16997 16977 21229 21234
subst 21208 16977 16012 21224 21235
= 21203 1457
spec 11917 127 11918
refl 16962
law 21239
subst 21237 289 16011 21238 21240
subst 21204 16974 16012 21236 21241
subst 21206 16962 16012 21242 21240
subst 21202 21210 16012 21211 21216
subst 21202 16012 16962 21243 21244
subst 21202 16962 2198 21205 21245
subst 21201 142 208 6212 21246
mp 21188 21200 21247
mp 21186 6212 21248
intro 21249
gen 21250
mp 21183 21185 21251
intro 21252
dne 21253
mp 1596 21180 21254
intro 21255
mp 792 6212 21256
intro 21257
gen 21258
mp 1701 6212 21259
intro 21260
dne 21261
intro 21262
intro 21263
gen 21264
gen 21265
gen 21266
mp 1707 21179 21267
intro 21268
spec 20684 1 20685
= 4136 1518
imp 21271 89
all 21272
imp 21273 89
+ 1523 262
= 17 21275
imp 21276 89
all 21277
imp 21278 89
imp 21279 89
imp 21274 21280
imp 21281 89
imp 21282 89
imp 1818 21283
imp 21284 89
imp 21285 89
imp 485 21286
imp 21287 89
imp 21288 89
all 21289
imp 21290 89
imp 21291 89
all 21292
imp 21293 89
= 15898 1518
imp 21295 89
all 21296
imp 21297 89
+ 1523 11892
= 17 21299
imp 21300 89
all 21301
imp 21302 89
imp 21303 89
imp 21298 21304
imp 21305 89
imp 21306 89
imp 1818 21307
imp 21308 89
imp 21309 89
imp 485 21310
imp 21311 89
imp 21312 89
all 21313
imp 21314 89
imp 21315 89
all 21316
imp 21317 89
* 575 142
s 21319
+ 21320 1
= 21321 2876
imp 21322 89
all 21323
imp 21324 89
+ 2881 21319
= 17 21326
imp 21327 89
all 21328
imp 21329 89
imp 21330 89
imp 21325 21331
imp 21332 89
imp 21333 89
imp 3298 21334
imp 21335 89
imp 21336 89
imp 485 21337
imp 21338 89
imp 21339 89
all 21340
imp 21341 89
imp 21342 89
all 21343
imp 21344 89
imp 19837 19187
imp 21345 21346
= 261 4029
imp 21348 89
all 21349
imp 21350 89
+ 4034 142
= 17 21352
imp 21353 89
all 21354
imp 21355 89
imp 21356 89
imp 21351 21357
imp 21358 89
imp 21359 89
imp 20024 21360
imp 21361 89
imp 21362 89
imp 485 21363
imp 21364 89
imp 21365 89
all 21366
imp 21367 89
imp 21368 89
all 21369
imp 21370 89
imp 20035 119
imp 21371 21372
all 21373
spec 10736 142 10737
spec 21374 788 21375
spec 21347 17 21376
= 21321 10745
imp 21378 89
all 21379
imp 21380 89
+ 10750 21319
= 17 21382
imp 21383 89
all 21384
imp 21385 89
imp 21386 89
imp 21381 21387
imp 21388 89
imp 21389 89
imp 10743 21390
imp 21391 89
imp 21392 89
imp 485 21393
imp 21394 89
imp 21395 89
all 21396
imp 21397 89
imp 21398 89
all 21399
imp 21400 89
+ 1799 575
= 184 21402
imp 21403 89
all 21404
imp 21405 89
imp 21406 2315
all 21407
all 21408
s 18390
+ 21410 1
+ 1089 262
s 21412
* 21413 5
s 21414
= 21411 21415
imp 21416 89
all 21417
imp 21418 89
* 1 21415
+ 21420 18390
= 17 21421
imp 21422 89
all 21423
imp 21424 89
imp 21425 89
imp 21419 21426
imp 21427 89
imp 21428 89
imp 21409 21429
imp 21430 89
imp 21431 89
imp 485 21432
imp 21433 89
imp 21434 89
all 21435
imp 21436 89
imp 21437 89
all 21438
imp 21439 89
imp 2528 21440
imp 15893 3437
all 21442
all 21443
s 17839
+ 21445 1
= 21446 15902
imp 21447 89
all 21448
imp 21449 89
+ 15907 17839
= 17 21451
imp 21452 89
all 21453
imp 21454 89
imp 21455 89
imp 21450 21456
imp 21457 89
imp 21458 89
imp 21444 21459
imp 21460 89
imp 21461 89
imp 485 21462
imp 21463 89
imp 21464 89
all 21465
imp 21466 89
imp 21467 89
all 21468
imp 21469 89
imp 21011 21470
all 21471
= 3102 2876
imp 21473 89
all 21474
imp 21475 89
+ 2881 490
= 17 21477
imp 21478 89
all 21479
imp 21480 89
imp 21481 89
imp 21476 21482
imp 21483 89
imp 21484 89
imp 10618 21485
imp 21486 89
imp 21487 89
imp 485 21488
imp 21489 89
imp 21490 89
all 21491
imp 21492 89
imp 21493 89
all 21494
imp 21495 89
imp 12875 2744
all 21497
all 21498
imp 21499 15945
imp 21500 89
imp 21501 89
imp 485 21502
imp 21503 89
imp 21504 89
all 21505
imp 21506 89
imp 21507 89
all 21508
imp 21509 89
imp 8141 21510
all 21511
all 21512
imp 10691 21513
imp 1623 3508
all 21515
all 21516
imp 21517 1647
imp 21518 89
imp 21519 89
imp 485 21520
imp 21521 89
imp 21522 89
all 21523
imp 21524 89
imp 21525 89
all 21526
imp 21527 89
imp 8157 21528
all 21529
all 21530
imp 21011 21531
all 21532
spec 1664 490 6212
spec 21533 262 21534
spec 21514 127 21535
mp 21496 21536 6212
spec 21472 5 21537
spec 21441 1 21538
mp 20674 21539 6212
subst 21401 941 142 6212 21540
mp 21318 21377 21541
mp 21294 21542 6212
= 788 788
= 1202 299
imp 21545 89
spec 21546 1 6212
mp 21544 21547 13850
intro 21548
subst 1555 788 17 21543 21549
mp 2069 6212 21550
intro 21551
gen 21552
mp 20676 21270 21553
intro 21554
dne 21555
mp 792 6212 21556
intro 21557
gen 21558
mp 146 6212 21559
intro 21560
dne 21561
intro 21562
intro 21563
intro 21564
gen 21565
gen 21566
gen 21567
gen 21568
gen 21569
mp 1697 21269 21570
intro 21571
imp 574 1175
all 21573
all 21574
imp 21575 611
imp 21576 89
imp 21577 89
imp 485 21578
imp 21579 89
imp 21580 89
all 21581
imp 21582 89
imp 21583 89
all 21584
imp 21585 89
+ 627 570
= 184 21587
imp 21588 89
all 21589
imp 21590 89
imp 21591 1175
all 21592
all 21593
+ 490 260
s 21595
* 21596 5
s 21597
= 1629 21598
imp 21599 89
all 21600
imp 21601 89
* 1 21598
+ 21603 1627
= 17 21604
imp 21605 89
all 21606
imp 21607 89
imp 21608 89
imp 21602 21609
imp 21610 89
imp 21611 89
imp 21594 21612
imp 21613 89
imp 21614 89
imp 485 21615
imp 21616 89
imp 21617 89
all 21618
imp 21619 89
imp 21620 89
all 21621
imp 21622 89
imp 21586 21623
all 21624
imp 1660 21625
all 21626
imp 489 643
all 21628
all 21629
imp 21630 526
imp 21631 89
imp 21632 89
imp 485 21633
imp 21634 89
imp 21635 89
all 21636
imp 21637 89
imp 21638 89
all 21639
imp 21640 89
+ 575 0
= 184 21642
imp 21643 89
all 21644
imp 21645 89
imp 21646 643
all 21647
all 21648
+ 262 0
s 21650
* 21651 5
s 21652
= 15833 21653
imp 21654 89
all 21655
imp 21656 89
* 1 21653
+ 21658 289
= 17 21659
imp 21660 89
all 21661
imp 21662 89
imp 21663 89
imp 21657 21664
imp 21665 89
imp 21666 89
imp 21649 21667
imp 21668 89
imp 21669 89
imp 485 21670
imp 21671 89
imp 21672 89
all 21673
imp 21674 89
imp 21675 89
all 21676
imp 21677 89
imp 21641 21678
all 21679
ind 1660
+ 627 0
= 184 21682
imp 21683 89
all 21684
imp 21685 89
imp 21686 1175
all 21687
all 21688
+ 490 0
s 21690
* 21691 5
s 21692
= 284 21693
imp 21694 89
all 21695
imp 21696 89
* 1 21693
+ 21698 127
= 17 21699
imp 21700 89
all 21701
imp 21702 89
imp 21703 89
imp 21697 21704
imp 21705 89
imp 21706 89
imp 21689 21707
imp 21708 89
imp 21709 89
imp 485 21710
imp 21711 89
imp 21712 89
all 21713
imp 21714 89
imp 21715 89
all 21716
imp 21717 89
= 1 69
imp 489 1175
all 21720
all 21721
imp 21722 526
imp 21723 89
imp 21724 89
imp 485 21725
imp 21726 89
imp 21727 89
all 21728
imp 21729 89
imp 21730 89
all 21731
imp 21732 89
imp 21733 538
spec 540 127 6212
spec 21734 1 21735
mp 21641 21736 6212
subst 3183 1 51 21737 7785
spec 53 5 6212
subst 17091 51 1 21738 21739
refl 59
law 21741
subst 21719 59 5 21740 21742
imp 973 1175
all 21744
all 21745
= 4136 10745
imp 21747 89
all 21748
imp 21749 89
+ 10750 262
= 17 21751
imp 21752 89
all 21753
imp 21754 89
imp 21755 89
imp 21750 21756
imp 21757 89
imp 21758 89
imp 21746 21759
imp 21760 89
imp 21761 89
imp 485 21762
imp 21763 89
imp 21764 89
all 21765
imp 21766 89
imp 21767 89
all 21768
imp 21769 89
+ 17 0
= 1 17528
add0 17
law 21773
refl 21771
law 21775
subst 21772 21771 17 21774 21776
subst 21770 17 21771 21777 6212
subst 21718 5 59 21743 21778
intro 21779
gen 21780
mp 21680 21681 21781
= 5 11916
imp 21783 89
imp 1721 21784
imp 21785 89
imp 21786 89
all 21787
= 184 1516
imp 21789 89
all 21790
imp 21791 89
imp 21792 1442
all 21793
all 21794
s 263
* 21796 5
s 21797
= 284 21798
imp 21799 89
all 21800
imp 21801 89
* 1 21798
+ 21803 127
= 17 21804
imp 21805 89
all 21806
imp 21807 89
imp 21808 89
imp 21802 21809
imp 21810 89
imp 21811 89
imp 21795 21812
imp 21813 89
imp 21814 89
imp 485 21815
imp 21816 89
imp 21817 89
all 21818
imp 21819 89
imp 21820 89
all 21821
imp 21822 89
= 5 13079
imp 21824 89
imp 10494 21825
imp 21826 89
imp 21827 89
all 21828
imp 21829 89
imp 21823 21830
imp 574 1815
all 21832
all 21833
imp 21834 611
imp 21835 89
imp 21836 89
imp 485 21837
imp 21838 89
imp 21839 89
all 21840
imp 21841 89
imp 21842 89
all 21843
imp 21844 89
= 5 18420
imp 21846 89
imp 2528 21847
imp 21848 89
imp 21849 89
all 21850
imp 21851 89
imp 21845 21852
all 21853
spec 684 142 6212
spec 21854 5 21855
spec 21831 1 21856
mp 21586 21857 6212
+ 1089 1516
= 184 21859
imp 21860 89
all 21861
imp 21862 89
imp 21863 1442
all 21864
all 21865
s 7064
+ 21867 1
+ 575 263
s 21869
* 21870 5
s 21871
= 21868 21872
imp 21873 89
all 21874
imp 21875 89
* 1 21872
+ 21877 7064
= 17 21878
imp 21879 89
all 21880
imp 21881 89
imp 21882 89
imp 21876 21883
imp 21884 89
imp 21885 89
imp 21866 21886
imp 21887 89
imp 21888 89
imp 485 21889
imp 21890 89
imp 21891 89
all 21892
imp 21893 89
imp 21894 89
all 21895
imp 21896 89
+ 1426 2874
= 184 21898
imp 21899 89
all 21900
imp 21901 89
imp 21902 1815
all 21903
all 21904
s 21587
* 21906 5
s 21907
= 284 21908
imp 21909 89
all 21910
imp 21911 89
* 1 21908
+ 21913 127
= 17 21914
imp 21915 89
all 21916
imp 21917 89
imp 21918 89
imp 21912 21919
imp 21920 89
imp 21921 89
imp 21905 21922
imp 21923 89
imp 21924 89
imp 485 21925
imp 21926 89
imp 21927 89
all 21928
imp 21929 89
imp 21930 89
all 21931
imp 21932 89
* 788 262
* 299 490
= 21935 1
* 127 11916
* 142 491
= 21938 1202
subst 1232 5 11916 6212 10588
refl 21937
law 21941
subst 21939 11916 5 21940 21942
* 1 1124
= 1 21938
= 21938 1
* 674 262
spec 16055 262 16056
= 21935 13079
refl 21934
law 21950
subst 21949 788 674 16061 21951
= 1 21935
spec 13062 262 16071
subst 21953 21934 21937 21954 21951
subst 21946 21934 21947 21952 21955
subst 21946 21947 21944 21948 21956
subst 21945 21937 21944 21957 21942
subst 21936 21947 21944 21948 21952
subst 21936 21944 21937 21958 21959
subst 21936 21937 163 21943 21960
imp 973 1815
all 21962
all 21963
* 21319 1089
s 21965
+ 21966 1
= 21967 10745
imp 21968 89
all 21969
imp 21970 89
+ 10750 21965
= 17 21972
imp 21973 89
all 21974
imp 21975 89
imp 21976 89
imp 21971 21977
imp 21978 89
imp 21979 89
imp 21964 21980
imp 21981 89
imp 21982 89
imp 485 21983
imp 21984 89
imp 21985 89
all 21986
imp 21987 89
imp 21988 89
all 21989
imp 21990 89
s 148
+ 142 183
+ 262 127
s 21994
= 21995 1
+ 51 19072
+ 262 283
= 1 21998
= 21998 1
+ 51 17
+ 142 22001
+ 51 127
+ 262 22003
= 22004 1
+ 51 148
+ 51 21994
= 22007 246
spec 18527 17 18528
refl 22006
law 22010
subst 22008 148 19072 22009 22011
+ 262 246
+ 51 1419
= 22013 22014
spec 18767 51 18768
spec 22015 17 22016
subst 22005 22006 21997 22012 22017
= 21998 1419
= 283 1
+ 17 51
spec 18810 51 18811
+ 127 51
= 1 22023
= 22023 1
s 21771
s 17528
= 22027 208
refl 22026
law 22029
subst 22028 21771 17 21774 22030
addS 17 0
law 22032
subst 22025 22026 183 22031 22033
refl 22021
law 22035
subst 22024 22021 183 22034 22036
subst 22020 22021 22001 22022 22037
refl 21993
law 22039
subst 22019 183 22001 22038 22040
subst 22000 22002 21997 22018 22041
subst 21999 21993 21997 22042 22040
+ 19072 51
+ 127 262
+ 22045 51
= 22046 1
+ 51 142
+ 17 22048
+ 127 246
+ 51 128
= 22050 22051
+ 142 8
+ 5 143
= 22053 22054
all 22055
spec 34 17 6212
spec 22056 51 22057
spec 22052 142 22058
+ 142 51
+ 17 22060
+ 262 51
+ 127 22062
= 22063 128
spec 18527 51 18528
refl 22061
law 22066
subst 22064 22060 22048 22065 22067
+ 22045 1
+ 127 1419
= 22069 22070
= 19289 22053
all 22072
spec 23 17 6212
spec 22073 142 22074
spec 22071 51 22075
subst 22047 22061 22049 22068 22076
subst 22047 22049 21997 22059 22077
s 19072
= 1 22046
+ 19072 0
s 22081
+ 22045 0
s 22083
= 22084 208
add0 19072
law 22086
refl 22082
law 22088
subst 22085 22081 19072 22087 22089
addS 19072 0
law 22091
subst 22047 22082 22079 22090 22092
refl 22044
law 22094
subst 22080 22044 22079 22093 22095
= 21995 208
refl 21992
law 22098
subst 22097 148 19072 22009 22099
subst 21996 22079 22044 22096 22100
subst 21996 22044 21997 22078 22101
subst 21996 21997 21993 22043 22102
+ 1089 575
= 184 22104
imp 22105 89
all 22106
imp 22107 89
imp 22108 1442
all 22109
all 22110
+ 575 262
s 22112
* 22113 5
s 22114
= 15898 22115
imp 22116 89
all 22117
imp 22118 89
* 1 22115
+ 22120 11892
= 17 22121
imp 22122 89
all 22123
imp 22124 89
imp 22125 89
imp 22119 22126
imp 22127 89
imp 22128 89
imp 22111 22129
imp 22130 89
imp 22131 89
imp 485 22132
imp 22133 89
imp 22134 89
all 22135
imp 22136 89
imp 22137 89
all 22138
imp 22139 89
+ 1426 627
= 184 22141
imp 22142 89
all 22143
imp 22144 89
imp 22145 1815
all 22146
all 22147
s 1619
* 22149 5
s 22150
= 284 22151
imp 22152 89
all 22153
imp 22154 89
* 1 22151
+ 22156 127
= 17 22157
imp 22158 89
all 22159
imp 22160 89
imp 22161 89
imp 22155 22162
imp 22163 89
imp 22164 89
imp 22148 22165
imp 22166 89
imp 22167 89
imp 485 22168
imp 22169 89
imp 22170 89
all 22171
imp 22172 89
imp 22173 89
all 22174
imp 22175 89
s 22141
= 184 22177
imp 22178 89
all 22179
imp 22180 89
imp 22181 1815
all 22182
all 22183
s 18889
+ 22185 1
s 22149
* 22187 5
s 22188
= 22186 22189
imp 22190 89
all 22191
imp 22192 89
* 1 22189
+ 22194 18889
= 17 22195
imp 22196 89
all 22197
imp 22198 89
imp 22199 89
imp 22193 22200
imp 22201 89
imp 22202 89
imp 22184 22203
imp 22204 89
imp 22205 89
imp 485 22206
imp 22207 89
imp 22208 89
all 22209
imp 22210 89
imp 22211 89
all 22212
imp 22213 89
imp 22176 22214
imp 574 2315
all 22216
all 22217
= 20972 597
imp 22219 89
all 22220
imp 22221 89
+ 602 20970
= 17 22223
imp 22224 89
all 22225
imp 22226 89
imp 22227 89
imp 22222 22228
imp 22229 89
imp 22230 89
imp 22218 22231
imp 22232 89
imp 22233 89
imp 485 22234
imp 22235 89
imp 22236 89
all 22237
imp 22238 89
imp 22239 89
all 22240
imp 22241 89
imp 10550 22242
all 22243
spec 1153 262 6212
spec 22244 148 22245
spec 22215 788 22246
= 21411 22151
imp 22248 89
all 22249
imp 22250 89
+ 22156 18390
= 17 22252
imp 22253 89
all 22254
imp 22255 89
imp 22256 89
imp 22251 22257
imp 22258 89
imp 22259 89
imp 22148 22260
imp 22261 89
imp 22262 89
imp 485 22263
imp 22264 89
imp 22265 89
all 22266
imp 22267 89
imp 22268 89
all 22269
imp 22270 89
imp 10494 22271
spec 22272 1 6212
mp 1721 22273 6212
mp 22140 22247 22274
subst 21991 21992 21993 22103 22275
subst 21933 21934 163 21961 22276
intro 22277
mp 21783 6212 6212
intro 22279
intro 22280
mp 21785 6212 22281
intro 22282
dne 22283
mp 21783 22278 22284
intro 22285
mp 1721 6212 6212
intro 22287
intro 22288
mp 21785 6212 22289
intro 22290
dne 22291
mp 1721 22286 22292
intro 22293
mp 21786 22294 6212
mp 21897 6212 22295
intro 22296
gen 22297
mp 21788 21858 22298
intro 22299
dne 22300
intro 22301
gen 22302
intro 22303
gen 22304
mp 21627 21782 22305
intro 22306
gen 22307
gen 22308
gen 22309
mp 1665 21572 22310
intro 22311
= 13061 17
spec 19265 59 6212
* 262 69
= 22315 1
* 11869 5
= 22317 1
= 22317 64
refl 13060
law 22320
subst 22319 299 127 6212 22321
subst 22318 788 17 6212 22322
= 1 22317
spec 13193 1 13194
subst 22324 13060 13061 22325 22321
subst 22316 13060 17 22323 22326
mp 22313 22314 22327
intro 22328
mp 19267 6212 22329
intro 22330
gen 22331
mp 791 6212 22332
intro 22333
dne 22334
mp 19233 6212 22335
intro 22336
gen 22337
mp 791 6212 22338
intro 22339
dne 22340
intro 22341
intro 22342
gen 22343
gen 22344
gen 22345
mp 1604 22312 22346
intro 22347
imp 1355 2183
imp 14137 22349
imp 11430 2561
imp 14161 22351
all 22352
imp 730 2285
imp 14187 22354
all 22355
all 22356
spec 1497 142 6212
spec 22357 127 22358
spec 22353 17 22359
spec 22350 5 22360
mp 1576 22361 6212
mp 1412 22362 6212
= 69 262
= 343 490
imp 22365 89
imp 328 22366
imp 22367 89
imp 22368 89
all 22369
imp 22370 89
imp 324 22371
imp 22372 89
imp 342 22373
imp 22374 89
= 6768 575
imp 22376 89
imp 298 22377
imp 22378 89
imp 22379 89
all 22380
imp 22381 89
imp 849 22382
imp 22383 89
imp 1425 22384
imp 22385 89
imp 14260 306
imp 22386 22387
= 17577 627
imp 22389 89
imp 2909 22390
imp 22391 89
imp 22392 89
all 22393
imp 22394 89
imp 2905 22395
imp 22396 89
imp 1859 22397
imp 22398 89
imp 1320 206
= 17786 627
imp 22401 89
imp 2909 22402
imp 22403 89
imp 22404 89
all 22405
imp 22406 89
imp 2905 22407
imp 22408 89
imp 22400 22409
imp 22410 89
imp 22411 119
imp 22399 22412
all 22413
= 330 1089
imp 22415 89
imp 328 22416
imp 22417 89
imp 22418 89
all 22419
imp 22420 89
imp 324 22421
imp 22422 89
imp 320 22423
imp 22424 89
= 343 1089
imp 22426 89
imp 328 22427
imp 22428 89
imp 22429 89
all 22430
imp 22431 89
imp 324 22432
imp 22433 89
imp 342 22434
imp 22435 89
imp 22436 119
imp 22425 22437
all 22438
all 22439
spec 359 262 6212
spec 22440 17 22441
spec 22414 5 22442
spec 22388 1 22443
mp 14226 22444 6212
+ 70 0
= 22446 262
imp 22447 89
imp 324 22448
imp 22449 89
= 162 575
imp 22451 89
imp 298 22452
imp 22453 89
imp 22454 89
all 22455
imp 22456 89
imp 849 22457
imp 22458 89
imp 1245 22459
imp 22460 89
imp 22368 22461
imp 14253 22399
all 22463
imp 11029 22425
all 22465
all 22466
spec 373 262 6212
spec 22467 17 22468
spec 22464 1 22469
spec 22462 0 22470
imp 1543 250
imp 14249 22472
imp 14830 3983
imp 22474 89
imp 22475 89
all 22476
imp 22477 89
imp 22478 14274
imp 22479 89
imp 22480 89
imp 14165 22481
imp 22482 89
imp 22483 89
imp 14816 22484
imp 22485 89
imp 22486 89
all 22487
imp 22488 89
imp 2292 22489
imp 10476 319
imp 22491 89
imp 22490 22492
imp 22493 89
imp 20674 250
imp 22494 22495
all 22496
imp 1355 4309
imp 22498 89
imp 22499 89
all 22500
imp 22501 89
imp 4319 1207
imp 1200 22503
imp 22504 89
imp 22502 22505
imp 22506 89
imp 22507 89
imp 14611 22508
imp 22509 89
imp 22510 89
imp 1319 22511
imp 22512 89
imp 22513 89
all 22514
imp 22515 89
imp 1318 22516
imp 22517 1381
imp 22518 89
imp 22519 731
all 22520
all 22521
spec 1387 262 6212
spec 22522 142 22523
spec 22497 127 22524
spec 22473 17 22525
mp 14137 22526 6212
mp 11120 22527 6212
mp 324 6212 22528
+ 163 0
= 22530 1
+ 1457 0
add0 1457
law 22533
= 22530 8013
refl 22446
law 22536
subst 22535 70 1457 16626 22537
subst 22531 22532 1457 22534 22538
subst 22531 1457 70 16627 22539
subst 22531 70 262 6212 22540
mp 22447 22529 22541
intro 22542
mp 22450 22471 22543
mp 22375 22445 22544
subst 1232 5 1 22545 10588
subst 14261 1 5 22546 6212
mp 22364 6212 22547
intro 22548
gen 22549
mp 18054 22363 22550
intro 22551
dne 22552
intro 22553
intro 22554
intro 22555
gen 22556
gen 22557
gen 22558
gen 22559
gen 22560
mp 1595 22348 22561
intro 22562
imp 489 591
all 22564
all 22565
imp 22566 526
imp 22567 89
imp 22568 89
imp 485 22569
imp 22570 89
imp 22571 89
all 22572
imp 22573 89
imp 22574 89
all 22575
imp 22576 89
imp 21641 538
spec 540 17 6212
spec 22578 1 22579
imp 973 643
all 22581
all 22582
= 261 10745
imp 22584 89
all 22585
imp 22586 89
+ 10750 142
= 17 22588
imp 22589 89
all 22590
imp 22591 89
imp 22592 89
imp 22587 22593
imp 22594 89
imp 22595 89
imp 22583 22596
imp 22597 89
imp 22598 89
imp 485 22599
imp 22600 89
imp 22601 89
all 22602
imp 22603 89
imp 22604 89
all 22605
imp 22606 89
mp 1380 6212 6212
intro 22608
intro 22609
mp 1382 6212 22610
intro 22611
dne 22612
mp 1379 22613 6212
subst 22607 5 0 22614 6212
mp 22577 22580 22615
subst 3183 1 51 22616 7785
spec 97 127 6212
subst 857 51 1 22617 22618
mp 959 6212 22619
intro 22620
mp 1378 6212 6212
intro 22622
intro 22623
mp 1382 6212 22624
intro 22625
dne 22626
mp 1318 22627 6212
spec 18053 1 6212
imp 1543 2331
imp 22630 89
imp 22631 89
all 22632
imp 22633 89
imp 1551 1474
imp 1468 22635
imp 22636 89
imp 22634 22637
imp 22638 89
imp 22639 89
imp 1508 22640
imp 22641 89
imp 22642 89
imp 1506 22643
imp 22644 89
imp 1355 1356
imp 22645 22646
imp 14113 15031
imp 22648 89
imp 22649 89
all 22650
imp 22651 89
imp 19171 89
imp 10517 22653
imp 1840 22654
imp 22655 89
imp 22652 22656
imp 22657 89
imp 22658 89
imp 14102 22659
imp 22660 89
imp 22661 89
imp 14101 22662
imp 22663 89
imp 1543 1544
imp 22664 22665
all 22666
= 1457 627
imp 22668 89
imp 2368 22669
imp 22670 89
imp 22671 89
all 22672
imp 22673 89
imp 3530 2342
imp 2281 22675
imp 22676 89
imp 22674 22677
imp 22678 89
imp 22679 89
imp 10554 22680
imp 22681 89
imp 22682 89
imp 2354 22683
imp 22684 89
imp 1873 10510
imp 22685 22686
all 22687
all 22688
imp 14830 1459
imp 22690 89
imp 22691 89
all 22692
imp 22693 89
imp 1257 15041
imp 3222 22695
imp 22696 89
imp 22694 22697
imp 22698 89
imp 22699 89
imp 1425 22700
imp 22701 89
imp 22702 89
imp 14816 22703
imp 22704 89
imp 2528 1190
imp 22705 22706
all 22707
all 22708
all 22709
spec 1491 127 6212
spec 22710 142 22711
spec 22689 17 22712
spec 22667 1 22713
spec 22647 5 22714
mp 1374 22715 6212
mp 1412 22716 6212
mp 956 22629 22717
intro 22718
mp 18055 6212 22719
intro 22720
gen 22721
mp 1376 22628 22722
intro 22723
dne 22724
mp 959 6212 22725
intro 22726
mp 1379 22621 22727
intro 22728
dne 22729
intro 22730
intro 22731
gen 22732
gen 22733
gen 22734
gen 22735
mp 1498 22563 22736
intro 22737
imp 1445 1678
imp 22739 89
imp 22740 89
imp 485 22741
imp 22742 89
imp 22743 89
all 22744
imp 22745 89
imp 22746 89
all 22747
imp 22748 89
imp 1818 4461
imp 22750 89
imp 22751 89
imp 485 22752
imp 22753 89
imp 22754 89
all 22755
imp 22756 89
imp 22757 89
all 22758
imp 22759 89
imp 1829 119
imp 22760 22761
imp 3298 10980
imp 22763 89
imp 22764 89
imp 485 22765
imp 22766 89
imp 22767 89
all 22768
imp 22769 89
imp 22770 89
all 22771
imp 22772 89
imp 19837 119
imp 22773 22774
all 22775
imp 11197 119
imp 3634 22777
all 22778
all 22779
spec 1417 262 6212
spec 22780 127 22781
spec 22776 1 22782
spec 22762 5 22783
mp 1456 22784 6212
mp 22749 22785 6212
subst 1830 1 5 22786 6212
intro 22787
mp 1458 6212 6212
intro 22789
intro 22790
mp 1460 6212 22791
intro 22792
dne 22793
mp 1458 22788 22794
intro 22795
mp 1456 6212 6212
intro 22797
intro 22798
mp 1460 6212 22799
intro 22800
dne 22801
mp 1456 22796 22802
intro 22803
mp 1461 22804 6212
mp 20687 6212 22805
intro 22806
gen 22807
mp 1463 6212 22808
intro 22809
dne 22810
intro 22811
mp 1476 6212 6212
intro 22813
intro 22814
mp 1478 6212 22815
intro 22816
dne 22817
mp 1476 22812 22818
intro 22819
mp 1464 6212 6212
intro 22821
intro 22822
mp 1478 6212 22823
intro 22824
dne 22825
mp 1464 22820 22826
intro 22827
mp 1479 6212 6212
intro 22829
intro 22830
mp 1481 6212 22831
intro 22832
dne 22833
mp 1479 22828 22834
intro 22835
mp 1425 6212 6212
intro 22837
intro 22838
mp 1481 6212 22839
intro 22840
dne 22841
mp 1425 22836 22842
intro 22843
mp 1482 6212 6212
intro 22845
intro 22846
mp 1484 6212 22847
intro 22848
dne 22849
mp 1482 22844 22850
intro 22851
mp 1424 6212 6212
intro 22853
intro 22854
mp 1484 6212 22855
intro 22856
dne 22857
mp 1424 22852 22858
intro 22859
mp 1485 22860 6212
intro 22861
intro 22862
gen 22863
gen 22864
gen 22865
gen 22866
gen 22867
mp 1492 22738 22868
intro 22869
imp 21792 643
all 22871
all 22872
= 261 21798
imp 22874 89
all 22875
imp 22876 89
+ 21803 142
= 17 22878
imp 22879 89
all 22880
imp 22881 89
imp 22882 89
imp 22877 22883
imp 22884 89
imp 22885 89
imp 22873 22886
imp 22887 89
imp 22888 89
imp 485 22889
imp 22890 89
imp 22891 89
all 22892
imp 22893 89
imp 22894 89
all 22895
imp 22896 89
imp 22873 21812
imp 22898 89
imp 22899 89
imp 485 22900
imp 22901 89
imp 22902 89
all 22903
imp 22904 89
imp 22905 89
all 22906
imp 22907 89
imp 22908 119
imp 22897 22909
all 22910
all 22911
imp 1416 22912
all 22913
= 261 472
imp 22915 89
all 22916
imp 22917 89
+ 477 142
= 17 22919
imp 22920 89
all 22921
imp 22922 89
imp 22923 89
imp 22918 22924
imp 22925 89
imp 22926 89
imp 22566 22927
imp 22928 89
imp 22929 89
imp 485 22930
imp 22931 89
imp 22932 89
all 22933
imp 22934 89
imp 22935 89
all 22936
imp 22937 89
imp 22577 119
imp 22938 22939
all 22940
all 22941
ind 1416
mp 22577 22580 6212
subst 3183 1 51 22944 7785
spec 22578 5 22579
mp 22938 22946 6212
subst 306 51 1 22945 22947
intro 22948
intro 22949
gen 22950
gen 22951
mp 22942 22943 22952
= 17 8173
imp 22954 89
imp 1355 22955
imp 22956 89
imp 22957 89
all 22958
imp 20759 1175
all 22960
all 22961
= 284 20767
imp 22963 89
all 22964
imp 22965 89
+ 20772 127
= 17 22967
imp 22968 89
all 22969
imp 22970 89
imp 22971 89
imp 22966 22972
imp 22973 89
imp 22974 89
imp 22962 22975
imp 22976 89
imp 22977 89
imp 485 22978
imp 22979 89
imp 22980 89
all 22981
imp 22982 89
imp 22983 89
all 22984
imp 22985 89
imp 1543 21784
imp 22987 89
imp 22988 89
all 22989
imp 22990 89
imp 22986 22991
imp 574 1442
all 22993
all 22994
imp 22995 611
imp 22996 89
imp 22997 89
imp 485 22998
imp 22999 89
imp 23000 89
all 23001
imp 23002 89
imp 23003 89
all 23004
imp 23005 89
imp 1873 21825
imp 23007 89
imp 23008 89
all 23009
imp 23010 89
imp 23006 23011
all 23012
spec 684 127 6212
spec 23013 17 23014
spec 22992 5 23015
mp 22897 23016 6212
= 17 11916
imp 23018 89
imp 1543 23019
imp 23020 89
imp 23021 89
all 23022
= 261 20767
imp 23024 89
all 23025
imp 23026 89
+ 20772 142
= 17 23028
imp 23029 89
all 23030
imp 23031 89
imp 23032 89
imp 23027 23033
imp 23034 89
imp 23035 89
imp 22962 23036
imp 23037 89
imp 23038 89
imp 485 23039
imp 23040 89
imp 23041 89
all 23042
imp 23043 89
imp 23044 89
all 23045
imp 23046 89
imp 20804 1442
all 23048
all 23049
= 284 20813
imp 23051 89
all 23052
imp 23053 89
+ 20818 127
= 17 23055
imp 23056 89
all 23057
imp 23058 89
imp 23059 89
imp 23054 23060
imp 23061 89
imp 23062 89
imp 23050 23063
imp 23064 89
imp 23065 89
imp 485 23066
imp 23067 89
imp 23068 89
all 23069
imp 23070 89
imp 23071 89
all 23072
imp 23073 89
imp 14113 21825
imp 23075 89
imp 23076 89
all 23077
imp 23078 89
imp 23074 23079
spec 21854 127 21855
spec 23080 5 23081
mp 23047 23082 6212
= 127 17
= 13087 1
mp 23018 6212 6212
intro 23086
intro 23087
mp 23020 6212 23088
intro 23089
dne 23090
subst 1312 17 11916 23091 10884
= 13087 13079
imp 14113 306
imp 10653 23094
imp 10656 21360
imp 23096 89
imp 23097 89
imp 485 23098
imp 23099 89
imp 23100 89
all 23101
imp 23102 89
imp 23103 89
all 23104
imp 23105 89
imp 10691 119
imp 23106 23107
all 23108
spec 23109 5 6212
spec 23095 1 23110
= 127 739
imp 23112 89
imp 11152 23113
mp 11152 6212 6212
intro 23115
intro 23116
mp 23114 6212 23117
intro 23118
dne 23119
mp 11152 23111 23120
mp 1543 6212 6212
intro 23122
intro 23123
mp 23020 6212 23124
intro 23125
dne 23126
mp 1543 23121 23127
refl 739
law 23129
subst 23093 5 1 23128 23130
subst 23085 11916 17 23092 23131
mp 23112 6212 6212
intro 23133
intro 23134
mp 23114 6212 23135
intro 23136
dne 23137
subst 4172 739 17 23132 23138
mp 23084 6212 23139
intro 23140
gen 23141
mp 23023 23083 23142
intro 23143
dne 23144
mp 37 6212 23145
intro 23146
gen 23147
mp 22959 23017 23148
intro 23149
dne 23150
intro 23151
intro 23152
gen 23153
gen 23154
intro 23155
gen 23156
mp 22914 22953 23157
gen 23158
mp 1418 22870 23159
intro 23160
spec 545 0 6212
subst 250 51 1 22617 23162
mp 250 6212 23163
intro 23164
mp 1256 6212 6212
intro 23166
intro 23167
mp 1317 6212 23168
intro 23169
dne 23170
mp 1256 11498 23171
mp 324 11496 23172
spec 11495 5 23173
spec 11493 1 23174
mp 730 23175 6212
mp 250 6212 23176
intro 23177
mp 1379 23165 23178
intro 23179
dne 23180
intro 23181
intro 23182
gen 23183
gen 23184
gen 23185
gen 23186
mp 1388 23161 23187
intro 23188
imp 17502 89
imp 304 89
all 23191
imp 23192 89
imp 849 23193
imp 23194 89
imp 10953 23195
imp 23196 89
imp 23197 89
all 23198
imp 23199 89
spec 23198 5 6212
imp 334 17683
imp 304 17588
all 23203
imp 17693 17614
all 23205
all 23206
spec 373 127 6212
spec 23207 17 23208
spec 23204 5 23209
spec 23202 1 23210
mp 369 23211 6212
mp 341 23201 23212
intro 23213
mp 23200 6212 23214
intro 23215
gen 23216
mp 1294 6212 23217
intro 23218
dne 23219
mp 23190 6212 23220
intro 23221
gen 23222
mp 1297 19679 23223
intro 23224
dne 23225
mp 1309 6212 23226
intro 23227
imp 206 1762
* 5 0
+ 23230 1
= 23231 17
imp 23232 89
imp 256 23233
imp 23234 89
imp 23235 89
all 23236
imp 23237 89
imp 250 23238
imp 23239 89
imp 23229 23240
imp 23241 89
spec 1307 0 6212
intro 11678
mp 23229 6212 23244
mp 23239 23245 19735
intro 23246
mp 23242 23243 23247
intro 23248
mp 1309 6212 23249
intro 23250
mp 207 23228 23251
intro 23252
dne 23253
gen 23254
gen 23255
mp 1311 23189 23256
intro 23257
spec 251 1 6212
mp 250 23259 6212
imp 350 89
all 23261
imp 23262 89
imp 1583 89
all 23264
imp 23265 89
subst 1232 5 208 6212 10588
= 7 183
imp 23268 89
all 23269
imp 23270 89
* 183 1
+ 23272 5
= 23273 142
imp 23274 89
all 23275
imp 23276 89
imp 23277 89
imp 23271 23278
imp 23279 89
imp 23280 89
all 23281
spec 557 1 6212
spec 556 17 23283
+ 10744 1
= 23285 262
imp 23286 89
imp 17152 23287
imp 23288 89
imp 23289 89
all 23290
imp 23291 89
imp 23292 89
all 23293
imp 23294 89
= 7 263
imp 23296 89
all 23297
imp 23298 89
+ 268 1
= 23300 490
imp 23301 89
imp 23299 23302
imp 23303 89
imp 23304 89
all 23305
imp 23306 89
imp 23307 89
all 23308
imp 23309 89
spec 23308 1 6212
imp 378 23275
imp 23312 89
spec 23290 5 6212
mp 378 6212 6212
mp 23274 23315 6212
intro 23316
mp 23313 23314 23317
intro 23318
mp 23292 23311 23319
intro 23320
mp 23310 6212 23321
intro 23322
gen 23323
mp 23276 6212 23324
intro 23325
dne 23326
intro 23327
mp 23277 6212 6212
intro 23329
intro 23330
mp 23279 6212 23331
intro 23332
dne 23333
mp 23277 23328 23334
intro 23335
mp 23271 6212 6212
intro 23337
intro 23338
mp 23279 6212 23339
intro 23340
dne 23341
mp 23271 23336 23342
intro 23343
mp 23280 23344 6212
mp 23295 6212 23345
intro 23346
gen 23347
mp 23282 23284 23348
intro 23349
dne 23350
subst 23266 208 5 23267 23351
mp 23263 6212 23352
intro 23353
gen 23354
mp 211 23260 23355
intro 23356
dne 23357
intro 23358
gen 23359
gen 23360
mp 1301 23258 23361
intro 23362
imp 622 89
all 23364
imp 23365 89
imp 1290 23366
all 23367
imp 537 89
all 23369
imp 23370 89
ind 1290
spec 23369 51 6212
spec 769 1 6212
mp 769 23373 23374
intro 23375
mp 23371 23372 23376
imp 22908 89
all 23378
imp 23379 89
spec 23378 1457 6212
s 13035
+ 23382 1
= 23383 21798
imp 23384 89
all 23385
imp 23386 89
+ 21803 13035
= 17 23388
imp 23389 89
all 23390
imp 23391 89
imp 23392 89
imp 23387 23393
imp 23394 89
imp 23395 89
imp 22873 23396
imp 23397 89
imp 23398 89
imp 485 23399
imp 23400 89
imp 23401 89
all 23402
imp 23403 89
imp 23404 89
all 23405
imp 23406 89
imp 673 23407
s 18464
+ 23409 1
= 23410 597
imp 23411 89
all 23412
imp 23413 89
+ 602 18464
= 17 23415
imp 23416 89
all 23417
imp 23418 89
imp 23419 89
imp 23414 23420
imp 23421 89
imp 23422 89
imp 21575 23423
imp 23424 89
imp 23425 89
imp 485 23426
imp 23427 89
imp 23428 89
all 23429
imp 23430 89
imp 23431 89
all 23432
imp 23433 89
imp 1618 23434
all 23435
spec 1153 17 6212
spec 23436 5 23437
spec 23408 1 23438
mp 730 23439 6212
mp 1150 23381 23440
intro 23441
mp 23380 6212 23442
intro 23443
gen 23444
mp 1289 6212 23445
intro 23446
dne 23447
intro 23448
gen 23449
mp 23368 23377 23450
gen 23451
mp 1292 23363 23452
intro 23453
imp 3189 89
= 25 51
imp 23456 89
all 23457
imp 23458 89
imp 23459 1762
imp 318 1762
imp 22577 1191
imp 23462 89
imp 23463 89
all 23464
imp 23465 89
imp 1599 89
imp 1201 23467
imp 1230 23468
imp 23469 89
imp 23466 23470
imp 23471 89
imp 23472 89
imp 23461 23473
imp 23474 89
imp 23475 89
imp 23460 23476
imp 23477 89
imp 23478 89
all 23479
imp 23480 89
imp 3189 23481
imp 23455 1762
imp 23483 89
imp 23482 23484
imp 23485 89
spec 1283 0 6212
mp 3189 6212 6212
intro 23488
dne 23489
intro 23490
mp 23482 6212 23491
mp 23483 23492 23244
intro 23493
mp 23486 23487 23494
intro 23495
mp 1285 6212 23496
intro 23497
imp 1276 89
all 23499
spec 1225 1 6212
spec 1224 5 23501
imp 1189 1357
imp 23503 89
imp 23504 89
all 23505
imp 23506 89
imp 23507 1366
imp 23508 89
imp 23509 89
imp 1859 23510
imp 23511 89
imp 23512 89
imp 1159 23513
imp 23514 89
imp 23515 89
all 23516
imp 23517 89
imp 1318 23518
imp 1379 206
imp 23520 89
imp 23519 23521
imp 23522 89
imp 23523 89
all 23524
imp 23525 89
spec 23524 1 6212
mp 1277 6212 19795
mp 1238 6212 6212
intro 23529
dne 23530
intro 23531
mp 1279 23528 23532
intro 23533
mp 1282 23527 23534
intro 23535
mp 23526 6212 23536
intro 23537
gen 23538
mp 23500 23502 23539
intro 23540
dne 23541
mp 1285 6212 23542
intro 23543
mp 23455 23498 23544
intro 23545
dne 23546
gen 23547
gen 23548
mp 1287 23454 23549
intro 23550
imp 3077 89
all 23552
imp 23553 89
spec 1225 5 6212
spec 23554 1 23555
imp 1721 1247
imp 23557 89
imp 23558 89
all 23559
imp 23560 89
imp 1257 1556
imp 1468 23562
imp 23563 89
imp 23561 23564
imp 23565 89
imp 23566 89
imp 1245 23567
imp 23568 89
imp 23569 89
imp 3058 23570
imp 23571 89
imp 23572 89
all 23573
imp 23574 89
imp 23575 89
all 23576
imp 23577 89
imp 1905 89
all 23579
imp 23580 89
imp 1456 1247
imp 23582 89
imp 23583 89
all 23584
imp 23585 89
imp 23586 23564
imp 23587 89
imp 23588 89
imp 1425 23589
imp 23590 89
imp 23591 89
imp 1424 23592
imp 23593 89
imp 23594 89
all 23595
imp 23596 89
spec 23579 5 6212
spec 23595 1 6212
mp 1218 23599 6212
intro 23600
mp 23597 23598 23601
intro 23602
mp 23581 6212 23603
intro 23604
gen 23605
mp 1220 6212 23606
intro 23607
dne 23608
mp 23578 6212 23609
intro 23610
gen 23611
mp 1223 23556 23612
intro 23613
dne 23614
gen 23615
gen 23616
mp 1226 23551 23617
intro 23618
imp 256 23554
all 23620
all 23621
= 7 6
imp 23623 89
all 23624
imp 23625 89
imp 23271 23554
imp 1873 1191
imp 23628 89
imp 23629 89
all 23630
imp 23631 89
imp 1201 1883
imp 1840 23633
imp 23634 89
imp 23632 23635
imp 23636 89
imp 23637 89
imp 320 23638
imp 23639 89
imp 23640 89
imp 1858 23641
imp 23642 89
imp 23643 89
all 23644
imp 23645 89
imp 23646 89
all 23647
imp 23648 89
imp 256 23649
all 23650
spec 23651 208 6212
spec 23627 1 23652
spec 107 208 6212
mp 23626 23653 23654
gen 23655
intro 23656
all 23627
imp 23621 23658
all 23659
= 7 0
imp 23661 89
all 23662
imp 23663 89
imp 23664 1224
all 23665
ind 23621
spec 196 1 6212
imp 112 201
imp 489 23669
spec 17171 0 17172
spec 23670 1 23671
mp 23664 23672 6212
mp 112 23673 11675
mp 195 23668 23674
intro 23675
dne 23676
intro 23677
gen 23678
mp 23666 23667 23679
imp 1242 89
imp 1158 1762
imp 319 1762
imp 21733 7742
imp 23684 89
imp 23685 89
all 23686
imp 23687 89
imp 2471 1207
imp 1200 23689
imp 23690 89
imp 23688 23691
imp 23692 89
imp 23693 89
imp 23683 23694
imp 23695 89
imp 23696 89
imp 23682 23697
imp 23698 89
imp 23699 89
all 23700
imp 23701 89
spec 23552 0 6212
imp 1242 1762
= 64 5
imp 23705 89
imp 21641 23706
imp 23707 89
imp 23708 89
all 23709
imp 23710 89
imp 207 1262
imp 1256 23712
imp 23713 89
imp 23711 23714
imp 23715 89
imp 23716 89
imp 23229 23717
imp 23718 89
imp 23719 89
imp 23704 23720
imp 23721 89
spec 23700 1 6212
mp 23704 6212 23244
imp 22566 758
imp 23725 89
imp 23726 89
imp 485 23727
imp 23728 89
imp 23729 89
all 23730
imp 23731 89
imp 23732 89
all 23733
imp 23734 89
imp 56 89
imp 23735 23736
imp 23737 89
spec 23709 51 6212
spec 769 17 6212
mp 23735 6212 23740
spec 56 1 6212
mp 56 23741 23742
intro 23743
mp 23738 23739 23744
intro 23745
mp 23711 6212 23746
mp 23713 23747 19796
intro 23748
mp 23716 23245 23749
intro 23750
mp 23719 23724 23751
intro 23752
mp 23722 23723 23753
intro 23754
mp 23702 23703 23755
intro 23756
mp 23554 6212 23757
intro 23758
imp 11139 89
all 23760
imp 23761 89
imp 11171 89
all 23763
imp 23764 89
imp 364 23765
spec 23766 1 6212
+ 472 1
= 23768 17
imp 23769 89
all 23770
imp 23771 89
= 7 472
imp 23773 89
all 23774
imp 23775 89
s 10608
= 184 23777
imp 23778 89
all 23779
imp 23780 89
+ 23777 1
= 23782 5
imp 23783 89
all 23784
imp 23785 89
imp 23786 201
imp 23781 23787
s 55
spec 17171 23789 17172
spec 23788 5 23790
= 208 23789
= 6 1
imp 23793 201
spec 125 208 6212
spec 23794 23789 23795
= 1 472
= 472 1
+ 1 51
spec 15 1 6212
spec 14 51 23800
+ 5 51
= 1 23802
= 23802 1
s 8013
s 18326
= 23806 208
add0 1
law 23808
refl 23805
law 23810
subst 23807 8013 1 23809 23811
addS 1 0
law 23813
subst 23804 23805 208 23812 23814
refl 23799
law 23816
subst 23803 23799 208 23815 23817
= 472 208
refl 23789
law 23820
subst 23819 55 1 23742 23821
subst 23798 208 23799 23818 23822
subst 23798 23799 246 23801 23823
subst 23797 23789 246 23824 23821
subst 23793 23799 246 23801 23818
subst 23793 246 23789 23825 23826
mp 23792 23796 23827
mp 23776 23791 23828
= 300 17
imp 23830 89
all 23831
imp 23832 89
= 23768 299
imp 23834 89
all 23835
imp 23836 89
= 23782 11869
imp 23838 89
all 23839
imp 23840 89
= 17577 5
imp 23842 89
all 23843
imp 23844 89
imp 23845 23786
imp 23841 23846
s 10610
+ 23848 1
= 23849 17
imp 23850 89
all 23851
imp 23852 89
= 23849 5
imp 23854 89
all 23855
imp 23856 89
imp 123 23857
imp 23853 23858
all 23859
spec 140 23789 6212
spec 23860 788 23861
spec 23847 5 23862
= 23782 2012
imp 23864 89
all 23865
imp 23866 89
imp 123 23867
imp 689 23868
imp 1468 23869
= 23782 6693
imp 23871 89
all 23872
imp 23873 89
imp 123 23874
imp 689 23875
imp 1840 23876
all 23877
= 23782 163
imp 23879 89
all 23880
imp 23881 89
imp 123 23882
imp 689 23883
imp 1256 23884
all 23885
all 23886
spec 786 51 6212
spec 23887 127 23888
spec 23878 1 23889
spec 23870 1 23890
imp 1158 89
imp 11657 89
imp 23893 298
spec 258 127 6212
spec 23894 51 23895
mp 23892 23896 6212
mp 1200 23891 23897
subst 13750 0 1 11505 13847
subst 306 788 0 23899 16891
mp 319 6212 23900
intro 23901
mp 206 23902 11679
intro 23903
mp 10430 11676 23904
mp 250 23898 23905
spec 107 1 6212
mp 107 23906 23907
mp 23837 23863 23908
imp 19187 23845
spec 125 788 6212
spec 23910 5 23911
mp 1258 23912 6212
mp 23833 23909 23913
mp 23772 23829 23914
mp 256 23767 23915
imp 2544 89
all 23917
imp 23918 89
imp 11360 89
all 23920
imp 23921 89
imp 10799 89
all 23923
imp 23924 89
= 283 0
imp 10438 23926
imp 1507 23926
imp 20804 3437
all 23929
all 23930
imp 23931 23063
imp 23932 89
imp 23933 89
imp 485 23934
imp 23935 89
imp 23936 89
all 23937
imp 23938 89
imp 23939 89
all 23940
imp 23941 89
imp 23942 1545
imp 23943 89
imp 23944 89
all 23945
imp 23946 89
imp 23947 10463
imp 23948 89
imp 23949 89
imp 23928 23950
imp 23951 89
imp 23952 89
imp 23927 23953
imp 23954 89
imp 23955 89
all 23956
imp 23957 89
spec 23923 183 6212
= 183 0
imp 2297 23960
imp 1320 23960
imp 20759 2315
all 23963
all 23964
imp 23965 22975
imp 23966 89
imp 23967 89
imp 485 23968
imp 23969 89
imp 23970 89
all 23971
imp 23972 89
imp 23973 89
all 23974
imp 23975 89
= 1457 262
imp 23977 89
imp 23976 23978
imp 23979 89
imp 23980 89
all 23981
imp 23982 89
imp 1363 2342
imp 2281 23984
imp 23985 89
imp 23983 23986
imp 23987 89
imp 23988 89
imp 23962 23989
imp 23990 89
imp 23991 89
imp 23961 23992
imp 23993 89
spec 23956 5 6212
mp 2297 6212 6212
intro 23996
dne 23997
intro 23998
mp 23961 6212 23999
mp 1320 6212 6212
intro 24001
dne 24002
intro 24003
mp 23962 6212 24004
imp 21792 1815
all 24006
all 24007
= 22186 21798
imp 24009 89
all 24010
imp 24011 89
+ 21803 18889
= 17 24013
imp 24014 89
all 24015
imp 24016 89
imp 24017 89
imp 24012 24018
imp 24019 89
imp 24020 89
imp 24008 24021
imp 24022 89
imp 24023 89
imp 485 24024
imp 24025 89
imp 24026 89
all 24027
imp 24028 89
imp 24029 89
all 24030
imp 24031 89
* 13079 5
= 24033 142
imp 24034 89
imp 24032 24035
imp 24036 89
spec 23981 13079 6212
= 20972 20767
imp 24039 89
all 24040
imp 24041 89
+ 20772 20970
= 17 24043
imp 24044 89
all 24045
imp 24046 89
imp 24047 89
imp 24042 24048
imp 24049 89
imp 24050 89
imp 23965 24051
imp 24052 89
imp 24053 89
imp 485 24054
imp 24055 89
imp 24056 89
all 24057
imp 24058 89
imp 24059 89
all 24060
imp 24061 89
imp 2368 24062
spec 21043 17 21044
spec 24063 1 24064
mp 1873 24065 6212
mp 24032 6212 24066
* 576 17
= 24068 1
* 490 64
* 575 11081
= 24071 1
= 24071 2337
refl 24070
law 24074
subst 24073 64 127 6212 24075
subst 24072 11892 142 6212 24076
* 1 491
= 1 24071
* 1 6693
* 5 18553
= 24081 59
refl 24080
law 24083
subst 24082 6693 491 18556 24084
spec 18430 5 18431
* 1841 5
* 13105 17
= 24088 1457
refl 24087
law 24090
subst 24089 1841 13079 18436 24091
= 1 24088
spec 13108 5 18446
subst 24093 24087 24070 24094 24091
subst 24072 24087 24033 24092 24095
subst 24072 24033 24080 24086 24096
subst 24072 24080 24078 24085 24097
subst 24079 24070 24078 24098 24075
subst 24069 24080 24078 24085 24086
subst 24069 24078 24070 24099 24100
subst 24069 24070 142 24077 24101
mp 24034 24067 24102
intro 24103
mp 24037 24038 24104
intro 24105
mp 23983 6212 24106
mp 2281 6212 6212
= 2337 0
subst 1499 127 0 6212 14057
mul0 490
law 24111
subst 24109 0 127 24110 24112
= 1 21319
refl 11892
law 24115
subst 24114 11892 142 6212 24116
subst 4484 11892 0 24113 24117
mp 1320 6212 24118
intro 24119
mp 1257 24108 24120
intro 24121
intro 24122
mp 23985 24107 24123
intro 24124
mp 23988 24005 24125
intro 24126
mp 23991 24000 24127
intro 24128
mp 23994 23995 24129
intro 24130
mp 23958 23959 24131
intro 24132
intro 24133
mp 1190 6212 6212
intro 24135
intro 24136
mp 23628 6212 24137
intro 24138
dne 24139
mp 1190 24134 24140
intro 24141
mp 1873 6212 6212
intro 24143
intro 24144
mp 23628 6212 24145
intro 24146
dne 24147
mp 1873 24142 24148
intro 24149
mp 23629 24150 6212
mp 23925 6212 24151
intro 24152
gen 24153
mp 23631 6212 24154
intro 24155
dne 24156
intro 24157
mp 23634 6212 6212
intro 24159
intro 24160
mp 23636 6212 24161
intro 24162
dne 24163
mp 23634 24158 24164
intro 24165
mp 23632 6212 6212
intro 24167
intro 24168
mp 23636 6212 24169
intro 24170
dne 24171
mp 23632 24166 24172
intro 24173
mp 23637 6212 6212
intro 24175
intro 24176
mp 23639 6212 24177
intro 24178
dne 24179
mp 23637 24174 24180
intro 24181
mp 23639 6212 20458
intro 24183
dne 24184
mp 320 24182 24185
intro 24186
mp 23640 6212 6212
intro 24188
intro 24189
mp 23642 6212 24190
intro 24191
dne 24192
mp 23640 24187 24193
intro 24194
mp 1858 6212 6212
intro 24196
intro 24197
mp 23642 6212 24198
intro 24199
dne 24200
mp 1858 24195 24201
intro 24202
mp 23643 24203 6212
mp 23922 6212 24204
intro 24205
gen 24206
mp 23645 6212 24207
intro 24208
dne 24209
mp 23919 6212 24210
intro 24211
gen 24212
mp 23648 23916 24213
intro 24214
dne 24215
mp 23762 6212 24216
intro 24217
gen 24218
mp 1260 6212 24219
intro 24220
dne 24221
mp 23554 6212 24222
intro 24223
mp 1262 23759 24224
intro 24225
dne 24226
mp 23554 6212 24227
intro 24228
mp 206 6212 6212
intro 24230
dne 24231
intro 24232
intro 24233
mp 23713 23747 24234
intro 24235
mp 23716 23245 24236
intro 24237
mp 23719 23724 24238
intro 24239
mp 23722 23723 24240
intro 24241
mp 23702 23703 24242
intro 24243
mp 23554 6212 24244
intro 24245
mp 207 24229 24246
intro 24247
dne 24248
mp 23554 6212 24249
intro 24250
intro 11490
mp 23713 23747 24252
intro 24253
mp 23716 23245 24254
intro 24255
mp 23719 23724 24256
intro 24257
mp 23722 23723 24258
intro 24259
mp 23702 23703 24260
intro 24261
mp 23554 6212 24262
intro 24263
mp 23681 24251 24264
intro 24265
dne 24266
intro 24267
imp 328 23765
spec 24269 1 6212
imp 136 201
imp 1106 24271
spec 17171 5 17172
spec 24272 17 24273
mp 256 24274 6212
= 284 6
imp 24276 89
all 24277
imp 24278 89
imp 24279 136
spec 737 5 6212
spec 24280 17 24281
mp 378 24282 6212
mp 864 24275 24283
mp 364 24270 24284
intro 24285
gen 24286
mp 23651 24268 24287
intro 24288
gen 24289
intro 24290
gen 24291
mp 23660 23680 24292
mp 23622 23657 24293
gen 24294
mp 1226 23619 24295
intro 24296
s 16697
+ 24298 1
= 24299 21798
imp 24300 89
all 24301
imp 24302 89
+ 21803 16697
= 17 24304
imp 24305 89
all 24306
imp 24307 89
imp 24308 89
imp 24303 24309
imp 24310 89
imp 24311 89
imp 22873 24312
imp 24313 89
imp 24314 89
imp 485 24315
imp 24316 89
imp 24317 89
all 24318
imp 24319 89
imp 24320 89
all 24321
imp 24322 89
s 16794
+ 24324 1
= 24325 20767
imp 24326 89
all 24327
imp 24328 89
+ 20772 16794
= 17 24330
imp 24331 89
all 24332
imp 24333 89
imp 24334 89
imp 24329 24335
imp 24336 89
imp 24337 89
imp 22962 24338
imp 24339 89
imp 24340 89
imp 485 24341
imp 24342 89
imp 24343 89
all 24344
imp 24345 89
imp 24346 89
all 24347
imp 24348 89
= 7 866
imp 24350 89
all 24351
imp 24352 89
* 1 866
+ 24354 5
= 490 24355
imp 24356 89
all 24357
imp 24358 89
imp 24359 89
imp 24353 24360
imp 24361 89
imp 24362 420
imp 20759 24363
all 24364
all 24365
imp 24366 89
imp 24337 24367
imp 24368 89
imp 24369 89
all 24370
imp 24371 89
imp 24372 89
all 24373
imp 988 420
imp 20804 24375
all 24376
all 24377
imp 24378 89
imp 23062 24379
imp 24380 89
imp 24381 89
all 24382
imp 24383 89
imp 24384 89
all 24385
imp 24386 89
= 1089 1058
imp 24388 89
all 24389
imp 24390 89
imp 24391 89
imp 1056 24392
imp 24393 89
imp 24394 420
imp 701 24395
all 24396
all 24397
imp 24398 89
imp 718 24399
imp 24400 89
imp 24401 89
all 24402
imp 24403 89
imp 24404 89
all 24405
imp 24406 89
all 24407
all 24408
spec 1081 5 6212
spec 24409 1 24410
spec 1079 283 24411
spec 24387 2198 24412
* 490 627
s 24414
+ 24415 1
= 24416 20813
imp 24417 89
all 24418
imp 24419 89
+ 20818 24414
= 17 24421
imp 24422 89
all 24423
imp 24424 89
imp 24425 89
imp 24420 24426
imp 24427 89
imp 24428 89
imp 23050 24429
imp 24430 89
imp 24431 89
imp 485 24432
imp 24433 89
imp 24434 89
all 24435
imp 24436 89
imp 24437 89
all 24438
imp 24439 89
imp 20849 1815
all 24441
all 24442
* 575 1089
s 24444
+ 24445 1
= 24446 20855
imp 24447 89
all 24448
imp 24449 89
+ 20860 24444
= 17 24451
imp 24452 89
all 24453
imp 24454 89
imp 24455 89
imp 24450 24456
imp 24457 89
imp 24458 89
imp 24443 24459
imp 24460 89
imp 24461 89
imp 485 24462
imp 24463 89
imp 24464 89
all 24465
imp 24466 89
imp 24467 89
all 24468
imp 24469 89
= 127 478
imp 24471 89
all 24472
imp 24473 89
imp 24474 89
imp 476 24475
imp 24476 89
= 262 413
imp 24478 89
all 24479
imp 24480 89
imp 24481 89
imp 411 24482
imp 24483 89
= 262 1434
imp 24485 89
all 24486
imp 24487 89
imp 24488 89
imp 1433 24489
imp 24490 89
imp 24484 24491
imp 20804 24492
all 24493
all 24494
= 127 24421
imp 24496 89
all 24497
imp 24498 89
imp 24499 89
imp 24420 24500
imp 24501 89
imp 24502 89
imp 24495 24503
imp 24504 89
imp 24505 89
imp 24477 24506
imp 24507 89
imp 24508 89
all 24509
imp 24510 89
spec 24468 5 6212
spec 24509 1 6212
= 470 23848
imp 24514 89
all 24515
imp 24516 89
* 1 23848
+ 24518 51
= 142 24519
imp 24520 89
all 24521
imp 24522 89
imp 24523 89
imp 24517 24524
imp 24525 89
= 246 570
imp 24527 89
all 24528
imp 24529 89
= 246 1516
imp 24531 89
all 24532
imp 24533 89
* 51 142
s 24535
= 7 24536
imp 24537 89
all 24538
imp 24539 89
* 1 24536
+ 24541 5
= 262 24542
imp 24543 89
all 24544
imp 24545 89
imp 24546 89
imp 24540 24547
imp 24548 89
= 7 23777
imp 24550 89
all 24551
imp 24552 89
* 1 23777
+ 24554 5
= 127 24555
imp 24556 89
all 24557
imp 24558 89
imp 24559 89
imp 24553 24560
imp 24561 89
imp 24549 24562
imp 24534 24563
spec 24365 0 6212
spec 24564 51 24565
spec 545 262 6212
mp 24530 24566 24567
mp 24526 24568 6212
mp 485 6212 24569
= 5 575
imp 24571 89
* 494 262
s 24573
= 1162 24574
imp 24575 89
all 24576
imp 24577 89
* 1 24574
+ 24579 1160
= 490 24580
imp 24581 89
all 24582
imp 24583 89
imp 24584 89
imp 24578 24585
imp 24586 89
+ 494 1
= 24588 2874
imp 24589 89
all 24590
imp 24591 89
s 283
+ 24593 1
= 24594 3193
imp 24595 89
all 24596
imp 24597 89
* 24593 490
s 24599
= 7 24600
imp 24601 89
all 24602
imp 24603 89
* 1 24600
+ 24605 5
= 575 24606
imp 24607 89
all 24608
imp 24609 89
imp 24610 89
imp 24604 24611
imp 24612 89
* 24593 142
s 24614
= 7 24615
imp 24616 89
all 24617
imp 24618 89
* 1 24615
+ 24620 5
= 262 24621
imp 24622 89
all 24623
imp 24624 89
imp 24625 89
imp 24619 24626
imp 24627 89
imp 24613 24628
imp 24598 24629
imp 1065 24362
imp 20849 24631
all 24632
spec 24633 6 6212
spec 24630 8001 24634
= 24594 6
imp 24636 89
all 24637
imp 24638 89
imp 17168 24639
spec 190 6 6212
spec 24640 575 24641
mp 1325 24642 6212
mp 24592 24635 24643
* 283 490
s 24645
= 7 24646
imp 24647 89
all 24648
imp 24649 89
* 1 24646
+ 24651 5
= 575 24652
imp 24653 89
all 24654
imp 24655 89
imp 24656 89
imp 24650 24657
imp 24658 89
= 1429 24600
imp 24660 89
all 24661
imp 24662 89
+ 24605 1427
= 575 24664
imp 24665 89
all 24666
imp 24667 89
imp 24668 89
imp 24663 24669
imp 24670 89
imp 24659 24671
imp 17838 24672
* 494 575
s 24674
= 1802 24675
imp 24676 89
all 24677
imp 24678 89
* 1 24675
+ 24680 1800
= 627 24681
imp 24682 89
all 24683
imp 24684 89
imp 24685 89
imp 24679 24686
imp 24687 89
imp 1065 24688
imp 2869 24689
all 24690
spec 24691 5 6212
spec 24673 1 24692
mp 1325 24693 6212
all 24633
imp 20892 1099
all 24696
all 24697
= 284 3193
imp 24699 89
all 24700
imp 24701 89
imp 461 24659
imp 24702 24703
imp 24698 24704
= 184 4189
imp 24706 89
all 24707
imp 24708 89
* 183 1089
s 24710
= 7 24711
imp 24712 89
all 24713
imp 24714 89
* 1 24711
+ 24716 5
= 1426 24717
imp 24718 89
all 24719
imp 24720 89
imp 24721 89
imp 24715 24722
imp 24723 89
imp 24724 1065
imp 24709 24725
all 24726
all 24727
imp 24362 1065
imp 20849 24729
imp 24728 24730
all 24731
* 183 1426
s 24733
= 7 24734
imp 24735 89
all 24736
imp 24737 89
* 1 24734
+ 24739 5
= 1799 24740
imp 24741 89
all 24742
imp 24743 89
imp 24744 89
imp 24738 24745
imp 24746 89
imp 24747 1098
imp 973 24748
all 24749
all 24750
imp 988 1098
imp 1106 24752
imp 24751 24753
all 24754
all 24755
* 183 1799
s 24757
= 7 24758
imp 24759 89
all 24760
imp 24761 89
* 1 24758
+ 24763 5
= 2299 24764
imp 24765 89
all 24766
imp 24767 89
imp 24768 89
imp 24762 24769
imp 24770 89
= 1426 981
imp 24772 89
all 24773
imp 24774 89
imp 24775 89
imp 979 24776
imp 24777 89
imp 24771 24778
imp 973 24779
all 24780
all 24781
= 627 1029
imp 24783 89
all 24784
imp 24785 89
imp 24786 89
imp 1027 24787
imp 24788 89
imp 24789 24724
imp 1106 24790
imp 24782 24791
all 24792
all 24793
all 24794
* 183 2299
s 24796
= 7 24797
imp 24798 89
all 24799
imp 24800 89
* 1 24797
+ 24802 5
= 2655 24803
imp 24804 89
all 24805
imp 24806 89
imp 24807 89
imp 24801 24808
imp 24809 89
imp 24810 988
imp 973 24811
all 24812
all 24813
imp 1113 24747
imp 1106 24815
imp 24814 24816
all 24817
all 24818
all 24819
all 24820
= 2728 1091
imp 24822 89
all 24823
imp 24824 89
imp 24825 89
imp 1088 24826
imp 24827 89
imp 24828 988
imp 973 24829
all 24830
all 24831
= 2299 981
imp 24833 89
all 24834
imp 24835 89
imp 24836 89
imp 979 24837
imp 24838 89
imp 1113 24839
imp 1106 24840
imp 24832 24841
all 24842
all 24843
all 24844
all 24845
all 24846
spec 1122 262 6212
spec 24847 142 24848
spec 24821 127 24849
spec 24795 17 24850
spec 24756 1516 24851
spec 24732 5 24852
spec 24705 1 24853
mp 24695 24854 6212
mp 20759 24855 6212
mp 420 24856 6212
mp 24362 24694 24857
mp 24587 24644 24858
intro 24859
= 25 627
imp 24861 89
all 24862
imp 24863 89
imp 307 17168
imp 136 24865
spec 225 5 6212
spec 24866 575 24867
spec 24280 575 24281
mp 20759 24869 6212
mp 24864 24868 24870
mp 24572 24871 6212
mp 1325 24860 24872
mp 1174 6212 24873
intro 24874
* 17 1426
s 24876
+ 24877 1
s 6
* 24879 142
s 24880
= 24878 24881
imp 24882 89
all 24883
imp 24884 89
* 1 24881
+ 24886 24876
= 262 24887
imp 24888 89
all 24889
imp 24890 89
imp 24891 89
imp 24885 24892
imp 24893 89
subst 1232 5 575 6212 10588
* 20896 142
s 24896
= 1429 24897
imp 24898 89
all 24899
imp 24900 89
* 1 24897
+ 24902 1427
= 262 24903
imp 24904 89
all 24905
imp 24906 89
imp 24907 89
imp 24901 24908
imp 24909 89
* 2874 127
s 24911
= 7 24912
imp 24913 89
all 24914
imp 24915 89
* 1 24912
+ 24917 5
= 142 24918
imp 24919 89
all 24920
imp 24921 89
imp 24922 89
imp 24916 24923
imp 24924 89
= 2873 24912
imp 24926 89
all 24927
imp 24928 89
+ 24917 575
= 142 24930
imp 24931 89
all 24932
imp 24933 89
imp 24934 89
imp 24929 24935
imp 24936 89
* 3193 142
s 24938
= 4027 24939
imp 24940 89
all 24941
imp 24942 89
* 1 24939
+ 24944 627
= 262 24945
imp 24946 89
all 24947
imp 24948 89
imp 24949 89
imp 24943 24950
imp 24951 89
= 7 24939
imp 24953 89
all 24954
imp 24955 89
+ 24944 5
= 262 24957
imp 24958 89
all 24959
imp 24960 89
imp 24961 89
imp 24956 24962
imp 24963 89
imp 24964 8172
imp 24952 24965
* 2748 262
s 24967
= 184 24968
imp 24969 89
all 24970
imp 24971 89
* 1 24968
+ 24973 17
= 490 24974
imp 24975 89
all 24976
imp 24977 89
imp 24978 89
imp 24972 24979
imp 24980 89
= 7 24968
imp 24982 89
all 24983
imp 24984 89
+ 24973 5
= 490 24986
imp 24987 89
all 24988
imp 24989 89
imp 24990 89
imp 24985 24991
imp 24992 89
imp 24993 119
imp 24981 24994
all 24995
= 184 24646
imp 24997 89
all 24998
imp 24999 89
+ 24651 17
= 575 25001
imp 25002 89
all 25003
imp 25004 89
imp 25005 89
imp 25000 25006
imp 25007 89
imp 24659 119
imp 25008 25009
all 25010
all 25011
= 627 442
imp 25013 89
all 25014
imp 25015 89
imp 25016 89
imp 440 25017
imp 25018 89
= 627 454
imp 25020 89
all 25021
imp 25022 89
imp 25023 89
imp 453 25024
imp 25025 89
imp 25026 119
imp 25019 25027
all 25028
all 25029
all 25030
spec 467 127 6212
spec 25031 17 25032
spec 25012 575 25033
spec 24996 490 25034
spec 24966 1 25035
* 2874 262
s 25037
= 2873 25038
imp 25039 89
all 25040
imp 25041 89
* 1 25038
+ 25043 575
= 490 25044
imp 25045 89
all 25046
imp 25047 89
imp 25048 89
imp 25042 25049
imp 25050 89
= 4027 2874
imp 25052 89
all 25053
imp 25054 89
= 3194 3193
imp 25056 89
all 25057
imp 25058 89
* 3193 490
s 25060
= 7 25061
imp 25062 89
all 25063
imp 25064 89
* 1 25061
+ 25066 5
= 575 25067
imp 25068 89
all 25069
imp 25070 89
imp 25071 89
imp 25065 25072
imp 25073 89
imp 25074 24964
imp 25059 25075
spec 24633 575 6212
spec 25076 490 25077
spec 107 1516 6212
mp 25055 25078 25079
mp 25051 25080 6212
mp 24937 25036 25081
= 184 906
imp 25083 89
all 25084
imp 25085 89
* 1 906
+ 25087 17
= 262 25088
imp 25089 89
all 25090
imp 25091 89
imp 25092 89
imp 25086 25093
imp 25094 89
subst 25095 5 575 6212 6212
mp 24925 25082 25096
subst 24910 490 1 25097 6212
subst 24894 575 5 24895 25098
mp 1174 6212 25099
intro 25100
mp 24572 24875 25101
intro 25102
dne 25103
intro 25104
intro 25105
gen 25106
gen 25107
mp 22962 6212 25108
mp 24337 25109 6212
intro 25110
mp 24340 24570 25111
intro 25112
mp 24343 24513 25113
intro 25114
mp 24511 24512 25115
intro 25116
intro 25117
mp 24366 6212 6212
intro 25119
intro 25120
mp 24368 6212 25121
intro 25122
dne 25123
mp 24366 25118 25124
intro 25125
mp 24337 6212 6212
intro 25127
intro 25128
mp 24368 6212 25129
intro 25130
dne 25131
mp 24337 25126 25132
intro 25133
mp 24369 25134 6212
mp 24470 6212 25135
intro 25136
gen 25137
mp 24371 6212 25138
intro 25139
dne 25140
mp 24440 6212 25141
intro 25142
gen 25143
mp 24374 24413 25144
intro 25145
dne 25146
intro 25147
mp 718 6212 6212
intro 25149
intro 25150
mp 720 6212 25151
intro 25152
dne 25153
mp 718 25148 25154
intro 25155
mp 704 6212 6212
intro 25157
intro 25158
mp 720 6212 25159
intro 25160
dne 25161
mp 704 25156 25162
intro 25163
mp 721 6212 6212
intro 25165
intro 25166
mp 723 6212 25167
intro 25168
dne 25169
mp 721 25164 25170
intro 25171
mp 485 6212 6212
intro 25173
intro 25174
mp 723 6212 25175
intro 25176
dne 25177
mp 485 25172 25178
intro 25179
mp 724 25180 6212
mp 24349 6212 25181
intro 25182
gen 25183
mp 726 6212 25184
intro 25185
dne 25186
mp 24323 6212 25187
intro 25188
gen 25189
mp 729 6212 25190
intro 25191
dne 25192
intro 25193
gen 25194
gen 25195
gen 25196
mp 1154 24297 25197
intro 25198
* 283 575
s 25200
= 7 25201
imp 25202 89
all 25203
imp 25204 89
* 1 25201
+ 25206 5
= 627 25207
imp 25208 89
all 25209
imp 25210 89
imp 25211 89
imp 25205 25212
imp 25213 89
imp 25214 89
all 25215
imp 1098 89
all 25217
imp 25218 89
= 1426 413
imp 25220 89
all 25221
imp 25222 89
imp 25223 89
imp 411 25224
imp 25225 89
imp 25226 89
all 25227
imp 25228 89
all 25229
spec 568 490 6212
spec 25230 262 25231
spec 25219 5 25232
= 184 25201
imp 25234 89
all 25235
imp 25236 89
+ 25206 17
= 627 25238
imp 25239 89
all 25240
imp 25241 89
imp 25242 89
imp 25237 25243
imp 25244 89
* 260 627
s 25246
= 7 25247
imp 25248 89
all 25249
imp 25250 89
* 1 25247
+ 25252 5
= 1089 25253
imp 25254 89
all 25255
imp 25256 89
imp 25257 89
imp 25251 25258
imp 25259 89
= 184 869
imp 25261 89
all 25262
imp 25263 89
* 1 869
+ 25265 17
= 490 25266
imp 25267 89
all 25268
imp 25269 89
imp 25270 89
imp 25264 25271
imp 25272 89
= 7 869
imp 25274 89
all 25275
imp 25276 89
+ 25265 5
= 490 25278
imp 25279 89
all 25280
imp 25281 89
imp 25282 89
imp 25277 25283
imp 25284 89
* 260 490
s 25286
= 184 25287
imp 25288 89
all 25289
imp 25290 89
* 1 25287
+ 25292 17
= 575 25293
imp 25294 89
all 25295
imp 25296 89
imp 25297 89
imp 25291 25298
imp 25299 89
= 7 25287
imp 25301 89
all 25302
imp 25303 89
+ 25292 5
= 575 25305
imp 25306 89
all 25307
imp 25308 89
imp 25309 89
imp 25304 25310
imp 25311 89
imp 25312 119
imp 25300 25313
* 263 575
s 25315
= 184 25316
imp 25317 89
all 25318
imp 25319 89
* 1 25316
+ 25321 17
= 627 25322
imp 25323 89
all 25324
imp 25325 89
imp 25326 89
imp 25320 25327
imp 25328 89
= 7 25316
imp 25330 89
all 25331
imp 25332 89
+ 25321 5
= 627 25334
imp 25335 89
all 25336
imp 25337 89
imp 25338 89
imp 25333 25339
imp 25340 89
imp 25341 119
imp 25329 25342
all 25343
* 283 627
s 25345
= 184 25346
imp 25347 89
all 25348
imp 25349 89
* 1 25346
+ 25351 17
= 1089 25352
imp 25353 89
all 25354
imp 25355 89
imp 25356 89
imp 25350 25357
imp 25358 89
= 7 25346
imp 25360 89
all 25361
imp 25362 89
+ 25351 5
= 1089 25364
imp 25365 89
all 25366
imp 25367 89
imp 25368 89
imp 25363 25369
imp 25370 89
imp 25371 119
imp 25359 25372
all 25373
all 25374
= 1426 442
imp 25376 89
all 25377
imp 25378 89
imp 25379 89
imp 440 25380
imp 25381 89
= 1426 454
imp 25383 89
all 25384
imp 25385 89
imp 25386 89
imp 453 25387
imp 25388 89
imp 25389 119
imp 25382 25390
all 25391
all 25392
all 25393
spec 467 262 6212
spec 25394 142 25395
spec 25375 17 25396
spec 25344 1 25397
spec 25314 5 25398
= 284 142
imp 25400 89
all 25401
imp 25402 89
= 261 262
imp 25404 89
all 25405
imp 25406 89
imp 25260 25312
imp 25407 25408
imp 701 24725
all 25410
spec 25411 17 6212
spec 25409 1 25412
mp 25403 25413 6212
mp 25214 25414 6212
mp 25285 25399 25415
mp 25273 25416 6212
subst 25260 1 5 25417 6212
mp 25245 6212 25418
intro 25419
gen 25420
mp 25216 25233 25421
intro 25422
dne 25423
intro 25424
intro 25425
intro 25426
gen 25427
gen 25428
gen 25429
gen 25430
gen 25431
gen 25432
gen 25433
mp 1123 25199 25434
intro 25435
imp 853 815
imp 250 25437
all 25438
+ 262 17
+ 25440 1
= 25441 5
imp 25442 89
all 25443
imp 25444 89
imp 25445 89
imp 25439 25446
imp 25447 89
imp 25448 89
imp 250 25449
imp 25450 89
imp 25451 89
all 25452
+ 12166 1
= 25454 5
imp 25455 89
all 25456
imp 25457 89
imp 25458 89
imp 818 25459
imp 25460 89
imp 25461 89
imp 250 25462
imp 25463 89
imp 25464 89
all 25465
imp 25466 89
spec 828 128 6212
spec 25467 5 25468
imp 1098 420
imp 626 25470
all 25471
all 25472
imp 25473 89
imp 1400 25474
imp 25475 89
imp 25476 89
all 25477
imp 25478 89
imp 25479 89
all 25480
imp 25481 89
imp 1065 1036
imp 701 25483
all 25484
all 25485
imp 25486 89
all 25487
imp 19990 815
imp 250 25489
all 25490
= 1792 5
imp 25492 89
all 25493
imp 25494 89
imp 1098 1036
imp 626 25496
all 25497
all 25498
imp 25499 89
all 25500
imp 25501 89
imp 25495 25502
imp 25491 25503
imp 250 25504
imp 24724 1036
imp 973 25506
all 25507
all 25508
imp 25509 89
all 25510
imp 25511 89
imp 20095 25512
imp 818 25513
imp 250 25514
all 25515
= 10434 5
imp 25517 89
all 25518
imp 25519 89
= 1799 981
imp 25521 89
all 25522
imp 25523 89
imp 25524 89
imp 979 25525
imp 25526 89
imp 25527 1036
imp 973 25528
all 25529
all 25530
imp 25531 89
all 25532
imp 25533 89
imp 25520 25534
imp 818 25535
imp 250 25536
all 25537
all 25538
spec 1049 142 6212
spec 25539 127 25540
spec 25516 17 25541
spec 25505 1 25542
mp 250 25543 6212
mp 25439 25544 6212
= 1419 25440
imp 25546 89
all 25547
imp 25548 89
= 1792 12166
imp 25550 89
all 25551
imp 25552 89
imp 25458 25495
imp 25553 25554
imp 123 20095
imp 20059 25556
all 25557
spec 140 142 6212
spec 25558 19153 25559
spec 25555 1 25560
= 19153 19153
spec 25547 5 6212
refl 19153
law 25564
mp 25562 25563 25565
intro 25566
mp 25549 25561 25567
mp 25445 25568 6212
mp 11657 25545 25569
imp 24724 420
imp 1325 25571
all 25572
all 25573
imp 25574 89
imp 4148 25575
imp 25576 89
imp 25577 89
all 25578
imp 25579 89
imp 25580 89
all 25581
imp 25582 89
* 263 127
s 25584
= 261 25585
imp 25586 89
all 25587
imp 25588 89
* 1 25585
+ 25590 142
= 5 25591
imp 25592 89
all 25593
imp 25594 89
imp 25595 89
imp 25589 25596
imp 25597 89
= 142 24355
imp 25599 89
all 25600
imp 25601 89
imp 25602 89
imp 24353 25603
imp 25604 89
= 127 24355
imp 25606 89
all 25607
imp 25608 89
imp 25609 89
imp 24353 25610
imp 25611 89
imp 25605 25612
imp 626 25613
all 25614
all 25615
imp 25616 89
imp 25598 25617
imp 25618 89
imp 25619 89
all 25620
imp 19990 901
imp 250 25622
all 25623
= 8 490
imp 25625 89
all 25626
imp 25627 89
imp 25628 959
imp 250 25629
all 25630
* 570 142
s 25632
= 184 25633
imp 25634 89
all 25635
imp 25636 89
* 1 25633
+ 25638 17
= 5 25639
imp 25640 89
all 25641
imp 25642 89
imp 25643 89
imp 25637 25644
imp 25645 89
= 262 981
imp 25647 89
all 25648
imp 25649 89
imp 25650 89
imp 979 25651
imp 25652 89
imp 25653 995
imp 1325 25654
all 25655
all 25656
imp 25657 89
imp 25646 25658
imp 25659 89
imp 25660 89
all 25661
imp 25662 89
imp 811 25663
imp 25631 25664
imp 324 25665
imp 811 857
imp 250 25667
all 25668
= 5 25266
imp 25670 89
all 25671
imp 25672 89
imp 25673 89
imp 25264 25674
imp 25675 89
= 490 1058
imp 25677 89
all 25678
imp 25679 89
imp 25680 89
imp 1056 25681
imp 25682 89
= 127 1058
imp 25684 89
all 25685
imp 25686 89
imp 25687 89
imp 1056 25688
imp 25689 89
imp 25683 25690
imp 973 25691
all 25692
all 25693
imp 25694 89
imp 25676 25695
imp 25696 89
imp 25697 89
all 25698
imp 25699 89
imp 853 25700
imp 25669 25701
imp 849 25702
all 25703
spec 1011 1 6212
spec 1010 5 25705
spec 25704 127 25706
spec 25666 17 25707
mp 689 25708 6212
mp 25624 25709 6212
= 25454 17
imp 25711 89
all 25712
imp 25713 89
= 128 12166
imp 25715 89
all 25716
imp 25717 89
+ 575 142
= 143 25719
imp 25720 89
all 25721
imp 25722 89
+ 25719 1
= 25724 5
imp 25725 89
all 25726
imp 25727 89
imp 25728 1021
imp 25723 25729
spec 11660 25440 11661
spec 25730 5 25731
+ 17 262
= 25733 25440
spec 25716 262 6212
spec 18810 262 18811
mp 25734 25735 25736
intro 25737
mp 25718 25732 25738
mp 25714 25739 6212
mp 132 25710 25740
imp 24747 420
imp 1512 25742
all 25743
all 25744
imp 25745 89
imp 3114 25746
imp 25747 89
imp 25748 89
all 25749
imp 25750 89
imp 25751 89
all 25752
imp 25753 89
spec 25752 1 6212
imp 1098 25612
imp 626 25756
all 25757
all 25758
imp 25759 89
imp 25598 25760
imp 25761 89
spec 25578 17 6212
mp 25598 6212 6212
= 262 24652
imp 25765 89
all 25766
imp 25767 89
imp 25768 89
imp 24650 25769
imp 25770 89
= 142 24652
imp 25772 89
all 25773
imp 25774 89
imp 25775 89
imp 24650 25776
imp 25777 89
imp 25771 25778
imp 17818 25779
= 262 1058
imp 25781 89
all 25782
imp 25783 89
imp 25784 89
imp 1056 25785
imp 25786 89
imp 25683 25787
imp 1512 25788
all 25789
spec 25790 5 6212
spec 25780 1 25791
mp 626 25792 6212
* 283 1089
s 25794
= 7 25795
imp 25796 89
all 25797
imp 25798 89
* 1 25795
+ 25800 5
= 1426 25801
imp 25802 89
all 25803
imp 25804 89
imp 25805 89
imp 25799 25806
imp 25807 89
imp 25808 25771
imp 17818 25809
imp 24747 25683
imp 1512 25811
all 25812
spec 25813 5 6212
spec 25810 1 25814
mp 626 25815 6212
mp 1098 25816 6212
mp 25605 25793 25817
intro 25818
intro 25819
gen 25820
gen 25821
mp 25759 25764 25822
intro 25823
mp 25762 25763 25824
intro 25825
mp 25580 25755 25826
intro 25827
intro 25828
mp 25616 6212 6212
intro 25830
intro 25831
mp 25618 6212 25832
intro 25833
dne 25834
mp 25616 25829 25835
intro 25836
intro 25764
intro 25838
mp 25618 6212 25839
intro 25840
dne 25841
mp 25598 25837 25842
intro 25843
mp 25619 25844 6212
mp 25754 6212 25845
intro 25846
gen 25847
mp 25621 25741 25848
intro 25849
dne 25850
mp 25583 6212 25851
intro 25852
gen 25853
mp 25488 25570 25854
intro 25855
dne 25856
intro 25857
mp 25445 6212 6212
intro 25859
intro 25860
mp 25447 6212 25861
intro 25862
dne 25863
mp 25445 25858 25864
intro 25865
mp 25439 6212 6212
intro 25867
intro 25868
mp 25447 6212 25869
intro 25870
dne 25871
mp 25439 25866 25872
intro 25873
mp 25448 6212 6212
intro 25875
intro 25876
mp 25450 6212 25877
intro 25878
dne 25879
mp 25448 25874 25880
intro 25881
mp 250 6212 6212
intro 25883
intro 25884
mp 25450 6212 25885
intro 25886
dne 25887
mp 250 25882 25888
intro 25889
mp 25451 25890 6212
mp 25482 6212 25891
intro 25892
gen 25893
mp 25453 25469 25894
intro 25895
dne 25896
gen 25897
gen 25898
gen 25899
gen 25900
mp 1082 25436 25901
intro 25902
imp 1065 25612
imp 2132 25904
all 25905
all 25906
imp 25907 89
all 25908
imp 25909 89
imp 811 25910
all 25911
spec 25911 5 6212
mp 17033 25913 17059
intro 25914
= 184 260
imp 25916 89
all 25917
imp 25918 89
imp 25919 25904
all 25920
all 25921
imp 25922 89
all 25923
imp 25924 89
imp 364 25925
imp 25911 25926
all 25927
= 2 17
imp 25929 89
all 25930
imp 25931 89
imp 489 1037
all 25933
all 25934
imp 25935 89
all 25936
imp 25937 89
imp 25932 25938
ind 25911
= 0 413
imp 25941 89
all 25942
imp 25943 89
imp 25944 89
imp 411 25945
imp 25946 89
imp 24362 25947
imp 489 25948
all 25949
all 25950
spec 25936 0 6212
= 184 17
imp 25953 89
all 25954
imp 25955 89
spec 196 5 6212
= 284 0
imp 25958 89
all 25959
imp 25960 89
imp 112 17168
imp 25961 25962
= 261 17
imp 25964 89
all 25965
imp 25966 89
= 261 5
imp 25968 89
all 25969
imp 25970 89
imp 123 25971
imp 25967 25972
all 25973
spec 140 6 6212
spec 25974 0 25975
spec 25963 5 25976
mp 489 25977 6212
spec 112 5 6212
mp 25932 25978 25979
mp 25956 25957 25980
intro 25981
dne 25982
intro 25983
intro 25984
gen 25985
gen 25986
mp 25951 25952 25987
intro 25988
intro 25989
mp 25939 25940 25990
mp 811 6212 6212
= 184 263
imp 25993 89
all 25994
imp 25995 89
imp 1098 995
imp 25996 25997
all 25998
all 25999
imp 26000 89
all 26001
imp 26002 89
imp 24659 89
all 26004
imp 1065 89
all 26006
imp 26007 89
= 1089 413
imp 26009 89
all 26010
imp 26011 89
imp 26012 89
imp 411 26013
imp 26014 89
imp 26015 89
all 26016
imp 26017 89
all 26018
spec 568 262 6212
spec 26019 142 26020
spec 26008 5 26021
imp 24724 25690
imp 574 26023
all 26024
all 26025
imp 26026 89
all 26027
imp 26028 89
* 260 262
s 26030
= 184 26031
imp 26032 89
all 26033
imp 26034 89
* 1 26031
+ 26036 17
= 5 26037
imp 26038 89
all 26039
imp 26040 89
imp 26041 89
imp 26035 26042
imp 26043 89
imp 25787 25690
imp 701 26045
all 26046
all 26047
imp 26048 89
imp 26044 26049
imp 26050 89
imp 26051 89
all 26052
imp 19990 2183
imp 250 26054
all 26055
* 263 490
s 26057
= 184 26058
imp 26059 89
all 26060
imp 26061 89
* 1 26058
+ 26063 17
= 5 26064
imp 26065 89
all 26066
imp 26067 89
imp 26068 89
imp 26062 26069
imp 26070 89
= 490 1091
imp 26072 89
all 26073
imp 26074 89
imp 26075 89
imp 1088 26076
imp 26077 89
= 127 1091
imp 26079 89
all 26080
imp 26081 89
imp 26082 89
imp 1088 26083
imp 26084 89
imp 26078 26085
imp 626 26086
all 26087
all 26088
imp 26089 89
imp 26071 26090
imp 26091 89
imp 26092 89
all 26093
imp 26094 89
imp 19990 26095
imp 26056 26096
imp 2905 26097
imp 811 2561
imp 250 26099
all 26100
= 5 25238
imp 26102 89
all 26103
imp 26104 89
imp 26105 89
imp 25237 26106
imp 26107 89
= 575 24717
imp 26109 89
all 26110
imp 26111 89
imp 26112 89
imp 24715 26113
imp 26114 89
= 127 24717
imp 26116 89
all 26117
imp 26118 89
imp 26119 89
imp 24715 26120
imp 26121 89
imp 26115 26122
imp 973 26123
all 26124
all 26125
imp 26126 89
imp 26108 26127
imp 26128 89
imp 26129 89
all 26130
imp 26131 89
imp 25628 26132
imp 26101 26133
imp 4059 26134
all 26135
= 627 981
imp 26137 89
all 26138
imp 26139 89
imp 26140 89
imp 979 26141
imp 26142 89
imp 26143 995
imp 973 26144
all 26145
all 26146
imp 26147 89
imp 969 26148
imp 26149 89
imp 26150 89
all 26151
imp 26152 89
imp 811 26153
imp 962 26154
imp 324 26155
all 26156
all 26157
spec 1011 5 6212
spec 26158 127 26159
spec 26136 17 26160
spec 26098 1 26161
mp 849 26162 6212
= 8 575
imp 26164 89
all 26165
imp 26166 89
imp 26167 2183
imp 250 26168
spec 26169 1 6212
mp 250 26170 6212
= 143 490
imp 26172 89
all 26173
imp 26174 89
imp 11657 123
imp 17139 26176
spec 140 1 6212
spec 139 127 26178
spec 26177 262 26179
mp 853 26180 6212
mp 26175 26181 6212
mp 25628 26171 26182
intro 26183
intro 26184
gen 26185
mp 860 26163 26186
= 2293 142
imp 26188 89
all 26189
imp 26190 89
imp 25520 123
imp 24864 26192
spec 139 490 26178
spec 26193 127 26194
* 260 575
s 26196
= 7 26197
imp 26198 89
all 26199
imp 26200 89
* 1 26197
+ 26202 5
= 627 26203
imp 26204 89
all 26205
imp 26206 89
imp 26207 89
imp 26201 26208
imp 26209 89
= 8 627
imp 26211 89
all 26212
imp 26213 89
imp 26210 26214
= 8 1089
imp 26216 89
all 26217
imp 26218 89
imp 1098 26219
all 26220
= 8 1426
imp 26222 89
all 26223
imp 26224 89
imp 25226 26225
all 26226
all 26227
spec 1016 490 6212
spec 26228 262 26229
spec 26221 17 26230
spec 26215 1 26231
mp 24659 26232 6212
mp 26167 26195 26233
mp 26191 26234 6212
mp 853 26187 26235
imp 24747 26085
imp 21792 26237
all 26238
all 26239
imp 26240 89
all 26241
imp 26242 89
spec 26241 1 6212
= 5 262
imp 26245 89
= 284 575
imp 26247 89
all 26248
imp 26249 89
= 490 25364
imp 26251 89
all 26252
imp 26253 89
imp 26254 89
imp 25363 26255
imp 26256 89
= 142 25364
imp 26258 89
all 26259
imp 26260 89
imp 26261 89
imp 25363 26262
imp 26263 89
imp 26257 26264
imp 26250 26265
= 262 24717
imp 26267 89
all 26268
imp 26269 89
imp 26270 89
imp 24715 26271
imp 26272 89
imp 26115 26273
imp 1325 26274
all 26275
spec 26276 5 6212
spec 26266 1 26277
mp 701 26278 6212
* 283 1426
s 26280
= 7 26281
imp 26282 89
all 26283
imp 26284 89
* 1 26281
+ 26286 5
= 1799 26287
imp 26288 89
all 26289
imp 26290 89
imp 26291 89
imp 26285 26292
imp 26293 89
imp 26294 26257
imp 26250 26295
imp 24771 26115
imp 1325 26297
all 26298
spec 26299 5 6212
spec 26296 1 26300
mp 701 26301 6212
mp 24724 26302 6212
mp 25787 26279 26303
intro 26304
spec 24866 262 24867
spec 24280 262 24281
mp 574 26307 6212
mp 17144 26306 26308
mp 26246 26309 6212
mp 701 26305 26310
mp 25690 6212 26311
intro 26312
* 6 627
s 26314
= 184 26315
imp 26316 89
all 26317
imp 26318 89
* 1 26315
+ 26320 17
= 142 26321
imp 26322 89
all 26323
imp 26324 89
imp 26325 89
imp 26319 26326
imp 26327 89
subst 1232 5 262 6212 10588
* 570 1089
s 26330
= 7 26331
imp 26332 89
all 26333
imp 26334 89
* 1 26331
+ 26336 5
= 1426 26337
imp 26338 89
all 26339
imp 26340 89
imp 26341 89
imp 26335 26342
imp 26343 89
* 1516 627
s 26345
= 7 26346
imp 26347 89
all 26348
imp 26349 89
* 1 26346
+ 26351 5
= 142 26352
imp 26353 89
all 26354
imp 26355 89
imp 26356 89
imp 26350 26357
imp 26358 89
= 261 26331
imp 26360 89
all 26361
imp 26362 89
+ 26336 142
= 1426 26364
imp 26365 89
all 26366
imp 26367 89
imp 26368 89
imp 26363 26369
imp 26370 89
* 1516 1426
s 26372
= 4136 26373
imp 26374 89
all 26375
imp 26376 89
* 1 26373
+ 26378 262
= 1799 26379
imp 26380 89
all 26381
imp 26382 89
imp 26383 89
imp 26377 26384
imp 26385 89
= 7 26373
imp 26387 89
all 26388
imp 26389 89
+ 26378 5
= 1799 26391
imp 26392 89
all 26393
imp 26394 89
imp 26395 89
imp 26390 26396
imp 26397 89
imp 26398 4172
imp 26386 26399
* 2874 1799
s 26401
= 184 26402
imp 26403 89
all 26404
imp 26405 89
* 1 26402
+ 26407 17
= 2299 26408
imp 26409 89
all 26410
imp 26411 89
imp 26412 89
imp 26406 26413
imp 26414 89
= 7 26402
imp 26416 89
all 26417
imp 26418 89
+ 26407 5
= 2299 26420
imp 26421 89
all 26422
imp 26423 89
imp 26424 89
imp 26419 26425
imp 26426 89
imp 26427 119
imp 26415 26428
all 26429
* 283 2299
s 26431
= 184 26432
imp 26433 89
all 26434
imp 26435 89
* 1 26432
+ 26437 17
= 2655 26438
imp 26439 89
all 26440
imp 26441 89
imp 26442 89
imp 26436 26443
imp 26444 89
= 7 26432
imp 26446 89
all 26447
imp 26448 89
+ 26437 5
= 2655 26450
imp 26451 89
all 26452
imp 26453 89
imp 26454 89
imp 26449 26455
imp 26456 89
imp 26457 119
imp 26445 26458
all 26459
all 26460
= 2728 442
imp 26462 89
all 26463
imp 26464 89
imp 26465 89
imp 440 26466
imp 26467 89
= 2728 454
imp 26469 89
all 26470
imp 26471 89
imp 26472 89
imp 453 26473
imp 26474 89
imp 26475 119
imp 26468 26476
all 26477
all 26478
all 26479
spec 467 1089 6212
spec 26480 627 26481
spec 26461 262 26482
spec 26430 127 26483
spec 26400 1 26484
mp 26371 26485 6212
mp 26344 26486 6212
subst 26359 127 1 26487 6212
intro 26488
* 6 1426
s 26490
= 184 26491
imp 26492 89
all 26493
imp 26494 89
* 1 26491
+ 26496 17
= 1799 26497
imp 26498 89
all 26499
imp 26500 89
imp 26501 89
imp 26495 26502
imp 26503 89
refl 262
law 26505
subst 2562 262 5 26329 26506
subst 26504 5 262 26507 6212
mp 26344 26489 26508
subst 26328 262 5 26329 26509
mp 25690 6212 26510
intro 26511
mp 26246 26313 26512
intro 26513
dne 26514
intro 26515
intro 26516
gen 26517
gen 26518
mp 26026 26244 26519
intro 26520
intro 26521
mp 26048 6212 6212
intro 26523
intro 26524
mp 26050 6212 26525
intro 26526
dne 26527
mp 26048 26522 26528
intro 26529
mp 26044 6212 6212
intro 26531
intro 26532
mp 26050 6212 26533
intro 26534
dne 26535
mp 26044 26530 26536
intro 26537
mp 26051 26538 6212
mp 26243 6212 26539
intro 26540
gen 26541
mp 26053 26236 26542
intro 26543
dne 26544
mp 26029 6212 26545
intro 26546
gen 26547
mp 26005 26022 26548
intro 26549
dne 26550
mp 26003 6212 26551
intro 26552
gen 26553
mp 25909 25992 26554
intro 26555
dne 26556
intro 26557
= 25 183
imp 26559 89
all 26560
imp 26561 89
imp 201 123
imp 26562 26563
spec 139 208 26178
spec 26564 17 26565
spec 117 1 6212
mp 117 26566 26567
mp 364 26568 6212
mp 811 26558 26569
intro 26570
intro 26571
gen 26572
mp 25928 25991 26573
mp 25912 25915 26574
intro 26575
intro 26576
intro 26577
gen 26578
gen 26579
gen 26580
gen 26581
mp 1050 25903 26582
intro 26583
mp 417 6212 6212
intro 26585
intro 26586
mp 419 6212 26587
intro 26588
dne 26589
+ 5 412
= 26591 142
spec 17137 412 6212
* 5 436
+ 17 26594
= 26595 1
refl 142
law 26597
subst 11234 142 413 6212 26598
spec 17647 412 17648
subst 26596 413 142 26599 26600
mp 26592 26593 26601
intro 26602
mp 17139 6212 26603
intro 26604
gen 26605
mp 416 26590 26606
intro 26607
dne 26608
intro 26609
gen 26610
gen 26611
gen 26612
gen 26613
mp 1017 26584 26614
intro 26615
* 6 262
s 26617
* 26618 1
* 26031 17
s 26620
= 26619 26621
imp 26622 89
all 26623
imp 26624 89
imp 328 26625
all 26626
imp 26627 89
all 26628
imp 219 857
imp 250 26630
all 26631
* 6 490
s 26633
* 26634 1
* 24646 17
s 26636
= 26635 26637
imp 26638 89
all 26639
imp 26640 89
imp 364 26641
all 26642
imp 26643 89
all 26644
imp 26645 89
imp 26632 26646
imp 849 26647
spec 921 17 6212
spec 26648 5 26649
mp 324 26650 6212
mp 962 26651 6212
= 284 26031
imp 26653 89
all 26654
imp 26655 89
+ 26036 127
= 5 26657
imp 26658 89
all 26659
imp 26660 89
imp 26661 89
imp 26656 26662
imp 26663 89
imp 1065 25690
imp 701 26665
all 26666
all 26667
imp 26668 89
imp 26664 26669
imp 26670 89
imp 26671 89
all 26672
imp 26673 89
* 436 5
s 26675
* 435 262
+ 26677 17
* 26676 26678
+ 262 26679
= 26680 442
imp 26681 89
all 26682
imp 26683 89
imp 26684 89
imp 440 26685
imp 26686 89
* 26058 127
s 26688
* 26057 575
+ 26690 142
* 26689 26691
+ 575 26692
= 26693 981
imp 26694 89
all 26695
imp 26696 89
imp 26697 89
imp 979 26698
imp 26699 89
imp 988 26700
imp 973 26701
all 26702
all 26703
imp 26704 89
imp 26687 26705
imp 26706 89
s 421
* 406 142
+ 26709 5
* 26708 26710
+ 142 26711
spec 26672 26712 6212
= 25 435
imp 26714 89
all 26715
imp 26716 89
imp 136 24279
spec 190 5 6212
spec 26718 406 26719
= 143 435
imp 26721 89
all 26722
imp 26723 89
imp 11657 136
imp 20183 26725
imp 123 1021
imp 1729 26727
all 26728
spec 140 5 6212
spec 26729 127 26730
spec 26726 406 26731
mp 17053 26732 6212
+ 24535 1
= 26734 435
imp 26735 89
all 26736
imp 26737 89
= 143 24535
imp 26739 89
all 26740
imp 26741 89
* 51 262
= 1419 26743
imp 26744 89
all 26745
imp 26746 89
+ 26743 1
= 26748 5
imp 26749 89
all 26750
imp 26751 89
imp 26752 11657
imp 26747 26753
imp 123 25495
imp 20041 26755
all 26756
spec 140 127 6212
spec 26757 10610 26758
spec 26754 406 26759
= 127 10610
spec 19392 10610 19393
= 1 24535
refl 10610
law 26764
subst 26763 10610 127 8507 26765
mp 26761 26762 26766
mp 26742 26760 26767
= 143 142
imp 26769 89
all 26770
imp 26771 89
= 246 283
imp 26773 89
all 26774
imp 26775 89
= 246 260
imp 26777 89
all 26778
imp 26779 89
= 26748 268
imp 26781 89
all 26782
imp 26783 89
imp 11657 26784
imp 26780 26785
= 246 263
imp 26787 89
all 26788
imp 26789 89
+ 10608 1
= 26791 647
imp 26792 89
all 26793
imp 26794 89
imp 123 26795
imp 26790 26796
all 26797
= 26791 163
imp 26799 89
all 26800
imp 26801 89
imp 123 26802
imp 324 26803
all 26804
all 26805
spec 172 51 6212
spec 26806 183 26807
spec 26798 127 26808
spec 26786 127 26809
spec 545 17 6212
mp 26776 26810 26811
spec 107 127 6212
mp 26772 26812 26813
mp 26738 26768 26814
mp 26724 26733 26815
mp 26717 26720 26816
mp 440 6212 26817
* 1 26710
+ 26819 142
* 26820 407
+ 26821 5
= 26712 26822
spec 26682 26820 6212
s 936
* 26825 26678
+ 262 26826
* 1 26678
+ 26828 262
* 26829 436
+ 26830 17
= 26827 26831
* 26031 1
s 26833
* 26030 490
+ 26835 5
* 26834 26836
+ 490 26837
* 1 26836
+ 26839 490
* 26840 26031
+ 26841 5
= 26838 26842
all 26843
* 26058 1
s 26845
* 26057 17
+ 26847 5
* 26846 26848
+ 17 26849
* 1 26848
+ 26851 17
* 26852 26058
+ 26853 5
= 26850 26854
all 26855
all 26856
spec 934 406 6212
spec 26857 142 26858
spec 26844 5 26859
spec 26832 1 26860
mp 26823 26824 26861
intro 26862
mp 26684 26818 26863
intro 26864
mp 26687 6212 26865
* 975 1
= 26867 26692
imp 26868 89
all 26869
imp 26870 89
* 25201 1
= 26872 5
imp 26873 89
all 26874
imp 26875 89
+ 627 5
= 26877 25238
imp 26878 89
all 26879
imp 26880 89
imp 26881 89
imp 25237 26882
imp 26883 89
imp 26876 26884
imp 25245 26885
+ 26835 127
* 26621 26887
= 184 25247
imp 26889 89
all 26890
imp 26891 89
+ 25252 17
= 1089 26893
imp 26894 89
all 26895
imp 26896 89
imp 26897 89
imp 26892 26898
imp 26899 89
* 25247 1
= 26901 5
imp 26902 89
all 26903
imp 26904 89
+ 1089 5
= 26906 26893
imp 26907 89
all 26908
imp 26909 89
imp 26910 89
imp 26892 26911
imp 26912 89
imp 26905 26913
imp 26900 26914
all 26915
= 184 25795
imp 26917 89
all 26918
imp 26919 89
+ 25800 17
= 1426 26921
imp 26922 89
all 26923
imp 26924 89
imp 26925 89
imp 26920 26926
imp 26927 89
* 25795 1
= 26929 5
imp 26930 89
all 26931
imp 26932 89
+ 1426 5
= 26934 26921
imp 26935 89
all 26936
imp 26937 89
imp 26938 89
imp 26920 26939
imp 26940 89
imp 26933 26941
imp 26928 26942
all 26943
all 26944
= 1799 442
imp 26946 89
all 26947
imp 26948 89
imp 26949 89
imp 440 26950
imp 26951 89
+ 1799 5
= 26953 442
imp 26954 89
all 26955
imp 26956 89
imp 26957 89
imp 440 26958
imp 26959 89
imp 940 26960
imp 26952 26961
all 26962
all 26963
all 26964
spec 954 490 6212
spec 26965 262 26966
spec 26945 5 26967
spec 26916 1 26968
spec 26886 26888 26969
mp 988 26970 6212
= 26867 26689
imp 26972 89
all 26973
imp 26974 89
* 570 575
s 26976
* 26977 142
s 26978
= 26872 26979
imp 26980 89
all 26981
imp 26982 89
* 26979 5
= 26872 26984
imp 26985 89
all 26986
imp 26987 89
imp 26983 26988
= 26901 17
imp 26990 89
all 26991
imp 26992 89
= 26901 69
imp 26994 89
all 26995
imp 26996 89
imp 26993 26997
all 26998
spec 799 26618 6212
spec 26999 26621 27000
spec 26989 26887 27001
* 6 575
s 27003
* 27004 1
= 27005 26979
imp 27006 89
all 27007
imp 27008 89
imp 2909 27009
spec 27010 5 6212
mp 973 27011 6212
mp 26975 27002 27012
mp 26871 26971 27013
intro 27014
intro 27015
gen 27016
gen 27017
mp 26704 26866 27018
intro 27019
mp 26707 26713 27020
intro 27021
mp 26674 6212 27022
intro 27023
gen 27024
mp 26629 26652 27025
intro 27026
dne 27027
intro 27028
intro 27029
intro 27030
gen 27031
gen 27032
gen 27033
gen 27034
mp 1012 26616 27035
intro 27036
mp 440 6212 6212
intro 27038
intro 27039
mp 448 6212 27040
intro 27041
dne 27042
mp 440 6212 27043
mp 446 6212 6212
intro 27045
intro 27046
mp 448 6212 27047
intro 27048
dne 27049
= 15297 26657
imp 27051 89
all 27052
imp 27053 89
= 26833 17
imp 27055 89
all 27056
+ 575 127
+ 26063 142
= 27058 27059
imp 27060 89
all 27061
imp 27062 89
* 8 26031
+ 27064 127
= 15297 27065
spec 27061 8 6212
* 18 26058
+ 27068 142
= 18809 27069
* 5 26031
+ 27071 127
refl 490
law 27073
subst 2286 490 27072 6212 27074
* 17 26058
+ 27076 142
+ 27077 1
= 27078 27069
* 26058 5
= 1 27080
refl 26833
law 27082
subst 27081 26833 17 6212 27083
subst 1312 17 26833 27084 10884
+ 27077 27080
= 27086 1
* 1 13030
+ 739 127
+ 13038 27089
+ 5 27090
+ 11916 27091
+ 27088 27092
+ 1 27093
= 1 27069
= 27069 1
+ 13038 739
+ 5 27097
+ 11916 27098
+ 27088 27099
+ 1 27100
+ 27101 127
* 5 13040
+ 13041 13087
+ 17 27104
+ 491 27105
+ 27103 27106
+ 5 27107
+ 27108 142
= 27109 1
+ 27100 127
+ 1 27111
+ 27107 142
+ 5 27113
= 27114 8
= 27113 1
+ 27099 127
+ 27088 27117
+ 27106 142
+ 27103 27119
+ 27103 1
= 27120 27121
= 27119 1
+ 27098 127
+ 11916 27124
+ 27105 142
+ 491 27126
+ 491 1
= 27127 27128
= 27126 1
+ 27097 127
+ 5 27131
+ 27104 142
+ 17 27133
= 27134 25
+ 27104 1
+ 13087 1
+ 13041 27137
= 27136 27138
* 490 575
* 127 27140
+ 27141 5
+ 27142 1
+ 27141 8
= 27143 27144
all 27145
spec 23 13038 6212
spec 27146 739 27147
spec 27139 127 27148
refl 27132
law 27150
subst 27135 27131 27090 27149 27151
+ 27105 1
+ 17 27136
= 27153 27154
+ 127 8
= 174 27156
all 27157
spec 23 5 6212
spec 27158 27097 27159
spec 27155 127 27160
subst 27130 27132 27091 27152 27161
refl 27125
law 27163
subst 27129 27124 27091 27162 27164
+ 27106 1
+ 491 27153
= 27166 27167
+ 18536 5
+ 27169 1
+ 18536 8
= 27170 27171
all 27172
spec 23 11916 6212
spec 27173 27098 27174
spec 27168 127 27175
subst 27123 27125 27092 27165 27176
refl 27118
law 27178
subst 27122 27117 27092 27177 27179
+ 27107 1
+ 27103 27166
= 27181 27182
* 17 27140
+ 27184 5
+ 27185 1
+ 27184 8
= 27186 27187
all 27188
spec 23 27088 6212
spec 27189 27099 27190
spec 27183 127 27191
subst 27116 27118 27093 27180 27192
refl 27112
law 27194
subst 27115 27111 27093 27193 27195
+ 27108 1
+ 5 27181
= 27197 27198
spec 23 1 6212
spec 22 27100 27200
spec 27199 127 27201
subst 27110 27112 27094 27196 27202
= 27069 18408
= 27068 1
+ 13030 262
+ 51 27206
* 13 27207
+ 13040 490
+ 51 27209
* 19225 27210
= 27211 1
+ 27088 11916
+ 1 27213
+ 27214 27098
+ 27103 491
+ 5 27216
+ 27217 27105
= 27218 1
+ 27213 27098
+ 1 27220
+ 27216 27105
+ 5 27222
= 27223 8
+ 27216 1
+ 27103 27128
= 27225 27226
spec 27189 11916 27190
spec 27227 27098 27228
refl 27221
law 27230
subst 27224 27220 27100 27229 27231
+ 27217 1
+ 5 27225
= 27233 27234
spec 22 27213 27200
spec 27235 27098 27236
subst 27219 27221 27101 27232 27237
* 1 27207
* 5 27207
+ 27239 27240
* 5 27210
* 17 27210
+ 27242 27243
= 27244 1
+ 27214 27240
+ 27217 27243
= 27247 27233
= 27243 1
* 5 51
* 5 27206
+ 27250 27251
* 17 27209
+ 16540 27253
= 27254 1
+ 5 27251
+ 17 27253
= 27257 25
+ 13040 1
* 17 27259
+ 13041 70
= 27260 27261
* 127 8
+ 163 788
= 27263 27264
all 27265
spec 74 5 6212
spec 27266 13030 27267
spec 27262 262 27268
refl 27256
law 27270
subst 27258 27251 27097 27269 27271
+ 1 27253
= 27254 27273
refl 27252
law 27275
subst 27274 27250 5 21739 27276
subst 27255 27256 27098 27272 27277
* 17 246
+ 16540 70
= 27279 27280
spec 27266 51 27267
spec 27281 27206 27282
subst 27249 27252 27098 27278 27283
refl 27246
law 27285
subst 27248 27240 27098 27284 27286
+ 1 27243
= 27244 27288
= 27242 1
* 1 27206
+ 52 27291
* 5 27209
+ 27250 27293
= 27294 1
+ 1 27291
+ 5 27293
= 27297 8
* 5 27259
+ 27103 59
= 27299 27300
spec 74 1 6212
spec 73 13030 27302
spec 27301 262 27303
refl 27296
law 27305
subst 27298 27291 27213 27304 27306
+ 1 27293
= 27294 27308
refl 27292
law 27310
subst 27309 52 1 11518 27311
subst 27295 27296 27214 27307 27312
* 5 246
+ 27250 59
= 27314 27315
spec 73 51 27302
spec 27316 27206 27317
subst 27290 27292 27214 27313 27318
refl 27241
law 27320
subst 27289 27239 27214 27319 27321
subst 27245 27246 27215 27287 27322
* 19225 1
+ 59 70
= 27324 27325
spec 80 1 6212
spec 79 5 27327
spec 27326 27207 27328
subst 27212 27241 27215 27323 27329
subst 27212 27215 27101 27238 27330
* 13 26031
* 19225 26058
= 27333 27324
= 26058 1
+ 27206 51
+ 27209 51
= 27337 1
+ 51 262
+ 13030 27339
+ 13040 246
+ 51 27259
= 27341 27342
+ 27140 8
+ 27140 1
+ 5 27345
= 27344 27346
all 27347
spec 34 13030 6212
spec 27348 51 27349
spec 27343 262 27350
+ 13030 22062
+ 490 51
+ 13040 27353
= 27354 27259
spec 18880 51 18881
refl 27352
law 27357
subst 27355 22062 27339 27356 27358
+ 27209 1
+ 13040 1792
= 27360 27361
+ 27140 5
+ 27363 1
= 27364 27344
all 27365
spec 23 13030 6212
spec 27366 262 27367
spec 27362 51 27368
subst 27338 27352 27340 27359 27369
subst 27338 27340 27207 27351 27370
s 27206
= 1 27337
+ 27206 0
s 27374
+ 27209 0
s 27376
= 27377 208
add0 27206
law 27379
refl 27375
law 27381
subst 27378 27374 27206 27380 27382
addS 27206 0
law 27384
subst 27338 27375 27372 27383 27385
refl 27336
law 27387
subst 27373 27336 27372 27386 27388
= 26058 208
= 26057 1
* 22048 262
* 27339 490
= 27393 1
+ 262 13030
spec 18880 13030 18881
+ 26743 13030
* 51 490
+ 27398 13040
+ 1 13040
= 27399 27400
spec 56 262 6212
refl 27397
law 27403
subst 27401 26743 262 27402 27404
* 27339 1
+ 55 1469
= 27406 27407
+ 51 5
* 27409 1
+ 55 59
= 27410 27411
all 27412
spec 80 51 6212
spec 27413 142 27414
spec 27408 262 27415
subst 27394 27397 27395 27405 27416
subst 27394 27395 27206 27396 27417
= 26057 13079
= 263 1
= 1 22062
= 22062 1
+ 142 0
s 27423
= 21651 208
add0 142
law 27426
refl 27424
law 27428
subst 27425 27423 142 27427 27429
addS 142 0
law 27431
subst 27422 27424 260 27430 27432
refl 22060
law 27434
subst 27421 22060 260 27433 27435
subst 27420 22060 22048 22065 27436
refl 26030
law 27438
subst 27419 260 22048 27437 27439
subst 27391 27392 27206 27418 27440
refl 26031
law 27442
subst 27390 26030 27206 27441 27443
subst 27335 27372 27336 27389 27444
subst 27335 27336 27207 27371 27445
refl 27332
law 27447
subst 27334 26031 27207 27446 27448
= 27068 26063
refl 27064
law 27451
subst 27450 8 13 19251 27452
subst 27205 27332 27208 27449 27453
subst 27205 27208 27101 27331 27454
refl 27065
law 27456
subst 27204 27064 27101 27455 27457
subst 27096 27102 27094 27203 27458
subst 27095 27065 27094 27459 27457
+ 27091 27214
+ 13087 142
+ 13041 27462
+ 17 27463
+ 27464 27217
= 27465 1
+ 11916 27090
+ 27088 27467
+ 1 27468
+ 5 27469
+ 491 27463
+ 27103 27471
+ 5 27472
+ 17 27473
= 27474 1
+ 5 27468
+ 1 27476
+ 17 27472
+ 5 27478
= 27479 8
= 27478 1
+ 5 27467
+ 27088 27482
+ 17 27471
+ 27103 27484
= 27485 27121
+ 17 27128
+ 491 25
= 27487 27488
+ 5 128
= 27156 27490
all 27491
spec 34 5 6212
spec 27492 11916 27493
spec 27489 27090 27494
refl 27483
law 27496
subst 27486 27482 27092 27495 27497
+ 17 27121
+ 27103 25
= 27499 27500
spec 27492 27088 27493
spec 27501 27467 27502
subst 27481 27483 27093 27498 27503
refl 27477
law 27505
subst 27480 27476 27093 27504 27506
spec 27492 1 27493
spec 32 27468 27508
subst 27475 27477 27094 27507 27509
+ 27090 27214
+ 5 27511
+ 27463 27217
+ 17 27513
= 27514 25
= 27513 1
+ 11916 27089
+ 27088 27517
+ 1 27518
+ 13038 27519
+ 491 27462
+ 27103 27521
+ 5 27522
+ 13041 27523
= 27524 1
+ 13038 27518
+ 1 27526
+ 13041 27522
+ 5 27528
= 27529 8
= 27528 1
+ 13038 27517
+ 27088 27532
+ 13041 27521
+ 27103 27534
= 27535 27121
+ 13041 27128
+ 13041 1
+ 491 27538
= 27537 27539
+ 27141 1
+ 5 27541
= 27144 27542
all 27543
spec 34 13038 6212
spec 27544 11916 27545
spec 27540 27089 27546
refl 27533
law 27548
subst 27536 27532 27467 27547 27549
+ 13041 27121
+ 27103 27538
= 27551 27552
spec 27544 27088 27545
spec 27553 27517 27554
subst 27531 27533 27468 27550 27555
refl 27527
law 27557
subst 27530 27526 27468 27556 27558
+ 13041 8
+ 5 27538
= 27560 27561
spec 27544 1 27545
spec 27562 27518 27563
subst 27525 27527 27469 27559 27564
+ 27089 27214
+ 13038 27566
+ 27462 27217
+ 13041 27568
= 27569 27538
= 27568 1
+ 11916 127
+ 27088 27572
+ 1 27573
+ 739 27574
+ 491 142
+ 27103 27576
+ 5 27577
+ 13087 27578
= 27579 1
+ 739 27573
+ 1 27581
+ 13087 27577
+ 5 27583
= 27584 8
= 27583 1
+ 739 27572
+ 27088 27587
+ 13087 27576
+ 27103 27589
= 27590 27121
+ 13087 27128
+ 491 27137
= 27592 27593
+ 18464 8
+ 18464 1
+ 5 27596
= 27595 27597
all 27598
spec 34 739 6212
spec 27599 11916 27600
spec 27594 127 27601
refl 27588
law 27603
subst 27591 27587 27517 27602 27604
+ 13087 27121
+ 27103 27137
= 27606 27607
spec 27599 27088 27600
spec 27608 27572 27609
subst 27586 27588 27518 27605 27610
refl 27582
law 27612
subst 27585 27581 27518 27611 27613
+ 13087 8
+ 5 27137
= 27615 27616
spec 27599 1 27600
spec 27617 27573 27618
subst 27580 27582 27519 27614 27619
+ 127 27214
+ 739 27621
+ 142 27217
+ 13087 27623
= 27624 27137
= 27623 1
+ 127 27213
+ 1 27627
+ 142 27216
+ 5 27629
= 27630 8
= 27629 1
+ 127 11916
+ 27088 27633
+ 142 491
+ 27103 27635
= 27636 27121
spec 18409 11916 18410
refl 27634
law 27639
subst 27637 27633 27572 27638 27640
+ 142 27121
+ 27103 143
= 27642 27643
+ 262 8
+ 5 1419
= 27645 27646
all 27647
spec 34 127 6212
spec 27648 27088 27649
spec 27644 11916 27650
subst 27632 27634 27573 27641 27651
refl 27628
law 27653
subst 27631 27627 27573 27652 27654
spec 27648 1 27649
spec 22055 27213 27656
subst 27626 27628 27574 27655 27657
refl 27622
law 27659
subst 27625 27621 27574 27658 27660
+ 27462 1
+ 13087 143
= 27662 27663
+ 18464 5
+ 27665 1
= 27666 27595
all 27667
spec 23 739 6212
spec 27668 127 27669
spec 27664 27214 27670
subst 27571 27622 27575 27661 27671
subst 27571 27575 27519 27620 27672
refl 27567
law 27674
subst 27570 27566 27519 27673 27675
+ 27463 1
+ 13041 27662
= 27677 27678
spec 27146 27089 27147
spec 27679 27214 27680
subst 27516 27567 27520 27676 27681
subst 27516 27520 27469 27565 27682
refl 27512
law 27684
subst 27515 27511 27469 27683 27685
+ 27464 1
+ 17 27677
= 27687 27688
spec 27158 27090 27159
spec 27689 27214 27690
subst 27466 27512 27470 27686 27691
subst 27466 27470 27094 27510 27692
+ 27091 26833
+ 27464 27080
= 27695 27687
= 27080 1
* 27207 1
* 27210 5
= 27699 1
* 27206 1
+ 55 27701
* 27209 5
+ 471 27703
= 27704 1
+ 1 27701
+ 5 27703
= 27707 8
= 27703 1
+ 21230 1469
* 13040 5
+ 27711 6693
= 27712 1
+ 27088 1469
+ 27103 6693
= 27715 27121
spec 13080 1 13081
refl 27714
law 27718
subst 27716 1469 11916 27717 27719
= 27712 19541
= 27711 1
* 142 11916
* 262 491
= 27724 1
* 8173 262
* 739 1
* 5 1469
= 27727 27728
spec 85 142 16019
spec 27729 262 27730
* 1202 262
* 2012 490
= 27733 13079
spec 11917 1 11918
refl 27732
law 27736
subst 27734 1202 8173 27735 27737
= 1 27733
spec 13172 1 13173
spec 16068 262 27740
subst 27739 27732 27723 27741 27737
subst 27725 27732 27726 27738 27742
subst 27725 27726 27088 27731 27743
* 262 6693
= 27745 1469
refl 21231
law 27747
subst 27746 1469 11916 27717 27748
spec 13231 1 13232
subst 27722 21231 27723 27749 27750
subst 27722 27723 27088 27744 27751
refl 27710
law 27753
subst 27721 21230 27088 27752 27754
subst 27713 27714 27213 27720 27755
* 27209 1
+ 13229 1841
= 27757 27758
* 27363 1
* 27140 1
+ 27761 59
= 27760 27762
all 27763
spec 80 13030 6212
spec 27764 262 27765
spec 27759 1 27766
subst 27709 27710 27213 27756 27767
refl 27706
law 27769
subst 27708 27701 27213 27768 27770
+ 1 27703
= 27704 27772
refl 27702
law 27774
subst 27773 55 1 23742 27775
subst 27705 27706 27214 27771 27776
* 27210 1
+ 55 27757
= 27778 27779
spec 27413 27206 27414
spec 27780 1 27781
subst 27700 27702 27214 27777 27782
= 27080 64
subst 27784 26031 27207 27446 27083
subst 27697 27698 27214 27783 27785
refl 27694
law 27787
subst 27696 26833 27214 27786 27788
+ 1 27080
= 27086 27790
= 27077 1
= 27077 18408
= 27076 1
= 27076 70
refl 27071
law 27796
subst 27795 26031 27207 27446 27797
subst 27794 27240 27098 27284 27798
refl 27072
law 27800
subst 27793 27071 27098 27799 27801
subst 27792 27124 27091 27162 27802
+ 27072 26833
refl 27804
law 27805
subst 27791 27072 27091 27803 27806
subst 27087 27694 27461 27789 27807
subst 27087 27461 27094 27693 27808
subst 27087 27094 27065 27460 27809
subst 27079 26833 17 27085 27810
subst 27070 27072 490 27075 27811
mp 27066 27067 27812
intro 27813
mp 27063 6212 27814
intro 27815
gen 27816
mp 27057 6212 27817
intro 27818
dne 27819
mp 27054 6212 27820
intro 27821
gen 27822
mp 445 27050 27823
intro 27824
dne 27825
mp 945 27044 27826
intro 27827
intro 27828
intro 27829
gen 27830
gen 27831
gen 27832
gen 27833
gen 27834
mp 955 27037 27835
intro 27836
* 705 290
+ 127 27838
= 27839 1
* 127 127
* 17 27841
* 1 27842
+ 17 2203
+ 5 27844
+ 27843 27845
+ 16009 27846
+ 16000 27847
+ 64 27848
* 5 290
+ 27850 127
* 27851 260
+ 27852 17
= 1 27853
= 27853 1
+ 27843 27844
+ 16009 27856
+ 16000 27857
+ 64 27858
+ 27859 5
* 5 2198
* 142 142
* 127 27862
* 5 27863
+ 127 16011
+ 27864 27865
+ 16012 27866
+ 27861 27867
+ 11081 27868
+ 27869 17
= 27870 1
+ 27858 5
+ 64 27872
+ 27868 17
+ 11081 27874
+ 11081 1
= 27875 27876
= 27874 1
+ 27857 5
+ 16000 27879
+ 27867 17
+ 27861 27881
+ 27861 1
= 27882 27883
= 27881 1
+ 27856 5
+ 16009 27886
+ 27866 17
+ 16012 27888
+ 16012 1
= 27889 27890
= 27888 1
+ 27844 5
+ 27843 27893
+ 27865 17
+ 27864 27895
+ 27864 1
= 27896 27897
= 27895 1
+ 5 2203
+ 17 27900
+ 127 25
+ 17 128
= 27902 27903
spec 22056 5 22057
spec 27904 2203 27905
+ 2203 5
+ 17 27907
+ 16011 17
+ 127 27909
= 27910 128
+ 16011 1
+ 1 16011
= 27912 27913
spec 15 2203 6212
spec 27914 5 27915
refl 27908
law 27917
subst 27911 27907 27900 27916 27918
+ 27865 1
+ 127 27912
= 27920 27921
spec 22073 2203 22074
spec 27922 5 27923
subst 27899 27908 27901 27919 27924
subst 27899 27901 27845 27906 27925
refl 27894
law 27927
subst 27898 27893 27845 27926 27928
+ 27866 1
+ 27864 27920
= 27930 27931
* 262 262
* 142 27933
* 17 27934
+ 27935 5
+ 27936 1
+ 27935 8
= 27937 27938
all 27939
spec 23 27843 6212
spec 27940 27844 27941
spec 27932 5 27942
subst 27892 27894 27846 27929 27943
refl 27887
law 27945
subst 27891 27886 27846 27944 27946
+ 27867 1
+ 16012 27930
= 27948 27949
+ 13031 5
+ 27951 1
+ 13031 8
= 27952 27953
all 27954
spec 23 16009 6212
spec 27955 27856 27956
spec 27950 5 27957
subst 27885 27887 27847 27947 27958
refl 27880
law 27960
subst 27884 27879 27847 27959 27961
+ 27868 1
+ 27861 27948
= 27963 27964
* 17 1124
+ 27966 5
+ 27967 1
+ 27966 8
= 27968 27969
all 27970
spec 23 16000 6212
spec 27971 27857 27972
spec 27965 5 27973
subst 27878 27880 27848 27962 27974
refl 27873
law 27976
subst 27877 27872 27848 27975 27977
+ 27869 1
+ 11081 27963
= 27979 27980
+ 27907 1
+ 2203 8
= 27982 27983
all 27984
spec 23 64 6212
spec 27985 27858 27986
spec 27981 5 27987
subst 27871 27873 27849 27978 27988
= 27853 42
= 27852 1
+ 16009 17
+ 64 27992
* 27993 22003
+ 16012 127
+ 11081 27995
* 27996 22048
= 27997 1
+ 64 16000
+ 27999 27857
+ 11081 27861
+ 28001 1
+ 11081 27883
= 28002 28003
spec 27985 16000 27986
spec 28004 27857 28005
* 64 22003
* 27992 22003
+ 28007 28008
* 11081 22048
* 27995 22048
+ 28010 28011
= 28012 1
+ 27999 28008
+ 28001 28011
= 28015 28002
= 28011 1
+ 16009 27843
+ 28018 27844
+ 16012 27864
+ 28020 1
+ 16012 27897
= 28021 28022
spec 27955 27843 27956
spec 28023 27844 28024
* 16009 22003
* 17 22003
+ 28026 28027
* 16012 22048
* 127 22048
+ 28029 28030
= 28031 1
+ 28018 28027
+ 28020 28030
= 28034 28021
= 28030 1
+ 16540 2203
* 127 51
+ 28038 16011
= 28039 27913
refl 28037
law 28041
subst 28040 16540 17 16541 28042
* 127 246
+ 28038 788
= 28044 28045
* 142 8
+ 299 1202
= 28047 28048
all 28049
spec 74 17 6212
spec 28050 51 28051
spec 28046 127 28052
subst 28036 28037 27844 28043 28053
refl 28033
law 28055
subst 28035 28027 27844 28054 28056
+ 1 28030
= 28031 28058
= 28029 1
* 16009 51
* 16009 127
+ 28061 28062
* 16012 51
* 16012 142
+ 28064 28065
= 28066 1
+ 16009 28062
+ 16012 28065
= 28069 27890
= 28065 1
* 2203 127
* 1 28072
* 16011 142
* 5 28074
= 28075 59
spec 17004 127 17005
refl 28073
law 28078
subst 28076 28072 27842 28077 28079
* 16012 1
* 5 17002
= 28081 28082
spec 85 2203 16019
spec 28083 127 28084
subst 28071 28073 27843 28080 28085
refl 28068
law 28087
subst 28070 28062 27843 28086 28088
+ 1 28065
= 28066 28090
spec 53 16009 6212
refl 28063
law 28093
subst 28091 28061 16009 28092 28094
subst 28067 28068 28018 28089 28095
* 16012 246
+ 28064 28081
= 28097 28098
* 13031 8
* 13031 5
* 13031 1
+ 28101 28102
= 28100 28103
all 28104
spec 74 16009 6212
spec 28105 51 28106
spec 28099 127 28107
subst 28060 28063 28018 28096 28108
refl 28028
law 28110
subst 28059 28026 28018 28109 28111
subst 28032 28033 28019 28057 28112
* 27995 1
+ 28081 788
= 28114 28115
* 27951 1
+ 28102 59
= 28117 28118
all 28119
spec 80 16009 6212
spec 28120 17 28121
spec 28116 22003 28122
subst 28017 28028 28019 28113 28123
subst 28017 28019 27857 28025 28124
refl 28014
law 28126
subst 28016 28008 27857 28125 28127
+ 1 28011
= 28012 28129
= 28010 1
* 64 51
* 64 127
+ 28132 28133
* 11081 51
* 11081 142
+ 28135 28136
= 28137 1
+ 64 28133
+ 11081 28136
= 28140 27876
spec 16018 127 16020
refl 28139
law 28143
subst 28141 28133 16000 28142 28144
+ 1 28136
= 28137 28146
spec 53 64 6212
refl 28134
law 28149
subst 28147 28132 64 28148 28150
subst 28138 28139 27999 28145 28151
* 11081 246
+ 28135 16016
= 28153 28154
* 2203 8
* 2203 5
+ 28157 13045
= 28156 28158
all 28159
spec 74 64 6212
spec 28160 51 28161
spec 28155 127 28162
subst 28131 28134 27999 28152 28163
refl 28009
law 28165
subst 28130 28007 27999 28164 28166
subst 28013 28014 28000 28128 28167
* 27996 1
+ 16016 28114
= 28169 28170
* 27907 1
+ 13045 59
= 28172 28173
all 28174
spec 80 64 6212
spec 28175 27992 28176
spec 28171 22003 28177
subst 27998 28009 28000 28168 28178
subst 27998 28000 27859 28006 28179
* 27993 283
* 27996 260
= 28182 28169
= 260 1
spec 18409 51 18410
= 1 22060
= 22060 1
= 27424 208
refl 22027
law 28189
subst 28188 17528 127 17530 28190
addS 127 0
law 28192
subst 28187 22027 283 28191 28193
refl 22023
law 28195
subst 28186 22023 283 28194 28196
subst 28184 22023 22003 28185 28197
refl 28181
law 28199
subst 28183 283 22003 28198 28200
* 1 260
= 27852 28202
= 27851 1
+ 64 16009
+ 28205 17
+ 11081 16012
+ 28207 1
+ 11081 27890
= 28208 28209
spec 27985 16009 27986
spec 28210 17 28211
= 27851 18809
= 27850 1
* 1 27900
* 5 25
+ 11081 59
= 28216 28217
spec 73 5 27302
spec 28218 2203 28219
= 27850 59
= 290 1
= 290 42
refl 924
law 28224
subst 28223 329 2203 16048 28225
subst 28222 27907 27900 27916 28226
refl 927
law 28228
subst 28221 924 27900 28227 28229
subst 28214 28215 28205 28220 28230
refl 928
law 28232
subst 28213 927 28205 28231 28233
subst 28204 28206 27993 28212 28234
refl 929
law 28236
subst 28203 928 27993 28235 28237
subst 27991 28181 27994 28201 28238
subst 27991 27994 27859 28180 28239
refl 930
law 28241
subst 27990 929 27859 28240 28242
subst 27855 27860 27849 27989 28243
subst 27854 930 27849 28244 28242
+ 27843 27900
+ 16009 28246
+ 16000 28247
+ 64 28248
+ 17 28249
+ 17 16011
+ 27864 28251
+ 16012 28252
+ 27861 28253
+ 11081 28254
+ 127 28255
= 28256 1
+ 17 28248
+ 64 28258
+ 127 28254
+ 11081 28260
= 28261 27876
= 28260 1
+ 17 28247
+ 16000 28264
+ 127 28253
+ 27861 28266
= 28267 27883
= 28266 1
+ 17 28246
+ 16009 28270
+ 127 28252
+ 16012 28272
= 28273 27890
= 28272 1
+ 27843 27901
+ 127 28251
+ 27864 28277
= 28278 27897
refl 28276
law 28280
subst 28279 27901 27845 27906 28281
+ 127 27897
+ 27864 128
= 28283 28284
spec 22056 27843 22057
spec 28285 27900 28286
subst 28275 28276 27846 28282 28287
refl 28271
law 28289
subst 28274 28270 27846 28288 28290
+ 127 27890
+ 16012 128
= 28292 28293
spec 22056 16009 22057
spec 28294 28246 28295
subst 28269 28271 27847 28291 28296
refl 28265
law 28298
subst 28268 28264 27847 28297 28299
+ 127 27883
+ 27861 128
= 28301 28302
spec 22056 16000 22057
spec 28303 28247 28304
subst 28263 28265 27848 28300 28305
refl 28259
law 28307
subst 28262 28258 27848 28306 28308
+ 127 27876
+ 11081 128
= 28310 28311
spec 22056 64 22057
spec 28312 28248 28313
subst 28257 28259 27849 28309 28314
= 27839 128
= 27838 1
+ 1 674
+ 51 28318
* 28319 27900
+ 5 11903
+ 51 28321
* 28322 28251
= 28323 1
+ 16000 28018
+ 64 28325
+ 27900 28326
+ 27861 28020
+ 11081 28328
+ 28251 28329
= 28330 1
+ 27843 2203
+ 16009 28332
+ 16000 28333
+ 64 28334
+ 5 28335
+ 27864 16011
+ 16012 28337
+ 27861 28338
+ 11081 28339
+ 17 28340
= 28341 1
+ 5 28334
+ 64 28343
+ 17 28339
+ 11081 28345
= 28346 27876
= 28345 1
+ 5 28333
+ 16000 28349
+ 17 28338
+ 27861 28351
= 28352 27883
= 28351 1
+ 5 28332
+ 16009 28355
+ 17 28337
+ 16012 28357
= 28358 27890
+ 17 27897
+ 27864 25
= 28360 28361
spec 27492 27843 27493
spec 28362 2203 28363
refl 28356
law 28365
subst 28359 28355 28246 28364 28366
+ 17 27890
+ 16012 25
= 28368 28369
spec 27492 16009 27493
spec 28370 28332 28371
subst 28354 28356 28247 28367 28372
refl 28350
law 28374
subst 28353 28349 28247 28373 28375
+ 17 27883
+ 27861 25
= 28377 28378
spec 27492 16000 27493
spec 28379 28333 28380
subst 28348 28350 28248 28376 28381
refl 28344
law 28383
subst 28347 28343 28248 28382 28384
+ 17 27876
+ 11081 25
= 28386 28387
spec 27492 64 27493
spec 28388 28334 28389
subst 28342 28344 28249 28385 28390
+ 2203 28326
+ 5 28392
+ 16011 28329
+ 17 28394
= 28395 25
= 28394 1
+ 2203 28325
+ 64 28398
+ 16011 28328
+ 11081 28400
= 28401 27876
= 28400 1
+ 2203 28018
+ 16000 28404
+ 16011 28020
+ 27861 28406
= 28407 27883
= 28406 1
+ 2203 27843
+ 16009 28410
+ 16011 27864
+ 16012 28412
= 28413 27890
spec 27914 27843 27915
refl 28411
law 28416
subst 28414 28410 28332 28415 28417
+ 16011 27890
+ 16012 27912
= 28419 28420
+ 13030 8
+ 13030 1
+ 5 28423
= 28422 28424
all 28425
spec 34 2203 6212
spec 28426 16009 28427
spec 28421 27843 28428
subst 28409 28411 28333 28418 28429
refl 28405
law 28431
subst 28408 28404 28333 28430 28432
+ 16011 27883
+ 27861 27912
= 28434 28435
spec 28426 16000 28427
spec 28436 28018 28437
subst 28403 28405 28334 28433 28438
refl 28399
law 28440
subst 28402 28398 28334 28439 28441
+ 16011 27876
+ 11081 27912
= 28443 28444
spec 28426 64 28427
spec 28445 28325 28446
subst 28397 28399 28335 28442 28447
refl 28393
law 28449
subst 28396 28392 28335 28448 28450
+ 28251 1
+ 17 27912
= 28452 28453
spec 27158 2203 27159
spec 28454 28326 28455
subst 28331 28393 28336 28451 28456
subst 28331 28336 28249 28391 28457
* 51 27900
* 28318 27900
+ 28459 28460
* 51 28251
* 28321 28251
+ 28462 28463
= 28464 1
+ 27900 28460
+ 28251 28463
= 28467 28452
= 28463 1
+ 16000 27843
+ 28205 28470
+ 27861 27864
+ 28207 28472
= 28473 1
+ 16009 28470
+ 64 28475
+ 16012 28472
+ 11081 28477
= 28478 27876
+ 16012 27883
+ 27861 27890
= 28480 28481
+ 13031 1
+ 5 28483
= 27953 28484
all 28485
spec 34 16009 6212
spec 28486 16000 28487
spec 28482 27843 28488
refl 28476
law 28490
subst 28479 28475 28325 28489 28491
spec 28210 28470 28211
subst 28474 28476 28326 28492 28493
* 674 27900
+ 28215 28495
* 5 28251
* 11903 28251
+ 28497 28498
= 28499 1
+ 28205 28495
+ 28207 28498
= 28502 28208
= 28498 1
* 674 5
* 674 2203
+ 28505 28506
* 11903 17
* 11903 16011
+ 28508 28509
= 28510 1
+ 16000 28506
+ 27861 28509
= 28513 27883
= 28509 1
* 127 2203
* 1 28516
* 142 16011
* 5 28518
= 28519 59
= 28518 1
* 329 127
* 289 142
= 28523 8173
refl 28522
law 28525
subst 28524 329 2203 16048 28526
= 1 28523
* 142 788
= 16956 28529
spec 16069 17 16070
spec 28530 127 28531
subst 28528 28522 28516 28532 28526
subst 28521 28522 28072 28527 28533
subst 28521 28072 27842 28077 28534
refl 28517
law 28536
subst 28520 28516 27842 28535 28537
spec 16055 2203 16056
subst 28515 28517 27843 28538 28539
refl 28512
law 28541
subst 28514 28506 27843 28540 28542
+ 1 28509
= 28510 28544
= 28508 1
* 5 161
= 28547 59
refl 15102
law 28549
subst 28548 163 15990 21213 28550
spec 16055 5 16056
subst 28546 15102 16000 28551 28552
refl 28507
law 28554
subst 28545 28505 16000 28553 28555
subst 28511 28512 28470 28543 28556
* 11903 25
+ 28508 16053
= 28558 28559
* 2193 8
* 2193 5
+ 28562 11905
= 28561 28563
all 28564
spec 74 674 6212
spec 28565 5 28566
spec 28560 2203 28567
subst 28504 28507 28470 28557 28568
refl 28501
law 28570
subst 28503 28495 28470 28569 28571
+ 1 28498
= 28499 28573
refl 28496
law 28575
subst 28574 28215 28205 28220 28576
subst 28500 28501 28471 28572 28577
* 28321 1
+ 59 16053
= 28579 28580
spec 79 674 27327
spec 28581 27900 28582
subst 28469 28496 28471 28578 28583
subst 28469 28471 28326 28494 28584
refl 28466
law 28586
subst 28468 28460 28326 28585 28587
+ 1 28463
= 28464 28589
= 28462 1
* 51 2203
+ 471 28592
* 51 16011
+ 10608 28594
= 28595 1
+ 5 28592
+ 17 28594
= 28598 25
spec 56 2203 6212
refl 28597
law 28601
subst 28599 28592 2203 28600 28602
+ 1 28594
= 28595 28604
spec 56 5 6212
refl 28593
law 28607
subst 28605 471 5 28606 28608
subst 28596 28597 27900 28603 28609
* 51 25
+ 10608 55
= 28611 28612
* 51 8
+ 471 55
= 28614 28615
all 28616
spec 74 51 6212
spec 28617 5 28618
spec 28613 2203 28619
subst 28591 28593 27900 28610 28620
refl 28461
law 28622
subst 28590 28459 27900 28621 28623
subst 28465 28466 28327 28588 28624
* 28322 1
+ 55 28579
= 28626 28627
spec 27413 28318 27414
spec 28628 27900 28629
subst 28324 28461 28327 28625 28630
subst 28324 28327 28249 28458 28631
* 28319 924
* 28322 290
= 28634 28626
refl 28633
law 28636
subst 28635 924 27900 28227 28637
* 1 290
= 27838 28639
= 705 1
+ 28318 51
+ 28321 51
= 28643 1
+ 51 674
+ 1 28645
+ 5 246
+ 51 8
= 28647 28648
spec 34 1 6212
spec 33 51 28650
spec 28649 674 28651
+ 674 51
+ 1 28653
+ 11903 51
+ 5 28655
= 28656 8
+ 11903 1
+ 1 11903
= 28658 28659
spec 15 674 6212
spec 28660 51 28661
refl 28654
law 28663
subst 28657 28653 28645 28662 28664
+ 28321 1
+ 5 28658
= 28666 28667
spec 22 674 27200
spec 28668 51 28669
subst 28644 28654 28646 28665 28670
subst 28644 28646 28319 28652 28671
s 28318
= 1 28643
+ 28318 0
s 28675
+ 28321 0
s 28677
= 28678 208
add0 28318
law 28680
refl 28676
law 28682
subst 28679 28675 28318 28681 28683
addS 28318 0
law 28685
subst 28644 28676 28673 28684 28686
refl 28642
law 28688
subst 28674 28642 28673 28687 28689
= 705 208
= 268 1
* 22003 1
* 22048 5
= 28694 1
+ 55 788
+ 471 299
= 28697 1
+ 1 788
+ 5 299
= 28700 8
refl 28699
law 28702
subst 28701 788 674 16061 28703
+ 1 299
= 28697 28705
refl 28696
law 28707
subst 28706 55 1 23742 28708
subst 28698 28699 28318 28704 28709
* 22048 1
+ 55 1202
= 28711 28712
spec 27413 127 27414
spec 28713 1 28714
subst 28695 28696 28318 28710 28715
= 268 64
refl 379
law 28718
subst 28717 283 22003 28198 28719
subst 28692 28693 28318 28716 28720
refl 923
law 28722
subst 28691 379 28318 28721 28723
subst 28641 28673 28642 28690 28724
subst 28641 28642 28319 28672 28725
refl 925
law 28727
subst 28640 923 28319 28726 28728
subst 28317 28633 28320 28638 28729
subst 28317 28320 28249 28632 28730
refl 926
law 28732
subst 28316 925 28249 28731 28733
subst 27840 28250 27849 28315 28734
subst 27840 27849 930 28245 28735
gen 28736
gen 28737
gen 28738
gen 28739
mp 935 27837 28740
intro 28741
imp 364 26625
all 28743
imp 28744 89
all 28745
imp 28746 89
imp 219 28747
all 28748
spec 28748 1 6212
mp 107 28750 23907
intro 28751
imp 391 26625
all 28753
imp 28754 89
all 28755
imp 28756 89
imp 256 28757
imp 28748 28758
all 28759
imp 23664 913
all 28761
imp 28762 89
all 28763
imp 28764 89
imp 112 28765
ind 28748
* 6 127
s 28768
* 28769 1
* 407 0
s 28771
= 28770 28772
imp 28773 89
all 28774
imp 28775 89
imp 23664 28776
all 28777
spec 28763 0 6212
mp 28778 28779 23679
intro 28780
intro 28781
mp 28766 28767 28782
spec 26564 5 26565
mp 117 28784 26567
mp 256 28785 6212
mp 219 6212 28786
* 26058 17
s 28788
= 26635 28789
imp 28790 89
all 28791
imp 28792 89
imp 17152 28793
all 28794
imp 28795 89
all 28796
imp 28797 89
* 869 5
= 28799 26834
imp 28800 89
all 28801
imp 28802 89
imp 28803 89
all 28804
* 975 5
= 28806 26846
imp 28807 89
all 28808
imp 28809 89
imp 28810 89
all 28811
imp 28812 89
imp 328 28813
imp 26772 28814
imp 26056 28815
imp 2905 28816
imp 25628 2561
imp 250 28818
all 28819
* 1052 5
s 26872
= 28821 28822
imp 28823 89
all 28824
imp 28825 89
imp 28826 89
all 28827
imp 28828 89
imp 256 28829
imp 17139 28830
imp 28820 28831
imp 4059 28832
all 28833
imp 853 2285
imp 250 28835
all 28836
* 1084 5
* 25346 1
s 28839
= 28838 28840
imp 28841 89
all 28842
imp 28843 89
imp 28844 89
all 28845
imp 28846 89
imp 256 28847
imp 864 28848
imp 28837 28849
imp 4374 28850
all 28851
all 28852
spec 885 127 6212
spec 28853 17 28854
spec 28834 17 28855
spec 28817 5 28856
mp 849 28857 6212
mp 860 28858 6212
spec 107 17 6212
mp 17037 28859 28860
mp 1106 28861 6212
* 26977 17
s 28863
= 27005 28864
imp 28865 89
all 28866
imp 28867 89
imp 23299 28868
all 28869
imp 28870 89
all 28871
imp 28872 89
= 7 570
imp 28874 89
all 28875
imp 28876 89
* 26315 1
* 26346 17
s 28879
= 28878 28880
imp 28881 89
all 28882
imp 28883 89
imp 28877 28884
all 28885
imp 28886 89
all 28887
imp 28888 89
* 142 28864
+ 28890 17
* 26977 28891
s 28892
= 27005 28893
imp 28894 89
all 28895
imp 28896 89
imp 23299 28897
all 28898
* 17 26834
+ 28900 1
spec 28887 28901 6212
* 1084 1
= 28903 5
imp 28904 89
all 28905
imp 28906 89
s 27080
* 26689 28908
* 127 28908
+ 28910 5
* 26058 28911
s 28912
= 1 28893
* 26977 1
s 28915
* 142 28916
+ 28917 1
* 26977 28918
s 28919
* 26979 28916
= 28920 28921
* 26346 1
s 28923
* 5 28924
+ 28925 1
* 26346 28926
s 28927
* 26346 5
s 28929
* 28930 28924
= 28928 28931
all 28932
spec 896 26058 6212
spec 28933 127 28934
spec 28922 5 28935
refl 28913
law 28937
subst 28914 28913 28909 28936 28938
imp 1499 89
* 26979 28864
= 27005 28941
imp 28942 89
all 28943
imp 28944 89
* 26346 262
s 28946
= 28903 28947
imp 28948 89
all 28949
imp 28950 89
* 28947 5
= 28903 28952
imp 28953 89
all 28954
imp 28955 89
imp 28951 28956
= 26929 17
imp 28958 89
all 28959
imp 28960 89
= 26929 69
imp 28962 89
all 28963
imp 28964 89
imp 28961 28965
all 28966
* 208 490
s 28968
spec 799 28969 6212
spec 28967 26689 28970
spec 28957 28908 28971
= 28878 28947
imp 28973 89
all 28974
imp 28975 89
imp 2909 28976
spec 28977 1 6212
spec 225 1 6212
spec 224 142 28979
spec 736 142 17153
mp 23299 28981 6212
mp 19990 28980 28982
mp 28940 28983 6212
mp 298 28978 28984
mp 27009 28972 28985
mp 28945 6212 28986
intro 28987
* 26346 127
s 28989
* 28947 28990
= 28878 28991
imp 28992 89
all 28993
imp 28994 89
subst 3183 1 142 6212 7785
* 570 627
s 28997
* 28998 1
= 28999 5
imp 29000 89
all 29001
imp 29002 89
* 28908 26689
= 1 28941
* 26979 1
* 1 26979
= 29006 29007
spec 66 26689 6212
spec 29008 28908 29009
refl 28909
law 29011
subst 29005 28909 29004 29010 29012
* 25316 1
= 29014 28864
imp 29015 89
all 29016
imp 29017 89
= 28999 28990
imp 29019 89
all 29020
imp 29021 89
* 28990 5
= 28999 29023
imp 29024 89
all 29025
imp 29026 89
imp 29022 29027
* 1516 1089
s 29029
* 29030 1
= 29031 17
imp 29032 89
all 29033
imp 29034 89
= 29031 69
imp 29036 89
all 29037
imp 29038 89
imp 29035 29039
all 29040
spec 799 25287 6212
spec 29041 28908 29042
spec 29028 26689 29043
* 25287 17
= 29045 28908
spec 29016 17 6212
mp 29046 29047 6212
intro 29048
mp 29018 29044 29049
subst 29003 29004 28909 29013 29050
subst 28995 142 1 28996 29051
mp 28945 6212 29052
intro 29053
mp 28940 28988 29054
intro 29055
dne 29056
subst 28907 28909 28913 28939 29057
intro 29058
gen 29059
mp 28899 28902 29060
intro 29061
mp 28889 6212 29062
intro 29063
gen 29064
mp 28802 6212 29065
intro 29066
dne 29067
mp 28873 6212 29068
intro 29069
gen 29070
mp 28805 28862 29071
intro 29072
dne 29073
mp 28798 6212 29074
intro 29075
gen 29076
mp 28746 28787 29077
intro 29078
dne 29079
intro 29080
intro 29081
gen 29082
mp 28760 28783 29083
mp 28749 28752 29084
intro 29085
intro 29086
gen 29087
gen 29088
mp 922 28742 29089
intro 29090
s 163
* 17 29092
+ 29093 5
* 127 29094
s 29095
= 29096 1
* 17 17
* 5 29098
* 1 29099
+ 1457 11081
+ 29100 29101
+ 51 29102
s 329
* 29104 29092
= 1 29105
= 29105 1
+ 51 11081
+ 51 1457
* 29108 29109
+ 51 2203
+ 51 15990
* 29111 29112
= 29113 1
+ 29100 11081
+ 29109 29115
* 5 27842
+ 29117 2203
+ 29112 29118
= 29119 1
+ 1457 29115
+ 51 29121
+ 15990 29118
+ 51 29123
= 29124 246
+ 29117 1
+ 15990 29126
+ 15990 1
+ 29117 29128
= 29127 29129
+ 2198 8
+ 2198 1
+ 5 29132
= 29131 29133
all 29134
spec 34 1457 6212
spec 29135 29100 29136
spec 29130 11081 29137
refl 29122
law 29139
subst 29125 29121 29102 29138 29140
+ 29112 1
+ 51 29128
= 29142 29143
+ 27409 1
= 29145 28648
all 29146
spec 23 51 6212
spec 29147 1457 29148
spec 29144 29115 29149
subst 29120 29122 29103 29141 29150
* 51 29109
* 11081 29109
+ 29152 29153
* 51 29112
* 2203 29112
+ 29155 29156
= 29157 1
+ 29109 29153
+ 29112 29156
= 29160 29142
= 29156 1
+ 11081 29100
+ 2203 1
+ 1 2203
= 29164 29165
spec 15 11081 6212
spec 29166 29100 29167
* 11081 1457
+ 28135 29169
* 2203 51
* 2203 15990
+ 29171 29172
= 29173 1
+ 11081 29169
+ 2203 29172
= 29176 29164
= 29172 1
* 1 29098
* 5 29179
* 5 27841
* 17 29181
= 29182 1
* 64 29098
spec 16018 29098 16020
* 59 29098
* 69 27841
* 1 27841
= 29187 29188
refl 29186
law 29190
subst 29189 59 64 16028 29191
= 1 29187
spec 84 29098 16033
subst 29193 29186 29180 29194 29191
subst 29183 29186 29184 29192 29195
subst 29183 29184 29100 29185 29196
* 17 1457
* 5 29198
* 127 15990
* 17 29200
= 29201 70
= 29200 1
* 1457 17
spec 16982 17 16983
* 70 17
* 163 127
= 29207 674
refl 29206
law 29209
subst 29208 70 1457 16626 29210
= 1 29207
spec 11910 17 16992
subst 29212 29206 29198 29213 29210
subst 29203 29206 29204 29211 29214
subst 29203 29204 29179 29205 29215
refl 29199
law 29217
subst 29202 29198 29179 29216 29218
spec 13047 1457 13048
subst 29178 29199 29180 29219 29220
subst 29178 29180 29100 29197 29221
refl 29175
law 29223
subst 29177 29169 29100 29222 29224
+ 1 29172
= 29173 29226
spec 53 11081 6212
refl 29170
law 29229
subst 29227 28135 11081 29228 29230
subst 29174 29175 29163 29225 29231
* 2203 246
+ 29171 13045
= 29233 29234
* 16011 8
+ 16974 17002
= 29236 29237
all 29238
spec 74 11081 6212
spec 29239 51 29240
spec 29235 1457 29241
subst 29162 29170 29163 29232 29242
subst 29162 29163 29115 29168 29243
refl 29159
law 29245
subst 29161 29153 29115 29244 29246
+ 1 29156
= 29157 29248
= 29155 1
* 51 51
* 51 1457
+ 29251 29252
* 51 15990
+ 29251 29254
= 29255 1
+ 51 29252
+ 51 29254
= 29258 246
spec 56 1457 6212
refl 29257
law 29261
subst 29259 29252 1457 29260 29262
+ 1 29254
= 29255 29264
spec 56 51 6212
refl 29253
law 29267
subst 29265 29251 51 29266 29268
subst 29256 29257 29109 29263 29269
* 51 246
+ 29251 55
= 29271 29272
spec 28617 51 28618
spec 29273 1457 29274
subst 29250 29253 29109 29270 29275
refl 29154
law 29277
subst 29249 29152 29109 29276 29278
subst 29158 29159 29116 29247 29279
* 29111 1
+ 55 13045
= 29281 29282
spec 27413 11081 27414
spec 29283 29109 29284
subst 29114 29154 29116 29280 29285
subst 29114 29116 29103 29151 29286
* 29108 887
* 29111 29092
= 29289 29281
= 29092 1
+ 1457 51
+ 1 15990
= 29128 29293
spec 15 1457 6212
spec 29294 51 29295
s 1457
+ 15990 51
= 1 29298
= 29298 1
s 22532
+ 15990 0
s 29302
= 29303 208
refl 29301
law 29305
subst 29304 22532 1457 22534 29306
addS 1457 0
law 29308
subst 29300 29301 29297 29307 29309
refl 29292
law 29311
subst 29299 29292 29297 29310 29312
= 29092 208
refl 887
law 29315
subst 29314 70 1457 16626 29316
subst 29291 29297 29292 29313 29317
subst 29291 29292 29109 29296 29318
refl 29288
law 29320
subst 29290 887 29109 29319 29321
* 1 29092
= 29105 29323
= 29104 1
+ 11081 51
spec 29166 51 29167
s 11081
+ 2203 51
= 1 29329
= 29329 1
+ 11081 0
s 29332
+ 2203 0
s 29334
= 29335 208
add0 11081
law 29337
refl 29333
law 29339
subst 29336 29332 11081 29338 29340
addS 11081 0
law 29342
subst 29331 29333 29328 29341 29343
refl 29326
law 29345
subst 29330 29326 29328 29344 29346
= 29104 208
refl 892
law 29349
subst 29348 69 11081 11084 29350
subst 29325 29328 29326 29347 29351
subst 29325 29326 29108 29327 29352
refl 893
law 29354
subst 29324 892 29108 29353 29355
subst 29107 29288 29110 29322 29356
subst 29107 29110 29103 29287 29357
subst 29106 893 29103 29358 29355
+ 29102 51
+ 15990 2203
+ 29117 29361
+ 29362 51
= 29363 1
+ 51 29101
+ 29100 29365
+ 29117 246
+ 51 29126
= 29367 29368
* 17 27863
+ 29370 8
+ 29370 1
+ 5 29372
= 29371 29373
all 29374
spec 34 29100 6212
spec 29375 51 29376
spec 29369 29101 29377
+ 29101 51
+ 29100 29379
+ 29361 51
+ 29117 29381
= 29382 29126
= 29381 1
+ 1457 29108
+ 15990 246
= 29386 29143
spec 29135 51 29136
spec 29387 11081 29388
+ 1457 29326
+ 15990 29329
= 29391 29128
refl 29390
law 29393
subst 29392 29326 29108 29327 29394
+ 29361 1
+ 15990 29164
= 29396 29397
+ 2198 5
+ 29399 1
= 29400 29131
all 29401
spec 23 1457 6212
spec 29402 11081 29403
spec 29398 51 29404
subst 29384 29390 29385 29395 29405
subst 29384 29385 29365 29389 29406
refl 29380
law 29408
subst 29383 29379 29365 29407 29409
+ 29362 1
+ 29117 29396
= 29411 29412
+ 29370 5
+ 29414 1
= 29415 29371
all 29416
spec 23 29100 6212
spec 29417 29101 29418
spec 29413 51 29419
subst 29364 29380 29366 29410 29420
subst 29364 29366 29103 29378 29421
s 29102
= 1 29363
+ 29102 0
s 29425
+ 29362 0
s 29427
= 29428 208
add0 29102
law 29430
refl 29426
law 29432
subst 29429 29425 29102 29431 29433
addS 29102 0
law 29435
subst 29364 29426 29423 29434 29436
refl 29360
law 29438
subst 29424 29360 29423 29437 29439
= 29096 208
= 29095 1
* 1 11081
+ 29443 5
+ 1 29444
* 17 29445
+ 16006 17
+ 5 29447
* 127 29448
= 29449 1
* 17 29444
+ 70 29451
* 127 29447
+ 163 29453
= 29454 1
+ 1457 29451
+ 15990 29453
= 29457 29128
= 29453 1
* 17 29443
+ 29460 69
* 127 16006
+ 29462 329
= 29463 1
+ 29100 69
+ 29117 329
= 29466 29126
refl 29465
law 29468
subst 29467 69 11081 11084 29469
+ 1 329
= 29463 29471
= 29462 1
* 17 11081
* 1 29474
* 5 28516
= 29476 59
= 28516 1
* 11081 17
spec 13047 17 13048
* 69 17
= 28522 674
refl 29481
law 29483
subst 29482 69 11081 11084 29484
= 1 28522
spec 13059 17 13065
subst 29486 29481 29474 29487 29484
subst 29478 29481 29479 29485 29488
subst 29478 29479 29099 29480 29489
refl 29475
law 29491
subst 29477 29474 29099 29490 29492
* 1457 11081
spec 16982 11081 16983
* 70 11081
* 163 2203
= 29497 16009
refl 29496
law 29499
subst 29498 70 1457 16626 29500
= 1 29497
spec 11910 11081 16992
subst 29502 29496 29460 29503 29500
subst 29473 29496 29494 29501 29504
subst 29473 29494 29475 29495 29505
subst 29473 29475 29100 29493 29506
refl 29461
law 29508
subst 29472 29460 29100 29507 29509
subst 29464 29465 29115 29470 29510
+ 16006 1
* 127 29512
+ 29462 788
= 29513 29514
spec 28050 29443 28051
spec 29515 5 29516
subst 29459 29461 29115 29511 29517
refl 29456
law 29519
subst 29458 29451 29115 29518 29520
+ 1 29453
= 29454 29522
refl 29452
law 29524
subst 29523 70 1457 16626 29525
subst 29455 29456 29121 29521 29526
spec 28050 1 28051
spec 27265 29444 29528
subst 29450 29452 29121 29527 29529
subst 29450 29121 29102 29138 29530
= 29095 788
= 29094 1
+ 29444 1
+ 29447 5
= 29535 1
+ 29443 13
+ 16006 8
+ 5 29512
= 29538 29539
* 17 16011
+ 29541 8
+ 29541 1
+ 5 29543
= 29542 29544
all 29545
spec 34 29443 6212
spec 29546 1 29547
spec 29540 5 29548
+ 29443 8
+ 16006 18
= 29551 29512
refl 29550
law 29553
subst 29552 8 13 19251 29554
+ 29447 1
+ 16006 25
= 29556 29557
+ 29541 5
+ 29559 1
= 29560 29542
all 29561
spec 23 29443 6212
spec 29562 5 29563
spec 29558 1 29564
subst 29536 29550 29537 29555 29565
subst 29536 29537 29445 29549 29566
= 29094 13
= 29093 1
* 5 29109
* 17 29112
= 29571 1
+ 5 29443
spec 17647 29443 17648
* 5 1457
+ 27250 29575
* 17 15990
+ 16540 29577
= 29578 1
+ 5 29575
+ 17 29577
= 29581 25
= 29577 1
* 64 17
spec 16018 17 16020
* 59 17
* 69 127
= 29587 674
refl 29586
law 29589
subst 29588 59 64 16028 29590
= 1 29587
spec 84 17 16033
subst 29592 29586 29575 29593 29590
subst 29583 29586 29584 29591 29594
subst 29583 29584 29443 29585 29595
refl 29580
law 29597
subst 29582 29575 29443 29596 29598
+ 1 29577
= 29578 29600
refl 29576
law 29602
subst 29601 27250 5 21739 29603
subst 29579 29580 29573 29599 29604
spec 27281 1457 27282
subst 29572 29576 29573 29605 29606
subst 29572 29573 29444 29574 29607
= 29093 70
refl 888
law 29610
subst 29609 887 29109 29319 29611
subst 29569 29570 29444 29608 29612
refl 889
law 29614
subst 29568 888 29444 29613 29615
subst 29533 29534 29445 29567 29616
refl 890
law 29618
subst 29532 889 29445 29617 29619
subst 29442 29446 29102 29531 29620
refl 891
law 29622
subst 29441 890 29102 29621 29623
subst 29097 29423 29360 29440 29624
subst 29097 29360 29103 29422 29625
subst 29097 29103 893 29359 29626
gen 29627
gen 29628
gen 29629
mp 897 29091 29630
intro 29631
* 24646 5
* 25287 1
s 29634
= 29633 29635
imp 29636 89
all 29637
imp 29638 89
imp 29639 89
all 29640
imp 29641 89
= 58 262
imp 29643 89
all 29644
spec 26055 208 6212
spec 545 1 6212
mp 545 29646 29647
= 128 142
imp 29649 89
all 29650
imp 29651 89
spec 17160 127 17173
+ 208 5
= 29654 17
spec 362 5 6212
+ 6 17
= 29657 1
+ 51 13
+ 183 5
= 1 29660
= 29660 1
+ 22001 5
= 29663 1
+ 51 18
= 29665 246
refl 28648
law 29667
subst 29666 8 13 19251 29668
+ 22001 1
+ 51 25
= 29670 29671
spec 29147 5 29148
spec 29672 1 29673
subst 29664 28648 29659 29669 29674
= 29660 13
= 183 1
spec 17647 51 17648
= 1 22021
= 22021 1
= 22026 208
refl 23806
law 29682
subst 29681 18326 5 18328 29683
addS 5 0
law 29685
subst 29680 23806 6 29684 29686
refl 23802
law 29688
subst 29679 23802 6 29687 29689
subst 29677 23802 27409 29678 29690
refl 7
law 29692
subst 29676 6 27409 29691 29693
subst 29662 29145 29659 29675 29694
subst 29661 7 29659 29695 29693
+ 246 5
spec 29147 1 29148
spec 29146 5 29698
= 29657 42
refl 29654
law 29701
subst 29700 208 246 23826 29702
subst 29658 29697 29659 29699 29703
subst 29658 29659 7 29696 29704
subst 29658 7 17 6212 29705
mp 29655 29656 29706
intro 29707
mp 364 29653 29708
mp 29652 29709 6212
mp 328 29648 29710
* 26197 5
s 29014
= 29712 29713
imp 29714 89
all 29715
imp 29716 89
imp 29717 89
all 29718
imp 29719 89
* 24646 1
* 24645 24645
* 24645 29722
s 29723
= 29721 29724
imp 29725 89
all 29726
= 246 24645
imp 29728 89
all 29729
imp 29730 89
spec 837 865 6212
= 246 268
imp 29733 89
all 29734
imp 29735 89
imp 250 29736
imp 26780 29737
spec 696 183 6212
spec 29738 262 29739
mp 26776 29740 26811
mp 4059 29741 6212
mp 29731 29732 29742
* 263 627
s 29744
* 29745 5
s 28999
= 29746 29747
imp 29748 89
all 29749
imp 29750 89
imp 29751 89
all 29752
imp 29753 89
* 260 17
* 260 26196
* 29755 29756
+ 29757 5
* 26197 29758
= 29759 29713
imp 29760 89
all 29761
imp 29762 89
* 283 24645
* 10744 29764
+ 29765 1
spec 29752 29766 6212
* 24646 29766
* 25287 29765
s 29769
= 29768 29770
spec 29761 29765 6212
= 29759 1
* 24646 29765
+ 29774 29721
* 26197 29757
+ 29776 29712
= 29777 1
+ 29774 29724
* 26196 26196
* 26196 29780
s 29781
+ 29776 29782
= 29783 1
* 974 29765
s 29785
+ 29774 29786
* 25200 29757
s 29788
+ 29776 29789
= 29790 1
+ 24646 974
* 29792 29765
s 29793
+ 26197 25200
* 29795 29757
s 29796
* 1 29757
s 29798
= 29797 29799
= 1 25316
= 25316 1
+ 283 183
* 29803 490
s 29804
+ 260 283
* 29806 575
s 29807
= 29808 1
+ 24645 974
s 29810
= 1 29795
+ 26197 1
+ 26196 1
s 29814
= 29813 29815
spec 11 24645 6212
spec 29816 974 29817
refl 29792
law 29819
subst 29812 29792 29811 29818 29820
= 29808 208
* 29806 1
+ 271 379
= 29823 29824
+ 263 5
* 29826 1
* 263 1
+ 29828 59
= 29827 29829
all 29830
spec 80 283 6212
spec 29831 183 29832
spec 29825 490 29833
refl 29805
law 29835
subst 29822 29804 29810 29834 29836
subst 29809 29811 29792 29821 29837
s 18420
= 25316 29839
+ 283 17
s 29841
= 1 29806
addS 283 17
law 29844
refl 29803
law 29846
subst 29843 29803 29842 29845 29847
= 263 208
+ 260 127
= 1 29850
refl 29841
law 29852
subst 29851 29841 142 6212 29853
refl 260
law 29855
subst 29849 142 29841 29854 29856
subst 27420 29842 29803 29848 29857
refl 25287
law 29859
subst 29840 260 29803 29858 29860
subst 29802 29805 29792 29838 29861
subst 29801 25287 29792 29862 29860
refl 29794
law 29864
subst 29800 29792 25287 29863 29865
+ 29774 29785
s 29867
+ 29776 29788
s 29869
= 29870 208
= 1 29796
* 29795 1
* 26197 1
* 25200 1
+ 29874 29875
= 29873 29876
+ 29745 5
* 29878 1
* 29745 1
+ 29880 59
= 29879 29881
all 29882
spec 80 24646 6212
spec 29883 974 29884
spec 29877 29765 29885
refl 29793
law 29887
subst 29872 29793 29867 29886 29888
refl 29868
law 29890
subst 29871 29867 29793 29889 29891
addS 29774 29785
law 29893
subst 29791 29868 29794 29892 29894
subst 29791 29794 29770 29866 29895
+ 29776 208
= 29783 29897
= 1 29788
= 29788 1
* 183 10744
* 490 29764
* 29901 29902
* 575 29756
* 1 29904
= 29905 29781
* 283 29755
= 1 29907
= 29907 1
* 183 5
* 283 29910
* 283 17
* 260 29912
= 29913 271
refl 29911
law 29915
subst 29914 29910 490 6212 29916
+ 16006 15990
+ 11081 29918
+ 5 29919
= 1 29913
= 29913 1
+ 5 11081
* 22003 29923
* 22048 27844
= 29925 1
+ 29923 29918
+ 27844 1
+ 17 29164
= 29928 29929
spec 27158 11081 27159
spec 29930 29918 29931
* 51 29923
* 127 29923
+ 29933 29934
* 51 27844
* 142 27844
+ 29936 29937
= 29938 1
+ 29923 29934
+ 27844 29937
= 29941 29928
= 29937 1
+ 15990 16006
+ 1 2198
= 29132 29945
spec 15 15990 6212
spec 29946 16006 29947
* 127 11081
+ 163 29949
* 142 2203
+ 161 29951
= 29952 1
+ 15990 29949
+ 2198 29951
= 29955 29132
= 29951 1
* 5 329
* 17 289
= 29959 70
refl 29958
law 29961
subst 29960 329 2203 16048 29962
* 15990 17
spec 16082 17 16083
* 163 17
* 161 127
= 29967 674
refl 29966
law 29969
subst 29968 163 15990 21213 29970
= 1 29967
spec 21219 17 21220
subst 29972 29966 29949 29973 29970
subst 29957 29966 29964 29971 29974
subst 29957 29964 29958 29965 29975
subst 29957 29958 16006 29963 29976
refl 29954
law 29978
subst 29956 29949 16006 29977 29979
+ 1 29951
= 29952 29981
refl 29950
law 29983
subst 29982 163 15990 21213 29984
subst 29953 29954 29944 29980 29985
* 142 25
+ 161 1202
= 29987 29988
* 262 8
+ 2012 1469
= 29990 29991
all 29992
spec 74 127 6212
spec 29993 5 29994
spec 29989 11081 29995
subst 29943 29950 29944 29986 29996
subst 29943 29944 29918 29948 29997
refl 29940
law 29999
subst 29942 29934 29918 29998 30000
+ 1 29937
= 29938 30002
= 29936 1
* 51 11081
+ 471 30005
+ 10608 28592
= 30007 1
+ 5 30005
+ 17 28592
= 30010 25
spec 56 11081 6212
refl 30009
law 30013
subst 30011 30005 11081 30012 30014
+ 1 28592
= 30007 30016
refl 30006
law 30018
subst 30017 471 5 28606 30019
subst 30008 30009 29923 30015 30020
spec 28613 11081 28619
subst 30004 30006 29923 30021 30022
refl 29935
law 30024
subst 30003 29933 29923 30023 30025
subst 29939 29940 29927 30001 30026
spec 28713 29923 28714
subst 29926 29935 29927 30027 30028
subst 29926 29927 29920 29932 30029
* 22003 29910
* 22048 29912
= 30032 28711
= 29912 1
* 22001 5
* 22003 17
= 30036 1
+ 471 69
+ 10608 329
= 30039 1
+ 5 69
+ 17 329
= 30042 25
refl 30041
law 30044
subst 30043 69 11081 11084 30045
= 30039 29471
refl 30038
law 30048
subst 30047 471 5 28606 30049
subst 30040 30041 29923 30046 30050
= 28693 28696
spec 27413 17 27414
spec 30052 5 30053
subst 30037 30038 29923 30051 30054
= 29912 1457
refl 29910
law 30057
subst 30056 183 22001 22038 30058
subst 30034 30035 29923 30055 30059
refl 30031
law 30061
subst 30033 29910 29923 30060 30062
* 1 29912
= 29913 30064
subst 30065 283 22003 28198 29916
subst 29922 30031 29924 30063 30066
subst 29922 29924 29920 30030 30067
subst 29921 29911 29920 30068 29916
+ 5 15990
* 22001 30070
+ 17 2198
* 22003 30072
= 30073 1
+ 11081 16006
+ 30070 30075
+ 2203 29541
+ 30072 30077
= 30078 1
+ 15990 30075
+ 5 30080
+ 2198 30077
+ 17 30082
= 30083 25
= 30082 1
+ 11081 29944
+ 2198 29541
+ 2203 30087
= 30088 29164
refl 30086
law 30090
subst 30089 29944 29918 29948 30091
+ 2198 29164
+ 2203 29132
= 30093 30094
+ 1124 8
+ 1124 1
+ 5 30097
= 30096 30098
all 30099
spec 34 15990 6212
spec 30100 11081 30101
spec 30095 16006 30102
subst 30085 30086 29919 30092 30103
refl 30081
law 30105
subst 30084 30080 29919 30104 30106
+ 30072 1
+ 17 29132
= 30108 30109
spec 27158 15990 27159
spec 30110 30075 30111
subst 30079 30081 29920 30107 30112
* 51 30070
* 17 30070
+ 30114 30115
* 51 30072
* 127 30072
+ 30117 30118
= 30119 1
+ 30070 30115
+ 30072 30118
= 30122 30108
= 30118 1
+ 69 29577
* 127 2198
+ 329 30126
= 30127 1
+ 11081 29577
+ 2203 30126
= 30130 29164
= 30126 1
* 11081 127
spec 13047 127 13048
* 329 142
= 30135 8173
refl 29587
law 30137
subst 30136 69 11081 11084 30138
= 1 30135
spec 13059 127 13065
subst 30140 29587 29577 30141 30138
subst 30132 29587 30133 30139 30142
subst 30132 30133 16006 30134 30143
refl 30129
law 30145
subst 30131 29577 16006 30144 30146
+ 1 30126
= 30127 30148
refl 30125
law 30150
subst 30149 69 11081 11084 30151
subst 30128 30129 30075 30147 30152
* 127 25
+ 329 788
= 30154 30155
spec 28050 5 28051
spec 30156 15990 30157
subst 30124 30125 30075 30153 30158
refl 30121
law 30160
subst 30123 30115 30075 30159 30161
+ 1 30118
= 30119 30163
= 30117 1
+ 471 29254
* 51 2198
+ 10608 30167
= 30168 1
+ 5 29254
+ 17 30167
= 30171 25
spec 56 15990 6212
refl 30170
law 30174
subst 30172 29254 15990 30173 30175
+ 1 30167
= 30168 30177
refl 30166
law 30179
subst 30178 471 5 28606 30180
subst 30169 30170 30070 30176 30181
spec 28613 15990 28619
subst 30165 30166 30070 30182 30183
refl 30116
law 30185
subst 30164 30114 30070 30184 30186
subst 30120 30121 30076 30162 30187
spec 30052 30070 30053
subst 30074 30116 30076 30188 30189
subst 30074 30076 29920 30113 30190
* 22001 10744
* 22003 29755
= 30193 28693
= 29755 1
* 22003 5
* 22048 17
= 30197 1
+ 471 163
+ 10608 161
= 30200 1
+ 5 163
+ 17 161
= 30203 25
refl 30202
law 30205
subst 30204 163 15990 21213 30206
+ 1 161
= 30200 30208
refl 30199
law 30210
subst 30209 471 5 28606 30211
subst 30201 30202 30070 30207 30212
spec 28713 5 28714
subst 30198 30199 30070 30213 30214
= 29755 1457
refl 10744
law 30217
subst 30216 283 22003 28198 30218
subst 30195 30196 30070 30215 30219
refl 30192
law 30221
subst 30194 10744 30070 30220 30222
* 1 29755
= 29907 30224
refl 29901
law 30226
subst 30225 183 22001 22038 30227
subst 29909 30192 30071 30223 30228
subst 29909 30071 29920 30191 30229
subst 29909 29920 29911 30069 30230
subst 29909 29911 24645 29917 30231
subst 29908 29901 24645 30232 30227
* 26196 1
= 30234 29781
= 1 29904
= 29904 1
* 490 283
* 30238 24645
* 575 260
* 30240 26196
* 1 26196
= 30241 30242
spec 18421 283 18422
refl 30239
law 30245
subst 30243 30238 24645 30244 30246
= 1 30241
* 30240 1
* 575 271
= 30249 30250
spec 18444 283 18445
spec 30251 24645 30252
subst 30248 30239 29902 30253 30246
subst 30237 30239 29722 30247 30254
refl 29902
law 30256
subst 30236 29902 29722 30255 30257
refl 29723
law 30259
subst 30235 29722 29902 30258 30260
subst 29906 24645 29901 30233 30261
* 29755 1
* 25200 30263
* 29907 2337
= 30264 30265
* 25246 59
* 268 7788
= 30267 30268
all 30269
* 263 17
* 30271 59
* 647 70
= 30272 30273
all 30274
all 30275
spec 844 183 6212
spec 30276 490 30277
spec 30270 10744 30278
spec 30266 29764 30279
subst 29900 29903 29723 30262 30280
refl 29785
law 30282
subst 29899 29785 29723 30281 30283
refl 29779
law 30285
subst 29898 29723 29785 30284 30286
subst 29784 29787 29770 29896 30287
+ 29776 1
= 29777 30289
refl 29775
law 30291
subst 30290 29721 29724 6212 30292
subst 29778 29779 29770 30288 30293
+ 29757 1
* 26197 30295
+ 29776 29874
= 30296 30297
* 29745 8
+ 29746 29880
= 30299 30300
all 30301
spec 74 24646 6212
spec 30302 29765 30303
spec 30298 1 30304
subst 29773 29775 29770 30294 30305
mp 29771 29772 30306
intro 30307
mp 29763 29767 30308
intro 30309
mp 29754 6212 30310
intro 30311
gen 30312
mp 29727 29743 30313
intro 30314
dne 30315
mp 29720 6212 30316
intro 30317
gen 30318
mp 29645 29711 30319
intro 30320
dne 30321
mp 29642 6212 30322
intro 30323
gen 30324
mp 255 6212 30325
intro 30326
dne 30327
intro 30328
intro 30329
intro 30330
intro 30331
gen 30332
gen 30333
gen 30334
gen 30335
mp 886 29632 30336
intro 30337
* 289 69
= 30339 1
* 127 83
* 127 69
* 142 30342
= 30343 1
* 127 16017
* 161 163
= 1 30346
spec 21219 70 21220
refl 840
law 30349
subst 30347 840 30345 30348 30350
= 30343 1202
= 30342 1
* 17 163
= 1 30354
= 30354 1
= 30354 70
refl 16017
law 30358
subst 30357 70 1457 16626 30359
subst 30356 29575 29443 29596 30360
subst 30355 16017 29443 30361 30359
* 17 64
= 29949 1
= 29958 59
refl 2433
law 30366
subst 30365 69 11081 11084 30367
* 1457 5
spec 16982 5 16983
* 70 5
= 29966 1457
refl 30371
law 30373
subst 30372 70 1457 16626 30374
= 1 29966
spec 11910 5 16992
subst 30376 30371 30363 30377 30374
subst 30364 30371 30369 30375 30378
subst 30364 30369 2433 30370 30379
subst 30364 2433 29443 30368 30380
= 30342 788
refl 83
law 30383
subst 30382 59 64 16028 30384
subst 30353 30363 29443 30381 30385
subst 30353 29443 16017 30362 30386
refl 30341
law 30388
subst 30352 83 16017 30387 30389
subst 30344 30345 840 30351 30390
spec 28530 59 28531
subst 30340 30341 840 30391 30392
gen 30393
gen 30394
gen 30395
gen 30396
mp 845 30338 30397
intro 30398
* 17 29098
s 30400
= 23272 30401
imp 30402 89
all 30403
imp 30404 89
s 59
* 6 30406
= 30407 832
spec 30403 30406 6212
s 64
* 208 30410
* 1 1
* 1 30412
s 30413
= 30411 30414
* 6 5
s 30416
* 24879 30417
= 30418 1
+ 30412 30413
+ 30412 30420
+ 30412 30421
+ 1 30422
+ 1 30423
+ 1 30424
+ 51 30425
+ 51 30426
* 208 208
* 208 30428
s 30429
* 6 6
* 6 30431
s 30432
= 1 30433
= 30433 1
+ 30426 51
+ 830 831
+ 830 30437
+ 830 30438
+ 5 30439
+ 5 30440
+ 5 30441
+ 51 30442
+ 30443 51
= 30444 1
+ 30425 51
+ 51 30446
+ 30442 51
+ 51 30448
= 30449 246
= 30448 1
+ 51 30424
+ 1 30452
spec 28649 30424 28651
+ 30424 51
+ 1 30455
+ 30441 51
+ 5 30457
= 30458 8
= 30457 1
+ 51 30423
+ 1 30461
spec 28649 30423 28651
+ 30423 51
+ 1 30464
+ 30440 51
+ 5 30466
= 30467 8
= 30466 1
+ 51 30422
+ 1 30470
spec 28649 30422 28651
+ 30422 51
+ 1 30473
+ 30439 51
+ 5 30475
= 30476 8
= 30475 1
+ 51 30421
+ 30412 30479
+ 830 246
+ 830 1
+ 51 30482
= 30481 30483
+ 29098 8
+ 29098 1
+ 5 30486
= 30485 30487
all 30488
spec 34 30412 6212
spec 30489 51 30490
spec 30484 30421 30491
+ 30421 51
+ 30412 30493
+ 30438 51
+ 830 30495
= 30496 30482
= 30495 1
+ 51 30420
+ 30412 30499
spec 30484 30420 30491
+ 30420 51
+ 30412 30502
+ 30437 51
+ 830 30504
= 30505 30482
= 30504 1
+ 51 30413
+ 30412 30508
spec 30484 30413 30491
+ 30413 51
+ 30412 30511
+ 831 51
+ 830 30513
= 30514 30482
+ 831 1
+ 1 831
= 30516 30517
spec 15 30413 6212
spec 30518 51 30519
refl 30512
law 30521
subst 30515 30511 30508 30520 30522
+ 30437 1
+ 830 30516
= 30524 30525
+ 29098 5
+ 30527 1
= 30528 30485
all 30529
spec 23 30412 6212
spec 30530 30413 30531
spec 30526 51 30532
subst 30507 30512 30509 30523 30533
subst 30507 30509 30499 30510 30534
refl 30503
law 30536
subst 30506 30502 30499 30535 30537
+ 30438 1
+ 830 30524
= 30539 30540
spec 30530 30420 30531
spec 30541 51 30542
subst 30498 30503 30500 30538 30543
subst 30498 30500 30479 30501 30544
refl 30494
law 30546
subst 30497 30493 30479 30545 30547
+ 30439 1
+ 830 30539
= 30549 30550
spec 30530 30421 30531
spec 30551 51 30552
subst 30478 30494 30480 30548 30553
subst 30478 30480 30470 30492 30554
refl 30474
law 30556
subst 30477 30473 30470 30555 30557
+ 30440 1
+ 5 30549
= 30559 30560
spec 22 30422 27200
spec 30561 51 30562
subst 30469 30474 30471 30558 30563
subst 30469 30471 30461 30472 30564
refl 30465
law 30566
subst 30468 30464 30461 30565 30567
+ 30441 1
+ 5 30559
= 30569 30570
spec 22 30423 27200
spec 30571 51 30572
subst 30460 30465 30462 30568 30573
subst 30460 30462 30452 30463 30574
refl 30456
law 30576
subst 30459 30455 30452 30575 30577
+ 30442 1
+ 5 30569
= 30579 30580
spec 22 30424 27200
spec 30581 51 30582
subst 30451 30456 30453 30578 30583
subst 30451 30453 30426 30454 30584
refl 30447
law 30586
subst 30450 30446 30426 30585 30587
+ 30443 1
+ 51 30579
= 30589 30590
spec 29147 30425 29148
spec 30591 51 30592
subst 30445 30447 30427 30588 30593
s 30426
= 1 30444
+ 30426 0
s 30597
+ 30443 0
s 30599
= 30600 208
add0 30426
law 30602
refl 30598
law 30604
subst 30601 30597 30426 30603 30605
addS 30426 0
law 30607
subst 30445 30598 30595 30606 30608
refl 30436
law 30610
subst 30596 30436 30595 30609 30611
= 30433 208
= 30432 1
+ 1 30412
+ 1 30615
+ 51 30616
* 246 30617
+ 5 830
+ 5 30619
+ 51 30620
* 27409 30621
= 30622 1
+ 1 30421
+ 30617 30624
+ 5 30438
+ 30621 30626
= 30627 1
+ 30616 30624
+ 51 30629
+ 30620 30626
+ 51 30631
= 30632 246
= 30631 1
+ 30615 30624
+ 1 30635
+ 30619 30626
+ 5 30637
= 30638 8
= 30637 1
+ 30412 30624
+ 1 30641
+ 830 30626
+ 5 30643
= 30644 8
+ 830 8
+ 5 30482
= 30646 30647
spec 30489 1 30490
spec 30648 30421 30649
refl 30642
law 30651
subst 30645 30641 30423 30650 30652
+ 30619 1
= 30654 30647
spec 22 30412 27200
spec 30655 30624 30656
subst 30640 30642 30424 30653 30657
refl 30636
law 30659
subst 30639 30635 30424 30658 30660
+ 30620 1
+ 5 30654
= 30662 30663
spec 22 30615 27200
spec 30664 30624 30665
subst 30634 30636 30425 30661 30666
refl 30630
law 30668
subst 30633 30629 30425 30667 30669
+ 30621 1
+ 51 30662
= 30671 30672
spec 29147 30616 29148
spec 30673 30624 30674
subst 30628 30630 30426 30670 30675
* 51 30617
* 1 30617
+ 30677 30678
* 51 30621
* 5 30621
+ 30680 30681
= 30682 1
+ 30617 30678
+ 30621 30681
= 30685 30671
= 30681 1
* 1 30616
+ 52 30688
* 5 30620
+ 27250 30690
= 30691 1
+ 1 30688
+ 5 30690
= 30694 8
= 30690 1
* 1 30615
+ 30412 30697
* 5 30619
+ 830 30699
= 30700 30482
* 5 8
+ 830 59
= 30702 30703
spec 73 1 27302
spec 30704 30412 30705
refl 30698
law 30707
subst 30701 30697 30420 30706 30708
spec 30704 30615 30705
subst 30696 30698 30421 30709 30710
refl 30693
law 30712
subst 30695 30688 30421 30711 30713
+ 1 30690
= 30691 30715
refl 30689
law 30717
subst 30716 52 1 11518 30718
subst 30692 30693 30624 30714 30719
spec 27316 30616 27317
subst 30687 30689 30624 30720 30721
refl 30684
law 30723
subst 30686 30678 30624 30722 30724
+ 1 30681
= 30682 30726
= 30680 1
* 51 30616
+ 29251 30729
* 51 30620
+ 29251 30731
= 30732 1
+ 51 30729
+ 51 30731
= 30735 246
= 30731 1
* 51 30615
+ 55 30738
* 51 30619
+ 471 30740
= 30741 1
+ 1 30738
+ 5 30740
= 30744 8
= 30740 1
* 51 30412
+ 55 30747
* 51 830
+ 471 30749
= 30750 1
+ 1 30747
+ 5 30749
= 30753 8
spec 56 30412 6212
refl 30752
law 30756
subst 30754 30747 30412 30755 30757
+ 1 30749
= 30750 30759
refl 30748
law 30761
subst 30760 55 1 23742 30762
subst 30751 30752 30615 30758 30763
spec 28617 1 28618
spec 28616 30412 30765
subst 30746 30748 30615 30764 30766
refl 30743
law 30768
subst 30745 30738 30615 30767 30769
+ 1 30740
= 30741 30771
refl 30739
law 30773
subst 30772 55 1 23742 30774
subst 30742 30743 30616 30770 30775
spec 28616 30615 30765
subst 30737 30739 30616 30776 30777
refl 30734
law 30779
subst 30736 30729 30616 30778 30780
+ 1 30731
= 30732 30782
refl 30730
law 30784
subst 30783 29251 51 29266 30785
subst 30733 30734 30617 30781 30786
spec 29273 30616 29274
subst 30728 30730 30617 30787 30788
refl 30679
law 30790
subst 30727 30677 30617 30789 30791
subst 30683 30684 30625 30725 30792
spec 27413 1 27414
spec 27412 30617 30794
subst 30623 30679 30625 30793 30795
subst 30623 30625 30426 30676 30796
* 246 30428
* 27409 30431
= 30799 27410
= 30431 1
* 246 246
* 27409 27409
= 30803 1
+ 246 30615
spec 29146 30615 29698
* 1 246
+ 29271 30807
* 51 27409
* 5 27409
+ 30809 30810
= 30811 1
+ 246 30807
+ 27409 30810
= 30814 29145
= 30810 1
+ 52 30412
+ 27250 830
+ 1 830
= 30818 30819
refl 30817
law 30821
subst 30820 52 1 11518 30822
spec 27316 1 27317
subst 30816 30817 30615 30823 30824
refl 30813
law 30826
subst 30815 30807 30615 30825 30827
+ 1 30810
= 30811 30829
= 30809 1
+ 29251 471
= 30832 1
+ 51 55
+ 51 471
= 30835 246
refl 30834
law 30837
subst 30836 55 1 23742 30838
+ 1 471
= 30832 30840
refl 29272
law 30842
subst 30841 29251 51 29266 30843
subst 30833 30834 246 30839 30844
spec 29273 1 29274
subst 30831 29272 246 30845 30846
refl 30808
law 30848
subst 30830 29271 246 30847 30849
subst 30812 30813 30805 30828 30850
spec 27412 246 30794
subst 30804 30808 30805 30851 30852
subst 30804 30805 30617 30806 30853
* 246 208
* 27409 6
= 30856 27410
refl 30855
law 30858
subst 30857 208 246 23826 30859
* 1 6
= 30431 30861
refl 30428
law 30863
subst 30862 208 246 23826 30864
subst 30801 30855 30802 30860 30865
subst 30801 30802 30617 30854 30866
refl 30798
law 30868
subst 30800 30428 30617 30867 30869
* 1 30431
= 30432 30871
refl 30429
law 30873
subst 30872 208 246 23826 30874
subst 30614 30798 30618 30870 30875
subst 30614 30618 30426 30797 30876
refl 30430
law 30878
subst 30613 30429 30426 30877 30879
subst 30435 30595 30436 30612 30880
subst 30435 30436 30427 30594 30881
subst 30434 30430 30427 30882 30879
+ 51 246
+ 51 30615
* 30884 30885
+ 51 27409
+ 51 30619
* 30887 30888
= 30889 1
+ 1 30624
+ 51 30891
+ 30885 30892
+ 5 30626
+ 51 30894
+ 30888 30895
= 30896 1
+ 30615 30892
+ 51 30898
+ 30619 30895
+ 51 30900
= 30901 246
= 30900 1
+ 30412 30892
+ 1 30904
+ 830 30895
+ 5 30906
= 30907 8
= 30906 1
+ 30412 30891
+ 51 30910
+ 830 30894
+ 51 30912
= 30913 246
= 30912 1
spec 30648 30624 30649
subst 30915 30642 30424 30653 30916
refl 30911
law 30918
subst 30914 30910 30424 30917 30919
spec 30484 30891 30491
subst 30909 30911 30452 30920 30921
refl 30905
law 30923
subst 30908 30904 30452 30922 30924
spec 30655 30892 30656
subst 30903 30905 30453 30925 30926
subst 30903 30453 30426 30454 30927
refl 30899
law 30929
subst 30902 30898 30426 30928 30930
+ 30888 1
+ 51 30654
= 30932 30933
spec 29147 30615 29148
spec 30934 30892 30935
subst 30897 30899 30427 30931 30936
* 51 30885
* 246 30885
+ 30938 30939
* 51 30888
* 27409 30888
+ 30941 30942
= 30943 1
+ 30885 30939
+ 30888 30942
= 30946 30932
= 30942 1
+ 1 30420
+ 30885 30949
+ 5 30437
+ 30888 30951
= 30952 1
+ 30615 30949
+ 51 30954
+ 30619 30951
+ 51 30956
= 30957 246
= 30956 1
+ 30412 30949
+ 1 30960
+ 830 30951
+ 5 30962
= 30963 8
spec 30648 30420 30649
refl 30961
law 30966
subst 30964 30960 30624 30965 30967
spec 30655 30949 30656
subst 30959 30961 30891 30968 30969
refl 30955
law 30971
subst 30958 30954 30891 30970 30972
spec 30934 30949 30935
subst 30953 30955 30892 30973 30974
* 1 30885
+ 30938 30976
* 5 30888
+ 30941 30978
= 30979 1
+ 30885 30976
+ 30888 30978
= 30982 30932
= 30978 1
+ 52 30697
+ 27250 30699
= 30986 1
+ 1 30697
+ 5 30699
= 30989 8
refl 30988
law 30991
subst 30990 30697 30420 30706 30992
+ 1 30699
= 30986 30994
refl 30985
law 30996
subst 30995 52 1 11518 30997
subst 30987 30988 30949 30993 30998
spec 27316 30615 27317
subst 30984 30985 30949 30999 31000
refl 30981
law 31002
subst 30983 30976 30949 31001 31003
+ 1 30978
= 30979 31005
= 30941 1
+ 29251 30738
+ 29251 30740
= 31009 1
+ 51 30738
+ 51 30740
= 31012 246
refl 31011
law 31014
subst 31013 30738 30615 30767 31015
= 31009 30771
refl 31008
law 31018
subst 31017 29251 51 29266 31019
subst 31010 31011 30885 31016 31020
spec 29273 30615 29274
subst 31007 31008 30885 31021 31022
refl 30977
law 31024
subst 31006 30938 30885 31023 31025
subst 30980 30981 30950 31004 31026
spec 27412 30885 30794
subst 30948 30977 30950 31027 31028
subst 30948 30950 30892 30975 31029
refl 30945
law 31031
subst 30947 30939 30892 31030 31032
+ 1 30942
= 30943 31034
refl 30940
law 31036
subst 31035 30938 30885 31023 31037
subst 30944 30945 30893 31033 31038
* 30887 1
+ 55 27410
= 31040 31041
spec 27413 246 27414
spec 31042 30885 31043
subst 30890 30940 30893 31039 31044
subst 30890 30893 30427 30937 31045
* 208 1
s 31047
* 30884 31048
* 30887 30417
= 31050 31040
= 30417 1
+ 30615 51
+ 30619 51
= 31054 1
+ 51 30412
+ 1 31056
spec 28649 30412 28651
+ 30412 51
+ 1 31059
+ 830 51
+ 5 31061
= 31062 8
= 30482 30819
spec 15 30412 6212
spec 31064 51 31065
refl 31060
law 31067
subst 31063 31059 31056 31066 31068
spec 30655 51 30656
subst 31055 31060 31057 31069 31070
subst 31055 31057 30885 31058 31071
s 30615
= 1 31054
+ 30615 0
s 31075
+ 30619 0
s 31077
= 31078 208
add0 30615
law 31080
refl 31076
law 31082
subst 31079 31075 30615 31081 31083
addS 30615 0
law 31085
subst 31055 31076 31073 31084 31086
refl 31053
law 31088
subst 31074 31053 31073 31087 31089
= 30417 208
= 30416 1
* 246 1
* 27409 5
= 31094 1
+ 55 30412
+ 471 830
= 31097 30819
refl 31096
law 31099
subst 31098 55 1 23742 31100
spec 27412 1 30794
subst 31095 31096 30615 31101 31102
= 30416 64
refl 31047
law 31105
subst 31104 208 246 23826 31106
subst 31092 31093 30615 31103 31107
refl 31048
law 31109
subst 31091 31047 30615 31108 31110
subst 31052 31073 31053 31090 31111
subst 31052 31053 30885 31072 31112
refl 31049
law 31114
subst 31051 31048 30885 31113 31115
* 1 30417
= 30418 31117
s 208
= 24879 1
+ 246 51
+ 27409 51
= 31122 1
+ 51 23799
+ 51 23802
= 31125 246
refl 31124
law 31127
subst 31126 23799 246 23801 31128
spec 29146 51 29698
subst 31123 31124 30884 31129 31130
s 246
= 1 31122
+ 246 0
s 31134
+ 27409 0
s 31136
= 31137 208
add0 246
law 31139
refl 31135
law 31141
subst 31138 31134 246 31140 31142
addS 246 0
law 31144
subst 31123 31135 31132 31143 31145
refl 31121
law 31147
subst 31133 31121 31132 31146 31148
= 24879 208
refl 31119
law 31151
subst 31150 208 246 23826 31152
subst 31120 31132 31121 31149 31153
subst 31120 31121 30884 31131 31154
* 31119 31048
refl 31156
law 31157
subst 31118 31119 30884 31155 31158
subst 30419 31049 30886 31116 31159
subst 30419 30886 30427 31046 31160
subst 30419 30427 30430 30883 31161
subst 30415 208 5 23267 31162
mp 30408 30409 31163
intro 31164
mp 30405 6212 31165
intro 31166
gen 31167
mp 211 23260 31168
intro 31169
dne 31170
intro 31171
gen 31172
mp 838 30399 31173
intro 31174
= 8 283
imp 31176 89
all 31177
imp 31178 89
imp 31179 815
imp 250 31180
all 31181
imp 31182 819
imp 31183 89
imp 31184 89
imp 250 31185
imp 31186 89
imp 31187 89
all 31188
imp 31189 89
imp 827 31190
all 31191
imp 1915 815
imp 250 31193
all 31194
imp 31195 215
imp 31196 89
imp 31197 89
imp 250 31198
imp 31199 89
imp 31200 89
all 31201
imp 31202 89
ind 827
= 59 183
imp 31205 89
all 31206
imp 31207 89
imp 1915 31208
imp 250 31209
all 31210
imp 117 89
imp 31211 31212
imp 31213 89
imp 31214 89
imp 545 31215
imp 31216 89
spec 31201 208 6212
mp 545 6212 29647
= 246 0
imp 31220 89
all 31221
imp 31222 89
spec 196 0 6212
spec 7981 1 7982
spec 7980 0 31225
mp 250 31226 6212
mp 1915 31227 6212
mp 31223 31224 31228
intro 31229
dne 31230
intro 31231
intro 31232
gen 31233
mp 31211 6212 31234
mp 117 31235 26567
intro 31236
mp 31214 31219 31237
intro 31238
mp 31217 31218 31239
intro 31240
mp 31203 31204 31241
= 8 260
imp 31243 89
all 31244
imp 31245 89
imp 31246 815
imp 250 31247
all 31248
imp 1021 89
imp 31249 31250
imp 31251 89
imp 31252 89
imp 250 31253
imp 31254 89
imp 31255 89
all 31256
imp 31257 89
* 5 183
= 246 31259
imp 31260 89
all 31261
imp 31262 89
* 17 283
= 59 31264
imp 31265 89
all 31266
imp 31267 89
imp 31179 31268
imp 250 31269
all 31270
= 128 31259
imp 31272 89
all 31273
imp 31274 89
imp 31275 89
imp 31271 31276
imp 31277 89
imp 31278 89
imp 31263 31279
imp 31280 89
spec 31256 30861 6212
spec 696 1 6212
spec 695 6 31283
mp 250 31284 6212
spec 545 5 6212
mp 19753 31285 31286
mp 31263 6212 31287
= 1 183
imp 31289 89
spec 16525 183 16527
imp 853 901
imp 250 31292
spec 31293 1 6212
mp 250 31294 6212
spec 736 17 17153
spec 224 183 28979
mp 31179 31297 6212
mp 31290 31298 6212
mp 391 31296 31299
mp 811 31295 31300
mp 815 31291 31301
mp 31268 6212 31302
intro 31303
= 64 31259
spec 31266 5 6212
= 1457 31264
subst 3183 1 183 6212 7785
* 1 283
= 379 31309
spec 66 183 6212
spec 31310 5 31311
subst 31307 183 1 31308 31312
mp 31305 31306 31313
intro 31314
mp 31268 6212 31315
intro 31316
mp 31290 31304 31317
intro 31318
dne 31319
intro 31320
intro 31321
gen 31322
mp 31271 6212 31323
= 8 31259
imp 31325 89
all 31326
imp 31327 89
spec 11660 1 11661
spec 26728 30861 31329
mp 136 31330 6212
spec 806 1 6212
spec 805 6 31332
mp 19753 31333 31286
mp 31328 31331 31334
mp 31275 31324 31335
intro 31336
mp 31278 31288 31337
intro 31338
mp 31281 31282 31339
intro 31340
intro 31341
mp 136 6212 6212
intro 31343
intro 31344
mp 820 6212 31345
intro 31346
dne 31347
mp 136 31342 31348
intro 31349
mp 818 6212 6212
intro 31351
intro 31352
mp 820 6212 31353
intro 31354
dne 31355
mp 818 31350 31356
intro 31357
mp 821 6212 6212
intro 31359
intro 31360
mp 823 6212 31361
intro 31362
dne 31363
mp 821 31358 31364
intro 31365
mp 823 6212 25885
intro 31367
dne 31368
mp 250 31366 31369
intro 31370
mp 824 31371 6212
mp 31258 6212 31372
intro 31373
gen 31374
mp 826 6212 31375
intro 31376
dne 31377
intro 31378
gen 31379
mp 31192 31242 31380
gen 31381
mp 829 31175 31382
intro 31383
+ 16540 1
= 31385 69
imp 31386 89
all 31387
imp 31388 89
= 25 16540
imp 31390 89
all 31391
imp 31392 89
= 128 28038
imp 31394 89
all 31395
imp 31396 89
+ 28038 1
= 31398 5
imp 31399 89
all 31400
imp 31401 89
imp 31402 136
imp 31397 31403
spec 26729 27250 26730
spec 31404 59 31405
= 5 27250
imp 306 136
spec 125 5 6212
spec 31408 27250 31409
= 1 16540
refl 27250
law 31412
subst 31411 27250 5 21739 31413
mp 31407 31410 31414
mp 31393 31406 31415
= 31398 163
imp 31417 89
all 31418
imp 31419 89
imp 250 31420
imp 17037 31421
= 162 299
imp 31423 89
all 31424
imp 31425 89
imp 123 31426
imp 26772 31427
all 31428
= 17577 163
imp 31430 89
all 31431
imp 31432 89
imp 123 31433
imp 20010 31434
all 31435
all 31436
spec 172 5 6212
spec 31437 5 31438
spec 31429 51 31439
spec 31422 1 31440
mp 17033 31441 17059
mp 250 31442 6212
mp 31389 31416 31443
intro 31444
gen 31445
gen 31446
mp 807 31384 31447
intro 31448
= 1202 329
imp 31450 89
all 31451
imp 31452 89
* 127 64
= 31454 69
spec 31451 64 6212
* 142 11081
= 31457 1
* 788 5
* 299 17
= 31460 1457
refl 31459
law 31462
subst 31461 788 17 6212 31463
= 1 31460
spec 13062 5 16071
subst 31465 31459 31454 31466 31463
subst 31458 31459 69 31464 31467
mp 31455 31456 31468
intro 31469
mp 31453 6212 31470
intro 31471
gen 31472
mp 791 6212 31473
intro 31474
dne 31475
intro 31476
gen 31477
gen 31478
gen 31479
mp 800 31449 31480
intro 31481
+ 29755 1
= 31483 163
imp 31484 89
all 31485
imp 31486 89
= 776 29755
imp 31488 89
all 31489
imp 31490 89
= 1629 25584
imp 31492 89
all 31493
imp 31494 89
+ 25584 1
= 31496 5
imp 31497 89
all 31498
imp 31499 89
= 1629 5
imp 31501 89
all 31502
imp 31503 89
imp 31500 31504
imp 31495 31505
= 21868 17
imp 31507 89
all 31508
imp 31509 89
= 21868 5
imp 31511 89
all 31512
imp 31513 89
imp 123 31514
imp 31510 31515
all 31516
spec 140 29092 6212
spec 31517 10744 31518
spec 31506 70 31519
+ 161 51
+ 31521 1
= 31522 29755
imp 31523 89
all 31524
imp 31525 89
= 776 31521
imp 31527 89
all 31528
imp 31529 89
+ 1627 51
= 1629 31531
imp 31532 89
all 31533
imp 31534 89
+ 31531 1
= 31536 5
imp 31537 89
all 31538
imp 31539 89
imp 31540 31504
imp 31535 31541
+ 163 51
spec 31517 31543 31518
spec 31542 10744 31544
= 29092 31543
= 775 1
imp 31547 31504
spec 125 29092 6212
spec 31548 31543 31549
= 1 31521
= 31521 1
spec 29946 51 29947
= 31521 23799
refl 31543
law 31555
subst 31554 163 15990 21213 31556
subst 31552 29298 29112 31553 31557
subst 31551 31543 29112 31558 31556
s 15990
+ 2198 51
= 1 31561
= 31561 1
+ 2198 0
s 31564
= 31565 208
add0 15990
law 31567
refl 29303
law 31569
subst 31566 29302 15990 31568 31570
addS 15990 0
law 31572
subst 31563 29303 31560 31571 31573
refl 29298
law 31575
subst 31562 29298 31560 31574 31576
= 775 208
refl 29092
law 31579
subst 31578 163 15990 21213 31580
subst 31547 31560 29298 31577 31581
subst 31547 29298 29112 31553 31582
subst 31547 29112 31543 31559 31583
mp 31546 31550 31584
mp 31530 31545 31585
+ 161 17
+ 31587 1
= 31588 29755
imp 31589 89
all 31590
imp 31591 89
= 31522 31587
imp 31593 89
all 31594
imp 31595 89
+ 1627 127
= 31536 31597
imp 31598 89
all 31599
imp 31600 89
+ 31597 1
= 31602 5
imp 31603 89
all 31604
imp 31605 89
imp 31606 31540
imp 31601 31607
+ 7064 51
+ 31609 1
= 31610 17
imp 31611 89
all 31612
imp 31613 89
= 31610 5
imp 31615 89
all 31616
imp 31617 89
imp 123 31618
imp 31614 31619
all 31620
+ 163 5
spec 140 31543 6212
spec 31621 31622 31623
spec 31608 10744 31624
= 162 161
imp 31626 89
all 31627
imp 31628 89
+ 1627 1
= 31630 1627
imp 31631 89
all 31632
imp 31633 89
+ 1627 5
= 31536 31635
imp 31636 89
all 31637
imp 31638 89
imp 250 31639
imp 31634 31640
= 7065 7064
imp 31642 89
all 31643
imp 31644 89
+ 7064 17
+ 31646 1
+ 7064 5
= 31647 31648
imp 31649 89
all 31650
imp 31651 89
imp 123 31652
imp 31645 31653
all 31654
* 575 262
+ 31656 1
= 31657 127
imp 31658 89
all 31659
imp 31660 89
+ 31656 17
+ 31662 1
= 31663 150
imp 31664 89
all 31665
imp 31666 89
imp 123 31667
imp 31661 31668
all 31669
all 31670
spec 159 163 6212
spec 31671 163 31672
spec 31655 51 31673
spec 31641 5 31674
spec 107 163 6212
mp 31629 31675 31676
mp 689 31677 6212
mp 31596 31625 31678
= 31622 10744
= 31587 1
imp 31681 31606
spec 125 31622 6212
spec 31682 10744 31683
= 1 29755
subst 31685 10744 30070 30220 30218
+ 15990 5
spec 29946 5 29947
= 31587 42
refl 31622
law 31690
subst 31689 163 15990 21213 31691
subst 31681 31687 30070 31688 31692
subst 31681 30070 10744 31686 31693
mp 31680 31684 31694
mp 31592 31679 31695
mp 31526 31586 31696
mp 31491 31520 31697
= 4136 142
imp 31699 89
all 31700
imp 31701 89
= 31496 299
imp 31703 89
all 31704
imp 31705 89
imp 136 31706
imp 31702 31707
= 3102 262
imp 31709 89
all 31710
imp 31711 89
* 570 17
+ 31713 1
= 31714 2012
imp 31715 89
all 31716
imp 31717 89
imp 123 31718
imp 31712 31719
all 31720
* 1516 17
+ 31722 1
= 31723 163
imp 31724 89
all 31725
imp 31726 89
imp 123 31727
imp 20888 31728
all 31729
all 31730
spec 172 283 6212
spec 31731 17 31732
spec 31721 5 31733
spec 31708 1 31734
mp 774 31735 6212
mp 123 31736 6212
mp 31487 31698 31737
intro 31738
intro 31739
intro 31740
gen 31741
gen 31742
gen 31743
gen 31744
mp 787 31482 31745
intro 31746
= 51 478
imp 31748 89
all 31749
imp 31750 89
imp 31751 89
imp 476 31752
imp 31753 89
= 51 413
imp 31755 89
all 31756
imp 31757 89
imp 31758 89
imp 411 31759
imp 31760 89
s 11903
+ 31762 1
= 31763 496
imp 31764 89
all 31765
imp 31766 89
+ 501 11903
= 51 31768
imp 31769 89
all 31770
imp 31771 89
imp 31772 89
imp 31767 31773
imp 31774 89
imp 31761 31775
imp 489 31776
all 31777
all 31778
imp 31754 89
imp 31779 31780
imp 31781 89
imp 31782 89
imp 31754 31783
imp 31784 89
imp 31785 89
all 31786
imp 31787 89
spec 767 51 6212
s 29251
= 470 31790
imp 31791 89
all 31792
imp 31793 89
* 1 31790
+ 31795 51
= 51 31796
imp 31797 89
all 31798
imp 31799 89
imp 31800 89
imp 31794 31801
imp 31802 89
* 183 51
s 31804
= 7 31805
imp 31806 89
all 31807
imp 31808 89
* 1 31805
+ 31810 5
= 51 31811
imp 31812 89
all 31813
imp 31814 89
imp 31815 89
imp 31809 31816
imp 31817 89
+ 31560 1
* 494 51
s 31820
= 31819 31821
imp 31822 89
all 31823
imp 31824 89
* 1 31821
+ 31826 15990
= 51 31827
imp 31828 89
all 31829
imp 31830 89
imp 31831 89
imp 31825 31832
imp 31833 89
imp 31818 31834
imp 489 31835
all 31836
all 31837
imp 31803 89
imp 31838 31839
imp 31840 89
imp 31841 89
imp 31803 31842
imp 31843 89
spec 31786 51 6212
+ 469 0
= 31846 31790
spec 31792 0 6212
= 31846 1
+ 51 51
= 1 31790
= 31790 1
= 1 31850
= 31850 1
+ 51 0
s 31855
= 31856 208
add0 51
law 31858
refl 31856
law 31860
subst 31857 31855 51 31859 31861
addS 51 0
law 31863
subst 31854 31856 469 31862 31864
refl 31850
law 31866
subst 31853 31850 469 31865 31867
= 31790 208
refl 31790
law 31870
subst 31869 29251 51 29266 31871
subst 31852 469 31850 31868 31872
subst 31851 31790 31850 31873 31871
+ 31850 0
add0 31850
law 31876
= 31846 8013
refl 31846
law 31879
subst 31878 469 31850 31868 31880
subst 31849 31875 31850 31877 31881
subst 31849 31850 31790 31874 31882
mp 31847 31848 31883
intro 31884
mp 31794 6212 31885
* 0 31790
+ 31887 51
= 51 31888
spec 31798 0 6212
= 1 31888
= 31888 1
+ 0 51
spec 3 51 6212
= 31888 23799
= 31887 1
* 0 31850
spec 49 31850 6212
= 31887 48
refl 31887
law 31900
subst 31899 31790 31850 31873 31901
subst 31896 31897 0 31898 31902
refl 31888
law 31904
subst 31895 31887 0 31903 31905
subst 31892 31893 51 31894 31906
subst 31891 31888 51 31907 31905
mp 31889 31890 31908
intro 31909
mp 31800 31886 31910
intro 31911
mp 31803 6212 31912
mp 31838 6212 25987
mp 31803 31914 31912
intro 31915
mp 31841 31913 31916
intro 31917
mp 31844 31845 31918
intro 31919
mp 31788 31789 31920
intro 31921
gen 31922
mp 770 31747 31923
intro 31924
+ 22021 1
= 31926 23802
imp 31927 89
all 31928
imp 31929 89
= 19289 18
imp 31931 89
all 31932
imp 31933 89
imp 31934 1729
all 31935
spec 181 5 6212
spec 31936 1 31937
spec 179 51 31938
= 184 23802
imp 31940 89
all 31941
imp 31942 89
= 31926 183
imp 31944 89
all 31945
imp 31946 89
+ 22023 1
= 31948 283
imp 31949 89
all 31950
imp 31951 89
= 31948 5
imp 31953 89
all 31954
imp 31955 89
imp 17168 31956
imp 31952 31957
+ 22060 1
= 31959 17
imp 31960 89
all 31961
imp 31962 89
= 31959 5
imp 31964 89
all 31965
imp 31966 89
imp 123 31967
imp 31963 31968
all 31969
spec 140 23802 6212
spec 31970 6 31971
spec 31958 23799 31972
= 23802 6
imp 29680 31956
spec 125 23802 6212
spec 31975 6 31976
refl 6
law 31978
subst 31289 6 27409 29691 31979
subst 29680 27409 6 31980 29678
mp 31974 31977 31981
mp 31947 31973 31982
= 7 23802
imp 31984 89
all 31985
imp 31986 89
= 284 183
imp 31988 89
all 31989
imp 31990 89
imp 201 17168
imp 31991 31992
spec 25974 208 25975
spec 31993 23799 31994
mp 188 31995 6212
= 208 23799
spec 23794 23799 23795
subst 23803 23799 246 23801 23817
subst 23793 246 23799 31999 23826
mp 31997 31998 32000
mp 31987 31996 32001
mp 31943 31983 32002
mp 31930 31939 32003
intro 32004
gen 32005
gen 32006
mp 738 31925 32007
intro 32008
imp 622 250
all 32010
imp 732 32011
all 32012
imp 537 250
all 32014
ind 732
imp 22577 538
spec 540 5 6212
spec 32017 1 32018
mp 537 32019 6212
subst 3183 1 51 32020 7785
spec 107 51 6212
subst 250 51 1 32021 32022
intro 32023
gen 32024
mp 32015 32016 32025
= 5 8173
imp 32027 89
imp 1355 32028
imp 32029 89
imp 32030 89
all 32031
imp 32032 89
imp 22908 32033
imp 21788 89
imp 21586 32035
all 32036
spec 684 17 6212
spec 32037 5 32038
spec 32034 1 32039
mp 622 32040 6212
mp 675 6212 6212
intro 32042
intro 32043
mp 677 6212 32044
intro 32045
dne 32046
subst 1232 5 674 32047 10588
spec 695 127 31283
spec 14138 1 6212
mp 673 6212 6212
intro 32051
intro 32052
mp 677 6212 32053
intro 32054
dne 32055
mp 673 32050 32056
mp 250 32049 32057
mp 849 32058 6212
subst 250 674 5 32048 32059
mp 689 6212 32060
intro 32061
gen 32062
mp 680 32041 32063
intro 32064
dne 32065
intro 32066
gen 32067
intro 32068
gen 32069
mp 32013 32026 32070
intro 32071
gen 32072
mp 735 32009 32073
intro 32074
+ 29251 1
= 32076 69
imp 32077 89
all 32078
imp 32079 89
= 246 29251
imp 32081 89
all 32082
imp 32083 89
= 32076 5
imp 32085 89
all 32086
imp 32087 89
imp 32088 250
imp 32084 32089
spec 7981 29251 7982
spec 32090 59 32091
= 51 29251
imp 11525 250
spec 125 51 6212
spec 32094 29251 32095
= 1 29251
refl 29251
law 32098
subst 32097 29251 51 29266 32099
mp 32093 32096 32100
mp 32084 32092 32101
= 32076 163
imp 32103 89
all 32104
imp 32105 89
imp 250 32106
imp 324 32107
= 26791 299
imp 32109 89
all 32110
imp 32111 89
imp 123 32112
imp 849 32113
all 32114
spec 26806 5 26807
spec 32115 51 32116
spec 32108 1 32117
mp 689 32118 6212
mp 250 32119 6212
mp 32080 32102 32120
intro 32121
intro 32122
gen 32123
gen 32124
mp 697 32075 32125
intro 32126
imp 22959 89
= 127 11916
imp 32129 89
imp 1543 32130
imp 32131 89
imp 32132 89
all 32133
imp 32134 89
s 30271
= 7 32136
imp 32137 89
all 32138
imp 32139 89
* 1 32136
+ 32141 5
= 127 32142
imp 32143 89
all 32144
imp 32145 89
imp 32146 89
imp 32140 32147
imp 32148 89
imp 32149 89
all 32150
imp 24484 89
all 32152
imp 32153 89
all 32154
spec 568 5 6212
spec 32155 1 32156
spec 566 127 32157
= 142 13079
imp 32159 89
imp 14113 32160
imp 32161 89
imp 32162 89
all 32163
imp 32164 89
spec 32163 1 6212
= 142 478
imp 32167 89
all 32168
imp 32169 89
imp 32170 89
imp 476 32171
imp 32172 89
= 490 413
imp 32174 89
all 32175
imp 32176 89
imp 32177 89
imp 411 32178
imp 32179 89
= 490 1167
imp 32181 89
all 32182
imp 32183 89
imp 32184 89
imp 1166 32185
imp 32186 89
imp 32180 32187
imp 1325 32188
all 32189
all 32190
= 184 1330
imp 32192 89
all 32193
imp 32194 89
+ 1335 17
= 142 32196
imp 32197 89
all 32198
imp 32199 89
imp 32200 89
imp 32195 32201
imp 32202 89
imp 32203 89
imp 32191 32204
imp 32205 89
imp 32206 89
imp 32173 32207
imp 32208 89
imp 32209 89
all 32210
imp 32211 89
spec 1541 17 6212
= 470 23777
imp 32214 89
all 32215
imp 32216 89
+ 24554 51
= 127 32218
imp 32219 89
all 32220
imp 32221 89
imp 32222 89
imp 32217 32223
imp 32224 89
* 494 142
s 32226
= 630 32227
imp 32228 89
all 32229
imp 32230 89
* 1 32227
+ 32232 628
= 262 32233
imp 32234 89
all 32235
imp 32236 89
imp 32237 89
imp 32231 32238
imp 32239 89
imp 1113 32240
imp 626 32241
all 32242
all 32243
imp 32244 32150
imp 32245 89
imp 32246 89
imp 32225 32247
imp 32248 89
spec 32210 5 6212
mp 32225 6212 6212
= 284 2874
imp 32252 89
all 32253
imp 32254 89
* 24593 262
s 32256
= 1162 32257
imp 32258 89
all 32259
imp 32260 89
* 1 32257
+ 32262 1160
= 490 32263
imp 32264 89
all 32265
imp 32266 89
imp 32267 89
imp 32261 32268
imp 32269 89
imp 25285 32270
imp 32255 32271
* 494 490
s 32273
= 1429 32274
imp 32275 89
all 32276
imp 32277 89
* 1 32274
+ 32279 1427
= 575 32280
imp 32281 89
all 32282
imp 32283 89
imp 32284 89
imp 32278 32285
imp 32286 89
imp 988 32287
imp 20804 32288
all 32289
spec 32290 5 6212
spec 32272 1 32291
= 2293 1516
imp 32293 89
all 32294
imp 32295 89
imp 25520 17168
imp 17818 32297
spec 25974 490 25975
spec 32298 570 32299
mp 626 32300 6212
spec 117 490 6212
mp 32296 32301 32302
mp 21792 32292 32303
mp 1113 32304 6212
intro 32305
intro 32306
gen 32307
gen 32308
mp 32244 6212 32309
mp 32149 32310 6212
intro 32311
mp 32246 32251 32312
intro 32313
mp 32249 32250 32314
intro 32315
mp 32212 32213 32316
intro 32317
mp 1543 6212 32318
* 21796 17
s 32320
= 493 32321
imp 32322 89
all 32323
imp 32324 89
* 1 32321
+ 32326 491
= 127 32327
imp 32328 89
all 32329
imp 32330 89
imp 32331 89
imp 32325 32332
imp 32333 89
= 261 32321
imp 32335 89
all 32336
imp 32337 89
+ 32326 142
= 127 32339
imp 32340 89
all 32341
imp 32342 89
imp 32343 89
imp 32338 32344
imp 32345 89
* 20765 127
s 32347
= 4136 32348
imp 32349 89
all 32350
imp 32351 89
* 1 32348
+ 32353 262
= 142 32354
imp 32355 89
all 32356
imp 32357 89
imp 32358 89
imp 32352 32359
imp 32360 89
= 7 32348
imp 32362 89
all 32363
imp 32364 89
+ 32353 5
= 142 32366
imp 32367 89
all 32368
imp 32369 89
imp 32370 89
imp 32365 32371
imp 32372 89
imp 32373 4172
imp 32361 32374
* 20811 142
s 32376
= 184 32377
imp 32378 89
all 32379
imp 32380 89
* 1 32377
+ 32382 17
= 262 32383
imp 32384 89
all 32385
imp 32386 89
imp 32387 89
imp 32381 32388
imp 32389 89
= 7 32377
imp 32391 89
all 32392
imp 32393 89
+ 32382 5
= 262 32395
imp 32396 89
all 32397
imp 32398 89
imp 32399 89
imp 32394 32400
imp 32401 89
imp 32402 119
imp 32390 32403
all 32404
imp 25285 119
imp 25273 32406
all 32407
all 32408
= 575 442
imp 32410 89
all 32411
imp 32412 89
imp 32413 89
imp 440 32414
imp 32415 89
= 575 454
imp 32417 89
all 32418
imp 32419 89
imp 32420 89
imp 453 32421
imp 32422 89
imp 32423 119
imp 32416 32424
all 32425
all 32426
all 32427
spec 467 17 6212
spec 32428 5 32429
spec 32409 260 32430
spec 32405 127 32431
spec 32375 11916 32432
mp 32346 32433 6212
= 4136 263
imp 32435 89
all 32436
imp 32437 89
= 3102 570
imp 32439 89
all 32440
imp 32441 89
* 570 127
s 32443
= 7 32444
imp 32445 89
all 32446
imp 32447 89
* 1 32444
+ 32449 5
= 142 32450
imp 32451 89
all 32452
imp 32453 89
imp 32454 89
imp 32448 32455
imp 32456 89
= 578 32348
imp 32458 89
all 32459
imp 32460 89
+ 32353 576
= 142 32462
imp 32463 89
all 32464
imp 32465 89
imp 32466 89
imp 32461 32467
imp 32468 89
imp 32457 32469
imp 32442 32470
imp 21792 32241
all 32472
spec 32473 142 6212
spec 32471 1 32474
spec 107 260 6212
mp 32438 32475 32476
mp 32149 32477 6212
mp 32334 32434 32478
mp 32129 32319 32479
intro 32480
mp 32132 32166 32481
intro 32482
mp 32165 6212 32483
intro 32484
gen 32485
mp 32151 32158 32486
intro 32487
dne 32488
intro 32489
mp 610 6212 6212
intro 32491
intro 32492
mp 612 6212 32493
intro 32494
dne 32495
mp 610 32490 32496
intro 32497
mp 594 6212 6212
intro 32499
intro 32500
mp 612 6212 32501
intro 32502
dne 32503
mp 594 32498 32504
intro 32505
mp 613 6212 6212
intro 32507
intro 32508
mp 615 6212 32509
intro 32510
dne 32511
mp 613 32506 32512
intro 32513
mp 615 6212 25175
intro 32515
dne 32516
mp 485 32514 32517
intro 32518
mp 616 32519 6212
mp 32135 6212 32520
intro 32521
gen 32522
mp 618 6212 32523
intro 32524
dne 32525
mp 32128 6212 32526
intro 32527
gen 32528
mp 621 6212 32529
intro 32530
dne 32531
intro 32532
gen 32533
gen 32534
gen 32535
mp 685 32127 32536
intro 32537
imp 429 89
all 32539
+ 936 5
= 32541 17
imp 32542 89
all 32543
imp 32544 89
imp 32545 89
imp 453 32546
imp 32547 89
imp 32548 89
all 32549
imp 32550 89
* 208 5
spec 557 32552 6212
spec 32551 17 32553
imp 461 89
all 32555
imp 32556 89
spec 32555 1 6212
= 32541 262
imp 32559 89
all 32560
imp 32561 89
imp 32562 89
imp 453 32563
imp 32564 89
imp 32565 461
* 866 1
+ 32567 5
= 32568 490
imp 32569 89
all 32570
imp 32571 89
imp 32572 89
imp 24353 32573
imp 32574 89
imp 32575 24362
all 32576
= 422 575
imp 32578 89
all 32579
imp 32580 89
imp 32581 89
imp 411 32582
imp 32583 89
= 575 413
imp 32585 89
all 32586
imp 32587 89
imp 32588 89
imp 411 32589
imp 32590 89
imp 32584 32591
all 32592
all 32593
spec 562 127 6212
spec 32594 17 32595
spec 32577 5 32596
spec 32566 1 32597
mp 429 32598 6212
mp 420 32558 32599
intro 32600
mp 32557 6212 32601
intro 32602
gen 32603
mp 32540 32554 32604
intro 32605
dne 32606
gen 32607
gen 32608
gen 32609
mp 569 32538 32610
intro 32611
mp 411 6212 6212
intro 32613
intro 32614
mp 428 6212 32615
intro 32616
dne 32617
mp 411 6212 32618
mp 426 6212 6212
intro 32620
intro 32621
mp 428 6212 32622
intro 32623
dne 32624
spec 444 1 6212
+ 26675 17
= 32627 42
= 936 441
spec 66 407 6212
spec 32629 1 32630
refl 422
law 32632
subst 32628 421 412 32631 32633
= 1 32627
subst 32635 422 142 6212 32633
subst 4484 422 413 32634 32636
mp 414 32626 32637
intro 32638
mp 446 6212 32639
intro 32640
gen 32641
mp 425 32625 32642
intro 32643
dne 32644
mp 417 32619 32645
intro 32646
intro 32647
gen 32648
gen 32649
gen 32650
gen 32651
mp 563 32612 32652
intro 32653
= 392 183
imp 32655 89
all 32656
imp 32657 89
imp 32658 89
imp 391 32659
imp 32660 89
imp 32661 89
all 32662
imp 32663 89
imp 556 32664
all 32665
= 23273 0
imp 32667 89
all 32668
imp 32669 89
imp 32670 89
imp 23271 32671
imp 32672 89
imp 32673 89
all 32674
imp 32675 89
ind 556
+ 58 0
= 32678 0
imp 32679 89
all 32680
imp 32681 89
imp 32682 89
imp 545 32683
imp 32684 89
spec 32674 0 6212
* 208 0
+ 32687 0
= 32688 0
spec 32680 0 6212
* 6 0
+ 32691 0
= 32692 1
mul0 208
law 32694
add0 32687
law 32696
subst 32693 32687 0 32695 32697
mp 32689 32690 32698
intro 32699
mp 32682 31219 32700
intro 32701
mp 32685 32686 32702
intro 32703
mp 32676 32677 32704
+ 271 5
= 32706 283
imp 32707 89
all 32708
imp 32709 89
imp 32710 89
imp 17152 32711
imp 32712 89
imp 32713 89
all 32714
imp 32715 89
mp 550 6212 6212
intro 32717
intro 32718
mp 552 6212 32719
intro 32720
dne 32721
+ 29828 5
= 32723 260
imp 32724 89
all 32725
imp 32726 89
imp 32727 89
imp 23299 32728
imp 32729 89
imp 32730 89
all 32731
imp 32732 89
= 6 283
imp 32734 89
= 24588 260
imp 32736 89
all 32737
imp 32738 89
+ 271 183
= 32740 283
imp 32741 89
all 32742
imp 32743 89
imp 32744 89
imp 32739 32745
imp 32746 89
spec 32731 6 6212
imp 29677 89
= 24594 5
imp 32750 89
all 32751
imp 32752 89
imp 32749 32753
imp 17168 32754
spec 225 6 6212
spec 32755 283 32756
mp 25919 32757 6212
mp 32735 32758 6212
mp 32739 6212 32759
+ 379 6
= 32761 183
spec 32742 1 6212
+ 268 183
= 32764 1
s 392
+ 268 17
s 32767
= 32768 208
refl 32766
law 32770
subst 32769 392 17 6212 32771
addS 379 5
law 32773
subst 32765 32766 183 32772 32774
mp 32762 32763 32775
intro 32776
mp 32744 32760 32777
intro 32778
mp 32747 32748 32779
intro 32780
mp 32733 6212 32781
intro 32782
+ 271 0
= 32784 283
imp 32785 89
all 32786
imp 32787 89
imp 32788 89
imp 26780 32789
imp 32790 89
spec 32731 0 6212
spec 545 127 6212
mp 26780 6212 32793
* 283 208
+ 32795 0
= 32796 183
spec 32786 208 6212
* 260 6
+ 32799 0
= 32800 1
+ 379 283
+ 268 260
= 32803 1
+ 64 1
+ 64 183
= 32805 32806
= 1 260
subst 31289 6 283 6212 31979
refl 283
law 32810
subst 32808 283 6 32809 32811
+ 58 6
refl 32813
law 32814
subst 32807 6 283 32812 32815
subst 32804 32761 183 32775 32816
mulS 283 1
law 32818
add0 32795
law 32820
subst 32801 32795 32802 32819 32821
subst 32801 32802 183 32817 32822
mp 32797 32798 32823
intro 32824
mp 32788 32794 32825
intro 32826
mp 32791 32792 32827
intro 32828
mp 32733 6212 32829
intro 32830
mp 32735 32783 32831
intro 32832
dne 32833
mp 32733 6212 32834
intro 32835
gen 32836
mp 549 32722 32837
intro 32838
dne 32839
intro 32840
mp 391 6212 6212
intro 32842
intro 32843
mp 552 6212 32844
intro 32845
dne 32846
mp 391 32841 32847
mp 32716 6212 32848
intro 32849
gen 32850
mp 555 6212 32851
intro 32852
dne 32853
intro 32854
gen 32855
mp 32666 32705 32856
gen 32857
mp 558 32654 32858
intro 32859
gen 19761
mp 546 32860 32861
intro 32862
= 261 23777
imp 32864 89
all 32865
imp 32866 89
+ 24554 142
= 127 32868
imp 32869 89
all 32870
imp 32871 89
imp 32872 89
imp 32867 32873
imp 32874 89
imp 24562 3387
imp 32875 32876
= 184 23848
imp 32878 89
all 32879
imp 32880 89
+ 24518 17
= 142 32882
imp 32883 89
all 32884
imp 32885 89
imp 32886 89
imp 32881 32887
imp 32888 89
= 7 23848
imp 32890 89
all 32891
imp 32892 89
+ 24518 5
= 142 32894
imp 32895 89
all 32896
imp 32897 89
imp 32898 89
imp 32893 32899
imp 32900 89
imp 32901 119
imp 32889 32902
all 32903
= 490 442
imp 32905 89
all 32906
imp 32907 89
imp 32908 89
imp 440 32909
imp 32910 89
= 490 454
imp 32912 89
all 32913
imp 32914 89
imp 32915 89
imp 453 32916
imp 32917 89
imp 32918 119
imp 32911 32919
all 32920
all 32921
all 32922
spec 467 5 6212
spec 32923 1 32924
spec 465 0 32925
spec 32904 17 32926
spec 32877 51 32927
mp 525 32928 6212
mp 485 32929 6212
intro 32930
mp 525 6212 6212
intro 32932
intro 32933
mp 527 6212 32934
intro 32935
dne 32936
mp 525 32931 32937
intro 32938
mp 513 6212 6212
intro 32940
intro 32941
mp 527 6212 32942
intro 32943
dne 32944
mp 513 32939 32945
intro 32946
mp 528 6212 6212
intro 32948
intro 32949
mp 530 6212 32950
intro 32951
dne 32952
mp 528 32947 32953
intro 32954
mp 530 6212 25175
intro 32956
dne 32957
mp 485 32955 32958
intro 32959
mp 531 32960 6212
mp 10597 6212 32961
intro 32962
gen 32963
mp 533 6212 32964
intro 32965
dne 32966
mp 10593 6212 32967
intro 32968
gen 32969
mp 536 6212 32970
intro 32971
dne 32972
intro 32973
gen 32974
gen 32975
mp 541 32863 32976
intro 32977
+ 936 17
= 32979 262
imp 32980 89
all 32981
imp 32982 89
imp 32983 89
imp 440 32984
imp 32985 89
+ 26833 127
= 32987 490
imp 32988 89
all 32989
imp 32990 89
imp 32991 89
imp 26656 32992
imp 32993 89
= 7 26031
imp 32995 89
all 32996
imp 32997 89
+ 26833 5
= 32999 490
imp 33000 89
all 33001
imp 33002 89
imp 33003 89
imp 32998 33004
imp 33005 89
imp 33006 306
imp 32994 33007
+ 26845 17
= 33009 575
imp 33010 89
all 33011
imp 33012 89
imp 33013 89
imp 26062 33014
imp 33015 89
= 7 26058
imp 33017 89
all 33018
imp 33019 89
+ 26845 5
= 33021 575
imp 33022 89
all 33023
imp 33024 89
imp 33025 89
imp 33020 33026
imp 33027 89
imp 33028 119
imp 33016 33029
all 33030
= 380 627
imp 33032 89
all 33033
imp 33034 89
imp 33035 89
imp 378 33036
imp 33037 89
= 392 627
imp 33039 89
all 33040
imp 33041 89
imp 33042 89
imp 391 33043
imp 33044 89
imp 33045 119
imp 33038 33046
all 33047
all 33048
spec 404 142 6212
spec 33049 406 33050
spec 33031 5 33051
spec 33008 1 33052
+ 26036 5
= 490 33054
imp 33055 89
all 33056
imp 33057 89
imp 33058 89
imp 32998 33059
imp 33060 89
imp 33061 33006
+ 26867 5
= 33063 575
imp 33064 89
all 33065
imp 33066 89
imp 33067 89
imp 979 33068
imp 33069 89
imp 988 33070
all 33071
= 627 413
imp 33073 89
all 33074
imp 33075 89
imp 33076 89
imp 411 33077
imp 33078 89
= 422 627
imp 33080 89
all 33081
imp 33082 89
imp 33083 89
imp 411 33084
imp 33085 89
imp 33079 33086
all 33087
all 33088
spec 433 142 6212
spec 33089 127 33090
spec 33072 17 33091
spec 33062 5 33092
mp 449 33093 6212
mp 32986 33053 33094
spec 33062 1 33092
mp 461 33096 6212
mp 32565 33095 33097
intro 33098
intro 33099
gen 33100
gen 33101
gen 33102
gen 33103
gen 33104
mp 468 32978 33105
intro 33106
mp 419 6212 32615
intro 33108
dne 33109
mp 411 6212 33110
spec 32981 1 6212
= 32627 1
subst 33113 413 142 26599 32634
mp 423 33112 33114
intro 33115
mp 32983 6212 33116
intro 33117
gen 33118
mp 416 26590 33119
intro 33120
dne 33121
mp 426 33111 33122
intro 33123
intro 33124
gen 33125
gen 33126
gen 33127
gen 33128
mp 434 33107 33129
intro 33130
imp 273 89
all 33132
= 269 32767
= 18408 18809
= 142 127
imp 33135 33136
= 18526 13
imp 33138 17808
all 33139
spec 46 127 6212
spec 33140 17 33141
spec 33137 268 33142
+ 30271 142
= 33144 1
+ 29828 127
+ 30271 127
= 33146 33147
= 284 263
imp 33149 89
all 33150
imp 33151 89
= 261 570
imp 33153 89
all 33154
imp 33155 89
+ 647 127
= 33157 490
+ 29828 142
= 33159 490
imp 33160 219
imp 33158 33161
imp 33156 33162
= 4136 1516
imp 33164 89
all 33165
imp 33166 89
+ 1329 142
= 33168 575
* 570 1
+ 33170 262
= 33171 575
imp 33172 219
imp 33169 33173
imp 33167 33174
all 33175
= 3102 2874
imp 33177 89
all 33178
imp 33179 89
+ 1517 262
= 33181 627
* 1516 1
+ 33183 17
= 33184 627
imp 33185 219
imp 33182 33186
imp 33180 33187
all 33188
all 33189
= 261 3193
imp 33191 89
all 33192
imp 33193 89
+ 2875 127
= 33195 1089
* 2874 1
+ 33197 17
= 33198 1089
imp 33199 219
imp 33196 33200
imp 33194 33201
all 33202
all 33203
all 33204
= 269 1426
= 272 1426
imp 33207 219
imp 33206 33208
imp 267 33209
all 33210
all 33211
all 33212
all 33213
spec 281 262 6212
spec 33214 142 33215
spec 33205 17 33216
spec 33190 127 33217
spec 33176 1 33218
spec 33163 5 33219
mp 33152 33220 6212
mp 273 33221 6212
mp 270 33222 6212
mp 123 11565 33223
= 4136 570
imp 33225 89
all 33226
imp 33227 89
= 33144 490
= 33146 490
imp 33230 811
imp 33229 33231
imp 33228 33232
= 3102 1516
imp 33234 89
all 33235
imp 33236 89
+ 1329 262
= 33238 575
+ 33170 142
= 33240 575
imp 33241 219
imp 33239 33242
imp 33237 33243
all 33244
= 2873 2874
imp 33246 89
all 33247
imp 33248 89
+ 1517 490
= 33250 627
imp 33251 33186
imp 33249 33252
all 33253
all 33254
spec 33205 127 33216
spec 33255 17 33256
spec 33245 5 33257
spec 33233 1 33258
mp 267 33259 6212
mp 270 33260 6212
mp 273 33261 6212
mp 219 33224 33262
subst 1232 5 1 33263 10588
subst 3183 1 5 33264 7785
refl 32767
law 33266
subst 33148 5 1 33265 33267
= 1 33157
refl 272
law 33270
subst 33269 272 262 6212 33271
subst 4715 272 32767 33268 33272
subst 33145 262 32767 33273 6212
mp 33134 33143 33274
mp 23084 6212 33275
intro 33276
gen 33277
mp 33133 6212 33278
intro 33279
dne 33280
mp 37 6212 33281
intro 33282
gen 33283
mp 383 6212 33284
intro 33285
dne 33286
intro 33287
mp 396 6212 6212
intro 33289
intro 33290
mp 398 6212 33291
intro 33292
dne 33293
mp 396 33288 33294
intro 33295
mp 398 6212 32844
intro 33297
dne 33298
mp 391 33296 33299
intro 33300
mp 399 33301 6212
intro 33302
mp 384 6212 6212
intro 33304
intro 33305
mp 386 6212 33306
intro 33307
dne 33308
mp 384 33303 33309
intro 33310
intro 23315
intro 33312
mp 386 6212 33313
intro 33314
dne 33315
mp 378 33311 33316
intro 33317
mp 387 33318 6212
intro 33319
intro 33320
gen 33321
gen 33322
gen 33323
gen 33324
mp 405 33131 33325
intro 33326
mp 320 6212 19771
spec 335 1 6212
mp 369 33329 6212
intro 33330
intro 33331
mp 338 33328 33332
intro 33333
intro 33334
gen 33335
gen 33336
gen 33337
gen 33338
mp 374 33327 33339
intro 33340
mp 324 17751 17193
mp 17558 6212 6212
intro 33343
intro 33344
mp 17560 6212 33345
intro 33346
dne 33347
= 0 127
imp 33349 89
= 2 142
imp 33351 89
all 33352
imp 33353 89
spec 11672 127 11673
spec 112 127 6212
mp 33354 33355 33356
subst 206 0 127 6212 11678
mp 1244 6212 33358
intro 33359
mp 33350 33357 33360
mp 849 33348 33361
imp 23084 202
= 31630 490
imp 33364 89
imp 2909 33365
imp 33366 89
imp 33136 307
imp 33368 89
imp 33367 33369
imp 17785 33370
spec 17814 17 17872
spec 33371 1 33372
mp 17776 33373 6212
mp 17554 33374 6212
mp 23084 6212 6212
intro 33376
intro 33377
mp 33363 33375 33378
intro 33379
dne 33380
intro 33381
mp 17551 6212 6212
intro 33383
intro 33384
mp 17553 6212 33385
intro 33386
dne 33387
mp 17551 33382 33388
intro 33389
mp 298 6212 6212
intro 33391
intro 33392
mp 17553 6212 33393
intro 33394
dne 33395
mp 298 33390 33396
intro 33397
mp 17554 33398 6212
mp 23084 6212 33399
intro 33400
gen 33401
mp 17556 33362 33402
intro 33403
dne 33404
intro 33405
mp 331 33406 17930
intro 33407
mp 328 33408 17938
intro 33409
mp 334 33410 6212
mp 37 6212 33411
intro 33412
gen 33413
mp 336 33342 33414
intro 33415
dne 33416
mp 119 6212 33417
intro 33418
mp 342 6212 6212
intro 33420
intro 33421
mp 353 6212 33422
intro 33423
dne 33424
mp 318 33425 6212
subst 3183 1 0 33426 7785
mp 340 6212 20458
intro 33428
dne 33429
mp 318 33430 6212
subst 306 0 1 33427 33431
mp 119 6212 33432
intro 33433
mp 1201 33419 33434
intro 33435
dne 33436
intro 33437
intro 33438
gen 33439
gen 33440
gen 33441
gen 33442
mp 360 33341 33443
intro 33444
= 262 208
imp 33446 89
all 33447
spec 251 142 6212
imp 25971 250
imp 26780 33450
spec 7981 183 7982
spec 33451 142 33452
spec 19758 17 19759
mp 17186 33454 17188
mp 26776 33453 33455
intro 17885
intro 33457
mp 293 6212 33458
intro 33459
dne 33460
mp 288 33456 33461
mp 2905 33449 33462
= 142 17
imp 305 89
imp 33464 33465
imp 33466 89
= 261 6
imp 33468 89
all 33469
imp 33470 89
* 208 142
+ 33472 127
= 33473 490
imp 33474 89
imp 33471 33475
imp 33476 89
* 208 17
+ 33478 5
= 33479 490
imp 33480 89
imp 188 33481
imp 33482 89
imp 25628 4484
imp 25495 33484
spec 229 142 6212
spec 33485 17 33486
+ 28768 17
= 33488 575
+ 58 142
= 33490 575
imp 33491 853
imp 33489 33492
imp 31991 33493
= 261 283
imp 33495 89
all 33496
imp 33497 89
+ 29910 127
= 33499 627
+ 23272 262
= 33501 627
imp 33502 219
imp 33500 33503
imp 33498 33504
all 33505
= 4136 260
imp 33507 89
all 33508
imp 33509 89
+ 10744 142
= 33511 1089
= 380 1089
imp 33513 219
imp 33512 33514
imp 33510 33515
all 33516
all 33517
= 269 1799
= 272 1799
imp 33520 219
imp 33519 33521
imp 267 33522
all 33523
all 33524
all 33525
all 33526
spec 281 490 6212
spec 33527 1 33528
spec 33213 5 33529
spec 33518 127 33530
spec 33506 17 33531
spec 33494 142 33532
mp 188 33533 6212
mp 33480 33534 6212
mp 33474 33535 6212
mp 20010 33487 33536
= 4136 183
imp 33538 89
all 33539
imp 33540 89
+ 26617 142
= 33542 575
+ 58 17
= 33544 575
imp 33545 25628
imp 33543 33546
imp 33541 33547
= 3102 283
imp 33549 89
all 33550
imp 33551 89
+ 29910 262
= 33553 627
+ 23272 127
= 33555 627
imp 33556 219
imp 33554 33557
imp 33552 33558
all 33559
= 2873 260
imp 33561 89
all 33562
imp 33563 89
+ 10744 490
= 33565 1089
imp 33566 33514
imp 33564 33567
all 33568
all 33569
spec 33213 127 33529
spec 33570 5 33571
spec 33560 142 33572
spec 33548 17 33573
mp 33471 33574 6212
mp 33474 33575 6212
mp 33480 33576 6212
mp 20183 33537 33577
mp 33464 6212 33578
+ 33472 5
= 33473 33580
= 18408 42
imp 33582 33464
spec 33140 5 33141
spec 33583 33472 33584
= 33542 1
= 33488 33544
subst 11234 142 17 33578 26598
refl 33479
law 33589
subst 33587 17 142 33588 33590
= 1 33488
subst 33592 33479 490 6212 33590
subst 8172 33479 33580 33591 33593
subst 33586 490 33580 33594 6212
mp 33581 33585 33595
mp 305 33579 33596
intro 33597
intro 33598
mp 33480 6212 6212
intro 33600
intro 33601
mp 33482 6212 33602
intro 33603
dne 33604
mp 33480 33599 33605
intro 33606
mp 188 6212 6212
intro 33608
intro 33609
mp 33482 6212 33610
intro 33611
dne 33612
mp 188 33607 33613
intro 33614
+ 674 17
= 33616 575
imp 33617 89
imp 17168 33618
imp 33619 89
subst 33620 262 208 6212 6212
mp 33483 33615 33621
intro 33622
mp 33474 6212 6212
intro 33624
intro 33625
mp 33476 6212 33626
intro 33627
dne 33628
mp 33474 33623 33629
intro 33630
mp 33471 6212 6212
intro 33632
intro 33633
mp 33476 6212 33634
intro 33635
dne 33636
mp 33471 33631 33637
intro 33638
= 4136 5
imp 33640 89
all 33641
imp 33642 89
+ 11916 142
= 33644 575
imp 33645 89
imp 33643 33646
imp 33647 89
subst 33648 262 208 6212 6212
mp 33477 33639 33649
mp 33467 6212 33650
intro 33651
gen 33652
mp 33448 33463 33653
intro 33654
dne 33655
intro 33656
intro 33657
gen 33658
gen 33659
gen 33660
gen 33661
gen 33662
gen 33663
mp 317 33445 33664
intro 33665
s 33144
+ 33667 1
= 33668 33144
imp 33669 89
all 33670
imp 33671 89
spec 196 269 6212
+ 33157 1
= 33674 33144
imp 33675 89
all 33676
imp 33677 89
= 33668 33157
imp 33679 89
all 33680
imp 33681 89
+ 32443 262
s 33683
+ 33684 1
+ 31713 142
= 33685 33686
imp 33687 89
all 33688
imp 33689 89
+ 33686 1
= 33691 5
imp 33692 89
all 33693
imp 33694 89
= 33685 5
imp 33696 89
all 33697
imp 33698 89
imp 33695 33699
imp 33690 33700
* 1516 142
+ 33702 490
s 33703
+ 33704 1
= 33705 17
imp 33706 89
all 33707
imp 33708 89
= 33705 5
imp 33710 89
all 33711
imp 33712 89
imp 123 33713
imp 33709 33714
all 33715
s 269
spec 140 33717 6212
spec 33716 272 33718
spec 33701 269 33719
+ 30271 263
+ 33721 1
= 33722 33157
imp 33723 89
all 33724
imp 33725 89
= 33668 33721
imp 33727 89
all 33728
imp 33729 89
+ 32443 570
= 33685 33731
imp 33732 89
all 33733
imp 33734 89
+ 33731 1
= 33736 5
imp 33737 89
all 33738
imp 33739 89
imp 33740 33699
imp 33735 33741
spec 33716 32803 33718
spec 33742 272 33743
+ 30271 260
+ 33745 1
= 33746 33721
imp 33747 89
all 33748
imp 33749 89
= 33668 33745
imp 33751 89
all 33752
imp 33753 89
+ 32443 263
= 33685 33755
imp 33756 89
all 33757
imp 33758 89
+ 33755 1
= 33760 5
imp 33761 89
all 33762
imp 33763 89
imp 33764 33699
imp 33759 33765
+ 268 283
spec 33716 33767 33718
spec 33766 32803 33768
= 33717 33767
= 33667 1
imp 33771 33699
spec 125 33717 6212
spec 33772 33767 33773
= 1 33745
addS 268 127
law 33776
refl 33767
law 33778
subst 33775 33767 33717 33777 33779
mp 33770 33774 33780
mp 33754 33769 33781
+ 30271 1
= 33783 30271
imp 33784 89
all 33785
imp 33786 89
+ 32443 1
= 33788 32443
imp 33789 89
all 33790
imp 33791 89
+ 32443 5
= 33760 33793
imp 33794 89
all 33795
imp 33796 89
imp 33643 33797
imp 33792 33798
+ 33702 1
= 33800 33702
imp 33801 89
all 33802
imp 33803 89
+ 33702 17
+ 33805 1
+ 33702 5
= 33806 33807
imp 33808 89
all 33809
imp 33810 89
imp 123 33811
imp 33804 33812
all 33813
+ 25037 1
= 33815 127
imp 33816 89
all 33817
imp 33818 89
+ 25037 17
+ 33820 1
= 33821 150
imp 33822 89
all 33823
imp 33824 89
imp 123 33825
imp 33819 33826
all 33827
all 33828
spec 159 268 6212
spec 33829 268 33830
spec 33814 283 33831
spec 33799 260 33832
spec 107 268 6212
mp 33787 33833 33834
mp 267 33835 6212
mp 33750 33782 33836
mp 33730 33744 33837
+ 647 1
= 33839 33157
imp 33840 89
all 33841
imp 33842 89
= 33722 647
imp 33844 89
all 33845
imp 33846 89
= 33736 31713
imp 33848 89
all 33849
imp 33850 89
= 31714 5
imp 33852 89
all 33853
imp 33854 89
imp 33855 33740
imp 33851 33856
+ 33702 1516
+ 33858 1
= 33859 17
imp 33860 89
all 33861
imp 33862 89
= 33859 5
imp 33864 89
all 33865
imp 33866 89
imp 123 33867
imp 33863 33868
all 33869
spec 140 32803 6212
spec 33870 271 33871
spec 33857 272 33872
* 263 183
+ 33874 1
= 33875 647
imp 33876 89
all 33877
imp 33878 89
= 33722 33874
imp 33880 89
all 33881
imp 33882 89
* 570 283
= 33736 33884
imp 33885 89
all 33886
imp 33887 89
+ 33884 1
= 33889 5
imp 33890 89
all 33891
imp 33892 89
imp 33893 33740
imp 33888 33894
spec 33870 32799 33871
spec 33895 271 33896
= 32803 32799
= 33721 1
imp 33899 33740
spec 125 32803 6212
spec 33900 32799 33901
= 1 33874
mulS 260 5
law 33904
refl 32799
law 33906
subst 33903 32799 32803 33905 33907
mp 33898 33902 33908
mp 33883 33897 33909
= 33889 1329
imp 33911 89
all 33912
imp 33913 89
imp 17168 33914
imp 32442 33915
= 2873 1516
imp 33917 89
all 33918
imp 33919 89
= 31723 1517
imp 33921 89
all 33922
imp 33923 89
imp 123 33924
imp 33920 33925
all 33926
= 4027 127
imp 33928 89
all 33929
imp 33930 89
* 2874 17
+ 33932 1
= 33933 163
imp 33934 89
all 33935
imp 33936 89
imp 123 33937
imp 33931 33938
all 33939
all 33940
spec 172 260 6212
spec 33941 260 33942
spec 33927 6 33943
spec 33916 1 33944
mp 32438 33945 32476
mp 201 33946 6212
mp 33879 33910 33947
mp 33847 33873 33948
= 272 272
spec 33841 17 6212
mp 33950 33951 33271
intro 33952
mp 33843 33949 33953
mp 33726 33838 33954
mp 33682 33720 33955
= 272 269
= 33157 1
imp 33958 33695
spec 125 272 6212
spec 33959 269 33960
= 1 33144
refl 269
law 33963
subst 33962 269 262 6212 33964
subst 33958 262 269 33965 6212
mp 33957 33961 33966
mp 33678 33956 33967
mp 33672 33673 33968
intro 33969
imp 219 89
spec 258 1 6212
spec 257 5 33972
mp 33971 33973 6212
mp 201 33970 33974
intro 33975
dne 33976
intro 33977
intro 33978
intro 33979
gen 33980
gen 33981
gen 33982
gen 33983
gen 33984
gen 33985
mp 282 33666 33986
intro 33987
imp 3183 89
spec 224 5 28979
mp 219 33990 19521
spec 31408 1 31409
subst 3183 1 5 6212 7785
mp 119 33992 33993
mp 123 6212 33994
intro 33995
mp 33989 33991 33996
intro 33997
gen 33998
gen 33999
mp 259 33988 34000
intro 34001
spec 213 1 6212
mp 207 34003 19733
intro 34004
gen 34005
mp 252 34002 34006
intro 34007
imp 132 89
= 236 235
= 235 10599
imp 34011 17217
imp 29652 34012
imp 1729 10601
all 34014
spec 241 5 6212
spec 34015 17 34016
spec 34013 1 34017
imp 31250 853
spec 221 17 6212
spec 34019 5 34020
mp 34009 34021 6212
mp 864 34018 34022
* 127 6
= 1 34024
refl 235
law 34026
subst 34025 235 236 6212 34027
mp 34010 34023 34028
subst 1232 5 17 34029 10588
mp 37 6212 34030
intro 34031
= 10599 235
imp 34033 23084
imp 147 34034
* 142 208
= 34036 236
imp 34037 8127
imp 11653 34038
all 34039
spec 241 17 6212
spec 34040 5 34041
spec 34035 1 34042
mp 132 34043 6212
mp 237 34044 6212
mp 37 6212 34045
intro 34046
mp 34009 34032 34047
intro 34048
dne 34049
intro 34050
gen 34051
gen 34052
gen 34053
mp 245 34008 34054
intro 34055
= 30861 0
= 142 143
= 1 27423
refl 17528
law 34060
subst 34059 17528 127 17530 34061
subst 34058 0 1 11505 34062
subst 4172 128 17 6212 34063
intro 34064
= 32805 0
= 27876 0
imp 34067 206
spec 233 64 6212
spec 34068 1 34069
+ 11081 5
= 34071 1
= 1 31259
mulS 1 5
law 34074
refl 30861
law 34076
subst 34073 30861 32805 34075 34077
subst 34072 30861 0 6212 34078
mp 34066 34070 34079
mp 206 34065 34080
intro 34081
+ 34024 30861
+ 34024 0
= 34083 34084
+ 1 31259
= 34086 8013
= 31259 0
imp 34087 34088
+ 1 31264
= 34090 13
= 31264 5
imp 34091 34092
all 34093
spec 46 30861 6212
spec 34094 0 34095
spec 34089 34024 34096
* 142 183
+ 34098 31259
= 34099 1
* 128 6
* 19153 183
= 34102 1
* 17 6
* 127 183
= 34105 1
+ 34098 0
= 1 34107
add0 34024
law 34109
refl 34084
law 34111
subst 34108 34084 34024 34110 34112
= 1 34098
refl 34024
law 34115
subst 34114 34024 34104 6212 34116
subst 34106 34024 34084 34113 34117
* 1 183
= 34102 34119
refl 34101
law 34121
subst 34120 128 17 6212 34122
subst 34103 34104 34084 34118 34123
+ 15990 127
+ 64 34125
+ 1 34126
= 1 34102
* 18809 27409
+ 5 142
* 34130 22001
= 34131 1
+ 1 64
+ 34133 34125
+ 29923 1
+ 5 27876
= 34135 34136
spec 22 64 27200
spec 34137 34125 34138
* 1 27409
* 127 27409
+ 34140 34141
* 5 22001
* 142 22001
+ 34143 34144
= 34145 1
+ 34133 34141
+ 29923 34144
= 34148 34135
= 34144 1
+ 127 15990
spec 18409 15990 18410
+ 28038 163
+ 16572 161
= 34154 1
+ 127 163
+ 142 161
= 34157 143
refl 34156
law 34159
subst 34158 163 15990 21213 34160
= 34154 30208
spec 53 127 6212
refl 34153
law 34164
subst 34162 28038 127 34163 34165
subst 34155 34156 34151 34161 34166
* 142 246
+ 16572 1202
= 34168 34169
spec 29993 51 29994
spec 34170 5 34171
subst 34150 34153 34151 34167 34172
subst 34150 34151 34125 34152 34173
refl 34147
law 34175
subst 34149 34141 34125 34174 34176
+ 1 34144
= 34145 34178
= 34143 1
+ 52 64
+ 27250 11081
+ 1 11081
= 34182 34183
refl 34181
law 34185
subst 34184 52 1 11518 34186
spec 27316 5 27317
subst 34180 34181 34133 34187 34188
refl 34142
law 34190
subst 34179 34140 34133 34189 34191
subst 34146 34147 34134 34177 34192
* 34130 1
+ 59 1202
= 34194 34195
spec 79 127 27327
spec 34196 27409 34197
subst 34132 34142 34134 34193 34198
subst 34132 34134 34127 34139 34199
* 18809 6
* 34130 183
= 34202 34194
refl 34201
law 34204
subst 34203 6 27409 29691 34205
spec 18409 1 18410
subst 34120 128 18809 34207 34122
subst 34103 34201 34129 34206 34208
subst 34103 34129 34127 34200 34209
subst 34128 34101 34127 34210 34122
+ 34125 34133
+ 2198 142
+ 34213 29923
= 34214 1
+ 64 127
+ 1 34216
+ 15990 34217
+ 11081 142
+ 5 34219
+ 2198 34220
= 34221 1
+ 15990 34216
+ 1 34223
+ 2198 34219
+ 5 34225
= 34226 8
+ 2198 27876
+ 11081 29132
= 34228 34229
spec 30100 64 30101
spec 34230 127 34231
refl 34224
law 34233
subst 34227 34223 34126 34232 34234
spec 30100 1 30101
spec 29134 34216 34236
subst 34222 34224 34127 34235 34237
+ 127 34133
+ 15990 34239
+ 142 29923
+ 2198 34241
= 34242 29132
= 34241 1
+ 127 64
+ 1 34245
+ 142 11081
+ 5 34247
= 34248 8
spec 18409 64 18410
refl 34246
law 34251
subst 34249 34245 34216 34250 34252
spec 22055 64 27656
subst 34244 34246 34217 34253 34254
refl 34240
law 34256
subst 34243 34239 34217 34255 34257
+ 34213 1
+ 2198 143
= 34259 34260
+ 1124 5
+ 34262 1
= 34263 30096
all 34264
spec 23 15990 6212
spec 34265 127 34266
spec 34261 34133 34267
subst 34215 34240 34218 34258 34268
subst 34215 34218 34127 34238 34269
+ 34125 30861
+ 34213 31259
= 34272 34259
= 31259 1
= 31259 59
subst 34275 6 27409 29691 34077
subst 34274 34140 34133 34189 34276
refl 34271
law 34278
subst 34273 30861 34133 34277 34279
= 34099 34086
= 34098 1
= 34098 1202
subst 34283 6 27409 29691 34116
subst 34282 34141 34125 34174 34284
refl 34083
law 34286
subst 34281 34024 34125 34285 34287
subst 34100 34271 34212 34280 34288
subst 34100 34212 34127 34270 34289
subst 34100 34127 34101 34211 34290
subst 34100 34101 34084 34124 34291
mp 34085 34097 34292
mp 34057 34082 34293
mp 23084 6212 34294
intro 34295
gen 34296
mp 131 6212 34297
intro 34298
dne 34299
intro 34300
intro 34301
gen 34302
gen 34303
gen 34304
mp 242 34056 34305
intro 34306
+ 5 208
= 34308 0
= 208 0
imp 34309 34310
imp 232 34311
all 34312
= 8013 0
imp 34314 1762
ind 232
mp 34315 34316 23244
= 9 0
nz 8
law 34319
s 18
= 34321 1
+ 17 6
= 1 34323
addS 5 1
law 34325
refl 34308
law 34327
subst 34324 34308 9 34326 34328
subst 34322 34308 0 6212 34329
mp 34318 34320 34330
intro 34331
dne 34332
intro 34333
intro 34334
gen 34335
mp 34313 34317 34336
gen 34337
mp 234 34307 34338
intro 34339
spec 25974 1 25975
spec 17170 5 34341
spec 24866 1 24867
mp 123 34343 6212
mp 202 34344 6212
mp 201 34342 34345
mp 219 34346 6212
mp 25956 25957 34347
intro 34348
dne 34349
intro 34350
intro 34351
gen 34352
gen 34353
mp 230 34340 34354
intro 34355
mp 207 34003 6212
spec 772 1 6212
+ 260 5
= 34359 1
= 1 148
refl 150
law 34362
subst 34361 150 17 6212 34363
subst 1312 17 150 34364 10884
= 34359 143
+ 51 18809
+ 127 208
+ 142 6
= 1 34369
= 34369 1
+ 142 27409
= 34372 1
+ 51 19153
= 34374 246
refl 22051
law 34376
subst 34375 128 18809 34207 34377
+ 142 246
+ 51 143
= 34379 34380
spec 27648 51 27649
spec 34381 1 34382
subst 34373 22051 34367 34378 34383
= 34369 143
refl 34368
law 34386
subst 34385 208 246 23826 34387
subst 34371 22050 34367 34384 34388
subst 34370 34368 34367 34389 34387
+ 22003 1
+ 22048 5
= 34392 1
+ 22048 1
= 34394 34380
spec 29147 127 29148
spec 34395 1 34396
subst 34393 22051 34367 34378 34397
= 34359 13
refl 284
law 34400
subst 34399 283 22003 28198 34401
subst 34360 34391 34367 34398 34402
subst 34360 34367 34368 34390 34403
subst 34366 208 5 23267 34404
subst 34360 150 17 34365 34405
mp 17161 34358 34406
intro 34407
mp 774 6212 34408
intro 34409
gen 34410
mp 211 34357 34411
intro 34412
dne 34413
mp 17164 6212 34414
intro 34415
= 127 128
subst 34417 0 1 11505 21777
subst 3387 25 5 6212 34418
mp 37 6212 34419
intro 34420
dne 34421
mp 17164 6212 34422
intro 34423
mp 207 34416 34424
intro 34425
dne 34426
mp 17164 6212 34427
intro 34428
gen 34429
mp 122 6212 34430
intro 34431
dne 34432
intro 34433
intro 34434
gen 34435
gen 34436
mp 226 34356 34437
intro 34438
imp 201 89
= 8 183
imp 34441 89
all 34442
imp 34443 89
imp 34440 34444
all 34445
imp 221 34446
all 34447
imp 112 89
imp 34449 1915
all 34450
ind 221
mp 112 6212 11675
intro 34453
dne 34454
intro 34455
gen 34456
mp 34451 34452 34457
spec 190 1 6212
spec 189 17 34459
spec 34019 1 6212
imp 1021 33471
spec 190 17 6212
spec 34462 1 34463
mp 136 34464 6212
subst 25971 208 5 23267 34465
mp 17164 6212 34466
intro 34467
mp 819 34461 34468
mp 811 34460 34469
subst 31246 208 5 23267 34470
mp 17068 6212 34471
intro 34472
gen 34473
mp 211 34357 34474
intro 34475
dne 34476
mp 34444 6212 34477
intro 34478
spec 112 6 6212
subst 31179 0 1 11505 34480
mp 34444 6212 34481
intro 34482
mp 207 34479 34483
intro 34484
dne 34485
intro 34486
gen 34487
intro 34488
gen 34489
mp 34448 34458 34490
mp 222 34439 34491
intro 34492
imp 34310 89
= 6 208
imp 34495 89
all 34496
imp 34497 89
imp 34494 34498
imp 213 34499
all 34500
= 0 208
imp 34502 89
all 34503
imp 34504 89
imp 1771 34505
ind 213
dne 20490
intro 34508
mp 34506 34507 34509
= 208 208
spec 34496 1 6212
refl 208
law 34513
mp 34511 34512 34514
intro 34515
intro 34516
intro 34517
gen 34518
mp 34501 34510 34519
mp 214 34493 34520
intro 34521
mp 201 34342 6212
spec 125 1 6212
spec 124 5 34524
subst 1232 5 1 6212 10588
mp 3183 34525 34526
mp 219 34523 34527
mp 25956 25957 34528
intro 34529
intro 34530
gen 34531
gen 34532
mp 205 34522 34533
intro 34534
nz 1
law 34536
= 34308 18326
+ 1 6
= 34539 8013
= 6 0
imp 34540 34541
+ 1 183
= 34543 13
= 183 5
imp 34544 34545
all 34546
spec 46 208 6212
spec 34547 0 34548
spec 34542 5 34549
= 34323 1
= 1 21771
refl 18326
law 34553
subst 34552 18326 5 18328 34554
subst 29662 5 18326 34555 6212
+ 17 27409
= 34557 1
+ 17 246
= 34559 29671
spec 27492 51 27493
spec 34560 1 34561
subst 34558 28648 29659 29669 34562
= 34323 25
subst 34564 208 246 23826 34328
subst 34551 28647 29659 34563 34565
subst 34551 29659 7 29696 34566
subst 34551 7 18326 34556 34567
mp 34538 34550 34568
mp 34310 34537 34569
mp 89 6212 34570
intro 34571
gen 34572
mp 194 6212 34573
intro 34574
dne 34575
intro 34576
gen 34577
mp 197 34535 34578
intro 34579
spec 31989 1 6212
+ 283 5
= 34582 208
= 1 150
refl 25
law 34585
subst 34584 25 5 6212 34586
subst 1232 5 25 34587 10588
= 34582 1
+ 51 42
s 25
s 150
= 1 34592
= 34592 1
+ 42 51
+ 18775 51
= 34596 1
+ 1 22001
spec 28649 17 28651
+ 1 22021
+ 5 22023
= 34601 8
refl 34600
law 34603
subst 34602 22021 22001 22022 34604
+ 18775 1
= 34606 27490
spec 22 17 27200
spec 34607 51 34608
subst 34597 34600 34598 34605 34609
subst 34597 34598 34590 34599 34610
s 42
= 1 34596
+ 42 0
s 34614
+ 18775 0
s 34616
= 34617 208
add0 42
law 34619
refl 34615
law 34621
subst 34618 34614 42 34620 34622
addS 42 0
law 34624
subst 34597 34615 34612 34623 34625
refl 34595
law 34627
subst 34613 34595 34612 34626 34628
= 34592 208
refl 34591
law 34631
subst 34630 25 42 18812 34632
subst 34594 34612 34595 34629 34633
subst 34594 34595 34590 34611 34634
subst 34593 34591 34590 34635 34632
+ 22003 5
= 34637 1
+ 51 150
= 34639 246
refl 29671
law 34641
subst 34640 25 42 18812 34642
= 34391 22051
spec 29147 17 29148
spec 34644 1 34645
subst 34638 29671 34590 34643 34646
= 34582 13
refl 184
law 34649
subst 34648 183 22001 22038 34650
subst 34589 29670 34590 34647 34651
subst 34589 34590 34591 34636 34652
subst 34583 25 5 34588 34653
mp 185 34581 34654
intro 34655
mp 31991 6212 34656
intro 34657
gen 34658
mp 122 6212 34659
intro 34660
dne 34661
intro 34662
gen 34663
gen 34664
mp 191 34580 34665
intro 34666
spec 145 1 6212
+ 128 5
= 34669 18
= 19289 128
= 19153 127
imp 34671 34672
= 25441 8
= 25440 5
imp 34674 34675
all 34676
spec 40 128 6212
spec 34677 17 34678
spec 34673 5 34679
+ 19153 17
= 34681 1
+ 1 18775
+ 148 5
= 1 34684
= 34684 1
+ 19072 5
= 34687 1
+ 5 18809
spec 32 127 27508
+ 17 19153
= 34691 25
refl 27490
law 34693
subst 34692 128 18809 34207 34694
+ 19072 1
+ 17 143
= 34696 34697
spec 27158 127 27159
spec 34698 1 34699
subst 34688 27490 34689 34695 34700
subst 34688 34689 34683 34690 34701
= 34684 13
refl 174
law 34704
subst 34703 150 18775 19097 34705
subst 34686 34606 34683 34702 34706
subst 34685 174 34683 34707 34705
+ 18809 5
+ 34130 17
= 34710 1
+ 1 150
+ 5 148
= 34713 8
refl 34712
law 34715
subst 34714 150 18775 19097 34716
+ 34130 1
= 34718 22054
spec 22 127 27200
spec 34719 5 34720
subst 34711 34712 34683 34717 34721
= 34681 42
refl 34669
law 34724
subst 34723 128 18809 34207 34725
subst 34682 34709 34683 34722 34726
subst 34682 34683 174 34708 34727
subst 34682 174 18 6212 34728
mp 34670 34680 34729
mp 129 34668 34730
intro 34731
mp 147 6212 34732
intro 34733
gen 34734
mp 177 6212 34735
intro 34736
dne 34737
intro 34738
gen 34739
gen 34740
gen 34741
mp 182 34667 34742
intro 34743
= 31630 161
imp 34745 89
all 34746
imp 34747 89
= 7065 1627
imp 34749 89
all 34750
imp 34751 89
+ 15990 1202
+ 1627 34753
= 34754 161
spec 34750 34753 6212
+ 2198 64
+ 7064 34757
= 34758 674
= 1 15297
refl 941
law 34761
subst 34760 941 142 6212 34762
subst 11234 142 941 34763 26598
* 15297 5
+ 2198 34765
+ 7064 34766
* 15297 1
= 34767 34768
= 1 19153
refl 128
law 34771
subst 34770 128 17 6212 34772
subst 1312 17 128 34773 10884
= 34767 1
+ 15990 1124
+ 11916 34776
+ 64 34777
* 941 128
* 15297 19153
= 1 34780
= 34780 1
+ 5 262
* 34783 18809
+ 17 490
* 34785 34130
= 34786 1
+ 64 15990
+ 11916 1124
+ 34788 34789
+ 11081 2198
+ 491 16697
+ 34791 34792
= 34793 1
+ 15990 34789
+ 64 34795
+ 2198 34792
+ 11081 34797
= 34798 27876
+ 2198 27128
+ 491 29132
= 34800 34801
spec 30100 11916 30101
spec 34802 1124 34803
refl 34796
law 34805
subst 34799 34795 34777 34804 34806
+ 34791 1
= 34808 34229
spec 27985 15990 27986
spec 34809 34789 34810
subst 34794 34796 34778 34807 34811
* 5 18809
* 262 18809
+ 34813 34814
* 17 34130
* 490 34130
+ 34816 34817
= 34818 1
+ 34788 34814
+ 34791 34817
= 34821 34808
= 34817 1
+ 1469 1627
+ 6693 7064
= 34825 1
+ 11916 1627
+ 491 7064
= 34828 27128
spec 13080 127 13081
refl 34827
law 34831
subst 34829 1627 1124 34830 34832
+ 1 7064
= 34825 34834
refl 34824
law 34836
subst 34835 1469 11916 27717 34837
subst 34826 34827 34789 34833 34838
* 490 8
+ 6693 1841
= 34840 34841
spec 19572 1 19573
spec 34842 127 34843
subst 34823 34824 34789 34839 34844
refl 34820
law 34846
subst 34822 34814 34789 34845 34847
+ 1 34817
= 34818 34849
= 34816 1
+ 59 15990
+ 69 2198
= 34853 29945
refl 34852
law 34855
subst 34854 59 64 16028 34856
spec 27266 1 27267
spec 72 127 34858
subst 34851 34852 34788 34857 34859
refl 34815
law 34861
subst 34850 34813 34788 34860 34862
subst 34819 34820 34790 34848 34863
* 34785 1
+ 70 1841
= 34865 34866
* 150 1
+ 788 59
= 34868 34869
all 34870
spec 80 5 6212
spec 34871 262 34872
spec 34867 18809 34873
subst 34787 34815 34790 34864 34874
subst 34787 34790 34778 34812 34875
* 34783 128
* 34785 19153
= 34878 34865
refl 34877
law 34880
subst 34879 128 18809 34207 34881
* 1 19153
= 34780 34883
spec 18880 5 18881
refl 34779
law 34886
subst 34884 941 34783 34885 34887
subst 34782 34877 34784 34882 34888
subst 34782 34784 34778 34876 34889
subst 34781 34779 34778 34890 34887
+ 11916 15990
+ 64 34892
+ 1124 34893
+ 491 2198
+ 11081 34895
+ 16697 34896
= 34897 1
+ 1124 34892
+ 64 34899
+ 16697 34895
+ 11081 34901
= 34902 27876
= 34901 1
+ 1124 15990
+ 11916 34905
+ 16697 2198
+ 491 34907
= 34908 27128
+ 16697 1
+ 1 16697
= 34910 34911
spec 15 1124 6212
spec 34912 15990 34913
refl 34906
law 34915
subst 34909 34905 34776 34914 34916
+ 16697 27128
+ 491 34910
= 34918 34919
+ 16794 8
+ 16794 1
+ 5 34922
= 34921 34923
all 34924
spec 34 1124 6212
spec 34925 11916 34926
spec 34920 15990 34927
subst 34904 34906 34777 34917 34928
refl 34900
law 34930
subst 34903 34899 34777 34929 34931
+ 16697 27876
+ 11081 34910
= 34933 34934
spec 34925 64 34926
spec 34935 34892 34936
subst 34898 34900 34778 34932 34937
* 941 1
+ 15990 34939
+ 1124 34940
+ 16697 34766
= 34942 34910
= 34766 1
+ 64 11916
+ 15990 34945
+ 11081 491
+ 2198 34947
= 34948 1
+ 15990 11916
+ 64 34950
+ 2198 491
+ 11081 34952
= 34953 27876
spec 29946 11916 29947
refl 34951
law 34956
subst 34954 34950 34892 34955 34957
spec 34230 11916 34231
subst 34949 34951 34893 34958 34959
= 34766 29132
= 34765 1
* 34783 1
* 34785 5
= 34964 1
+ 59 1469
+ 69 6693
= 34967 1
+ 64 1469
+ 11081 6693
= 34970 27876
refl 34969
law 34972
subst 34971 1469 11916 27717 34973
= 34967 19541
refl 34966
law 34976
subst 34975 59 64 16028 34977
subst 34968 34969 34945 34974 34978
spec 34867 1 34873
subst 34965 34966 34945 34979 34980
= 34765 64
refl 34939
law 34983
subst 34982 941 34783 34885 34984
subst 34962 34963 34945 34981 34985
refl 34940
law 34987
subst 34961 34939 34945 34986 34988
subst 34944 34946 34893 34960 34989
refl 34941
law 34991
subst 34943 34940 34893 34990 34992
+ 1 34766
= 34767 34994
+ 1627 34940
refl 34996
law 34997
subst 34995 1627 1124 34830 34998
subst 34775 34941 34894 34993 34999
subst 34775 34894 34778 34938 35000
subst 34775 34778 34779 34891 35001
subst 34769 128 17 34774 35002
subst 34759 941 142 34764 35003
mp 34755 34756 35004
intro 35005
mp 34752 6212 35006
intro 35007
gen 35008
mp 131 6212 35009
intro 35010
dne 35011
mp 34748 6212 35012
intro 35013
gen 35014
mp 146 6212 35015
intro 35016
dne 35017
intro 35018
intro 35019
gen 35020
gen 35021
gen 35022
gen 35023
mp 173 34744 35024
intro 35025
+ 21994 1
= 35027 148
imp 35028 89
all 35029
imp 35030 89
+ 1630 1
= 35032 21994
imp 35033 89
all 35034
imp 35035 89
+ 21994 8
= 35037 148
spec 35034 8 6212
+ 1630 18
= 35040 18809
+ 15297 1
= 35040 35042
= 35040 1
+ 5 22045
+ 1 35045
+ 941 128
+ 15297 19153
= 1 35048
= 35048 1
+ 34783 18809
+ 34785 34130
= 35052 1
+ 1 22045
+ 5 35054
spec 32 22045 27508
+ 262 18809
+ 5 35057
+ 490 34130
+ 17 35059
= 35060 25
= 35059 1
+ 1 21994
+ 5 1630
= 35064 8
spec 18880 127 18881
refl 35063
law 35067
subst 35065 21994 22045 35066 35068
+ 575 8
+ 5 2293
= 35070 35071
all 35072
spec 34 262 6212
spec 35073 1 35074
spec 18766 127 35075
subst 35062 35063 35054 35069 35076
refl 35058
law 35078
subst 35061 35057 35054 35077 35079
+ 34785 1
+ 17 1792
= 35081 35082
spec 27158 262 27159
spec 35083 18809 35084
subst 35053 35058 35055 35080 35085
subst 35053 35055 35046 35056 35086
+ 34783 128
+ 34785 19153
= 35089 35081
refl 35088
law 35091
subst 35090 128 18809 34207 35092
+ 1 19153
= 35048 35094
refl 35047
law 35096
subst 35095 941 34783 34885 35097
subst 35050 35088 35051 35093 35098
subst 35050 35051 35046 35087 35099
subst 35049 35047 35046 35100 35097
+ 22045 13
+ 142 490
+ 35103 19225
= 35104 1
+ 1 34783
+ 127 35106
+ 5 34785
+ 142 35108
= 35109 1
+ 127 34783
+ 1 35111
+ 142 34785
+ 5 35113
= 35114 8
+ 142 25
= 35116 34697
spec 27648 5 27649
spec 35117 262 35118
refl 35112
law 35120
subst 35115 35111 35045 35119 35121
spec 22055 34783 27656
subst 35110 35112 35046 35122 35123
+ 262 13
+ 127 35125
+ 490 19225
+ 142 35127
= 35128 143
= 35127 1
+ 1 941
+ 5 15297
= 35132 8
refl 35131
law 35134
subst 35133 941 34783 34885 35135
spec 18766 5 35075
subst 35130 35131 35106 35136 35137
refl 35126
law 35139
subst 35129 35125 35106 35138 35140
+ 35103 1
+ 142 1792
= 35142 35143
= 19300 27645
all 35145
spec 23 127 6212
spec 35146 262 35147
spec 35144 13 35148
subst 35105 35126 35107 35141 35149
subst 35105 35107 35046 35124 35150
+ 22045 8
+ 35103 18
= 35153 35142
refl 35152
law 35155
subst 35154 8 13 19251 35156
+ 1 18
= 35040 35158
refl 35037
law 35160
subst 35159 21994 22045 35066 35161
subst 35044 35152 35102 35157 35162
subst 35044 35102 35046 35151 35163
subst 35044 35046 35047 35101 35164
subst 35043 128 17 34774 35165
subst 35041 941 142 34764 35166
mp 35038 35039 35167
intro 35168
mp 35036 6212 35169
intro 35170
gen 35171
mp 131 6212 35172
intro 35173
dne 35174
mp 35031 6212 35175
intro 35176
gen 35177
mp 146 6212 35178
intro 35179
dne 35180
intro 35181
intro 35182
gen 35183
gen 35184
gen 35185
gen 35186
mp 160 35026 35187
intro 35188
= 22053 17
spec 20008 8 6212
+ 262 18
= 35192 1
= 35192 13
= 1 25440
subst 35195 19153 127 6212 25565
subst 1499 127 19153 35196 14057
+ 1 34130
+ 25440 5
= 1 35199
= 35199 1
+ 25733 5
= 35202 1
+ 5 18408
spec 32 142 27508
+ 17 941
= 35206 25
spec 18527 1 18528
refl 22054
law 35209
subst 35207 143 18408 35208 35210
+ 25733 1
+ 17 1419
= 35212 35213
spec 27158 142 27159
spec 35214 1 35215
subst 35203 22054 35204 35211 35216
subst 35203 35204 35198 35205 35217
= 35199 13
spec 18527 5 18528
refl 19289
law 35221
subst 35219 19153 34130 35220 35222
subst 35201 34718 35198 35218 35223
subst 35200 19289 35198 35224 35222
+ 142 13
+ 262 19225
= 35227 1
+ 5 25440
= 35229 8
refl 35094
law 35231
subst 35230 19153 34130 35220 35232
spec 18767 1 18768
spec 27647 5 35234
subst 35228 35094 35198 35233 35235
= 35192 1419
refl 22053
law 35238
subst 35237 8 13 19251 35239
subst 35193 35226 35198 35236 35240
subst 35193 35198 19289 35225 35241
subst 35194 19153 127 35197 35242
subst 35193 128 17 34774 35243
mp 35190 35191 35244
intro 35245
mp 20010 6212 35246
intro 35247
gen 35248
mp 131 6212 35249
intro 35250
dne 35251
mp 1729 6212 35252
intro 35253
gen 35254
mp 131 6212 35255
intro 35256
dne 35257
intro 35258
intro 35259
gen 35260
gen 35261
gen 35262
mp 141 35189 35263
intro 35264
= 18326 1
spec 121 0 6212
= 21771 1
subst 35268 5 1 6212 18328
mp 35266 35267 35269
intro 35270
intro 35271
gen 35272
gen 35273
mp 126 35265 35274
intro 35275
= 23799 208
spec 115 51 6212
= 1 6
subst 35279 208 246 23826 34514
subst 23804 246 208 35280 23801
mp 35277 35278 35281
intro 35282
gen 35283
mp 118 35276 35284
intro 35285
spec 110 1 6212
mp 3 35287 17722
intro 35288
gen 35289
mp 113 35286 35290
intro 35291
= 8013 1
spec 105 0 6212
mp 35293 35294 23809
intro 35295
gen 35296
mp 108 35292 35297
intro 35298
* 1 0
= 35300 0
spec 100 0 6212
mul0 1
law 35303
mp 35301 35302 35304
intro 35305
gen 35306
mp 103 35299 35307
intro 35308
spec 95 1 6212
mp 56 35310 23742
intro 35311
gen 35312
mp 98 35309 35313
intro 35314
spec 90 51 6212
mp 53 35316 11518
intro 35317
gen 35318
mp 93 35315 35319
intro 35320
* 69 208
* 17 236
= 35322 35323
imp 84 35324
all 35325
* 59 0
* 5 35300
= 35327 35328
ind 84
* 69 0
= 35331 1
= 11692 70
= 1 23230
refl 35300
law 35335
subst 35334 35300 0 35304 35336
refl 23230
law 35338
subst 35333 0 35300 35337 35339
= 1 11692
mul0 5
law 35342
subst 35341 23230 0 35343 35339
subst 10429 23230 35328 35340 35344
mul0 59
law 35346
subst 35332 0 35328 35345 35347
mp 35329 35330 35348
* 329 6
= 35350 1
+ 82 69
* 329 5
+ 35353 329
= 35354 1
+ 83 69
+ 30342 329
= 35357 1
+ 59 5
* 17 35359
+ 69 17
* 127 35361
= 35362 788
= 1 34104
mulS 5 1
law 35365
refl 236
law 35367
subst 35364 236 35359 35366 35368
refl 35360
law 35370
subst 35363 35359 236 35369 35371
= 1 35362
* 127 365
+ 30342 788
= 35374 35375
spec 28050 59 28051
spec 35376 5 35377
subst 35373 35360 35356 35378 35371
subst 35358 35360 35323 35372 35379
= 35354 29471
refl 35352
law 35382
subst 35381 82 83 6212 35383
subst 35355 35356 35323 35380 35384
mulS 69 1
law 35386
subst 35351 35352 35323 35385 35387
intro 35388
gen 35389
mp 35326 35349 35390
gen 35391
gen 35392
mp 87 35321 35393
intro 35394
* 2390 5
= 35396 1
* 1 18
* 5 2390
= 35399 1
+ 1457 64
+ 15990 11081
= 35402 1
+ 70 64
+ 163 11081
= 35405 343
spec 66 1 6212
spec 65 5 35407
refl 35404
law 35409
subst 35406 64 59 35408 35410
= 35402 34183
spec 65 17 35407
refl 35401
law 35414
subst 35412 1457 70 35413 35415
subst 35403 35404 77 35411 35416
* 5 128
+ 15990 59
= 35418 35419
spec 73 17 27302
spec 35420 5 35421
subst 35400 35401 77 35417 35422
* 2390 1
* 1 2390
= 35424 35425
spec 66 18 6212
spec 35426 1 35427
subst 35397 35398 77 35423 35428
gen 35429
gen 35430
gen 35431
mp 81 35395 35432
intro 35433
* 17 34308
+ 69 235
= 35435 35436
imp 72 35437
all 35438
* 5 8013
+ 59 23230
= 35440 35441
ind 72
* 17 18326
= 35444 1
= 69 1
+ 59 0
+ 69 0
= 35448 365
refl 35447
law 35450
subst 35449 0 23230 35344 35451
= 1 35448
add0 59
law 35454
subst 35453 35447 59 35455 35451
subst 35446 35447 35441 35452 35456
= 35444 70
refl 35440
law 35459
subst 35458 8013 1 23809 35460
subst 35445 59 35441 35457 35461
mp 35442 35443 35462
* 127 34323
= 35464 1
* 17 9
* 127 34321
= 35467 1
+ 68 17
* 127 18
+ 35470 127
= 35471 1
+ 71 17
+ 329 163
+ 35474 127
= 35475 1
+ 70 17
+ 69 35477
+ 163 127
+ 329 35479
= 35480 330
mulS 17 1
law 35482
subst 34025 235 35477 35483 34027
refl 35478
law 35485
subst 35481 35477 235 35484 35486
+ 35474 1
+ 329 343
= 35488 35489
+ 17772 1
+ 289 8
= 35491 35492
all 35493
spec 23 69 6212
spec 35494 70 35495
spec 35490 17 35496
subst 35476 35478 35436 35487 35497
= 35471 18809
refl 35469
law 35500
subst 35499 68 71 6212 35501
subst 35472 35473 35436 35498 35502
mulS 17 8
law 35504
subst 35468 35469 35436 35503 35505
= 35464 788
refl 35435
law 35508
subst 35507 34308 9 34326 35509
subst 35465 35466 35436 35506 35510
intro 35511
gen 35512
mp 35439 35463 35513
gen 35514
gen 35515
mp 75 35434 35516
intro 35517
= 236 32552
imp 65 35519
all 35520
= 35300 48
ind 65
= 23230 1
subst 11617 48 0 11615 11619
subst 35524 0 48 35525 35304
mp 35522 35523 35526
= 34104 1
= 35361 1
+ 64 5
* 6 17
= 1 35531
spec 62 1 6212
spec 61 5 35533
refl 32552
law 35535
subst 35532 32552 35530 35534 35536
= 35361 42
refl 35359
law 35539
subst 35538 59 64 6212 35540
subst 35529 35530 32552 35537 35541
subst 35528 35359 32552 35542 35366
intro 35543
gen 35544
mp 35521 35527 35545
gen 35546
mp 67 35518 35547
intro 35548
* 6 208
+ 236 208
= 35550 35551
imp 61 35552
all 35553
+ 35300 0
= 32687 35555
ind 61
= 32691 1
+ 23230 0
= 1 35559
add0 35300
law 35561
refl 35555
law 35563
subst 35560 35555 35300 35562 35564
subst 10429 35300 35555 35565 35337
subst 35558 0 35555 35566 32695
mp 35556 35557 35567
* 183 6
= 35569 1
+ 29910 183
= 35571 1
+ 60 6
+ 69 5
+ 35574 183
= 35575 1
+ 60 5
s 35577
+ 35574 17
s 35579
= 35580 1
+ 35359 1
s 35582
+ 35361 5
s 35584
= 35585 1
+ 35359 208
+ 35361 6
= 35588 34539
refl 35587
law 35590
subst 35589 35359 236 35369 35591
= 1 35588
addS 35359 1
law 35594
subst 35593 35587 35583 35595 35591
subst 35586 35587 35551 35592 35596
= 35580 208
+ 35574 1
+ 365 5
= 35599 35600
+ 924 1
+ 330 5
= 35602 35603
all 35604
spec 29 59 6212
spec 35605 1 35606
spec 35601 5 35607
refl 35578
law 35609
subst 35598 35577 35582 35608 35610
subst 35581 35583 35551 35597 35611
addS 60 5
law 35613
subst 35576 35578 35551 35612 35614
= 35571 34543
subst 35616 58 60 6212 32815
subst 35572 35573 35551 35615 35617
mulS 6 1
law 35619
subst 35570 32813 35551 35618 35620
intro 35621
gen 35622
mp 35554 35568 35623
gen 35624
mp 63 35549 35625
intro 35626
= 10594 208
imp 56 35628
all 35629
* 51 0
= 35631 0
ind 56
mul0 51
law 35634
mp 35632 35633 35635
* 51 6
= 35637 1
+ 55 51
+ 471 51
= 35640 1
+ 55 0
s 35642
+ 471 0
s 35644
= 35645 1
subst 23819 55 1 6212 23821
= 35645 208
add0 55
law 35649
refl 35643
law 35651
subst 35648 35642 55 35650 35652
subst 35646 23789 208 35647 35653
addS 55 0
law 35655
subst 35641 35643 208 35654 35656
mulS 51 1
law 35658
subst 35638 35639 208 35657 35659
intro 35660
gen 35661
mp 35630 35636 35662
mp 57 35627 35663
intro 35664
= 27250 1
+ 35300 1
+ 23230 5
= 35668 1
= 35668 13
refl 35667
law 35671
subst 35670 35300 0 35304 35672
subst 35669 2 1 17722 35673
mulS 1 0
law 35675
subst 35666 35667 1 35674 35676
gen 35677
mp 54 35665 35678
intro 35679
= 14201 0
imp 49 35681
all 35682
* 0 0
= 35684 0
ind 49
mul0 0
law 35687
mp 35685 35686 35688
* 0 6
= 35690 1
+ 48 0
+ 11616 0
= 35693 1
add0 48
law 35695
subst 35694 48 0 6212 35696
mulS 0 1
law 35698
subst 35691 35692 0 35697 35699
intro 35700
gen 35701
mp 35683 35689 35702
mp 50 35680 35703
intro 35704
= 128 25
imp 35706 23084
= 143 8
imp 35708 8127
all 35709
spec 40 17 6212
spec 35710 5 35711
spec 35707 1 35712
= 150 1
= 18775 1
spec 14 5 23800
subst 35715 13 8 35716 6212
subst 35714 42 8 35717 18812
mp 36 35713 35718
intro 35719
gen 35720
gen 35721
gen 35722
mp 47 35705 35723
intro 35724
+ 17 208
= 35726 34308
imp 35727 37
imp 38 35728
all 35729
= 18326 8013
imp 35731 119
ind 38
subst 35268 8013 1 23809 6212
subst 306 18326 1 35734 34555
intro 35735
mp 35732 35733 35736
= 34591 9
inj 25 8
law 35739
+ 127 6
= 35741 1
subst 35742 34308 9 34326 6212
= 1 35741
addS 17 1
law 35745
refl 35726
law 35747
subst 35744 35726 34591 35746 35748
subst 34594 35726 9 35743 35749
mp 35738 35740 35750
mp 36 6212 35751
intro 35752
intro 35753
gen 35754
mp 35730 35737 35755
gen 35756
gen 35757
mp 41 35725 35758
intro 35759
+ 127 18
= 35761 1
+ 2390 5
= 35763 1
+ 19225 1
+ 19349 1
= 35766 27903
spec 27158 17 27159
spec 35767 1 35768
= 35763 13
spec 18810 5 18811
refl 19
law 35772
subst 35770 18 19225 35771 35773
subst 35764 35765 31 35769 35774
= 1 35763
+ 2390 1
= 35777 27902
spec 22073 5 22074
spec 35778 1 35779
subst 35776 19 20 35780 35773
subst 35762 19 31 35775 35781
gen 35782
gen 35783
gen 35784
mp 35 35760 35785
intro 35786
+ 17 13
+ 150 17
= 1 35789
spec 22073 1 22074
spec 27157 5 35791
refl 26
law 35793
subst 35790 26 35788 35792 35794
= 35761 128
refl 20
law 35797
subst 35796 8 13 19251 35798
subst 35762 35788 26 35795 35799
subst 35764 20 26 35800 35780
gen 35801
gen 35802
gen 35803
mp 30 35787 35804
intro 35805
+ 18 208
+ 17 34308
= 35807 35808
imp 21 35809
all 35810
+ 8 0
+ 5 8013
= 35812 35813
ind 21
+ 18 0
= 35816 1
= 18 25
= 1 18326
refl 8013
law 35820
subst 35819 8013 1 23809 35821
subst 35818 1 8013 35822 14412
add0 8
law 35824
subst 35817 8 35813 35823 35825
mp 35814 35815 35826
+ 2390 6
= 35828 1
s 19
s 35763
= 35831 1
s 20
s 35761
= 35834 1
+ 17 9
+ 127 34321
= 35837 128
refl 35836
law 35839
subst 35838 9 34308 34329 35840
= 1 35837
addS 17 8
law 35843
subst 35842 35836 35833 35844 35840
subst 35835 35836 35808 35841 35845
= 35831 208
refl 35830
law 35848
subst 35847 19 20 6212 35849
subst 35832 35833 35808 35846 35850
addS 18 1
law 35852
subst 35829 35830 35808 35851 35853
intro 35854
gen 35855
mp 35811 35827 35856
gen 35857
gen 35858
mp 24 35806 35859
intro 35860
= 34308 29654
imp 14 35862
all 35863
= 8013 2
ind 14
= 1 19290
refl 2
law 35868
subst 35867 2 1 17722 35869
subst 35266 1 2 35870 23809
mp 35865 35866 35871
s 13
= 1 29657
spec 11 1 6212
spec 10 5 35875
subst 35874 29654 35873 35876 29702
= 34321 208
refl 9
law 35879
subst 35878 8 13 6212 35880
subst 34322 35873 29654 35877 35881
subst 34551 9 29654 35882 34326
intro 35883
gen 35884
mp 35864 35872 35885
gen 35886
mp 16 35861 35887
intro 35888
+ 6 208
s 34308
= 35890 35891
imp 10 35892
all 35893
+ 208 0
= 35895 23805
ind 10
+ 6 0
= 35898 1
subst 34495 1 8013 35822 34514
add0 208
law 35901
subst 35899 208 23805 35900 35902
mp 35896 35897 35903
+ 183 6
= 35905 1
s 7
s 29660
= 35908 1
s 9
s 34321
= 35911 208
refl 35910
law 35913
subst 35912 9 34308 34329 35914
= 35908 208
refl 35907
law 35917
subst 35916 7 9 6212 35918
subst 35909 35910 35891 35915 35919
addS 6 1
law 35921
subst 35906 35907 35891 35920 35922
intro 35923
gen 35924
mp 35894 35904 35925
gen 35926
mp 12 35889 35927
intro 35928
+ 0 208
= 35930 208
imp 3 35931
all 35932
+ 0 0
= 35934 0
ind 3
mp 35935 35936 14408
+ 0 6
= 35938 1
s 2
s 19290
= 35941 208
refl 35940
law 35943
subst 35942 2 1 6212 35944
addS 0 1
law 35946
subst 35939 35940 208 35945 35947
intro 35948
gen 35949
mp 35933 35937 35950
mp 4 35929 35951"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 8
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 12
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 5
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 2
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 3
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 4
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 6
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 9
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 12
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 7
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 9
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 7
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 6
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 9
theorem result17 : part17.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part17.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 8 result2
    (link Peanis.Theory.pa target part2.rest 12 result3
    (link Peanis.Theory.pa target part3.rest 5 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 2 result7
    (link Peanis.Theory.pa target part7.rest 3 result8
    (link Peanis.Theory.pa target part8.rest 4 result9
    (link Peanis.Theory.pa target part9.rest 6 result10
    (link Peanis.Theory.pa target part10.rest 9 result11
    (link Peanis.Theory.pa target part11.rest 12 result12
    (link Peanis.Theory.pa target part12.rest 7 result13
    (link Peanis.Theory.pa target part13.rest 9 result14
    (link Peanis.Theory.pa target part14.rest 7 result15
    (link Peanis.Theory.pa target part15.rest 6 result16
    (link Peanis.Theory.pa target part16.rest 9 result17 bodyOk))))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n2)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False))) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n0) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ (n16 * n2)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n3) + n15) = (Nat.succ ((Nat.succ n0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n0) * n14))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n3 = 0) → (n4 = 0)) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n3) → False)) → False) → ((∀ n13 : Nat, (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = n3) → False)) → False) → ((((n3 * n4) + n13) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n0) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ (n16 * n2)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n5) + n15) = (Nat.succ ((Nat.succ n0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n0) * n14))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n5 = 0) → (n6 = 0)) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n5) → False)) → False) → ((∀ n13 : Nat, (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = n5) → False)) → False) → ((((n5 * n6) + n13) = n1) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = n2) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, (((n13 * n14) = n2) → False)) → False) → (((n13 = (Nat.succ 0)) → False) → (n13 = n2)))) → False)) → False) → ((∀ n13 : Nat, ((((((∀ n14 : Nat, (((n2 + n14) = (Nat.succ 0)) → False)) → False) → (n7 = 0)) → (((((n6 = 0) → (n7 = 0)) → (((((∀ n14 : Nat, (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n7) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ (n18 * n2)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n7) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n7) * n16))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n14 * n13) = n6) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = n2) → False)) → False) → (((n6 = 0) → False) → (((∀ n14 : Nat, (((n2 * n14) = n13) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = n2) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, (((n13 * n14) = n2) → False)) → False) → (((n13 = (Nat.succ 0)) → False) → (n13 = n2)))) → False)) → False) → False) → (n7 = 0)) → False)) → False) → (((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n7) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ (n16 * n2)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n8) + n15) = (Nat.succ ((Nat.succ n7) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n7) * n14))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n8 = 0) → (n9 = 0)) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n8) → False)) → False) → ((∀ n13 : Nat, (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = n8) → False)) → False) → ((((n8 * n9) + n13) = n4) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = n2) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, (((n13 * n14) = n2) → False)) → False) → (((n13 = (Nat.succ 0)) → False) → (n13 = n2)))) → False)) → False) → ((∀ n13 : Nat, ((((((∀ n14 : Nat, (((n2 + n14) = (Nat.succ 0)) → False)) → False) → (n10 = 0)) → (((((n1 = 0) → (n10 = 0)) → (((((∀ n14 : Nat, (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n10) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ (n18 * n2)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n10) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n10) * n16))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n14 * n13) = n1) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = n2) → False)) → False) → (((n1 = 0) → False) → (((∀ n14 : Nat, (((n2 * n14) = n13) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = n2) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, (((n13 * n14) = n2) → False)) → False) → (((n13 = (Nat.succ 0)) → False) → (n13 = n2)))) → False)) → False) → False) → (n10 = 0)) → False)) → False) → (((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n10) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ (n16 * n2)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n10) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n10) * n14))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n11 = 0) → (n12 = 0)) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n11) → False)) → False) → ((∀ n13 : Nat, (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = n11) → False)) → False) → ((((n11 * n12) + n13) = n1) → False)) → False) → False)) → False)) → False)) → False) → (n9 = n12)))))))))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) → ((∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n2)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n2))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n3)))))))) → (∃ n4 : Nat, ((n3 * n4) = n1)))) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n0)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ (n16 * n2)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 * n2))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n3) + n15) = (Nat.succ ((Nat.succ n0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n0) * n14))) + n3)))))))) → ((((n3 = 0) → (n4 = 0)) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n3)) → (∃ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n13) + n14) = n3)) ∧ (((n3 * n4) + n13) = n1))))) → ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n0)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ (n16 * n2)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 * n2))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n5) + n15) = (Nat.succ ((Nat.succ n0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n0) * n14))) + n5)))))))) → ((((n5 = 0) → (n6 = 0)) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n5)) → (∃ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n13) + n14) = n5)) ∧ (((n5 * n6) + n13) = n1))))) → (((((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = n2)) ∧ (∀ n13 : Nat, ((∃ n14 : Nat, ((n13 * n14) = n2)) → (((n13 = (Nat.succ 0)) → False) → (n13 = n2))))) → (∃ n13 : Nat, (((∃ n14 : Nat, ((n2 + n14) = (Nat.succ 0))) → (n7 = 0)) ∧ (((n6 = 0) → (n7 = 0)) ∧ ((∃ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n7)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ (n18 * n2)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * n2))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n7) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n7) * n16))) + n14)))))))) ∧ ((n14 * n13) = n6))) ∧ ((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = n2)) → (((n6 = 0) → False) → ((∃ n14 : Nat, ((n2 * n14) = n13)) → False)))))))) ∧ ((((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = n2)) ∧ (∀ n13 : Nat, ((∃ n14 : Nat, ((n13 * n14) = n2)) → (((n13 = (Nat.succ 0)) → False) → (n13 = n2))))) → False) → (n7 = 0))) → ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n7)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ (n16 * n2)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 * n2))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n8) + n15) = (Nat.succ ((Nat.succ n7) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n7) * n14))) + n8)))))))) → ((((n8 = 0) → (n9 = 0)) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n8)) → (∃ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n13) + n14) = n8)) ∧ (((n8 * n9) + n13) = n4))))) → (((((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = n2)) ∧ (∀ n13 : Nat, ((∃ n14 : Nat, ((n13 * n14) = n2)) → (((n13 = (Nat.succ 0)) → False) → (n13 = n2))))) → (∃ n13 : Nat, (((∃ n14 : Nat, ((n2 + n14) = (Nat.succ 0))) → (n10 = 0)) ∧ (((n1 = 0) → (n10 = 0)) ∧ ((∃ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n10)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ (n18 * n2)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * n2))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n10) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n10) * n16))) + n14)))))))) ∧ ((n14 * n13) = n1))) ∧ ((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = n2)) → (((n1 = 0) → False) → ((∃ n14 : Nat, ((n2 * n14) = n13)) → False)))))))) ∧ ((((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = n2)) ∧ (∀ n13 : Nat, ((∃ n14 : Nat, ((n13 * n14) = n2)) → (((n13 = (Nat.succ 0)) → False) → (n13 = n2))))) → False) → (n10 = 0))) → ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n10)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ (n16 * n2)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 * n2))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n10) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n10) * n14))) + n11)))))))) → ((((n11 = 0) → (n12 = 0)) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n11)) → (∃ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n13) + n14) = n11)) ∧ (((n11 * n12) + n13) = n1))))) → (n9 = n12)))))))))))))))))))))))))) :=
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
