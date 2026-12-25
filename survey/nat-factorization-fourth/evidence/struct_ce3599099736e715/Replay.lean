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
v n3
= 8 9
imp 10 3
all 11
imp 12 3
* 0 7
v n4
= 14 15
imp 16 3
all 17
imp 18 3
= 7 5
imp 20 3
= 7 9
imp 21 22
imp 19 23
all 24
imp 25 3
imp 13 26
imp 27 3
+ 15 7
= 29 5
imp 30 3
all 31
imp 32 3
v n2
= 34 1
imp 33 35
v n5
= 37 1
imp 38 35
* 5 0
s 40
= 8 41
imp 42 3
all 43
imp 44 3
* 7 41
+ 46 5
= 34 47
imp 48 3
all 49
imp 50 3
imp 51 3
imp 45 52
imp 53 3
s 34
+ 55 7
v n8
= 56 57
imp 58 3
all 59
imp 60 3
s 0
+ 62 7
* 55 9
s 64
= 63 65
imp 66 3
all 67
imp 68 3
* 7 65
+ 70 0
= 15 71
imp 72 3
all 73
imp 74 3
imp 75 3
imp 69 76
imp 77 3
v n9
* 0 79
s 80
+ 81 7
s 55
* 83 9
s 84
= 82 85
imp 86 3
all 87
imp 88 3
* 7 85
+ 90 80
= 15 91
imp 92 3
all 93
imp 94 3
imp 95 3
imp 89 96
imp 97 3
imp 78 98
imp 61 99
all 100
all 101
s 9
+ 103 7
v n6
s 105
* 106 0
s 107
= 104 108
imp 109 3
all 110
imp 111 3
* 7 108
+ 113 9
= 34 114
imp 115 3
all 116
imp 117 3
imp 118 3
imp 112 119
imp 120 3
imp 121 3
imp 102 122
imp 123 3
imp 124 3
imp 54 125
imp 126 3
imp 127 3
all 128
imp 129 3
imp 130 3
all 131
imp 132 3
* 7 0
= 134 105
imp 135 3
imp 133 136
imp 137 3
imp 138 3
all 139
imp 140 3
= 8 15
imp 142 3
all 143
imp 144 3
imp 38 3
* 15 7
= 147 0
imp 148 3
all 149
imp 150 3
imp 151 3
imp 146 152
imp 145 153
imp 154 3
imp 141 155
imp 156 3
imp 157 3
imp 39 158
imp 159 3
imp 160 3
imp 36 161
imp 162 3
imp 163 3
all 164
imp 165 3
imp 28 166
imp 28 3
imp 168 2
imp 169 3
imp 167 170
imp 171 3
imp 33 2
* 37 15
= 174 1
imp 175 2
v n7
= 56 177
imp 178 3
all 179
imp 180 3
imp 181 99
all 182
all 183
s 37
* 185 0
s 186
= 104 187
imp 188 3
all 189
imp 190 3
* 7 187
+ 192 9
= 34 193
imp 194 3
all 195
imp 196 3
imp 197 3
imp 191 198
imp 199 3
imp 200 3
imp 184 201
imp 202 3
imp 203 3
imp 54 204
imp 205 3
imp 206 3
all 207
imp 208 3
imp 209 3
all 210
imp 211 3
* 105 37
= 134 213
imp 214 3
imp 212 215
imp 216 3
imp 217 3
all 218
imp 219 3
imp 175 3
imp 221 152
imp 145 222
imp 223 3
imp 220 224
imp 225 3
imp 226 3
imp 176 227
imp 228 3
imp 229 3
imp 173 230
imp 231 3
imp 232 3
all 233
imp 234 3
imp 28 235
= 7 1
imp 168 237
imp 238 3
imp 236 239
imp 240 3
+ 34 7
= 242 0
imp 243 3
all 244
imp 245 3
imp 241 246
imp 172 247
all 248
all 249
imp 4 250
all 251
all 252
all 253"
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
= 70 5
imp 914 89
all 915
imp 916 89
= 331 5
imp 918 89
all 919
imp 920 89
imp 917 921
imp 335 922
all 923
all 924
all 925
* 5 589
s 927
+ 928 1
= 929 278
imp 930 89
all 931
imp 932 89
+ 283 927
= 132 934
imp 935 89
all 936
imp 937 89
imp 938 89
imp 933 939
imp 940 89
imp 271 941
imp 256 942
all 943
all 944
= 742 239
imp 946 89
all 947
imp 948 89
+ 244 117
= 17 950
imp 951 89
all 952
imp 953 89
imp 954 89
imp 949 955
imp 956 89
imp 957 89
imp 945 958
imp 959 89
imp 960 89
imp 252 961
imp 962 89
imp 963 89
all 964
imp 965 89
imp 966 89
all 967
imp 968 89
= 1 51
imp 969 970
all 971
all 972
= 742 879
imp 974 89
all 975
imp 976 89
+ 884 117
= 17 978
imp 979 89
all 980
imp 981 89
imp 982 89
imp 977 983
imp 984 89
imp 985 89
imp 873 986
imp 987 89
imp 988 89
imp 252 989
imp 990 89
imp 991 89
all 992
imp 993 89
imp 994 89
all 995
imp 996 89
= 174 596
imp 998 89
all 999
imp 1000 89
* 5 767
s 1002
+ 1003 1
= 1004 278
imp 1005 89
all 1006
imp 1007 89
+ 283 1002
= 132 1009
imp 1010 89
all 1011
imp 1012 89
imp 1013 89
imp 1008 1014
imp 1015 89
imp 271 1016
imp 1001 1017
all 1018
all 1019
* 640 5
s 1021
= 742 1022
imp 1023 89
all 1024
imp 1025 89
* 1 1022
+ 1027 117
= 17 1028
imp 1029 89
all 1030
imp 1031 89
imp 1032 89
imp 1026 1033
imp 1034 89
imp 1035 89
imp 1020 1036
imp 1037 89
imp 1038 89
imp 252 1039
imp 1040 89
imp 1041 89
all 1042
imp 1043 89
imp 1044 89
all 1045
imp 1046 89
* 1 117
= 5 1048
imp 1049 89
imp 1047 1050
imp 1051 89
imp 1052 89
all 1053
imp 1054 89
imp 997 1055
all 1056
all 1057
all 1058
= 639 1022
imp 1060 89
all 1061
imp 1062 89
+ 1027 132
= 17 1064
imp 1065 89
all 1066
imp 1067 89
imp 1068 89
imp 1063 1069
imp 1070 89
imp 1071 89
imp 1020 1072
imp 1073 89
imp 1074 89
imp 252 1075
imp 1076 89
imp 1077 89
all 1078
imp 1079 89
imp 1080 89
all 1081
imp 1082 89
imp 1047 109
imp 1083 1084
all 1085
all 1086
all 1087
all 1088
* 5 800
s 1090
+ 1091 1
= 1092 278
imp 1093 89
all 1094
imp 1095 89
+ 283 1090
= 132 1097
imp 1098 89
all 1099
imp 1100 89
imp 1101 89
imp 1096 1102
imp 1103 89
imp 271 1104
imp 760 1105
all 1106
all 1107
imp 1108 854
imp 1109 89
imp 1110 89
imp 252 1111
imp 1112 89
imp 1113 89
all 1114
imp 1115 89
imp 1116 89
all 1117
imp 1118 89
+ 767 589
= 174 1120
imp 1121 89
all 1122
imp 1123 89
imp 1124 1105
all 1125
all 1126
* 272 117
s 1128
+ 1129 1
+ 589 132
s 1131
* 1132 5
s 1133
= 1130 1134
imp 1135 89
all 1136
imp 1137 89
* 1 1134
+ 1139 1128
= 17 1140
imp 1141 89
all 1142
imp 1143 89
imp 1144 89
imp 1138 1145
imp 1146 89
imp 1147 89
imp 1127 1148
imp 1149 89
imp 1150 89
imp 252 1151
imp 1152 89
imp 1153 89
all 1154
imp 1155 89
imp 1156 89
all 1157
imp 1158 89
imp 1119 1159
all 1160
all 1161
imp 865 1162
all 1163
all 1164
all 1165
= 174 767
imp 1167 89
all 1168
imp 1169 89
imp 1170 1105
all 1171
all 1172
* 866 5
s 1174
= 639 1175
imp 1176 89
all 1177
imp 1178 89
* 1 1175
+ 1180 132
= 17 1181
imp 1182 89
all 1183
imp 1184 89
imp 1185 89
imp 1179 1186
imp 1187 89
imp 1188 89
imp 1173 1189
imp 1190 89
imp 1191 89
imp 252 1192
imp 1193 89
imp 1194 89
all 1195
imp 1196 89
imp 1197 89
all 1198
imp 1199 89
imp 1001 1105
all 1201
all 1202
imp 1203 1036
imp 1204 89
imp 1205 89
imp 252 1206
imp 1207 89
imp 1208 89
all 1209
imp 1210 89
imp 1211 89
all 1212
imp 1213 89
imp 1214 917
imp 1200 1215
imp 137 1216
all 1217
all 1218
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
imp 1229 917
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
imp 1001 1255
all 1256
all 1257
imp 1258 1036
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
imp 1170 1255
all 1342
all 1343
= 742 1175
imp 1345 89
all 1346
imp 1347 89
+ 1180 117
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
imp 1214 1270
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
imp 1214 1408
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
imp 1047 361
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
imp 970 89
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
imp 1173 1357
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
imp 1170 1599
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
imp 1001 1599
all 1651
all 1652
imp 1653 1036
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
imp 917 1696
all 1697
all 1698
all 1699
= 118 51
imp 1701 89
all 1702
imp 1703 89
imp 1704 1405
= 0 0
imp 1706 1405
= 64 0
imp 1708 89
imp 1047 1709
imp 1710 89
imp 1711 89
all 1712
imp 1713 89
imp 1706 89
imp 921 89
imp 1715 1716
imp 1474 1717
imp 1718 89
imp 1714 1719
imp 1720 89
imp 1721 89
imp 1707 1722
imp 1723 89
imp 1724 89
imp 1705 1725
imp 1726 89
imp 1727 1405
all 1728
all 1729
all 1730
imp 1727 89
all 1732
imp 1733 89
imp 1734 196
all 1735
all 1736
= 237 17
imp 1738 89
all 1739
imp 1740 89
= 1 17
imp 1509 1742
imp 493 1743
all 1744
imp 1745 89
imp 1741 1746
imp 1747 89
imp 1748 1734
imp 1748 89
imp 1750 196
imp 1751 89
imp 1749 1752
imp 1753 89
imp 1754 196
all 1755
all 1756
= 272 0
imp 1758 1223
= 64 589
imp 1760 89
imp 1530 1761
imp 1762 89
imp 1763 89
all 1764
imp 1765 89
imp 1758 89
imp 1767 1423
imp 1417 1768
imp 1769 89
imp 1766 1770
imp 1771 89
imp 1772 89
imp 1759 1773
imp 1774 89
imp 1775 89
imp 1517 1776
imp 1777 89
imp 1778 89
all 1779
imp 1780 89
imp 1516 1781
imp 1782 1556
imp 1783 89
* 272 132
= 1785 0
imp 1786 1405
* 589 272
= 64 1788
imp 1789 89
imp 1214 1790
imp 1791 89
imp 1792 89
all 1793
imp 1794 89
imp 1786 89
imp 1796 1423
imp 1417 1797
imp 1798 89
imp 1795 1799
imp 1800 89
imp 1801 89
imp 1787 1802
imp 1803 89
imp 1804 89
imp 1406 1805
imp 1806 89
imp 1807 89
all 1808
imp 1809 89
imp 1516 1810
imp 1554 196
imp 1812 89
imp 1811 1813
imp 1814 89
imp 1815 113
imp 1784 1816
all 1817
all 1818
all 1819
imp 197 1820
all 1821
all 1822
= 1 132
imp 1509 1824
imp 445 1825
all 1826
imp 1827 89
imp 1417 1828
imp 1829 89
imp 1338 1340
= 589 0
imp 1832 1340
= 64 596
imp 1834 89
imp 1313 1835
imp 1836 89
imp 1837 89
all 1838
imp 1839 89
imp 1832 89
imp 1841 1278
imp 1238 1842
imp 1843 89
imp 1840 1844
imp 1845 89
imp 1846 89
imp 1833 1847
imp 1848 89
imp 1849 89
imp 1831 1850
imp 1851 89
imp 1852 89
all 1853
imp 1854 89
imp 1830 1855
imp 1830 89
imp 1857 1223
imp 1858 89
imp 1856 1859
imp 1860 89
= 1788 0
imp 1862 1405
* 596 589
= 64 1864
imp 1865 89
imp 1269 1866
imp 1867 89
imp 1868 89
all 1869
imp 1870 89
imp 1862 89
imp 1872 1278
imp 1238 1873
imp 1874 89
imp 1871 1875
imp 1876 89
imp 1877 89
imp 1863 1878
imp 1879 89
imp 1880 89
imp 1477 1881
imp 1882 89
imp 1883 89
all 1884
imp 1885 89
imp 1830 1886
imp 1857 196
imp 1888 89
imp 1887 1889
imp 1890 89
imp 1891 126
imp 1861 1892
= 596 0
imp 1894 1223
= 64 767
imp 1896 89
imp 1613 1897
imp 1898 89
imp 1899 89
all 1900
imp 1901 89
imp 1894 89
imp 1903 1628
imp 1622 1904
imp 1905 89
imp 1902 1906
imp 1907 89
imp 1908 89
imp 1895 1909
imp 1910 89
imp 1911 89
imp 1582 1912
imp 1913 89
imp 1914 89
all 1915
imp 1916 89
imp 1576 1917
imp 1918 1646
imp 1919 89
= 1864 0
imp 1921 1405
* 767 596
= 64 1923
imp 1924 89
imp 1664 1925
imp 1926 89
imp 1927 89
all 1928
imp 1929 89
imp 1921 89
imp 1931 1628
imp 1622 1932
imp 1933 89
imp 1930 1934
imp 1935 89
imp 1936 89
imp 1922 1937
imp 1938 89
imp 1939 89
imp 1649 1940
imp 1941 89
imp 1942 89
all 1943
imp 1944 89
imp 1576 1945
imp 1946 1688
imp 1947 89
imp 1948 113
imp 1920 1949
all 1950
= 767 0
imp 1952 1223
= 64 800
imp 1954 89
imp 1530 1955
imp 1956 89
imp 1957 89
all 1958
imp 1959 89
imp 1952 89
imp 1961 1423
imp 1417 1962
imp 1963 89
imp 1960 1964
imp 1965 89
imp 1966 89
imp 1953 1967
imp 1968 89
imp 1969 89
imp 1517 1970
imp 1971 89
imp 1972 89
all 1973
imp 1974 89
imp 1516 1975
imp 1976 1556
imp 1977 89
= 1923 0
imp 1979 1405
* 800 767
= 64 1981
imp 1982 89
imp 1214 1983
imp 1984 89
imp 1985 89
all 1986
imp 1987 89
imp 1979 89
imp 1989 1423
imp 1417 1990
imp 1991 89
imp 1988 1992
imp 1993 89
imp 1994 89
imp 1980 1995
imp 1996 89
imp 1997 89
imp 1406 1998
imp 1999 89
imp 2000 89
all 2001
imp 2002 89
imp 1516 2003
imp 2004 1813
imp 2005 89
imp 2006 113
imp 1978 2007
all 2008
all 2009
= 800 0
imp 2011 1223
= 64 1239
imp 2013 89
imp 1530 2014
imp 2015 89
imp 2016 89
all 2017
imp 2018 89
imp 2011 89
imp 2020 1423
imp 1417 2021
imp 2022 89
imp 2019 2023
imp 2024 89
imp 2025 89
imp 2012 2026
imp 2027 89
imp 2028 89
imp 1517 2029
imp 2030 89
imp 2031 89
all 2032
imp 2033 89
imp 1516 2034
imp 2035 1556
imp 2036 89
* 800 132
= 2038 0
imp 2039 1405
* 1239 272
= 64 2041
imp 2042 89
imp 1214 2043
imp 2044 89
imp 2045 89
all 2046
imp 2047 89
imp 2039 89
imp 2049 1423
imp 1417 2050
imp 2051 89
imp 2048 2052
imp 2053 89
imp 2054 89
imp 2040 2055
imp 2056 89
imp 2057 89
imp 1406 2058
imp 2059 89
imp 2060 89
all 2061
imp 2062 89
imp 1516 2063
imp 2064 1813
imp 2065 89
imp 2066 113
imp 2037 2067
all 2068
all 2069
all 2070
imp 197 2071
hyp
spec 1822 132 2073
spec 2072 117 2074
mp 1377 2075 2073
spec 2010 17 2076
spec 1951 5 2077
spec 1893 1 2078
mp 1784 2079 2073
mp 1815 2080 2073
intro 2081
intro 2082
gen 2083
gen 2084
intro 2085
gen 2086
gen 2087
gen 2088
intro 2089
* 132 117
= 2091 0
imp 2092 89
= 1273 1785
imp 2094 89
all 2095
imp 2096 89
= 59 596
imp 2098 89
all 2099
imp 2100 89
= 1 589
imp 1509 2102
imp 2101 2103
all 2104
imp 2105 89
imp 1622 2106
imp 2107 89
+ 596 1
= 2109 51
imp 2110 89
all 2111
imp 2112 89
imp 2113 1223
v n12
* 5 2115
s 2116
+ 2117 1
= 2118 278
imp 2119 89
all 2120
imp 2121 89
+ 283 2116
= 132 2123
imp 2124 89
all 2125
imp 2126 89
imp 2127 89
imp 2122 2128
imp 2129 89
imp 271 2130
imp 1170 2131
all 2132
all 2133
imp 2134 1357
imp 2135 89
imp 2136 89
imp 252 2137
imp 2138 89
imp 2139 89
all 2140
imp 2141 89
imp 2142 89
all 2143
imp 2144 89
imp 2145 1955
imp 2146 89
imp 2147 89
all 2148
imp 2149 89
= 237 596
imp 2151 89
all 2152
imp 2153 89
* 596 1
= 2155 5
imp 2156 89
all 2157
imp 2158 89
imp 2159 89
imp 1961 2160
imp 2154 2161
imp 2162 89
imp 2150 2163
imp 2164 89
imp 2165 89
imp 1953 2166
imp 2167 89
imp 2168 89
imp 2114 2169
imp 2170 89
imp 2171 89
all 2172
imp 2173 89
imp 2108 2174
imp 2108 89
imp 2176 1405
imp 2177 89
imp 2175 2178
imp 2179 89
imp 2113 1405
imp 1001 2131
all 2182
all 2183
imp 2184 1036
imp 2185 89
imp 2186 89
imp 252 2187
imp 2188 89
imp 2189 89
all 2190
imp 2191 89
imp 2192 89
all 2193
imp 2194 89
imp 2195 1666
imp 2196 89
imp 2197 89
all 2198
imp 2199 89
imp 1377 2160
imp 2154 2201
imp 2202 89
imp 2200 2203
imp 2204 89
imp 2205 89
imp 1650 2206
imp 2207 89
imp 2208 89
imp 2181 2209
imp 2210 89
imp 2211 89
all 2212
imp 2213 89
imp 2108 2214
imp 2176 196
imp 2216 89
imp 2215 2217
imp 2218 89
imp 2219 113
imp 2180 2220
all 2221
all 2222
imp 197 2223
imp 1767 2224
imp 1627 2225
= 59 767
imp 2227 89
all 2228
imp 2229 89
= 1 596
imp 1509 2231
imp 2230 2232
all 2233
imp 2234 89
imp 2154 2235
imp 2236 89
+ 767 1
= 2238 51
imp 2239 89
all 2240
imp 2241 89
imp 2242 1223
v n13
* 5 2244
s 2245
+ 2246 1
= 2247 278
imp 2248 89
all 2249
imp 2250 89
+ 283 2245
= 132 2252
imp 2253 89
all 2254
imp 2255 89
imp 2256 89
imp 2251 2257
imp 2258 89
imp 271 2259
imp 1170 2260
all 2261
all 2262
imp 2263 1357
imp 2264 89
imp 2265 89
imp 252 2266
imp 2267 89
imp 2268 89
all 2269
imp 2270 89
imp 2271 89
all 2272
imp 2273 89
imp 2274 1532
imp 2275 89
imp 2276 89
all 2277
imp 2278 89
= 237 767
imp 2280 89
all 2281
imp 2282 89
* 767 1
= 2284 5
imp 2285 89
all 2286
imp 2287 89
imp 2288 89
imp 1538 2289
imp 2283 2290
imp 2291 89
imp 2279 2292
imp 2293 89
imp 2294 89
imp 1519 2295
imp 2296 89
imp 2297 89
imp 2243 2298
imp 2299 89
imp 2300 89
all 2301
imp 2302 89
imp 2237 2303
imp 2237 89
imp 2305 1405
imp 2306 89
imp 2304 2307
imp 2308 89
imp 2242 1405
imp 1001 2260
all 2311
all 2312
imp 2313 1036
imp 2314 89
imp 2315 89
imp 252 2316
imp 2317 89
imp 2318 89
all 2319
imp 2320 89
imp 2321 89
all 2322
imp 2323 89
imp 2324 1666
imp 2325 89
imp 2326 89
all 2327
imp 2328 89
imp 1377 2289
imp 2283 2330
imp 2331 89
imp 2329 2332
imp 2333 89
imp 2334 89
imp 1650 2335
imp 2336 89
imp 2337 89
imp 2310 2338
imp 2339 89
imp 2340 89
all 2341
imp 2342 89
imp 2237 2343
imp 2305 196
imp 2345 89
imp 2344 2346
imp 2347 89
imp 2348 113
imp 2309 2349
all 2350
all 2351
imp 197 2352
imp 1565 2353
imp 917 2354
all 2355
spec 1699 17 2073
spec 2356 132 2357
spec 2226 2091 2358
= 2091 2091
spec 2095 117 2073
refl 2091
law 2362
mp 2360 2361 2363
intro 2364
mp 2097 2359 2365
mp 1538 2366 2073
= 0 2091
= 309 1785
imp 2369 89
all 2370
imp 2371 89
= 0 1
imp 2373 89
imp 322 2374
spec 194 0 2073
spec 2375 2091 2376
= 309 272
imp 2378 89
all 2379
imp 2380 89
= 309 589
imp 2382 89
all 2383
imp 2384 89
* 589 5
= 309 2386
imp 2387 89
all 2388
imp 2389 89
imp 322 2390
imp 2385 2391
spec 329 132 2073
spec 2392 117 2393
= 0 132
imp 2395 89
= 2 272
imp 2397 89
all 2398
imp 2399 89
imp 2374 322
imp 102 2401
spec 215 0 2073
spec 2402 132 2403
spec 102 132 2073
mp 2400 2404 2405
refl 0
law 2407
subst 196 0 132 2073 2408
mp 1518 2073 2409
intro 2410
mp 2396 2406 2411
mp 2381 2394 2412
= 0 117
imp 2414 89
= 2 132
imp 2416 89
all 2417
imp 2418 89
spec 2402 117 2403
spec 102 117 2073
mp 2419 2420 2421
subst 196 0 117 2073 2408
mp 1340 2073 2423
intro 2424
mp 2415 2422 2425
mp 437 2413 2426
mp 2372 2377 2427
= 1 1785
subst 2429 2091 0 2073 2363
mp 2368 2428 2430
intro 2431
mp 2093 2367 2432
spec 1951 5 2433
spec 1893 1 2434
mp 1784 2435 2073
mp 1815 2436 2073
mp 113 2073 2437
intro 2438
imp 1706 1223
imp 1530 1709
imp 2441 89
imp 2442 89
all 2443
imp 2444 89
imp 1715 1423
imp 1417 2446
imp 2447 89
imp 2445 2448
imp 2449 89
imp 2450 89
imp 2440 2451
imp 2452 89
imp 2453 89
imp 1517 2454
imp 2455 89
imp 2456 89
all 2457
imp 2458 89
imp 1516 2459
imp 2460 1556
imp 2461 89
imp 1269 1709
imp 2463 89
imp 2464 89
all 2465
imp 2466 89
imp 1715 1278
imp 1238 2468
imp 2469 89
imp 2467 2470
imp 2471 89
imp 2472 89
imp 1707 2473
imp 2474 89
imp 2475 89
imp 1477 2476
imp 2477 89
imp 2478 89
all 2479
imp 2480 89
imp 1830 2481
imp 2482 1889
imp 2483 89
imp 2484 196
spec 1756 17 2073
spec 2485 5 2486
imp 1405 1340
= 64 17
imp 2489 89
imp 1313 2490
imp 2491 89
imp 2492 89
all 2493
imp 2494 89
imp 1565 1278
imp 1238 2496
imp 2497 89
imp 2495 2498
imp 2499 89
imp 2500 89
imp 2488 2501
imp 2502 89
imp 2503 89
imp 1831 2504
imp 2505 89
imp 2506 89
all 2507
imp 2508 89
imp 1830 2509
imp 2510 1859
imp 2511 89
subst 2512 132 0 2073 2073
mp 2462 2487 2513
refl 5
law 2515
subst 1742 5 0 2514 2516
spec 102 1 2073
subst 209 0 5 2517 2518
mp 113 2073 2519
intro 2520
mp 1538 2439 2521
intro 2522
dne 2523
intro 2524
intro 2525
gen 2526
gen 2527
gen 2528
intro 2529
gen 2530
gen 2531
mp 1823 2090 2532
intro 2533
mp 1751 2073 2073
intro 2535
intro 2536
mp 1753 2073 2537
intro 2538
dne 2539
mp 1750 2540 2073
mp 196 2073 2541
intro 2542
imp 1214 1709
imp 2544 89
imp 2545 89
all 2546
imp 2547 89
imp 2548 2448
imp 2549 89
imp 2550 89
imp 1707 2551
imp 2552 89
imp 2553 89
imp 1406 2554
imp 2555 89
imp 2556 89
all 2557
imp 2558 89
imp 2559 196
spec 1736 5 2073
spec 2560 1 2561
mp 1749 2073 2073
intro 2563
intro 2564
mp 1753 2073 2565
intro 2566
dne 2567
mp 1748 2568 2073
mp 1734 2562 2569
mp 196 2073 2570
intro 2571
mp 1750 2543 2572
intro 2573
dne 2574
intro 2575
gen 2576
gen 2577
mp 1757 2534 2578
intro 2579
imp 2456 1223
imp 2478 1405
all 2582
spec 1730 17 2073
spec 2583 5 2584
spec 2581 1 2585
mp 1727 2586 2073
mp 1405 2073 2587
intro 2588
gen 2589
mp 1733 2073 2590
intro 2591
dne 2592
intro 2593
gen 2594
gen 2595
mp 1737 2580 2596
intro 2597
mp 1706 2073 2408
intro 2599
mp 1718 2073 2073
intro 2601
intro 2602
mp 1720 2073 2603
intro 2604
dne 2605
mp 1718 2600 2606
intro 2607
mp 1714 2073 2073
intro 2609
intro 2610
mp 1720 2073 2611
intro 2612
dne 2613
mp 1714 2608 2614
intro 2615
mp 1721 2073 2073
intro 2617
intro 2618
mp 1723 2073 2619
intro 2620
dne 2621
mp 1721 2616 2622
intro 2623
mp 1707 2073 2073
intro 2625
intro 2626
mp 1723 2073 2627
intro 2628
dne 2629
mp 1707 2624 2630
intro 2631
mp 1724 2073 2073
intro 2633
intro 2634
mp 1726 2073 2635
intro 2636
dne 2637
mp 1724 2632 2638
intro 2639
mp 1705 2073 2073
intro 2641
intro 2642
mp 1726 2073 2643
intro 2644
dne 2645
mp 1705 2640 2646
intro 2647
mp 1727 2648 2073
intro 2649
gen 2650
gen 2651
gen 2652
mp 1731 2598 2653
intro 2654
= 17 1
imp 2656 126
spec 115 5 2073
spec 2657 1 2658
= 1 5
mp 1687 2073 2073
intro 2661
intro 2662
mp 1689 2073 2663
intro 2664
dne 2665
mp 1644 2666 2073
refl 1
law 2668
subst 2660 1 0 2667 2669
mp 1645 2073 2073
intro 2671
intro 2672
mp 1647 2073 2673
intro 2674
dne 2675
mp 1644 2676 2073
subst 2656 0 1 2670 2677
mp 109 2659 2678
mp 113 2073 2679
intro 2680
imp 1518 1405
imp 2195 1532
imp 2683 89
imp 2684 89
all 2685
imp 2686 89
imp 1538 2160
imp 2154 2688
imp 2689 89
imp 2687 2690
imp 2691 89
imp 2692 89
imp 2682 2693
imp 2694 89
imp 2695 89
imp 2181 2696
imp 2697 89
imp 2698 89
all 2699
imp 2700 89
imp 2701 126
imp 1269 574
all 2703
all 2702
imp 2704 2705
imp 2705 2704
imp 2707 89
imp 2706 2708
imp 1613 361
all 2710
imp 2324 1408
imp 2712 89
imp 2713 89
all 2714
imp 2715 89
imp 1224 2289
imp 2283 2717
imp 2718 89
imp 2716 2719
imp 2720 89
imp 2721 89
imp 1407 2722
imp 2723 89
imp 2724 89
imp 2310 2725
imp 2726 89
imp 2727 89
all 2728
imp 2729 89
imp 2730 712
all 2731
imp 2711 2732
imp 2732 2711
imp 2734 89
imp 2733 2735
imp 2736 89
imp 197 2737
imp 1622 2738
imp 2195 361
all 2740
+ 800 1
= 2742 51
imp 2743 89
all 2744
imp 2745 89
imp 2746 1405
v n14
* 5 2748
s 2749
+ 2750 1
= 2751 278
imp 2752 89
all 2753
imp 2754 89
+ 283 2749
= 132 2756
imp 2757 89
all 2758
imp 2759 89
imp 2760 89
imp 2755 2761
imp 2762 89
imp 271 2763
imp 1001 2764
all 2765
all 2766
imp 2767 1036
imp 2768 89
imp 2769 89
imp 252 2770
imp 2771 89
imp 2772 89
all 2773
imp 2774 89
imp 2775 89
all 2776
imp 2777 89
imp 2778 1408
imp 2779 89
imp 2780 89
all 2781
imp 2782 89
= 237 800
imp 2784 89
all 2785
imp 2786 89
* 800 1
= 2788 5
imp 2789 89
all 2790
imp 2791 89
imp 2792 89
imp 1224 2793
imp 2787 2794
imp 2795 89
imp 2783 2796
imp 2797 89
imp 2798 89
imp 1407 2799
imp 2800 89
imp 2801 89
imp 2747 2802
imp 2803 89
imp 2804 89
all 2805
imp 2806 89
imp 2807 126
all 2808
imp 2741 2809
imp 2809 2741
imp 2811 89
imp 2810 2812
imp 2813 89
imp 197 2814
imp 2154 2815
all 2816
spec 1507 132 2073
spec 2817 5 2818
spec 2739 17 2819
mp 1238 2073 2073
intro 2821
intro 2822
mp 1575 2073 2823
intro 2824
dne 2825
mp 1238 2820 2826
mp 1224 2827 2073
mp 2706 2073 2073
intro 2829
intro 2830
mp 2709 2828 2831
intro 2832
dne 2833
= 1273 132
imp 2835 89
all 2836
imp 2837 89
= 70 589
imp 2839 89
all 2840
imp 2841 89
imp 1627 917
imp 2842 2843
spec 925 1 2073
spec 924 132 2845
spec 2844 117 2846
imp 2113 1340
imp 1758 1340
imp 1282 2131
all 2850
all 2851
imp 2852 1302
imp 2853 89
imp 2854 89
imp 252 2855
imp 2856 89
imp 2857 89
all 2858
imp 2859 89
imp 2860 89
all 2861
imp 2862 89
imp 2863 1761
imp 2864 89
imp 2865 89
all 2866
imp 2867 89
imp 1767 2160
imp 2154 2869
imp 2870 89
imp 2868 2871
imp 2872 89
imp 2873 89
imp 2849 2874
imp 2875 89
imp 2876 89
imp 2848 2877
imp 2878 89
imp 2879 89
all 2880
imp 2881 89
imp 2108 2882
imp 2176 1223
imp 2884 89
imp 2883 2885
imp 2886 89
imp 2242 1518
imp 1832 1518
= 174 1239
imp 2890 89
all 2891
imp 2892 89
imp 2893 2260
all 2894
all 2895
s 767
* 2897 5
s 2898
= 742 2899
imp 2900 89
all 2901
imp 2902 89
* 1 2899
+ 2904 117
= 17 2905
imp 2906 89
all 2907
imp 2908 89
imp 2909 89
imp 2903 2910
imp 2911 89
imp 2912 89
imp 2896 2913
imp 2914 89
imp 2915 89
imp 252 2916
imp 2917 89
imp 2918 89
all 2919
imp 2920 89
imp 2921 89
all 2922
imp 2923 89
imp 2924 1835
imp 2925 89
imp 2926 89
all 2927
imp 2928 89
imp 1841 2289
imp 2283 2930
imp 2931 89
imp 2929 2932
imp 2933 89
imp 2934 89
imp 2889 2935
imp 2936 89
imp 2937 89
imp 2888 2938
imp 2939 89
imp 2940 89
all 2941
imp 2942 89
imp 2237 2943
imp 2305 1340
imp 2945 89
imp 2944 2946
imp 2947 89
imp 1613 1569
imp 2948 2949
= 59 800
imp 2951 89
all 2952
imp 2953 89
= 1 767
imp 1509 2955
imp 2954 2956
all 2957
imp 2958 89
imp 2283 2959
imp 2960 89
imp 2746 1223
imp 1170 2764
all 2963
all 2964
imp 2965 1357
imp 2966 89
imp 2967 89
imp 252 2968
imp 2969 89
imp 2970 89
all 2971
imp 2972 89
imp 2973 89
all 2974
imp 2975 89
imp 2976 1897
imp 2977 89
imp 2978 89
all 2979
imp 2980 89
imp 1903 2793
imp 2787 2982
imp 2983 89
imp 2981 2984
imp 2985 89
imp 2986 89
imp 1895 2987
imp 2988 89
imp 2989 89
imp 2962 2990
imp 2991 89
imp 2992 89
all 2993
imp 2994 89
imp 2961 2995
imp 2961 89
imp 2997 1405
imp 2998 89
imp 2996 2999
imp 3000 89
imp 760 2131
all 3002
all 3003
imp 3004 854
imp 3005 89
imp 3006 89
imp 252 3007
imp 3008 89
imp 3009 89
all 3010
imp 3011 89
imp 3012 89
all 3013
imp 3014 89
imp 3015 2101
imp 3001 3016
all 3017
imp 865 2230
imp 1978 3019
all 3020
all 3021
spec 1563 132 2073
spec 3022 272 3023
spec 3018 17 3024
spec 2950 1 3025
mp 2887 3026 2073
mp 1269 3027 2073
mp 445 2847 3028
mp 2838 3029 2073
intro 3030
gen 3031
mp 2704 2834 3032
spec 2702 1 3033
mp 1686 2073 2073
intro 3035
intro 3036
mp 1689 2073 3037
intro 3038
dne 3039
mp 1576 3040 2073
mp 1685 3034 3041
mp 113 2073 3042
intro 3043
mp 1644 2681 3044
intro 3045
dne 3046
intro 3047
intro 3048
gen 3049
gen 3050
intro 3051
intro 3052
intro 3053
gen 3054
gen 3055
gen 3056
mp 1700 2655 3057
intro 3058
imp 256 850
all 3060
all 3061
imp 3062 958
imp 3063 89
imp 3064 89
imp 252 3065
imp 3066 89
imp 3067 89
all 3068
imp 3069 89
imp 3070 89
all 3071
imp 3072 89
imp 256 1017
all 3074
all 3075
imp 3076 958
imp 3077 89
imp 3078 89
imp 252 3079
imp 3080 89
imp 3081 89
all 3082
imp 3083 89
imp 3084 89
all 3085
imp 3086 89
imp 3087 970
spec 972 17 2073
spec 3088 1 3089
imp 588 1017
all 3091
all 3092
* 376 5
s 3094
= 639 3095
imp 3096 89
all 3097
imp 3098 89
* 1 3095
+ 3100 132
= 17 3101
imp 3102 89
all 3103
imp 3104 89
imp 3105 89
imp 3099 3106
imp 3107 89
imp 3108 89
imp 3093 3109
imp 3110 89
imp 3111 89
imp 252 3112
imp 3113 89
imp 3114 89
all 3115
imp 3116 89
imp 3117 89
all 3118
imp 3119 89
mp 1555 2073 2073
intro 3121
intro 3122
mp 1557 2073 3123
intro 3124
dne 3125
mp 1554 3126 2073
subst 3120 5 0 3127 2073
mp 3073 3090 3128
subst 2660 1 51 3129 2669
spec 92 117 2073
subst 445 51 1 3130 3131
mp 574 2073 3132
intro 3133
mp 1553 2073 2073
intro 3135
intro 3136
mp 1557 2073 3137
intro 3138
dne 3139
mp 1516 3140 2073
= 70 272
imp 3142 89
all 3143
imp 3144 89
spec 3143 1 2073
= 1369 589
imp 3147 89
imp 1313 3148
imp 3149 89
imp 3150 89
all 3151
imp 3152 89
imp 1767 1382
imp 1238 3154
imp 3155 89
imp 3153 3156
imp 3157 89
imp 3158 89
imp 2849 3159
imp 3160 89
imp 3161 89
imp 1831 3162
imp 3163 89
imp 1530 1531
imp 3164 3165
imp 1581 1518
imp 2893 1599
all 3168
all 3169
imp 3170 2913
imp 3171 89
imp 3172 89
imp 252 3173
imp 3174 89
imp 3175 89
all 3176
imp 3177 89
imp 3178 89
all 3179
imp 3180 89
= 1369 596
imp 3182 89
imp 3181 3183
imp 3184 89
imp 3185 89
all 3186
imp 3187 89
= 1623 17
imp 3189 89
all 3190
imp 3191 89
imp 3192 89
imp 1841 3193
imp 1622 3194
imp 3195 89
imp 3188 3196
imp 3197 89
imp 3198 89
imp 2889 3199
imp 3200 89
imp 3201 89
imp 3167 3202
imp 3203 89
imp 1313 1760
imp 3204 3205
all 3206
= 1369 767
imp 3208 89
imp 2145 3209
imp 3210 89
imp 3211 89
all 3212
imp 3213 89
= 2155 17
imp 3215 89
all 3216
imp 3217 89
imp 3218 89
imp 1903 3219
imp 2154 3220
imp 3221 89
imp 3214 3222
imp 3223 89
imp 3224 89
imp 1895 3225
imp 3226 89
imp 3227 89
imp 2114 3228
imp 3229 89
imp 1664 1834
imp 3230 3231
all 3232
all 3233
imp 2274 1371
imp 3235 89
imp 3236 89
all 3237
imp 3238 89
= 2284 17
imp 3240 89
all 3241
imp 3242 89
imp 3243 89
imp 1377 3244
imp 2283 3245
imp 3246 89
imp 3239 3247
imp 3248 89
imp 3249 89
imp 1341 3250
imp 3251 89
imp 3252 89
imp 2243 3253
imp 3254 89
imp 2195 1270
imp 3255 3256
all 3257
all 3258
all 3259
spec 1399 117 2073
spec 3260 132 3261
spec 3234 17 3262
spec 3207 1 3263
spec 3166 5 3264
mp 1549 3265 2073
mp 1083 3266 2073
mp 571 3146 3267
intro 3268
mp 3145 2073 3269
intro 3270
gen 3271
mp 1551 3141 3272
intro 3273
dne 3274
mp 574 2073 3275
intro 3276
mp 1554 3134 3277
intro 3278
dne 3279
intro 3280
intro 3281
gen 3282
gen 3283
gen 3284
gen 3285
mp 1564 3059 3286
intro 3287
imp 1613 1665
all 3289
imp 3181 445
all 3291
= 1334 117
imp 3293 89
all 3294
imp 3295 89
imp 3292 3296
imp 3296 3292
imp 3298 89
imp 3297 3299
imp 3300 89
imp 1628 3301
imp 3290 3302
imp 1377 3303
imp 1622 3304
imp 2195 1531
all 3306
= 174 1583
imp 3308 89
all 3309
imp 3310 89
imp 3311 2131
all 3312
all 3313
s 800
* 3315 5
s 3316
= 742 3317
imp 3318 89
all 3319
imp 3320 89
* 1 3317
+ 3322 117
= 17 3323
imp 3324 89
all 3325
imp 3326 89
imp 3327 89
imp 3321 3328
imp 3329 89
imp 3330 89
imp 3314 3331
imp 3332 89
imp 3333 89
imp 252 3334
imp 3335 89
imp 3336 89
all 3337
imp 3338 89
imp 3339 89
all 3340
imp 3341 89
imp 3342 1569
all 3343
= 1577 17
imp 3345 89
all 3346
imp 3347 89
imp 3344 3348
imp 3348 3344
imp 3350 89
imp 3349 3351
imp 3352 89
imp 2160 3353
imp 3307 3354
imp 1538 3355
imp 2154 3356
all 3357
imp 2324 1270
all 3359
= 174 2115
imp 3361 89
all 3362
imp 3363 89
imp 3364 2260
all 3365
all 3366
s 1239
* 3368 5
s 3369
= 742 3370
imp 3371 89
all 3372
imp 3373 89
* 1 3370
+ 3375 117
= 17 3376
imp 3377 89
all 3378
imp 3379 89
imp 3380 89
imp 3374 3381
imp 3382 89
imp 3383 89
imp 3367 3384
imp 3385 89
imp 3386 89
imp 252 3387
imp 3388 89
imp 3389 89
all 3390
imp 3391 89
imp 3392 89
all 3393
imp 3394 89
imp 3395 574
all 3396
= 2109 17
imp 3398 89
all 3399
imp 3400 89
imp 3397 3401
imp 3401 3397
imp 3403 89
imp 3402 3404
imp 3405 89
imp 2289 3406
imp 3360 3407
imp 1224 3408
imp 2283 3409
all 3410
all 3411
imp 2778 1270
all 3413
imp 1282 2764
all 3415
all 3416
imp 3417 1302
imp 3418 89
imp 3419 89
imp 252 3420
imp 3421 89
imp 3422 89
all 3423
imp 3424 89
imp 3425 89
all 3426
imp 3427 89
imp 3428 574
all 3429
imp 3430 1319
imp 1319 3430
imp 3432 89
imp 3431 3433
imp 3434 89
imp 2793 3435
imp 3414 3436
imp 1224 3437
imp 2787 3438
all 3439
all 3440
all 3441
spec 1332 132 2073
spec 3442 117 3443
spec 3412 17 3444
spec 3358 5 3445
spec 3305 1 3446
mp 1238 3447 2073
mp 1224 3448 2073
imp 1613 1666
imp 3450 89
imp 3451 89
all 3452
imp 3453 89
imp 3454 1674
imp 3455 89
imp 3456 89
imp 1341 3457
imp 3458 89
imp 3459 89
imp 1582 3460
imp 3461 89
imp 3462 3290
imp 2698 3307
all 3464
imp 2727 3360
all 3466
all 3467
spec 1439 132 2073
spec 3468 17 3469
spec 3465 5 3470
spec 3463 1 3471
mp 1493 3472 2073
mp 1272 3449 3473
imp 3462 1673
imp 2698 2689
all 3476
imp 2727 2718
all 3478
all 3479
spec 1444 132 2073
spec 3480 17 3481
spec 3477 5 3482
spec 3475 1 3483
mp 1493 3484 2073
mp 1238 3485 2073
mp 1224 3486 2073
mp 1278 3474 3487
mp 1320 2073 2073
intro 3489
intro 3490
mp 1323 3488 3491
intro 3492
dne 3493
mp 1315 3494 2073
mp 1319 2073 3495
intro 3496
gen 3497
mp 1495 2073 3498
intro 3499
dne 3500
intro 3501
gen 3502
intro 3503
mp 1499 2073 3504
imp 1496 89
all 3506
imp 1664 1408
imp 3508 89
imp 3509 89
all 3510
imp 3511 89
imp 1224 1628
imp 1622 3513
imp 3514 89
imp 3512 3515
imp 3516 89
imp 3517 89
imp 1407 3518
imp 3519 89
imp 3520 89
imp 1649 3521
imp 3522 89
imp 3523 89
all 3524
imp 3525 89
imp 3526 89
all 3527
imp 3528 89
spec 1469 17 2073
spec 3529 1 3530
imp 1530 493
all 3532
mp 1321 2073 2073
intro 3534
intro 3535
mp 1323 3488 3536
intro 3537
dne 3538
imp 3462 89
all 3540
imp 3541 89
= 1334 5
imp 3543 89
all 3544
imp 3545 89
imp 2701 3546
spec 3547 5 2073
spec 3540 1 2073
mp 1493 3549 2073
intro 3550
mp 3542 3548 3551
mp 1319 3539 3552
mp 1315 2073 3553
intro 3554
gen 3555
mp 1495 2073 3556
intro 3557
dne 3558
mp 3533 2073 3559
intro 3560
gen 3561
mp 3507 3531 3562
intro 3563
dne 3564
intro 3565
mp 1500 3505 3566
intro 3567
intro 3568
intro 3569
gen 3570
gen 3571
gen 3572
mp 1508 3288 3573
intro 3574
imp 3507 89
imp 456 3576
all 3577
all 3578
= 7 6
imp 3580 89
all 3581
imp 3582 89
= 7 173
imp 3584 89
all 3585
imp 3586 89
imp 3587 3576
imp 456 3529
all 3589
spec 3590 198 2073
spec 3588 1 3591
spec 97 198 2073
mp 3583 3592 3593
gen 3594
intro 3595
all 3588
imp 3578 3597
all 3598
= 7 0
imp 3600 89
all 3601
imp 3602 89
imp 3603 1468
all 3604
ind 3578
spec 186 1 2073
imp 102 191
imp 256 3608
= 742 17
imp 3610 89
all 3611
imp 3612 89
= 742 5
imp 3614 89
all 3615
imp 3616 89
imp 113 3617
imp 3613 3618
all 3619
spec 130 198 2073
spec 3620 0 3621
spec 3609 1 3622
mp 3603 3623 2073
mp 102 3624 2518
mp 185 3607 3625
intro 3626
dne 3627
intro 3628
gen 3629
mp 3605 3606 3630
imp 1704 89
imp 1404 1706
imp 1405 1706
imp 256 1105
all 3635
all 3636
imp 3637 958
imp 3638 89
imp 3639 89
imp 252 3640
imp 3641 89
imp 3642 89
all 3643
imp 3644 89
imp 3645 89
all 3646
imp 3647 89
imp 3648 2490
imp 3649 89
imp 3650 89
all 3651
imp 3652 89
imp 1565 1423
imp 1417 3654
imp 3655 89
imp 3653 3656
imp 3657 89
imp 3658 89
imp 3634 3659
imp 3660 89
imp 3661 89
imp 3633 3662
imp 3663 89
imp 3664 89
all 3665
imp 3666 89
spec 3506 0 2073
imp 1704 1706
imp 196 1706
= 64 5
imp 3671 89
imp 3087 3672
imp 3673 89
imp 3674 89
all 3675
imp 3676 89
imp 197 1716
imp 1474 3678
imp 3679 89
imp 3677 3680
imp 3681 89
imp 3682 89
imp 3670 3683
imp 3684 89
imp 3685 89
imp 3669 3686
imp 3687 89
spec 3665 1 2073
intro 2408
mp 3669 2073 3690
mp 3670 2073 3690
imp 3062 296
imp 3693 89
imp 3694 89
imp 252 3695
imp 3696 89
imp 3697 89
all 3698
imp 3699 89
imp 3700 89
all 3701
imp 3702 89
imp 56 89
imp 3703 3704
imp 3705 89
spec 3675 51 2073
spec 307 17 2073
mp 3703 2073 3708
spec 56 1 2073
mp 56 3709 3710
intro 3711
mp 3706 3707 3712
intro 3713
mp 3677 2073 3714
intro 2073
intro 3716
mp 3679 3715 3717
intro 3718
mp 3682 3692 3719
intro 3720
mp 3685 3691 3721
intro 3722
mp 3688 3689 3723
intro 3724
mp 3667 3668 3725
intro 3726
mp 3576 2073 3727
intro 3728
imp 1685 89
all 3730
imp 3731 89
imp 2195 1408
imp 3733 89
imp 3734 89
all 3735
imp 3736 89
imp 1224 2160
imp 2154 3738
imp 3739 89
imp 3737 3740
imp 3741 89
imp 3742 89
imp 1407 3743
imp 3744 89
imp 3745 89
imp 2181 3746
imp 3747 89
imp 3748 89
all 3749
imp 3750 89
imp 3751 89
all 3752
imp 3753 89
imp 500 3754
spec 3755 1 2073
+ 239 1
= 3757 17
imp 3758 89
all 3759
imp 3760 89
= 7 239
imp 3762 89
all 3763
imp 3764 89
* 51 17
s 3766
= 174 3767
imp 3768 89
all 3769
imp 3770 89
+ 3767 1
= 3772 5
imp 3773 89
all 3774
imp 3775 89
imp 3776 191
imp 3771 3777
s 55
spec 3620 3779 3621
spec 3778 5 3780
= 198 3779
= 6 1
imp 3783 191
spec 115 198 2073
spec 3784 3779 3785
= 1 239
= 239 1
+ 1 51
spec 15 1 2073
spec 14 51 3790
+ 5 51
= 1 3792
= 3792 1
+ 1 0
s 3795
+ 5 0
s 3797
= 3798 198
add0 1
law 3800
refl 3796
law 3802
subst 3799 3795 1 3801 3803
addS 1 0
law 3805
subst 3794 3796 198 3804 3806
refl 3789
law 3808
subst 3793 3789 198 3807 3809
= 239 198
refl 3779
law 3812
subst 3811 55 1 3710 3813
subst 3788 198 3789 3810 3814
subst 3788 3789 309 3791 3815
subst 3787 3779 309 3816 3813
subst 3783 3789 309 3791 3810
subst 3783 309 3779 3817 3818
mp 3782 3786 3819
mp 3765 3781 3820
* 132 5
+ 3822 1
= 3823 17
imp 3824 89
all 3825
imp 3826 89
= 3757 3822
imp 3828 89
all 3829
imp 3830 89
* 272 17
= 3772 3832
imp 3833 89
all 3834
imp 3835 89
+ 3832 1
= 3837 5
imp 3838 89
all 3839
imp 3840 89
imp 3841 3776
imp 3836 3842
* 51 117
s 3844
+ 3845 1
= 3846 17
imp 3847 89
all 3848
imp 3849 89
= 3846 5
imp 3851 89
all 3852
imp 3853 89
imp 113 3854
imp 3850 3855
all 3856
spec 130 3779 2073
spec 3857 331 3858
spec 3843 5 3859
* 272 5
= 3772 3861
imp 3862 89
all 3863
imp 3864 89
imp 113 3865
imp 318 3866
imp 1238 3867
= 3772 2386
imp 3869 89
all 3870
imp 3871 89
imp 113 3872
imp 318 3873
imp 1622 3874
all 3875
= 3772 153
imp 3877 89
all 3878
imp 3879 89
imp 113 3880
imp 318 3881
imp 1474 3882
all 3883
all 3884
spec 1461 51 2073
spec 3885 117 3886
spec 3876 1 3887
spec 3868 1 3888
imp 1404 89
imp 3546 89
= 7 272
imp 3892 89
all 3893
imp 3894 89
imp 3891 3895
spec 636 117 2073
spec 3896 51 3897
mp 3890 3898 2073
mp 1417 3889 3899
spec 2402 1 2403
mp 102 3901 2518
= 1418 0
subst 2660 1 0 2073 2669
mul0 117
law 3905
subst 3903 0 1 3904 3906
= 1 3822
refl 331
law 3909
subst 3908 331 5 2073 3910
subst 2656 331 0 3907 3911
mp 1405 2073 3912
intro 3913
subst 196 0 1 2073 2408
mp 196 3914 3915
intro 3916
mp 2374 3902 3917
mp 322 3900 3918
spec 97 1 2073
mp 97 3919 3920
mp 3831 3860 3921
= 3822 1
imp 3923 3841
spec 115 331 2073
spec 3924 5 3925
mp 918 3926 2073
mp 3827 3922 3927
mp 3761 3821 3928
mp 456 3756 3929
imp 2701 89
all 3931
imp 3932 89
imp 1758 1405
imp 2324 1761
imp 3935 89
imp 3936 89
all 3937
imp 3938 89
imp 1767 2289
imp 2283 3940
imp 3941 89
imp 3939 3942
imp 3943 89
imp 3944 89
imp 3934 3945
imp 3946 89
imp 3947 89
imp 2310 3948
imp 3949 89
imp 3950 89
all 3951
imp 3952 89
imp 3953 89
all 3954
imp 3955 89
imp 1832 1405
imp 2778 1835
imp 3958 89
imp 3959 89
all 3960
imp 3961 89
imp 1841 2793
imp 2787 3963
imp 3964 89
imp 3962 3965
imp 3966 89
imp 3967 89
imp 3957 3968
imp 3969 89
imp 3970 89
imp 2747 3971
imp 3972 89
imp 3973 89
all 3974
imp 3975 89
imp 3976 89
all 3977
imp 3978 89
= 376 0
imp 2242 3980
imp 1758 3980
= 174 3315
imp 3983 89
all 3984
imp 3985 89
imp 3986 2260
all 3987
all 3988
s 1286
* 3990 5
s 3991
= 742 3992
imp 3993 89
all 3994
imp 3995 89
* 1 3992
+ 3997 117
= 17 3998
imp 3999 89
all 4000
imp 4001 89
imp 4002 89
imp 3996 4003
imp 4004 89
imp 4005 89
imp 3989 4006
imp 4007 89
imp 4008 89
imp 252 4009
imp 4010 89
imp 4011 89
all 4012
imp 4013 89
imp 4014 89
all 4015
imp 4016 89
imp 4017 1761
imp 4018 89
imp 4019 89
all 4020
imp 4021 89
imp 4022 3942
imp 4023 89
imp 4024 89
imp 3982 4025
imp 4026 89
imp 4027 89
imp 3981 4028
imp 4029 89
imp 4030 89
all 4031
imp 4032 89
spec 3977 173 2073
= 173 0
imp 2113 4035
imp 1518 4035
= 174 2897
imp 4038 89
all 4039
imp 4040 89
imp 4041 2131
all 4042
all 4043
s 866
* 4045 5
s 4046
= 742 4047
imp 4048 89
all 4049
imp 4050 89
* 1 4047
+ 4052 117
= 17 4053
imp 4054 89
all 4055
imp 4056 89
imp 4057 89
imp 4051 4058
imp 4059 89
imp 4060 89
imp 4044 4061
imp 4062 89
imp 4063 89
imp 252 4064
imp 4065 89
imp 4066 89
all 4067
imp 4068 89
imp 4069 89
all 4070
imp 4071 89
= 1369 272
imp 4073 89
imp 4072 4074
imp 4075 89
imp 4076 89
all 4077
imp 4078 89
imp 1538 3219
imp 2154 4080
imp 4081 89
imp 4079 4082
imp 4083 89
imp 4084 89
imp 4037 4085
imp 4086 89
imp 4087 89
imp 4036 4088
imp 4089 89
spec 4031 5 2073
mp 2113 2073 2073
intro 4092
dne 4093
intro 4094
mp 4036 2073 4095
mp 1518 2073 2073
intro 4097
dne 4098
intro 4099
mp 4037 2073 4100
= 174 1286
imp 4102 89
all 4103
imp 4104 89
imp 4105 1599
all 4106
all 4107
* 117 800
s 4109
+ 4110 1
s 640
* 4112 5
s 4113
= 4111 4114
imp 4115 89
all 4116
imp 4117 89
* 1 4114
+ 4119 4109
= 17 4120
imp 4121 89
all 4122
imp 4123 89
imp 4124 89
imp 4118 4125
imp 4126 89
imp 4127 89
imp 4108 4128
imp 4129 89
imp 4130 89
imp 252 4131
imp 4132 89
imp 4133 89
all 4134
imp 4135 89
imp 4136 89
all 4137
imp 4138 89
* 1 589
* 4140 5
= 4141 132
imp 4142 89
imp 4139 4143
imp 4144 89
spec 4077 4140 2073
* 117 1239
s 4147
+ 4148 1
= 4149 4047
imp 4150 89
all 4151
imp 4152 89
+ 4052 4147
= 17 4154
imp 4155 89
all 4156
imp 4157 89
imp 4158 89
imp 4153 4159
imp 4160 89
imp 4161 89
imp 4044 4162
imp 4163 89
imp 4164 89
imp 252 4165
imp 4166 89
imp 4167 89
all 4168
imp 4169 89
imp 4170 89
all 4171
imp 4172 89
imp 2145 4173
imp 760 2260
all 4175
all 4176
imp 4177 854
imp 4178 89
imp 4179 89
imp 252 4180
imp 4181 89
imp 4182 89
all 4183
imp 4184 89
imp 4185 89
all 4186
imp 4187 89
imp 870 2260
all 4189
all 4190
* 117 1583
s 4192
+ 4193 1
= 4194 879
imp 4195 89
all 4196
imp 4197 89
+ 884 4192
= 17 4199
imp 4200 89
all 4201
imp 4202 89
imp 4203 89
imp 4198 4204
imp 4205 89
imp 4206 89
imp 4191 4207
imp 4208 89
imp 4209 89
imp 252 4210
imp 4211 89
imp 4212 89
all 4213
imp 4214 89
imp 4215 89
all 4216
imp 4217 89
imp 4188 4218
all 4219
spec 907 589 2073
spec 4220 17 4221
spec 4174 1 4222
mp 1664 4223 2073
mp 4139 2073 4224
* 835 17
= 4226 1
* 589 64
* 5 17
* 596 4229
= 4230 1
* 589 117
= 4230 2155
refl 4228
law 4234
subst 4233 64 117 2073 4235
subst 4231 4232 132 2073 4236
* 1 927
= 1 4230
* 1 2386
* 596 17
* 5 4241
= 4242 59
* 1 596
= 2155 4244
spec 66 589 2073
spec 4245 5 4246
refl 4240
law 4248
subst 4243 2386 927 4247 4249
* 835 1
* 5 2155
= 4251 4252
spec 86 1 2073
spec 85 589 4254
spec 4253 5 4255
* 1623 5
* 596 5
* 4258 17
= 4259 1369
spec 4245 1 4246
refl 4257
law 4262
subst 4260 1623 4140 4261 4263
= 1 4259
* 4258 1
* 596 59
= 4266 4267
* 767 5
* 4269 1
* 767 59
= 4270 4271
all 4272
spec 86 589 2073
spec 4273 1 4274
spec 4268 5 4275
subst 4265 4257 4228 4276 4263
subst 4231 4257 4141 4264 4277
subst 4231 4141 4240 4256 4278
subst 4231 4240 4238 4250 4279
subst 4239 4228 4238 4280 4235
subst 4227 4240 4238 4250 4256
subst 4227 4238 4228 4281 4282
subst 4227 4228 132 4237 4283
mp 4142 4225 4284
intro 4285
mp 4145 4146 4286
intro 4287
mp 4079 2073 4288
mp 2154 2073 2073
= 272 1
= 2155 0
refl 117
law 4293
subst 1824 117 0 2073 4294
mul0 589
law 4296
subst 4292 0 117 4295 4297
* 596 132
= 1 4299
refl 4232
law 4301
subst 4300 4232 132 2073 4302
subst 4291 4232 0 4298 4303
mp 1518 2073 4304
intro 4305
mp 1377 4290 4306
intro 4307
intro 4308
mp 4081 4289 4309
intro 4310
mp 4084 4101 4311
intro 4312
mp 4087 4096 4313
intro 4314
mp 4090 4091 4315
intro 4316
mp 4033 4034 4317
intro 4318
intro 4319
mp 1270 2073 2073
intro 4321
intro 4322
mp 3508 2073 4323
intro 4324
dne 4325
mp 1270 4320 4326
intro 4327
mp 1664 2073 2073
intro 4329
intro 4330
mp 3508 2073 4331
intro 4332
dne 4333
mp 1664 4328 4334
intro 4335
mp 3509 4336 2073
mp 3979 2073 4337
intro 4338
gen 4339
mp 3511 2073 4340
intro 4341
dne 4342
intro 4343
mp 3514 2073 2073
intro 4345
intro 4346
mp 3516 2073 4347
intro 4348
dne 4349
mp 3514 4344 4350
intro 4351
mp 3512 2073 2073
intro 4353
intro 4354
mp 3516 2073 4355
intro 4356
dne 4357
mp 3512 4352 4358
intro 4359
mp 3517 2073 2073
intro 4361
intro 4362
mp 3519 2073 4363
intro 4364
dne 4365
mp 3517 4360 4366
intro 4367
mp 1407 2073 2073
intro 4369
intro 4370
mp 3519 2073 4371
intro 4372
dne 4373
mp 1407 4368 4374
intro 4375
mp 3520 2073 2073
intro 4377
intro 4378
mp 3522 2073 4379
intro 4380
dne 4381
mp 3520 4376 4382
intro 4383
mp 1649 2073 2073
intro 4385
intro 4386
mp 3522 2073 4387
intro 4388
dne 4389
mp 1649 4384 4390
intro 4391
mp 3523 4392 2073
mp 3956 2073 4393
intro 4394
gen 4395
mp 3525 2073 4396
intro 4397
dne 4398
mp 3933 2073 4399
intro 4400
gen 4401
mp 3528 3930 4402
intro 4403
dne 4404
mp 3732 2073 4405
intro 4406
gen 4407
mp 920 2073 4408
intro 4409
dne 4410
mp 3576 2073 4411
intro 4412
mp 1716 3729 4413
intro 4414
dne 4415
mp 3576 2073 4416
intro 4417
mp 196 2073 2073
intro 4419
dne 4420
intro 4421
intro 4422
mp 3679 3715 4423
intro 4424
mp 3682 3692 4425
intro 4426
mp 3685 3691 4427
intro 4428
mp 3688 3689 4429
intro 4430
mp 3667 3668 4431
intro 4432
mp 3576 2073 4433
intro 4434
mp 197 4418 4435
intro 4436
dne 4437
mp 3576 2073 4438
intro 4439
= 237 51
imp 4441 89
all 4442
imp 4443 89
spec 186 51 2073
= 237 5
imp 4446 89
all 4447
imp 4448 89
imp 712 4449
imp 1417 4450
imp 113 4449
imp 1741 4452
all 4453
spec 130 236 2073
spec 4454 17 4455
spec 4451 51 4456
mp 1474 4457 2073
mp 1704 4458 2073
mp 4444 4445 4459
intro 4460
dne 4461
intro 4462
intro 4463
mp 3679 3715 4464
intro 4465
mp 3682 3692 4466
intro 4467
mp 3685 3691 4468
intro 4469
mp 3688 3689 4470
intro 4471
mp 3667 3668 4472
intro 4473
mp 3576 2073 4474
intro 4475
mp 3632 4440 4476
intro 4477
dne 4478
intro 4479
= 7 132
imp 4481 89
all 4482
imp 4483 89
imp 4484 3754
spec 4485 1 2073
imp 126 191
imp 817 4487
spec 3620 5 3621
spec 4488 17 4489
mp 456 4490 2073
= 742 6
imp 4492 89
all 4493
imp 4494 89
imp 4495 126
spec 345 5 2073
spec 4496 17 4497
mp 663 4498 2073
mp 452 4491 4499
mp 500 4486 4500
intro 4501
gen 4502
mp 3590 4480 4503
intro 4504
gen 4505
intro 4506
gen 4507
mp 3599 3631 4508
mp 3579 3596 4509
gen 4510
mp 1470 3575 4511
intro 4512
* 638 17
+ 4514 1
= 4515 153
imp 4516 89
all 4517
imp 4518 89
= 1451 4514
imp 4520 89
all 4521
imp 4522 89
* 640 117
= 1130 4524
imp 4525 89
all 4526
imp 4527 89
+ 4524 1
= 4529 5
imp 4530 89
all 4531
imp 4532 89
= 1130 5
imp 4534 89
all 4535
imp 4536 89
imp 4533 4537
imp 4528 4538
* 589 132
s 4540
+ 4541 1
= 4542 17
imp 4543 89
all 4544
imp 4545 89
= 4542 5
imp 4547 89
all 4548
imp 4549 89
imp 113 4550
imp 4546 4551
all 4552
s 153
spec 130 4554 2073
spec 4553 3094 4555
spec 4539 70 4556
+ 151 51
+ 4558 1
= 4559 4514
imp 4560 89
all 4561
imp 4562 89
= 1451 4558
imp 4564 89
all 4565
imp 4566 89
+ 1128 51
= 1130 4568
imp 4569 89
all 4570
imp 4571 89
+ 4568 1
= 4573 5
imp 4574 89
all 4575
imp 4576 89
imp 4577 4537
imp 4572 4578
+ 153 51
spec 4553 4580 4555
spec 4579 3094 4581
= 4554 4580
= 1450 1
imp 4584 4537
spec 115 4554 2073
spec 4585 4580 4586
* 5 117
+ 51 4588
= 1 4558
= 4558 1
+ 4588 51
* 17 132
+ 4593 1
+ 1 4593
= 4594 4595
spec 15 4588 2073
spec 4596 51 4597
= 4558 3789
* 1 132
= 1418 4600
spec 66 117 2073
spec 4601 5 4602
refl 4580
law 4604
subst 4599 153 4588 4603 4605
subst 4591 4592 4589 4598 4606
subst 4590 4580 4589 4607 4605
s 4588
+ 4593 51
= 1 4610
= 4610 1
+ 4588 0
s 4613
+ 4593 0
s 4615
= 4616 198
add0 4588
law 4618
refl 4614
law 4620
subst 4617 4613 4588 4619 4621
addS 4588 0
law 4623
subst 4612 4614 4609 4622 4624
refl 4592
law 4626
subst 4611 4592 4609 4625 4627
= 1450 198
refl 4554
law 4630
subst 4629 153 4588 4603 4631
subst 4584 4609 4592 4628 4632
subst 4584 4592 4589 4598 4633
subst 4584 4589 4580 4608 4634
mp 4583 4587 4635
mp 4567 4582 4636
+ 151 17
+ 4638 1
= 4639 4514
imp 4640 89
all 4641
imp 4642 89
= 4559 4638
imp 4644 89
all 4645
imp 4646 89
+ 1128 117
= 4573 4648
imp 4649 89
all 4650
imp 4651 89
+ 4648 1
= 4653 5
imp 4654 89
all 4655
imp 4656 89
imp 4657 4577
imp 4652 4658
+ 4540 51
+ 4660 1
= 4661 17
imp 4662 89
all 4663
imp 4664 89
= 4661 5
imp 4666 89
all 4667
imp 4668 89
imp 113 4669
imp 4665 4670
all 4671
+ 153 5
spec 130 4580 2073
spec 4672 4673 4674
spec 4659 3094 4675
= 152 151
imp 4677 89
all 4678
imp 4679 89
+ 1128 1
= 4681 1128
imp 4682 89
all 4683
imp 4684 89
+ 1128 5
= 4573 4686
imp 4687 89
all 4688
imp 4689 89
imp 322 4690
imp 4685 4691
+ 4540 1
= 4693 4540
imp 4694 89
all 4695
imp 4696 89
+ 4540 17
+ 4698 1
+ 4540 5
= 4699 4700
imp 4701 89
all 4702
imp 4703 89
imp 113 4704
imp 4697 4705
all 4706
* 596 272
+ 4708 1
= 4709 117
imp 4710 89
all 4711
imp 4712 89
+ 4708 17
+ 4714 1
= 4715 140
imp 4716 89
all 4717
imp 4718 89
imp 113 4719
imp 4713 4720
all 4721
all 4722
spec 149 153 2073
spec 4723 153 4724
spec 4707 51 4725
spec 4692 5 4726
spec 97 153 2073
mp 4680 4727 4728
mp 318 4729 2073
mp 4647 4676 4730
= 4673 3094
= 4638 1
imp 4733 4657
spec 115 4673 2073
spec 4734 3094 4735
+ 5 4588
= 1 4514
= 4514 1
+ 51 117
* 4740 5
+ 51 132
* 4742 17
= 4743 1
+ 238 153
+ 3766 151
= 4746 1
+ 5 153
+ 17 151
= 4749 25
refl 4748
law 4751
subst 4750 153 4588 4603 4752
+ 1 151
= 4746 4754
spec 56 5 2073
refl 4745
law 4757
subst 4755 238 5 4756 4758
subst 4747 4748 4737 4753 4759
* 4742 1
+ 55 1418
= 4761 4762
+ 51 5
* 4764 1
+ 55 59
= 4765 4766
all 4767
spec 80 51 2073
spec 4768 117 4769
spec 4763 5 4770
subst 4744 4745 4737 4760 4771
= 4514 1369
= 638 1
+ 117 51
+ 1 132
= 133 4776
spec 15 117 2073
spec 4777 51 4778
+ 132 51
= 1 4780
= 4780 1
+ 117 0
s 4783
+ 132 0
s 4785
= 4786 198
add0 117
law 4788
refl 4784
law 4790
subst 4787 4783 117 4789 4791
addS 117 0
law 4793
subst 4782 4784 376 4792 4794
refl 4775
law 4796
subst 4781 4775 376 4795 4797
subst 4774 4775 4740 4779 4798
refl 3094
law 4800
subst 4773 376 4740 4799 4801
subst 4739 4741 4737 4772 4802
subst 4738 3094 4737 4803 4801
+ 4588 5
spec 4596 5 4597
= 4638 42
refl 4673
law 4808
subst 4807 153 4588 4603 4809
subst 4733 4805 4737 4806 4810
subst 4733 4737 3094 4804 4811
mp 4732 4736 4812
mp 4643 4731 4813
mp 4563 4637 4814
mp 4523 4557 4815
+ 640 1
= 4817 132
imp 4818 89
all 4819
imp 4820 89
= 4529 3822
imp 4822 89
all 4823
imp 4824 89
imp 126 4825
imp 4821 4826
+ 866 1
= 4828 272
imp 4829 89
all 4830
imp 4831 89
* 866 17
+ 4833 1
= 4834 3861
imp 4835 89
all 4836
imp 4837 89
imp 113 4838
imp 4832 4839
all 4840
+ 1286 1
= 4842 117
imp 4843 89
all 4844
imp 4845 89
* 1286 17
+ 4847 1
= 4848 153
imp 4849 89
all 4850
imp 4851 89
imp 113 4852
imp 4846 4853
all 4854
all 4855
spec 162 376 2073
spec 4856 17 4857
spec 4841 5 4858
spec 4827 1 4859
mp 1449 4860 2073
mp 113 4861 2073
mp 4519 4816 4862
intro 4863
intro 4864
intro 4865
gen 4866
gen 4867
gen 4868
gen 4869
mp 1462 4513 4870
intro 4871
mp 1417 2073 2073
mp 1224 4873 2073
intro 4874
mp 1425 2073 2073
intro 4876
intro 4877
mp 1427 2073 4878
intro 4879
dne 4880
mp 1425 4875 4881
intro 4882
mp 1413 2073 2073
intro 4884
intro 4885
mp 1427 2073 4886
intro 4887
dne 4888
mp 1413 4883 4889
intro 4890
mp 1428 2073 2073
intro 4892
intro 4893
mp 1430 2073 4894
intro 4895
dne 4896
mp 1428 4891 4897
intro 4898
mp 1430 2073 4371
intro 4900
dne 4901
mp 1407 4899 4902
intro 4903
mp 1431 2073 2073
intro 4905
intro 4906
mp 1433 2073 4907
intro 4908
dne 4909
mp 1431 4904 4910
intro 4911
mp 1406 2073 2073
intro 4913
intro 4914
mp 1433 2073 4915
intro 4916
dne 4917
mp 1406 4912 4918
intro 4919
mp 1434 4920 2073
intro 4921
intro 4922
intro 4923
gen 4924
gen 4925
gen 4926
gen 4927
mp 1445 4872 4928
intro 4929
imp 1581 1340
imp 1518 1340
imp 1282 1599
all 4933
all 4934
imp 4935 1302
imp 4936 89
imp 4937 89
imp 252 4938
imp 4939 89
imp 4940 89
all 4941
imp 4942 89
imp 4943 89
all 4944
imp 4945 89
= 1048 272
imp 4947 89
imp 4946 4948
imp 4949 89
imp 4950 89
all 4951
imp 4952 89
= 1623 117
imp 4954 89
all 4955
imp 4956 89
imp 4957 89
imp 1538 4958
imp 1622 4959
imp 4960 89
imp 4953 4961
imp 4962 89
imp 4963 89
imp 4932 4964
imp 4965 89
imp 4966 89
imp 4931 4967
imp 4968 89
imp 1368 1370
imp 4969 4970
imp 2113 1518
imp 1758 1518
imp 2893 2131
all 4974
all 4975
imp 4976 2913
imp 4977 89
imp 4978 89
imp 252 4979
imp 4980 89
imp 4981 89
all 4982
imp 4983 89
imp 4984 89
all 4985
imp 4986 89
imp 4987 3148
imp 4988 89
imp 4989 89
all 4990
imp 4991 89
imp 1767 3219
imp 2154 4993
imp 4994 89
imp 4992 4995
imp 4996 89
imp 4997 89
imp 4973 4998
imp 4999 89
imp 5000 89
imp 4972 5001
imp 5002 89
imp 4946 1531
imp 5003 5004
all 5005
imp 1832 1223
imp 2274 3183
imp 5008 89
imp 5009 89
all 5010
imp 5011 89
imp 1841 3244
imp 2283 5013
imp 5014 89
imp 5012 5015
imp 5016 89
imp 5017 89
imp 5007 5018
imp 5019 89
imp 5020 89
imp 2243 5021
imp 5022 89
imp 2195 1760
imp 5023 5024
all 5025
all 5026
imp 2976 1371
imp 5028 89
imp 5029 89
all 5030
imp 5031 89
= 2788 17
imp 5033 89
all 5034
imp 5035 89
imp 5036 89
imp 1377 5037
imp 2787 5038
imp 5039 89
imp 5032 5040
imp 5041 89
imp 5042 89
imp 1341 5043
imp 5044 89
imp 5045 89
imp 2962 5046
imp 5047 89
imp 5048 3359
all 5049
all 5050
all 5051
spec 1399 132 2073
spec 5052 117 5053
spec 5027 17 5054
spec 5006 5 5055
spec 4971 1 5056
mp 1393 5057 2073
mp 1214 5058 2073
intro 5059
gen 5060
intro 5061
gen 5062
gen 5063
gen 5064
gen 5065
mp 1440 4930 5066
intro 5067
= 4229 132
imp 1344 1189
imp 5070 89
imp 5071 89
imp 252 5072
imp 5073 89
imp 5074 89
all 5075
imp 5076 89
imp 5077 89
all 5078
imp 5079 89
= 639 1288
imp 5081 89
all 5082
imp 5083 89
+ 1293 132
= 17 5085
imp 5086 89
all 5087
imp 5088 89
imp 5089 89
imp 5084 5090
imp 5091 89
imp 5092 89
imp 4935 5093
imp 5094 89
imp 5095 89
imp 252 5096
imp 5097 89
imp 5098 89
all 5099
imp 5100 89
imp 5101 89
all 5102
imp 5103 89
imp 4946 109
imp 5104 5105
= 639 2899
imp 5107 89
all 5108
imp 5109 89
+ 2904 132
= 17 5111
imp 5112 89
all 5113
imp 5114 89
imp 5115 89
imp 5110 5116
imp 5117 89
imp 5118 89
imp 4976 5119
imp 5120 89
imp 5121 89
imp 252 5122
imp 5123 89
imp 5124 89
all 5125
imp 5126 89
imp 5127 89
all 5128
imp 5129 89
imp 4987 109
imp 5130 5131
all 5132
imp 2313 1072
imp 5134 89
imp 5135 89
imp 252 5136
imp 5137 89
imp 5138 89
all 5139
imp 5140 89
imp 5141 89
all 5142
imp 5143 89
imp 2324 109
imp 5144 5145
all 5146
all 5147
spec 1088 272 2073
spec 5148 117 5149
spec 5133 1 5150
spec 5106 5 5151
mp 1368 5152 2073
mp 5080 5153 2073
subst 4947 1 5 5154 2073
intro 5155
mp 1370 2073 2073
intro 5157
intro 5158
mp 1372 2073 5159
intro 5160
dne 5161
mp 1370 5156 5162
intro 5163
mp 1368 2073 2073
intro 5165
intro 5166
mp 1372 2073 5167
intro 5168
dne 5169
mp 1368 5164 5170
intro 5171
mp 1373 5172 2073
mp 5069 2073 5173
intro 5174
gen 5175
mp 1375 2073 5176
intro 5177
dne 5178
intro 5179
mp 1384 2073 2073
intro 5181
intro 5182
mp 1386 2073 5183
intro 5184
dne 5185
mp 1384 5180 5186
intro 5187
mp 1376 2073 2073
intro 5189
intro 5190
mp 1386 2073 5191
intro 5192
dne 5193
mp 1376 5188 5194
intro 5195
mp 1387 2073 2073
intro 5197
intro 5198
mp 1389 2073 5199
intro 5200
dne 5201
mp 1387 5196 5202
intro 5203
mp 1341 2073 2073
intro 5205
intro 5206
mp 1389 2073 5207
intro 5208
dne 5209
mp 1341 5204 5210
intro 5211
mp 1390 2073 2073
intro 5213
intro 5214
mp 1392 2073 5215
intro 5216
dne 5217
mp 1390 5212 5218
intro 5219
mp 1339 2073 2073
intro 5221
intro 5222
mp 1392 2073 5223
intro 5224
dne 5225
mp 1339 5220 5226
intro 5227
mp 1393 5228 2073
intro 5229
intro 5230
gen 5231
gen 5232
gen 5233
gen 5234
gen 5235
mp 1400 5068 5236
intro 5237
imp 1269 89
all 5239
imp 760 1599
all 5241
all 5242
imp 5243 854
imp 5244 89
imp 5245 89
imp 252 5246
imp 5247 89
imp 5248 89
all 5249
imp 5250 89
imp 5251 89
all 5252
imp 5253 89
imp 5254 89
all 5255
imp 5256 89
spec 912 132 2073
spec 5257 5 5258
imp 3181 89
all 5260
imp 3015 89
all 5262
imp 5263 89
spec 912 272 2073
spec 5264 132 5265
* 17 596
* 5267 1
= 5268 272
imp 5269 89
all 5270
imp 5271 89
= 2155 117
imp 5273 89
all 5274
imp 5275 89
* 17 117
= 5268 5277
imp 5278 89
all 5279
imp 5280 89
* 117 767
* 5282 1
= 5283 153
imp 5284 89
all 5285
imp 5286 89
imp 5287 2288
imp 1224 5288
* 151 1
= 5290 3822
imp 5291 89
all 5292
imp 5293 89
imp 5294 917
imp 1377 5295
all 5296
spec 1233 5 2073
spec 5297 589 5298
spec 5289 17 5299
= 1048 0
subst 1742 5 0 2073 2516
spec 49 17 2073
subst 5301 0 5 5302 5303
= 1 5277
refl 4229
law 5306
subst 5305 4229 132 2073 5307
subst 4291 4229 0 5304 5308
mp 1518 2073 5309
intro 5310
mp 1565 5300 5311
= 5283 5
imp 5313 89
all 5314
imp 5315 89
subst 5316 132 4229 5308 2073
mp 5281 5312 5317
mp 5276 2073 5318
intro 5319
= 5268 5
imp 5321 89
all 5322
imp 5323 89
= 5283 17
imp 5325 89
all 5326
imp 5327 89
imp 917 5316
imp 5328 5329
* 132 800
* 5331 1
= 5332 17
imp 5333 89
all 5334
imp 5335 89
= 5332 5
imp 5337 89
all 5338
imp 5339 89
imp 917 5340
imp 5336 5341
all 5342
spec 925 927 2073
spec 5343 1 5344
spec 5330 132 5345
imp 4041 1599
all 5347
all 5348
s 5331
+ 5350 1
= 5351 4047
imp 5352 89
all 5353
imp 5354 89
+ 4052 5331
= 17 5356
imp 5357 89
all 5358
imp 5359 89
imp 5360 89
imp 5355 5361
imp 5362 89
imp 5363 89
imp 5349 5364
imp 5365 89
imp 5366 89
imp 252 5367
imp 5368 89
imp 5369 89
all 5370
imp 5371 89
imp 5372 89
all 5373
imp 5374 89
= 639 589
imp 5376 89
all 5377
imp 5378 89
= 4817 596
imp 5380 89
all 5381
imp 5382 89
imp 3986 2131
all 5384
all 5385
* 272 1239
s 5387
+ 5388 1
= 5389 3992
imp 5390 89
all 5391
imp 5392 89
+ 3997 5387
= 17 5394
imp 5395 89
all 5396
imp 5397 89
imp 5398 89
imp 5393 5399
imp 5400 89
imp 5401 89
imp 5386 5402
imp 5403 89
imp 5404 89
imp 252 5405
imp 5406 89
imp 5407 89
all 5408
imp 5409 89
imp 5410 89
all 5411
imp 5412 89
imp 3342 5316
imp 5413 5414
imp 5383 5415
= 4828 767
imp 5417 89
all 5418
imp 5419 89
= 174 3368
imp 5421 89
all 5422
imp 5423 89
imp 5424 2260
all 5425
all 5426
s 2897
* 5428 5
s 5429
= 639 5430
imp 5431 89
all 5432
imp 5433 89
* 1 5430
+ 5435 132
= 17 5436
imp 5437 89
all 5438
imp 5439 89
imp 5440 89
imp 5434 5441
imp 5442 89
imp 5443 89
imp 5427 5444
imp 5445 89
imp 5446 89
imp 252 5447
imp 5448 89
imp 5449 89
all 5450
imp 5451 89
imp 5452 89
all 5453
imp 5454 89
imp 3395 917
imp 5455 5456
imp 5420 5457
all 5458
s 1583
= 174 5460
imp 5461 89
all 5462
imp 5463 89
imp 5464 2764
all 5465
all 5466
s 3315
* 5468 5
s 5469
= 639 5470
imp 5471 89
all 5472
imp 5473 89
* 1 5470
+ 5475 132
= 17 5476
imp 5477 89
all 5478
imp 5479 89
imp 5480 89
imp 5474 5481
imp 5482 89
imp 5483 89
imp 5467 5484
imp 5485 89
imp 5486 89
imp 252 5487
imp 5488 89
imp 5489 89
all 5490
imp 5491 89
imp 5492 89
all 5493
imp 5494 89
imp 2778 917
imp 5495 5496
imp 4846 5497
all 5498
all 5499
v n15
* 5 5501
s 5502
+ 5503 1
= 5504 278
imp 5505 89
all 5506
imp 5507 89
+ 283 5502
= 132 5509
imp 5510 89
all 5511
imp 5512 89
imp 5513 89
imp 5508 5514
imp 5515 89
imp 271 5516
imp 1170 5517
all 5518
all 5519
imp 5520 1189
imp 5521 89
imp 5522 89
imp 252 5523
imp 5524 89
imp 5525 89
all 5526
imp 5527 89
imp 5528 89
all 5529
imp 5530 89
imp 1001 5517
all 5532
all 5533
imp 5534 1036
imp 5535 89
imp 5536 89
imp 252 5537
imp 5538 89
imp 5539 89
all 5540
imp 5541 89
imp 5542 89
all 5543
imp 5544 89
imp 5545 917
imp 5531 5546
imp 137 5547
all 5548
all 5549
all 5550
spec 1221 589 2073
spec 5551 376 5552
spec 5500 272 5553
spec 5459 927 5554
spec 5416 1 5555
= 1577 132
imp 5557 89
all 5558
imp 5559 89
imp 5560 89
= 2109 5
imp 5562 89
all 5563
imp 5564 89
imp 5565 89
= 7 596
imp 5567 89
all 5568
imp 5569 89
imp 5566 5570
spec 636 272 2073
spec 5571 117 5572
mp 5561 5573 2073
mp 5379 5556 5574
imp 1602 1189
imp 5576 89
imp 5577 89
imp 252 5578
imp 5579 89
imp 5580 89
all 5581
imp 5582 89
imp 5583 89
all 5584
imp 5585 89
= 4149 3992
imp 5587 89
all 5588
imp 5589 89
+ 3997 4147
= 17 5591
imp 5592 89
all 5593
imp 5594 89
imp 5595 89
imp 5590 5596
imp 5597 89
imp 5598 89
imp 5386 5599
imp 5600 89
imp 5601 89
imp 252 5602
imp 5603 89
imp 5604 89
all 5605
imp 5606 89
imp 5607 89
all 5608
imp 5609 89
imp 2863 5610
spec 4220 117 4221
spec 5611 5 5612
mp 5586 5613 2073
mp 5375 5575 5614
mp 3181 5615 2073
mp 5324 5346 5616
spec 3343 1 2073
mp 3181 5618 2073
mp 445 5617 5619
mp 5272 5320 5620
intro 5621
imp 2863 4947
spec 5623 5 2073
mp 5586 5624 2073
mp 5069 5622 5625
mp 89 2073 5626
intro 5627
gen 5628
mp 5261 5266 5629
intro 5630
dne 5631
mp 89 2073 5632
intro 5633
gen 5634
mp 5240 5259 5635
intro 5636
dne 5637
intro 5638
dne 5639
intro 5640
mp 1320 2073 5641
imp 1613 89
all 5643
spec 5264 17 5265
= 1418 17
imp 5646 89
all 5647
imp 5648 89
imp 917 1422
imp 5649 5650
all 5651
spec 925 5 2073
spec 5652 1 5653
spec 923 132 5654
imp 3170 5119
imp 5656 89
imp 5657 89
imp 252 5658
imp 5659 89
imp 5660 89
all 5661
imp 5662 89
imp 5663 89
all 5664
imp 5665 89
= 2109 272
imp 5667 89
all 5668
imp 5669 89
= 4817 3317
imp 5671 89
all 5672
imp 5673 89
+ 3322 272
= 17 5675
imp 5676 89
all 5677
imp 5678 89
imp 5679 89
imp 5674 5680
imp 5681 89
imp 5682 89
imp 3314 5683
imp 5684 89
imp 5685 89
imp 252 5686
imp 5687 89
imp 5688 89
all 5689
imp 5690 89
imp 5691 89
all 5692
imp 5693 89
imp 2863 921
imp 5694 5695
imp 5670 5696
= 2238 589
imp 5698 89
all 5699
imp 5700 89
= 639 3370
imp 5702 89
all 5703
imp 5704 89
+ 3375 132
= 17 5706
imp 5707 89
all 5708
imp 5709 89
imp 5710 89
imp 5705 5711
imp 5712 89
imp 5713 89
imp 3367 5714
imp 5715 89
imp 5716 89
imp 252 5717
imp 5718 89
imp 5719 89
all 5720
imp 5721 89
imp 5722 89
all 5723
imp 5724 89
imp 2924 917
imp 5725 5726
imp 5701 5727
all 5728
= 2742 117
imp 5730 89
all 5731
imp 5732 89
= 174 2244
imp 5734 89
all 5735
imp 5736 89
imp 5737 2764
all 5738
all 5739
* 5460 5
s 5741
= 639 5742
imp 5743 89
all 5744
imp 5745 89
* 1 5742
+ 5747 132
= 17 5748
imp 5749 89
all 5750
imp 5751 89
imp 5752 89
imp 5746 5753
imp 5754 89
imp 5755 89
imp 5740 5756
imp 5757 89
imp 5758 89
imp 252 5759
imp 5760 89
imp 5761 89
all 5762
imp 5763 89
imp 5764 89
all 5765
imp 5766 89
imp 5767 5496
imp 5733 5768
all 5769
all 5770
spec 5551 272 5552
spec 5771 117 5772
spec 5729 5 5773
spec 5697 1 5774
mp 5560 5775 2073
mp 5666 5776 2073
mp 1613 5777 2073
mp 917 5655 5778
spec 443 17 2073
spec 5623 1 2073
mp 1613 5781 2073
mp 1370 5780 5782
intro 5783
mp 445 5779 5784
mp 3145 2073 5785
intro 5786
gen 5787
mp 5644 5645 5788
intro 5789
dne 5790
intro 5791
gen 5792
intro 5793
mp 1321 5642 5794
intro 5795
intro 5796
intro 5797
intro 5798
intro 5799
gen 5800
gen 5801
gen 5802
gen 5803
gen 5804
mp 1333 5238 5805
intro 5806
spec 333 1 2073
= 132 198
imp 5809 89
all 5810
spec 203 117 2073
mp 1377 5812 2073
= 153 17
* 153 198
= 5815 225
* 151 198
* 117 198
= 5817 5818
= 151 117
imp 5819 5820
* 1128 198
= 5822 226
= 1128 5
imp 5823 5824
all 5825
spec 234 153 2073
spec 5826 17 5827
spec 5821 1 5828
= 5290 331
* 151 272
= 5831 1
* 2091 5
* 1785 17
= 5834 1
* 1 272
= 1273 5836
spec 66 132 2073
spec 5837 17 5838
subst 5835 151 4593 5839 2073
* 117 132
* 5 5841
= 1 5834
* 5841 5
* 132 272
* 5845 17
= 5846 1
* 5 132
* 117 5848
* 17 272
* 132 5850
= 5851 1
* 4588 132
* 4593 1
* 17 1418
= 5854 5855
* 153 1
* 117 59
= 5857 5858
all 5859
spec 86 5 2073
spec 5860 117 5861
spec 5856 132 5862
* 153 132
= 5831 5836
refl 5864
law 5866
subst 5865 153 4588 4603 5867
= 1 5831
* 132 70
= 5290 5870
* 3861 1
* 272 59
= 5872 5873
all 5874
spec 86 117 2073
spec 5875 5 5876
spec 5871 132 5877
subst 5869 5864 5849 5878 5867
subst 5852 5864 5853 5868 5879
subst 5852 5853 5842 5863 5880
* 117 3822
* 132 3832
= 5883 1418
spec 5837 5 5838
refl 5882
law 5886
subst 5884 3822 5848 5885 5887
* 5845 1
* 132 1273
= 5889 5890
spec 5875 132 5876
spec 5891 5 5892
subst 5847 5882 5849 5888 5893
subst 5847 5849 5842 5881 5894
= 5834 1369
spec 5837 117 5838
refl 5833
law 5898
subst 5896 2091 5841 5897 5899
subst 5835 5844 5842 5895 5900
subst 5843 5833 5842 5901 5899
subst 5832 5853 5842 5863 5868
subst 5832 5842 5833 5902 5903
subst 5832 5833 4593 5840 5904
subst 5830 132 198 2073 5905
mp 5816 5829 5906
mp 5814 2073 5907
intro 5908
gen 5909
mp 5811 5813 5910
intro 5911
dne 5912
mp 914 5808 5913
intro 5914
mp 335 2073 5915
intro 5916
gen 5917
mp 1228 2073 5918
intro 5919
dne 5920
intro 5921
intro 5922
gen 5923
gen 5924
gen 5925
mp 1234 5807 5926
intro 5927
spec 5264 1 5265
= 1418 117
imp 5930 89
all 5931
imp 5932 89
= 4817 1288
imp 5934 89
all 5935
imp 5936 89
+ 1293 272
= 17 5938
imp 5939 89
all 5940
imp 5941 89
imp 5942 89
imp 5937 5943
imp 5944 89
imp 5945 89
imp 4935 5946
imp 5947 89
imp 5948 89
imp 252 5949
imp 5950 89
imp 5951 89
all 5952
imp 5953 89
imp 5954 89
all 5955
imp 5956 89
s 4232
+ 5958 1
= 5959 1288
imp 5960 89
all 5961
imp 5962 89
+ 1293 4232
= 17 5964
imp 5965 89
all 5966
imp 5967 89
imp 5968 89
imp 5963 5969
imp 5970 89
imp 5971 89
imp 4935 5972
imp 5973 89
imp 5974 89
imp 252 5975
imp 5976 89
imp 5977 89
all 5978
imp 5979 89
imp 5980 89
all 5981
imp 5982 89
s 4299
+ 5984 1
= 5985 2899
imp 5986 89
all 5987
imp 5988 89
+ 2904 4299
= 17 5990
imp 5991 89
all 5992
imp 5993 89
imp 5994 89
imp 5989 5995
imp 5996 89
imp 5997 89
imp 4976 5998
imp 5999 89
imp 6000 89
imp 252 6001
imp 6002 89
imp 6003 89
all 6004
imp 6005 89
imp 6006 89
all 6007
imp 6008 89
imp 4987 3923
imp 6009 6010
imp 3311 2260
all 6012
all 6013
= 639 3317
imp 6015 89
all 6016
imp 6017 89
+ 3322 132
= 17 6019
imp 6020 89
all 6021
imp 6022 89
imp 6023 89
imp 6018 6024
imp 6025 89
imp 6026 89
imp 6014 6027
imp 6028 89
imp 6029 89
imp 252 6030
imp 6031 89
imp 6032 89
all 6033
imp 6034 89
imp 6035 89
all 6036
imp 6037 89
imp 6014 3331
imp 6039 89
imp 6040 89
imp 252 6041
imp 6042 89
imp 6043 89
all 6044
imp 6045 89
imp 6046 89
all 6047
imp 6048 89
imp 6049 109
imp 6038 6050
all 6051
imp 2767 1072
imp 6053 89
imp 6054 89
imp 252 6055
imp 6056 89
imp 6057 89
all 6058
imp 6059 89
imp 6060 89
all 6061
imp 6062 89
imp 2778 109
imp 6063 6064
all 6065
all 6066
spec 1088 589 2073
spec 6067 132 6068
spec 6052 331 6069
spec 6011 17 6070
imp 588 2131
all 6072
all 6073
= 5985 3095
imp 6075 89
all 6076
imp 6077 89
+ 3100 4299
= 17 6079
imp 6080 89
all 6081
imp 6082 89
imp 6083 89
imp 6078 6084
imp 6085 89
imp 6086 89
imp 6074 6087
imp 6088 89
imp 6089 89
imp 252 6090
imp 6091 89
imp 6092 89
all 6093
imp 6094 89
imp 6095 89
all 6096
imp 6097 89
+ 1583 596
= 174 6099
imp 6100 89
all 6101
imp 6102 89
imp 6103 2131
all 6104
all 6105
* 596 117
s 6107
+ 6108 1
+ 800 272
s 6110
* 6111 5
s 6112
= 6109 6113
imp 6114 89
all 6115
imp 6116 89
* 1 6113
+ 6118 6107
= 17 6119
imp 6120 89
all 6121
imp 6122 89
imp 6123 89
imp 6117 6124
imp 6125 89
imp 6126 89
imp 6106 6127
imp 6128 89
imp 6129 89
imp 252 6130
imp 6131 89
imp 6132 89
all 6133
imp 6134 89
imp 6135 89
all 6136
imp 6137 89
imp 2195 6138
+ 2115 589
= 174 6140
imp 6141 89
all 6142
imp 6143 89
imp 6144 2260
all 6145
all 6146
* 767 117
s 6148
+ 6149 1
+ 1239 132
s 6151
* 6152 5
s 6153
= 6150 6154
imp 6155 89
all 6156
imp 6157 89
* 1 6154
+ 6159 6148
= 17 6160
imp 6161 89
all 6162
imp 6163 89
imp 6164 89
imp 6158 6165
imp 6166 89
imp 6167 89
imp 6147 6168
imp 6169 89
imp 6170 89
imp 252 6171
imp 6172 89
imp 6173 89
all 6174
imp 6175 89
imp 6176 89
all 6177
imp 6178 89
imp 4188 6179
all 6180
= 4828 2899
imp 6182 89
all 6183
imp 6184 89
+ 2904 589
= 17 6186
imp 6187 89
all 6188
imp 6189 89
imp 6190 89
imp 6185 6191
imp 6192 89
imp 6193 89
imp 3170 6194
imp 6195 89
imp 6196 89
imp 252 6197
imp 6198 89
imp 6199 89
all 6200
imp 6201 89
imp 6202 89
all 6203
imp 6204 89
imp 760 2764
all 6206
all 6207
imp 6208 854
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
+ 2244 589
= 174 6220
imp 6221 89
all 6222
imp 6223 89
imp 6224 2764
all 6225
all 6226
+ 1583 132
s 6228
* 6229 5
s 6230
= 1130 6231
imp 6232 89
all 6233
imp 6234 89
* 1 6231
+ 6236 1128
= 17 6237
imp 6238 89
all 6239
imp 6240 89
imp 6241 89
imp 6235 6242
imp 6243 89
imp 6244 89
imp 6227 6245
imp 6246 89
imp 6247 89
imp 252 6248
imp 6249 89
imp 6250 89
all 6251
imp 6252 89
imp 6253 89
all 6254
imp 6255 89
imp 6219 6256
all 6257
all 6258
imp 3342 6259
imp 760 5517
all 6261
all 6262
imp 6263 854
imp 6264 89
imp 6265 89
imp 252 6266
imp 6267 89
imp 6268 89
all 6269
imp 6270 89
imp 6271 89
all 6272
imp 6273 89
imp 1124 5517
all 6275
all 6276
imp 6277 1148
imp 6278 89
imp 6279 89
imp 252 6280
imp 6281 89
imp 6282 89
all 6283
imp 6284 89
imp 6285 89
all 6286
imp 6287 89
imp 6274 6288
all 6289
all 6290
imp 4188 6291
all 6292
spec 1165 589 2073
spec 6293 272 6294
spec 6260 117 6295
mp 6205 6296 2073
spec 6181 5 6297
spec 6139 1 6298
mp 5254 6299 2073
subst 6098 552 132 2073 6300
mp 5983 6071 6301
mp 5957 6302 2073
= 331 331
= 1418 3822
imp 6305 89
spec 6306 1 2073
mp 6304 6307 3910
intro 6308
subst 1277 331 17 6303 6309
mp 5933 2073 6310
intro 6311
gen 6312
mp 5256 5929 6313
intro 6314
dne 6315
mp 335 2073 6316
intro 6317
gen 6318
mp 136 2073 6319
intro 6320
dne 6321
intro 6322
intro 6323
intro 6324
gen 6325
gen 6326
gen 6327
gen 6328
gen 6329
mp 1222 5928 6330
intro 6331
imp 870 1105
all 6333
all 6334
imp 6335 986
imp 6336 89
imp 6337 89
imp 252 6338
imp 6339 89
imp 6340 89
all 6341
imp 6342 89
imp 6343 89
all 6344
imp 6345 89
+ 767 866
= 174 6347
imp 6348 89
all 6349
imp 6350 89
imp 6351 1105
all 6352
all 6353
+ 589 638
s 6355
* 6356 5
s 6357
= 1130 6358
imp 6359 89
all 6360
imp 6361 89
* 1 6358
+ 6363 1128
= 17 6364
imp 6365 89
all 6366
imp 6367 89
imp 6368 89
imp 6362 6369
imp 6370 89
imp 6371 89
imp 6354 6372
imp 6373 89
imp 6374 89
imp 252 6375
imp 6376 89
imp 6377 89
all 6378
imp 6379 89
imp 6380 89
all 6381
imp 6382 89
imp 6346 6383
all 6384
imp 1161 6385
all 6386
+ 596 0
= 174 6388
imp 6389 89
all 6390
imp 6391 89
imp 6392 1017
all 6393
all 6394
s 2091
+ 6396 1
+ 272 0
s 6398
* 6399 5
s 6400
= 6397 6401
imp 6402 89
all 6403
imp 6404 89
* 1 6401
+ 6406 2091
= 17 6407
imp 6408 89
all 6409
imp 6410 89
imp 6411 89
imp 6405 6412
imp 6413 89
imp 6414 89
imp 6395 6415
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
imp 3087 6426
all 6427
ind 1161
+ 767 0
= 174 6430
imp 6431 89
all 6432
imp 6433 89
imp 6434 1105
all 6435
all 6436
+ 589 0
s 6438
* 6439 5
s 6440
= 742 6441
imp 6442 89
all 6443
imp 6444 89
* 1 6441
+ 6446 117
= 17 6447
imp 6448 89
all 6449
imp 6450 89
imp 6451 89
imp 6445 6452
imp 6453 89
imp 6454 89
imp 6437 6455
imp 6456 89
imp 6457 89
imp 252 6458
imp 6459 89
imp 6460 89
all 6461
imp 6462 89
imp 6463 89
all 6464
imp 6465 89
= 1 69
= 70 17
imp 3648 970
spec 972 117 2073
spec 6469 1 6470
mp 3087 6471 2073
subst 2660 1 51 6472 2669
spec 53 5 2073
subst 6468 51 1 6473 6474
refl 59
law 6476
subst 6467 59 5 6475 6477
imp 588 1105
all 6479
all 6480
= 4817 3095
imp 6482 89
all 6483
imp 6484 89
+ 3100 272
= 17 6486
imp 6487 89
all 6488
imp 6489 89
imp 6490 89
imp 6485 6491
imp 6492 89
imp 6493 89
imp 6481 6494
imp 6495 89
imp 6496 89
imp 252 6497
imp 6498 89
imp 6499 89
all 6500
imp 6501 89
imp 6502 89
all 6503
imp 6504 89
+ 17 0
= 1 4783
add0 17
law 6508
refl 6506
law 6510
subst 6507 6506 17 6509 6511
subst 6505 17 6506 6512 2073
subst 6466 5 59 6478 6513
intro 6514
gen 6515
mp 6428 6429 6516
= 5 5836
imp 6518 89
imp 1269 6519
imp 6520 89
imp 6521 89
all 6522
imp 4105 1255
all 6524
all 6525
= 742 4114
imp 6527 89
all 6528
imp 6529 89
+ 4119 117
= 17 6531
imp 6532 89
all 6533
imp 6534 89
imp 6535 89
imp 6530 6536
imp 6537 89
imp 6538 89
imp 6526 6539
imp 6540 89
imp 6541 89
imp 252 6542
imp 6543 89
imp 6544 89
all 6545
imp 6546 89
imp 6547 89
all 6548
imp 6549 89
= 5 4140
imp 6551 89
imp 1613 6552
imp 6553 89
imp 6554 89
all 6555
imp 6556 89
imp 6550 6557
imp 870 1599
all 6559
all 6560
imp 6561 986
imp 6562 89
imp 6563 89
imp 252 6564
imp 6565 89
imp 6566 89
all 6567
imp 6568 89
imp 6569 89
all 6570
imp 6571 89
= 5 4244
imp 6573 89
imp 2195 6574
imp 6575 89
imp 6576 89
all 6577
imp 6578 89
imp 6572 6579
all 6580
spec 1058 132 2073
spec 6581 5 6582
spec 6558 1 6583
mp 6346 6584 2073
+ 800 1286
= 174 6586
imp 6587 89
all 6588
imp 6589 89
imp 6590 1255
all 6591
all 6592
+ 596 640
s 6594
* 6595 5
s 6596
= 4542 6597
imp 6598 89
all 6599
imp 6600 89
* 1 6597
+ 6602 4540
= 17 6603
imp 6604 89
all 6605
imp 6606 89
imp 6607 89
imp 6601 6608
imp 6609 89
imp 6610 89
imp 6593 6611
imp 6612 89
imp 6613 89
imp 252 6614
imp 6615 89
imp 6616 89
all 6617
imp 6618 89
imp 6619 89
all 6620
imp 6621 89
+ 1239 2897
= 174 6623
imp 6624 89
all 6625
imp 6626 89
imp 6627 1599
all 6628
all 6629
s 6347
* 6631 5
s 6632
= 742 6633
imp 6634 89
all 6635
imp 6636 89
* 1 6633
+ 6638 117
= 17 6639
imp 6640 89
all 6641
imp 6642 89
imp 6643 89
imp 6637 6644
imp 6645 89
imp 6646 89
imp 6630 6647
imp 6648 89
imp 6649 89
imp 252 6650
imp 6651 89
imp 6652 89
all 6653
imp 6654 89
imp 6655 89
all 6656
imp 6657 89
* 331 272
* 3822 589
= 6660 1
* 117 5836
* 132 927
= 6663 1418
subst 1742 5 5836 2073 2516
refl 6662
law 6666
subst 6664 5836 5 6665 6667
* 1 874
= 1 6663
= 6663 1
* 1048 272
* 5848 1
* 5 1418
= 6673 6674
spec 85 117 4254
spec 6675 272 6676
= 6660 4140
spec 4601 1 4602
refl 6659
law 6680
subst 6678 331 1048 6679 6681
= 1 6660
* 3822 1
* 132 59
= 6684 6685
spec 5875 1 5876
spec 6686 272 6687
subst 6683 6659 6662 6688 6681
subst 6671 6659 6672 6682 6689
subst 6671 6672 6669 6677 6690
subst 6670 6662 6669 6691 6667
subst 6661 6672 6669 6677 6682
subst 6661 6669 6662 6692 6693
subst 6661 6662 153 6668 6694
imp 588 1599
all 6696
all 6697
* 4299 800
s 6699
+ 6700 1
= 6701 3095
imp 6702 89
all 6703
imp 6704 89
+ 3100 6699
= 17 6706
imp 6707 89
all 6708
imp 6709 89
imp 6710 89
imp 6705 6711
imp 6712 89
imp 6713 89
imp 6698 6714
imp 6715 89
imp 6716 89
imp 252 6717
imp 6718 89
imp 6719 89
all 6720
imp 6721 89
imp 6722 89
all 6723
imp 6724 89
s 138
+ 132 173
+ 272 117
s 6728
= 6729 1
+ 17 132
+ 51 6731
+ 272 376
= 1 6733
= 6733 1
+ 51 17
+ 132 6736
+ 272 4740
= 6738 1
+ 51 138
+ 51 6728
= 6741 309
+ 1 272
= 1334 6743
spec 15 132 2073
spec 6744 17 6745
refl 6740
law 6747
subst 6742 138 6731 6746 6748
+ 272 309
+ 51 1334
= 6750 6751
+ 589 8
+ 5 1577
= 6753 6754
all 6755
spec 34 132 2073
spec 6756 51 6757
spec 6752 17 6758
subst 6739 6740 6732 6749 6759
= 6733 1334
= 376 1
+ 17 51
+ 1 117
= 118 6764
spec 15 17 2073
spec 6765 51 6766
= 1 4775
= 4775 1
s 6506
= 4784 198
refl 6770
law 6772
subst 6771 6506 17 6509 6773
addS 17 0
law 6775
subst 6769 6770 173 6774 6776
refl 6763
law 6778
subst 6768 6763 173 6777 6779
subst 6762 6763 6736 6767 6780
refl 6727
law 6782
subst 6761 173 6736 6781 6783
subst 6735 6737 6732 6760 6784
subst 6734 6727 6732 6785 6783
+ 6731 51
+ 117 272
+ 6788 51
= 6789 1
+ 17 4742
+ 117 309
+ 51 118
= 6792 6793
+ 132 8
+ 5 133
= 6795 6796
all 6797
spec 34 17 2073
spec 6798 51 6799
spec 6794 132 6800
+ 17 4780
+ 272 51
+ 117 6803
= 6804 118
spec 6744 51 6745
refl 6802
law 6807
subst 6805 4780 4742 6806 6808
+ 6788 1
+ 117 1334
= 6810 6811
+ 132 5
+ 6813 1
= 6814 6795
all 6815
spec 23 17 2073
spec 6816 132 6817
spec 6812 51 6818
subst 6790 6802 6791 6809 6819
subst 6790 6791 6732 6801 6820
s 6731
= 1 6789
+ 6731 0
s 6824
+ 6788 0
s 6826
= 6827 198
add0 6731
law 6829
refl 6825
law 6831
subst 6828 6824 6731 6830 6832
addS 6731 0
law 6834
subst 6790 6825 6822 6833 6835
refl 6787
law 6837
subst 6823 6787 6822 6836 6838
= 6729 198
refl 6726
law 6841
subst 6840 138 6731 6746 6842
subst 6730 6822 6787 6839 6843
subst 6730 6787 6732 6821 6844
subst 6730 6732 6727 6786 6845
+ 800 596
= 174 6847
imp 6848 89
all 6849
imp 6850 89
imp 6851 1255
all 6852
all 6853
+ 596 272
s 6855
* 6856 5
s 6857
= 5959 6858
imp 6859 89
all 6860
imp 6861 89
* 1 6858
+ 6863 4232
= 17 6864
imp 6865 89
all 6866
imp 6867 89
imp 6868 89
imp 6862 6869
imp 6870 89
imp 6871 89
imp 6854 6872
imp 6873 89
imp 6874 89
imp 252 6875
imp 6876 89
imp 6877 89
all 6878
imp 6879 89
imp 6880 89
all 6881
imp 6882 89
+ 1239 767
= 174 6884
imp 6885 89
all 6886
imp 6887 89
imp 6888 1599
all 6889
all 6890
s 1120
* 6892 5
s 6893
= 742 6894
imp 6895 89
all 6896
imp 6897 89
* 1 6894
+ 6899 117
= 17 6900
imp 6901 89
all 6902
imp 6903 89
imp 6904 89
imp 6898 6905
imp 6906 89
imp 6907 89
imp 6891 6908
imp 6909 89
imp 6910 89
imp 252 6911
imp 6912 89
imp 6913 89
all 6914
imp 6915 89
imp 6916 89
all 6917
imp 6918 89
s 6884
= 174 6920
imp 6921 89
all 6922
imp 6923 89
imp 6924 1599
all 6925
all 6926
s 6892
* 6928 5
s 6929
= 4111 6930
imp 6931 89
all 6932
imp 6933 89
* 1 6930
+ 6935 4109
= 17 6936
imp 6937 89
all 6938
imp 6939 89
imp 6940 89
imp 6934 6941
imp 6942 89
imp 6943 89
imp 6927 6944
imp 6945 89
imp 6946 89
imp 252 6947
imp 6948 89
imp 6949 89
all 6950
imp 6951 89
imp 6952 89
all 6953
imp 6954 89
imp 6919 6955
imp 870 2131
all 6957
all 6958
= 4149 879
imp 6960 89
all 6961
imp 6962 89
+ 884 4147
= 17 6964
imp 6965 89
all 6966
imp 6967 89
imp 6968 89
imp 6963 6969
imp 6970 89
imp 6971 89
imp 6959 6972
imp 6973 89
imp 6974 89
imp 252 6975
imp 6976 89
imp 6977 89
all 6978
imp 6979 89
imp 6980 89
all 6981
imp 6982 89
imp 3015 6983
all 6984
spec 907 272 2073
spec 6985 138 6986
spec 6956 331 6987
= 6109 6894
imp 6989 89
all 6990
imp 6991 89
+ 6899 6107
= 17 6993
imp 6994 89
all 6995
imp 6996 89
imp 6997 89
imp 6992 6998
imp 6999 89
imp 7000 89
imp 6891 7001
imp 7002 89
imp 7003 89
imp 252 7004
imp 7005 89
imp 7006 89
all 7007
imp 7008 89
imp 7009 89
all 7010
imp 7011 89
imp 1613 7012
spec 7013 1 2073
mp 1269 7014 2073
mp 6883 6988 7015
subst 6725 6726 6727 6846 7016
subst 6658 6659 153 6695 7017
intro 7018
mp 6518 2073 2073
intro 7020
intro 7021
mp 6520 2073 7022
intro 7023
dne 7024
mp 6518 7019 7025
intro 7026
mp 1269 2073 2073
intro 7028
intro 7029
mp 6520 2073 7030
intro 7031
dne 7032
mp 1269 7027 7033
intro 7034
mp 6521 7035 2073
mp 6622 2073 7036
intro 7037
gen 7038
mp 6523 6585 7039
intro 7040
dne 7041
intro 7042
gen 7043
intro 7044
gen 7045
mp 6387 6517 7046
intro 7047
gen 7048
gen 7049
gen 7050
mp 1166 6332 7051
intro 7052
imp 4105 1017
all 7054
all 7055
= 639 4114
imp 7057 89
all 7058
imp 7059 89
+ 4119 132
= 17 7061
imp 7062 89
all 7063
imp 7064 89
imp 7065 89
imp 7060 7066
imp 7067 89
imp 7068 89
imp 7056 7069
imp 7070 89
imp 7071 89
imp 252 7072
imp 7073 89
imp 7074 89
all 7075
imp 7076 89
imp 7077 89
all 7078
imp 7079 89
imp 7056 6539
imp 7081 89
imp 7082 89
imp 252 7083
imp 7084 89
imp 7085 89
all 7086
imp 7087 89
imp 7088 89
all 7089
imp 7090 89
imp 7091 109
imp 7080 7092
all 7093
all 7094
imp 1087 7095
all 7096
= 639 239
imp 7098 89
all 7099
imp 7100 89
+ 244 132
= 17 7102
imp 7103 89
all 7104
imp 7105 89
imp 7106 89
imp 7101 7107
imp 7108 89
imp 7109 89
imp 3062 7110
imp 7111 89
imp 7112 89
imp 252 7113
imp 7114 89
imp 7115 89
all 7116
imp 7117 89
imp 7118 89
all 7119
imp 7120 89
imp 3073 109
imp 7121 7122
all 7123
all 7124
ind 1087
mp 3073 3090 2073
subst 2660 1 51 7127 2669
spec 3088 5 3089
mp 7121 7129 2073
subst 2656 51 1 7128 7130
intro 7131
intro 7132
gen 7133
gen 7134
mp 7125 7126 7135
= 17 4600
imp 7137 89
imp 1530 7138
imp 7139 89
imp 7140 89
all 7141
imp 4041 1105
all 7143
all 7144
imp 7145 4061
imp 7146 89
imp 7147 89
imp 252 7148
imp 7149 89
imp 7150 89
all 7151
imp 7152 89
imp 7153 89
all 7154
imp 7155 89
imp 1313 6519
imp 7157 89
imp 7158 89
all 7159
imp 7160 89
imp 7156 7161
imp 870 1255
all 7163
all 7164
imp 7165 986
imp 7166 89
imp 7167 89
imp 252 7168
imp 7169 89
imp 7170 89
all 7171
imp 7172 89
imp 7173 89
all 7174
imp 7175 89
imp 1664 6552
imp 7177 89
imp 7178 89
all 7179
imp 7180 89
imp 7176 7181
all 7182
spec 1058 117 2073
spec 7183 17 7184
spec 7162 5 7185
mp 7080 7186 2073
= 17 5836
imp 7188 89
imp 1313 7189
imp 7190 89
imp 7191 89
all 7192
= 639 4047
imp 7194 89
all 7195
imp 7196 89
+ 4052 132
= 17 7198
imp 7199 89
all 7200
imp 7201 89
imp 7202 89
imp 7197 7203
imp 7204 89
imp 7205 89
imp 7145 7206
imp 7207 89
imp 7208 89
imp 252 7209
imp 7210 89
imp 7211 89
all 7212
imp 7213 89
imp 7214 89
all 7215
imp 7216 89
imp 3986 1255
all 7218
all 7219
imp 7220 4006
imp 7221 89
imp 7222 89
imp 252 7223
imp 7224 89
imp 7225 89
all 7226
imp 7227 89
imp 7228 89
all 7229
imp 7230 89
imp 3181 6552
imp 7232 89
imp 7233 89
all 7234
imp 7235 89
imp 7231 7236
spec 6581 117 6582
spec 7237 5 7238
mp 7217 7239 2073
= 117 17
= 132 1
* 17 589
= 7243 1
mp 7188 2073 2073
intro 7245
intro 7246
mp 7190 2073 7247
intro 7248
dne 7249
refl 17
law 7251
subst 1510 17 5836 7250 7252
= 7243 4140
imp 1285 5093
imp 7255 89
imp 7256 89
imp 252 7257
imp 7258 89
imp 7259 89
all 7260
imp 7261 89
imp 7262 89
all 7263
imp 7264 89
= 4817 2899
imp 7266 89
all 7267
imp 7268 89
+ 2904 272
= 17 7270
imp 7271 89
all 7272
imp 7273 89
imp 7274 89
imp 7269 7275
imp 7276 89
imp 7277 89
imp 3170 7278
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
imp 3181 2656
imp 7289 7290
imp 3314 6027
imp 7292 89
imp 7293 89
imp 252 7294
imp 7295 89
imp 7296 89
all 7297
imp 7298 89
imp 7299 89
all 7300
imp 7301 89
imp 3342 109
imp 7302 7303
all 7304
spec 7305 5 2073
spec 7291 1 7306
= 117 273
imp 7308 89
imp 7265 7309
mp 7265 2073 2073
intro 7311
intro 7312
mp 7310 2073 7313
intro 7314
dne 7315
mp 7265 7307 7316
mp 1313 2073 2073
intro 7318
intro 7319
mp 7190 2073 7320
intro 7321
dne 7322
mp 1313 7317 7323
refl 273
law 7325
subst 7254 5 1 7324 7326
subst 7244 5836 17 7253 7327
mp 7308 2073 2073
intro 7329
intro 7330
mp 7310 2073 7331
intro 7332
dne 7333
subst 7242 273 17 7328 7334
mp 7241 2073 7335
intro 7336
gen 7337
mp 7193 7240 7338
intro 7339
dne 7340
mp 37 2073 7341
intro 7342
gen 7343
mp 7142 7187 7344
intro 7345
dne 7346
intro 7347
intro 7348
gen 7349
gen 7350
intro 7351
gen 7352
mp 7097 7136 7353
gen 7354
mp 1089 7053 7355
intro 7356
imp 7142 89
= 117 5836
imp 7359 89
imp 1313 7360
imp 7361 89
imp 7362 89
all 7363
imp 7364 89
* 640 17
s 7366
= 7 7367
imp 7368 89
all 7369
imp 7370 89
* 1 7367
+ 7372 5
= 117 7373
imp 7374 89
all 7375
imp 7376 89
imp 7377 89
imp 7371 7378
imp 7379 89
imp 7380 89
all 7381
= 272 264
imp 7383 89
all 7384
imp 7385 89
imp 7386 89
imp 262 7387
imp 7388 89
imp 7389 89
all 7390
imp 7391 89
all 7392
spec 413 5 2073
spec 7393 1 7394
spec 411 117 7395
= 132 4140
imp 7397 89
imp 3181 7398
imp 7399 89
imp 7400 89
all 7401
imp 7402 89
spec 7401 1 2073
= 132 245
imp 7405 89
all 7406
imp 7407 89
imp 7408 89
imp 243 7409
imp 7410 89
= 589 264
imp 7412 89
all 7413
imp 7414 89
imp 7415 89
imp 262 7416
imp 7417 89
= 589 1097
imp 7419 89
all 7420
imp 7421 89
imp 7422 89
imp 1096 7423
imp 7424 89
imp 7418 7425
imp 1170 7426
all 7427
all 7428
= 174 1175
imp 7430 89
all 7431
imp 7432 89
+ 1180 17
= 132 7434
imp 7435 89
all 7436
imp 7437 89
imp 7438 89
imp 7433 7439
imp 7440 89
imp 7441 89
imp 7429 7442
imp 7443 89
imp 7444 89
imp 7411 7445
imp 7446 89
imp 7447 89
all 7448
imp 7449 89
spec 1311 17 2073
= 237 3767
imp 7452 89
all 7453
imp 7454 89
* 1 3767
+ 7456 51
= 117 7457
imp 7458 89
all 7459
imp 7460 89
imp 7461 89
imp 7455 7462
imp 7463 89
* 276 132
s 7465
= 1004 7466
imp 7467 89
all 7468
imp 7469 89
* 1 7466
+ 7471 1002
= 272 7472
imp 7473 89
all 7474
imp 7475 89
imp 7476 89
imp 7470 7477
imp 7478 89
imp 824 7479
imp 1001 7480
all 7481
all 7482
imp 7483 7381
imp 7484 89
imp 7485 89
imp 7464 7486
imp 7487 89
spec 7448 5 2073
mp 7464 2073 2073
= 742 2897
imp 7491 89
all 7492
imp 7493 89
= 7 461
imp 7495 89
all 7496
imp 7497 89
* 1 461
+ 7499 5
= 589 7500
imp 7501 89
all 7502
imp 7503 89
imp 7504 89
imp 7498 7505
imp 7506 89
s 376
* 7508 272
s 7509
= 1092 7510
imp 7511 89
all 7512
imp 7513 89
* 1 7510
+ 7515 1090
= 589 7516
imp 7517 89
all 7518
imp 7519 89
imp 7520 89
imp 7514 7521
imp 7522 89
imp 7507 7523
imp 7494 7524
* 276 589
s 7526
= 1242 7527
imp 7528 89
all 7529
imp 7530 89
* 1 7527
+ 7532 1240
= 596 7533
imp 7534 89
all 7535
imp 7536 89
imp 7537 89
imp 7531 7538
imp 7539 89
imp 605 7540
imp 3986 7541
all 7542
spec 7543 5 2073
spec 7525 1 7544
= 2109 1286
imp 7546 89
all 7547
imp 7548 89
= 742 767
imp 7550 89
all 7551
imp 7552 89
= 2238 5
imp 7554 89
all 7555
imp 7556 89
imp 7557 3617
imp 7553 7558
= 639 17
imp 7560 89
all 7561
imp 7562 89
= 639 5
imp 7564 89
all 7565
imp 7566 89
imp 113 7567
imp 7563 7568
all 7569
spec 130 6 2073
spec 7570 589 7571
spec 7559 866 7572
mp 1001 7573 2073
spec 107 589 2073
mp 7549 7574 7575
mp 4105 7545 7576
mp 824 7577 2073
intro 7578
intro 7579
gen 7580
gen 7581
mp 7483 2073 7582
mp 7380 7583 2073
intro 7584
mp 7485 7490 7585
intro 7586
mp 7488 7489 7587
intro 7588
mp 7450 7451 7589
intro 7590
mp 1313 2073 7591
* 4112 17
s 7593
= 929 7594
imp 7595 89
all 7596
imp 7597 89
* 1 7594
+ 7599 927
= 117 7600
imp 7601 89
all 7602
imp 7603 89
imp 7604 89
imp 7598 7605
imp 7606 89
= 639 7594
imp 7608 89
all 7609
imp 7610 89
+ 7599 132
= 117 7612
imp 7613 89
all 7614
imp 7615 89
imp 7616 89
imp 7611 7617
imp 7618 89
* 4045 117
s 7620
= 4817 7621
imp 7622 89
all 7623
imp 7624 89
* 1 7621
+ 7626 272
= 132 7627
imp 7628 89
all 7629
imp 7630 89
imp 7631 89
imp 7625 7632
imp 7633 89
= 7 7621
imp 7635 89
all 7636
imp 7637 89
+ 7626 5
= 132 7639
imp 7640 89
all 7641
imp 7642 89
imp 7643 89
imp 7638 7644
imp 7645 89
imp 7646 7242
imp 7634 7647
* 3990 132
s 7649
= 174 7650
imp 7651 89
all 7652
imp 7653 89
* 1 7650
+ 7655 17
= 272 7656
imp 7657 89
all 7658
imp 7659 89
imp 7660 89
imp 7654 7661
imp 7662 89
= 7 7650
imp 7664 89
all 7665
imp 7666 89
+ 7655 5
= 272 7668
imp 7669 89
all 7670
imp 7671 89
imp 7672 89
imp 7667 7673
imp 7674 89
imp 7675 109
imp 7663 7676
all 7677
= 174 461
imp 7679 89
all 7680
imp 7681 89
+ 7499 17
= 589 7683
imp 7684 89
all 7685
imp 7686 89
imp 7687 89
imp 7682 7688
imp 7689 89
imp 7507 109
imp 7690 7691
all 7692
all 7693
= 596 539
imp 7695 89
all 7696
imp 7697 89
imp 7698 89
imp 537 7699
imp 7700 89
= 596 694
imp 7702 89
all 7703
imp 7704 89
imp 7705 89
imp 693 7706
imp 7707 89
imp 7708 109
imp 7701 7709
all 7710
all 7711
all 7712
spec 707 17 2073
spec 7713 5 7714
spec 7694 638 7715
spec 7678 117 7716
spec 7648 5836 7717
mp 7619 7718 2073
= 4817 640
imp 7720 89
all 7721
imp 7722 89
= 4828 866
imp 7724 89
all 7725
imp 7726 89
* 866 117
s 7728
= 7 7729
imp 7730 89
all 7731
imp 7732 89
* 1 7729
+ 7734 5
= 132 7735
imp 7736 89
all 7737
imp 7738 89
imp 7739 89
imp 7733 7740
imp 7741 89
= 837 7621
imp 7743 89
all 7744
imp 7745 89
+ 7626 835
= 132 7747
imp 7748 89
all 7749
imp 7750 89
imp 7751 89
imp 7746 7752
imp 7753 89
imp 7742 7754
imp 7727 7755
imp 4105 7480
all 7757
spec 7758 132 2073
spec 7756 1 7759
spec 97 638 2073
mp 7723 7760 7761
mp 7380 7762 2073
mp 7607 7719 7763
mp 7359 7592 7764
intro 7765
mp 7362 7404 7766
intro 7767
mp 7403 2073 7768
intro 7769
gen 7770
mp 7382 7396 7771
intro 7772
dne 7773
intro 7774
mp 985 2073 2073
intro 7776
intro 7777
mp 987 2073 7778
intro 7779
dne 7780
mp 985 7775 7781
intro 7782
mp 873 2073 2073
intro 7784
intro 7785
mp 987 2073 7786
intro 7787
dne 7788
mp 873 7783 7789
intro 7790
mp 988 2073 2073
intro 7792
intro 7793
mp 990 2073 7794
intro 7795
dne 7796
mp 988 7791 7797
intro 7798
mp 252 2073 2073
intro 7800
intro 7801
mp 990 2073 7802
intro 7803
dne 7804
mp 252 7799 7805
intro 7806
mp 991 7807 2073
mp 7365 2073 7808
intro 7809
gen 7810
mp 993 2073 7811
intro 7812
dne 7813
mp 7358 2073 7814
intro 7815
gen 7816
mp 996 2073 7817
intro 7818
dne 7819
intro 7820
gen 7821
gen 7822
gen 7823
mp 1059 7357 7824
intro 7825
= 5 51
= 17 51
= 639 3767
imp 7829 89
all 7830
imp 7831 89
+ 7456 132
= 117 7833
imp 7834 89
all 7835
imp 7836 89
imp 7837 89
imp 7832 7838
imp 7839 89
= 7 3767
imp 7841 89
all 7842
imp 7843 89
+ 7456 5
= 117 7845
imp 7846 89
all 7847
imp 7848 89
imp 7849 89
imp 7844 7850
imp 7851 89
= 117 1
imp 7852 7853
imp 7840 7854
= 174 3845
imp 7856 89
all 7857
imp 7858 89
* 1 3845
+ 7860 17
= 132 7861
imp 7862 89
all 7863
imp 7864 89
imp 7865 89
imp 7859 7866
imp 7867 89
= 7 3845
imp 7869 89
all 7870
imp 7871 89
+ 7860 5
= 132 7873
imp 7874 89
all 7875
imp 7876 89
imp 7877 89
imp 7872 7878
imp 7879 89
imp 7880 109
imp 7868 7881
all 7882
= 589 539
imp 7884 89
all 7885
imp 7886 89
imp 7887 89
imp 537 7888
imp 7889 89
= 589 694
imp 7891 89
all 7892
imp 7893 89
imp 7894 89
imp 693 7895
imp 7896 89
imp 7897 109
imp 7890 7898
all 7899
all 7900
all 7901
spec 707 5 2073
spec 7902 1 7903
spec 705 0 7904
spec 7883 17 7905
spec 7855 51 7906
mp 957 7907 2073
mp 252 7908 2073
intro 7909
mp 957 2073 2073
intro 7911
intro 7912
mp 959 2073 7913
intro 7914
dne 7915
mp 957 7910 7916
intro 7917
mp 945 2073 2073
intro 7919
intro 7920
mp 959 2073 7921
intro 7922
dne 7923
mp 945 7918 7924
intro 7925
mp 960 2073 2073
intro 7927
intro 7928
mp 962 2073 7929
intro 7930
dne 7931
mp 960 7926 7932
intro 7933
mp 962 2073 7802
intro 7935
dne 7936
mp 252 7934 7937
intro 7938
mp 963 7939 2073
mp 7828 2073 7940
intro 7941
gen 7942
mp 965 2073 7943
intro 7944
dne 7945
mp 7827 2073 7946
intro 7947
gen 7948
mp 968 2073 7949
intro 7950
dne 7951
intro 7952
gen 7953
gen 7954
mp 973 7826 7955
intro 7956
= 1273 117
imp 7958 89
all 7959
imp 7960 89
= 6685 17
spec 7959 59 2073
* 272 69
= 7964 1
* 3832 5
= 7966 1
= 7966 64
refl 6684
law 7969
subst 7968 3822 117 2073 7970
subst 7967 331 17 2073 7971
= 1 7966
* 3832 1
* 272 70
= 7974 7975
* 2386 1
* 589 59
= 7977 7978
all 7979
spec 86 132 2073
spec 7980 5 7981
spec 7976 1 7982
subst 7973 6684 6685 7983 7970
subst 7965 6684 17 7972 7984
mp 7962 7963 7985
intro 7986
mp 7961 2073 7987
intro 7988
gen 7989
mp 334 2073 7990
intro 7991
dne 7992
mp 5649 2073 7993
intro 7994
gen 7995
mp 334 2073 7996
intro 7997
dne 7998
intro 7999
intro 8000
gen 8001
gen 8002
gen 8003
mp 926 7957 8004
intro 8005
imp 997 89
all 8007
imp 8008 89
imp 911 8009
all 8010
imp 969 89
all 8012
imp 8013 89
ind 911
spec 8012 51 2073
spec 307 1 2073
mp 307 8016 8017
intro 8018
mp 8014 8015 8019
imp 7091 89
all 8021
imp 8022 89
spec 8021 1369 2073
* 117 589
s 8025
+ 8026 1
= 8027 4114
imp 8028 89
all 8029
imp 8030 89
+ 4119 8025
= 17 8032
imp 8033 89
all 8034
imp 8035 89
imp 8036 89
imp 8031 8037
imp 8038 89
imp 8039 89
imp 7056 8040
imp 8041 89
imp 8042 89
imp 252 8043
imp 8044 89
imp 8045 89
all 8046
imp 8047 89
imp 8048 89
all 8049
imp 8050 89
imp 1047 8051
* 117 596
s 8053
+ 8054 1
= 8055 879
imp 8056 89
all 8057
imp 8058 89
+ 884 8053
= 17 8060
imp 8061 89
all 8062
imp 8063 89
imp 8064 89
imp 8059 8065
imp 8066 89
imp 8067 89
imp 6335 8068
imp 8069 89
imp 8070 89
imp 252 8071
imp 8072 89
imp 8073 89
all 8074
imp 8075 89
imp 8076 89
all 8077
imp 8078 89
imp 1119 8079
all 8080
spec 907 17 2073
spec 8081 5 8082
spec 8052 1 8083
mp 865 8084 2073
mp 904 8024 8085
intro 8086
mp 8023 2073 8087
intro 8088
gen 8089
mp 910 2073 8090
intro 8091
dne 8092
intro 8093
gen 8094
mp 8011 8020 8095
gen 8096
mp 913 8006 8097
intro 8098
* 132 589
s 8100
+ 8101 1
= 8102 4114
imp 8103 89
all 8104
imp 8105 89
+ 4119 8100
= 17 8107
imp 8108 89
all 8109
imp 8110 89
imp 8111 89
imp 8106 8112
imp 8113 89
imp 8114 89
imp 7056 8115
imp 8116 89
imp 8117 89
imp 252 8118
imp 8119 89
imp 8120 89
all 8121
imp 8122 89
imp 8123 89
all 8124
imp 8125 89
* 272 596
s 8127
+ 8128 1
= 8129 4047
imp 8130 89
all 8131
imp 8132 89
+ 4052 8127
= 17 8134
imp 8135 89
all 8136
imp 8137 89
imp 8138 89
imp 8133 8139
imp 8140 89
imp 8141 89
imp 7145 8142
imp 8143 89
imp 8144 89
imp 252 8145
imp 8146 89
imp 8147 89
all 8148
imp 8149 89
imp 8150 89
all 8151
imp 8152 89
= 7 458
imp 8154 89
all 8155
imp 8156 89
* 1 458
+ 8158 5
= 589 8159
imp 8160 89
all 8161
imp 8162 89
imp 8163 89
imp 8157 8164
imp 8165 89
imp 8166 271
imp 4041 8167
all 8168
all 8169
imp 8170 89
imp 8141 8171
imp 8172 89
imp 8173 89
all 8174
imp 8175 89
imp 8176 89
all 8177
imp 605 271
imp 3986 8179
all 8180
all 8181
imp 8182 89
imp 4005 8183
imp 8184 89
imp 8185 89
all 8186
imp 8187 89
imp 8188 89
all 8189
imp 8190 89
= 800 769
imp 8192 89
all 8193
imp 8194 89
imp 8195 89
imp 766 8196
imp 8197 89
imp 8198 271
imp 760 8199
all 8200
all 8201
imp 8202 89
imp 756 8203
imp 8204 89
imp 8205 89
all 8206
imp 8207 89
imp 8208 89
all 8209
imp 8210 89
all 8211
all 8212
spec 792 5 2073
spec 8213 1 8214
spec 790 376 8215
spec 8191 4593 8216
* 589 767
s 8218
+ 8219 1
= 8220 3992
imp 8221 89
all 8222
imp 8223 89
+ 3997 8218
= 17 8225
imp 8226 89
all 8227
imp 8228 89
imp 8229 89
imp 8224 8230
imp 8231 89
imp 8232 89
imp 7220 8233
imp 8234 89
imp 8235 89
imp 252 8236
imp 8237 89
imp 8238 89
all 8239
imp 8240 89
imp 8241 89
all 8242
imp 8243 89
imp 5424 1599
all 8245
all 8246
* 596 800
s 8248
+ 8249 1
= 8250 5430
imp 8251 89
all 8252
imp 8253 89
+ 5435 8248
= 17 8255
imp 8256 89
all 8257
imp 8258 89
imp 8259 89
imp 8254 8260
imp 8261 89
imp 8262 89
imp 8247 8263
imp 8264 89
imp 8265 89
imp 252 8266
imp 8267 89
imp 8268 89
all 8269
imp 8270 89
imp 8271 89
all 8272
imp 8273 89
= 117 245
imp 8275 89
all 8276
imp 8277 89
imp 8278 89
imp 243 8279
imp 8280 89
= 272 1247
imp 8282 89
all 8283
imp 8284 89
imp 8285 89
imp 1246 8286
imp 8287 89
imp 7389 8288
imp 3986 8289
all 8290
all 8291
= 117 8225
imp 8293 89
all 8294
imp 8295 89
imp 8296 89
imp 8224 8297
imp 8298 89
imp 8299 89
imp 8292 8300
imp 8301 89
imp 8302 89
imp 8281 8303
imp 8304 89
imp 8305 89
all 8306
imp 8307 89
spec 8272 5 2073
spec 8306 1 2073
= 237 3845
imp 8311 89
all 8312
imp 8313 89
+ 7860 51
= 132 8315
imp 8316 89
all 8317
imp 8318 89
imp 8319 89
imp 8314 8320
imp 8321 89
= 309 866
imp 8323 89
all 8324
imp 8325 89
= 309 1286
imp 8327 89
all 8328
imp 8329 89
* 51 132
s 8331
= 7 8332
imp 8333 89
all 8334
imp 8335 89
* 1 8332
+ 8337 5
= 272 8338
imp 8339 89
all 8340
imp 8341 89
imp 8342 89
imp 8336 8343
imp 8344 89
imp 8345 7852
imp 8330 8346
spec 8169 0 2073
spec 8347 51 8348
spec 313 272 2073
mp 8326 8349 8350
mp 8322 8351 2073
mp 252 2073 8352
= 5 596
imp 8354 89
* 276 272
s 8356
= 1092 8357
imp 8358 89
all 8359
imp 8360 89
* 1 8357
+ 8362 1090
= 589 8363
imp 8364 89
all 8365
imp 8366 89
imp 8367 89
imp 8361 8368
imp 8369 89
+ 276 1
= 8371 2897
imp 8372 89
all 8373
imp 8374 89
+ 7508 1
= 8376 3315
imp 8377 89
all 8378
imp 8379 89
* 7508 589
s 8381
= 7 8382
imp 8383 89
all 8384
imp 8385 89
* 1 8382
+ 8387 5
= 596 8388
imp 8389 89
all 8390
imp 8391 89
imp 8392 89
imp 8386 8393
imp 8394 89
* 7508 132
s 8396
= 7 8397
imp 8398 89
all 8399
imp 8400 89
* 1 8397
+ 8402 5
= 272 8403
imp 8404 89
all 8405
imp 8406 89
imp 8407 89
imp 8401 8408
imp 8409 89
imp 8395 8410
imp 8380 8411
* 1 767
imp 776 8166
imp 5424 8414
all 8415
spec 8416 6 2073
spec 8412 8413 8417
= 8376 6
imp 8419 89
all 8420
imp 8421 89
imp 3617 8422
spec 180 6 2073
spec 8423 596 8424
mp 1170 8425 2073
mp 8375 8418 8426
= 742 800
imp 8428 89
all 8429
imp 8430 89
* 376 589
s 8432
= 7 8433
imp 8434 89
all 8435
imp 8436 89
* 1 8433
+ 8438 5
= 596 8439
imp 8440 89
all 8441
imp 8442 89
imp 8443 89
imp 8437 8444
imp 8445 89
= 1242 8382
imp 8447 89
all 8448
imp 8449 89
+ 8387 1240
= 596 8451
imp 8452 89
all 8453
imp 8454 89
imp 8455 89
imp 8450 8456
imp 8457 89
imp 8446 8458
imp 8431 8459
* 276 596
s 8461
= 1586 8462
imp 8463 89
all 8464
imp 8465 89
* 1 8462
+ 8467 1584
= 767 8468
imp 8469 89
all 8470
imp 8471 89
imp 8472 89
imp 8466 8473
imp 8474 89
imp 776 8475
imp 2893 8476
all 8477
spec 8478 5 2073
spec 8460 1 8479
mp 1170 8480 2073
all 8416
imp 5464 810
all 8483
all 8484
= 742 3315
imp 8486 89
all 8487
imp 8488 89
imp 701 8446
imp 8489 8490
imp 8485 8491
s 2115
= 174 8493
imp 8494 89
all 8495
imp 8496 89
* 173 800
s 8498
= 7 8499
imp 8500 89
all 8501
imp 8502 89
* 1 8499
+ 8504 5
= 1239 8505
imp 8506 89
all 8507
imp 8508 89
imp 8509 89
imp 8503 8510
imp 8511 89
imp 8512 776
imp 8497 8513
all 8514
all 8515
imp 8166 776
imp 5424 8517
imp 8516 8518
all 8519
* 173 1239
s 8521
= 7 8522
imp 8523 89
all 8524
imp 8525 89
* 1 8522
+ 8527 5
= 1583 8528
imp 8529 89
all 8530
imp 8531 89
imp 8532 89
imp 8526 8533
imp 8534 89
imp 8535 809
imp 588 8536
all 8537
all 8538
imp 605 809
imp 817 8540
imp 8539 8541
all 8542
all 8543
* 173 1583
s 8545
= 7 8546
imp 8547 89
all 8548
imp 8549 89
* 1 8546
+ 8551 5
= 2115 8552
imp 8553 89
all 8554
imp 8555 89
imp 8556 89
imp 8550 8557
imp 8558 89
= 1239 598
imp 8560 89
all 8561
imp 8562 89
imp 8563 89
imp 595 8564
imp 8565 89
imp 8559 8566
imp 588 8567
all 8568
all 8569
= 767 720
imp 8571 89
all 8572
imp 8573 89
imp 8574 89
imp 718 8575
imp 8576 89
imp 8577 8512
imp 817 8578
imp 8570 8579
all 8580
all 8581
all 8582
* 173 2115
s 8584
= 7 8585
imp 8586 89
all 8587
imp 8588 89
* 1 8585
+ 8590 5
= 2244 8591
imp 8592 89
all 8593
imp 8594 89
imp 8595 89
imp 8589 8596
imp 8597 89
imp 8598 605
imp 588 8599
all 8600
all 8601
imp 824 8535
imp 817 8603
imp 8602 8604
all 8605
all 8606
all 8607
all 8608
= 2748 802
imp 8610 89
all 8611
imp 8612 89
imp 8613 89
imp 799 8614
imp 8615 89
imp 8616 605
imp 588 8617
all 8618
all 8619
= 2115 598
imp 8621 89
all 8622
imp 8623 89
imp 8624 89
imp 595 8625
imp 8626 89
imp 824 8627
imp 817 8628
imp 8620 8629
all 8630
all 8631
all 8632
all 8633
all 8634
spec 833 272 2073
spec 8635 132 8636
spec 8609 117 8637
spec 8583 17 8638
spec 8544 1286 8639
spec 8520 5 8640
spec 8492 1 8641
mp 8482 8642 2073
mp 4041 8643 2073
mp 271 8644 2073
mp 8166 8481 8645
mp 8370 8427 8646
intro 8647
= 25 767
imp 8649 89
all 8650
imp 8651 89
imp 2656 89
imp 8653 3617
imp 126 8654
spec 215 5 2073
spec 8655 596 8656
spec 4496 596 4497
mp 4041 8658 2073
mp 8652 8657 8659
mp 8355 8660 2073
mp 1170 8648 8661
mp 1104 2073 8662
intro 8663
* 17 1239
s 8665
+ 8666 1
s 6
* 8668 132
s 8669
= 8667 8670
imp 8671 89
all 8672
imp 8673 89
* 1 8670
+ 8675 8665
= 272 8676
imp 8677 89
all 8678
imp 8679 89
imp 8680 89
imp 8674 8681
imp 8682 89
subst 1742 5 596 2073 2516
* 5468 132
s 8685
= 1242 8686
imp 8687 89
all 8688
imp 8689 89
* 1 8686
+ 8691 1240
= 272 8692
imp 8693 89
all 8694
imp 8695 89
imp 8696 89
imp 8690 8697
imp 8698 89
* 2897 117
s 8700
= 7 8701
imp 8702 89
all 8703
imp 8704 89
* 1 8701
+ 8706 5
= 132 8707
imp 8708 89
all 8709
imp 8710 89
imp 8711 89
imp 8705 8712
imp 8713 89
= 4842 8701
imp 8715 89
all 8716
imp 8717 89
+ 8706 596
= 132 8719
imp 8720 89
all 8721
imp 8722 89
imp 8723 89
imp 8718 8724
imp 8725 89
+ 2897 1
* 3315 132
s 8728
= 8727 8729
imp 8730 89
all 8731
imp 8732 89
* 1 8729
+ 8734 767
= 272 8735
imp 8736 89
all 8737
imp 8738 89
imp 8739 89
imp 8733 8740
imp 8741 89
= 7 8729
imp 8743 89
all 8744
imp 8745 89
+ 8734 5
= 272 8747
imp 8748 89
all 8749
imp 8750 89
imp 8751 89
imp 8746 8752
imp 8753 89
= 596 1
imp 8754 8755
imp 8742 8756
* 3368 272
s 8758
= 174 8759
imp 8760 89
all 8761
imp 8762 89
* 1 8759
+ 8764 17
= 589 8765
imp 8766 89
all 8767
imp 8768 89
imp 8769 89
imp 8763 8770
imp 8771 89
= 7 8759
imp 8773 89
all 8774
imp 8775 89
+ 8764 5
= 589 8777
imp 8778 89
all 8779
imp 8780 89
imp 8781 89
imp 8776 8782
imp 8783 89
imp 8784 109
imp 8772 8785
all 8786
= 174 8433
imp 8788 89
all 8789
imp 8790 89
+ 8438 17
= 596 8792
imp 8793 89
all 8794
imp 8795 89
imp 8796 89
imp 8791 8797
imp 8798 89
imp 8446 109
imp 8799 8800
all 8801
all 8802
= 767 539
imp 8804 89
all 8805
imp 8806 89
imp 8807 89
imp 537 8808
imp 8809 89
= 767 694
imp 8811 89
all 8812
imp 8813 89
imp 8814 89
imp 693 8815
imp 8816 89
imp 8817 109
imp 8810 8818
all 8819
all 8820
all 8821
spec 707 117 2073
spec 8822 17 8823
spec 8803 596 8824
spec 8787 589 8825
spec 8757 1 8826
* 2897 272
s 8828
= 4842 8829
imp 8830 89
all 8831
imp 8832 89
* 1 8829
+ 8834 596
= 589 8835
imp 8836 89
all 8837
imp 8838 89
imp 8839 89
imp 8833 8840
imp 8841 89
= 8727 2897
imp 8843 89
all 8844
imp 8845 89
+ 3315 1
= 8847 3315
imp 8848 89
all 8849
imp 8850 89
* 3315 589
s 8852
= 7 8853
imp 8854 89
all 8855
imp 8856 89
* 1 8853
+ 8858 5
= 596 8859
imp 8860 89
all 8861
imp 8862 89
imp 8863 89
imp 8857 8864
imp 8865 89
imp 8866 8754
imp 8851 8867
spec 8416 596 2073
spec 8868 589 8869
spec 97 1286 2073
mp 8846 8870 8871
mp 8842 8872 2073
mp 8726 8827 8873
= 174 502
imp 8875 89
all 8876
imp 8877 89
* 1 502
+ 8879 17
= 272 8880
imp 8881 89
all 8882
imp 8883 89
imp 8884 89
imp 8878 8885
imp 8886 89
subst 8887 5 596 2073 2073
mp 8714 8874 8888
subst 8699 589 1 8889 2073
subst 8683 596 5 8684 8890
mp 1104 2073 8891
intro 8892
mp 8355 8664 8893
intro 8894
dne 8895
intro 8896
intro 8897
gen 8898
gen 8899
mp 7145 2073 8900
mp 8141 8901 2073
intro 8902
mp 8144 8353 8903
intro 8904
mp 8147 8310 8905
intro 8906
mp 8308 8309 8907
intro 8908
intro 8909
mp 8170 2073 2073
intro 8911
intro 8912
mp 8172 2073 8913
intro 8914
dne 8915
mp 8170 8910 8916
intro 8917
mp 8141 2073 2073
intro 8919
intro 8920
mp 8172 2073 8921
intro 8922
dne 8923
mp 8141 8918 8924
intro 8925
mp 8173 8926 2073
mp 8274 2073 8927
intro 8928
gen 8929
mp 8175 2073 8930
intro 8931
dne 8932
mp 8244 2073 8933
intro 8934
gen 8935
mp 8178 8217 8936
intro 8937
dne 8938
intro 8939
mp 756 2073 2073
intro 8941
intro 8942
mp 855 2073 8943
intro 8944
dne 8945
mp 756 8940 8946
intro 8947
mp 853 2073 2073
intro 8949
intro 8950
mp 855 2073 8951
intro 8952
dne 8953
mp 853 8948 8954
intro 8955
mp 856 2073 2073
intro 8957
intro 8958
mp 858 2073 8959
intro 8960
dne 8961
mp 856 8956 8962
intro 8963
mp 858 2073 7802
intro 8965
dne 8966
mp 252 8964 8967
intro 8968
mp 859 8969 2073
mp 8153 2073 8970
intro 8971
gen 8972
mp 861 2073 8973
intro 8974
dne 8975
mp 8126 2073 8976
intro 8977
gen 8978
mp 864 2073 8979
intro 8980
dne 8981
intro 8982
gen 8983
gen 8984
gen 8985
mp 908 8099 8986
intro 8987
* 376 596
s 8989
= 7 8990
imp 8991 89
all 8992
imp 8993 89
* 1 8990
+ 8995 5
= 767 8996
imp 8997 89
all 8998
imp 8999 89
imp 9000 89
imp 8994 9001
imp 9002 89
imp 9003 89
all 9004
imp 809 89
all 9006
imp 9007 89
= 1239 264
imp 9009 89
all 9010
imp 9011 89
imp 9012 89
imp 262 9013
imp 9014 89
imp 9015 89
all 9016
imp 9017 89
all 9018
spec 413 589 2073
spec 9019 272 9020
spec 9008 5 9021
= 174 8990
imp 9023 89
all 9024
imp 9025 89
+ 8995 17
= 767 9027
imp 9028 89
all 9029
imp 9030 89
imp 9031 89
imp 9026 9032
imp 9033 89
* 638 767
s 9035
= 7 9036
imp 9037 89
all 9038
imp 9039 89
* 1 9036
+ 9041 5
= 800 9042
imp 9043 89
all 9044
imp 9045 89
imp 9046 89
imp 9040 9047
imp 9048 89
* 638 589
s 9050
= 174 9051
imp 9052 89
all 9053
imp 9054 89
* 1 9051
+ 9056 17
= 596 9057
imp 9058 89
all 9059
imp 9060 89
imp 9061 89
imp 9055 9062
imp 9063 89
= 7 9051
imp 9065 89
all 9066
imp 9067 89
+ 9056 5
= 596 9069
imp 9070 89
all 9071
imp 9072 89
imp 9073 89
imp 9068 9074
imp 9075 89
imp 9076 109
imp 9064 9077
* 640 596
s 9079
= 174 9080
imp 9081 89
all 9082
imp 9083 89
* 1 9080
+ 9085 17
= 767 9086
imp 9087 89
all 9088
imp 9089 89
imp 9090 89
imp 9084 9091
imp 9092 89
= 7 9080
imp 9094 89
all 9095
imp 9096 89
+ 9085 5
= 767 9098
imp 9099 89
all 9100
imp 9101 89
imp 9102 89
imp 9097 9103
imp 9104 89
imp 9105 109
imp 9093 9106
all 9107
* 376 767
s 9109
= 174 9110
imp 9111 89
all 9112
imp 9113 89
* 1 9110
+ 9115 17
= 800 9116
imp 9117 89
all 9118
imp 9119 89
imp 9120 89
imp 9114 9121
imp 9122 89
= 7 9110
imp 9124 89
all 9125
imp 9126 89
+ 9115 5
= 800 9128
imp 9129 89
all 9130
imp 9131 89
imp 9132 89
imp 9127 9133
imp 9134 89
imp 9135 109
imp 9123 9136
all 9137
all 9138
= 1239 539
imp 9140 89
all 9141
imp 9142 89
imp 9143 89
imp 537 9144
imp 9145 89
= 1239 694
imp 9147 89
all 9148
imp 9149 89
imp 9150 89
imp 693 9151
imp 9152 89
imp 9153 109
imp 9146 9154
all 9155
all 9156
all 9157
spec 707 272 2073
spec 9158 132 9159
spec 9139 17 9160
spec 9108 1 9161
spec 9078 5 9162
= 742 132
imp 9164 89
all 9165
imp 9166 89
= 639 272
imp 9168 89
all 9169
imp 9170 89
imp 9049 9076
imp 9171 9172
imp 760 8513
all 9174
spec 9175 17 2073
spec 9173 1 9176
mp 9167 9177 2073
mp 9003 9178 2073
mp 7507 9163 9179
mp 7690 9180 2073
subst 9049 1 5 9181 2073
mp 9034 2073 9182
intro 9183
gen 9184
mp 9005 9022 9185
intro 9186
dne 9187
intro 9188
intro 9189
intro 9190
gen 9191
gen 9192
gen 9193
gen 9194
gen 9195
gen 9196
gen 9197
mp 834 8988 9198
intro 9199
imp 441 361
imp 322 9201
all 9202
+ 272 17
+ 9204 1
= 9205 5
imp 9206 89
all 9207
imp 9208 89
imp 9209 89
imp 9203 9210
imp 9211 89
imp 9212 89
imp 322 9213
imp 9214 89
imp 9215 89
all 9216
+ 589 117
+ 9218 1
= 9219 5
imp 9220 89
all 9221
imp 9222 89
imp 9223 89
imp 364 9224
imp 9225 89
imp 9226 89
imp 322 9227
imp 9228 89
imp 9229 89
all 9230
imp 9231 89
spec 374 118 2073
spec 9232 5 9233
imp 809 271
imp 1001 9235
all 9236
all 9237
imp 9238 89
imp 1071 9239
imp 9240 89
imp 9241 89
all 9242
imp 9243 89
imp 9244 89
all 9245
imp 9246 89
imp 776 727
imp 760 9248
all 9249
all 9250
imp 9251 89
all 9252
= 8 272
imp 9254 89
all 9255
imp 9256 89
imp 9257 361
imp 322 9258
all 9259
= 1577 5
imp 9261 89
all 9262
imp 9263 89
imp 809 727
imp 1001 9265
all 9266
all 9267
imp 9268 89
all 9269
imp 9270 89
imp 9264 9271
imp 9260 9272
imp 322 9273
imp 8512 727
imp 588 9275
all 9276
all 9277
imp 9278 89
all 9279
imp 9280 89
imp 5565 9281
imp 364 9282
imp 322 9283
all 9284
= 1583 598
imp 9286 89
all 9287
imp 9288 89
imp 9289 89
imp 595 9290
imp 9291 89
imp 9292 727
imp 588 9293
all 9294
all 9295
imp 9296 89
all 9297
imp 9298 89
imp 7557 9299
imp 364 9300
imp 322 9301
all 9302
all 9303
spec 740 132 2073
spec 9304 117 9305
spec 9285 17 9306
spec 9274 1 9307
mp 322 9308 2073
mp 9203 9309 2073
= 1334 9204
imp 9311 89
all 9312
imp 9313 89
= 1577 9218
imp 9315 89
all 9316
imp 9317 89
imp 9223 9264
imp 9318 9319
imp 113 5565
imp 3401 9321
all 9322
spec 130 132 2073
spec 9323 6813 9324
spec 9320 1 9325
= 6813 6813
spec 9312 5 2073
refl 6813
law 9329
mp 9327 9328 9330
intro 9331
mp 9314 9326 9332
mp 9209 9333 2073
mp 3546 9310 9334
= 4817 1175
imp 9336 89
all 9337
imp 9338 89
+ 1180 272
= 17 9340
imp 9341 89
all 9342
imp 9343 89
imp 9344 89
imp 9339 9345
imp 9346 89
imp 8512 271
imp 1170 9348
all 9349
all 9350
imp 9351 89
imp 9347 9352
imp 9353 89
imp 9354 89
all 9355
imp 9356 89
imp 9357 89
all 9358
imp 9359 89
s 4524
= 639 9361
imp 9362 89
all 9363
imp 9364 89
* 1 9361
+ 9366 132
= 5 9367
imp 9368 89
all 9369
imp 9370 89
imp 9371 89
imp 9365 9372
imp 9373 89
= 132 8159
imp 9375 89
all 9376
imp 9377 89
imp 9378 89
imp 8157 9379
imp 9380 89
= 117 8159
imp 9382 89
all 9383
imp 9384 89
imp 9385 89
imp 8157 9386
imp 9387 89
imp 9381 9388
imp 1001 9389
all 9390
all 9391
imp 9392 89
imp 9374 9393
imp 9394 89
imp 9395 89
all 9396
imp 9257 493
imp 322 9398
all 9399
= 8 589
imp 9401 89
all 9402
imp 9403 89
imp 9404 574
imp 322 9405
all 9406
* 866 132
s 9408
= 174 9409
imp 9410 89
all 9411
imp 9412 89
* 1 9409
+ 9414 17
= 5 9415
imp 9416 89
all 9417
imp 9418 89
imp 9419 89
imp 9413 9420
imp 9421 89
= 272 598
imp 9423 89
all 9424
imp 9425 89
imp 9426 89
imp 595 9427
imp 9428 89
imp 9429 612
imp 1170 9430
all 9431
all 9432
imp 9433 89
imp 9422 9434
imp 9435 89
imp 9436 89
all 9437
imp 9438 89
imp 357 9439
imp 9407 9440
imp 570 9441
imp 357 445
imp 322 9443
all 9444
= 5 7683
imp 9446 89
all 9447
imp 9448 89
imp 9449 89
imp 7682 9450
imp 9451 89
= 589 769
imp 9453 89
all 9454
imp 9455 89
imp 9456 89
imp 766 9457
imp 9458 89
= 117 769
imp 9460 89
all 9461
imp 9462 89
imp 9463 89
imp 766 9464
imp 9465 89
imp 9459 9466
imp 588 9467
all 9468
all 9469
imp 9470 89
imp 9452 9471
imp 9472 89
imp 9473 89
all 9474
imp 9475 89
imp 441 9476
imp 9445 9477
imp 437 9478
all 9479
spec 628 1 2073
spec 627 5 9481
spec 9480 117 9482
spec 9442 17 9483
mp 318 9484 2073
mp 9400 9485 2073
= 9219 17
imp 9487 89
all 9488
imp 9489 89
= 118 9218
imp 9491 89
all 9492
imp 9493 89
+ 596 132
= 133 9495
imp 9496 89
all 9497
imp 9498 89
+ 9495 1
= 9500 5
imp 9501 89
all 9502
imp 9503 89
imp 9504 712
imp 9499 9505
= 1334 17
imp 9507 89
all 9508
imp 9509 89
imp 113 3546
imp 9510 9511
all 9512
spec 130 17 2073
spec 9513 9204 9514
spec 9506 5 9515
+ 17 272
= 9517 9204
spec 9492 272 2073
spec 6765 272 6766
mp 9518 9519 9520
intro 9521
mp 9494 9516 9522
mp 9490 9523 2073
mp 122 9486 9524
= 4828 1288
imp 9526 89
all 9527
imp 9528 89
+ 1293 589
= 17 9530
imp 9531 89
all 9532
imp 9533 89
imp 9534 89
imp 9529 9535
imp 9536 89
imp 8535 271
imp 1282 9538
all 9539
all 9540
imp 9541 89
imp 9537 9542
imp 9543 89
imp 9544 89
all 9545
imp 9546 89
imp 9547 89
all 9548
imp 9549 89
spec 9548 1 2073
imp 809 9388
imp 1001 9552
all 9553
all 9554
imp 9555 89
imp 9374 9556
imp 9557 89
spec 9355 17 2073
mp 9374 2073 2073
= 272 8439
imp 9561 89
all 9562
imp 9563 89
imp 9564 89
imp 8437 9565
imp 9566 89
= 132 8439
imp 9568 89
all 9569
imp 9570 89
imp 9571 89
imp 8437 9572
imp 9573 89
imp 9567 9574
imp 7553 9575
= 272 769
imp 9577 89
all 9578
imp 9579 89
imp 9580 89
imp 766 9581
imp 9582 89
imp 9459 9583
imp 1282 9584
all 9585
spec 9586 5 2073
spec 9576 1 9587
mp 1001 9588 2073
* 376 800
s 9590
= 7 9591
imp 9592 89
all 9593
imp 9594 89
* 1 9591
+ 9596 5
= 1239 9597
imp 9598 89
all 9599
imp 9600 89
imp 9601 89
imp 9595 9602
imp 9603 89
imp 9604 9567
imp 7553 9605
imp 8535 9459
imp 1282 9607
all 9608
spec 9609 5 2073
spec 9606 1 9610
mp 1001 9611 2073
mp 809 9612 2073
mp 9381 9589 9613
intro 9614
intro 9615
gen 9616
gen 9617
mp 9555 9560 9618
intro 9619
mp 9558 9559 9620
intro 9621
mp 9357 9551 9622
intro 9623
intro 9624
mp 9392 2073 2073
intro 9626
intro 9627
mp 9394 2073 9628
intro 9629
dne 9630
mp 9392 9625 9631
intro 9632
intro 9560
intro 9634
mp 9394 2073 9635
intro 9636
dne 9637
mp 9374 9633 9638
intro 9639
mp 9395 9640 2073
mp 9550 2073 9641
intro 9642
gen 9643
mp 9397 9525 9644
intro 9645
dne 9646
mp 9360 2073 9647
intro 9648
gen 9649
mp 9253 9335 9650
intro 9651
dne 9652
intro 9653
mp 9209 2073 2073
intro 9655
intro 9656
mp 9211 2073 9657
intro 9658
dne 9659
mp 9209 9654 9660
intro 9661
mp 9203 2073 2073
intro 9663
intro 9664
mp 9211 2073 9665
intro 9666
dne 9667
mp 9203 9662 9668
intro 9669
mp 9212 2073 2073
intro 9671
intro 9672
mp 9214 2073 9673
intro 9674
dne 9675
mp 9212 9670 9676
intro 9677
mp 322 2073 2073
intro 9679
intro 9680
mp 9214 2073 9681
intro 9682
dne 9683
mp 322 9678 9684
intro 9685
mp 9215 9686 2073
mp 9247 2073 9687
intro 9688
gen 9689
mp 9217 9234 9690
intro 9691
dne 9692
gen 9693
gen 9694
gen 9695
gen 9696
mp 793 9200 9697
intro 9698
= 174 132
imp 9700 89
all 9701
imp 9702 89
imp 776 9388
imp 9703 9704
all 9705
all 9706
imp 9707 89
all 9708
imp 9709 89
imp 357 9710
all 9711
= 25 17
imp 9713 89
all 9714
imp 9715 89
spec 9711 5 2073
spec 97 5 2073
mp 9716 9717 9718
intro 9719
= 174 638
imp 9721 89
all 9722
imp 9723 89
imp 9724 9704
all 9725
all 9726
imp 9727 89
all 9728
imp 9729 89
imp 500 9730
imp 9711 9731
all 9732
= 2 17
imp 9734 89
all 9735
imp 9736 89
imp 256 728
all 9738
all 9739
imp 9740 89
all 9741
imp 9742 89
imp 9737 9743
ind 9711
= 0 264
imp 9746 89
all 9747
imp 9748 89
imp 9749 89
imp 262 9750
imp 9751 89
imp 8166 9752
imp 256 9753
all 9754
all 9755
spec 9741 0 2073
= 174 17
imp 9758 89
all 9759
imp 9760 89
spec 186 5 2073
= 742 0
imp 9763 89
all 9764
imp 9765 89
imp 102 3617
imp 9766 9767
spec 7570 0 7571
spec 9768 5 9769
mp 256 9770 2073
spec 102 5 2073
mp 9737 9771 9772
mp 9761 9762 9773
intro 9774
dne 9775
intro 9776
intro 9777
gen 9778
gen 9779
mp 9756 9757 9780
intro 9781
intro 9782
mp 9744 9745 9783
mp 357 2073 2073
= 174 640
imp 9786 89
all 9787
imp 9788 89
imp 809 612
imp 9789 9790
all 9791
all 9792
imp 9793 89
all 9794
imp 9795 89
imp 8446 89
all 9797
imp 776 89
all 9799
imp 9800 89
= 800 264
imp 9802 89
all 9803
imp 9804 89
imp 9805 89
imp 262 9806
imp 9807 89
imp 9808 89
all 9809
imp 9810 89
all 9811
spec 413 272 2073
spec 9812 132 9813
spec 9801 5 9814
imp 8512 9466
imp 870 9816
all 9817
all 9818
imp 9819 89
all 9820
imp 9821 89
* 638 272
s 9823
= 174 9824
imp 9825 89
all 9826
imp 9827 89
* 1 9824
+ 9829 17
= 5 9830
imp 9831 89
all 9832
imp 9833 89
imp 9834 89
imp 9828 9835
imp 9836 89
imp 9583 9466
imp 760 9838
all 9839
all 9840
imp 9841 89
imp 9837 9842
imp 9843 89
imp 9844 89
all 9845
imp 9257 1569
imp 322 9847
all 9848
* 640 589
s 9850
= 174 9851
imp 9852 89
all 9853
imp 9854 89
* 1 9851
+ 9856 17
= 5 9857
imp 9858 89
all 9859
imp 9860 89
imp 9861 89
imp 9855 9862
imp 9863 89
= 589 802
imp 9865 89
all 9866
imp 9867 89
imp 9868 89
imp 799 9869
imp 9870 89
= 117 802
imp 9872 89
all 9873
imp 9874 89
imp 9875 89
imp 799 9876
imp 9877 89
imp 9871 9878
imp 1001 9879
all 9880
all 9881
imp 9882 89
imp 9864 9883
imp 9884 89
imp 9885 89
all 9886
imp 9887 89
imp 9257 9888
imp 9849 9889
imp 2381 9890
imp 357 2101
imp 322 9892
all 9893
= 5 9027
imp 9895 89
all 9896
imp 9897 89
imp 9898 89
imp 9026 9899
imp 9900 89
= 596 8505
imp 9902 89
all 9903
imp 9904 89
imp 9905 89
imp 8503 9906
imp 9907 89
= 117 8505
imp 9909 89
all 9910
imp 9911 89
imp 9912 89
imp 8503 9913
imp 9914 89
imp 9908 9915
imp 588 9916
all 9917
all 9918
imp 9919 89
imp 9901 9920
imp 9921 89
imp 9922 89
all 9923
imp 9924 89
imp 9404 9925
imp 9894 9926
imp 2385 9927
all 9928
= 767 598
imp 9930 89
all 9931
imp 9932 89
imp 9933 89
imp 595 9934
imp 9935 89
imp 9936 612
imp 588 9937
all 9938
all 9939
imp 9940 89
imp 584 9941
imp 9942 89
imp 9943 89
all 9944
imp 9945 89
imp 357 9946
imp 577 9947
imp 570 9948
all 9949
all 9950
spec 628 5 2073
spec 9951 117 9952
spec 9929 17 9953
spec 9891 1 9954
mp 437 9955 2073
= 8 596
imp 9957 89
all 9958
imp 9959 89
imp 9960 1569
imp 322 9961
spec 9962 1 2073
mp 322 9963 2073
= 133 589
imp 9965 89
all 9966
imp 9967 89
= 25 272
imp 9969 89
all 9970
imp 9971 89
imp 3546 113
imp 9972 9973
spec 130 1 2073
spec 129 117 9975
spec 9974 272 9976
mp 441 9977 2073
mp 9968 9978 2073
mp 9404 9964 9979
intro 9980
intro 9981
gen 9982
mp 448 9956 9983
= 2109 132
imp 9985 89
all 9986
imp 9987 89
imp 7557 113
imp 8652 9989
spec 129 589 9975
spec 9990 117 9991
* 638 596
s 9993
= 7 9994
imp 9995 89
all 9996
imp 9997 89
* 1 9994
+ 9999 5
= 767 10000
imp 10001 89
all 10002
imp 10003 89
imp 10004 89
imp 9998 10005
imp 10006 89
= 8 767
imp 10008 89
all 10009
imp 10010 89
imp 10007 10011
= 8 800
imp 10013 89
all 10014
imp 10015 89
imp 809 10016
all 10017
= 8 1239
imp 10019 89
all 10020
imp 10021 89
imp 9015 10022
all 10023
all 10024
spec 633 589 2073
spec 10025 272 10026
spec 10018 17 10027
spec 10012 1 10028
mp 8446 10029 2073
mp 9960 9992 10030
mp 9988 10031 2073
mp 441 9984 10032
imp 8535 9878
imp 4105 10034
all 10035
all 10036
imp 10037 89
all 10038
imp 10039 89
spec 10038 1 2073
= 5 272
imp 10042 89
= 742 596
imp 10044 89
all 10045
imp 10046 89
= 589 9128
imp 10048 89
all 10049
imp 10050 89
imp 10051 89
imp 9127 10052
imp 10053 89
= 132 9128
imp 10055 89
all 10056
imp 10057 89
imp 10058 89
imp 9127 10059
imp 10060 89
imp 10054 10061
imp 10047 10062
= 272 8505
imp 10064 89
all 10065
imp 10066 89
imp 10067 89
imp 8503 10068
imp 10069 89
imp 9908 10070
imp 1170 10071
all 10072
spec 10073 5 2073
spec 10063 1 10074
mp 760 10075 2073
* 376 1239
s 10077
= 7 10078
imp 10079 89
all 10080
imp 10081 89
* 1 10078
+ 10083 5
= 1583 10084
imp 10085 89
all 10086
imp 10087 89
imp 10088 89
imp 10082 10089
imp 10090 89
imp 10091 10054
imp 10047 10092
imp 8559 9908
imp 1170 10094
all 10095
spec 10096 5 2073
spec 10093 1 10097
mp 760 10098 2073
mp 8512 10099 2073
mp 9583 10076 10100
intro 10101
= 25 589
imp 10103 89
all 10104
imp 10105 89
spec 8655 272 8656
spec 4496 272 4497
mp 870 10108 2073
mp 10106 10107 10109
mp 10043 10110 2073
mp 760 10102 10111
mp 9466 2073 10112
intro 10113
* 6 767
s 10115
= 174 10116
imp 10117 89
all 10118
imp 10119 89
* 1 10116
+ 10121 17
= 132 10122
imp 10123 89
all 10124
imp 10125 89
imp 10126 89
imp 10120 10127
imp 10128 89
subst 1742 5 272 2073 2516
* 866 800
s 10131
= 7 10132
imp 10133 89
all 10134
imp 10135 89
* 1 10132
+ 10137 5
= 1239 10138
imp 10139 89
all 10140
imp 10141 89
imp 10142 89
imp 10136 10143
imp 10144 89
* 1286 767
s 10146
= 7 10147
imp 10148 89
all 10149
imp 10150 89
* 1 10147
+ 10152 5
= 132 10153
imp 10154 89
all 10155
imp 10156 89
imp 10157 89
imp 10151 10158
imp 10159 89
= 639 10132
imp 10161 89
all 10162
imp 10163 89
+ 10137 132
= 1239 10165
imp 10166 89
all 10167
imp 10168 89
imp 10169 89
imp 10164 10170
imp 10171 89
* 1286 1239
s 10173
= 4817 10174
imp 10175 89
all 10176
imp 10177 89
* 1 10174
+ 10179 272
= 1583 10180
imp 10181 89
all 10182
imp 10183 89
imp 10184 89
imp 10178 10185
imp 10186 89
= 7 10174
imp 10188 89
all 10189
imp 10190 89
+ 10179 5
= 1583 10192
imp 10193 89
all 10194
imp 10195 89
imp 10196 89
imp 10191 10197
imp 10198 89
imp 10199 7242
imp 10187 10200
* 2897 1583
s 10202
= 174 10203
imp 10204 89
all 10205
imp 10206 89
* 1 10203
+ 10208 17
= 2115 10209
imp 10210 89
all 10211
imp 10212 89
imp 10213 89
imp 10207 10214
imp 10215 89
= 7 10203
imp 10217 89
all 10218
imp 10219 89
+ 10208 5
= 2115 10221
imp 10222 89
all 10223
imp 10224 89
imp 10225 89
imp 10220 10226
imp 10227 89
imp 10228 109
imp 10216 10229
all 10230
* 376 2115
s 10232
= 174 10233
imp 10234 89
all 10235
imp 10236 89
* 1 10233
+ 10238 17
= 2244 10239
imp 10240 89
all 10241
imp 10242 89
imp 10243 89
imp 10237 10244
imp 10245 89
= 7 10233
imp 10247 89
all 10248
imp 10249 89
+ 10238 5
= 2244 10251
imp 10252 89
all 10253
imp 10254 89
imp 10255 89
imp 10250 10256
imp 10257 89
imp 10258 109
imp 10246 10259
all 10260
all 10261
= 2748 539
imp 10263 89
all 10264
imp 10265 89
imp 10266 89
imp 537 10267
imp 10268 89
= 2748 694
imp 10270 89
all 10271
imp 10272 89
imp 10273 89
imp 693 10274
imp 10275 89
imp 10276 109
imp 10269 10277
all 10278
all 10279
all 10280
spec 707 800 2073
spec 10281 767 10282
spec 10262 272 10283
spec 10231 117 10284
spec 10201 1 10285
mp 10172 10286 2073
mp 10145 10287 2073
subst 10160 117 1 10288 2073
intro 10289
* 6 1239
s 10291
= 174 10292
imp 10293 89
all 10294
imp 10295 89
* 1 10292
+ 10297 17
= 1583 10298
imp 10299 89
all 10300
imp 10301 89
imp 10302 89
imp 10296 10303
imp 10304 89
refl 272
law 10306
subst 2102 272 5 10130 10307
subst 10305 5 272 10308 2073
mp 10145 10290 10309
subst 10129 272 5 10130 10310
mp 9466 2073 10311
intro 10312
mp 10043 10114 10313
intro 10314
dne 10315
intro 10316
intro 10317
gen 10318
gen 10319
mp 9819 10041 10320
intro 10321
intro 10322
mp 9841 2073 2073
intro 10324
intro 10325
mp 9843 2073 10326
intro 10327
dne 10328
mp 9841 10323 10329
intro 10330
mp 9837 2073 2073
intro 10332
intro 10333
mp 9843 2073 10334
intro 10335
dne 10336
mp 9837 10331 10337
intro 10338
mp 9844 10339 2073
mp 10040 2073 10340
intro 10341
gen 10342
mp 9846 10033 10343
intro 10344
dne 10345
mp 9822 2073 10346
intro 10347
gen 10348
mp 9798 9815 10349
intro 10350
dne 10351
mp 9796 2073 10352
intro 10353
gen 10354
mp 9709 9785 10355
intro 10356
dne 10357
intro 10358
= 25 173
imp 10360 89
all 10361
imp 10362 89
imp 191 113
imp 10363 10364
spec 129 198 9975
spec 10365 17 10366
spec 107 1 2073
mp 107 10367 10368
mp 500 10369 2073
mp 357 10359 10370
intro 10371
intro 10372
gen 10373
mp 9733 9784 10374
mp 9712 9720 10375
intro 10376
intro 10377
intro 10378
gen 10379
gen 10380
gen 10381
gen 10382
mp 741 9699 10383
intro 10384
+ 547 5
= 10386 272
imp 10387 89
all 10388
imp 10389 89
imp 10390 89
imp 693 10391
imp 10392 89
+ 547 17
= 10394 272
imp 10395 89
all 10396
imp 10397 89
imp 10398 89
imp 537 10399
imp 10400 89
= 742 9824
imp 10402 89
all 10403
imp 10404 89
* 9824 1
+ 10406 117
= 10407 589
imp 10408 89
all 10409
imp 10410 89
imp 10411 89
imp 10405 10412
imp 10413 89
= 7 9824
imp 10415 89
all 10416
imp 10417 89
+ 10406 5
= 10419 589
imp 10420 89
all 10421
imp 10422 89
imp 10423 89
imp 10418 10424
imp 10425 89
imp 10426 2656
imp 10414 10427
* 9851 1
+ 10429 17
= 10430 596
imp 10431 89
all 10432
imp 10433 89
imp 10434 89
imp 9855 10435
imp 10436 89
= 7 9851
imp 10438 89
all 10439
imp 10440 89
+ 10429 5
= 10442 596
imp 10443 89
all 10444
imp 10445 89
imp 10446 89
imp 10441 10447
imp 10448 89
imp 10449 109
imp 10437 10450
all 10451
= 664 767
imp 10453 89
all 10454
imp 10455 89
imp 10456 89
imp 663 10457
imp 10458 89
= 382 767
imp 10460 89
all 10461
imp 10462 89
imp 10463 89
imp 380 10464
imp 10465 89
imp 10466 109
imp 10459 10467
all 10468
all 10469
spec 683 132 2073
spec 10470 257 10471
spec 10452 5 10472
spec 10428 1 10473
+ 9829 5
= 589 10475
imp 10476 89
all 10477
imp 10478 89
imp 10479 89
imp 10418 10480
imp 10481 89
imp 10482 10426
* 591 1
+ 10484 5
= 10485 596
imp 10486 89
all 10487
imp 10488 89
imp 10489 89
imp 595 10490
imp 10491 89
imp 605 10492
all 10493
= 767 264
imp 10495 89
all 10496
imp 10497 89
imp 10498 89
imp 262 10499
imp 10500 89
= 396 767
imp 10502 89
all 10503
imp 10504 89
imp 10505 89
imp 262 10506
imp 10507 89
imp 10501 10508
all 10509
all 10510
spec 688 132 2073
spec 10511 117 10512
spec 10494 17 10513
spec 10483 5 10514
mp 546 10515 2073
mp 10401 10474 10516
spec 10483 1 10514
mp 701 10518 2073
mp 10393 10517 10519
intro 10520
intro 10521
gen 10522
gen 10523
gen 10524
gen 10525
gen 10526
mp 708 10385 10527
intro 10528
mp 262 2073 2073
intro 10530
intro 10531
mp 270 2073 10532
intro 10533
dne 10534
mp 262 2073 10535
mp 268 2073 2073
intro 10537
intro 10538
mp 270 2073 10539
intro 10540
dne 10541
spec 10396 1 2073
* 505 5
+ 10544 17
= 10545 1
refl 132
law 10547
subst 1570 132 264 2073 10548
= 10545 42
= 547 538
spec 66 258 2073
spec 10551 1 10552
refl 396
law 10554
subst 10550 395 263 10553 10555
subst 10546 264 132 10549 10556
mp 397 10543 10557
intro 10558
mp 10398 2073 10559
intro 10560
gen 10561
mp 267 10542 10562
intro 10563
dne 10564
mp 400 10536 10565
intro 10566
intro 10567
gen 10568
gen 10569
gen 10570
gen 10571
mp 689 10529 10572
intro 10573
imp 650 89
all 10575
+ 645 17
= 646 10577
= 4776 6764
= 132 117
imp 10579 10580
= 6743 13
= 272 5
imp 10582 10583
all 10584
spec 46 117 2073
spec 10585 17 10586
spec 10581 645 10587
+ 7366 132
= 10589 1
= 589 1
* 640 1
+ 10592 117
+ 7366 117
= 10593 10594
imp 357 2656
imp 126 10596
spec 219 5 2073
spec 10597 1 10598
= 742 640
imp 10600 89
all 10601
imp 10602 89
= 639 866
imp 10604 89
all 10605
imp 10606 89
+ 1021 117
= 10608 589
+ 10592 132
= 10610 589
imp 10611 209
imp 10609 10612
imp 10607 10613
= 4817 1286
imp 10615 89
all 10616
imp 10617 89
+ 1174 132
= 10619 596
* 866 1
+ 10621 272
= 10622 596
imp 10623 209
imp 10620 10624
imp 10618 10625
all 10626
= 4828 2897
imp 10628 89
all 10629
imp 10630 89
+ 1287 272
= 10632 767
* 1286 1
+ 10634 17
= 10635 767
imp 10636 209
imp 10633 10637
imp 10631 10638
all 10639
all 10640
= 639 3315
imp 10642 89
all 10643
imp 10644 89
+ 2898 117
= 10646 800
* 2897 1
+ 10648 17
= 10649 800
imp 10650 209
imp 10647 10651
imp 10645 10652
all 10653
all 10654
all 10655
= 646 1239
= 649 1239
imp 10658 209
imp 10657 10659
imp 644 10660
all 10661
all 10662
all 10663
all 10664
spec 658 272 2073
spec 10665 132 10666
spec 10656 17 10667
spec 10641 117 10668
spec 10627 1 10669
spec 10614 5 10670
mp 10603 10671 2073
mp 650 10672 2073
mp 647 10673 2073
mp 113 10599 10674
= 4817 866
imp 10676 89
all 10677
imp 10678 89
= 10589 589
= 10593 589
imp 10681 357
imp 10680 10682
imp 10679 10683
= 4828 1286
imp 10685 89
all 10686
imp 10687 89
+ 1174 272
= 10689 596
+ 10621 132
= 10691 596
imp 10692 209
imp 10690 10693
imp 10688 10694
all 10695
= 4842 2897
imp 10697 89
all 10698
imp 10699 89
+ 1287 589
= 10701 767
imp 10702 10637
imp 10700 10703
all 10704
all 10705
spec 10656 117 10667
spec 10706 17 10707
spec 10696 5 10708
spec 10684 1 10709
mp 644 10710 2073
mp 647 10711 2073
mp 650 10712 2073
mp 209 10675 10713
subst 1742 5 1 10714 2516
subst 2660 1 5 10715 2669
refl 10577
law 10717
subst 10595 5 1 10716 10718
= 1 10608
refl 649
law 10721
subst 10720 649 272 2073 10722
subst 10591 649 10577 10719 10723
subst 10590 272 10577 10724 2073
mp 10578 10588 10725
mp 7241 2073 10726
intro 10727
gen 10728
mp 10576 2073 10729
intro 10730
dne 10731
mp 37 2073 10732
intro 10733
gen 10734
mp 667 2073 10735
intro 10736
dne 10737
intro 10738
mp 675 2073 2073
intro 10740
intro 10741
mp 677 2073 10742
intro 10743
dne 10744
mp 675 10739 10745
intro 10746
mp 380 2073 2073
intro 10748
intro 10749
mp 677 2073 10750
intro 10751
dne 10752
mp 380 10747 10753
intro 10754
mp 678 10755 2073
intro 10756
mp 668 2073 2073
intro 10758
intro 10759
mp 670 2073 10760
intro 10761
dne 10762
mp 668 10757 10763
intro 10764
mp 663 2073 2073
intro 10766
intro 10767
mp 670 2073 10768
intro 10769
dne 10770
mp 663 10765 10771
intro 10772
mp 671 10773 2073
intro 10774
intro 10775
gen 10776
gen 10777
gen 10778
gen 10779
mp 684 10574 10780
intro 10781
s 10589
+ 10783 1
= 10784 10589
imp 10785 89
all 10786
imp 10787 89
spec 186 646 2073
+ 10608 1
= 10790 10589
imp 10791 89
all 10792
imp 10793 89
= 10784 10608
imp 10795 89
all 10796
imp 10797 89
+ 7728 272
s 10799
+ 10800 1
+ 4833 132
= 10801 10802
imp 10803 89
all 10804
imp 10805 89
+ 10802 1
= 10807 5
imp 10808 89
all 10809
imp 10810 89
= 10801 5
imp 10812 89
all 10813
imp 10814 89
imp 10811 10815
imp 10806 10816
* 1286 132
+ 10818 589
s 10819
+ 10820 1
= 10821 17
imp 10822 89
all 10823
imp 10824 89
= 10821 5
imp 10826 89
all 10827
imp 10828 89
imp 113 10829
imp 10825 10830
all 10831
s 646
spec 130 10833 2073
spec 10832 649 10834
spec 10817 646 10835
+ 7366 640
+ 10837 1
= 10838 10608
imp 10839 89
all 10840
imp 10841 89
= 10784 10837
imp 10843 89
all 10844
imp 10845 89
+ 7728 866
= 10801 10847
imp 10848 89
all 10849
imp 10850 89
+ 10847 1
= 10852 5
imp 10853 89
all 10854
imp 10855 89
imp 10856 10815
imp 10851 10857
+ 645 638
spec 10832 10859 10834
spec 10858 649 10860
+ 7366 638
+ 10862 1
= 10863 10837
imp 10864 89
all 10865
imp 10866 89
= 10784 10862
imp 10868 89
all 10869
imp 10870 89
+ 7728 640
= 10801 10872
imp 10873 89
all 10874
imp 10875 89
+ 10872 1
= 10877 5
imp 10878 89
all 10879
imp 10880 89
imp 10881 10815
imp 10876 10882
+ 645 376
spec 10832 10884 10834
spec 10883 10859 10885
= 10833 10884
= 10783 1
imp 10888 10815
spec 115 10833 2073
spec 10889 10884 10890
= 1 10862
addS 645 117
law 10893
refl 10884
law 10895
subst 10892 10884 10833 10894 10896
mp 10887 10891 10897
mp 10871 10886 10898
+ 7366 1
= 10900 7366
imp 10901 89
all 10902
imp 10903 89
+ 7728 1
= 10905 7728
imp 10906 89
all 10907
imp 10908 89
= 4817 5
imp 10910 89
all 10911
imp 10912 89
+ 7728 5
= 10877 10914
imp 10915 89
all 10916
imp 10917 89
imp 10913 10918
imp 10909 10919
+ 10818 1
= 10921 10818
imp 10922 89
all 10923
imp 10924 89
+ 10818 17
+ 10926 1
+ 10818 5
= 10927 10928
imp 10929 89
all 10930
imp 10931 89
imp 113 10932
imp 10925 10933
all 10934
+ 8828 1
= 10936 117
imp 10937 89
all 10938
imp 10939 89
+ 8828 17
+ 10941 1
= 10942 140
imp 10943 89
all 10944
imp 10945 89
imp 113 10946
imp 10940 10947
all 10948
all 10949
spec 149 645 2073
spec 10950 645 10951
spec 10935 376 10952
spec 10920 638 10953
spec 97 645 2073
mp 10904 10954 10955
mp 644 10956 2073
mp 10867 10899 10957
mp 10846 10861 10958
+ 1021 1
= 10960 10608
imp 10961 89
all 10962
imp 10963 89
= 10838 1021
imp 10965 89
all 10966
imp 10967 89
= 10852 4833
imp 10969 89
all 10970
imp 10971 89
= 4834 5
imp 10973 89
all 10974
imp 10975 89
imp 10976 10856
imp 10972 10977
+ 10818 1286
+ 10979 1
= 10980 17
imp 10981 89
all 10982
imp 10983 89
= 10980 5
imp 10985 89
all 10986
imp 10987 89
imp 113 10988
imp 10984 10989
all 10990
spec 130 10859 2073
spec 10991 648 10992
spec 10978 649 10993
* 640 173
+ 10995 1
= 10996 1021
imp 10997 89
all 10998
imp 10999 89
= 10838 10995
imp 11001 89
all 11002
imp 11003 89
* 866 376
= 10852 11005
imp 11006 89
all 11007
imp 11008 89
+ 11005 1
= 11010 5
imp 11011 89
all 11012
imp 11013 89
imp 11014 10856
imp 11009 11015
* 638 6
spec 10991 11017 10992
spec 11016 648 11018
= 10859 11017
= 10837 1
imp 11021 10856
spec 115 10859 2073
spec 11022 11017 11023
= 1 10995
mulS 638 5
law 11026
refl 11017
law 11028
subst 11025 11017 10859 11027 11029
mp 11020 11024 11030
mp 11004 11019 11031
= 11010 1174
imp 11033 89
all 11034
imp 11035 89
imp 3617 11036
imp 7727 11037
= 4842 1286
imp 11039 89
all 11040
imp 11041 89
= 4848 1287
imp 11043 89
all 11044
imp 11045 89
imp 113 11046
imp 11042 11047
all 11048
= 8727 117
imp 11050 89
all 11051
imp 11052 89
* 2897 17
+ 11054 1
= 11055 153
imp 11056 89
all 11057
imp 11058 89
imp 113 11059
imp 11053 11060
all 11061
all 11062
spec 162 638 2073
spec 11063 638 11064
spec 11049 6 11065
spec 11038 1 11066
mp 7723 11067 7761
mp 191 11068 2073
mp 11000 11032 11069
mp 10968 10994 11070
= 649 649
spec 10962 17 2073
mp 11072 11073 10722
intro 11074
mp 10964 11071 11075
mp 10842 10959 11076
mp 10798 10836 11077
= 649 646
= 10608 1
imp 11080 10811
spec 115 649 2073
spec 11081 646 11082
= 1 10589
refl 646
law 11085
subst 11084 646 272 2073 11086
subst 11080 272 646 11087 2073
mp 11079 11083 11088
mp 10794 11078 11089
mp 10788 10789 11090
intro 11091
imp 209 89
spec 636 1 2073
spec 635 5 11094
mp 11093 11095 2073
mp 191 11092 11096
intro 11097
dne 11098
intro 11099
intro 11100
intro 11101
gen 11102
gen 11103
gen 11104
gen 11105
gen 11106
gen 11107
mp 659 10782 11108
intro 11109
imp 2660 89
spec 215 1 2073
spec 214 5 11112
imp 365 357
spec 211 5 2073
spec 11114 1 11115
mp 205 11116 2073
mp 209 11113 11117
subst 2660 1 5 2073 2669
mp 109 2659 11119
mp 113 2073 11120
intro 11121
mp 11111 11118 11122
intro 11123
gen 11124
gen 11125
mp 637 11110 11126
intro 11127
+ 5 263
= 11129 132
spec 9970 263 2073
* 5 505
+ 17 11132
= 11133 1
= 25 42
spec 15 5 2073
spec 11135 263 11136
subst 11134 264 132 10549 11137
mp 11130 11131 11138
intro 11139
mp 9972 2073 11140
intro 11141
gen 11142
mp 267 10542 11143
intro 11144
dne 11145
intro 11146
gen 11147
gen 11148
gen 11149
gen 11150
mp 634 11128 11151
intro 11152
* 6 272
s 11154
* 11155 1
* 9824 17
s 11157
= 11156 11158
imp 11159 89
all 11160
imp 11161 89
imp 4484 11162
all 11163
imp 11164 89
all 11165
imp 209 445
imp 322 11167
all 11168
* 6 589
s 11170
* 11171 1
* 8433 17
s 11173
= 11172 11174
imp 11175 89
all 11176
imp 11177 89
imp 500 11178
all 11179
imp 11180 89
all 11181
imp 11182 89
imp 11169 11183
imp 437 11184
spec 519 17 2073
spec 11185 5 11186
mp 570 11187 2073
mp 577 11188 2073
+ 9829 117
= 5 11190
imp 11191 89
all 11192
imp 11193 89
imp 11194 89
imp 10405 11195
imp 11196 89
imp 776 9466
imp 760 11198
all 11199
all 11200
imp 11201 89
imp 11197 11202
imp 11203 89
imp 11204 89
all 11205
imp 11206 89
s 10544
* 504 272
+ 11209 17
* 11208 11210
+ 272 11211
= 11212 539
imp 11213 89
all 11214
imp 11215 89
imp 11216 89
imp 537 11217
imp 11218 89
* 9851 117
s 11220
* 9850 596
+ 11222 132
* 11221 11223
+ 596 11224
= 11225 598
imp 11226 89
all 11227
imp 11228 89
imp 11229 89
imp 595 11230
imp 11231 89
imp 605 11232
imp 588 11233
all 11234
all 11235
imp 11236 89
imp 11219 11237
imp 11238 89
s 395
* 257 132
+ 11241 5
* 11240 11242
+ 132 11243
spec 11205 11244 2073
= 25 504
imp 11246 89
all 11247
imp 11248 89
imp 126 4495
spec 180 5 2073
spec 11250 257 11251
= 133 504
imp 11253 89
all 11254
imp 11255 89
= 25 132
imp 11257 89
all 11258
imp 11259 89
= 118 272
imp 11261 89
all 11262
imp 11263 89
imp 3546 126
imp 11264 11265
imp 113 712
imp 1319 11267
all 11268
spec 130 5 2073
spec 11269 117 11270
spec 11266 257 11271
mp 11260 11272 2073
+ 8331 1
= 11274 504
imp 11275 89
all 11276
imp 11277 89
= 133 8331
imp 11279 89
all 11280
imp 11281 89
* 51 272
= 1334 11283
imp 11284 89
all 11285
imp 11286 89
+ 11283 1
= 11288 5
imp 11289 89
all 11290
imp 11291 89
imp 11292 3546
imp 11287 11293
imp 113 9264
imp 3348 11295
all 11296
spec 130 117 2073
spec 11297 3844 11298
spec 11294 257 11299
= 117 3844
imp 7242 3546
spec 115 117 2073
spec 11302 3844 11303
= 1 8331
spec 56 117 2073
refl 3844
law 11307
subst 11305 3844 117 11306 11308
mp 11301 11304 11309
mp 11282 11300 11310
= 133 132
imp 11312 89
all 11313
imp 11314 89
= 309 376
imp 11316 89
all 11317
imp 11318 89
= 309 638
imp 11320 89
all 11321
imp 11322 89
= 11288 645
imp 11324 89
all 11325
imp 11326 89
imp 3546 11327
imp 11323 11328
= 309 640
imp 11330 89
all 11331
imp 11332 89
+ 3766 1
= 11334 1021
imp 11335 89
all 11336
imp 11337 89
imp 113 11338
imp 11333 11339
all 11340
= 11334 153
imp 11342 89
all 11343
imp 11344 89
imp 113 11345
imp 570 11346
all 11347
all 11348
spec 162 51 2073
spec 11349 173 11350
spec 11341 117 11351
spec 11329 117 11352
spec 313 17 2073
mp 11319 11353 11354
spec 97 117 2073
mp 11315 11355 11356
mp 11278 11311 11357
mp 11256 11273 11358
mp 11249 11252 11359
mp 537 2073 11360
* 1 11242
+ 11362 132
* 11363 258
+ 11364 5
= 11244 11365
spec 11214 11363 2073
s 547
* 11368 11210
+ 272 11369
* 1 11210
+ 11371 272
* 11372 505
+ 11373 17
= 11370 11374
s 10406
* 9823 589
+ 11377 5
* 11376 11378
+ 589 11379
* 1 11378
+ 11381 589
* 11382 9824
+ 11383 5
= 11380 11384
all 11385
s 10429
* 9850 17
+ 11388 5
* 11387 11389
+ 17 11390
* 1 11389
+ 11392 17
* 11393 9851
+ 11394 5
= 11391 11395
all 11396
all 11397
spec 532 257 2073
spec 11398 132 11399
spec 11386 5 11400
spec 11375 1 11401
mp 11366 11367 11402
intro 11403
mp 11216 11361 11404
intro 11405
mp 11219 2073 11406
= 10484 11224
imp 11408 89
all 11409
imp 11410 89
* 8990 1
= 11412 5
imp 11413 89
all 11414
imp 11415 89
+ 767 5
= 11417 9027
imp 11418 89
all 11419
imp 11420 89
imp 11421 89
imp 9026 11422
imp 11423 89
imp 11416 11424
imp 9034 11425
+ 11377 117
* 11158 11427
= 174 9036
imp 11429 89
all 11430
imp 11431 89
+ 9041 17
= 800 11433
imp 11434 89
all 11435
imp 11436 89
imp 11437 89
imp 11432 11438
imp 11439 89
* 9036 1
= 11441 5
imp 11442 89
all 11443
imp 11444 89
+ 800 5
= 11446 11433
imp 11447 89
all 11448
imp 11449 89
imp 11450 89
imp 11432 11451
imp 11452 89
imp 11445 11453
imp 11440 11454
all 11455
= 174 9591
imp 11457 89
all 11458
imp 11459 89
+ 9596 17
= 1239 11461
imp 11462 89
all 11463
imp 11464 89
imp 11465 89
imp 11460 11466
imp 11467 89
* 9591 1
= 11469 5
imp 11470 89
all 11471
imp 11472 89
+ 1239 5
= 11474 11461
imp 11475 89
all 11476
imp 11477 89
imp 11478 89
imp 11460 11479
imp 11480 89
imp 11473 11481
imp 11468 11482
all 11483
all 11484
= 1583 539
imp 11486 89
all 11487
imp 11488 89
imp 11489 89
imp 537 11490
imp 11491 89
+ 1583 5
= 11493 539
imp 11494 89
all 11495
imp 11496 89
imp 11497 89
imp 537 11498
imp 11499 89
imp 551 11500
imp 11492 11501
all 11502
all 11503
all 11504
spec 565 589 2073
spec 11505 272 11506
spec 11485 5 11507
spec 11456 1 11508
spec 11426 11428 11509
mp 605 11510 2073
= 10484 11221
imp 11512 89
all 11513
imp 11514 89
* 866 596
s 11516
* 11517 132
s 11518
= 11412 11519
imp 11520 89
all 11521
imp 11522 89
* 11519 5
= 11412 11524
imp 11525 89
all 11526
imp 11527 89
imp 11523 11528
= 11441 17
imp 11530 89
all 11531
imp 11532 89
= 11441 69
imp 11534 89
all 11535
imp 11536 89
imp 11533 11537
all 11538
spec 342 11155 2073
spec 11539 11158 11540
spec 11529 11427 11541
= 7 589
imp 11543 89
all 11544
imp 11545 89
* 6 596
s 11547
* 11548 1
= 11549 11519
imp 11550 89
all 11551
imp 11552 89
imp 11546 11553
spec 11554 5 2073
mp 588 11555 2073
mp 11515 11542 11556
mp 11411 11511 11557
intro 11558
intro 11559
gen 11560
gen 11561
mp 11236 11407 11562
intro 11563
mp 11239 11245 11564
intro 11565
mp 11207 2073 11566
intro 11567
gen 11568
mp 11166 11189 11569
intro 11570
dne 11571
intro 11572
intro 11573
intro 11574
gen 11575
gen 11576
gen 11577
gen 11578
mp 629 11153 11579
intro 11580
mp 537 2073 2073
intro 11582
intro 11583
mp 545 2073 11584
intro 11585
dne 11586
mp 537 2073 11587
mp 543 2073 2073
intro 11589
intro 11590
mp 545 2073 11591
intro 11592
dne 11593
+ 589 17
= 11595 11190
imp 11596 89
all 11597
imp 11598 89
= 10406 17
imp 11600 89
all 11601
+ 596 117
+ 9856 132
= 11603 11604
imp 11605 89
all 11606
imp 11607 89
* 8 9824
+ 11609 117
= 11595 11610
spec 11606 8 2073
* 18 9851
+ 11613 132
= 6764 11614
* 5 9824
+ 11616 117
refl 589
law 11618
subst 2231 589 11617 2073 11619
* 17 9851
+ 11621 132
+ 11622 1
= 11623 11614
* 9851 5
= 1 11625
refl 10406
law 11627
subst 11626 10406 17 2073 11628
subst 1510 17 10406 11629 7252
+ 11622 11625
= 11631 1
* 1 5845
* 5 5845
+ 273 117
+ 11634 11635
+ 5 11636
+ 5836 11637
+ 11633 11638
+ 1 11639
= 1 11614
= 11614 1
+ 11634 273
+ 5 11643
+ 5836 11644
+ 11633 11645
+ 1 11646
+ 11647 117
* 272 589
* 5 11649
* 17 11649
+ 11651 7243
+ 17 11652
+ 927 11653
+ 11650 11654
+ 5 11655
+ 11656 132
= 11657 1
+ 11646 117
+ 1 11659
+ 11655 132
+ 5 11661
= 11662 8
= 11661 1
+ 11645 117
+ 11633 11665
+ 11654 132
+ 11650 11667
+ 11650 1
= 11668 11669
= 11667 1
+ 11644 117
+ 5836 11672
+ 11653 132
+ 927 11674
+ 927 1
= 11675 11676
= 11674 1
+ 11643 117
+ 5 11679
+ 11652 132
+ 17 11681
= 11682 25
+ 11652 1
+ 7243 1
+ 11651 11685
= 11684 11686
* 589 596
* 117 11688
+ 11689 5
+ 11690 1
+ 11689 8
= 11691 11692
all 11693
spec 23 11634 2073
spec 11694 273 11695
spec 11687 117 11696
refl 11680
law 11698
subst 11683 11679 11636 11697 11699
+ 11653 1
+ 17 11684
= 11701 11702
+ 117 8
= 164 11704
all 11705
spec 23 5 2073
spec 11706 11643 11707
spec 11703 117 11708
subst 11678 11680 11637 11700 11709
refl 11673
law 11711
subst 11677 11672 11637 11710 11712
+ 11654 1
+ 927 11701
= 11714 11715
+ 5267 5
+ 11717 1
+ 5267 8
= 11718 11719
all 11720
spec 23 5836 2073
spec 11721 11644 11722
spec 11716 117 11723
subst 11671 11673 11638 11713 11724
refl 11666
law 11726
subst 11670 11665 11638 11725 11727
+ 11655 1
+ 11650 11714
= 11729 11730
* 17 11688
+ 11732 5
+ 11733 1
+ 11732 8
= 11734 11735
all 11736
spec 23 11633 2073
spec 11737 11645 11738
spec 11731 117 11739
subst 11664 11666 11639 11728 11740
refl 11660
law 11742
subst 11663 11659 11639 11741 11743
+ 11656 1
+ 5 11729
= 11745 11746
spec 23 1 2073
spec 22 11646 11748
spec 11747 117 11749
subst 11658 11660 11640 11744 11750
= 11614 4776
= 11613 1
+ 5845 272
+ 51 11754
* 13 11755
+ 5 17
+ 11649 589
+ 51 11758
* 11757 11759
= 11760 1
+ 11633 5836
+ 1 11762
+ 11763 11644
+ 11650 927
+ 5 11765
+ 11766 11653
= 11767 1
+ 11762 11644
+ 1 11769
+ 11765 11653
+ 5 11771
= 11772 8
+ 11765 1
+ 11650 11676
= 11774 11775
spec 11737 5836 11738
spec 11776 11644 11777
refl 11770
law 11779
subst 11773 11769 11646 11778 11780
+ 11766 1
+ 5 11774
= 11782 11783
spec 22 11762 11748
spec 11784 11644 11785
subst 11768 11770 11647 11781 11786
* 1 11755
* 5 11755
+ 11788 11789
* 5 11759
* 17 11759
+ 11791 11792
= 11793 1
+ 11763 11789
+ 11766 11792
= 11796 11782
= 11792 1
* 5 51
* 5 11754
+ 11799 11800
* 17 51
* 17 11758
+ 11802 11803
= 11804 1
+ 5 11800
+ 17 11803
= 11807 25
+ 11649 1
* 17 11809
+ 11651 70
= 11810 11811
* 117 8
+ 153 331
= 11813 11814
all 11815
spec 74 5 2073
spec 11816 5845 11817
spec 11812 272 11818
refl 11806
law 11820
subst 11808 11800 11643 11819 11821
+ 1 11803
= 11804 11823
refl 11801
law 11825
subst 11824 11799 5 6474 11826
subst 11805 11806 11644 11822 11827
* 17 309
+ 11802 70
= 11829 11830
spec 11816 51 11817
spec 11831 11754 11832
subst 11798 11801 11644 11828 11833
refl 11795
law 11835
subst 11797 11789 11644 11834 11836
+ 1 11792
= 11793 11838
= 11791 1
* 1 11754
+ 52 11841
* 5 11758
+ 11799 11843
= 11844 1
+ 1 11841
+ 5 11843
= 11847 8
* 5 11809
+ 11650 59
= 11849 11850
spec 74 1 2073
spec 73 5845 11852
spec 11851 272 11853
refl 11846
law 11855
subst 11848 11841 11762 11854 11856
+ 1 11843
= 11844 11858
spec 53 1 2073
refl 11842
law 11861
subst 11859 52 1 11860 11862
subst 11845 11846 11763 11857 11863
* 5 309
+ 11799 59
= 11865 11866
spec 73 51 11852
spec 11867 11754 11868
subst 11840 11842 11763 11864 11869
refl 11790
law 11871
subst 11839 11788 11763 11870 11872
subst 11794 11795 11764 11837 11873
* 11757 1
+ 59 70
= 11875 11876
spec 80 1 2073
spec 79 5 11878
spec 11877 11755 11879
subst 11761 11790 11764 11874 11880
subst 11761 11764 11647 11787 11881
* 13 9824
* 11757 9851
= 11884 11875
= 9851 1
+ 11754 51
+ 11758 51
= 11888 1
+ 51 272
+ 5845 11890
+ 11649 309
+ 51 11809
= 11892 11893
+ 11688 8
+ 11688 1
+ 5 11896
= 11895 11897
all 11898
spec 34 5845 2073
spec 11899 51 11900
spec 11894 272 11901
+ 5845 6803
+ 589 51
+ 11649 11904
= 11905 11809
+ 1 589
= 1577 11907
spec 15 272 2073
spec 11908 51 11909
refl 11903
law 11911
subst 11906 6803 11890 11910 11912
+ 11758 1
+ 11649 1577
= 11914 11915
+ 11688 5
+ 11917 1
= 11918 11895
all 11919
spec 23 5845 2073
spec 11920 272 11921
spec 11916 51 11922
subst 11889 11903 11891 11913 11923
subst 11889 11891 11755 11902 11924
s 11754
= 1 11888
+ 11754 0
s 11928
+ 11758 0
s 11930
= 11931 198
add0 11754
law 11933
refl 11929
law 11935
subst 11932 11928 11754 11934 11936
addS 11754 0
law 11938
subst 11889 11929 11926 11937 11939
refl 11887
law 11941
subst 11927 11887 11926 11940 11942
= 9851 198
= 9850 1
* 4742 272
* 11890 589
= 11947 1
+ 272 5845
spec 11908 5845 11909
+ 11283 5845
* 51 589
+ 11952 11649
+ 1 11649
= 11953 11954
spec 56 272 2073
refl 11951
law 11957
subst 11955 11283 272 11956 11958
* 11890 1
+ 55 1273
= 11960 11961
spec 4768 132 4769
spec 11962 272 11963
subst 11948 11951 11949 11959 11964
subst 11948 11949 11754 11950 11965
= 9850 4140
= 640 1
= 1 6803
= 6803 1
= 6399 198
add0 132
law 11972
refl 4786
law 11974
subst 11971 4785 132 11973 11975
addS 132 0
law 11977
subst 11970 4786 638 11976 11978
refl 4780
law 11980
subst 11969 4780 638 11979 11981
subst 11968 4780 4742 6806 11982
refl 9823
law 11984
subst 11967 638 4742 11983 11985
subst 11945 11946 11754 11966 11986
refl 9824
law 11988
subst 11944 9823 11754 11987 11989
subst 11886 11926 11887 11943 11990
subst 11886 11887 11755 11925 11991
refl 11883
law 11993
subst 11885 9824 11755 11992 11994
= 11613 9856
spec 11135 1 11136
refl 11609
law 11998
subst 11996 8 13 11997 11999
subst 11753 11883 11756 11995 12000
subst 11753 11756 11647 11882 12001
refl 11610
law 12003
subst 11752 11609 11647 12002 12004
subst 11642 11648 11640 11751 12005
subst 11641 11610 11640 12006 12004
+ 11637 11763
+ 7243 132
+ 11651 12009
+ 17 12010
+ 12011 11766
= 12012 1
+ 5836 11636
+ 11633 12014
+ 1 12015
+ 5 12016
+ 927 12010
+ 11650 12018
+ 5 12019
+ 17 12020
= 12021 1
+ 5 12015
+ 1 12023
+ 17 12019
+ 5 12025
= 12026 8
= 12025 1
+ 5 12014
+ 11633 12029
+ 17 12018
+ 11650 12031
= 12032 11669
+ 17 11676
+ 927 25
= 12034 12035
+ 5 118
= 11704 12037
all 12038
spec 34 5 2073
spec 12039 5836 12040
spec 12036 11636 12041
refl 12030
law 12043
subst 12033 12029 11638 12042 12044
+ 17 11669
+ 11650 25
= 12046 12047
spec 12039 11633 12040
spec 12048 12014 12049
subst 12028 12030 11639 12045 12050
refl 12024
law 12052
subst 12027 12023 11639 12051 12053
spec 12039 1 12040
spec 32 12015 12055
subst 12022 12024 11640 12054 12056
+ 11636 11763
+ 5 12058
+ 12010 11766
+ 17 12060
= 12061 25
= 12060 1
+ 5836 11635
+ 11633 12064
+ 1 12065
+ 11634 12066
+ 927 12009
+ 11650 12068
+ 5 12069
+ 11651 12070
= 12071 1
+ 11634 12065
+ 1 12073
+ 11651 12069
+ 5 12075
= 12076 8
= 12075 1
+ 11634 12064
+ 11633 12079
+ 11651 12068
+ 11650 12081
= 12082 11669
+ 11651 11676
+ 11651 1
+ 927 12085
= 12084 12086
+ 11689 1
+ 5 12088
= 11692 12089
all 12090
spec 34 11634 2073
spec 12091 5836 12092
spec 12087 11635 12093
refl 12080
law 12095
subst 12083 12079 12014 12094 12096
+ 11651 11669
+ 11650 12085
= 12098 12099
spec 12091 11633 12092
spec 12100 12064 12101
subst 12078 12080 12015 12097 12102
refl 12074
law 12104
subst 12077 12073 12015 12103 12105
+ 11651 8
+ 5 12085
= 12107 12108
spec 12091 1 12092
spec 12109 12065 12110
subst 12072 12074 12016 12106 12111
+ 11635 11763
+ 11634 12113
+ 12009 11766
+ 11651 12115
= 12116 12085
= 12115 1
+ 5836 117
+ 11633 12119
+ 1 12120
+ 273 12121
+ 927 132
+ 11650 12123
+ 5 12124
+ 7243 12125
= 12126 1
+ 273 12120
+ 1 12128
+ 7243 12124
+ 5 12130
= 12131 8
= 12130 1
+ 273 12119
+ 11633 12134
+ 7243 12123
+ 11650 12136
= 12137 11669
+ 7243 11676
+ 927 11685
= 12139 12140
+ 8053 8
+ 8053 1
+ 5 12143
= 12142 12144
all 12145
spec 34 273 2073
spec 12146 5836 12147
spec 12141 117 12148
refl 12135
law 12150
subst 12138 12134 12064 12149 12151
+ 7243 11669
+ 11650 11685
= 12153 12154
spec 12146 11633 12147
spec 12155 12119 12156
subst 12133 12135 12065 12152 12157
refl 12129
law 12159
subst 12132 12128 12065 12158 12160
+ 7243 8
+ 5 11685
= 12162 12163
spec 12146 1 12147
spec 12164 12120 12165
subst 12127 12129 12066 12161 12166
+ 117 11763
+ 273 12168
+ 132 11766
+ 7243 12170
= 12171 11685
= 12170 1
+ 117 11762
+ 1 12174
+ 132 11765
+ 5 12176
= 12177 8
= 12176 1
+ 117 5836
+ 11633 12180
+ 132 927
+ 11650 12182
= 12183 11669
spec 4777 5836 4778
refl 12181
law 12186
subst 12184 12180 12119 12185 12187
+ 132 11669
+ 11650 133
= 12189 12190
+ 272 8
+ 5 1334
= 12192 12193
all 12194
spec 34 117 2073
spec 12195 11633 12196
spec 12191 5836 12197
subst 12179 12181 12120 12188 12198
refl 12175
law 12200
subst 12178 12174 12120 12199 12201
spec 12195 1 12196
spec 6797 11762 12203
subst 12173 12175 12121 12202 12204
refl 12169
law 12206
subst 12172 12168 12121 12205 12207
+ 12009 1
+ 7243 133
= 12209 12210
+ 8053 5
+ 12212 1
= 12213 12142
all 12214
spec 23 273 2073
spec 12215 117 12216
spec 12211 11763 12217
subst 12118 12169 12122 12208 12218
subst 12118 12122 12066 12167 12219
refl 12114
law 12221
subst 12117 12113 12066 12220 12222
+ 12010 1
+ 11651 12209
= 12224 12225
spec 11694 11635 11695
spec 12226 11763 12227
subst 12063 12114 12067 12223 12228
subst 12063 12067 12016 12112 12229
refl 12059
law 12231
subst 12062 12058 12016 12230 12232
+ 12011 1
+ 17 12224
= 12234 12235
spec 11706 11636 11707
spec 12236 11763 12237
subst 12013 12059 12017 12233 12238
subst 12013 12017 11640 12057 12239
+ 11637 10406
+ 12011 11625
= 12242 12234
= 11625 1
* 11755 1
* 11759 5
= 12246 1
* 11754 1
+ 55 12248
* 11758 5
+ 238 12250
= 12251 1
+ 1 12248
+ 5 12250
= 12254 8
= 12250 1
+ 5889 1273
* 11649 5
+ 12258 2386
= 12259 1
+ 11633 1273
+ 11650 2386
= 12262 11669
= 1623 4140
spec 66 272 2073
spec 12264 1 12265
refl 12261
law 12267
subst 12263 1273 5836 12266 12268
+ 1 2386
= 12259 12270
= 12258 1
* 132 5836
* 272 927
= 12274 1
* 4600 272
* 273 1
* 5 1273
= 12277 12278
spec 85 132 4254
spec 12279 272 12280
* 1418 272
* 3861 589
= 12283 4140
spec 5837 1 5838
refl 12282
law 12286
subst 12284 1418 4600 12285 12287
= 1 12283
spec 7980 1 7981
spec 5874 272 12290
subst 12289 12282 12273 12291 12287
subst 12275 12282 12276 12288 12292
subst 12275 12276 11633 12281 12293
* 272 2386
= 12295 1273
refl 5890
law 12297
subst 12296 1273 5836 12266 12298
* 11649 1
* 272 1623
= 12300 12301
spec 7980 272 7981
spec 12302 1 12303
subst 12272 5890 12273 12299 12304
subst 12272 12273 11633 12294 12305
refl 12257
law 12307
subst 12271 5889 11633 12306 12308
subst 12260 12261 11762 12269 12309
* 11758 1
+ 12300 1623
= 12311 12312
* 11917 1
* 11688 1
+ 12315 59
= 12314 12316
all 12317
spec 80 5845 2073
spec 12318 272 12319
spec 12313 1 12320
subst 12256 12257 11762 12310 12321
refl 12253
law 12323
subst 12255 12248 11762 12322 12324
+ 1 12250
= 12251 12326
refl 12249
law 12328
subst 12327 55 1 3710 12329
subst 12252 12253 11763 12325 12330
* 11759 1
+ 55 12311
= 12332 12333
spec 4768 11754 4769
spec 12334 1 12335
subst 12247 12249 11763 12331 12336
= 11625 64
subst 12338 9824 11755 11992 11628
subst 12244 12245 11763 12337 12339
refl 12241
law 12341
subst 12243 10406 11763 12340 12342
+ 1 11625
= 11631 12344
= 11622 1
= 11622 4776
= 11621 1
= 11621 70
refl 11616
law 12350
subst 12349 9824 11755 11992 12351
subst 12348 11789 11644 11834 12352
refl 11617
law 12354
subst 12347 11616 11644 12353 12355
subst 12346 11672 11637 11710 12356
+ 11617 10406
refl 12358
law 12359
subst 12345 11617 11637 12357 12360
subst 11632 12241 12008 12343 12361
subst 11632 12008 11640 12240 12362
subst 11632 11640 11610 12007 12363
subst 11624 10406 17 11630 12364
subst 11615 11617 589 11620 12365
mp 11611 11612 12366
intro 12367
mp 11608 2073 12368
intro 12369
gen 12370
mp 11602 2073 12371
intro 12372
dne 12373
mp 11599 2073 12374
intro 12375
gen 12376
mp 542 11594 12377
intro 12378
dne 12379
mp 556 11588 12380
intro 12381
intro 12382
intro 12383
gen 12384
gen 12385
gen 12386
gen 12387
gen 12388
mp 566 11581 12389
intro 12390
+ 2091 17
* 743 12392
+ 117 12393
= 12394 1
* 1 4588
* 1 5277
* 117 117
* 17 12398
* 1 12399
+ 17 5277
+ 5 12401
+ 12400 12402
+ 12397 12403
+ 12396 12404
+ 64 12405
* 5 12392
+ 12407 117
* 12408 638
+ 12409 17
= 1 12410
= 12410 1
+ 12400 12401
+ 12397 12413
+ 12396 12414
+ 64 12415
+ 12416 5
* 5 4593
* 132 132
* 117 12419
* 5 12420
+ 117 5841
+ 12421 12422
+ 5842 12423
+ 12418 12424
+ 4229 12425
+ 12426 17
= 12427 1
+ 12415 5
+ 64 12429
+ 12425 17
+ 4229 12431
+ 4229 1
= 12432 12433
= 12431 1
+ 12414 5
+ 12396 12436
+ 12424 17
+ 12418 12438
+ 12418 1
= 12439 12440
= 12438 1
+ 12413 5
+ 12397 12443
+ 12423 17
+ 5842 12445
+ 5842 1
= 12446 12447
= 12445 1
+ 12401 5
+ 12400 12450
+ 12422 17
+ 12421 12452
+ 12421 1
= 12453 12454
= 12452 1
+ 5 5277
+ 17 12457
+ 117 25
+ 17 118
= 12459 12460
spec 6798 5 6799
spec 12461 5277 12462
+ 5277 5
+ 17 12464
+ 5841 17
+ 117 12466
= 12467 118
+ 5841 1
+ 1 5841
= 12469 12470
spec 15 5277 2073
spec 12471 5 12472
refl 12465
law 12474
subst 12468 12464 12457 12473 12475
+ 12422 1
+ 117 12469
= 12477 12478
spec 6816 5277 6817
spec 12479 5 12480
subst 12456 12465 12458 12476 12481
subst 12456 12458 12402 12463 12482
refl 12451
law 12484
subst 12455 12450 12402 12483 12485
+ 12423 1
+ 12421 12477
= 12487 12488
* 272 272
* 132 12490
* 17 12491
+ 12492 5
+ 12493 1
+ 12492 8
= 12494 12495
all 12496
spec 23 12400 2073
spec 12497 12401 12498
spec 12489 5 12499
subst 12449 12451 12403 12486 12500
refl 12444
law 12502
subst 12448 12443 12403 12501 12503
+ 12424 1
+ 5842 12487
= 12505 12506
* 17 5845
+ 12508 5
+ 12509 1
+ 12508 8
= 12510 12511
all 12512
spec 23 12397 2073
spec 12513 12413 12514
spec 12507 5 12515
subst 12442 12444 12404 12504 12516
refl 12437
law 12518
subst 12441 12436 12404 12517 12519
+ 12425 1
+ 12418 12505
= 12521 12522
* 17 874
+ 12524 5
+ 12525 1
+ 12524 8
= 12526 12527
all 12528
spec 23 12396 2073
spec 12529 12414 12530
spec 12523 5 12531
subst 12435 12437 12405 12520 12532
refl 12430
law 12534
subst 12434 12429 12405 12533 12535
+ 12426 1
+ 4229 12521
= 12537 12538
+ 12464 1
+ 5277 8
= 12540 12541
all 12542
spec 23 64 2073
spec 12543 12415 12544
spec 12539 5 12545
subst 12428 12430 12406 12536 12546
= 12410 42
= 12409 1
+ 12397 17
+ 64 12550
* 12551 4740
+ 5842 117
+ 4229 12553
* 12554 4742
= 12555 1
+ 64 12396
+ 12557 12414
+ 4229 12418
+ 12559 1
+ 4229 12440
= 12560 12561
spec 12543 12396 12544
spec 12562 12414 12563
* 64 4740
* 12550 4740
+ 12565 12566
* 4229 4742
* 12553 4742
+ 12568 12569
= 12570 1
+ 12557 12566
+ 12559 12569
= 12573 12560
= 12569 1
+ 12397 12400
+ 12576 12401
+ 5842 12421
+ 12578 1
+ 5842 12454
= 12579 12580
spec 12513 12400 12514
spec 12581 12401 12582
* 12397 4740
* 17 4740
+ 12584 12585
* 5842 4742
* 117 4742
+ 12587 12588
= 12589 1
+ 12576 12585
+ 12578 12588
= 12592 12579
= 12588 1
+ 11802 5277
* 117 51
+ 12596 5841
= 12597 12470
spec 53 17 2073
refl 12595
law 12600
subst 12598 11802 17 12599 12601
* 117 309
+ 12596 331
= 12603 12604
* 132 8
+ 3822 1418
= 12606 12607
all 12608
spec 74 17 2073
spec 12609 51 12610
spec 12605 117 12611
subst 12594 12595 12401 12602 12612
refl 12591
law 12614
subst 12593 12585 12401 12613 12615
+ 1 12588
= 12589 12617
= 12587 1
* 12397 51
* 12397 117
+ 12620 12621
* 5842 51
* 5842 132
+ 12623 12624
= 12625 1
+ 12397 12621
+ 5842 12624
= 12628 12447
= 12624 1
* 5277 117
* 1 12631
* 5841 132
* 5 12633
= 12634 59
* 5841 1
* 117 1418
= 12636 12637
all 6686
spec 86 17 2073
spec 12639 117 12640
spec 12638 117 12641
refl 12632
law 12643
subst 12635 12631 12399 12642 12644
* 5842 1
* 5 12636
= 12646 12647
spec 85 5277 4254
spec 12648 117 12649
subst 12630 12632 12400 12645 12650
refl 12627
law 12652
subst 12629 12621 12400 12651 12653
+ 1 12624
= 12625 12655
spec 53 12397 2073
refl 12622
law 12658
subst 12656 12620 12397 12657 12659
subst 12626 12627 12576 12654 12660
* 5842 309
+ 12623 12646
= 12662 12663
* 12508 8
* 12508 5
* 12508 1
+ 12666 12667
= 12665 12668
all 12669
spec 74 12397 2073
spec 12670 51 12671
spec 12664 117 12672
subst 12619 12622 12576 12661 12673
refl 12586
law 12675
subst 12618 12584 12576 12674 12676
subst 12590 12591 12577 12616 12677
* 12553 1
+ 12646 331
= 12679 12680
* 12509 1
+ 12667 59
= 12682 12683
all 12684
spec 80 12397 2073
spec 12685 17 12686
spec 12681 4740 12687
subst 12575 12586 12577 12678 12688
subst 12575 12577 12414 12583 12689
refl 12572
law 12691
subst 12574 12566 12414 12690 12692
+ 1 12569
= 12570 12694
= 12568 1
* 64 51
* 64 117
+ 12697 12698
* 4229 51
* 4229 132
+ 12700 12701
= 12702 1
+ 64 12698
+ 4229 12701
= 12705 12433
* 4229 1
* 5 70
= 12707 12708
spec 85 5 4254
spec 12709 117 12710
refl 12704
law 12712
subst 12706 12698 12396 12711 12713
+ 1 12701
= 12702 12715
spec 53 64 2073
refl 12699
law 12718
subst 12716 12697 64 12717 12719
subst 12703 12704 12557 12714 12720
* 4229 309
+ 12700 12707
= 12722 12723
* 5277 8
* 5277 5
* 5277 1
+ 12726 12727
= 12725 12728
all 12729
spec 74 64 2073
spec 12730 51 12731
spec 12724 117 12732
subst 12696 12699 12557 12721 12733
refl 12567
law 12735
subst 12695 12565 12557 12734 12736
subst 12571 12572 12558 12693 12737
* 12554 1
+ 12707 12679
= 12739 12740
* 12464 1
+ 12727 59
= 12742 12743
all 12744
spec 80 64 2073
spec 12745 12550 12746
spec 12741 4740 12747
subst 12556 12567 12558 12738 12748
subst 12556 12558 12416 12564 12749
* 12551 376
* 12554 638
= 12752 12739
refl 12751
law 12754
subst 12753 376 4740 4799 12755
* 1 638
= 12409 12757
= 12408 1
+ 64 12397
+ 12760 17
+ 4229 5842
+ 12762 1
+ 4229 12447
= 12763 12764
spec 12543 12397 12544
spec 12765 17 12766
= 12408 6764
= 12407 1
* 1 12457
* 5 25
+ 4229 59
= 12771 12772
spec 73 5 11852
spec 12773 5277 12774
= 12407 59
= 12392 1
= 12392 42
spec 4601 17 4602
refl 522
law 12780
subst 12778 426 5277 12779 12781
subst 12777 12464 12457 12473 12782
refl 525
law 12784
subst 12776 522 12457 12783 12785
subst 12769 12770 12760 12775 12786
refl 526
law 12788
subst 12768 525 12760 12787 12789
subst 12759 12761 12551 12767 12790
refl 527
law 12792
subst 12758 526 12551 12791 12793
subst 12549 12751 12552 12756 12794
subst 12549 12552 12416 12750 12795
refl 528
law 12797
subst 12548 527 12416 12796 12798
subst 12412 12417 12406 12547 12799
subst 12411 528 12406 12800 12798
+ 12400 12457
+ 12397 12802
+ 12396 12803
+ 64 12804
+ 17 12805
+ 17 5841
+ 12421 12807
+ 5842 12808
+ 12418 12809
+ 4229 12810
+ 117 12811
= 12812 1
+ 17 12804
+ 64 12814
+ 117 12810
+ 4229 12816
= 12817 12433
= 12816 1
+ 17 12803
+ 12396 12820
+ 117 12809
+ 12418 12822
= 12823 12440
= 12822 1
+ 17 12802
+ 12397 12826
+ 117 12808
+ 5842 12828
= 12829 12447
= 12828 1
+ 12400 12458
+ 117 12807
+ 12421 12833
= 12834 12454
refl 12832
law 12836
subst 12835 12458 12402 12463 12837
+ 117 12454
+ 12421 118
= 12839 12840
spec 6798 12400 6799
spec 12841 12457 12842
subst 12831 12832 12403 12838 12843
refl 12827
law 12845
subst 12830 12826 12403 12844 12846
+ 117 12447
+ 5842 118
= 12848 12849
spec 6798 12397 6799
spec 12850 12802 12851
subst 12825 12827 12404 12847 12852
refl 12821
law 12854
subst 12824 12820 12404 12853 12855
+ 117 12440
+ 12418 118
= 12857 12858
spec 6798 12396 6799
spec 12859 12803 12860
subst 12819 12821 12405 12856 12861
refl 12815
law 12863
subst 12818 12814 12405 12862 12864
+ 117 12433
+ 4229 118
= 12866 12867
spec 6798 64 6799
spec 12868 12804 12869
subst 12813 12815 12406 12865 12870
= 12394 118
= 12393 1
+ 1 1048
+ 51 12874
* 12875 12457
+ 5 5848
+ 51 12877
* 12878 12807
= 12879 1
+ 12396 12576
+ 64 12881
+ 12457 12882
+ 12418 12578
+ 4229 12884
+ 12807 12885
= 12886 1
+ 12400 5277
+ 12397 12888
+ 12396 12889
+ 64 12890
+ 5 12891
+ 12421 5841
+ 5842 12893
+ 12418 12894
+ 4229 12895
+ 17 12896
= 12897 1
+ 5 12890
+ 64 12899
+ 17 12895
+ 4229 12901
= 12902 12433
= 12901 1
+ 5 12889
+ 12396 12905
+ 17 12894
+ 12418 12907
= 12908 12440
= 12907 1
+ 5 12888
+ 12397 12911
+ 17 12893
+ 5842 12913
= 12914 12447
+ 17 12454
+ 12421 25
= 12916 12917
spec 12039 12400 12040
spec 12918 5277 12919
refl 12912
law 12921
subst 12915 12911 12802 12920 12922
+ 17 12447
+ 5842 25
= 12924 12925
spec 12039 12397 12040
spec 12926 12888 12927
subst 12910 12912 12803 12923 12928
refl 12906
law 12930
subst 12909 12905 12803 12929 12931
+ 17 12440
+ 12418 25
= 12933 12934
spec 12039 12396 12040
spec 12935 12889 12936
subst 12904 12906 12804 12932 12937
refl 12900
law 12939
subst 12903 12899 12804 12938 12940
+ 17 12433
+ 4229 25
= 12942 12943
spec 12039 64 12040
spec 12944 12890 12945
subst 12898 12900 12805 12941 12946
+ 5277 12882
+ 5 12948
+ 5841 12885
+ 17 12950
= 12951 25
= 12950 1
+ 5277 12881
+ 64 12954
+ 5841 12884
+ 4229 12956
= 12957 12433
= 12956 1
+ 5277 12576
+ 12396 12960
+ 5841 12578
+ 12418 12962
= 12963 12440
= 12962 1
+ 5277 12400
+ 12397 12966
+ 5841 12421
+ 5842 12968
= 12969 12447
spec 12471 12400 12472
refl 12967
law 12972
subst 12970 12966 12888 12971 12973
+ 5841 12447
+ 5842 12469
= 12975 12976
+ 5845 8
+ 5845 1
+ 5 12979
= 12978 12980
all 12981
spec 34 5277 2073
spec 12982 12397 12983
spec 12977 12400 12984
subst 12965 12967 12889 12974 12985
refl 12961
law 12987
subst 12964 12960 12889 12986 12988
+ 5841 12440
+ 12418 12469
= 12990 12991
spec 12982 12396 12983
spec 12992 12576 12993
subst 12959 12961 12890 12989 12994
refl 12955
law 12996
subst 12958 12954 12890 12995 12997
+ 5841 12433
+ 4229 12469
= 12999 13000
spec 12982 64 12983
spec 13001 12881 13002
subst 12953 12955 12891 12998 13003
refl 12949
law 13005
subst 12952 12948 12891 13004 13006
+ 12807 1
+ 17 12469
= 13008 13009
spec 11706 5277 11707
spec 13010 12882 13011
subst 12887 12949 12892 13007 13012
subst 12887 12892 12805 12947 13013
* 51 12457
* 12874 12457
+ 13015 13016
* 51 12807
* 12877 12807
+ 13018 13019
= 13020 1
+ 12457 13016
+ 12807 13019
= 13023 13008
= 13019 1
+ 12396 12400
+ 12760 13026
+ 12418 12421
+ 12762 13028
= 13029 1
+ 12397 13026
+ 64 13031
+ 5842 13028
+ 4229 13033
= 13034 12433
+ 5842 12440
+ 12418 12447
= 13036 13037
+ 12508 1
+ 5 13039
= 12511 13040
all 13041
spec 34 12397 2073
spec 13042 12396 13043
spec 13038 12400 13044
refl 13032
law 13046
subst 13035 13031 12881 13045 13047
spec 12765 13026 12766
subst 13030 13032 12882 13048 13049
* 1048 12457
+ 12770 13051
* 5 12807
* 5848 12807
+ 13053 13054
= 13055 1
+ 12760 13051
+ 12762 13054
= 13058 12763
= 13054 1
* 1048 5
* 1048 5277
+ 13061 13062
* 5848 17
* 5848 5841
+ 13064 13065
= 13066 1
+ 12396 13062
+ 12418 13065
= 13069 12440
= 13065 1
* 117 5277
* 1 13072
* 132 5841
* 5 13074
= 13075 59
= 13074 1
* 426 117
* 2091 132
= 13079 4600
refl 13078
law 13081
subst 13080 426 5277 12779 13082
= 1 13079
* 2091 1
* 132 331
= 13085 13086
spec 5875 17 5876
spec 13087 117 13088
subst 13084 13078 13072 13089 13082
subst 13077 13078 12631 13083 13090
subst 13077 12631 12399 12642 13091
refl 13073
law 13093
subst 13076 13072 12399 13092 13094
spec 6675 5277 6676
subst 13071 13073 12400 13095 13096
refl 13068
law 13098
subst 13070 13062 12400 13097 13099
+ 1 13065
= 13066 13101
= 13064 1
* 1 153
* 5 151
= 13105 59
refl 13104
law 13107
subst 13106 153 4588 4603 13108
spec 6675 5 6676
subst 13103 13104 12396 13109 13110
refl 13063
law 13112
subst 13102 13061 12396 13111 13113
subst 13067 13068 13026 13100 13114
* 5848 25
+ 13064 6673
= 13116 13117
* 5850 8
* 5850 5
* 5850 1
+ 13120 13121
= 13119 13122
all 13123
spec 74 1048 2073
spec 13124 5 13125
spec 13118 5277 13126
subst 13060 13063 13026 13115 13127
refl 13057
law 13129
subst 13059 13051 13026 13128 13130
+ 1 13054
= 13055 13132
refl 13052
law 13134
subst 13133 12770 12760 12775 13135
subst 13056 13057 13027 13131 13136
* 12877 1
+ 59 6673
= 13138 13139
spec 79 1048 11878
spec 13140 12457 13141
subst 13025 13052 13027 13137 13142
subst 13025 13027 12882 13050 13143
refl 13022
law 13145
subst 13024 13016 12882 13144 13146
+ 1 13019
= 13020 13148
= 13018 1
* 51 5277
+ 238 13151
* 51 5841
+ 3766 13153
= 13154 1
+ 5 13151
+ 17 13153
= 13157 25
spec 56 5277 2073
refl 13156
law 13160
subst 13158 13151 5277 13159 13161
+ 1 13153
= 13154 13163
refl 13152
law 13165
subst 13164 238 5 4756 13166
subst 13155 13156 12457 13162 13167
* 51 25
+ 3766 55
= 13169 13170
* 51 8
+ 238 55
= 13172 13173
all 13174
spec 74 51 2073
spec 13175 5 13176
spec 13171 5277 13177
subst 13150 13152 12457 13168 13178
refl 13017
law 13180
subst 13149 13015 12457 13179 13181
subst 13021 13022 12883 13147 13182
* 12878 1
+ 55 13138
= 13184 13185
spec 4768 12874 4769
spec 13186 12457 13187
subst 12880 13017 12883 13183 13188
subst 12880 12883 12805 13014 13189
* 12875 522
* 12878 12392
= 13192 13184
refl 13191
law 13194
subst 13193 522 12457 12783 13195
* 1 12392
= 12393 13197
= 743 1
+ 12874 51
+ 12877 51
= 13201 1
+ 51 1048
+ 1 13203
+ 5 309
+ 51 8
= 13205 13206
spec 34 1 2073
spec 33 51 13208
spec 13207 1048 13209
+ 1048 51
+ 1 13211
+ 5848 51
+ 5 13213
= 13214 8
+ 5848 1
+ 1 5848
= 13216 13217
spec 15 1048 2073
spec 13218 51 13219
refl 13212
law 13221
subst 13215 13211 13203 13220 13222
+ 12877 1
+ 5 13216
= 13224 13225
spec 22 1048 11748
spec 13226 51 13227
subst 13202 13212 13204 13223 13228
subst 13202 13204 12875 13210 13229
s 12874
= 1 13201
+ 12874 0
s 13233
+ 12877 0
s 13235
= 13236 198
add0 12874
law 13238
refl 13234
law 13240
subst 13237 13233 12874 13239 13241
addS 12874 0
law 13243
subst 13202 13234 13231 13242 13244
refl 13200
law 13246
subst 13232 13200 13231 13245 13247
= 743 198
= 645 1
* 4740 1
* 4742 5
= 13252 1
+ 55 331
+ 238 3822
= 13255 1
+ 1 331
+ 5 3822
= 13258 8
refl 13257
law 13260
subst 13259 331 1048 6679 13261
+ 1 3822
= 13255 13263
refl 13254
law 13265
subst 13264 55 1 3710 13266
subst 13256 13257 12874 13262 13267
spec 4763 1 4770
subst 13253 13254 12874 13268 13269
= 645 64
refl 381
law 13272
subst 13271 376 4740 4799 13273
subst 13250 13251 12874 13270 13274
refl 521
law 13276
subst 13249 381 12874 13275 13277
subst 13199 13231 13200 13248 13278
subst 13199 13200 12875 13230 13279
refl 523
law 13281
subst 13198 521 12875 13280 13282
subst 12873 13191 12876 13196 13283
subst 12873 12876 12805 13190 13284
refl 524
law 13286
subst 12872 523 12805 13285 13287
subst 12395 12806 12406 12871 13288
subst 12395 12406 528 12801 13289
gen 13290
gen 13291
gen 13292
gen 13293
mp 533 12391 13294
intro 13295
imp 500 11162
all 13297
imp 13298 89
all 13299
imp 13300 89
imp 209 13301
all 13302
spec 13302 1 2073
mp 97 13304 3920
intro 13305
imp 380 11162
all 13307
imp 13308 89
all 13309
imp 13310 89
imp 456 13311
imp 13302 13312
all 13313
imp 3603 511
all 13315
imp 13316 89
all 13317
imp 13318 89
imp 102 13319
ind 13302
* 6 117
s 13322
* 13323 1
* 258 0
s 13325
= 13324 13326
imp 13327 89
all 13328
imp 13329 89
imp 3603 13330
all 13331
spec 13317 0 2073
mp 13332 13333 3630
intro 13334
intro 13335
mp 13320 13321 13336
spec 10365 5 10366
mp 107 13338 10368
mp 456 13339 2073
mp 209 2073 13340
= 7 638
imp 13342 89
all 13343
imp 13344 89
* 9851 17
s 13346
= 11172 13347
imp 13348 89
all 13349
imp 13350 89
imp 13345 13351
all 13352
imp 13353 89
all 13354
imp 13355 89
* 461 5
= 13357 11376
imp 13358 89
all 13359
imp 13360 89
imp 13361 89
all 13362
= 118 117
imp 13364 89
all 13365
imp 13366 89
* 591 5
= 13368 11387
imp 13369 89
all 13370
imp 13371 89
imp 13372 89
all 13373
imp 13374 89
imp 4484 13375
imp 11315 13376
imp 9849 13377
imp 2381 13378
imp 9404 2101
imp 322 13380
all 13381
* 762 5
s 11412
= 13383 13384
imp 13385 89
all 13386
imp 13387 89
imp 13388 89
all 13389
imp 13390 89
imp 456 13391
imp 9972 13392
imp 13382 13393
imp 2385 13394
all 13395
= 309 596
imp 13397 89
all 13398
imp 13399 89
imp 441 2230
imp 322 13401
all 13402
* 795 5
* 9110 1
s 13405
= 13404 13406
imp 13407 89
all 13408
imp 13409 89
imp 13410 89
all 13411
imp 13412 89
imp 456 13413
imp 452 13414
imp 13403 13415
imp 13400 13416
all 13417
all 13418
spec 477 117 2073
spec 13419 17 13420
spec 13396 17 13421
spec 13379 5 13422
mp 437 13423 2073
mp 448 13424 2073
spec 97 17 2073
mp 13367 13425 13426
mp 817 13427 2073
= 7 640
imp 13429 89
all 13430
imp 13431 89
* 11517 17
s 13433
= 11549 13434
imp 13435 89
all 13436
imp 13437 89
imp 13432 13438
all 13439
imp 13440 89
all 13441
imp 13442 89
= 7 866
imp 13444 89
all 13445
imp 13446 89
* 10116 1
* 10147 17
s 13449
= 13448 13450
imp 13451 89
all 13452
imp 13453 89
imp 13447 13454
all 13455
imp 13456 89
all 13457
imp 13458 89
* 132 13434
+ 13460 17
* 11517 13461
s 13462
= 11549 13463
imp 13464 89
all 13465
imp 13466 89
imp 13432 13467
all 13468
* 17 11376
+ 13470 1
spec 13457 13471 2073
* 795 1
= 13473 5
imp 13474 89
all 13475
imp 13476 89
s 11625
* 11221 13478
* 117 13478
+ 13480 5
* 9851 13481
s 13482
= 1 13463
* 11517 1
s 13485
* 132 13486
+ 13487 1
* 11517 13488
s 13489
* 11519 13486
= 13490 13491
* 10147 1
s 13493
* 5 13494
+ 13495 1
* 10147 13496
s 13497
* 10147 5
s 13499
* 13500 13494
= 13498 13501
all 13502
spec 488 9851 2073
spec 13503 117 13504
spec 13492 5 13505
refl 13483
law 13507
subst 13484 13483 13479 13506 13508
imp 1824 89
* 11519 13434
= 11549 13511
imp 13512 89
all 13513
imp 13514 89
* 10147 272
s 13516
= 13473 13517
imp 13518 89
all 13519
imp 13520 89
* 13517 5
= 13473 13522
imp 13523 89
all 13524
imp 13525 89
imp 13521 13526
= 11469 17
imp 13528 89
all 13529
imp 13530 89
= 11469 69
imp 13532 89
all 13533
imp 13534 89
imp 13531 13535
all 13536
* 198 589
s 13538
spec 342 13539 2073
spec 13537 11221 13540
spec 13527 13478 13541
= 13448 13517
imp 13543 89
all 13544
imp 13545 89
imp 11546 13546
spec 13547 1 2073
spec 214 132 11112
spec 345 1 2073
spec 344 132 13550
mp 13432 13551 2073
mp 9257 13549 13552
mp 13510 13553 2073
mp 3895 13548 13554
mp 11553 13542 13555
mp 13515 2073 13556
intro 13557
* 10147 117
s 13559
* 13517 13560
= 13448 13561
imp 13562 89
all 13563
imp 13564 89
subst 2660 1 132 2073 2669
* 866 767
s 13567
* 13568 1
= 13569 5
imp 13570 89
all 13571
imp 13572 89
* 13478 11221
= 1 13511
* 11519 1
* 1 11519
= 13576 13577
spec 66 11221 2073
spec 13578 13478 13579
refl 13479
law 13581
subst 13575 13479 13574 13580 13582
* 9080 1
= 13584 13434
imp 13585 89
all 13586
imp 13587 89
= 13569 13560
imp 13589 89
all 13590
imp 13591 89
* 13560 5
= 13569 13593
imp 13594 89
all 13595
imp 13596 89
imp 13592 13597
* 1286 800
s 13599
* 13600 1
= 13601 17
imp 13602 89
all 13603
imp 13604 89
= 13601 69
imp 13606 89
all 13607
imp 13608 89
imp 13605 13609
all 13610
spec 342 9051 2073
spec 13611 13478 13612
spec 13598 11221 13613
* 9051 17
= 13615 13478
spec 13586 17 2073
mp 13616 13617 2073
intro 13618
mp 13588 13614 13619
subst 13573 13574 13479 13583 13620
subst 13565 132 1 13566 13621
mp 13515 2073 13622
intro 13623
mp 13510 13558 13624
intro 13625
dne 13626
subst 13477 13479 13483 13509 13627
intro 13628
gen 13629
mp 13469 13472 13630
intro 13631
mp 13459 2073 13632
intro 13633
gen 13634
mp 13360 2073 13635
intro 13636
dne 13637
mp 13443 2073 13638
intro 13639
gen 13640
mp 13363 13428 13641
intro 13642
dne 13643
mp 13356 2073 13644
intro 13645
gen 13646
mp 13300 13341 13647
intro 13648
dne 13649
intro 13650
intro 13651
gen 13652
mp 13314 13337 13653
mp 13303 13306 13654
intro 13655
intro 13656
gen 13657
gen 13658
mp 520 13296 13659
intro 13660
* 17 4554
+ 13662 5
* 117 13663
s 13664
= 13665 1
* 17 17
* 5 13667
* 1 13668
+ 1369 4229
+ 13669 13670
+ 51 13671
s 426
* 13673 4554
= 1 13674
= 13674 1
+ 51 4229
+ 51 1369
* 13677 13678
+ 51 5277
* 13680 4589
= 13681 1
+ 13669 4229
+ 13678 13683
* 5 12399
+ 13685 5277
+ 4589 13686
= 13687 1
+ 1369 13683
+ 51 13689
+ 4588 13686
+ 51 13691
= 13692 309
+ 13685 1
+ 4588 13694
+ 4588 1
+ 13685 13696
= 13695 13697
+ 4593 8
+ 5 4594
= 13699 13700
all 13701
spec 34 1369 2073
spec 13702 13669 13703
spec 13698 4229 13704
refl 13690
law 13706
subst 13693 13689 13671 13705 13707
+ 4589 1
+ 51 13696
= 13709 13710
+ 4764 1
= 13712 13206
all 13713
spec 23 51 2073
spec 13714 1369 13715
spec 13711 13683 13716
subst 13688 13690 13672 13708 13717
* 51 13678
* 4229 13678
+ 13719 13720
* 51 4589
* 5277 4589
+ 13722 13723
= 13724 1
+ 13678 13720
+ 4589 13723
= 13727 13709
= 13723 1
+ 4229 13669
+ 5277 1
+ 1 5277
= 13731 13732
spec 15 4229 2073
spec 13733 13669 13734
* 4229 1369
+ 12700 13736
* 5277 51
* 5277 4588
+ 13738 13739
= 13740 1
+ 4229 13736
+ 5277 13739
= 13743 13731
= 13739 1
* 1 13667
* 5 13746
* 5 12398
* 17 13748
= 13749 1
* 64 13667
spec 12709 13667 12710
* 59 13667
* 69 12398
* 1 12398
= 13754 13755
= 70 1369
spec 66 5 2073
spec 13757 1 13758
refl 13753
law 13760
subst 13756 59 64 13759 13761
= 1 13754
spec 5860 1 5861
spec 84 13667 13764
subst 13763 13753 13747 13765 13761
subst 13750 13753 13751 13762 13766
subst 13750 13751 13669 13752 13767
* 17 1369
* 5 13769
* 117 4588
* 17 13771
= 13772 70
= 13771 1
* 1369 17
* 4588 1
* 5 331
= 13776 13777
spec 85 17 4254
spec 13778 17 13779
* 70 17
* 153 117
= 13782 1048
= 331 1048
spec 66 17 2073
spec 13784 1 13785
refl 13781
law 13787
subst 13783 70 1369 13786 13788
= 1 13782
spec 12639 1 12640
spec 5859 17 13791
subst 13790 13781 13769 13792 13788
subst 13774 13781 13775 13789 13793
subst 13774 13775 13746 13780 13794
refl 13770
law 13796
subst 13773 13769 13746 13795 13797
* 17 331
= 12727 13799
spec 5860 17 5861
spec 13800 1369 13801
subst 13745 13770 13747 13798 13802
subst 13745 13747 13669 13768 13803
refl 13742
law 13805
subst 13744 13736 13669 13804 13806
+ 1 13739
= 13740 13808
spec 53 4229 2073
refl 13737
law 13811
subst 13809 12700 4229 13810 13812
subst 13741 13742 13730 13807 13813
* 5277 309
+ 13738 12727
= 13815 13816
* 5841 8
+ 5844 12636
= 13818 13819
all 13820
spec 74 4229 2073
spec 13821 51 13822
spec 13817 1369 13823
subst 13729 13737 13730 13814 13824
subst 13729 13730 13683 13735 13825
refl 13726
law 13827
subst 13728 13720 13683 13826 13828
+ 1 13723
= 13724 13830
= 13722 1
* 51 51
* 51 1369
+ 13833 13834
* 51 4588
+ 13833 13836
= 13837 1
+ 51 13834
+ 51 13836
= 13840 309
spec 56 1369 2073
refl 13839
law 13843
subst 13841 13834 1369 13842 13844
+ 1 13836
= 13837 13846
spec 56 51 2073
refl 13835
law 13849
subst 13847 13833 51 13848 13850
subst 13838 13839 13678 13845 13851
* 51 309
+ 13833 55
= 13853 13854
spec 13175 51 13176
spec 13855 1369 13856
subst 13832 13835 13678 13852 13857
refl 13721
law 13859
subst 13831 13719 13678 13858 13860
subst 13725 13726 13684 13829 13861
* 13680 1
+ 55 12727
= 13863 13864
spec 4768 4229 4769
spec 13865 13678 13866
subst 13682 13721 13684 13862 13867
subst 13682 13684 13672 13718 13868
* 13677 479
* 13680 4554
= 13871 13863
= 4554 1
+ 1369 51
+ 1 4588
= 13696 13875
spec 15 1369 2073
spec 13876 51 13877
s 1369
= 1 4592
= 4592 1
+ 1369 0
s 13882
= 4614 198
add0 1369
law 13885
refl 13883
law 13887
subst 13884 13882 1369 13886 13888
addS 1369 0
law 13890
subst 13881 13883 13879 13889 13891
refl 13874
law 13893
subst 13880 13874 13879 13892 13894
= 4554 198
refl 479
law 13897
subst 13896 70 1369 13786 13898
subst 13873 13879 13874 13895 13899
subst 13873 13874 13678 13878 13900
refl 13870
law 13902
subst 13872 479 13678 13901 13903
* 1 4554
= 13674 13905
= 13673 1
+ 4229 51
spec 13733 51 13734
s 4229
+ 5277 51
= 1 13911
= 13911 1
+ 4229 0
s 13914
+ 5277 0
s 13916
= 13917 198
add0 4229
law 13919
refl 13915
law 13921
subst 13918 13914 4229 13920 13922
addS 4229 0
law 13924
subst 13913 13915 13910 13923 13925
refl 13908
law 13927
subst 13912 13908 13910 13926 13928
= 13673 198
spec 13784 5 13785
refl 484
law 13932
subst 13930 69 4229 13931 13933
subst 13907 13910 13908 13929 13934
subst 13907 13908 13677 13909 13935
refl 485
law 13937
subst 13906 484 13677 13936 13938
subst 13676 13870 13679 13904 13939
subst 13676 13679 13672 13869 13940
subst 13675 485 13672 13941 13938
+ 13671 51
+ 4588 5277
+ 13685 13944
+ 13945 51
= 13946 1
+ 51 13670
+ 13669 13948
+ 13685 309
+ 51 13694
= 13950 13951
* 17 12420
+ 13953 8
+ 13953 1
+ 5 13955
= 13954 13956
all 13957
spec 34 13669 2073
spec 13958 51 13959
spec 13952 13670 13960
+ 13670 51
+ 13669 13962
+ 13944 51
+ 13685 13964
= 13965 13694
= 13964 1
+ 1369 13677
+ 4588 309
= 13969 13710
spec 13702 51 13703
spec 13970 4229 13971
+ 1369 13908
+ 4588 13911
= 13974 13696
refl 13973
law 13976
subst 13975 13908 13677 13909 13977
+ 13944 1
+ 4588 13731
= 13979 13980
+ 4593 5
+ 13982 1
= 13983 13699
all 13984
spec 23 1369 2073
spec 13985 4229 13986
spec 13981 51 13987
subst 13967 13973 13968 13978 13988
subst 13967 13968 13948 13972 13989
refl 13963
law 13991
subst 13966 13962 13948 13990 13992
+ 13945 1
+ 13685 13979
= 13994 13995
+ 13953 5
+ 13997 1
= 13998 13954
all 13999
spec 23 13669 2073
spec 14000 13670 14001
spec 13996 51 14002
subst 13947 13963 13949 13993 14003
subst 13947 13949 13672 13961 14004
s 13671
= 1 13946
+ 13671 0
s 14008
+ 13945 0
s 14010
= 14011 198
add0 13671
law 14013
refl 14009
law 14015
subst 14012 14008 13671 14014 14016
addS 13671 0
law 14018
subst 13947 14009 14006 14017 14019
refl 13943
law 14021
subst 14007 13943 14006 14020 14022
= 13665 198
= 13664 1
* 1 4229
+ 14026 5
+ 1 14027
* 17 14028
* 5 5277
+ 14030 17
+ 5 14031
* 117 14032
= 14033 1
* 17 14027
+ 70 14035
* 117 14031
+ 153 14037
= 14038 1
+ 1369 14035
+ 4588 14037
= 14041 13696
= 14037 1
* 17 14026
+ 14044 69
* 117 14030
+ 14046 426
= 14047 1
+ 13669 69
+ 13685 426
= 14050 13694
refl 14049
law 14052
subst 14051 69 4229 13931 14053
+ 1 426
= 14047 14055
= 14046 1
* 17 4229
* 1 14058
* 5 13072
= 14060 59
= 13072 1
* 4229 17
spec 13800 17 13801
* 69 17
= 13078 1048
refl 14065
law 14067
subst 14066 69 4229 13931 14068
= 1 13078
* 117 70
= 1225 14071
spec 12639 5 12640
spec 14072 17 14073
subst 14070 14065 14058 14074 14068
subst 14062 14065 14063 14069 14075
subst 14062 14063 13668 14064 14076
refl 14059
law 14078
subst 14061 14058 13668 14077 14079
* 1369 4229
spec 13778 4229 13779
* 70 4229
* 153 5277
= 14084 12397
refl 14083
law 14086
subst 14085 70 1369 13786 14087
= 1 14084
spec 5859 4229 13791
subst 14089 14083 14044 14090 14087
subst 14057 14083 14081 14088 14091
subst 14057 14081 14059 14082 14092
subst 14057 14059 13669 14080 14093
refl 14045
law 14095
subst 14056 14044 13669 14094 14096
subst 14048 14049 13683 14054 14097
+ 14030 1
* 117 14099
+ 14046 331
= 14100 14101
spec 12609 14026 12610
spec 14102 5 14103
subst 14043 14045 13683 14098 14104
refl 14040
law 14106
subst 14042 14035 13683 14105 14107
+ 1 14037
= 14038 14109
refl 14036
law 14111
subst 14110 70 1369 13786 14112
subst 14039 14040 13689 14108 14113
spec 12609 1 12610
spec 11815 14027 14115
subst 14034 14036 13689 14114 14116
subst 14034 13689 13671 13705 14117
= 13664 331
= 13663 1
+ 14027 1
+ 14031 5
= 14122 1
+ 14026 13
+ 14030 8
+ 5 14099
= 14125 14126
* 17 5841
+ 14128 8
+ 14128 1
+ 5 14130
= 14129 14131
all 14132
spec 34 14026 2073
spec 14133 1 14134
spec 14127 5 14135
+ 14026 8
+ 14030 18
= 14138 14099
refl 14137
law 14140
subst 14139 8 13 11997 14141
+ 14031 1
+ 14030 25
= 14143 14144
+ 14128 5
+ 14146 1
= 14147 14129
all 14148
spec 23 14026 2073
spec 14149 5 14150
spec 14145 1 14151
subst 14123 14137 14124 14142 14152
subst 14123 14124 14028 14136 14153
= 13663 13
= 13662 1
* 5 13678
* 17 4589
= 14158 1
+ 5 14026
spec 11135 14026 11136
* 5 1369
+ 11799 14162
* 17 4588
+ 11802 14164
= 14165 1
+ 5 14162
+ 17 14164
= 14168 25
= 14164 1
* 64 17
spec 12709 17 12710
* 59 17
* 69 117
= 14174 1048
refl 14173
law 14176
subst 14175 59 64 13759 14177
= 1 14174
spec 84 17 13764
subst 14179 14173 14162 14180 14177
subst 14170 14173 14171 14178 14181
subst 14170 14171 14026 14172 14182
refl 14167
law 14184
subst 14169 14162 14026 14183 14185
+ 1 14164
= 14165 14187
refl 14163
law 14189
subst 14188 11799 5 6474 14190
subst 14166 14167 14160 14186 14191
spec 11831 1369 11832
subst 14159 14163 14160 14192 14193
subst 14159 14160 14027 14161 14194
= 13662 70
refl 480
law 14197
subst 14196 479 13678 13901 14198
subst 14156 14157 14027 14195 14199
refl 481
law 14201
subst 14155 480 14027 14200 14202
subst 14120 14121 14028 14154 14203
refl 482
law 14205
subst 14119 481 14028 14204 14206
subst 14025 14029 13671 14118 14207
refl 483
law 14209
subst 14024 482 13671 14208 14210
subst 13666 14006 13943 14023 14211
subst 13666 13943 13672 14005 14212
subst 13666 13672 485 13942 14213
gen 14214
gen 14215
gen 14216
mp 489 13661 14217
intro 14218
* 8433 5
* 9051 1
s 14221
= 14220 14222
imp 14223 89
all 14224
imp 14225 89
imp 14226 89
all 14227
imp 14228 89
= 58 272
imp 14230 89
all 14231
spec 9848 198 2073
spec 313 1 2073
mp 313 14233 14234
= 118 132
imp 14236 89
all 14237
imp 14238 89
imp 712 191
imp 9703 14240
spec 3620 17 3621
spec 14241 117 14242
+ 198 5
= 14244 17
spec 498 5 2073
+ 6 17
= 14247 1
+ 51 13
+ 173 5
= 1 14250
= 14250 1
+ 6736 5
= 14253 1
+ 51 18
= 14255 309
refl 13206
law 14257
subst 14256 8 13 11997 14258
+ 6736 1
+ 51 25
= 14260 14261
spec 13714 5 13715
spec 14262 1 14263
subst 14254 13206 14249 14259 14264
= 14250 13
= 173 1
spec 11135 51 11136
= 1 6763
= 6763 1
= 6770 198
add0 5
law 14272
refl 3798
law 14274
subst 14271 3797 5 14273 14275
addS 5 0
law 14277
subst 14270 3798 6 14276 14278
refl 3792
law 14280
subst 14269 3792 6 14279 14281
subst 14267 3792 4764 14268 14282
refl 7
law 14284
subst 14266 6 4764 14283 14285
subst 14252 13712 14249 14265 14286
subst 14251 7 14249 14287 14285
+ 309 5
spec 13714 1 13715
spec 13713 5 14290
= 14247 42
refl 14244
law 14293
subst 14292 198 309 3818 14294
subst 14248 14289 14249 14291 14295
subst 14248 14249 7 14288 14296
subst 14248 7 17 2073 14297
mp 14245 14246 14298
intro 14299
mp 500 14243 14300
mp 14239 14301 2073
mp 4484 14235 14302
* 9994 5
s 13584
= 14304 14305
imp 14306 89
all 14307
imp 14308 89
imp 14309 89
all 14310
imp 14311 89
* 8433 1
* 8432 8432
* 8432 14314
s 14315
= 14313 14316
imp 14317 89
all 14318
= 309 8432
imp 14320 89
all 14321
imp 14322 89
spec 424 457 2073
= 309 645
imp 14325 89
all 14326
imp 14327 89
imp 322 14328
imp 11323 14329
spec 329 173 2073
spec 14330 272 14331
mp 11319 14332 11354
mp 2385 14333 2073
mp 14323 14324 14334
* 640 767
s 14336
* 14337 5
s 13569
= 14338 14339
imp 14340 89
all 14341
imp 14342 89
imp 14343 89
all 14344
imp 14345 89
* 638 9993
* 4514 14347
+ 14348 5
* 9994 14349
= 14350 14305
imp 14351 89
all 14352
imp 14353 89
* 376 8432
* 3094 14355
+ 14356 1
spec 14344 14357 2073
* 8433 14357
* 9051 14356
s 14360
= 14359 14361
spec 14352 14356 2073
= 14350 1
* 8433 14356
+ 14365 14313
* 9994 14348
+ 14367 14304
= 14368 1
+ 14365 14316
* 9993 9993
* 9993 14371
s 14372
+ 14367 14373
= 14374 1
* 590 14356
s 14376
+ 14365 14377
* 8989 14348
s 14379
+ 14367 14380
= 14381 1
+ 8433 590
* 14383 14356
s 14384
+ 9994 8989
* 14386 14348
s 14387
* 1 14348
s 14389
= 14388 14390
= 1 9080
= 9080 1
+ 376 173
* 14394 589
s 14395
+ 638 376
* 14397 596
s 14398
= 14399 1
+ 8432 590
s 14401
= 1 14386
+ 9994 1
+ 9993 1
s 14405
= 14404 14406
spec 11 8432 2073
spec 14407 590 14408
refl 14383
law 14410
subst 14403 14383 14402 14409 14411
= 14399 198
* 14397 1
+ 648 381
= 14414 14415
+ 640 5
* 14417 1
+ 10592 59
= 14418 14419
all 14420
spec 80 376 2073
spec 14421 173 14422
spec 14416 589 14423
refl 14396
law 14425
subst 14413 14395 14401 14424 14426
subst 14400 14402 14383 14412 14427
s 4244
= 9080 14429
+ 376 17
s 14431
= 1 14397
addS 376 17
law 14434
refl 14394
law 14436
subst 14433 14394 14432 14435 14437
= 640 198
+ 638 117
= 1 14440
refl 14431
law 14442
subst 14441 14431 132 2073 14443
refl 638
law 14445
subst 14439 132 14431 14444 14446
subst 11968 14432 14394 14438 14447
refl 9051
law 14449
subst 14430 638 14394 14448 14450
subst 14393 14396 14383 14428 14451
subst 14392 9051 14383 14452 14450
refl 14385
law 14454
subst 14391 14383 9051 14453 14455
+ 14365 14376
s 14457
+ 14367 14379
s 14459
= 14460 198
= 1 14387
* 14386 1
* 9994 1
* 8989 1
+ 14464 14465
= 14463 14466
+ 14337 5
* 14468 1
* 14337 1
+ 14470 59
= 14469 14471
all 14472
spec 80 8433 2073
spec 14473 590 14474
spec 14467 14356 14475
refl 14384
law 14477
subst 14462 14384 14457 14476 14478
refl 14458
law 14480
subst 14461 14457 14384 14479 14481
addS 14365 14376
law 14483
subst 14382 14458 14385 14482 14484
subst 14382 14385 14361 14456 14485
+ 14367 198
= 14374 14487
= 1 14379
= 14379 1
* 173 3094
* 589 14355
* 14491 14492
* 596 14347
* 1 14494
= 14495 14372
* 376 4514
= 1 14497
= 14497 1
* 173 5
* 376 14500
* 376 17
* 638 14502
= 14503 648
refl 14501
law 14505
subst 14504 14500 589 2073 14506
+ 14030 4588
+ 4229 14508
+ 5 14509
= 1 14503
= 14503 1
+ 5 4229
* 4740 14513
* 4742 12401
= 14515 1
+ 14513 14508
+ 12401 1
+ 17 13731
= 14518 14519
spec 11706 4229 11707
spec 14520 14508 14521
* 51 14513
* 117 14513
+ 14523 14524
* 51 12401
* 132 12401
+ 14526 14527
= 14528 1
+ 14513 14524
+ 12401 14527
= 14531 14518
= 14527 1
+ 4588 14030
spec 4596 14030 4597
* 117 4229
+ 153 14536
* 132 5277
+ 151 14538
= 14539 1
+ 4588 14536
+ 4593 14538
= 14542 4594
= 14538 1
* 5 426
* 17 2091
= 14546 70
refl 14545
law 14548
subst 14547 426 5277 12779 14549
* 4588 17
spec 5856 17 5862
* 153 17
* 151 117
= 14554 1048
refl 14553
law 14556
subst 14555 153 4588 4603 14557
= 1 14554
spec 5871 17 5877
subst 14559 14553 14536 14560 14557
subst 14544 14553 14551 14558 14561
subst 14544 14551 14545 14552 14562
subst 14544 14545 14030 14550 14563
refl 14541
law 14565
subst 14543 14536 14030 14564 14566
+ 1 14538
= 14539 14568
refl 14537
law 14570
subst 14569 153 4588 4603 14571
subst 14540 14541 14534 14567 14572
* 132 25
+ 151 1418
= 14574 14575
* 272 8
+ 3861 1273
= 14577 14578
all 14579
spec 74 117 2073
spec 14580 5 14581
spec 14576 4229 14582
subst 14533 14537 14534 14573 14583
subst 14533 14534 14508 14535 14584
refl 14530
law 14586
subst 14532 14524 14508 14585 14587
+ 1 14527
= 14528 14589
= 14526 1
* 51 4229
+ 238 14592
+ 3766 13151
= 14594 1
+ 5 14592
+ 17 13151
= 14597 25
spec 56 4229 2073
refl 14596
law 14600
subst 14598 14592 4229 14599 14601
+ 1 13151
= 14594 14603
refl 14593
law 14605
subst 14604 238 5 4756 14606
subst 14595 14596 14513 14602 14607
spec 13171 4229 13177
subst 14591 14593 14513 14608 14609
refl 14525
law 14611
subst 14590 14523 14513 14610 14612
subst 14529 14530 14517 14588 14613
spec 4763 14513 4770
subst 14516 14525 14517 14614 14615
subst 14516 14517 14510 14522 14616
* 4740 14500
* 4742 14502
= 14619 4761
= 14502 1
* 6736 5
* 4740 17
= 14623 1
+ 238 69
+ 3766 426
= 14626 1
+ 5 69
+ 17 426
= 14629 25
refl 14628
law 14631
subst 14630 69 4229 13931 14632
= 14626 14055
refl 14625
law 14635
subst 14634 238 5 4756 14636
subst 14627 14628 14513 14633 14637
= 13251 13254
spec 4768 17 4769
spec 14639 5 14640
subst 14624 14625 14513 14638 14641
= 14502 1369
refl 14500
law 14644
subst 14643 173 6736 6781 14645
subst 14621 14622 14513 14642 14646
refl 14618
law 14648
subst 14620 14500 14513 14647 14649
* 1 14502
= 14503 14651
subst 14652 376 4740 4799 14506
subst 14512 14618 14514 14650 14653
subst 14512 14514 14510 14617 14654
subst 14511 14501 14510 14655 14506
* 6736 4737
+ 17 4593
* 4740 14658
= 14659 1
+ 4229 14030
+ 4737 14661
+ 5277 14128
+ 14658 14663
= 14664 1
+ 4588 14661
+ 5 14666
+ 4593 14663
+ 17 14668
= 14669 25
= 14668 1
+ 4229 14534
+ 4593 14128
+ 5277 14673
= 14674 13731
refl 14672
law 14676
subst 14675 14534 14508 14535 14677
+ 4593 13731
+ 5277 4594
= 14679 14680
+ 874 8
+ 874 1
+ 5 14683
= 14682 14684
all 14685
spec 34 4588 2073
spec 14686 4229 14687
spec 14681 14030 14688
subst 14671 14672 14509 14678 14689
refl 14667
law 14691
subst 14670 14666 14509 14690 14692
+ 14658 1
+ 17 4594
= 14694 14695
spec 11706 4588 11707
spec 14696 14661 14697
subst 14665 14667 14510 14693 14698
* 51 4737
* 17 4737
+ 14700 14701
* 51 14658
* 117 14658
+ 14703 14704
= 14705 1
+ 4737 14701
+ 14658 14704
= 14708 14694
= 14704 1
+ 69 14164
* 117 4593
+ 426 14712
= 14713 1
+ 4229 14164
+ 5277 14712
= 14716 13731
= 14712 1
* 4229 117
spec 13800 117 13801
* 426 132
= 14721 4600
refl 14174
law 14723
subst 14722 69 4229 13931 14724
= 1 14721
spec 14072 117 14073
subst 14726 14174 14164 14727 14724
subst 14718 14174 14719 14725 14728
subst 14718 14719 14030 14720 14729
refl 14715
law 14731
subst 14717 14164 14030 14730 14732
+ 1 14712
= 14713 14734
refl 14711
law 14736
subst 14735 69 4229 13931 14737
subst 14714 14715 14661 14733 14738
* 117 25
+ 426 331
= 14740 14741
spec 12609 5 12610
spec 14742 4588 14743
subst 14710 14711 14661 14739 14744
refl 14707
law 14746
subst 14709 14701 14661 14745 14747
+ 1 14704
= 14705 14749
= 14703 1
+ 238 13836
* 51 4593
+ 3766 14753
= 14754 1
+ 5 13836
+ 17 14753
= 14757 25
spec 56 4588 2073
refl 14756
law 14760
subst 14758 13836 4588 14759 14761
+ 1 14753
= 14754 14763
refl 14752
law 14765
subst 14764 238 5 4756 14766
subst 14755 14756 4737 14762 14767
spec 13171 4588 13177
subst 14751 14752 4737 14768 14769
refl 14702
law 14771
subst 14750 14700 4737 14770 14772
subst 14706 14707 14662 14748 14773
spec 14639 4737 14640
subst 14660 14702 14662 14774 14775
subst 14660 14662 14510 14699 14776
* 6736 3094
* 4740 4514
= 14779 13251
refl 14778
law 14781
subst 14780 3094 4737 4803 14782
* 1 4514
= 14497 14784
refl 14491
law 14786
subst 14785 173 6736 6781 14787
subst 14499 14778 14657 14783 14788
subst 14499 14657 14510 14777 14789
subst 14499 14510 14501 14656 14790
subst 14499 14501 8432 14507 14791
subst 14498 14491 8432 14792 14787
* 9993 1
= 14794 14372
= 1 14494
= 14494 1
* 589 376
* 14798 8432
* 596 638
* 14800 9993
* 1 9993
= 14801 14802
spec 4245 376 4246
refl 14799
law 14805
subst 14803 14798 8432 14804 14806
= 1 14801
* 14800 1
* 596 648
= 14809 14810
spec 4273 376 4274
spec 14811 8432 14812
subst 14808 14799 14492 14813 14806
subst 14797 14799 14314 14807 14814
refl 14492
law 14816
subst 14796 14492 14314 14815 14817
refl 14315
law 14819
subst 14795 14314 14492 14818 14820
subst 14496 8432 14491 14793 14821
* 4514 1
* 8989 14823
* 14497 2155
= 14824 14825
* 9035 59
* 645 2284
= 14827 14828
all 14829
* 7366 59
* 1021 70
= 14831 14832
all 14833
all 14834
spec 432 173 2073
spec 14835 589 14836
spec 14830 3094 14837
spec 14826 14355 14838
subst 14490 14493 14315 14822 14839
refl 14376
law 14841
subst 14489 14376 14315 14840 14842
refl 14370
law 14844
subst 14488 14315 14376 14843 14845
subst 14375 14378 14361 14486 14846
+ 14367 1
= 14368 14848
refl 14366
law 14850
subst 14849 14313 14316 2073 14851
subst 14369 14370 14361 14847 14852
+ 14348 1
* 9994 14854
+ 14367 14464
= 14855 14856
* 14337 8
+ 14338 14470
= 14858 14859
all 14860
spec 74 8433 2073
spec 14861 14356 14862
spec 14857 1 14863
subst 14364 14366 14361 14853 14864
mp 14362 14363 14865
intro 14866
mp 14354 14358 14867
intro 14868
mp 14346 2073 14869
intro 14870
gen 14871
mp 14319 14335 14872
intro 14873
dne 14874
mp 14312 2073 14875
intro 14876
gen 14877
mp 14232 14303 14878
intro 14879
dne 14880
mp 14229 2073 14881
intro 14882
gen 14883
mp 455 2073 14884
intro 14885
dne 14886
intro 14887
intro 14888
intro 14889
intro 14890
gen 14891
gen 14892
gen 14893
gen 14894
mp 478 14219 14895
intro 14896
* 2091 69
= 14898 1
* 117 83
* 117 69
* 132 14901
= 14902 1
* 117 12708
* 151 153
= 1 14905
spec 5871 70 5877
refl 428
law 14908
subst 14906 428 14904 14907 14909
= 14902 1418
= 14901 1
* 17 153
= 1 14913
= 14913 1
= 14913 70
refl 12708
law 14917
subst 14916 70 1369 13786 14918
subst 14915 14162 14026 14183 14919
subst 14914 12708 14026 14920 14918
* 17 64
= 14536 1
* 1 69
= 14545 59
refl 14924
law 14926
subst 14925 69 4229 13931 14927
* 1369 5
spec 13778 5 13779
* 70 5
= 14553 1369
refl 14931
law 14933
subst 14932 70 1369 13786 14934
= 1 14553
spec 5859 5 13791
subst 14936 14931 14922 14937 14934
subst 14923 14931 14929 14935 14938
subst 14923 14929 14924 14930 14939
subst 14923 14924 14026 14928 14940
= 14901 331
refl 83
law 14943
subst 14942 59 64 13759 14944
subst 14912 14922 14026 14941 14945
subst 14912 14026 12708 14921 14946
refl 14900
law 14948
subst 14911 83 12708 14947 14949
subst 14903 14904 428 14910 14950
spec 13087 59 13088
subst 14899 14900 428 14951 14952
gen 14953
gen 14954
gen 14955
gen 14956
mp 433 14897 14957
intro 14958
spec 415 1 2073
mp 322 14960 2073
* 173 1
* 17 13667
s 14963
= 14962 14964
imp 14965 89
all 14966
imp 14967 89
s 59
* 6 14969
= 14970 419
spec 14966 14969 2073
s 64
* 198 14973
* 1 1
* 1 14975
s 14976
= 14974 14977
subst 1742 5 198 2073 2516
* 6 5
s 14980
* 8668 14981
= 14982 1
+ 14975 14976
+ 14975 14984
+ 14975 14985
+ 1 14986
+ 1 14987
+ 1 14988
+ 51 14989
+ 51 14990
* 198 198
* 198 14992
s 14993
* 6 6
* 6 14995
s 14996
= 1 14997
= 14997 1
+ 14990 51
+ 417 418
+ 417 15001
+ 417 15002
+ 5 15003
+ 5 15004
+ 5 15005
+ 51 15006
+ 15007 51
= 15008 1
+ 14989 51
+ 51 15010
+ 15006 51
+ 51 15012
= 15013 309
= 15012 1
+ 51 14988
+ 1 15016
spec 13207 14988 13209
+ 14988 51
+ 1 15019
+ 15005 51
+ 5 15021
= 15022 8
= 15021 1
+ 51 14987
+ 1 15025
spec 13207 14987 13209
+ 14987 51
+ 1 15028
+ 15004 51
+ 5 15030
= 15031 8
= 15030 1
+ 51 14986
+ 1 15034
spec 13207 14986 13209
+ 14986 51
+ 1 15037
+ 15003 51
+ 5 15039
= 15040 8
= 15039 1
+ 51 14985
+ 14975 15043
+ 417 309
+ 417 1
+ 51 15046
= 15045 15047
+ 13667 8
+ 13667 1
+ 5 15050
= 15049 15051
all 15052
spec 34 14975 2073
spec 15053 51 15054
spec 15048 14985 15055
+ 14985 51
+ 14975 15057
+ 15002 51
+ 417 15059
= 15060 15046
= 15059 1
+ 51 14984
+ 14975 15063
spec 15048 14984 15055
+ 14984 51
+ 14975 15066
+ 15001 51
+ 417 15068
= 15069 15046
= 15068 1
+ 51 14976
+ 14975 15072
spec 15048 14976 15055
+ 14976 51
+ 14975 15075
+ 418 51
+ 417 15077
= 15078 15046
+ 418 1
+ 1 418
= 15080 15081
spec 15 14976 2073
spec 15082 51 15083
refl 15076
law 15085
subst 15079 15075 15072 15084 15086
+ 15001 1
+ 417 15080
= 15088 15089
+ 13667 5
+ 15091 1
= 15092 15049
all 15093
spec 23 14975 2073
spec 15094 14976 15095
spec 15090 51 15096
subst 15071 15076 15073 15087 15097
subst 15071 15073 15063 15074 15098
refl 15067
law 15100
subst 15070 15066 15063 15099 15101
+ 15002 1
+ 417 15088
= 15103 15104
spec 15094 14984 15095
spec 15105 51 15106
subst 15062 15067 15064 15102 15107
subst 15062 15064 15043 15065 15108
refl 15058
law 15110
subst 15061 15057 15043 15109 15111
+ 15003 1
+ 417 15103
= 15113 15114
spec 15094 14985 15095
spec 15115 51 15116
subst 15042 15058 15044 15112 15117
subst 15042 15044 15034 15056 15118
refl 15038
law 15120
subst 15041 15037 15034 15119 15121
+ 15004 1
+ 5 15113
= 15123 15124
spec 22 14986 11748
spec 15125 51 15126
subst 15033 15038 15035 15122 15127
subst 15033 15035 15025 15036 15128
refl 15029
law 15130
subst 15032 15028 15025 15129 15131
+ 15005 1
+ 5 15123
= 15133 15134
spec 22 14987 11748
spec 15135 51 15136
subst 15024 15029 15026 15132 15137
subst 15024 15026 15016 15027 15138
refl 15020
law 15140
subst 15023 15019 15016 15139 15141
+ 15006 1
+ 5 15133
= 15143 15144
spec 22 14988 11748
spec 15145 51 15146
subst 15015 15020 15017 15142 15147
subst 15015 15017 14990 15018 15148
refl 15011
law 15150
subst 15014 15010 14990 15149 15151
+ 15007 1
+ 51 15143
= 15153 15154
spec 13714 14989 13715
spec 15155 51 15156
subst 15009 15011 14991 15152 15157
s 14990
= 1 15008
+ 14990 0
s 15161
+ 15007 0
s 15163
= 15164 198
add0 14990
law 15166
refl 15162
law 15168
subst 15165 15161 14990 15167 15169
addS 14990 0
law 15171
subst 15009 15162 15159 15170 15172
refl 15000
law 15174
subst 15160 15000 15159 15173 15175
= 14997 198
= 14996 1
+ 1 14975
+ 1 15179
+ 51 15180
* 309 15181
+ 5 417
+ 5 15183
+ 51 15184
* 4764 15185
= 15186 1
+ 1 14985
+ 15181 15188
+ 5 15002
+ 15185 15190
= 15191 1
+ 15180 15188
+ 51 15193
+ 15184 15190
+ 51 15195
= 15196 309
= 15195 1
+ 15179 15188
+ 1 15199
+ 15183 15190
+ 5 15201
= 15202 8
= 15201 1
+ 14975 15188
+ 1 15205
+ 417 15190
+ 5 15207
= 15208 8
+ 417 8
+ 5 15046
= 15210 15211
spec 15053 1 15054
spec 15212 14985 15213
refl 15206
law 15215
subst 15209 15205 14987 15214 15216
+ 15183 1
= 15218 15211
spec 22 14975 11748
spec 15219 15188 15220
subst 15204 15206 14988 15217 15221
refl 15200
law 15223
subst 15203 15199 14988 15222 15224
+ 15184 1
+ 5 15218
= 15226 15227
spec 22 15179 11748
spec 15228 15188 15229
subst 15198 15200 14989 15225 15230
refl 15194
law 15232
subst 15197 15193 14989 15231 15233
+ 15185 1
+ 51 15226
= 15235 15236
spec 13714 15180 13715
spec 15237 15188 15238
subst 15192 15194 14990 15234 15239
* 51 15181
* 1 15181
+ 15241 15242
* 51 15185
* 5 15185
+ 15244 15245
= 15246 1
+ 15181 15242
+ 15185 15245
= 15249 15235
= 15245 1
* 1 15180
+ 52 15252
* 5 15184
+ 11799 15254
= 15255 1
+ 1 15252
+ 5 15254
= 15258 8
= 15254 1
* 1 15179
+ 14975 15261
* 5 15183
+ 417 15263
= 15264 15046
* 5 8
+ 417 59
= 15266 15267
spec 73 1 11852
spec 15268 14975 15269
refl 15262
law 15271
subst 15265 15261 14984 15270 15272
spec 15268 15179 15269
subst 15260 15262 14985 15273 15274
refl 15257
law 15276
subst 15259 15252 14985 15275 15277
+ 1 15254
= 15255 15279
refl 15253
law 15281
subst 15280 52 1 11860 15282
subst 15256 15257 15188 15278 15283
spec 11867 15180 11868
subst 15251 15253 15188 15284 15285
refl 15248
law 15287
subst 15250 15242 15188 15286 15288
+ 1 15245
= 15246 15290
= 15244 1
* 51 15180
+ 13833 15293
* 51 15184
+ 13833 15295
= 15296 1
+ 51 15293
+ 51 15295
= 15299 309
= 15295 1
* 51 15179
+ 55 15302
* 51 15183
+ 238 15304
= 15305 1
+ 1 15302
+ 5 15304
= 15308 8
= 15304 1
* 51 14975
+ 55 15311
* 51 417
+ 238 15313
= 15314 1
+ 1 15311
+ 5 15313
= 15317 8
spec 56 14975 2073
refl 15316
law 15320
subst 15318 15311 14975 15319 15321
+ 1 15313
= 15314 15323
refl 15312
law 15325
subst 15324 55 1 3710 15326
subst 15315 15316 15179 15322 15327
spec 13175 1 13176
spec 13174 14975 15329
subst 15310 15312 15179 15328 15330
refl 15307
law 15332
subst 15309 15302 15179 15331 15333
+ 1 15304
= 15305 15335
refl 15303
law 15337
subst 15336 55 1 3710 15338
subst 15306 15307 15180 15334 15339
spec 13174 15179 15329
subst 15301 15303 15180 15340 15341
refl 15298
law 15343
subst 15300 15293 15180 15342 15344
+ 1 15295
= 15296 15346
refl 15294
law 15348
subst 15347 13833 51 13848 15349
subst 15297 15298 15181 15345 15350
spec 13855 15180 13856
subst 15292 15294 15181 15351 15352
refl 15243
law 15354
subst 15291 15241 15181 15353 15355
subst 15247 15248 15189 15289 15356
spec 4768 1 4769
spec 4767 15181 15358
subst 15187 15243 15189 15357 15359
subst 15187 15189 14990 15240 15360
* 309 14992
* 4764 14995
= 15363 4765
= 14995 1
* 309 309
* 4764 4764
= 15367 1
+ 309 15179
spec 13713 15179 14290
* 1 309
+ 13853 15371
* 51 4764
* 5 4764
+ 15373 15374
= 15375 1
+ 309 15371
+ 4764 15374
= 15378 13712
= 15374 1
+ 52 14975
+ 11799 417
+ 1 417
= 15382 15383
refl 15381
law 15385
subst 15384 52 1 11860 15386
spec 11867 1 11868
subst 15380 15381 15179 15387 15388
refl 15377
law 15390
subst 15379 15371 15179 15389 15391
+ 1 15374
= 15375 15393
= 15373 1
+ 13833 238
= 15396 1
+ 51 55
+ 51 238
= 15399 309
refl 15398
law 15401
subst 15400 55 1 3710 15402
+ 1 238
= 15396 15404
refl 13854
law 15406
subst 15405 13833 51 13848 15407
subst 15397 15398 309 15403 15408
spec 13855 1 13856
subst 15395 13854 309 15409 15410
refl 15372
law 15412
subst 15394 13853 309 15411 15413
subst 15376 15377 15369 15392 15414
spec 4767 309 15358
subst 15368 15372 15369 15415 15416
subst 15368 15369 15181 15370 15417
* 309 198
* 4764 6
= 15420 4765
refl 15419
law 15422
subst 15421 198 309 3818 15423
* 1 6
= 14995 15425
refl 14992
law 15427
subst 15426 198 309 3818 15428
subst 15365 15419 15366 15424 15429
subst 15365 15366 15181 15418 15430
refl 15362
law 15432
subst 15364 14992 15181 15431 15433
* 1 14995
= 14996 15435
refl 14993
law 15437
subst 15436 198 309 3818 15438
subst 15178 15362 15182 15434 15439
subst 15178 15182 14990 15361 15440
refl 14994
law 15442
subst 15177 14993 14990 15441 15443
subst 14999 15159 15000 15176 15444
subst 14999 15000 14991 15158 15445
subst 14998 14994 14991 15446 15443
+ 51 309
+ 51 15179
* 15448 15449
+ 51 4764
+ 51 15183
* 15451 15452
= 15453 1
+ 1 15188
+ 51 15455
+ 15449 15456
+ 5 15190
+ 51 15458
+ 15452 15459
= 15460 1
+ 15179 15456
+ 51 15462
+ 15183 15459
+ 51 15464
= 15465 309
= 15464 1
+ 14975 15456
+ 1 15468
+ 417 15459
+ 5 15470
= 15471 8
= 15470 1
+ 14975 15455
+ 51 15474
+ 417 15458
+ 51 15476
= 15477 309
= 15476 1
spec 15212 15188 15213
subst 15479 15206 14988 15217 15480
refl 15475
law 15482
subst 15478 15474 14988 15481 15483
spec 15048 15455 15055
subst 15473 15475 15016 15484 15485
refl 15469
law 15487
subst 15472 15468 15016 15486 15488
spec 15219 15456 15220
subst 15467 15469 15017 15489 15490
subst 15467 15017 14990 15018 15491
refl 15463
law 15493
subst 15466 15462 14990 15492 15494
+ 15452 1
+ 51 15218
= 15496 15497
spec 13714 15179 13715
spec 15498 15456 15499
subst 15461 15463 14991 15495 15500
* 51 15449
* 309 15449
+ 15502 15503
* 51 15452
* 4764 15452
+ 15505 15506
= 15507 1
+ 15449 15503
+ 15452 15506
= 15510 15496
= 15506 1
+ 1 14984
+ 15449 15513
+ 5 15001
+ 15452 15515
= 15516 1
+ 15179 15513
+ 51 15518
+ 15183 15515
+ 51 15520
= 15521 309
= 15520 1
+ 14975 15513
+ 1 15524
+ 417 15515
+ 5 15526
= 15527 8
spec 15212 14984 15213
refl 15525
law 15530
subst 15528 15524 15188 15529 15531
spec 15219 15513 15220
subst 15523 15525 15455 15532 15533
refl 15519
law 15535
subst 15522 15518 15455 15534 15536
spec 15498 15513 15499
subst 15517 15519 15456 15537 15538
* 1 15449
+ 15502 15540
* 5 15452
+ 15505 15542
= 15543 1
+ 15449 15540
+ 15452 15542
= 15546 15496
= 15542 1
+ 52 15261
+ 11799 15263
= 15550 1
+ 1 15261
+ 5 15263
= 15553 8
refl 15552
law 15555
subst 15554 15261 14984 15270 15556
+ 1 15263
= 15550 15558
refl 15549
law 15560
subst 15559 52 1 11860 15561
subst 15551 15552 15513 15557 15562
spec 11867 15179 11868
subst 15548 15549 15513 15563 15564
refl 15545
law 15566
subst 15547 15540 15513 15565 15567
+ 1 15542
= 15543 15569
= 15505 1
+ 13833 15302
+ 13833 15304
= 15573 1
+ 51 15302
+ 51 15304
= 15576 309
refl 15575
law 15578
subst 15577 15302 15179 15331 15579
= 15573 15335
refl 15572
law 15582
subst 15581 13833 51 13848 15583
subst 15574 15575 15449 15580 15584
spec 13855 15179 13856
subst 15571 15572 15449 15585 15586
refl 15541
law 15588
subst 15570 15502 15449 15587 15589
subst 15544 15545 15514 15568 15590
spec 4767 15449 15358
subst 15512 15541 15514 15591 15592
subst 15512 15514 15456 15539 15593
refl 15509
law 15595
subst 15511 15503 15456 15594 15596
+ 1 15506
= 15507 15598
refl 15504
law 15600
subst 15599 15502 15449 15587 15601
subst 15508 15509 15457 15597 15602
* 15451 1
+ 55 4765
= 15604 15605
spec 4768 309 4769
spec 15606 15449 15607
subst 15454 15504 15457 15603 15608
subst 15454 15457 14991 15501 15609
* 198 1
s 15611
* 15448 15612
* 15451 14981
= 15614 15604
= 14981 1
+ 15179 51
+ 15183 51
= 15618 1
+ 51 14975
+ 1 15620
spec 13207 14975 13209
+ 14975 51
+ 1 15623
+ 417 51
+ 5 15625
= 15626 8
= 15046 15383
spec 15 14975 2073
spec 15628 51 15629
refl 15624
law 15631
subst 15627 15623 15620 15630 15632
spec 15219 51 15220
subst 15619 15624 15621 15633 15634
subst 15619 15621 15449 15622 15635
s 15179
= 1 15618
+ 15179 0
s 15639
+ 15183 0
s 15641
= 15642 198
add0 15179
law 15644
refl 15640
law 15646
subst 15643 15639 15179 15645 15647
addS 15179 0
law 15649
subst 15619 15640 15637 15648 15650
refl 15617
law 15652
subst 15638 15617 15637 15651 15653
= 14981 198
= 14980 1
* 309 1
* 4764 5
= 15658 1
+ 55 14975
+ 238 417
= 15661 15383
refl 15660
law 15663
subst 15662 55 1 3710 15664
spec 4767 1 15358
subst 15659 15660 15179 15665 15666
= 14980 64
refl 15611
law 15669
subst 15668 198 309 3818 15670
subst 15656 15657 15179 15667 15671
refl 15612
law 15673
subst 15655 15611 15179 15672 15674
subst 15616 15637 15617 15654 15675
subst 15616 15617 15449 15636 15676
refl 15613
law 15678
subst 15615 15612 15449 15677 15679
* 1 14981
= 14982 15681
s 198
= 8668 1
+ 309 51
+ 4764 51
= 15686 1
+ 51 3789
+ 51 3792
= 15689 309
refl 15688
law 15691
subst 15690 3789 309 3791 15692
spec 13713 51 14290
subst 15687 15688 15448 15693 15694
s 309
= 1 15686
+ 309 0
s 15698
+ 4764 0
s 15700
= 15701 198
add0 309
law 15703
refl 15699
law 15705
subst 15702 15698 309 15704 15706
addS 309 0
law 15708
subst 15687 15699 15696 15707 15709
refl 15685
law 15711
subst 15697 15685 15696 15710 15712
= 8668 198
refl 15683
law 15715
subst 15714 198 309 3818 15716
subst 15684 15696 15685 15713 15717
subst 15684 15685 15448 15695 15718
* 15683 15612
refl 15720
law 15721
subst 15682 15683 15448 15719 15722
subst 14983 15613 15450 15680 15723
subst 14983 15450 14991 15610 15724
subst 14983 14991 14994 15447 15725
subst 14978 198 5 14979 15726
mp 14971 14972 15727
intro 15728
mp 14968 2073 15729
intro 15730
gen 15731
mp 201 14961 15732
intro 15733
dne 15734
intro 15735
gen 15736
mp 425 14959 15737
intro 15738
spec 203 1 2073
spec 2375 1 2376
mp 322 15741 2073
mp 2373 15742 3904
intro 15743
mp 197 15740 15744
intro 15745
gen 15746
mp 416 15739 15747
intro 15748
imp 403 89
all 15750
= 10386 17
imp 15752 89
all 15753
imp 15754 89
imp 15755 89
imp 693 15756
imp 15757 89
imp 15758 89
all 15759
imp 15760 89
* 198 5
spec 393 15762 2073
spec 15761 17 15763
imp 701 89
all 15765
imp 15766 89
spec 15765 1 2073
imp 10393 701
* 458 1
+ 15770 5
= 15771 589
imp 15772 89
all 15773
imp 15774 89
imp 15775 89
imp 8157 15776
imp 15777 89
imp 15778 8166
all 15779
= 396 596
imp 15781 89
all 15782
imp 15783 89
imp 15784 89
imp 262 15785
imp 15786 89
= 596 264
imp 15788 89
all 15789
imp 15790 89
imp 15791 89
imp 262 15792
imp 15793 89
imp 15787 15794
all 15795
all 15796
spec 407 117 2073
spec 15797 17 15798
spec 15780 5 15799
spec 15769 1 15800
mp 403 15801 2073
mp 271 15768 15802
intro 15803
mp 15767 2073 15804
intro 15805
gen 15806
mp 15751 15764 15807
intro 15808
dne 15809
gen 15810
gen 15811
gen 15812
mp 414 15749 15813
intro 15814
mp 402 2073 10532
intro 15816
dne 15817
mp 262 2073 15818
mp 400 2073 2073
intro 15820
intro 15821
mp 402 2073 15822
intro 15823
dne 15824
spec 541 1 2073
= 1 10545
subst 15827 396 132 2073 10555
subst 4291 396 264 10556 15828
mp 265 15826 15829
intro 15830
mp 543 2073 15831
intro 15832
gen 15833
mp 399 15825 15834
intro 15835
dne 15836
mp 268 15819 15837
intro 15838
intro 15839
gen 15840
gen 15841
gen 15842
gen 15843
mp 408 15815 15844
intro 15845
= 382 173
imp 15847 89
all 15848
imp 15849 89
imp 15850 89
imp 380 15851
imp 15852 89
imp 15853 89
all 15854
imp 15855 89
imp 392 15856
all 15857
+ 14962 5
= 15859 0
imp 15860 89
all 15861
imp 15862 89
imp 15863 89
imp 3587 15864
imp 15865 89
imp 15866 89
all 15867
imp 15868 89
ind 392
+ 58 0
= 15871 0
imp 15872 89
all 15873
imp 15874 89
imp 15875 89
imp 313 15876
imp 15877 89
spec 15867 0 2073
mp 313 2073 14234
* 198 0
+ 15881 0
= 15882 0
spec 15873 0 2073
* 6 0
+ 15885 0
= 15886 1
mul0 198
law 15888
add0 15881
law 15890
subst 15887 15881 0 15889 15891
mp 15883 15884 15892
intro 15893
mp 15875 15880 15894
intro 15895
mp 15878 15879 15896
intro 15897
mp 15869 15870 15898
+ 648 5
= 15900 376
imp 15901 89
all 15902
imp 15903 89
imp 15904 89
imp 13345 15905
imp 15906 89
imp 15907 89
all 15908
imp 15909 89
mp 386 2073 2073
intro 15911
intro 15912
mp 388 2073 15913
intro 15914
dne 15915
+ 10592 5
= 15917 638
imp 15918 89
all 15919
imp 15920 89
imp 15921 89
imp 13432 15922
imp 15923 89
imp 15924 89
all 15925
imp 15926 89
= 6 376
imp 15928 89
= 8371 638
imp 15930 89
all 15931
imp 15932 89
+ 648 173
= 15934 376
imp 15935 89
all 15936
imp 15937 89
imp 15938 89
imp 15933 15939
imp 15940 89
spec 15925 6 2073
imp 14267 89
= 8376 5
imp 15944 89
all 15945
imp 15946 89
imp 15943 15947
imp 3617 15948
spec 215 6 2073
spec 15949 376 15950
mp 9724 15951 2073
mp 15929 15952 2073
mp 15933 2073 15953
+ 381 6
= 15955 173
spec 15936 1 2073
+ 645 173
= 15958 1
s 382
s 10577
= 15961 198
refl 15960
law 15963
subst 15962 382 17 2073 15964
addS 381 5
law 15966
subst 15959 15960 173 15965 15967
mp 15956 15957 15968
intro 15969
mp 15938 15954 15970
intro 15971
mp 15941 15942 15972
intro 15973
mp 15927 2073 15974
intro 15975
+ 648 0
= 15977 376
imp 15978 89
all 15979
imp 15980 89
imp 15981 89
imp 11323 15982
imp 15983 89
spec 15925 0 2073
spec 313 117 2073
mp 11323 2073 15986
* 376 198
+ 15988 0
= 15989 173
spec 15979 198 2073
+ 11017 0
= 15992 1
+ 381 376
= 10859 1
+ 64 1
+ 64 173
= 15996 15997
= 1 638
= 1 173
refl 6
law 16001
subst 16000 6 376 2073 16002
refl 376
law 16004
subst 15999 376 6 16003 16005
+ 58 6
refl 16007
law 16008
subst 15998 6 376 16006 16009
subst 15995 15955 173 15968 16010
mulS 376 1
law 16012
add0 15988
law 16014
subst 15993 15988 15994 16013 16015
subst 15993 15994 173 16011 16016
mp 15990 15991 16017
intro 16018
mp 15981 15987 16019
intro 16020
mp 15984 15985 16021
intro 16022
mp 15927 2073 16023
intro 16024
mp 15929 15976 16025
intro 16026
dne 16027
mp 15927 2073 16028
intro 16029
gen 16030
mp 385 15916 16031
intro 16032
dne 16033
intro 16034
mp 388 2073 10750
intro 16036
dne 16037
mp 380 16035 16038
mp 15910 2073 16039
intro 16040
gen 16041
mp 391 2073 16042
intro 16043
dne 16044
intro 16045
gen 16046
mp 15858 15899 16047
gen 16048
mp 394 15846 16049
intro 16050
= 8 376
imp 16052 89
all 16053
imp 16054 89
imp 16055 361
imp 322 16056
all 16057
imp 16058 365
imp 16059 89
imp 16060 89
imp 322 16061
imp 16062 89
imp 16063 89
all 16064
imp 16065 89
imp 373 16066
all 16067
imp 221 89
all 16069
imp 16070 89
imp 16071 361
imp 322 16072
all 16073
imp 16074 205
imp 16075 89
imp 16076 89
imp 322 16077
imp 16078 89
imp 16079 89
all 16080
imp 16081 89
ind 373
= 59 173
imp 16084 89
all 16085
imp 16086 89
imp 16071 16087
imp 322 16088
all 16089
imp 107 89
imp 16090 16091
imp 16092 89
imp 16093 89
imp 313 16094
imp 16095 89
spec 16080 198 2073
= 309 0
imp 16098 89
all 16099
imp 16100 89
spec 186 0 2073
imp 113 322
imp 318 16103
all 16104
spec 130 51 2073
spec 16105 1 16106
spec 16104 0 16107
mp 322 16108 2073
mp 16071 16109 2073
mp 16101 16102 16110
intro 16111
dne 16112
intro 16113
intro 16114
gen 16115
mp 16090 2073 16116
mp 107 16117 10368
intro 16118
mp 16093 15880 16119
intro 16120
mp 16096 16097 16121
intro 16122
mp 16082 16083 16123
= 8 638
imp 16125 89
all 16126
imp 16127 89
imp 16128 361
imp 322 16129
all 16130
imp 712 89
imp 16131 16132
imp 16133 89
imp 16134 89
imp 322 16135
imp 16136 89
imp 16137 89
all 16138
imp 16139 89
* 5 173
= 309 16141
imp 16142 89
all 16143
imp 16144 89
* 17 376
= 59 16146
imp 16147 89
all 16148
imp 16149 89
imp 16055 16150
imp 322 16151
all 16152
= 118 16141
imp 16154 89
all 16155
imp 16156 89
imp 16157 89
imp 16153 16158
imp 16159 89
imp 16160 89
imp 16145 16161
imp 16162 89
spec 16138 15425 2073
= 309 173
imp 16165 89
all 16166
imp 16167 89
spec 329 1 2073
spec 328 6 16169
mp 322 16170 2073
spec 313 5 2073
mp 16168 16171 16172
mp 16145 2073 16173
imp 16000 89
= 70 117
imp 16176 89
all 16177
imp 16178 89
= 70 153
imp 16180 89
all 16181
imp 16182 89
imp 16179 16183
spec 342 1 2073
spec 341 5 16185
spec 16184 173 16186
imp 441 493
imp 322 16188
spec 16189 1 2073
mp 322 16190 2073
spec 344 17 13550
spec 214 173 11112
mp 16055 16193 2073
mp 16175 16194 2073
mp 380 16192 16195
mp 357 16191 16196
mp 361 16187 16197
mp 16150 2073 16198
intro 16199
= 64 16141
spec 16148 5 2073
= 1369 16146
subst 2660 1 173 2073 2669
* 1 376
= 381 16205
spec 66 173 2073
spec 16206 5 16207
subst 16203 173 1 16204 16208
mp 16201 16202 16209
intro 16210
mp 16150 2073 16211
intro 16212
mp 16175 16200 16213
intro 16214
dne 16215
intro 16216
intro 16217
gen 16218
mp 16153 2073 16219
= 8 16141
imp 16221 89
all 16222
imp 16223 89
spec 9513 1 9514
spec 11268 15425 16225
mp 126 16226 2073
spec 352 1 2073
spec 351 6 16228
mp 16168 16229 16172
mp 16224 16227 16230
mp 16157 16220 16231
intro 16232
mp 16160 16174 16233
intro 16234
mp 16163 16164 16235
intro 16236
intro 16237
mp 126 2073 2073
intro 16239
intro 16240
mp 366 2073 16241
intro 16242
dne 16243
mp 126 16238 16244
intro 16245
mp 364 2073 2073
intro 16247
intro 16248
mp 366 2073 16249
intro 16250
dne 16251
mp 364 16246 16252
intro 16253
mp 367 2073 2073
intro 16255
intro 16256
mp 369 2073 16257
intro 16258
dne 16259
mp 367 16254 16260
intro 16261
mp 369 2073 9681
intro 16263
dne 16264
mp 322 16262 16265
intro 16266
mp 370 16267 2073
mp 16140 2073 16268
intro 16269
gen 16270
mp 372 2073 16271
intro 16272
dne 16273
intro 16274
gen 16275
mp 16068 16124 16276
gen 16277
mp 375 16051 16278
intro 16279
+ 11802 1
= 16281 69
imp 16282 89
all 16283
imp 16284 89
= 25 11802
imp 16286 89
all 16287
imp 16288 89
= 118 12596
imp 16290 89
all 16291
imp 16292 89
+ 12596 1
= 16294 5
imp 16295 89
all 16296
imp 16297 89
imp 16298 126
imp 16293 16299
spec 11269 11799 11270
spec 16300 59 16301
= 5 11799
spec 2657 11799 2658
= 1 11802
refl 11799
law 16306
subst 16305 11799 5 6474 16307
mp 16303 16304 16308
mp 16289 16302 16309
= 16294 153
imp 16311 89
all 16312
imp 16313 89
imp 322 16314
imp 13367 16315
= 152 3822
imp 16317 89
all 16318
imp 16319 89
imp 113 16320
imp 11315 16321
all 16322
= 3837 153
imp 16324 89
all 16325
imp 16326 89
imp 113 16327
imp 3296 16328
all 16329
all 16330
spec 162 5 2073
spec 16331 5 16332
spec 16323 51 16333
spec 16316 1 16334
mp 9716 16335 9718
mp 322 16336 2073
mp 16285 16310 16337
intro 16338
gen 16339
gen 16340
mp 353 16280 16341
intro 16342
+ 6763 1
= 16344 3792
imp 16345 89
all 16346
imp 16347 89
= 6814 18
imp 16349 89
all 16350
imp 16351 89
imp 16352 1319
all 16353
spec 171 5 2073
spec 16354 1 16355
spec 169 51 16356
= 174 3792
imp 16358 89
all 16359
imp 16360 89
= 16344 173
imp 16362 89
all 16363
imp 16364 89
+ 4775 1
= 16366 376
imp 16367 89
all 16368
imp 16369 89
= 16366 5
imp 16371 89
all 16372
imp 16373 89
imp 3617 16374
imp 16370 16375
+ 4780 1
= 16377 17
imp 16378 89
all 16379
imp 16380 89
= 16377 5
imp 16382 89
all 16383
imp 16384 89
imp 113 16385
imp 16381 16386
all 16387
spec 130 3792 2073
spec 16388 6 16389
spec 16376 3789 16390
= 3792 6
imp 14270 16374
spec 115 3792 2073
spec 16393 6 16394
subst 16000 6 4764 14283 16002
subst 14270 4764 6 16396 14268
mp 16392 16395 16397
mp 16365 16391 16398
= 7 3792
imp 16400 89
all 16401
imp 16402 89
= 742 173
imp 16404 89
all 16405
imp 16406 89
imp 191 3617
imp 16407 16408
spec 7570 198 7571
spec 16409 3789 16410
mp 178 16411 2073
= 198 3789
spec 3784 3789 3785
subst 3793 3789 309 3791 3809
subst 3783 309 3789 16415 3818
mp 16413 16414 16416
mp 16403 16412 16417
mp 16361 16399 16418
mp 16348 16357 16419
intro 16420
gen 16421
gen 16422
mp 346 16343 16423
intro 16424
= 1418 426
imp 16426 89
all 16427
imp 16428 89
* 117 64
= 16430 69
spec 16427 64 2073
* 132 4229
= 16433 1
* 331 5
* 3822 17
= 16436 1369
refl 16435
law 16438
subst 16437 331 17 2073 16439
= 1 16436
spec 6686 5 6687
subst 16441 16435 16430 16442 16439
subst 16434 16435 69 16440 16443
mp 16431 16432 16444
intro 16445
mp 16429 2073 16446
intro 16447
gen 16448
mp 334 2073 16449
intro 16450
dne 16451
intro 16452
gen 16453
gen 16454
gen 16455
mp 343 16425 16456
intro 16457
+ 13833 1
= 16459 69
imp 16460 89
all 16461
imp 16462 89
= 309 13833
imp 16464 89
all 16465
imp 16466 89
= 16459 5
imp 16468 89
all 16469
imp 16470 89
imp 16471 322
imp 16467 16472
spec 16105 13833 16106
spec 16473 59 16474
= 51 13833
= 51 1
imp 16477 322
spec 115 51 2073
spec 16478 13833 16479
= 1 13833
refl 13833
law 16482
subst 16481 13833 51 13848 16483
mp 16476 16480 16484
mp 16467 16475 16485
= 16459 153
imp 16487 89
all 16488
imp 16489 89
imp 322 16490
imp 570 16491
= 11334 3822
imp 16493 89
all 16494
imp 16495 89
imp 113 16496
imp 437 16497
all 16498
spec 11349 5 11350
spec 16499 51 16500
spec 16492 1 16501
mp 318 16502 2073
mp 322 16503 2073
mp 16463 16486 16504
intro 16505
intro 16506
gen 16507
gen 16508
mp 330 16458 16509
intro 16510
imp 102 313
spec 180 0 2073
spec 16512 1 16513
mp 102 16514 2518
gen 16515
mp 314 16511 16516
intro 16517
= 51 245
imp 16519 89
all 16520
imp 16521 89
imp 16522 89
imp 243 16523
imp 16524 89
= 51 264
imp 16526 89
all 16527
imp 16528 89
imp 16529 89
imp 262 16530
imp 16531 89
s 5848
+ 16533 1
= 16534 278
imp 16535 89
all 16536
imp 16537 89
+ 283 5848
= 51 16539
imp 16540 89
all 16541
imp 16542 89
imp 16543 89
imp 16538 16544
imp 16545 89
imp 16532 16546
imp 256 16547
all 16548
all 16549
imp 16525 89
imp 16550 16551
imp 16552 89
imp 16553 89
imp 16525 16554
imp 16555 89
imp 16556 89
all 16557
imp 16558 89
spec 305 51 2073
s 13833
= 237 16561
imp 16562 89
all 16563
imp 16564 89
* 1 16561
+ 16566 51
= 51 16567
imp 16568 89
all 16569
imp 16570 89
imp 16571 89
imp 16565 16572
imp 16573 89
* 173 51
s 16575
= 7 16576
imp 16577 89
all 16578
imp 16579 89
* 1 16576
+ 16581 5
= 51 16582
imp 16583 89
all 16584
imp 16585 89
imp 16586 89
imp 16580 16587
imp 16588 89
+ 4609 1
* 276 51
s 16591
= 16590 16592
imp 16593 89
all 16594
imp 16595 89
* 1 16592
+ 16597 4588
= 51 16598
imp 16599 89
all 16600
imp 16601 89
imp 16602 89
imp 16596 16603
imp 16604 89
imp 16589 16605
imp 256 16606
all 16607
all 16608
imp 16574 89
imp 16609 16610
imp 16611 89
imp 16612 89
imp 16574 16613
imp 16614 89
spec 16557 51 2073
+ 236 0
= 16617 16561
spec 16563 0 2073
= 16617 1
+ 51 51
= 1 16561
= 16561 1
= 1 16621
= 16621 1
+ 51 0
s 16626
= 16627 198
add0 51
law 16629
refl 16627
law 16631
subst 16628 16626 51 16630 16632
addS 51 0
law 16634
subst 16625 16627 236 16633 16635
refl 16621
law 16637
subst 16624 16621 236 16636 16638
= 16561 198
refl 16561
law 16641
subst 16640 13833 51 13848 16642
subst 16623 236 16621 16639 16643
subst 16622 16561 16621 16644 16642
+ 16621 0
add0 16621
law 16647
= 16617 3795
refl 16617
law 16650
subst 16649 236 16621 16639 16651
subst 16620 16646 16621 16648 16652
subst 16620 16621 16561 16645 16653
mp 16618 16619 16654
intro 16655
mp 16565 2073 16656
* 0 16561
+ 16658 51
= 51 16659
spec 16569 0 2073
= 1 16659
= 16659 1
+ 0 51
spec 3 51 2073
= 16659 3789
= 16658 1
* 0 16621
spec 49 16621 2073
= 16658 48
refl 16658
law 16671
subst 16670 16561 16621 16644 16672
subst 16667 16668 0 16669 16673
refl 16659
law 16675
subst 16666 16658 0 16674 16676
subst 16663 16664 51 16665 16677
subst 16662 16659 51 16678 16676
mp 16660 16661 16679
intro 16680
mp 16571 16657 16681
intro 16682
mp 16574 2073 16683
mp 16609 2073 9780
mp 16574 16685 16683
intro 16686
mp 16612 16684 16687
intro 16688
mp 16615 16616 16689
intro 16690
mp 16559 16560 16691
intro 16692
gen 16693
mp 308 16518 16694
intro 16695
imp 122 89
= 226 225
= 225 5818
= 17 117
imp 16699 16700
imp 14239 16701
= 5818 226
= 117 5
imp 16703 16704
imp 1319 16705
all 16706
spec 231 5 2073
spec 16707 17 16708
spec 16702 1 16709
imp 16132 441
spec 211 17 2073
spec 16711 5 16712
mp 16697 16713 2073
mp 452 16710 16714
* 117 6
= 1 16716
refl 225
law 16718
subst 16717 225 226 2073 16719
mp 16698 16715 16720
subst 1742 5 17 16721 2516
mp 37 2073 16722
intro 16723
= 5818 225
imp 16725 7241
imp 137 16726
* 132 198
= 16728 226
= 132 5
imp 16729 16730
imp 9510 16731
all 16732
spec 231 17 2073
spec 16733 5 16734
spec 16727 1 16735
mp 122 16736 2073
mp 227 16737 2073
mp 37 2073 16738
intro 16739
mp 16697 16724 16740
intro 16741
dne 16742
intro 16743
gen 16744
gen 16745
gen 16746
mp 235 16696 16747
intro 16748
= 15425 0
= 132 133
= 1 4785
refl 4783
law 16753
subst 16752 4783 117 4789 16754
subst 16751 0 1 3904 16755
subst 7242 118 17 2073 16756
intro 16757
= 15996 0
= 12433 0
imp 16760 196
spec 223 64 2073
spec 16761 1 16762
+ 4229 5
= 16764 1
= 1 16141
mulS 1 5
law 16767
refl 15425
law 16769
subst 16766 15425 15996 16768 16770
subst 16765 15425 0 2073 16771
mp 16759 16763 16772
mp 196 16758 16773
intro 16774
+ 16716 15425
+ 16716 0
= 16776 16777
+ 1 16141
= 16779 3795
= 16141 0
imp 16780 16781
+ 1 16146
= 16783 13
= 16146 5
imp 16784 16785
all 16786
spec 46 15425 2073
spec 16787 0 16788
spec 16782 16716 16789
* 132 173
+ 16791 16141
= 16792 1
* 118 6
* 6813 173
= 16795 1
* 17 6
* 117 173
= 16798 1
+ 16791 0
= 1 16800
add0 16716
law 16802
refl 16777
law 16804
subst 16801 16777 16716 16803 16805
= 1 16791
refl 16716
law 16808
subst 16807 16716 16797 2073 16809
subst 16799 16716 16777 16806 16810
* 1 173
= 16795 16812
refl 16794
law 16814
subst 16813 118 17 2073 16815
subst 16796 16797 16777 16811 16816
+ 4588 117
+ 64 16818
+ 1 16819
= 1 16795
* 6764 4764
+ 5 132
* 16823 6736
= 16824 1
+ 1 64
+ 16826 16818
+ 14513 1
+ 5 12433
= 16828 16829
spec 22 64 11748
spec 16830 16818 16831
* 1 4764
* 117 4764
+ 16833 16834
* 5 6736
* 132 6736
+ 16836 16837
= 16838 1
+ 16826 16834
+ 14513 16837
= 16841 16828
= 16837 1
+ 117 4588
spec 4777 4588 4778
+ 12596 153
* 132 51
+ 16847 151
= 16848 1
+ 117 153
+ 132 151
= 16851 133
refl 16850
law 16853
subst 16852 153 4588 4603 16854
= 16848 4754
spec 53 117 2073
refl 16846
law 16858
subst 16856 12596 117 16857 16859
subst 16849 16850 16844 16855 16860
* 132 309
+ 16847 1418
= 16862 16863
spec 14580 51 14581
spec 16864 5 16865
subst 16843 16846 16844 16861 16866
subst 16843 16844 16818 16845 16867
refl 16840
law 16869
subst 16842 16834 16818 16868 16870
+ 1 16837
= 16838 16872
= 16836 1
+ 52 64
+ 11799 4229
+ 1 4229
= 16876 16877
refl 16875
law 16879
subst 16878 52 1 11860 16880
spec 11867 5 11868
subst 16874 16875 16826 16881 16882
refl 16835
law 16884
subst 16873 16833 16826 16883 16885
subst 16839 16840 16827 16871 16886
* 16823 1
+ 59 1418
= 16888 16889
spec 79 117 11878
spec 16890 4764 16891
subst 16825 16835 16827 16887 16892
subst 16825 16827 16820 16832 16893
* 6764 6
* 16823 173
= 16896 16888
refl 16895
law 16898
subst 16897 6 4764 14283 16899
spec 4777 1 4778
subst 16813 118 6764 16901 16815
subst 16796 16895 16822 16900 16902
subst 16796 16822 16820 16894 16903
subst 16821 16794 16820 16904 16815
+ 16818 16826
+ 4593 132
+ 16907 14513
= 16908 1
+ 64 117
+ 1 16910
+ 4588 16911
+ 4229 132
+ 5 16913
+ 4593 16914
= 16915 1
+ 4588 16910
+ 1 16917
+ 4593 16913
+ 5 16919
= 16920 8
+ 4593 12433
+ 4229 4594
= 16922 16923
spec 14686 64 14687
spec 16924 117 16925
refl 16918
law 16927
subst 16921 16917 16819 16926 16928
spec 14686 1 14687
spec 13701 16910 16930
subst 16916 16918 16820 16929 16931
+ 117 16826
+ 4588 16933
+ 132 14513
+ 4593 16935
= 16936 4594
= 16935 1
+ 117 64
+ 1 16939
+ 132 4229
+ 5 16941
= 16942 8
spec 4777 64 4778
refl 16940
law 16945
subst 16943 16939 16910 16944 16946
spec 6797 64 12203
subst 16938 16940 16911 16947 16948
refl 16934
law 16950
subst 16937 16933 16911 16949 16951
+ 16907 1
+ 4593 133
= 16953 16954
+ 874 5
+ 16956 1
= 16957 14682
all 16958
spec 23 4588 2073
spec 16959 117 16960
spec 16955 16826 16961
subst 16909 16934 16912 16952 16962
subst 16909 16912 16820 16932 16963
+ 16818 15425
+ 16907 16141
= 16966 16953
= 16141 1
= 16141 59
subst 16969 6 4764 14283 16770
subst 16968 16833 16826 16883 16970
refl 16965
law 16972
subst 16967 15425 16826 16971 16973
= 16792 16779
= 16791 1
= 16791 1418
subst 16977 6 4764 14283 16809
subst 16976 16834 16818 16868 16978
refl 16776
law 16980
subst 16975 16716 16818 16979 16981
subst 16793 16965 16906 16974 16982
subst 16793 16906 16820 16964 16983
subst 16793 16820 16794 16905 16984
subst 16793 16794 16777 16817 16985
mp 16778 16790 16986
mp 16750 16775 16987
mp 7241 2073 16988
intro 16989
gen 16990
mp 121 2073 16991
intro 16992
dne 16993
intro 16994
intro 16995
gen 16996
gen 16997
gen 16998
mp 232 16749 16999
intro 17000
+ 5 198
= 17002 0
= 198 0
imp 17003 17004
imp 222 17005
all 17006
= 3795 0
imp 17008 1706
ind 222
mp 17009 17010 3690
= 9 0
nz 8
law 17013
s 18
= 17015 1
+ 17 6
= 1 17017
addS 5 1
law 17019
refl 17002
law 17021
subst 17018 17002 9 17020 17022
subst 17016 17002 0 2073 17023
mp 17012 17014 17024
intro 17025
dne 17026
intro 17027
intro 17028
gen 17029
mp 17007 17011 17030
gen 17031
mp 224 17001 17032
intro 17033
spec 7570 1 7571
spec 3619 5 17035
spec 8655 1 8656
mp 113 17037 2073
mp 192 17038 2073
mp 191 17036 17039
mp 209 17040 2073
mp 9761 9762 17041
intro 17042
dne 17043
intro 17044
intro 17045
gen 17046
gen 17047
mp 220 17034 17048
intro 17049
mp 197 15740 2073
spec 1447 1 2073
+ 638 5
= 17053 1
= 1 138
refl 140
law 17056
subst 17055 140 17 2073 17057
subst 1510 17 140 17058 7252
= 17053 133
+ 51 6764
+ 117 198
+ 132 6
= 1 17063
= 17063 1
+ 132 4764
= 17066 1
+ 51 6813
= 17068 309
refl 6793
law 17070
subst 17069 118 6764 16901 17071
+ 132 309
+ 51 133
= 17073 17074
spec 12195 51 12196
spec 17075 1 17076
subst 17067 6793 17061 17072 17077
= 17063 133
refl 17062
law 17080
subst 17079 198 309 3818 17081
subst 17065 6792 17061 17078 17082
subst 17064 17062 17061 17083 17081
+ 4740 1
+ 4742 5
= 17086 1
+ 4742 1
= 17088 17074
spec 13714 117 13715
spec 17089 1 17090
subst 17087 6793 17061 17072 17091
= 17053 13
refl 742
law 17094
subst 17093 376 4740 4799 17095
subst 17054 17085 17061 17092 17096
subst 17054 17061 17062 17084 17097
subst 17060 198 5 14979 17098
subst 17054 140 17 17059 17099
mp 3610 17052 17100
intro 17101
mp 1449 2073 17102
intro 17103
gen 17104
mp 201 17051 17105
intro 17106
dne 17107
mp 3613 2073 17108
intro 17109
= 117 118
subst 17111 0 1 3904 6512
subst 7853 25 5 2073 17112
mp 37 2073 17113
intro 17114
dne 17115
mp 3613 2073 17116
intro 17117
mp 197 17110 17118
intro 17119
dne 17120
mp 3613 2073 17121
intro 17122
gen 17123
mp 112 2073 17124
intro 17125
dne 17126
intro 17127
intro 17128
gen 17129
gen 17130
mp 216 17050 17131
intro 17132
imp 191 89
= 8 173
imp 17135 89
all 17136
imp 17137 89
imp 17134 17138
all 17139
imp 211 17140
all 17141
imp 102 89
imp 17143 16071
all 17144
ind 211
mp 102 2073 2518
intro 17147
dne 17148
intro 17149
gen 17150
mp 17145 17146 17151
= 25 376
imp 17153 89
all 17154
imp 17155 89
spec 180 1 2073
spec 179 17 17157
spec 16711 1 2073
= 639 6
imp 17160 89
all 17161
imp 17162 89
imp 712 17163
spec 180 17 2073
spec 17164 1 17165
mp 126 17166 2073
subst 7567 198 5 14979 17167
mp 3613 2073 17168
intro 17169
mp 365 17159 17170
mp 357 17158 17171
subst 16128 198 5 14979 17172
mp 17156 2073 17173
intro 17174
gen 17175
mp 201 17051 17176
intro 17177
dne 17178
mp 17138 2073 17179
intro 17180
spec 102 6 2073
subst 16055 0 1 3904 17182
mp 17138 2073 17183
intro 17184
mp 197 17181 17185
intro 17186
dne 17187
intro 17188
gen 17189
intro 17190
gen 17191
mp 17142 17152 17192
mp 212 17133 17193
intro 17194
imp 17004 89
= 6 198
imp 17197 89
all 17198
imp 17199 89
imp 17196 17200
imp 203 17201
all 17202
= 0 198
imp 17204 89
all 17205
imp 17206 89
imp 1715 17207
ind 203
dne 2600
intro 17210
mp 17208 17209 17211
= 198 198
spec 17198 1 2073
refl 198
law 17215
mp 17213 17214 17216
intro 17217
intro 17218
intro 17219
gen 17220
mp 17203 17212 17221
mp 204 17195 17222
intro 17223
mp 191 17036 2073
spec 115 1 2073
spec 114 5 17226
subst 1742 5 1 2073 2516
mp 2660 17227 17228
mp 209 17225 17229
mp 9761 9762 17230
intro 17231
intro 17232
gen 17233
gen 17234
mp 195 17224 17235
intro 17236
nz 1
law 17238
= 17002 3797
+ 1 6
= 17241 3795
= 6 0
imp 17242 17243
+ 1 173
= 17245 13
= 173 5
imp 17246 17247
all 17248
spec 46 198 2073
spec 17249 0 17250
spec 17244 5 17251
= 17017 1
= 1 6506
refl 3797
law 17255
subst 17254 3797 5 14273 17256
subst 14252 5 3797 17257 2073
+ 17 4764
= 17259 1
+ 17 309
= 17261 14261
spec 12039 51 12040
spec 17262 1 17263
subst 17260 13206 14249 14259 17264
= 17017 25
subst 17266 198 309 3818 17022
subst 17253 13205 14249 17265 17267
subst 17253 14249 7 14288 17268
subst 17253 7 3797 17258 17269
mp 17240 17252 17270
mp 17004 17239 17271
mp 89 2073 17272
intro 17273
gen 17274
mp 184 2073 17275
intro 17276
dne 17277
intro 17278
gen 17279
mp 187 17237 17280
intro 17281
spec 16405 1 2073
+ 376 5
= 17284 198
= 1 140
refl 25
law 17287
subst 17286 25 5 2073 17288
subst 1742 5 25 17289 2516
= 17284 1
+ 51 42
s 25
s 140
= 1 17294
= 17294 1
+ 42 51
+ 5 117
+ 17298 51
= 17299 1
+ 1 6736
spec 13207 17 13209
+ 1 6763
+ 5 4775
= 17304 8
refl 17303
law 17306
subst 17305 6763 6736 6767 17307
+ 17298 1
= 17309 12037
spec 22 17 11748
spec 17310 51 17311
subst 17300 17303 17301 17308 17312
subst 17300 17301 17292 17302 17313
s 42
= 1 17299
+ 42 0
s 17317
+ 17298 0
s 17319
= 17320 198
add0 42
law 17322
refl 17318
law 17324
subst 17321 17317 42 17323 17325
addS 42 0
law 17327
subst 17300 17318 17315 17326 17328
refl 17297
law 17330
subst 17316 17297 17315 17329 17331
= 17294 198
spec 6765 1 6766
refl 17293
law 17335
subst 17333 25 42 17334 17336
subst 17296 17315 17297 17332 17337
subst 17296 17297 17292 17314 17338
subst 17295 17293 17292 17339 17336
+ 4740 5
= 17341 1
+ 51 140
= 17343 309
refl 14261
law 17345
subst 17344 25 42 17334 17346
= 17085 6793
spec 13714 17 13715
spec 17348 1 17349
subst 17342 14261 17292 17347 17350
= 17284 13
refl 174
law 17353
subst 17352 173 6736 6781 17354
subst 17291 14260 17292 17351 17355
subst 17291 17292 17293 17340 17356
subst 17285 25 5 17290 17357
mp 175 17283 17358
intro 17359
mp 16407 2073 17360
intro 17361
gen 17362
mp 112 2073 17363
intro 17364
dne 17365
intro 17366
gen 17367
gen 17368
mp 181 17282 17369
intro 17370
spec 135 1 2073
+ 118 5
= 17373 18
= 6814 118
= 6813 117
imp 17375 17376
= 9205 8
= 9204 5
imp 17378 17379
all 17380
spec 40 118 2073
spec 17381 17 17382
spec 17377 5 17383
+ 6813 17
= 17385 1
+ 1 17298
+ 138 5
= 1 17388
= 17388 1
+ 6731 5
= 17391 1
+ 5 6764
spec 32 117 12055
+ 17 6813
= 17395 25
refl 12037
law 17397
subst 17396 118 6764 16901 17398
+ 6731 1
+ 17 133
= 17400 17401
spec 11706 117 11707
spec 17402 1 17403
subst 17392 12037 17393 17399 17404
subst 17392 17393 17387 17394 17405
= 17388 13
spec 4777 5 4778
refl 164
law 17409
subst 17407 140 17298 17408 17410
subst 17390 17309 17387 17406 17411
subst 17389 164 17387 17412 17410
+ 6764 5
+ 16823 17
= 17415 1
+ 1 140
+ 5 138
= 17418 8
refl 17417
law 17420
subst 17419 140 17298 17408 17421
+ 16823 1
= 17423 6796
spec 22 117 11748
spec 17424 5 17425
subst 17416 17417 17387 17422 17426
= 17385 42
refl 17373
law 17429
subst 17428 118 6764 16901 17430
subst 17386 17414 17387 17427 17431
subst 17386 17387 164 17413 17432
subst 17386 164 18 2073 17433
mp 17374 17384 17434
mp 119 17372 17435
intro 17436
mp 137 2073 17437
intro 17438
gen 17439
mp 167 2073 17440
intro 17441
dne 17442
intro 17443
gen 17444
gen 17445
gen 17446
mp 172 17371 17447
intro 17448
= 4681 151
imp 17450 89
all 17451
imp 17452 89
= 4693 1128
imp 17454 89
all 17455
imp 17456 89
+ 4588 1418
+ 1128 17458
= 17459 151
spec 17455 17458 2073
+ 4593 64
+ 4540 17462
= 17463 1048
= 1 11595
refl 552
law 17466
subst 17465 552 132 2073 17467
subst 1570 132 552 17468 10548
* 11595 5
+ 4593 17470
+ 4540 17471
* 11595 1
= 17472 17473
= 1 6813
refl 118
law 17476
subst 17475 118 17 2073 17477
subst 1510 17 118 17478 7252
= 17472 1
+ 4588 874
+ 5836 17481
+ 64 17482
* 552 118
* 11595 6813
= 1 17485
= 17485 1
+ 5 272
* 17488 6764
+ 17 589
* 17490 16823
= 17491 1
+ 64 4588
+ 5836 874
+ 17493 17494
+ 4229 4593
+ 927 8100
+ 17496 17497
= 17498 1
+ 4588 17494
+ 64 17500
+ 4593 17497
+ 4229 17502
= 17503 12433
+ 4593 11676
+ 927 4594
= 17505 17506
spec 14686 5836 14687
spec 17507 874 17508
refl 17501
law 17510
subst 17504 17500 17482 17509 17511
+ 17496 1
= 17513 16923
spec 12543 4588 12544
spec 17514 17494 17515
subst 17499 17501 17483 17512 17516
* 5 6764
* 272 6764
+ 17518 17519
* 17 16823
* 589 16823
+ 17521 17522
= 17523 1
+ 17493 17519
+ 17496 17522
= 17526 17513
= 17522 1
+ 1273 1128
+ 2386 4540
= 17530 1
+ 5836 1128
+ 927 4540
= 17533 11676
spec 12264 117 12265
refl 17532
law 17536
subst 17534 1128 874 17535 17537
+ 1 4540
= 17530 17539
refl 17529
law 17541
subst 17540 1273 5836 12266 17542
subst 17531 17532 17494 17538 17543
* 589 8
+ 2386 1623
= 17545 17546
* 596 8
+ 4258 2155
= 17548 17549
all 17550
spec 74 272 2073
spec 17551 1 17552
spec 17547 117 17553
subst 17528 17529 17494 17544 17554
refl 17525
law 17556
subst 17527 17519 17494 17555 17557
+ 1 17522
= 17523 17559
= 17521 1
+ 59 4588
+ 69 4593
= 17563 4595
refl 17562
law 17565
subst 17564 59 64 13759 17566
spec 11816 1 11817
spec 72 117 17568
subst 17561 17562 17493 17567 17569
refl 17520
law 17571
subst 17560 17518 17493 17570 17572
subst 17524 17525 17495 17558 17573
* 17490 1
+ 70 1623
= 17575 17576
* 140 1
+ 331 59
= 17578 17579
all 17580
spec 80 5 2073
spec 17581 272 17582
spec 17577 6764 17583
subst 17492 17520 17495 17574 17584
subst 17492 17495 17483 17517 17585
* 17488 118
* 17490 6813
= 17588 17575
refl 17587
law 17590
subst 17589 118 6764 16901 17591
* 1 6813
= 17485 17593
spec 11908 5 11909
refl 17484
law 17596
subst 17594 552 17488 17595 17597
subst 17487 17587 17489 17592 17598
subst 17487 17489 17483 17586 17599
subst 17486 17484 17483 17600 17597
+ 5836 4588
+ 64 17602
+ 874 17603
+ 927 4593
+ 4229 17605
+ 8100 17606
= 17607 1
+ 874 17602
+ 64 17609
+ 8100 17605
+ 4229 17611
= 17612 12433
= 17611 1
+ 874 4588
+ 5836 17615
+ 8100 4593
+ 927 17617
= 17618 11676
+ 8100 1
+ 1 8100
= 17620 17621
spec 15 874 2073
spec 17622 4588 17623
refl 17616
law 17625
subst 17619 17615 17481 17624 17626
+ 8100 11676
+ 927 17620
= 17628 17629
+ 8127 8
+ 8127 1
+ 5 17632
= 17631 17633
all 17634
spec 34 874 2073
spec 17635 5836 17636
spec 17630 4588 17637
subst 17614 17616 17482 17627 17638
refl 17610
law 17640
subst 17613 17609 17482 17639 17641
+ 8100 12433
+ 4229 17620
= 17643 17644
spec 17635 64 17636
spec 17645 17602 17646
subst 17608 17610 17483 17642 17647
* 552 1
+ 4588 17649
+ 874 17650
+ 8100 17471
= 17652 17620
= 17471 1
+ 64 5836
+ 4588 17655
+ 4229 927
+ 4593 17657
= 17658 1
+ 4588 5836
+ 64 17660
+ 4593 927
+ 4229 17662
= 17663 12433
spec 4596 5836 4597
refl 17661
law 17666
subst 17664 17660 17602 17665 17667
spec 16924 5836 16925
subst 17659 17661 17603 17668 17669
= 17471 4594
= 17470 1
* 17488 1
* 17490 5
= 17674 1
+ 59 1273
+ 69 2386
= 17677 1
+ 64 1273
+ 4229 2386
= 17680 12433
refl 17679
law 17682
subst 17681 1273 5836 12266 17683
= 17677 12270
refl 17676
law 17686
subst 17685 59 64 13759 17687
subst 17678 17679 17655 17684 17688
spec 17577 1 17583
subst 17675 17676 17655 17689 17690
= 17470 64
refl 17649
law 17693
subst 17692 552 17488 17595 17694
subst 17672 17673 17655 17691 17695
refl 17650
law 17697
subst 17671 17649 17655 17696 17698
subst 17654 17656 17603 17670 17699
refl 17651
law 17701
subst 17653 17650 17603 17700 17702
+ 1 17471
= 17472 17704
+ 1128 17650
refl 17706
law 17707
subst 17705 1128 874 17535 17708
subst 17480 17651 17604 17703 17709
subst 17480 17604 17483 17648 17710
subst 17480 17483 17484 17601 17711
subst 17474 118 17 17479 17712
subst 17464 552 132 17469 17713
mp 17460 17461 17714
intro 17715
mp 17457 2073 17716
intro 17717
gen 17718
mp 121 2073 17719
intro 17720
dne 17721
mp 17453 2073 17722
intro 17723
gen 17724
mp 136 2073 17725
intro 17726
dne 17727
intro 17728
intro 17729
gen 17730
gen 17731
gen 17732
gen 17733
mp 163 17449 17734
intro 17735
+ 6728 1
= 17737 138
imp 17738 89
all 17739
imp 17740 89
+ 1131 1
= 17742 6728
imp 17743 89
all 17744
imp 17745 89
+ 6728 8
= 17747 138
spec 17744 8 2073
+ 1131 18
= 17750 6764
+ 11595 1
= 17750 17752
= 17750 1
+ 5 6788
+ 1 17755
+ 552 118
+ 11595 6813
= 1 17758
= 17758 1
+ 17488 6764
+ 17490 16823
= 17762 1
+ 1 6788
+ 5 17764
spec 32 6788 12055
+ 272 6764
+ 5 17767
+ 589 16823
+ 17 17769
= 17770 25
= 17769 1
+ 1 6728
+ 5 1131
= 17774 8
spec 11908 117 11909
refl 17773
law 17777
subst 17775 6728 6788 17776 17778
+ 596 8
+ 5 2109
= 17780 17781
all 17782
spec 34 272 2073
spec 17783 1 17784
spec 6755 117 17785
subst 17772 17773 17764 17779 17786
refl 17768
law 17788
subst 17771 17767 17764 17787 17789
+ 17490 1
+ 17 1577
= 17791 17792
spec 11706 272 11707
spec 17793 6764 17794
subst 17763 17768 17765 17790 17795
subst 17763 17765 17756 17766 17796
+ 17488 118
+ 17490 6813
= 17799 17791
refl 17798
law 17801
subst 17800 118 6764 16901 17802
+ 1 6813
= 17758 17804
refl 17757
law 17806
subst 17805 552 17488 17595 17807
subst 17760 17798 17761 17803 17808
subst 17760 17761 17756 17797 17809
subst 17759 17757 17756 17810 17807
+ 6788 13
+ 132 589
+ 17813 11757
= 17814 1
+ 1 17488
+ 117 17816
+ 5 17490
+ 132 17818
= 17819 1
+ 117 17488
+ 1 17821
+ 132 17490
+ 5 17823
= 17824 8
+ 132 25
= 17826 17401
spec 12195 5 12196
spec 17827 272 17828
refl 17822
law 17830
subst 17825 17821 17755 17829 17831
spec 6797 17488 12203
subst 17820 17822 17756 17832 17833
+ 272 13
+ 117 17835
+ 589 11757
+ 132 17837
= 17838 133
= 17837 1
+ 1 552
+ 5 11595
= 17842 8
refl 17841
law 17844
subst 17843 552 17488 17595 17845
spec 6755 5 17785
subst 17840 17841 17816 17846 17847
refl 17836
law 17849
subst 17839 17835 17816 17848 17850
+ 17813 1
+ 132 1577
= 17852 17853
+ 552 1
= 17855 12192
all 17856
spec 23 117 2073
spec 17857 272 17858
spec 17854 13 17859
subst 17815 17836 17817 17851 17860
subst 17815 17817 17756 17834 17861
+ 6788 8
+ 17813 18
= 17864 17852
refl 17863
law 17866
subst 17865 8 13 11997 17867
+ 1 18
= 17750 17869
refl 17747
law 17871
subst 17870 6728 6788 17776 17872
subst 17754 17863 17812 17868 17873
subst 17754 17812 17756 17862 17874
subst 17754 17756 17757 17811 17875
subst 17753 118 17 17479 17876
subst 17751 552 132 17469 17877
mp 17748 17749 17878
intro 17879
mp 17746 2073 17880
intro 17881
gen 17882
mp 121 2073 17883
intro 17884
dne 17885
mp 17741 2073 17886
intro 17887
gen 17888
mp 136 2073 17889
intro 17890
dne 17891
intro 17892
intro 17893
gen 17894
gen 17895
gen 17896
gen 17897
mp 150 17736 17898
intro 17899
= 6795 17
spec 3294 8 2073
+ 272 18
= 17903 1
= 17903 13
= 1 9204
subst 17906 6813 117 2073 9330
subst 1824 117 6813 17907 4294
+ 1 16823
+ 9204 5
= 1 17910
= 17910 1
+ 9517 5
= 17913 1
+ 5 4776
spec 32 132 12055
+ 17 552
= 17917 25
spec 6744 1 6745
refl 6796
law 17920
subst 17918 133 4776 17919 17921
+ 9517 1
+ 17 1334
= 17923 17924
spec 11706 132 11707
spec 17925 1 17926
subst 17914 6796 17915 17922 17927
subst 17914 17915 17909 17916 17928
= 17910 13
spec 6744 5 6745
refl 6814
law 17932
subst 17930 6813 16823 17931 17933
subst 17912 17423 17909 17929 17934
subst 17911 6814 17909 17935 17933
+ 132 13
+ 272 11757
= 17938 1
+ 5 9204
= 17940 8
refl 17804
law 17942
subst 17941 6813 16823 17931 17943
spec 6756 1 6757
spec 12194 5 17945
subst 17939 17804 17909 17944 17946
= 17903 1334
refl 6795
law 17949
subst 17948 8 13 11997 17950
subst 17904 17937 17909 17947 17951
subst 17904 17909 6814 17936 17952
subst 17905 6813 117 17908 17953
subst 17904 118 17 17479 17954
mp 17901 17902 17955
intro 17956
mp 3296 2073 17957
intro 17958
gen 17959
mp 121 2073 17960
intro 17961
dne 17962
mp 1319 2073 17963
intro 17964
gen 17965
mp 121 2073 17966
intro 17967
dne 17968
intro 17969
intro 17970
gen 17971
gen 17972
gen 17973
mp 131 17900 17974
intro 17975
= 3797 1
spec 111 0 2073
= 6506 1
subst 17979 5 1 2073 14273
mp 17977 17978 17980
intro 17981
intro 17982
gen 17983
gen 17984
mp 116 17976 17985
intro 17986
= 3789 198
spec 105 51 2073
= 1 6
subst 17990 198 309 3818 17216
subst 3794 309 198 17991 3791
mp 17988 17989 17992
intro 17993
gen 17994
mp 108 17987 17995
intro 17996
spec 100 1 2073
spec 3 1 2073
mp 3 17998 17999
intro 18000
gen 18001
mp 103 17997 18002
intro 18003
= 3795 1
spec 95 0 2073
mp 18005 18006 3801
intro 18007
gen 18008
mp 98 18004 18009
intro 18010
spec 90 1 2073
mp 56 18012 3710
intro 18013
gen 18014
mp 93 18011 18015
intro 18016
* 69 198
* 17 226
= 18018 18019
imp 84 18020
all 18021
* 59 0
* 1 0
* 5 18024
= 18023 18025
ind 84
* 69 0
= 18028 1
* 5 0
* 17 0
= 18031 70
= 1 18030
mul0 1
law 18034
refl 18024
law 18036
subst 18033 18024 0 18035 18037
refl 18030
law 18039
subst 18032 0 18024 18038 18040
= 1 18031
mul0 5
law 18043
subst 18042 18030 0 18044 18040
subst 2373 18030 18025 18041 18045
mul0 59
law 18047
subst 18029 0 18025 18046 18048
mp 18026 18027 18049
* 426 6
= 18051 1
+ 82 69
* 426 5
+ 18054 426
= 18055 1
+ 83 69
+ 14901 426
= 18058 1
+ 59 5
* 17 18060
+ 69 17
* 117 18062
= 18063 331
= 1 16797
mulS 5 1
law 18066
refl 226
law 18068
subst 18065 226 18060 18067 18069
refl 18061
law 18071
subst 18064 18060 226 18070 18072
= 1 18063
+ 69 1
* 117 18075
+ 14901 331
= 18076 18077
spec 12609 59 12610
spec 18078 5 18079
subst 18074 18061 18057 18080 18072
subst 18059 18061 18019 18073 18081
= 18055 14055
refl 18053
law 18084
subst 18083 82 83 2073 18085
subst 18056 18057 18019 18082 18086
mulS 69 1
law 18088
subst 18052 18053 18019 18087 18089
intro 18090
gen 18091
mp 18022 18050 18092
gen 18093
gen 18094
mp 87 18017 18095
intro 18096
+ 117 17
* 18098 5
= 18099 1
* 1 18
* 5 18098
= 18102 1
+ 1369 64
+ 4588 4229
= 18105 1
+ 70 64
+ 153 4229
+ 153 1
= 18108 18109
spec 66 1 2073
spec 65 5 18111
refl 18107
law 18113
subst 18110 64 59 18112 18114
= 18105 16877
spec 65 17 18111
refl 18104
law 18118
subst 18116 1369 70 18117 18119
subst 18106 18107 77 18115 18120
* 5 118
+ 4588 59
= 18122 18123
spec 73 17 11852
spec 18124 5 18125
subst 18103 18104 77 18121 18126
* 18098 1
* 1 18098
= 18128 18129
spec 66 18 2073
spec 18130 1 18131
subst 18100 18101 77 18127 18132
gen 18133
gen 18134
gen 18135
mp 81 18097 18136
intro 18137
* 17 17002
+ 69 225
= 18139 18140
imp 72 18141
all 18142
* 5 3795
+ 59 18030
= 18144 18145
ind 72
* 17 3797
= 18148 1
= 69 1
+ 59 0
+ 69 0
= 18152 18075
refl 18151
law 18154
subst 18153 0 18030 18045 18155
= 1 18152
add0 59
law 18158
subst 18157 18151 59 18159 18155
subst 18150 18151 18145 18156 18160
= 18148 70
refl 18144
law 18163
subst 18162 3795 1 3801 18164
subst 18149 59 18145 18161 18165
mp 18146 18147 18166
* 117 17017
= 18168 1
* 17 9
* 117 17015
= 18171 1
+ 68 17
* 117 18
+ 18174 117
= 18175 1
+ 71 17
+ 426 153
+ 18178 117
= 18179 1
+ 70 17
+ 69 18181
+ 153 117
+ 426 18183
+ 426 1
= 18184 18185
mulS 17 1
law 18187
subst 16717 225 18181 18188 16719
refl 18182
law 18190
subst 18186 18181 225 18189 18191
+ 18178 1
+ 426 18109
= 18193 18194
+ 2091 5
+ 18196 1
+ 2091 8
= 18197 18198
all 18199
spec 23 69 2073
spec 18200 70 18201
spec 18195 17 18202
subst 18180 18182 18140 18192 18203
= 18175 6764
refl 18173
law 18206
subst 18205 68 71 2073 18207
subst 18176 18177 18140 18204 18208
mulS 17 8
law 18210
subst 18172 18173 18140 18209 18211
= 18168 331
refl 18139
law 18214
subst 18213 17002 9 17020 18215
subst 18169 18170 18140 18212 18216
intro 18217
gen 18218
mp 18143 18167 18219
gen 18220
gen 18221
mp 75 18138 18222
intro 18223
= 226 15762
imp 65 18225
all 18226
= 18024 48
ind 65
= 18030 1
* 0 5
= 1 18231
spec 49 1 2073
refl 48
law 18234
subst 18232 48 0 18233 18235
subst 18230 0 48 18236 18035
mp 18228 18229 18237
= 16797 1
= 18062 1
+ 64 5
* 6 17
= 1 18242
spec 62 1 2073
spec 61 5 18244
refl 15762
law 18246
subst 18243 15762 18241 18245 18247
= 18062 42
refl 18060
law 18250
subst 18249 59 64 2073 18251
subst 18240 18241 15762 18248 18252
subst 18239 18060 15762 18253 18067
intro 18254
gen 18255
mp 18227 18238 18256
gen 18257
mp 67 18224 18258
intro 18259
* 6 198
+ 226 198
= 18261 18262
imp 61 18263
all 18264
+ 18024 0
= 15881 18266
ind 61
= 15885 1
+ 18030 0
= 1 18270
add0 18024
law 18272
refl 18266
law 18274
subst 18271 18266 18024 18273 18275
subst 2373 18024 18266 18276 18038
subst 18269 0 18266 18277 15889
mp 18267 18268 18278
* 173 6
= 18280 1
+ 14500 173
= 18282 1
+ 60 6
+ 69 5
+ 18285 173
= 18286 1
+ 60 5
s 18288
+ 18285 17
s 18290
= 18291 1
+ 18060 1
s 18293
+ 18062 5
s 18295
= 18296 1
+ 18060 198
+ 18062 6
= 18299 17241
refl 18298
law 18301
subst 18300 18060 226 18070 18302
= 1 18299
addS 18060 1
law 18305
subst 18304 18298 18294 18306 18302
subst 18297 18298 18262 18303 18307
= 18291 198
+ 18285 1
+ 18075 5
= 18310 18311
+ 522 1
+ 18185 5
= 18313 18314
all 18315
spec 29 59 2073
spec 18316 1 18317
spec 18312 5 18318
refl 18289
law 18320
subst 18309 18288 18293 18319 18321
subst 18292 18294 18262 18308 18322
addS 60 5
law 18324
subst 18287 18289 18262 18323 18325
= 18282 17245
subst 18327 58 60 2073 16009
subst 18283 18284 18262 18326 18328
mulS 6 1
law 18330
subst 18281 16007 18262 18329 18331
intro 18332
gen 18333
mp 18265 18279 18334
gen 18335
mp 63 18260 18336
intro 18337
* 51 198
= 18339 198
imp 56 18340
all 18341
* 51 0
= 18343 0
ind 56
mul0 51
law 18346
mp 18344 18345 18347
* 51 6
= 18349 1
+ 55 51
+ 238 51
= 18352 1
+ 55 0
s 18354
+ 238 0
s 18356
= 18357 1
subst 3811 55 1 2073 3813
= 18357 198
add0 55
law 18361
refl 18355
law 18363
subst 18360 18354 55 18362 18364
subst 18358 3779 198 18359 18365
addS 55 0
law 18367
subst 18353 18355 198 18366 18368
mulS 51 1
law 18370
subst 18350 18351 198 18369 18371
intro 18372
gen 18373
mp 18342 18348 18374
mp 57 18338 18375
intro 18376
= 11799 1
+ 18024 1
+ 18030 5
= 18380 1
= 18380 13
refl 18379
law 18383
subst 18382 18024 0 18035 18384
subst 18381 2 1 17999 18385
mulS 1 0
law 18387
subst 18378 18379 1 18386 18388
gen 18389
mp 54 18377 18390
intro 18391
* 0 198
= 18393 0
imp 49 18394
all 18395
* 0 0
= 18397 0
ind 49
mul0 0
law 18400
mp 18398 18399 18401
* 0 6
= 18403 1
+ 48 0
+ 18231 0
= 18406 1
add0 48
law 18408
subst 18407 48 0 2073 18409
mulS 0 1
law 18411
subst 18404 18405 0 18410 18412
intro 18413
gen 18414
mp 18396 18402 18415
mp 50 18392 18416
intro 18417
= 118 25
imp 18419 7241
= 133 8
imp 18421 16730
all 18422
spec 40 17 2073
spec 18423 5 18424
spec 18420 1 18425
= 140 1
= 17298 1
spec 14 5 3790
subst 18428 13 8 18429 2073
subst 18427 42 8 18430 17334
mp 36 18426 18431
intro 18432
gen 18433
gen 18434
gen 18435
mp 47 18418 18436
intro 18437
+ 17 198
= 18439 17002
imp 18440 37
imp 38 18441
all 18442
= 3797 3795
imp 18444 109
ind 38
subst 17979 3795 1 3801 2073
subst 2656 3797 1 18447 17257
intro 18448
mp 18445 18446 18449
= 17293 9
inj 25 8
law 18452
+ 117 6
= 18454 1
subst 18455 17002 9 17020 2073
= 1 18454
addS 17 1
law 18458
refl 18439
law 18460
subst 18457 18439 17293 18459 18461
subst 17296 18439 9 18456 18462
mp 18451 18453 18463
mp 36 2073 18464
intro 18465
intro 18466
gen 18467
mp 18443 18450 18468
gen 18469
gen 18470
mp 41 18438 18471
intro 18472
+ 117 18
= 18474 1
+ 18098 5
= 18476 1
+ 11757 1
+ 17 117
+ 18479 1
= 18480 12460
spec 11706 17 11707
spec 18481 1 18482
= 18476 13
spec 6765 5 6766
refl 19
law 18486
subst 18484 18 11757 18485 18487
subst 18477 18478 31 18483 18488
= 1 18476
+ 18098 1
= 18491 12459
spec 6816 5 6817
spec 18492 1 18493
subst 18490 19 20 18494 18487
subst 18475 19 31 18489 18495
gen 18496
gen 18497
gen 18498
mp 35 18473 18499
intro 18500
+ 17 13
+ 140 17
= 1 18503
spec 6816 1 6817
spec 11705 5 18505
refl 26
law 18507
subst 18504 26 18502 18506 18508
= 18474 118
refl 20
law 18511
subst 18510 8 13 11997 18512
subst 18475 18502 26 18509 18513
subst 18477 20 26 18514 18494
gen 18515
gen 18516
gen 18517
mp 30 18501 18518
intro 18519
+ 18 198
+ 17 17002
= 18521 18522
imp 21 18523
all 18524
+ 8 0
+ 5 3795
= 18526 18527
ind 21
+ 18 0
= 18530 1
= 18 25
= 1 3797
refl 3795
law 18534
subst 18533 3795 1 3801 18535
refl 8
law 18537
subst 18532 1 3795 18536 18538
add0 8
law 18540
subst 18531 8 18527 18539 18541
mp 18528 18529 18542
+ 18098 6
= 18544 1
s 19
s 18476
= 18547 1
s 20
s 18474
= 18550 1
+ 17 9
+ 117 17015
= 18553 118
refl 18552
law 18555
subst 18554 9 17002 17023 18556
= 1 18553
addS 17 8
law 18559
subst 18558 18552 18549 18560 18556
subst 18551 18552 18522 18557 18561
= 18547 198
refl 18546
law 18564
subst 18563 19 20 2073 18565
subst 18548 18549 18522 18562 18566
addS 18 1
law 18568
subst 18545 18546 18522 18567 18569
intro 18570
gen 18571
mp 18525 18543 18572
gen 18573
gen 18574
mp 24 18520 18575
intro 18576
= 17002 14244
imp 14 18578
all 18579
= 3795 2
ind 14
+ 0 5
= 1 18583
refl 2
law 18585
subst 18584 2 1 17999 18586
subst 17977 1 2 18587 3801
mp 18581 18582 18588
s 13
= 1 14247
spec 11 1 2073
spec 10 5 18592
subst 18591 14244 18590 18593 14294
= 17015 198
refl 9
law 18596
subst 18595 8 13 2073 18597
subst 17016 18590 14244 18594 18598
subst 17253 9 14244 18599 17020
intro 18600
gen 18601
mp 18580 18589 18602
gen 18603
mp 16 18577 18604
intro 18605
+ 6 198
s 17002
= 18607 18608
imp 10 18609
all 18610
+ 198 0
= 18612 3796
ind 10
+ 6 0
= 18615 1
subst 17197 1 3795 18536 17216
add0 198
law 18618
subst 18616 198 3796 18617 18619
mp 18613 18614 18620
+ 173 6
= 18622 1
s 7
s 14250
= 18625 1
s 9
s 17015
= 18628 198
refl 18627
law 18630
subst 18629 9 17002 17023 18631
= 18625 198
refl 18624
law 18634
subst 18633 7 9 2073 18635
subst 18626 18627 18608 18632 18636
addS 6 1
law 18638
subst 18623 18624 18608 18637 18639
intro 18640
gen 18641
mp 18611 18621 18642
gen 18643
mp 12 18606 18644
intro 18645
+ 0 198
= 18647 198
imp 3 18648
all 18649
+ 0 0
= 18651 0
ind 3
add0 0
law 18654
mp 18652 18653 18655
+ 0 6
= 18657 1
s 2
s 18583
= 18660 198
refl 18659
law 18662
subst 18661 2 1 2073 18663
addS 0 1
law 18665
subst 18658 18659 198 18664 18666
intro 18667
gen 18668
mp 18650 18656 18669
mp 4 18646 18670"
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
noncomputable def part11 := take Peanis.Theory.pa part10.rest 5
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
    (link Peanis.Theory.pa target part10.rest 5 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n1 = 0) → False) → (∀ n3 : Nat, (∀ n4 : Nat, ((((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n2) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n2)))) → False)) → False) → ((∀ n5 : Nat, ((((((∀ n6 : Nat, (((n2 + n6) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n0 = 0) → (n3 = 0)) → (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n3) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n6 * n5) = n0) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n2) → False)) → False) → (((n0 = 0) → False) → (((∀ n6 : Nat, (((n2 * n6) = n5) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n2) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n2)))) → False)) → False) → False) → (n3 = 0)) → False)) → False) → ((((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n2) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n2)))) → False)) → False) → ((∀ n5 : Nat, ((((((∀ n6 : Nat, (((n2 + n6) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → ((((((n0 * n1) = 0) → (n4 = 0)) → (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n4) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n4) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n6 * n5) = (n0 * n1)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n2) → False)) → False) → ((((n0 * n1) = 0) → False) → (((∀ n6 : Nat, (((n2 * n6) = n5) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n2) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n2)))) → False)) → False) → False) → (n4 = 0)) → False)) → False) → ((∀ n5 : Nat, (((n3 + n5) = n4) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n1 = 0) → False) → (∀ n3 : Nat, (∀ n4 : Nat, (((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n2)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n2)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n2))))) → (∃ n5 : Nat, (((∃ n6 : Nat, ((n2 + n6) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n0 = 0) → (n3 = 0)) ∧ ((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n3)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)))))))) ∧ ((n6 * n5) = n0))) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n2)) → (((n0 = 0) → False) → ((∃ n6 : Nat, ((n2 * n6) = n5)) → False)))))))) ∧ ((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n2)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n2)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n2))))) → False) → (n3 = 0))) → (((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n2)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n2)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n2))))) → (∃ n5 : Nat, (((∃ n6 : Nat, ((n2 + n6) = (Nat.succ 0))) → (n4 = 0)) ∧ ((((n0 * n1) = 0) → (n4 = 0)) ∧ ((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n4)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n4) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n6)))))))) ∧ ((n6 * n5) = (n0 * n1)))) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n2)) → ((((n0 * n1) = 0) → False) → ((∃ n6 : Nat, ((n2 * n6) = n5)) → False)))))))) ∧ ((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n2)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n2)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n2))))) → False) → (n4 = 0))) → (∃ n5 : Nat, ((n3 + n5) = n4)))))))))) :=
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
