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
v n8
= 26 0
v n7
= 28 0
imp 27 29
+ 1 3
v n9
= 31 32
imp 33 7
all 34
imp 35 7
s 5
+ 37 3
v n10
= 38 39
imp 40 7
all 41
imp 42 7
* 32 26
+ 44 3
= 45 39
imp 46 7
imp 43 47
imp 48 7
imp 49 7
all 50
imp 51 7
imp 36 52
imp 53 7
imp 30 54
imp 55 7
v n6
= 57 0
imp 27 58
* 32 28
+ 60 3
= 61 39
imp 62 7
imp 43 63
imp 64 7
imp 65 7
all 66
imp 67 7
imp 36 68
imp 69 7
imp 59 70
imp 71 7
= 4 32
imp 73 7
all 74
imp 75 7
= 11 39
imp 77 7
all 78
imp 79 7
= 3 32
imp 18 81
imp 80 82
all 83
imp 84 7
imp 76 85
imp 86 7
+ 39 3
= 88 1
imp 89 7
all 90
imp 91 7
imp 92 58
imp 29 58
* 1 5
s 95
= 4 96
imp 97 7
all 98
imp 99 7
* 3 96
+ 101 1
= 12 102
imp 103 7
all 104
imp 105 7
imp 106 7
imp 100 107
imp 108 7
s 12
+ 110 3
v n12
= 111 112
imp 113 7
all 114
imp 115 7
v n3
* 110 117
s 118
= 38 119
imp 120 7
all 121
imp 122 7
v n4
* 3 119
+ 125 5
= 124 126
imp 127 7
all 128
imp 129 7
imp 130 7
imp 123 131
imp 132 7
v n15
* 5 134
s 135
+ 136 3
s 110
* 138 117
s 139
= 137 140
imp 141 7
all 142
imp 143 7
* 3 140
+ 145 135
= 124 146
imp 147 7
all 148
imp 149 7
imp 150 7
imp 144 151
imp 152 7
imp 133 153
imp 116 154
all 155
all 156
s 117
+ 158 3
s 39
* 160 5
s 161
= 159 162
imp 163 7
all 164
imp 165 7
* 3 162
+ 167 117
= 12 168
imp 169 7
all 170
imp 171 7
imp 172 7
imp 166 173
imp 174 7
imp 175 7
imp 157 176
imp 177 7
imp 178 7
imp 109 179
imp 180 7
imp 181 7
all 182
imp 183 7
imp 184 7
all 185
imp 186 7
* 3 5
= 188 26
imp 189 7
imp 187 190
imp 191 7
imp 192 7
all 193
imp 194 7
= 4 39
imp 196 7
all 197
imp 198 7
imp 29 7
* 39 3
= 201 5
imp 202 7
all 203
imp 204 7
imp 205 7
imp 200 206
imp 199 207
imp 208 7
imp 195 209
imp 210 7
imp 211 7
imp 94 212
imp 213 7
imp 214 7
imp 93 215
imp 216 7
imp 217 7
all 218
imp 219 7
imp 87 220
imp 87 7
v n5
= 223 0
imp 222 224
imp 225 7
imp 221 226
imp 227 7
= 111 39
imp 229 7
all 230
imp 231 7
v n13
* 5 233
s 234
+ 235 3
= 236 140
imp 237 7
all 238
imp 239 7
+ 145 234
= 124 241
imp 242 7
all 243
imp 244 7
imp 245 7
imp 240 246
imp 247 7
imp 133 248
imp 232 249
all 250
all 251
s 28
+ 253 3
s 26
* 255 5
s 256
= 254 257
imp 258 7
all 259
imp 260 7
* 3 257
+ 262 28
= 12 263
imp 264 7
all 265
imp 266 7
imp 267 7
imp 261 268
imp 269 7
imp 270 7
imp 252 271
imp 272 7
imp 273 7
imp 109 274
imp 275 7
imp 276 7
all 277
imp 278 7
imp 279 7
all 280
imp 281 7
= 124 0
= 117 0
imp 283 284
= 31 223
imp 286 7
all 287
imp 288 7
= 38 57
imp 290 7
all 291
imp 292 7
* 223 124
+ 294 3
= 295 26
imp 296 7
imp 293 297
imp 298 7
imp 299 7
all 300
imp 301 7
imp 289 302
imp 303 7
imp 285 304
imp 305 7
imp 92 284
= 39 0
imp 308 284
= 111 32
imp 310 7
all 311
imp 312 7
imp 313 154
all 314
all 315
* 253 5
s 317
= 159 318
imp 319 7
all 320
imp 321 7
* 3 318
+ 323 117
= 12 324
imp 325 7
all 326
imp 327 7
imp 328 7
imp 322 329
imp 330 7
imp 331 7
imp 316 332
imp 333 7
imp 334 7
imp 109 335
imp 336 7
imp 337 7
all 338
imp 339 7
imp 340 7
all 341
imp 342 7
v n11
= 188 344
imp 345 7
imp 343 346
imp 347 7
imp 348 7
all 349
imp 350 7
imp 308 7
imp 352 206
imp 199 353
imp 354 7
imp 351 355
imp 356 7
imp 357 7
imp 309 358
imp 359 7
imp 360 7
imp 307 361
imp 362 7
imp 363 7
all 364
imp 365 7
imp 87 366
= 12 0
imp 222 368
imp 369 7
imp 367 370
imp 371 7
= 111 28
imp 373 7
all 374
imp 375 7
imp 376 249
all 377
all 378
s 124
+ 380 3
s 223
* 382 5
s 383
= 381 384
imp 385 7
all 386
imp 387 7
* 3 384
+ 389 124
= 12 390
imp 391 7
all 392
imp 393 7
imp 394 7
imp 388 395
imp 396 7
imp 397 7
imp 379 398
imp 399 7
imp 400 7
imp 109 401
imp 402 7
imp 403 7
all 404
imp 405 7
imp 406 7
all 407
imp 408 7
= 5 0
= 3 0
imp 410 411
= 31 12
imp 413 7
all 414
imp 415 7
= 38 117
imp 417 7
all 418
imp 419 7
* 12 5
+ 421 3
= 422 39
imp 423 7
imp 420 424
imp 425 7
imp 426 7
all 427
imp 428 7
imp 416 429
imp 430 7
imp 412 431
imp 432 7
= 117 3
imp 433 434
imp 409 435
imp 372 436
imp 306 437
imp 282 438
imp 228 439
imp 72 440
imp 56 441
all 442
all 443
all 444
all 445
all 446
all 447
all 448
all 449
imp 16 450
imp 25 451
all 452
all 453"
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
= 184 51
imp 3655 89
all 3656
imp 3657 89
imp 3658 754
all 3659
all 3660
* 469 5
s 3662
= 284 3663
imp 3664 89
all 3665
imp 3666 89
* 1 3663
+ 3668 127
= 17 3669
imp 3670 89
all 3671
imp 3672 89
imp 3673 89
imp 3667 3674
imp 3675 89
imp 3676 89
imp 3661 3677
imp 3678 89
imp 3679 89
imp 485 3680
imp 3681 89
imp 3682 89
all 3683
imp 3684 89
imp 3685 89
all 3686
imp 3687 89
all 3688
= 2790 1089
imp 3690 89
imp 2788 3691
imp 3692 89
imp 3693 89
all 3694
imp 3695 89
imp 2784 3696
imp 3697 89
imp 2780 3698
imp 3699 89
imp 3256 3524
imp 3701 89
imp 3702 89
all 3703
imp 3704 89
imp 3530 3275
imp 3268 3706
imp 3707 89
imp 3705 3708
imp 3709 89
imp 3710 89
imp 2780 3711
imp 3712 89
imp 3713 89
imp 3239 3714
imp 3715 89
imp 3716 89
all 3717
imp 3718 89
imp 3233 3719
imp 3720 3293
imp 3721 89
imp 2625 1244
= 64 1426
imp 3724 89
imp 3337 3725
imp 3726 89
imp 3727 89
all 3728
imp 3729 89
imp 2625 89
imp 3731 3275
imp 3268 3732
imp 3733 89
imp 3730 3734
imp 3735 89
imp 3736 89
imp 3723 3737
imp 3738 89
imp 3739 89
imp 3321 3740
imp 3741 89
imp 3742 89
all 3743
imp 3744 89
imp 3233 3745
imp 3746 3362
imp 3747 89
= 365 1089
imp 3749 89
imp 364 3750
imp 3751 89
imp 3752 89
all 3753
imp 3754 89
imp 689 3755
imp 3756 89
imp 1302 3757
imp 3758 89
imp 3759 3387
imp 3375 3760
imp 3748 3761
imp 3581 3762
imp 3309 3763
imp 3722 3764
imp 3700 3765
all 3766
all 3767
all 3768
all 3769
all 3770
all 3771
all 3772
imp 815 3773
imp 3189 3774
all 3775
all 3776
imp 2719 2779
= 246 1089
imp 3779 89
all 3780
imp 3781 89
= 7 1426
imp 3783 89
all 3784
imp 3785 89
* 1089 575
+ 3787 1
= 3788 1426
imp 3789 89
imp 3786 3790
imp 3791 89
imp 3792 89
all 3793
imp 3794 89
imp 3782 3795
imp 3796 89
imp 3778 3797
imp 3798 89
imp 2625 2778
= 246 1426
imp 3801 89
all 3802
imp 3803 89
= 7 1799
imp 3805 89
all 3806
imp 3807 89
* 1426 627
+ 3809 1
= 3810 1799
imp 3811 89
imp 3808 3812
imp 3813 89
imp 3814 89
all 3815
imp 3816 89
imp 3804 3817
imp 3818 89
imp 3800 3819
imp 3820 89
imp 2624 2778
imp 2719 2778
imp 2727 2651
all 3824
all 3825
= 284 2752
imp 3827 89
all 3828
imp 3829 89
+ 2757 127
= 17 3831
imp 3832 89
all 3833
imp 3834 89
imp 3835 89
imp 3830 3836
imp 3837 89
imp 3838 89
imp 3826 3839
imp 3840 89
imp 3841 89
imp 485 3842
imp 3843 89
imp 3844 89
all 3845
imp 3846 89
imp 3847 89
all 3848
imp 3849 89
= 64 1089
imp 3851 89
imp 3850 3852
imp 3853 89
imp 3854 89
all 3855
imp 3856 89
imp 2719 89
imp 3858 2702
imp 2695 3859
imp 3860 89
imp 3857 3861
imp 3862 89
imp 3863 89
imp 3823 3864
imp 3865 89
imp 3866 89
imp 3822 3867
imp 3868 89
imp 3869 89
all 3870
imp 3871 89
imp 2619 3872
imp 2718 2779
imp 3874 89
imp 3873 3875
imp 3876 89
= 184 1799
imp 3878 89
all 3879
imp 3880 89
imp 3881 2744
all 3882
all 3883
+ 2874 1
* 3193 5
s 3886
= 3885 3887
imp 3888 89
all 3889
imp 3890 89
* 1 3887
+ 3892 627
= 17 3893
imp 3894 89
all 3895
imp 3896 89
imp 3897 89
imp 3891 3898
imp 3899 89
imp 3900 89
imp 3884 3901
imp 3902 89
imp 3903 89
imp 485 3904
imp 3905 89
imp 3906 89
all 3907
imp 3908 89
imp 3909 89
all 3910
imp 3911 89
imp 1507 1320
= 246 490
imp 3914 89
all 3915
imp 3916 89
= 7 575
imp 3918 89
all 3919
imp 3920 89
+ 2434 1
= 3922 627
imp 3923 89
imp 3921 3924
imp 3925 89
imp 3926 89
all 3927
imp 3928 89
imp 3917 3929
imp 3930 89
imp 3913 3931
imp 3932 89
imp 2624 1320
imp 2923 1320
imp 2869 2651
all 3936
all 3937
= 284 2876
imp 3939 89
all 3940
imp 3941 89
+ 2881 127
= 17 3943
imp 3944 89
all 3945
imp 3946 89
imp 3947 89
imp 3942 3948
imp 3949 89
imp 3950 89
imp 3938 3951
imp 3952 89
imp 3953 89
imp 485 3954
imp 3955 89
imp 3956 89
all 3957
imp 3958 89
imp 3959 89
all 3960
imp 3961 89
imp 3962 2940
imp 3963 89
imp 3964 89
all 3965
imp 3966 89
imp 3967 2949
imp 3968 89
imp 3969 89
imp 3935 3970
imp 3971 89
imp 3972 89
imp 3934 3973
imp 3974 89
imp 3975 89
all 3976
imp 3977 89
imp 2619 3978
imp 2718 1244
imp 3980 89
imp 3979 3981
imp 3982 89
imp 1325 2744
all 3984
all 3985
+ 263 1
= 3987 1330
imp 3988 89
all 3989
imp 3990 89
+ 1335 262
= 17 3992
imp 3993 89
all 3994
imp 3995 89
imp 3996 89
imp 3991 3997
imp 3998 89
imp 3999 89
imp 3986 4000
imp 4001 89
imp 4002 89
imp 485 4003
imp 4004 89
imp 4005 89
all 4006
imp 4007 89
imp 4008 89
all 4009
imp 4010 89
= 343 1799
imp 4012 89
imp 328 4013
imp 4014 89
imp 4015 89
all 4016
imp 4017 89
imp 324 4018
imp 4019 89
imp 342 4020
imp 4021 89
= 142 1
imp 4022 4023
imp 4011 4024
imp 3983 4025
imp 3933 4026
imp 3912 4027
imp 3877 4028
imp 3821 4029
imp 3322 2719
= 246 1799
imp 4032 89
all 4033
imp 4034 89
= 7 2299
imp 4036 89
all 4037
imp 4038 89
* 1799 1089
+ 4040 1
= 4041 2299
imp 4042 89
imp 4039 4043
imp 4044 89
imp 4045 89
all 4046
imp 4047 89
imp 4035 4048
imp 4049 89
imp 4031 4050
imp 4051 89
= 59 2299
imp 4053 89
all 4054
imp 4055 89
= 1 1799
imp 1231 4057
imp 4056 4058
all 4059
imp 4060 89
imp 2695 4061
imp 4062 89
+ 2299 1
= 4064 51
imp 4065 89
all 4066
imp 4067 89
imp 4068 2719
imp 2625 2719
= 184 2728
imp 4071 89
all 4072
imp 4073 89
v n17
* 5 4075
s 4076
+ 4077 1
= 4078 496
imp 4079 89
all 4080
imp 4081 89
+ 501 4076
= 142 4083
imp 4084 89
all 4085
imp 4086 89
imp 4087 89
imp 4082 4088
imp 4089 89
imp 420 4090
imp 4074 4091
all 4092
all 4093
s 2299
* 4095 5
s 4096
= 284 4097
imp 4098 89
all 4099
imp 4100 89
* 1 4097
+ 4102 127
= 17 4103
imp 4104 89
all 4105
imp 4106 89
imp 4107 89
imp 4101 4108
imp 4109 89
imp 4110 89
imp 4094 4111
imp 4112 89
imp 4113 89
imp 485 4114
imp 4115 89
imp 4116 89
all 4117
imp 4118 89
imp 4119 89
all 4120
imp 4121 89
imp 4122 3725
imp 4123 89
imp 4124 89
all 4125
imp 4126 89
= 470 2299
imp 4128 89
all 4129
imp 4130 89
* 2299 1
= 4132 5
imp 4133 89
all 4134
imp 4135 89
imp 4136 89
imp 3731 4137
imp 4131 4138
imp 4139 89
imp 4127 4140
imp 4141 89
imp 4142 89
imp 4070 4143
imp 4144 89
imp 4145 89
imp 4069 4146
imp 4147 89
imp 4148 89
all 4149
imp 4150 89
imp 4063 4151
imp 4063 89
imp 4153 2778
imp 4154 89
imp 4152 4155
imp 4156 89
= 3194 2813
imp 4158 89
all 4159
imp 4160 89
+ 2818 1089
= 17 4162
imp 4163 89
all 4164
imp 4165 89
imp 4166 89
imp 4161 4167
imp 4168 89
imp 4169 89
imp 3511 4170
imp 4171 89
imp 4172 89
imp 485 4173
imp 4174 89
imp 4175 89
all 4176
imp 4177 89
imp 4178 89
all 4179
imp 4180 89
imp 2779 1507
= 246 575
imp 4183 89
all 4184
imp 4185 89
= 7 627
imp 4187 89
all 4188
imp 4189 89
* 575 490
+ 4191 1
= 4192 1089
imp 4193 89
imp 4190 4194
imp 4195 89
imp 4196 89
all 4197
imp 4198 89
imp 4186 4199
imp 4200 89
imp 4182 4201
imp 4202 89
imp 4068 1507
imp 2803 1507
imp 3881 4091
all 4206
all 4207
= 284 3887
imp 4209 89
all 4210
imp 4211 89
+ 3892 127
= 17 4213
imp 4214 89
all 4215
imp 4216 89
imp 4217 89
imp 4212 4218
imp 4219 89
imp 4220 89
imp 4208 4221
imp 4222 89
imp 4223 89
imp 485 4224
imp 4225 89
imp 4226 89
all 4227
imp 4228 89
imp 4229 89
all 4230
imp 4231 89
imp 4232 2840
imp 4233 89
imp 4234 89
all 4235
imp 4236 89
imp 2846 4137
imp 4131 4238
imp 4239 89
imp 4237 4240
imp 4241 89
imp 4242 89
imp 4205 4243
imp 4244 89
imp 4245 89
imp 4204 4246
imp 4247 89
imp 4248 89
all 4249
imp 4250 89
imp 4063 4251
imp 4153 1320
imp 4253 89
imp 4252 4254
imp 4255 89
= 261 1518
imp 4257 89
all 4258
imp 4259 89
+ 1523 142
= 17 4261
imp 4262 89
all 4263
imp 4264 89
imp 4265 89
imp 4260 4266
imp 4267 89
imp 4268 89
imp 3585 4269
imp 4270 89
imp 4271 89
imp 485 4272
imp 4273 89
imp 4274 89
all 4275
imp 4276 89
imp 4277 89
all 4278
imp 4279 89
= 365 2299
imp 4281 89
imp 364 4282
imp 4283 89
imp 4284 89
all 4285
imp 4286 89
imp 689 4287
imp 4288 89
imp 1302 4289
imp 4290 89
= 262 1
imp 4291 4292
imp 4280 4293
imp 4256 4294
imp 4203 4295
imp 4181 4296
imp 4157 4297
imp 4052 4298
all 4299
imp 2923 2625
= 246 2299
imp 4302 89
all 4303
imp 4304 89
= 7 2655
imp 4306 89
all 4307
imp 4308 89
* 2299 1426
+ 4310 1
= 4311 2655
imp 4312 89
imp 4309 4313
imp 4314 89
imp 4315 89
all 4316
imp 4317 89
imp 4305 4318
imp 4319 89
imp 4301 4320
imp 4321 89
= 59 2655
imp 4323 89
all 4324
imp 4325 89
= 1 2299
imp 1231 4327
imp 4326 4328
all 4329
imp 4330 89
imp 4131 4331
imp 4332 89
+ 2655 1
= 4334 51
imp 4335 89
all 4336
imp 4337 89
imp 4338 2625
imp 3322 2625
v n18
* 5 4341
s 4342
+ 4343 1
= 4344 496
imp 4345 89
all 4346
imp 4347 89
+ 501 4342
= 142 4349
imp 4350 89
all 4351
imp 4352 89
imp 4353 89
imp 4348 4354
imp 4355 89
imp 420 4356
imp 2634 4357
all 4358
all 4359
imp 4360 2672
imp 4361 89
imp 4362 89
imp 485 4363
imp 4364 89
imp 4365 89
all 4366
imp 4367 89
imp 4368 89
all 4369
imp 4370 89
imp 4371 3339
imp 4372 89
imp 4373 89
all 4374
imp 4375 89
= 470 2655
imp 4377 89
all 4378
imp 4379 89
* 2655 1
= 4381 5
imp 4382 89
all 4383
imp 4384 89
imp 4385 89
imp 3345 4386
imp 4380 4387
imp 4388 89
imp 4376 4389
imp 4390 89
imp 4391 89
imp 4340 4392
imp 4393 89
imp 4394 89
imp 4339 4395
imp 4396 89
imp 4397 89
all 4398
imp 4399 89
imp 4333 4400
imp 4333 89
imp 4402 2719
imp 4403 89
imp 4401 4404
imp 4405 89
imp 3826 2766
imp 4407 89
imp 4408 89
imp 485 4409
imp 4410 89
imp 4411 89
all 4412
imp 4413 89
imp 4414 89
all 4415
imp 4416 89
imp 4338 1244
= 2655 0
imp 4419 1244
imp 1512 4357
all 4421
all 4422
imp 4423 1532
imp 4424 89
imp 4425 89
imp 485 4426
imp 4427 89
imp 4428 89
all 4429
imp 4430 89
imp 4431 89
all 4432
imp 4433 89
= 64 2728
imp 4435 89
imp 4434 4436
imp 4437 89
imp 4438 89
all 4439
imp 4440 89
imp 4419 89
imp 4442 4386
imp 4380 4443
imp 4444 89
imp 4441 4445
imp 4446 89
imp 4447 89
imp 4420 4448
imp 4449 89
imp 4450 89
imp 4418 4451
imp 4452 89
imp 4453 89
all 4454
imp 4455 89
imp 4333 4456
imp 4402 318
imp 4458 89
imp 4457 4459
imp 4460 89
imp 626 2651
all 4462
all 4463
imp 4464 1401
imp 4465 89
imp 4466 89
imp 485 4467
imp 4468 89
imp 4469 89
all 4470
imp 4471 89
imp 4472 89
all 4473
imp 4474 89
= 365 2655
imp 4476 89
imp 364 4477
imp 4478 89
imp 4479 89
all 4480
imp 4481 89
imp 689 4482
imp 4483 89
imp 1302 4484
imp 4485 89
= 490 1
imp 4486 4487
imp 4475 4488
imp 4461 4489
imp 3475 4490
imp 4417 4491
imp 4406 4492
imp 4322 4493
all 4494
all 4495
imp 2803 3322
= 246 2655
imp 4498 89
all 4499
imp 4500 89
= 7 2728
imp 4502 89
all 4503
imp 4504 89
* 2655 1799
+ 4506 1
= 4507 2728
imp 4508 89
imp 4505 4509
imp 4510 89
imp 4511 89
all 4512
imp 4513 89
imp 4501 4514
imp 4515 89
imp 4497 4516
imp 4517 89
= 59 2728
imp 4519 89
all 4520
imp 4521 89
= 1 2655
imp 1231 4523
imp 4522 4524
all 4525
imp 4526 89
imp 4380 4527
imp 4528 89
+ 2728 1
= 4530 51
imp 4531 89
all 4532
imp 4533 89
imp 4534 3322
imp 2923 3322
= 184 2635
imp 4537 89
all 4538
imp 4539 89
v n19
* 5 4541
s 4542
+ 4543 1
= 4544 496
imp 4545 89
all 4546
imp 4547 89
+ 501 4542
= 142 4549
imp 4550 89
all 4551
imp 4552 89
imp 4553 89
imp 4548 4554
imp 4555 89
imp 420 4556
imp 4540 4557
all 4558
all 4559
s 2728
* 4561 5
s 4562
= 284 4563
imp 4564 89
all 4565
imp 4566 89
* 1 4563
+ 4568 127
= 17 4569
imp 4570 89
all 4571
imp 4572 89
imp 4573 89
imp 4567 4574
imp 4575 89
imp 4576 89
imp 4560 4577
imp 4578 89
imp 4579 89
imp 485 4580
imp 4581 89
imp 4582 89
all 4583
imp 4584 89
imp 4585 89
all 4586
imp 4587 89
imp 4588 2940
imp 4589 89
imp 4590 89
all 4591
imp 4592 89
= 470 2728
imp 4594 89
all 4595
imp 4596 89
* 2728 1
= 4598 5
imp 4599 89
all 4600
imp 4601 89
imp 4602 89
imp 2946 4603
imp 4597 4604
imp 4605 89
imp 4593 4606
imp 4607 89
imp 4608 89
imp 4536 4609
imp 4610 89
imp 4611 89
imp 4535 4612
imp 4613 89
imp 4614 89
all 4615
imp 4616 89
imp 4529 4617
imp 4529 89
imp 4619 2625
imp 4620 89
imp 4618 4621
imp 4622 89
+ 2750 1
= 4624 4097
imp 4625 89
all 4626
imp 4627 89
+ 4102 1799
= 17 4629
imp 4630 89
all 4631
imp 4632 89
imp 4633 89
imp 4628 4634
imp 4635 89
imp 4636 89
imp 4094 4637
imp 4638 89
imp 4639 89
imp 485 4640
imp 4641 89
imp 4642 89
all 4643
imp 4644 89
imp 4645 89
all 4646
imp 4647 89
imp 2719 1244
* 1089 142
+ 4650 1
= 4651 1799
imp 4652 89
imp 3786 4653
imp 4654 89
imp 4655 89
all 4656
imp 4657 89
imp 3782 4658
imp 4659 89
imp 4649 4660
imp 4661 89
imp 4534 1244
= 2728 0
imp 4664 1244
imp 1512 4557
all 4666
all 4667
imp 4668 1532
imp 4669 89
imp 4670 89
imp 485 4671
imp 4672 89
imp 4673 89
all 4674
imp 4675 89
imp 4676 89
all 4677
imp 4678 89
= 64 2630
imp 4680 89
imp 4679 4681
imp 4682 89
imp 4683 89
all 4684
imp 4685 89
imp 4664 89
imp 4687 4603
imp 4597 4688
imp 4689 89
imp 4686 4690
imp 4691 89
imp 4692 89
imp 4665 4693
imp 4694 89
imp 4695 89
imp 4663 4696
imp 4697 89
imp 4698 89
all 4699
imp 4700 89
imp 4529 4701
imp 4619 318
imp 4703 89
imp 4702 4704
imp 4705 89
imp 626 4091
all 4707
all 4708
imp 4709 1401
imp 4710 89
imp 4711 89
imp 485 4712
imp 4713 89
imp 4714 89
all 4715
imp 4716 89
imp 4717 89
all 4718
imp 4719 89
= 365 2728
imp 4721 89
imp 364 4722
imp 4723 89
imp 4724 89
all 4725
imp 4726 89
imp 689 4727
imp 4728 89
imp 1302 4729
imp 4730 89
imp 4731 3387
imp 4720 4732
imp 4706 4733
imp 4662 4734
imp 4648 4735
imp 4623 4736
imp 4518 4737
all 4738
all 4739
all 4740
imp 4419 2923
= 246 2728
imp 4743 89
all 4744
imp 4745 89
= 7 2630
imp 4747 89
all 4748
imp 4749 89
* 2728 2299
+ 4751 1
= 4752 2630
imp 4753 89
imp 4750 4754
imp 4755 89
imp 4756 89
all 4757
imp 4758 89
imp 4746 4759
imp 4760 89
imp 4742 4761
imp 4762 89
= 59 2630
imp 4764 89
all 4765
imp 4766 89
= 1 2728
imp 1231 4768
imp 4767 4769
all 4770
imp 4771 89
imp 4597 4772
imp 4773 89
+ 2630 1
= 4775 51
imp 4776 89
all 4777
imp 4778 89
imp 4779 2923
imp 2803 2923
= 184 4075
imp 4782 89
all 4783
imp 4784 89
v n20
* 5 4786
s 4787
+ 4788 1
= 4789 496
imp 4790 89
all 4791
imp 4792 89
+ 501 4787
= 142 4794
imp 4795 89
all 4796
imp 4797 89
imp 4798 89
imp 4793 4799
imp 4800 89
imp 420 4801
imp 4785 4802
all 4803
all 4804
s 2630
* 4806 5
s 4807
= 284 4808
imp 4809 89
all 4810
imp 4811 89
* 1 4808
+ 4813 127
= 17 4814
imp 4815 89
all 4816
imp 4817 89
imp 4818 89
imp 4812 4819
imp 4820 89
imp 4821 89
imp 4805 4822
imp 4823 89
imp 4824 89
imp 485 4825
imp 4826 89
imp 4827 89
all 4828
imp 4829 89
imp 4830 89
all 4831
imp 4832 89
imp 4833 2840
imp 4834 89
imp 4835 89
all 4836
imp 4837 89
= 470 2630
imp 4839 89
all 4840
imp 4841 89
* 2630 1
= 4843 5
imp 4844 89
all 4845
imp 4846 89
imp 4847 89
imp 2846 4848
imp 4842 4849
imp 4850 89
imp 4838 4851
imp 4852 89
imp 4853 89
imp 4781 4854
imp 4855 89
imp 4856 89
imp 4780 4857
imp 4858 89
imp 4859 89
all 4860
imp 4861 89
imp 4774 4862
imp 4774 89
imp 4864 3322
imp 4865 89
imp 4863 4866
imp 4867 89
= 2873 2658
imp 4869 89
all 4870
imp 4871 89
+ 2663 575
= 17 4873
imp 4874 89
all 4875
imp 4876 89
imp 4877 89
imp 4872 4878
imp 4879 89
imp 4880 89
imp 4360 4881
imp 4882 89
imp 4883 89
imp 485 4884
imp 4885 89
imp 4886 89
all 4887
imp 4888 89
imp 4889 89
all 4890
imp 4891 89
imp 4779 1244
= 2630 0
imp 4894 1244
imp 1512 4802
all 4896
all 4897
imp 4898 1532
imp 4899 89
imp 4900 89
imp 485 4901
imp 4902 89
imp 4903 89
all 4904
imp 4905 89
imp 4906 89
all 4907
imp 4908 89
= 64 2635
imp 4910 89
imp 4909 4911
imp 4912 89
imp 4913 89
all 4914
imp 4915 89
imp 4894 89
imp 4917 4848
imp 4842 4918
imp 4919 89
imp 4916 4920
imp 4921 89
imp 4922 89
imp 4895 4923
imp 4924 89
imp 4925 89
imp 4893 4926
imp 4927 89
imp 4928 89
all 4929
imp 4930 89
imp 4774 4931
imp 4864 318
imp 4933 89
imp 4932 4934
imp 4935 89
imp 626 4357
all 4937
all 4938
imp 4939 1401
imp 4940 89
imp 4941 89
imp 485 4942
imp 4943 89
imp 4944 89
all 4945
imp 4946 89
imp 4947 89
all 4948
imp 4949 89
= 365 2630
imp 4951 89
imp 364 4952
imp 4953 89
imp 4954 89
all 4955
imp 4956 89
imp 689 4957
imp 4958 89
imp 1302 4959
imp 4960 89
imp 4961 3387
imp 4950 4962
imp 4936 4963
imp 2921 4964
imp 4892 4965
imp 4868 4966
imp 4763 4967
all 4968
all 4969
all 4970
all 4971
imp 4664 2803
= 246 2630
imp 4974 89
all 4975
imp 4976 89
= 7 2635
imp 4978 89
all 4979
imp 4980 89
* 2630 2655
+ 4982 1
= 4983 2635
imp 4984 89
imp 4981 4985
imp 4986 89
imp 4987 89
all 4988
imp 4989 89
imp 4977 4990
imp 4991 89
imp 4973 4992
imp 4993 89
= 59 2635
imp 4995 89
all 4996
imp 4997 89
= 1 2630
imp 1231 4999
imp 4998 5000
all 5001
imp 5002 89
imp 4842 5003
imp 5004 89
+ 2635 1
= 5006 51
imp 5007 89
all 5008
imp 5009 89
imp 5010 2779
imp 4419 2779
v n21
* 5 5013
s 5014
+ 5015 1
= 5016 496
imp 5017 89
all 5018
imp 5019 89
+ 501 5014
= 142 5021
imp 5022 89
all 5023
imp 5024 89
imp 5025 89
imp 5020 5026
imp 5027 89
imp 420 5028
imp 2808 5029
all 5030
all 5031
imp 5032 2827
imp 5033 89
imp 5034 89
imp 485 5035
imp 5036 89
imp 5037 89
all 5038
imp 5039 89
imp 5040 89
all 5041
imp 5042 89
imp 5043 4436
imp 5044 89
imp 5045 89
all 5046
imp 5047 89
= 470 2635
imp 5049 89
all 5050
imp 5051 89
* 2635 1
= 5053 5
imp 5054 89
all 5055
imp 5056 89
imp 5057 89
imp 4442 5058
imp 5052 5059
imp 5060 89
imp 5048 5061
imp 5062 89
imp 5063 89
imp 5012 5064
imp 5065 89
imp 5066 89
imp 5011 5067
imp 5068 89
imp 5069 89
all 5070
imp 5071 89
imp 5005 5072
imp 5005 89
imp 5074 1507
imp 5075 89
imp 5073 5076
imp 5077 89
imp 2869 4557
all 5079
all 5080
imp 5081 2890
imp 5082 89
imp 5083 89
imp 485 5084
imp 5085 89
imp 5086 89
all 5087
imp 5088 89
imp 5089 89
all 5090
imp 5091 89
= 2910 2655
imp 5093 89
imp 2909 5094
imp 5095 89
imp 5096 89
all 5097
imp 5098 89
imp 2905 5099
imp 5100 89
imp 1798 5101
imp 5102 89
imp 5010 1244
= 2635 0
imp 5105 1244
imp 1512 5029
all 5107
all 5108
imp 5109 1532
imp 5110 89
imp 5111 89
imp 485 5112
imp 5113 89
imp 5114 89
all 5115
imp 5116 89
imp 5117 89
all 5118
imp 5119 89
= 64 4075
imp 5121 89
imp 5120 5122
imp 5123 89
imp 5124 89
all 5125
imp 5126 89
imp 5105 89
imp 5128 5058
imp 5052 5129
imp 5130 89
imp 5127 5131
imp 5132 89
imp 5133 89
imp 5106 5134
imp 5135 89
imp 5136 89
imp 5104 5137
imp 5138 89
imp 5139 89
all 5140
imp 5141 89
imp 5005 5142
imp 5074 318
imp 5144 89
imp 5143 5145
imp 5146 89
imp 626 4557
all 5148
all 5149
imp 5150 1401
imp 5151 89
imp 5152 89
imp 485 5153
imp 5154 89
imp 5155 89
all 5156
imp 5157 89
imp 5158 89
all 5159
imp 5160 89
= 365 2635
imp 5162 89
imp 364 5163
imp 5164 89
imp 5165 89
all 5166
imp 5167 89
imp 689 5168
imp 5169 89
imp 1302 5170
imp 5171 89
imp 5172 3387
imp 5161 5173
imp 5147 5174
imp 5103 5175
imp 5092 5176
imp 5078 5177
imp 4994 5178
all 5179
all 5180
all 5181
all 5182
all 5183
imp 4894 2779
= 246 2635
imp 5186 89
all 5187
imp 5188 89
= 7 4075
imp 5190 89
all 5191
imp 5192 89
* 2635 575
+ 5194 1
= 5195 4075
imp 5196 89
imp 5193 5197
imp 5198 89
imp 5199 89
all 5200
imp 5201 89
imp 5189 5202
imp 5203 89
imp 5185 5204
imp 5205 89
= 59 4075
imp 5207 89
all 5208
imp 5209 89
= 1 2635
imp 1231 5211
imp 5210 5212
all 5213
imp 5214 89
imp 5052 5215
imp 5216 89
+ 4075 1
= 5218 51
imp 5219 89
all 5220
imp 5221 89
imp 5222 2779
v n22
* 5 5224
s 5225
+ 5226 1
= 5227 496
imp 5228 89
all 5229
imp 5230 89
+ 501 5225
= 142 5232
imp 5233 89
all 5234
imp 5235 89
imp 5236 89
imp 5231 5237
imp 5238 89
imp 420 5239
imp 2808 5240
all 5241
all 5242
imp 5243 2827
imp 5244 89
imp 5245 89
imp 485 5246
imp 5247 89
imp 5248 89
all 5249
imp 5250 89
imp 5251 89
all 5252
imp 5253 89
imp 5254 3524
imp 5255 89
imp 5256 89
all 5257
imp 5258 89
= 470 4075
imp 5260 89
all 5261
imp 5262 89
* 4075 1
= 5264 5
imp 5265 89
all 5266
imp 5267 89
imp 5268 89
imp 3530 5269
imp 5263 5270
imp 5271 89
imp 5259 5272
imp 5273 89
imp 5274 89
imp 2780 5275
imp 5276 89
imp 5277 89
imp 5223 5278
imp 5279 89
imp 5280 89
all 5281
imp 5282 89
imp 5217 5283
imp 5217 89
imp 5285 1507
imp 5286 89
imp 5284 5287
imp 5288 89
imp 2869 4802
all 5290
all 5291
imp 5292 2890
imp 5293 89
imp 5294 89
imp 485 5295
imp 5296 89
imp 5297 89
all 5298
imp 5299 89
imp 5300 89
all 5301
imp 5302 89
imp 5222 1244
= 4075 0
imp 5305 1244
imp 1512 5240
all 5307
all 5308
imp 5309 1532
imp 5310 89
imp 5311 89
imp 485 5312
imp 5313 89
imp 5314 89
all 5315
imp 5316 89
imp 5317 89
all 5318
imp 5319 89
= 64 4341
imp 5321 89
imp 5320 5322
imp 5323 89
imp 5324 89
all 5325
imp 5326 89
imp 5305 89
imp 5328 5269
imp 5263 5329
imp 5330 89
imp 5327 5331
imp 5332 89
imp 5333 89
imp 5306 5334
imp 5335 89
imp 5336 89
imp 5304 5337
imp 5338 89
imp 5339 89
all 5340
imp 5341 89
imp 5217 5342
imp 5285 318
imp 5344 89
imp 5343 5345
imp 5346 89
imp 626 4802
all 5348
all 5349
imp 5350 1401
imp 5351 89
imp 5352 89
imp 485 5353
imp 5354 89
imp 5355 89
all 5356
imp 5357 89
imp 5358 89
all 5359
imp 5360 89
= 365 4075
imp 5362 89
imp 364 5363
imp 5364 89
imp 5365 89
all 5366
imp 5367 89
imp 689 5368
imp 5369 89
imp 1302 5370
imp 5371 89
imp 5372 3387
imp 5361 5373
imp 5347 5374
imp 3581 5375
imp 5303 5376
imp 5289 5377
imp 5206 5378
all 5379
all 5380
all 5381
all 5382
all 5383
all 5384
= 3270 1426
imp 5386 89
all 5387
imp 5388 89
= 2790 4341
imp 5390 89
imp 2788 5391
imp 5392 89
imp 5393 89
all 5394
imp 5395 89
imp 2784 5396
imp 5397 89
imp 2780 5398
imp 5399 89
= 4341 0
imp 5401 1244
= 64 4541
imp 5403 89
imp 3337 5404
imp 5405 89
imp 5406 89
all 5407
imp 5408 89
imp 5401 89
imp 5410 3275
imp 3268 5411
imp 5412 89
imp 5409 5413
imp 5414 89
imp 5415 89
imp 5402 5416
imp 5417 89
imp 5418 89
imp 3321 5419
imp 5420 89
imp 5421 89
all 5422
imp 5423 89
imp 3233 5424
imp 5425 3362
imp 5426 89
= 365 4341
imp 5428 89
imp 364 5429
imp 5430 89
imp 5431 89
all 5432
imp 5433 89
imp 689 5434
imp 5435 89
imp 1302 5436
imp 5437 89
imp 5438 3387
imp 3375 5439
imp 5427 5440
imp 3581 5441
imp 3309 5442
imp 3722 5443
imp 5400 5444
all 5445
all 5446
all 5447
all 5448
all 5449
all 5450
all 5451
imp 2612 5452
imp 3189 5453
hyp
spec 3776 1089 5455
spec 5454 627 5456
mp 3486 5457 5455
mp 5389 5458 5455
spec 5385 490 5459
spec 5184 262 5460
spec 4972 142 5461
spec 4741 127 5462
spec 4496 17 5463
spec 4300 5 5464
spec 4030 1 5465
mp 3799 5466 5455
mp 3556 5467 5455
mp 3570 5468 5455
= 3922 5
imp 5470 89
imp 3921 5471
imp 5472 89
imp 5473 89
all 5474
imp 5475 89
imp 3917 5476
imp 5477 89
imp 3913 5478
imp 5479 89
* 1089 627
+ 5481 1
= 5482 1426
imp 5483 89
imp 3786 5484
imp 5485 89
imp 5486 89
all 5487
imp 5488 89
imp 3782 5489
imp 5490 89
imp 3823 5491
imp 5492 89
* 1426 1089
+ 5494 1
= 5495 1799
imp 5496 89
imp 3808 5497
imp 5498 89
imp 5499 89
all 5500
imp 5501 89
imp 3804 5502
imp 5503 89
imp 4070 5504
imp 5505 89
imp 2625 206
* 1426 5
+ 5508 1
= 5509 1799
imp 5510 89
imp 3808 5511
imp 5512 89
imp 5513 89
all 5514
imp 5515 89
imp 3804 5516
imp 5517 89
imp 5507 5518
imp 5519 89
= 627 1
imp 5520 5521
imp 5506 5522
imp 3322 319
* 1799 17
+ 5525 1
= 5526 2299
imp 5527 89
imp 4039 5528
imp 5529 89
imp 5530 89
all 5531
imp 5532 89
imp 4035 5533
imp 5534 89
imp 5524 5535
imp 5536 89
imp 3322 206
* 1799 5
+ 5539 1
= 5540 2299
imp 5541 89
imp 4039 5542
imp 5543 89
imp 5544 89
all 5545
imp 5546 89
imp 4035 5547
imp 5548 89
imp 5538 5549
imp 5550 89
imp 5551 119
imp 5537 5552
all 5553
= 330 2655
imp 5555 89
imp 328 5556
imp 5557 89
imp 5558 89
all 5559
imp 5560 89
imp 324 5561
imp 5562 89
imp 320 5563
imp 5564 89
= 343 2655
imp 5566 89
imp 328 5567
imp 5568 89
imp 5569 89
all 5570
imp 5571 89
imp 324 5572
imp 5573 89
imp 342 5574
imp 5575 89
imp 5576 119
imp 5565 5577
all 5578
all 5579
spec 359 1089 5455
spec 5580 627 5581
spec 5554 575 5582
spec 5523 490 5583
mp 5493 5584 5455
mp 3799 5585 5455
subst 5480 575 490 5586 5455
mp 3581 5469 5587
mp 3620 5588 5455
mp 3634 5589 5455
mp 3386 5590 5455
intro 5591
intro 5592
intro 5593
intro 5594
intro 5595
intro 5596
intro 5597
intro 5598
gen 5599
gen 5600
gen 5601
gen 5602
gen 5603
gen 5604
gen 5605
gen 5606
intro 5607
intro 5608
gen 5609
gen 5610
intro 5611
imp 3658 2315
all 5613
all 5614
= 2749 3663
imp 5616 89
all 5617
imp 5618 89
+ 3668 1426
= 17 5620
imp 5621 89
all 5622
imp 5623 89
imp 5624 89
imp 5619 5625
imp 5626 89
imp 5627 89
imp 5615 5628
imp 5629 89
imp 5630 89
imp 485 5631
imp 5632 89
imp 5633 89
all 5634
imp 5635 89
imp 5636 89
all 5637
imp 5638 89
imp 3658 3437
all 5640
all 5641
= 4624 3663
imp 5643 89
all 5644
imp 5645 89
+ 3668 1799
= 17 5647
imp 5648 89
all 5649
imp 5650 89
imp 5651 89
imp 5646 5652
imp 5653 89
imp 5654 89
imp 5642 5655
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
imp 3491 2778
imp 2727 3508
all 5668
all 5669
imp 5670 3839
imp 5671 89
imp 5672 89
imp 485 5673
imp 5674 89
imp 5675 89
all 5676
imp 5677 89
imp 5678 89
all 5679
imp 5680 89
imp 5681 3852
imp 5682 89
imp 5683 89
all 5684
imp 5685 89
imp 3858 3536
imp 2608 5687
imp 5688 89
imp 5686 5689
imp 5690 89
imp 5691 89
imp 3823 5692
imp 5693 89
imp 5694 89
imp 5667 5695
imp 5696 89
imp 5697 89
all 5698
imp 5699 89
imp 3486 5700
imp 3552 2779
imp 5702 89
imp 5701 5703
imp 5704 89
imp 3881 3437
all 5706
all 5707
imp 5708 3901
imp 5709 89
imp 5710 89
imp 485 5711
imp 5712 89
imp 5713 89
all 5714
imp 5715 89
imp 5716 89
all 5717
imp 5718 89
imp 3491 1320
imp 3322 1320
imp 2869 3508
all 5722
all 5723
imp 5724 3951
imp 5725 89
imp 5726 89
imp 485 5727
imp 5728 89
imp 5729 89
all 5730
imp 5731 89
imp 5732 89
all 5733
imp 5734 89
imp 5735 3339
imp 5736 89
imp 5737 89
all 5738
imp 5739 89
imp 5740 3604
imp 5741 89
imp 5742 89
imp 5721 5743
imp 5744 89
imp 5745 89
imp 5720 5746
imp 5747 89
imp 5748 89
all 5749
imp 5750 89
imp 3486 5751
imp 3552 1244
imp 5753 89
imp 5752 5754
imp 5755 89
imp 1325 3437
all 5757
all 5758
imp 5759 4000
imp 5760 89
imp 5761 89
imp 485 5762
imp 5763 89
imp 5764 89
all 5765
imp 5766 89
imp 5767 89
all 5768
imp 5769 89
= 343 1426
imp 5771 89
imp 328 5772
imp 5773 89
imp 5774 89
all 5775
imp 5776 89
imp 324 5777
imp 5778 89
imp 342 5779
imp 5780 89
imp 5781 4023
imp 5770 5782
imp 5756 5783
imp 3933 5784
imp 5719 5785
imp 5705 5786
imp 5493 5787
imp 5666 5788
imp 3658 2744
all 5790
all 5791
+ 4095 1
= 5793 3663
imp 5794 89
all 5795
imp 5796 89
+ 3668 2299
= 17 5798
imp 5799 89
all 5800
imp 5801 89
imp 5802 89
imp 5797 5803
imp 5804 89
imp 5805 89
imp 5792 5806
imp 5807 89
imp 5808 89
imp 485 5809
imp 5810 89
imp 5811 89
all 5812
imp 5813 89
imp 5814 89
all 5815
imp 5816 89
imp 2624 2719
imp 4074 2651
all 5819
all 5820
imp 5821 4111
imp 5822 89
imp 5823 89
imp 485 5824
imp 5825 89
imp 5826 89
all 5827
imp 5828 89
imp 5829 89
all 5830
imp 5831 89
imp 5832 3725
imp 5833 89
imp 5834 89
all 5835
imp 5836 89
imp 3731 2702
imp 2695 5838
imp 5839 89
imp 5837 5840
imp 5841 89
imp 5842 89
imp 4070 5843
imp 5844 89
imp 5845 89
imp 5818 5846
imp 5847 89
imp 5848 89
all 5849
imp 5850 89
imp 2619 5851
imp 2718 2778
imp 5853 89
imp 5852 5854
imp 5855 89
imp 3245 4170
imp 5857 89
imp 5858 89
imp 485 5859
imp 5860 89
imp 5861 89
all 5862
imp 5863 89
imp 5864 89
all 5865
imp 5866 89
imp 2624 1507
imp 2923 1507
imp 3881 2651
all 5870
all 5871
imp 5872 4221
imp 5873 89
imp 5874 89
imp 485 5875
imp 5876 89
imp 5877 89
all 5878
imp 5879 89
imp 5880 89
all 5881
imp 5882 89
imp 5883 2940
imp 5884 89
imp 5885 89
all 5886
imp 5887 89
imp 5888 2949
imp 5889 89
imp 5890 89
imp 5869 5891
imp 5892 89
imp 5893 89
imp 5868 5894
imp 5895 89
imp 5896 89
all 5897
imp 5898 89
imp 2619 5899
imp 2718 1320
imp 5901 89
imp 5900 5902
imp 5903 89
imp 3326 4269
imp 5905 89
imp 5906 89
imp 485 5907
imp 5908 89
imp 5909 89
all 5910
imp 5911 89
imp 5912 89
all 5913
imp 5914 89
imp 2990 4292
imp 5915 5916
imp 5904 5917
imp 4203 5918
imp 5867 5919
imp 5856 5920
imp 5506 5921
imp 5817 5922
all 5923
imp 3658 3508
all 5925
all 5926
+ 2656 1
= 5928 3663
imp 5929 89
all 5930
imp 5931 89
+ 3668 2655
= 17 5933
imp 5934 89
all 5935
imp 5936 89
imp 5937 89
imp 5932 5938
imp 5939 89
imp 5940 89
imp 5927 5941
imp 5942 89
imp 5943 89
imp 485 5944
imp 5945 89
imp 5946 89
all 5947
imp 5948 89
imp 5949 89
all 5950
imp 5951 89
* 1799 1426
+ 5953 1
= 5954 2299
imp 5955 89
imp 4039 5956
imp 5957 89
imp 5958 89
all 5959
imp 5960 89
imp 4035 5961
imp 5962 89
imp 4340 5963
imp 5964 89
imp 4068 2625
imp 2634 4091
all 5967
all 5968
imp 5969 2672
imp 5970 89
imp 5971 89
imp 485 5972
imp 5973 89
imp 5974 89
all 5975
imp 5976 89
imp 5977 89
all 5978
imp 5979 89
imp 5980 3339
imp 5981 89
imp 5982 89
all 5983
imp 5984 89
imp 3345 4137
imp 4131 5986
imp 5987 89
imp 5985 5988
imp 5989 89
imp 5990 89
imp 4340 5991
imp 5992 89
imp 5993 89
imp 5966 5994
imp 5995 89
imp 5996 89
all 5997
imp 5998 89
imp 4063 5999
imp 4153 2719
imp 6001 89
imp 6000 6002
imp 6003 89
imp 5670 2766
imp 6005 89
imp 6006 89
imp 485 6007
imp 6008 89
imp 6009 89
all 6010
imp 6011 89
imp 6012 89
all 6013
imp 6014 89
imp 4068 1244
imp 2803 1244
imp 1512 4091
all 6018
all 6019
imp 6020 1532
imp 6021 89
imp 6022 89
imp 485 6023
imp 6024 89
imp 6025 89
all 6026
imp 6027 89
imp 6028 89
all 6029
imp 6030 89
imp 6031 2840
imp 6032 89
imp 6033 89
all 6034
imp 6035 89
imp 6036 4240
imp 6037 89
imp 6038 89
imp 6017 6039
imp 6040 89
imp 6041 89
imp 6016 6042
imp 6043 89
imp 6044 89
all 6045
imp 6046 89
imp 4063 6047
imp 4153 318
imp 6049 89
imp 6048 6050
imp 6051 89
imp 626 3508
all 6053
all 6054
imp 6055 1401
imp 6056 89
imp 6057 89
imp 485 6058
imp 6059 89
imp 6060 89
all 6061
imp 6062 89
imp 6063 89
all 6064
imp 6065 89
imp 4291 4487
imp 6066 6067
imp 6052 6068
imp 3475 6069
imp 6015 6070
imp 6004 6071
imp 5965 6072
imp 5952 6073
all 6074
all 6075
imp 3658 2651
all 6077
all 6078
+ 4561 1
= 6080 3663
imp 6081 89
all 6082
imp 6083 89
+ 3668 2728
= 17 6085
imp 6086 89
all 6087
imp 6088 89
imp 6089 89
imp 6084 6090
imp 6091 89
imp 6092 89
imp 6079 6093
imp 6094 89
imp 6095 89
imp 485 6096
imp 6097 89
imp 6098 89
all 6099
imp 6100 89
imp 6101 89
all 6102
imp 6103 89
+ 2627 1
= 6105 2655
imp 6106 89
imp 4309 6107
imp 6108 89
imp 6109 89
all 6110
imp 6111 89
imp 4305 6112
imp 6113 89
imp 4536 6114
imp 6115 89
imp 4338 3322
imp 4540 4357
all 6118
all 6119
imp 6120 4577
imp 6121 89
imp 6122 89
imp 485 6123
imp 6124 89
imp 6125 89
all 6126
imp 6127 89
imp 6128 89
all 6129
imp 6130 89
imp 6131 2940
imp 6132 89
imp 6133 89
all 6134
imp 6135 89
imp 2946 4386
imp 4380 6137
imp 6138 89
imp 6136 6139
imp 6140 89
imp 6141 89
imp 4536 6142
imp 6143 89
imp 6144 89
imp 6117 6145
imp 6146 89
imp 6147 89
all 6148
imp 6149 89
imp 4333 6150
imp 4402 2625
imp 6152 89
imp 6151 6153
imp 6154 89
imp 5821 4637
imp 6156 89
imp 6157 89
imp 485 6158
imp 6159 89
imp 6160 89
all 6161
imp 6162 89
imp 6163 89
all 6164
imp 6165 89
imp 4486 3387
imp 4475 6167
imp 4461 6168
imp 4662 6169
imp 6166 6170
imp 6155 6171
imp 6116 6172
imp 6104 6173
all 6174
all 6175
all 6176
imp 3658 4091
all 6178
all 6179
+ 4806 1
= 6181 3663
imp 6182 89
all 6183
imp 6184 89
+ 3668 2630
= 17 6186
imp 6187 89
all 6188
imp 6189 89
imp 6190 89
imp 6185 6191
imp 6192 89
imp 6193 89
imp 6180 6194
imp 6195 89
imp 6196 89
imp 485 6197
imp 6198 89
imp 6199 89
all 6200
imp 6201 89
imp 6202 89
all 6203
imp 6204 89
+ 2684 1
= 6206 2728
imp 6207 89
imp 4505 6208
imp 6209 89
imp 6210 89
all 6211
imp 6212 89
imp 4501 6213
imp 6214 89
imp 4781 6215
imp 6216 89
imp 4534 2923
imp 4785 4557
all 6219
all 6220
imp 6221 4822
imp 6222 89
imp 6223 89
imp 485 6224
imp 6225 89
imp 6226 89
all 6227
imp 6228 89
imp 6229 89
all 6230
imp 6231 89
imp 6232 2840
imp 6233 89
imp 6234 89
all 6235
imp 6236 89
imp 2846 4603
imp 4597 6238
imp 6239 89
imp 6237 6240
imp 6241 89
imp 6242 89
imp 4781 6243
imp 6244 89
imp 6245 89
imp 6218 6246
imp 6247 89
imp 6248 89
all 6249
imp 6250 89
imp 4529 6251
imp 4619 3322
imp 6253 89
imp 6252 6254
imp 6255 89
imp 5969 4881
imp 6257 89
imp 6258 89
imp 485 6259
imp 6260 89
imp 6261 89
all 6262
imp 6263 89
imp 6264 89
all 6265
imp 6266 89
imp 2921 4734
imp 6267 6268
imp 6256 6269
imp 6217 6270
imp 6205 6271
all 6272
all 6273
all 6274
all 6275
imp 3658 4357
all 6277
all 6278
s 2635
+ 6280 1
= 6281 3663
imp 6282 89
all 6283
imp 6284 89
+ 3668 2635
= 17 6286
imp 6287 89
all 6288
imp 6289 89
imp 6290 89
imp 6285 6291
imp 6292 89
imp 6293 89
imp 6279 6294
imp 6295 89
imp 6296 89
imp 485 6297
imp 6298 89
imp 6299 89
all 6300
imp 6301 89
imp 6302 89
all 6303
imp 6304 89
imp 4419 2803
* 2728 2655
+ 6307 1
= 6308 2630
imp 6309 89
imp 4750 6310
imp 6311 89
imp 6312 89
all 6313
imp 6314 89
imp 4746 6315
imp 6316 89
imp 6306 6317
imp 6318 89
imp 4779 2779
imp 2808 4802
all 6321
all 6322
imp 6323 2827
imp 6324 89
imp 6325 89
imp 485 6326
imp 6327 89
imp 6328 89
all 6329
imp 6330 89
imp 6331 89
all 6332
imp 6333 89
imp 6334 4436
imp 6335 89
imp 6336 89
all 6337
imp 6338 89
imp 4442 4848
imp 4842 6340
imp 6341 89
imp 6339 6342
imp 6343 89
imp 6344 89
imp 5012 6345
imp 6346 89
imp 6347 89
imp 6320 6348
imp 6349 89
imp 6350 89
all 6351
imp 6352 89
imp 4774 6353
imp 4864 1507
imp 6355 89
imp 6354 6356
imp 6357 89
imp 2869 4357
all 6359
all 6360
imp 6361 2890
imp 6362 89
imp 6363 89
imp 485 6364
imp 6365 89
imp 6366 89
all 6367
imp 6368 89
imp 6369 89
all 6370
imp 6371 89
imp 5103 4964
imp 6372 6373
imp 6358 6374
imp 6319 6375
imp 6305 6376
all 6377
all 6378
all 6379
all 6380
all 6381
imp 3658 4557
all 6383
all 6384
s 4075
+ 6386 1
= 6387 3663
imp 6388 89
all 6389
imp 6390 89
+ 3668 4075
= 17 6392
imp 6393 89
all 6394
imp 6395 89
imp 6396 89
imp 6391 6397
imp 6398 89
imp 6399 89
imp 6385 6400
imp 6401 89
imp 6402 89
imp 485 6403
imp 6404 89
imp 6405 89
all 6406
imp 6407 89
imp 6408 89
all 6409
imp 6410 89
imp 4664 2779
* 2630 575
+ 6413 1
= 6414 2635
imp 6415 89
imp 4981 6416
imp 6417 89
imp 6418 89
all 6419
imp 6420 89
imp 4977 6421
imp 6422 89
imp 6412 6423
imp 6424 89
imp 5043 3524
imp 6426 89
imp 6427 89
all 6428
imp 6429 89
imp 3530 5058
imp 5052 6431
imp 6432 89
imp 6430 6433
imp 6434 89
imp 6435 89
imp 2780 6436
imp 6437 89
imp 6438 89
imp 5011 6439
imp 6440 89
imp 6441 89
all 6442
imp 6443 89
imp 5005 6444
imp 6445 5076
imp 6446 89
imp 3581 5175
imp 5092 6448
imp 6447 6449
imp 6425 6450
imp 6411 6451
all 6452
all 6453
all 6454
all 6455
all 6456
all 6457
imp 3658 4802
all 6459
all 6460
imp 6461 5628
imp 6462 89
imp 6463 89
imp 485 6464
imp 6465 89
imp 6466 89
all 6467
imp 6468 89
imp 6469 89
all 6470
imp 6471 89
= 2790 4075
imp 6473 89
imp 2788 6474
imp 6475 89
imp 6476 89
all 6477
imp 6478 89
imp 2784 6479
imp 6480 89
imp 2780 6481
imp 6482 89
imp 6483 5378
imp 6472 6484
all 6485
all 6486
all 6487
all 6488
all 6489
all 6490
all 6491
imp 5642 3677
imp 6493 89
imp 6494 89
imp 485 6495
imp 6496 89
imp 6497 89
all 6498
imp 6499 89
imp 6500 89
all 6501
imp 6502 89
imp 6503 3479
all 6504
imp 3658 510
all 6506
all 6507
imp 6508 3677
imp 6509 89
imp 6510 89
imp 485 6511
imp 6512 89
imp 6513 89
all 6514
imp 6515 89
imp 6516 89
all 6517
imp 6518 89
imp 6519 2612
all 6520
imp 5642 5628
imp 6522 89
imp 6523 89
imp 485 6524
imp 6525 89
imp 6526 89
all 6527
imp 6528 89
imp 6529 89
all 6530
imp 6531 89
imp 3596 5404
imp 6533 89
imp 6534 89
all 6535
imp 6536 89
imp 5410 3536
imp 2608 6538
imp 6539 89
imp 6537 6540
imp 6541 89
imp 6542 89
imp 5402 6543
imp 6544 89
imp 6545 89
imp 3582 6546
imp 6547 89
imp 6548 89
all 6549
imp 6550 89
imp 3486 6551
imp 6552 3618
imp 6553 89
imp 3634 5439
imp 6554 6555
imp 3581 6556
imp 3570 6557
imp 3556 6558
imp 5400 6559
imp 6532 6560
all 6561
all 6562
all 6563
all 6564
all 6565
all 6566
all 6567
all 6568
imp 6521 6569
imp 3189 6570
imp 6519 901
all 6572
imp 6532 3640
all 6574
all 6575
all 6576
all 6577
all 6578
all 6579
all 6580
all 6581
imp 6573 6582
imp 3189 6583
all 6584
spec 3653 51 5455
spec 6585 627 6586
spec 6571 575 6587
mp 3233 6588 5455
= 261 3663
imp 6590 89
all 6591
imp 6592 89
+ 3668 142
= 17 6594
imp 6595 89
all 6596
imp 6597 89
imp 6598 89
imp 6593 6599
imp 6600 89
imp 6601 89
imp 5792 6602
imp 6603 89
imp 6604 89
imp 485 6605
imp 6606 89
imp 6607 89
all 6608
imp 6609 89
imp 6610 89
all 6611
imp 6612 89
imp 5792 3677
imp 6614 89
imp 6615 89
imp 485 6616
imp 6617 89
imp 6618 89
all 6619
imp 6620 89
imp 6621 89
all 6622
imp 6623 89
imp 6624 119
imp 6613 6625
imp 5927 6602
imp 6627 89
imp 6628 89
imp 485 6629
imp 6630 89
imp 6631 89
all 6632
imp 6633 89
imp 6634 89
all 6635
imp 6636 89
imp 5927 3677
imp 6638 89
imp 6639 89
imp 485 6640
imp 6641 89
imp 6642 89
all 6643
imp 6644 89
imp 6645 89
all 6646
imp 6647 89
imp 6648 119
imp 6637 6649
all 6650
imp 4464 662
imp 6652 89
imp 6653 89
imp 485 6654
imp 6655 89
imp 6656 89
all 6657
imp 6658 89
imp 6659 89
all 6660
imp 6661 89
imp 6662 119
imp 4475 6663
all 6664
all 6665
spec 1417 627 5455
spec 6666 51 6667
spec 6651 1 6668
spec 6626 627 6669
mp 6503 6670 5455
spec 3688 627 5455
mp 5666 6671 6672
refl 1
law 6674
subst 3183 1 627 6673 6675
subst 2612 627 1 6676 5455
intro 6677
gen 6678
mp 6505 6589 6679
spec 6492 575 6680
spec 6458 490 6681
spec 6382 262 6682
spec 6276 142 6683
spec 6177 127 6684
spec 6076 17 6685
spec 5924 5 6686
spec 5789 1 6687
spec 3688 575 5455
mp 5639 6688 6689
mp 3700 6690 5455
mp 3722 6691 5455
mp 3309 6692 5455
mp 3581 6693 5455
mp 3748 6694 5455
mp 3375 6695 5455
mp 3759 6696 5455
intro 6697
intro 6698
intro 6699
intro 6700
intro 6701
intro 6702
intro 6703
gen 6704
gen 6705
gen 6706
gen 6707
gen 6708
gen 6709
gen 6710
intro 6711
intro 6712
gen 6713
gen 6714
mp 3777 5612 6715
intro 6716
spec 56 1 5455
* 127 142
s 6719
+ 6720 1
= 6721 3663
imp 6722 89
all 6723
imp 6724 89
+ 3668 6719
= 17 6726
imp 6727 89
all 6728
imp 6729 89
imp 6730 89
imp 6725 6731
imp 6732 89
imp 6733 89
imp 6508 6734
imp 6735 89
imp 6736 89
imp 485 6737
imp 6738 89
imp 6739 89
all 6740
imp 6741 89
imp 6742 89
all 6743
imp 6744 89
imp 537 6745
spec 1153 1 5455
spec 1152 0 6747
spec 6746 51 6748
spec 769 1 5455
mp 769 6749 6750
subst 6519 55 1 6718 6751
gen 6752
mp 3689 6717 6753
intro 6754
= 1089 4191
= 365 2789
imp 6757 89
imp 364 6758
imp 6759 89
imp 6760 89
all 6761
imp 6762 89
imp 689 6763
imp 6764 89
imp 1302 6765
imp 6766 89
= 2789 0
imp 6768 1244
= 64 5481
imp 6770 89
imp 3596 6771
imp 6772 89
imp 6773 89
all 6774
imp 6775 89
imp 6768 89
imp 6777 3536
imp 2608 6778
imp 6779 89
imp 6776 6780
imp 6781 89
imp 6782 89
imp 6769 6783
imp 6784 89
imp 6785 89
imp 3582 6786
imp 6787 89
imp 6788 89
all 6789
imp 6790 89
imp 3486 6791
imp 6792 3618
imp 6793 89
imp 4540 2744
all 6795
all 6796
= 4624 4563
imp 6798 89
all 6799
imp 6800 89
+ 4568 1799
= 17 6802
imp 6803 89
all 6804
imp 6805 89
imp 6806 89
imp 6801 6807
imp 6808 89
imp 6809 89
imp 6797 6810
imp 6811 89
imp 6812 89
imp 485 6813
imp 6814 89
imp 6815 89
all 6816
imp 6817 89
imp 6818 89
all 6819
imp 6820 89
= 5481 0
imp 6822 1320
= 64 5494
imp 6824 89
imp 3962 6825
imp 6826 89
imp 6827 89
all 6828
imp 6829 89
imp 6822 89
imp 6831 2702
imp 2695 6832
imp 6833 89
imp 6830 6834
imp 6835 89
imp 6836 89
imp 6823 6837
imp 6838 89
imp 6839 89
imp 3934 6840
imp 6841 89
imp 6842 89
all 6843
imp 6844 89
imp 2619 6845
imp 6846 3981
imp 6847 89
= 330 5481
imp 6849 89
imp 328 6850
imp 6851 89
imp 6852 89
all 6853
imp 6854 89
imp 324 6855
imp 6856 89
imp 320 6857
imp 6858 89
imp 1507 206
* 490 5
+ 6861 1
= 6862 627
imp 6863 89
imp 3921 6864
imp 6865 89
imp 6866 89
all 6867
imp 6868 89
imp 3917 6869
imp 6870 89
imp 6860 6871
imp 6872 89
imp 6873 119
imp 3912 6874
imp 3877 6875
imp 6859 6876
imp 4011 6877
imp 6848 6878
imp 6821 6879
imp 4785 3508
all 6881
all 6882
= 5793 4808
imp 6884 89
all 6885
imp 6886 89
+ 4813 2299
= 17 6888
imp 6889 89
all 6890
imp 6891 89
imp 6892 89
imp 6887 6893
imp 6894 89
imp 6895 89
imp 6883 6896
imp 6897 89
imp 6898 89
imp 485 6899
imp 6900 89
imp 6901 89
all 6902
imp 6903 89
imp 6904 89
all 6905
imp 6906 89
= 5494 0
imp 6908 1507
= 64 5953
imp 6910 89
imp 4232 6911
imp 6912 89
imp 6913 89
all 6914
imp 6915 89
imp 6908 89
imp 6917 4137
imp 4131 6918
imp 6919 89
imp 6916 6920
imp 6921 89
imp 6922 89
imp 6909 6923
imp 6924 89
imp 6925 89
imp 4204 6926
imp 6927 89
imp 6928 89
all 6929
imp 6930 89
imp 4063 6931
imp 6932 4254
imp 6933 89
imp 3585 3115
imp 6935 89
imp 6936 89
imp 485 6937
imp 6938 89
imp 6939 89
all 6940
imp 6941 89
imp 6942 89
all 6943
imp 6944 89
+ 289 1
= 6946 5494
imp 6947 89
imp 298 6948
imp 6949 89
imp 6950 89
all 6951
imp 6952 89
imp 849 6953
imp 6954 89
imp 1425 6955
imp 6956 89
= 261 2813
imp 6958 89
all 6959
imp 6960 89
+ 2818 142
= 17 6962
imp 6963 89
all 6964
imp 6965 89
imp 6966 89
imp 6961 6967
imp 6968 89
imp 6969 89
imp 3511 6970
imp 6971 89
imp 6972 89
imp 485 6973
imp 6974 89
imp 6975 89
all 6976
imp 6977 89
imp 6978 89
all 6979
imp 6980 89
imp 3759 306
imp 6981 6982
imp 4157 6983
imp 6957 6984
imp 6945 6985
imp 6934 6986
imp 6907 6987
all 6988
= 184 4341
imp 6990 89
all 6991
imp 6992 89
imp 6993 2651
all 6994
all 6995
* 6280 5
s 6997
= 5928 6998
imp 6999 89
all 7000
imp 7001 89
* 1 6998
+ 7003 2655
= 17 7004
imp 7005 89
all 7006
imp 7007 89
imp 7008 89
imp 7002 7009
imp 7010 89
imp 7011 89
imp 6996 7012
imp 7013 89
imp 7014 89
imp 485 7015
imp 7016 89
imp 7017 89
all 7018
imp 7019 89
imp 7020 89
all 7021
imp 7022 89
imp 4338 2779
= 5953 0
imp 7025 2779
imp 2808 4357
all 7027
all 7028
imp 7029 2827
imp 7030 89
imp 7031 89
imp 485 7032
imp 7033 89
imp 7034 89
all 7035
imp 7036 89
imp 7037 89
all 7038
imp 7039 89
= 64 2627
imp 7041 89
imp 7040 7042
imp 7043 89
imp 7044 89
all 7045
imp 7046 89
imp 7025 89
imp 7048 4386
imp 4380 7049
imp 7050 89
imp 7047 7051
imp 7052 89
imp 7053 89
imp 7026 7054
imp 7055 89
imp 7056 89
imp 7024 7057
imp 7058 89
imp 7059 89
all 7060
imp 7061 89
imp 4333 7062
imp 4402 1507
imp 7064 89
imp 7063 7065
imp 7066 89
imp 3938 2890
imp 7068 89
imp 7069 89
imp 485 7070
imp 7071 89
imp 7072 89
all 7073
imp 7074 89
imp 7075 89
all 7076
imp 7077 89
= 2910 5953
imp 7079 89
imp 2909 7080
imp 7081 89
imp 7082 89
all 7083
imp 7084 89
imp 2905 7085
imp 7086 89
imp 1798 7087
imp 7088 89
imp 4434 3339
imp 7090 89
imp 7091 89
all 7092
imp 7093 89
imp 7094 4389
imp 7095 89
imp 7096 89
imp 3323 7097
imp 7098 89
imp 7099 89
imp 4418 7100
imp 7101 89
imp 7102 89
all 7103
imp 7104 89
imp 4333 7105
imp 7106 4459
imp 7107 89
imp 4475 3388
imp 7108 7109
imp 7089 7110
imp 7078 7111
imp 7067 7112
imp 7023 7113
all 7114
all 7115
= 184 4541
imp 7117 89
all 7118
imp 7119 89
imp 7120 4091
all 7121
all 7122
* 6386 5
s 7124
= 6080 7125
imp 7126 89
all 7127
imp 7128 89
* 1 7125
+ 7130 2728
= 17 7131
imp 7132 89
all 7133
imp 7134 89
imp 7135 89
imp 7129 7136
imp 7137 89
imp 7138 89
imp 7123 7139
imp 7140 89
imp 7141 89
imp 485 7142
imp 7143 89
imp 7144 89
all 7145
imp 7146 89
imp 7147 89
all 7148
imp 7149 89
imp 4534 2778
imp 2628 2778
imp 2727 4557
all 7153
all 7154
imp 7155 3839
imp 7156 89
imp 7157 89
imp 485 7158
imp 7159 89
imp 7160 89
all 7161
imp 7162 89
imp 7163 89
all 7164
imp 7165 89
imp 7166 2686
imp 7167 89
imp 7168 89
all 7169
imp 7170 89
imp 2696 4603
imp 4597 7172
imp 7173 89
imp 7171 7174
imp 7175 89
imp 7176 89
imp 7152 7177
imp 7178 89
imp 7179 89
imp 7151 7180
imp 7181 89
imp 7182 89
all 7183
imp 7184 89
imp 4529 7185
imp 4619 2779
imp 7187 89
imp 7186 7188
imp 7189 89
imp 4208 3901
imp 7191 89
imp 7192 89
imp 485 7193
imp 7194 89
imp 7195 89
all 7196
imp 7197 89
imp 7198 89
all 7199
imp 7200 89
* 490 142
+ 7202 1
= 7203 2627
imp 7204 89
imp 3921 7205
imp 7206 89
imp 7207 89
all 7208
imp 7209 89
imp 3917 7210
imp 7211 89
imp 1508 7212
imp 7213 89
imp 4679 2940
imp 7215 89
imp 7216 89
all 7217
imp 7218 89
imp 7219 4606
imp 7220 89
imp 7221 89
imp 2924 7222
imp 7223 89
imp 7224 89
imp 4663 7225
imp 7226 89
imp 7227 89
all 7228
imp 7229 89
imp 4529 7230
imp 7231 4704
imp 7232 89
imp 2990 3387
imp 4720 7234
imp 7233 7235
imp 7214 7236
imp 7201 7237
imp 7190 7238
imp 7150 7239
all 7240
all 7241
all 7242
= 184 4786
imp 7244 89
all 7245
imp 7246 89
imp 7247 4357
all 7248
all 7249
s 4341
* 7251 5
s 7252
= 6181 7253
imp 7254 89
all 7255
imp 7256 89
* 1 7253
+ 7258 2630
= 17 7259
imp 7260 89
all 7261
imp 7262 89
imp 7263 89
imp 7257 7264
imp 7265 89
imp 7266 89
imp 7250 7267
imp 7268 89
imp 7269 89
imp 485 7270
imp 7271 89
imp 7272 89
all 7273
imp 7274 89
imp 7275 89
all 7276
imp 7277 89
imp 4779 2719
= 2684 0
imp 7280 2719
imp 4074 4802
all 7282
all 7283
imp 7284 4111
imp 7285 89
imp 7286 89
imp 485 7287
imp 7288 89
imp 7289 89
all 7290
imp 7291 89
imp 7292 89
all 7293
imp 7294 89
= 64 6307
imp 7296 89
imp 7295 7297
imp 7298 89
imp 7299 89
all 7300
imp 7301 89
imp 7280 89
imp 7303 4848
imp 4842 7304
imp 7305 89
imp 7302 7306
imp 7307 89
imp 7308 89
imp 7281 7309
imp 7310 89
imp 7311 89
imp 7279 7312
imp 7313 89
imp 7314 89
all 7315
imp 7316 89
imp 4774 7317
imp 4864 2778
imp 7319 89
imp 7318 7320
imp 7321 89
= 2873 2813
imp 7323 89
all 7324
imp 7325 89
+ 2818 575
= 17 7327
imp 7328 89
all 7329
imp 7330 89
imp 7331 89
imp 7326 7332
imp 7333 89
imp 7334 89
imp 7029 7335
imp 7336 89
imp 7337 89
imp 485 7338
imp 7339 89
imp 7340 89
all 7341
imp 7342 89
imp 7343 89
all 7344
imp 7345 89
= 2910 2684
imp 7347 89
imp 2909 7348
imp 7349 89
imp 7350 89
all 7351
imp 7352 89
imp 2905 7353
imp 7354 89
imp 1798 7355
imp 7356 89
imp 4909 2840
imp 7358 89
imp 7359 89
all 7360
imp 7361 89
imp 7362 4851
imp 7363 89
imp 7364 89
imp 6017 7365
imp 7366 89
imp 7367 89
imp 4893 7368
imp 7369 89
imp 7370 89
all 7371
imp 7372 89
imp 4774 7373
imp 7374 4934
imp 7375 89
imp 4291 3387
imp 4950 7377
imp 7376 7378
imp 7357 7379
imp 7346 7380
imp 7322 7381
imp 7278 7382
all 7383
all 7384
all 7385
all 7386
= 184 5013
imp 7388 89
all 7389
imp 7390 89
imp 7391 4557
all 7392
all 7393
s 4541
* 7395 5
s 7396
= 6281 7397
imp 7398 89
all 7399
imp 7400 89
* 1 7397
+ 7402 2635
= 17 7403
imp 7404 89
all 7405
imp 7406 89
imp 7407 89
imp 7401 7408
imp 7409 89
imp 7410 89
imp 7394 7411
imp 7412 89
imp 7413 89
imp 485 7414
imp 7415 89
imp 7416 89
all 7417
imp 7418 89
imp 7419 89
all 7420
imp 7421 89
= 6307 0
imp 7423 2779
* 2630 2728
= 64 7425
imp 7426 89
imp 5043 7427
imp 7428 89
imp 7429 89
all 7430
imp 7431 89
imp 7423 89
imp 7433 5058
imp 5052 7434
imp 7435 89
imp 7432 7436
imp 7437 89
imp 7438 89
imp 7424 7439
imp 7440 89
imp 7441 89
imp 5011 7442
imp 7443 89
imp 7444 89
all 7445
imp 7446 89
imp 5005 7447
imp 7448 5076
imp 7449 89
= 2910 6307
imp 7451 89
imp 2909 7452
imp 7453 89
imp 7454 89
all 7455
imp 7456 89
imp 2905 7457
imp 7458 89
imp 1798 7459
imp 7460 89
imp 5120 4436
imp 7462 89
imp 7463 89
all 7464
imp 7465 89
imp 7466 5061
imp 7467 89
imp 7468 89
imp 4420 7469
imp 7470 89
imp 7471 89
imp 5104 7472
imp 7473 89
imp 7474 89
all 7475
imp 7476 89
imp 5005 7477
imp 7478 5145
imp 7479 89
imp 5161 6167
imp 7480 7481
imp 7461 7482
imp 5092 7483
imp 7450 7484
imp 7422 7485
all 7486
all 7487
all 7488
all 7489
all 7490
= 184 5224
imp 7492 89
all 7493
imp 7494 89
imp 7495 4802
all 7496
all 7497
s 4786
* 7499 5
s 7500
= 3194 7501
imp 7502 89
all 7503
imp 7504 89
* 1 7501
+ 7506 1089
= 17 7507
imp 7508 89
all 7509
imp 7510 89
imp 7511 89
imp 7505 7512
imp 7513 89
imp 7514 89
imp 7498 7515
imp 7516 89
imp 7517 89
imp 485 7518
imp 7519 89
imp 7520 89
all 7521
imp 7522 89
imp 7523 89
all 7524
imp 7525 89
* 575 2728
= 7527 0
imp 7528 2779
* 627 2630
= 64 7530
imp 7531 89
imp 5254 7532
imp 7533 89
imp 7534 89
all 7535
imp 7536 89
imp 7528 89
imp 7538 5269
imp 5263 7539
imp 7540 89
imp 7537 7541
imp 7542 89
imp 7543 89
imp 7529 7544
imp 7545 89
imp 7546 89
imp 5223 7547
imp 7548 89
imp 7549 89
all 7550
imp 7551 89
imp 5217 7552
imp 7553 5287
imp 7554 89
= 2910 7527
imp 7556 89
imp 2909 7557
imp 7558 89
imp 7559 89
all 7560
imp 7561 89
imp 2905 7562
imp 7563 89
imp 1798 7564
imp 7565 89
imp 5320 4681
imp 7567 89
imp 7568 89
all 7569
imp 7570 89
imp 4687 5269
imp 5263 7572
imp 7573 89
imp 7571 7574
imp 7575 89
imp 7576 89
imp 4665 7577
imp 7578 89
imp 7579 89
imp 5304 7580
imp 7581 89
imp 7582 89
all 7583
imp 7584 89
imp 5217 7585
imp 7586 5345
imp 7587 89
imp 5361 4732
imp 7588 7589
imp 7566 7590
imp 5303 7591
imp 7555 7592
imp 7526 7593
all 7594
all 7595
all 7596
all 7597
all 7598
all 7599
v n23
= 184 7601
imp 7602 89
all 7603
imp 7604 89
imp 7605 2315
all 7606
all 7607
s 5013
* 7609 5
s 7610
= 3194 7611
imp 7612 89
all 7613
imp 7614 89
* 1 7611
+ 7616 1089
= 17 7617
imp 7618 89
all 7619
imp 7620 89
imp 7621 89
imp 7615 7622
imp 7623 89
imp 7624 89
imp 7608 7625
imp 7626 89
imp 7627 89
imp 485 7628
imp 7629 89
imp 7630 89
all 7631
imp 7632 89
imp 7633 89
all 7634
imp 7635 89
* 575 2630
= 7637 0
imp 7638 2779
* 627 2635
= 64 7640
imp 7641 89
imp 3256 7642
imp 7643 89
imp 7644 89
all 7645
imp 7646 89
imp 7638 89
imp 7648 3275
imp 3268 7649
imp 7650 89
imp 7647 7651
imp 7652 89
imp 7653 89
imp 7639 7654
imp 7655 89
imp 7656 89
imp 3239 7657
imp 7658 89
imp 7659 89
all 7660
imp 7661 89
imp 3233 7662
imp 7663 3293
imp 7664 89
= 2910 7637
imp 7666 89
imp 2909 7667
imp 7668 89
imp 7669 89
all 7670
imp 7671 89
imp 2905 7672
imp 7673 89
imp 1798 7674
imp 7675 89
imp 3337 4911
imp 7677 89
imp 7678 89
all 7679
imp 7680 89
imp 4917 3275
imp 3268 7682
imp 7683 89
imp 7681 7684
imp 7685 89
imp 7686 89
imp 4895 7687
imp 7688 89
imp 7689 89
imp 3321 7690
imp 7691 89
imp 7692 89
all 7693
imp 7694 89
imp 3233 7695
imp 7696 3362
imp 7697 89
imp 3375 4962
imp 7698 7699
imp 7676 7700
imp 3309 7701
imp 7665 7702
imp 7636 7703
all 7704
all 7705
all 7706
all 7707
all 7708
all 7709
all 7710
imp 3189 7711
* 575 2635
= 7713 0
imp 7714 2779
* 627 4075
= 64 7716
imp 7717 89
imp 3256 7718
imp 7719 89
imp 7720 89
all 7721
imp 7722 89
imp 7714 89
imp 7724 3275
imp 3268 7725
imp 7726 89
imp 7723 7727
imp 7728 89
imp 7729 89
imp 7715 7730
imp 7731 89
imp 7732 89
imp 3239 7733
imp 7734 89
imp 7735 89
all 7736
imp 7737 89
imp 3233 7738
imp 7739 3293
imp 7740 89
= 2910 7713
imp 7742 89
imp 2909 7743
imp 7744 89
imp 7745 89
all 7746
imp 7747 89
imp 2905 7748
imp 7749 89
imp 1798 7750
imp 7751 89
imp 3337 5122
imp 7753 89
imp 7754 89
all 7755
imp 7756 89
imp 5128 3275
imp 3268 7758
imp 7759 89
imp 7757 7760
imp 7761 89
imp 7762 89
imp 5106 7763
imp 7764 89
imp 7765 89
imp 3321 7766
imp 7767 89
imp 7768 89
all 7769
imp 7770 89
imp 3233 7771
imp 7772 3362
imp 7773 89
imp 3375 5173
imp 7774 7775
imp 7752 7776
imp 3309 7777
imp 7741 7778
imp 3218 7779
all 7780
all 7781
all 7782
all 7783
all 7784
all 7785
all 7786
imp 3189 7787
all 7788
spec 3404 490 5455
spec 7789 1426 7790
spec 7712 627 7791
mp 3486 7792 5455
spec 7600 575 7793
spec 7491 17 7794
spec 7387 5 7795
spec 7243 1 7796
spec 7116 262 7797
spec 6989 142 7798
spec 6880 127 7799
mp 3464 7800 5455
imp 319 1320
= 64 17
imp 7803 89
imp 3962 7804
imp 7805 89
imp 7806 89
all 7807
imp 7808 89
imp 2471 2702
imp 2695 7810
imp 7811 89
imp 7809 7812
imp 7813 89
imp 7814 89
imp 7802 7815
imp 7816 89
imp 7817 89
imp 3934 7818
imp 7819 89
imp 7820 89
all 7821
imp 7822 89
imp 2619 7823
imp 7824 3981
imp 7825 89
subst 7826 1089 4191 5455 5455
mp 6794 7801 7827
mp 3634 7828 5455
= 330 5
imp 7830 89
imp 328 7831
imp 7832 89
imp 7833 89
all 7834
imp 7835 89
imp 324 7836
imp 7837 89
imp 320 7838
imp 7839 89
subst 7840 1089 4191 5455 5455
mp 6767 7829 7841
mp 3556 7842 5455
mp 3570 7843 5455
mp 3581 7844 5455
subst 3183 1 127 7845 6675
intro 7846
* 627 1
= 7848 1426
imp 7849 89
all 7850
imp 6797 4577
imp 7852 89
imp 7853 89
imp 485 7854
imp 7855 89
imp 7856 89
all 7857
imp 7858 89
imp 7859 89
all 7860
imp 7861 89
imp 7862 2612
spec 7863 575 5455
mp 3464 7864 5455
= 1426 2789
= 1799 1
* 1089 5
= 7868 3270
imp 2719 206
+ 7868 1
= 7871 1799
imp 7872 89
imp 3786 7873
imp 7874 89
imp 7875 89
all 7876
imp 7877 89
imp 3782 7878
imp 7879 89
imp 7870 7880
imp 7881 89
= 5482 1799
imp 7883 89
imp 3786 7884
imp 7885 89
imp 7886 89
all 7887
imp 7888 89
imp 3782 7889
imp 7890 89
imp 3823 7891
imp 7892 89
= 5495 2299
imp 7894 89
imp 3808 7895
imp 7896 89
imp 7897 89
all 7898
imp 7899 89
imp 3804 7900
imp 7901 89
imp 4070 7902
imp 7903 89
= 5509 2299
imp 7905 89
imp 3808 7906
imp 7907 89
imp 7908 89
all 7909
imp 7910 89
imp 3804 7911
imp 7912 89
imp 5507 7913
imp 7914 89
imp 7915 5521
imp 7904 7916
= 5526 2655
imp 7918 89
imp 4039 7919
imp 7920 89
imp 7921 89
all 7922
imp 7923 89
imp 4035 7924
imp 7925 89
imp 5524 7926
imp 7927 89
= 5540 2655
imp 7929 89
imp 4039 7930
imp 7931 89
imp 7932 89
all 7933
imp 7934 89
imp 4035 7935
imp 7936 89
imp 5538 7937
imp 7938 89
imp 7939 119
imp 7928 7940
all 7941
= 330 2728
imp 7943 89
imp 328 7944
imp 7945 89
imp 7946 89
all 7947
imp 7948 89
imp 324 7949
imp 7950 89
imp 320 7951
imp 7952 89
= 343 2728
imp 7954 89
imp 328 7955
imp 7956 89
imp 7957 89
all 7958
imp 7959 89
imp 324 7960
imp 7961 89
imp 342 7962
imp 7963 89
imp 7964 119
imp 7953 7965
all 7966
all 7967
spec 359 1426 5455
spec 7968 627 7969
spec 7942 575 7970
spec 7917 1 7971
mp 7893 7972 5455
+ 7848 0
= 7974 1426
imp 7975 89
imp 3782 7976
imp 7977 89
imp 2625 319
* 1426 17
+ 7980 1
= 7981 2299
imp 7982 89
imp 3808 7983
imp 7984 89
imp 7985 89
all 7986
imp 7987 89
imp 3804 7988
imp 7989 89
imp 7979 7990
imp 7991 89
imp 7875 7992
imp 7908 7928
all 7994
imp 4479 7953
all 7996
all 7997
spec 373 1426 5455
spec 7998 627 7999
spec 7995 1 8000
spec 7993 0 8001
imp 6883 4822
imp 8003 89
imp 8004 89
imp 485 8005
imp 8006 89
imp 8007 89
all 8008
imp 8009 89
imp 8010 89
all 8011
imp 8012 89
imp 8013 250
imp 701 2651
all 8015
all 8016
imp 8017 719
imp 8018 89
imp 8019 89
imp 485 8020
imp 8021 89
imp 8022 89
all 8023
imp 8024 89
imp 8025 89
all 8026
imp 8027 89
imp 8028 250
all 8029
spec 734 1089 5455
= 246 469
imp 8032 89
all 8033
imp 8034 89
imp 3182 250
imp 8035 8036
imp 123 250
imp 689 8038
all 8039
spec 140 51 5455
spec 8040 469 8041
spec 8037 1089 8042
spec 117 51 5455
mp 8035 8043 8044
mp 2608 5455 5455
intro 8046
intro 8047
mp 2618 5455 8048
intro 8049
dne 8050
mp 2608 8045 8051
mp 3804 8031 8052
spec 8030 1799 8053
spec 8014 627 8054
mp 6821 8055 5455
mp 3782 5455 8056
+ 7868 0
= 8058 1
* 1 627
= 1 7868
* 1 1089
= 3270 8062
spec 66 627 5455
spec 8063 1 8064
refl 7848
law 8066
subst 8061 7848 8060 8065 8067
+ 8060 0
add0 8060
law 8070
+ 1 0
= 8058 8072
refl 7974
law 8074
subst 8073 7848 8060 8065 8075
subst 8059 8069 8060 8071 8076
subst 8059 8060 7848 8068 8077
subst 8059 7848 1426 5455 8078
mp 7975 8057 8079
intro 8080
mp 7978 8002 8081
mp 7882 7973 8082
refl 575
law 8084
subst 3227 575 1 8083 8085
subst 7869 1 575 8086 8067
subst 8061 7848 1426 5455 8067
subst 7867 7848 2789 8087 8088
mp 7866 5455 8089
intro 8090
gen 8091
mp 7851 7865 8092
intro 8093
dne 8094
mp 6756 7847 8095
intro 8096
intro 8097
intro 8098
intro 8099
intro 8100
intro 8101
intro 8102
intro 8103
gen 8104
gen 8105
gen 8106
gen 8107
gen 8108
gen 8109
gen 8110
gen 8111
intro 8112
intro 8113
gen 8114
gen 8115
gen 8116
mp 3654 6755 8117
intro 8118
imp 3491 319
imp 2719 319
imp 6055 662
imp 8122 89
imp 8123 89
imp 485 8124
imp 8125 89
imp 8126 89
all 8127
imp 8128 89
imp 8129 89
all 8130
imp 8131 89
imp 8132 3852
imp 8133 89
imp 8134 89
all 8135
imp 8136 89
imp 8137 5689
imp 8138 89
imp 8139 89
imp 8121 8140
imp 8141 89
imp 8142 89
imp 8120 8143
imp 8144 89
imp 8145 89
all 8146
imp 8147 89
imp 3486 8148
imp 3552 206
imp 8150 89
imp 8149 8151
imp 8152 89
imp 8153 89
all 8154
imp 673 3725
imp 8156 89
imp 8157 89
all 8158
imp 8159 89
imp 3731 1262
imp 1256 8161
imp 8162 89
imp 8160 8163
imp 8164 89
imp 8165 89
imp 7979 8166
imp 8167 89
imp 8168 89
imp 1243 8169
imp 8170 89
imp 8171 89
all 8172
imp 8173 89
imp 1238 8174
imp 8175 1280
imp 8176 89
imp 8177 89
all 8178
imp 8179 89
spec 1286 490 5455
spec 8180 575 8181
= 142 5
imp 701 2744
all 8184
all 8185
imp 8186 719
imp 8187 89
imp 8188 89
imp 485 8189
imp 8190 89
imp 8191 89
all 8192
imp 8193 89
imp 8194 89
all 8195
imp 8196 89
imp 8197 89
all 8198
imp 701 3508
all 8200
all 8201
imp 8202 719
imp 8203 89
imp 8204 89
imp 485 8205
imp 8206 89
imp 8207 89
all 8208
imp 8209 89
imp 8210 89
all 8211
imp 8212 89
imp 8213 89
all 8214
imp 8215 89
spec 1291 627 5455
spec 8216 1 8217
= 262 17
imp 3386 89
all 8220
imp 2990 89
all 8222
imp 8223 89
spec 1310 627 5455
spec 8224 1 8225
= 490 127
= 575 1
* 1 142
= 8229 142
imp 6031 3339
imp 8231 89
imp 8232 89
all 8233
imp 8234 89
imp 8235 5988
imp 8236 89
imp 8237 89
imp 3323 8238
imp 8239 89
imp 8240 89
imp 6016 8241
imp 8242 89
imp 8243 89
all 8244
imp 8245 89
imp 4063 8246
imp 8247 6050
imp 8248 89
imp 4540 3508
all 8250
all 8251
= 5793 4563
imp 8253 89
all 8254
imp 8255 89
+ 4568 2299
= 17 8257
imp 8258 89
all 8259
imp 8260 89
imp 8261 89
imp 8256 8262
imp 8263 89
imp 8264 89
imp 8252 8265
imp 8266 89
imp 8267 89
imp 485 8268
imp 8269 89
imp 8270 89
all 8271
imp 8272 89
imp 8273 89
all 8274
imp 8275 89
imp 4785 2651
all 8277
all 8278
= 5928 4808
imp 8280 89
all 8281
imp 8282 89
+ 4813 2655
= 17 8284
imp 8285 89
all 8286
imp 8287 89
imp 8288 89
imp 8283 8289
imp 8290 89
imp 8291 89
imp 8279 8292
imp 8293 89
imp 8294 89
imp 485 8295
imp 8296 89
imp 8297 89
all 8298
imp 8299 89
imp 8300 89
all 8301
imp 8302 89
imp 4338 1320
imp 6361 3951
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
imp 8315 2940
imp 8316 89
imp 8317 89
all 8318
imp 8319 89
imp 8320 6139
imp 8321 89
imp 8322 89
imp 3935 8323
imp 8324 89
imp 8325 89
imp 8304 8326
imp 8327 89
imp 8328 89
all 8329
imp 8330 89
imp 4333 8331
imp 4402 1244
imp 8333 89
imp 8332 8334
imp 8335 89
imp 1325 2651
all 8337
all 8338
imp 8339 4000
imp 8340 89
imp 8341 89
imp 485 8342
imp 8343 89
imp 8344 89
all 8345
imp 8346 89
imp 8347 89
all 8348
imp 8349 89
imp 4022 538
imp 8350 8351
imp 8336 8352
imp 8303 8353
imp 6993 4091
all 8355
all 8356
= 6080 6998
imp 8358 89
all 8359
imp 8360 89
+ 7003 2728
= 17 8362
imp 8363 89
all 8364
imp 8365 89
imp 8366 89
imp 8361 8367
imp 8368 89
imp 8369 89
imp 8357 8370
imp 8371 89
imp 8372 89
imp 485 8373
imp 8374 89
imp 8375 89
all 8376
imp 8377 89
imp 8378 89
all 8379
imp 8380 89
imp 4534 1507
imp 3881 4557
all 8383
all 8384
imp 8385 4221
imp 8386 89
imp 8387 89
imp 485 8388
imp 8389 89
imp 8390 89
all 8391
imp 8392 89
imp 8393 89
all 8394
imp 8395 89
imp 8396 2840
imp 8397 89
imp 8398 89
all 8399
imp 8400 89
imp 8401 6240
imp 8402 89
imp 8403 89
imp 4205 8404
imp 8405 89
imp 8406 89
imp 8382 8407
imp 8408 89
imp 8409 89
all 8410
imp 8411 89
imp 4529 8412
imp 4619 1320
imp 8414 89
imp 8413 8415
imp 8416 89
imp 6020 4269
imp 8418 89
imp 8419 89
imp 485 8420
imp 8421 89
imp 8422 89
all 8423
imp 8424 89
imp 8425 89
all 8426
imp 8427 89
imp 4291 538
imp 8428 8429
imp 8417 8430
imp 8381 8431
all 8432
imp 7120 4357
all 8434
all 8435
= 6181 7125
imp 8437 89
all 8438
imp 8439 89
+ 7130 2630
= 17 8441
imp 8442 89
all 8443
imp 8444 89
imp 8445 89
imp 8440 8446
imp 8447 89
imp 8448 89
imp 8436 8449
imp 8450 89
imp 8451 89
imp 485 8452
imp 8453 89
imp 8454 89
all 8455
imp 8456 89
imp 8457 89
all 8458
imp 8459 89
imp 4909 4436
imp 8461 89
imp 8462 89
all 8463
imp 8464 89
imp 8465 6342
imp 8466 89
imp 8467 89
imp 4420 8468
imp 8469 89
imp 8470 89
imp 4893 8471
imp 8472 89
imp 8473 89
all 8474
imp 8475 89
imp 4774 8476
imp 8477 4934
imp 8478 89
imp 4486 538
imp 4950 8480
imp 8479 8481
imp 8460 8482
all 8483
all 8484
imp 7247 4557
all 8486
all 8487
= 3102 7253
imp 8489 89
all 8490
imp 8491 89
+ 7258 490
= 17 8493
imp 8494 89
all 8495
imp 8496 89
imp 8497 89
imp 8492 8498
imp 8499 89
imp 8500 89
imp 8488 8501
imp 8502 89
imp 8503 89
imp 485 8504
imp 8505 89
imp 8506 89
all 8507
imp 8508 89
imp 8509 89
all 8510
imp 8511 89
imp 5120 1357
imp 8513 89
imp 8514 89
all 8515
imp 8516 89
imp 1363 5058
imp 5052 8518
imp 8519 89
imp 8517 8520
imp 8521 89
imp 8522 89
imp 1798 8523
imp 8524 89
imp 8525 89
imp 5104 8526
imp 8527 89
imp 8528 89
all 8529
imp 8530 89
imp 5005 8531
imp 8532 5145
imp 8533 89
imp 5161 3168
imp 8534 8535
imp 8512 8536
all 8537
all 8538
all 8539
imp 4898 3115
imp 8541 89
imp 8542 89
imp 485 8543
imp 8544 89
imp 8545 89
all 8546
imp 8547 89
imp 8548 89
all 8549
imp 8550 89
imp 5320 1357
imp 8552 89
imp 8553 89
all 8554
imp 8555 89
imp 1363 5269
imp 5263 8557
imp 8558 89
imp 8556 8559
imp 8560 89
imp 8561 89
imp 1798 8562
imp 8563 89
imp 8564 89
imp 5304 8565
imp 8566 89
imp 8567 89
all 8568
imp 8569 89
imp 5217 8570
imp 8571 5345
imp 8572 89
imp 5361 3168
imp 8573 8574
imp 8551 8575
all 8576
all 8577
all 8578
all 8579
imp 4333 8580
spec 3177 1426 5455
spec 8581 1799 8582
mp 4063 8583 5455
spec 8540 1089 8584
spec 8485 17 8585
spec 8433 5 8586
spec 8354 1 8587
mp 8276 8588 5455
mp 8249 8589 5455
mp 6066 8590 5455
mp 3386 8591 5455
subst 3183 1 51 8592 6675
spec 56 127 5455
subst 8230 51 1 8593 8594
imp 5724 2890
imp 8596 89
imp 8597 89
imp 485 8598
imp 8599 89
imp 8600 89
all 8601
imp 8602 89
imp 8603 89
all 8604
imp 8605 89
imp 4068 2779
imp 2808 4091
all 8608
all 8609
imp 8610 2827
imp 8611 89
imp 8612 89
imp 485 8613
imp 8614 89
imp 8615 89
all 8616
imp 8617 89
imp 8618 89
all 8619
imp 8620 89
imp 8621 4436
imp 8622 89
imp 8623 89
all 8624
imp 8625 89
imp 4442 4137
imp 4131 8627
imp 8628 89
imp 8626 8629
imp 8630 89
imp 8631 89
imp 5012 8632
imp 8633 89
imp 8634 89
imp 8607 8635
imp 8636 89
imp 8637 89
all 8638
imp 8639 89
imp 4063 8640
imp 4153 1507
imp 8642 89
imp 8641 8643
imp 8644 89
* 1426 2655
= 2790 8646
imp 8647 89
imp 2788 8648
imp 8649 89
imp 8650 89
all 8651
imp 8652 89
imp 2784 8653
imp 8654 89
imp 2780 8655
imp 8656 89
= 8646 0
imp 8658 2625
* 1799 2728
= 64 8660
imp 8661 89
imp 5980 8662
imp 8663 89
imp 8664 89
all 8665
imp 8666 89
imp 8658 89
imp 8668 4137
imp 4131 8669
imp 8670 89
imp 8667 8671
imp 8672 89
imp 8673 89
imp 8659 8674
imp 8675 89
imp 8676 89
imp 5966 8677
imp 8678 89
imp 8679 89
all 8680
imp 8681 89
imp 4063 8682
imp 8683 6002
imp 8684 89
= 8660 0
imp 8686 3322
* 2299 2630
= 64 8688
imp 8689 89
imp 6131 8690
imp 8691 89
imp 8692 89
all 8693
imp 8694 89
imp 8686 89
imp 8696 4386
imp 4380 8697
imp 8698 89
imp 8695 8699
imp 8700 89
imp 8701 89
imp 8687 8702
imp 8703 89
imp 8704 89
imp 6117 8705
imp 8706 89
imp 8707 89
all 8708
imp 8709 89
imp 4333 8710
imp 8711 6153
imp 8712 89
= 5482 8660
imp 8714 89
imp 3786 8715
imp 8716 89
imp 8717 89
all 8718
imp 8719 89
imp 3782 8720
imp 8721 89
imp 3823 8722
imp 8723 89
= 330 1799
imp 8725 89
imp 328 8726
imp 8727 89
imp 8728 89
all 8729
imp 8730 89
imp 324 8731
imp 8732 89
imp 320 8733
imp 8734 89
imp 4338 2778
imp 4664 2778
imp 2727 4357
all 8738
all 8739
imp 8740 3839
imp 8741 89
imp 8742 89
imp 485 8743
imp 8744 89
imp 8745 89
all 8746
imp 8747 89
imp 8748 89
all 8749
imp 8750 89
imp 8751 4681
imp 8752 89
imp 8753 89
all 8754
imp 8755 89
imp 4687 4386
imp 4380 8757
imp 8758 89
imp 8756 8759
imp 8760 89
imp 8761 89
imp 8737 8762
imp 8763 89
imp 8764 89
imp 8736 8765
imp 8766 89
imp 8767 89
all 8768
imp 8769 89
imp 4333 8770
imp 4402 2779
imp 8772 89
imp 8771 8773
imp 8774 89
imp 5872 3901
imp 8776 89
imp 8777 89
imp 485 8778
imp 8779 89
imp 8780 89
all 8781
imp 8782 89
imp 8783 89
all 8784
imp 8785 89
= 6862 2728
imp 8787 89
imp 3921 8788
imp 8789 89
imp 8790 89
all 8791
imp 8792 89
imp 3917 8793
imp 8794 89
imp 6860 8795
imp 8796 89
= 575 59
imp 8797 8798
imp 8786 8799
imp 8775 8800
imp 8735 8801
imp 8350 8802
imp 8336 8803
imp 8724 8804
imp 6166 8805
imp 8713 8806
= 8688 0
imp 8808 2923
* 2655 2635
= 64 8810
imp 8811 89
imp 6232 8812
imp 8813 89
imp 8814 89
all 8815
imp 8816 89
imp 8808 89
imp 8818 4603
imp 4597 8819
imp 8820 89
imp 8817 8821
imp 8822 89
imp 8823 89
imp 8809 8824
imp 8825 89
imp 8826 89
imp 6218 8827
imp 8828 89
imp 8829 89
all 8830
imp 8831 89
imp 4529 8832
imp 8833 6254
imp 8834 89
= 5793 2658
imp 8836 89
all 8837
imp 8838 89
+ 2663 2299
= 17 8840
imp 8841 89
all 8842
imp 8843 89
imp 8844 89
imp 8839 8845
imp 8846 89
imp 8847 89
imp 5969 8848
imp 8849 89
imp 8850 89
imp 485 8851
imp 8852 89
imp 8853 89
all 8854
imp 8855 89
imp 8856 89
all 8857
imp 8858 89
= 5495 8688
imp 8860 89
imp 3808 8861
imp 8862 89
imp 8863 89
all 8864
imp 8865 89
imp 3804 8866
imp 8867 89
imp 4070 8868
imp 8869 89
imp 6020 3115
imp 8871 89
imp 8872 89
imp 485 8873
imp 8874 89
imp 8875 89
all 8876
imp 8877 89
imp 8878 89
all 8879
imp 8880 89
= 6946 2299
imp 8882 89
imp 298 8883
imp 8884 89
imp 8885 89
all 8886
imp 8887 89
imp 849 8888
imp 8889 89
imp 1425 8890
imp 8891 89
imp 4534 2719
imp 4894 2719
imp 4074 4557
all 8895
all 8896
imp 8897 4111
imp 8898 89
imp 8899 89
imp 485 8900
imp 8901 89
imp 8902 89
all 8903
imp 8904 89
imp 8905 89
all 8906
imp 8907 89
imp 8908 4911
imp 8909 89
imp 8910 89
all 8911
imp 8912 89
imp 4917 4603
imp 4597 8914
imp 8915 89
imp 8913 8916
imp 8917 89
imp 8918 89
imp 8894 8919
imp 8920 89
imp 8921 89
imp 8893 8922
imp 8923 89
imp 8924 89
all 8925
imp 8926 89
imp 4529 8927
imp 4619 2778
imp 8929 89
imp 8928 8930
imp 8931 89
imp 8610 6970
imp 8933 89
imp 8934 89
imp 485 8935
imp 8936 89
imp 8937 89
all 8938
imp 8939 89
imp 8940 89
all 8941
imp 8942 89
= 627 70
imp 4961 8944
imp 8943 8945
imp 8932 8946
imp 8892 8947
imp 8881 8948
imp 8417 8949
imp 8870 8950
imp 8859 8951
imp 8835 8952
all 8953
imp 4779 2803
= 8810 0
imp 8956 2803
imp 6993 4802
all 8958
all 8959
= 284 6998
imp 8961 89
all 8962
imp 8963 89
+ 7003 127
= 17 8965
imp 8966 89
all 8967
imp 8968 89
imp 8969 89
imp 8964 8970
imp 8971 89
imp 8972 89
imp 8960 8973
imp 8974 89
imp 8975 89
imp 485 8976
imp 8977 89
imp 8978 89
all 8979
imp 8980 89
imp 8981 89
all 8982
imp 8983 89
* 2728 4075
= 64 8985
imp 8986 89
imp 8984 8987
imp 8988 89
imp 8989 89
all 8990
imp 8991 89
imp 8956 89
imp 8993 4848
imp 4842 8994
imp 8995 89
imp 8992 8996
imp 8997 89
imp 8998 89
imp 8957 8999
imp 9000 89
imp 9001 89
imp 8955 9002
imp 9003 89
imp 9004 89
all 9005
imp 9006 89
imp 4774 9007
imp 4864 2923
imp 9009 89
imp 9008 9010
imp 9011 89
= 5928 4563
imp 9013 89
all 9014
imp 9015 89
+ 4568 2655
= 17 9017
imp 9018 89
all 9019
imp 9020 89
imp 9021 89
imp 9016 9022
imp 9023 89
imp 9024 89
imp 6120 9025
imp 9026 89
imp 9027 89
imp 485 9028
imp 9029 89
imp 9030 89
all 9031
imp 9032 89
imp 9033 89
all 9034
imp 9035 89
= 5954 8810
imp 9037 89
imp 4039 9038
imp 9039 89
imp 9040 89
all 9041
imp 9042 89
imp 4035 9043
imp 9044 89
imp 4340 9045
imp 9046 89
imp 4909 5122
imp 9048 89
imp 9049 89
all 9050
imp 9051 89
imp 5128 4848
imp 4842 9053
imp 9054 89
imp 9052 9055
imp 9056 89
imp 9057 89
imp 5106 9058
imp 9059 89
imp 9060 89
imp 4893 9061
imp 9062 89
imp 9063 89
all 9064
imp 9065 89
imp 4774 9066
imp 9067 4934
imp 9068 89
= 1089 788
imp 5172 9070
imp 4950 9071
imp 9069 9072
imp 5103 9073
imp 6372 9074
imp 6358 9075
imp 9047 9076
imp 9036 9077
imp 9012 9078
all 9079
all 9080
imp 5010 4419
= 8985 0
imp 9083 4419
imp 7120 5029
all 9085
all 9086
= 284 7125
imp 9088 89
all 9089
imp 9090 89
+ 7130 127
= 17 9092
imp 9093 89
all 9094
imp 9095 89
imp 9096 89
imp 9091 9097
imp 9098 89
imp 9099 89
imp 9087 9100
imp 9101 89
imp 9102 89
imp 485 9103
imp 9104 89
imp 9105 89
all 9106
imp 9107 89
imp 9108 89
all 9109
imp 9110 89
* 2630 4341
= 64 9112
imp 9113 89
imp 9111 9114
imp 9115 89
imp 9116 89
all 9117
imp 9118 89
imp 9083 89
imp 9120 5058
imp 5052 9121
imp 9122 89
imp 9119 9123
imp 9124 89
imp 9125 89
imp 9084 9126
imp 9127 89
imp 9128 89
imp 9082 9129
imp 9130 89
imp 9131 89
all 9132
imp 9133 89
imp 5005 9134
imp 5074 2803
imp 9136 89
imp 9135 9137
imp 9138 89
= 6080 4808
imp 9140 89
all 9141
imp 9142 89
+ 4813 2728
= 17 9144
imp 9145 89
all 9146
imp 9147 89
imp 9148 89
imp 9143 9149
imp 9150 89
imp 9151 89
imp 6221 9152
imp 9153 89
imp 9154 89
imp 485 9155
imp 9156 89
imp 9157 89
all 9158
imp 9159 89
imp 9160 89
all 9161
imp 9162 89
= 6105 8985
imp 9164 89
imp 4309 9165
imp 9166 89
imp 9167 89
all 9168
imp 9169 89
imp 4305 9170
imp 9171 89
imp 4536 9172
imp 9173 89
imp 5010 2778
imp 2727 5029
all 9176
all 9177
imp 9178 3839
imp 9179 89
imp 9180 89
imp 485 9181
imp 9182 89
imp 9183 89
all 9184
imp 9185 89
imp 9186 89
all 9187
imp 9188 89
imp 9189 4681
imp 9190 89
imp 9191 89
all 9192
imp 9193 89
imp 4687 5058
imp 5052 9195
imp 9196 89
imp 9194 9197
imp 9198 89
imp 9199 89
imp 8737 9200
imp 9201 89
imp 9202 89
imp 9175 9203
imp 9204 89
imp 9205 89
all 9206
imp 9207 89
imp 5005 9208
imp 5074 2779
imp 9210 89
imp 9209 9211
imp 9212 89
imp 8385 3901
imp 9214 89
imp 9215 89
imp 485 9216
imp 9217 89
imp 9218 89
all 9219
imp 9220 89
imp 9221 89
all 9222
imp 9223 89
= 7203 2728
imp 9225 89
imp 3921 9226
imp 9227 89
imp 9228 89
all 9229
imp 9230 89
imp 3917 9231
imp 9232 89
imp 1508 9233
imp 9234 89
imp 5120 5322
imp 9236 89
imp 9237 89
all 9238
imp 9239 89
imp 5328 5058
imp 5052 9241
imp 9242 89
imp 9240 9243
imp 9244 89
imp 9245 89
imp 5306 9246
imp 9247 89
imp 9248 89
imp 5104 9249
imp 9250 89
imp 9251 89
all 9252
imp 9253 89
imp 5005 9254
imp 9255 5145
imp 9256 89
= 1426 788
imp 5372 9258
imp 5161 9259
imp 9257 9260
imp 9235 9261
imp 9224 9262
imp 9213 9263
imp 9174 9264
imp 9163 9265
imp 9139 9266
all 9267
all 9268
all 9269
imp 5222 4664
= 9112 0
imp 9272 4664
imp 7247 5240
all 9274
all 9275
= 284 7253
imp 9277 89
all 9278
imp 9279 89
+ 7258 127
= 17 9281
imp 9282 89
all 9283
imp 9284 89
imp 9285 89
imp 9280 9286
imp 9287 89
imp 9288 89
imp 9276 9289
imp 9290 89
imp 9291 89
imp 485 9292
imp 9293 89
imp 9294 89
all 9295
imp 9296 89
imp 9297 89
all 9298
imp 9299 89
* 2635 4541
= 64 9301
imp 9302 89
imp 9300 9303
imp 9304 89
imp 9305 89
all 9306
imp 9307 89
imp 9272 89
imp 9309 5269
imp 5263 9310
imp 9311 89
imp 9308 9312
imp 9313 89
imp 9314 89
imp 9273 9315
imp 9316 89
imp 9317 89
imp 9271 9318
imp 9319 89
imp 9320 89
all 9321
imp 9322 89
imp 5217 9323
imp 5285 4419
imp 9325 89
imp 9324 9326
imp 9327 89
= 6181 6998
imp 9329 89
all 9330
imp 9331 89
+ 7003 2630
= 17 9333
imp 9334 89
all 9335
imp 9336 89
imp 9337 89
imp 9332 9338
imp 9339 89
imp 9340 89
imp 8960 9341
imp 9342 89
imp 9343 89
imp 485 9344
imp 9345 89
imp 9346 89
all 9347
imp 9348 89
imp 9349 89
all 9350
imp 9351 89
= 6206 9112
imp 9353 89
imp 4505 9354
imp 9355 89
imp 9356 89
all 9357
imp 9358 89
imp 4501 9359
imp 9360 89
imp 4781 9361
imp 9362 89
imp 5222 2719
imp 4074 5240
all 9365
all 9366
imp 9367 4111
imp 9368 89
imp 9369 89
imp 485 9370
imp 9371 89
imp 9372 89
all 9373
imp 9374 89
imp 9375 89
all 9376
imp 9377 89
imp 9378 4911
imp 9379 89
imp 9380 89
all 9381
imp 9382 89
imp 4917 5269
imp 5263 9384
imp 9385 89
imp 9383 9386
imp 9387 89
imp 9388 89
imp 8894 9389
imp 9390 89
imp 9391 89
imp 9364 9392
imp 9393 89
imp 9394 89
all 9395
imp 9396 89
imp 5217 9397
imp 5285 2778
imp 9399 89
imp 9398 9400
imp 9401 89
imp 6323 7335
imp 9403 89
imp 9404 89
imp 485 9405
imp 9406 89
imp 9407 89
all 9408
imp 9409 89
imp 9410 89
all 9411
imp 9412 89
= 2910 2630
imp 9414 89
imp 2909 9415
imp 9416 89
imp 9417 89
all 9418
imp 9419 89
imp 2905 9420
imp 9421 89
imp 1798 9422
imp 9423 89
imp 5320 5404
imp 9425 89
imp 9426 89
all 9427
imp 9428 89
imp 5410 5269
imp 5263 9430
imp 9431 89
imp 9429 9432
imp 9433 89
imp 9434 89
imp 5402 9435
imp 9436 89
imp 9437 89
imp 5304 9438
imp 9439 89
imp 9440 89
all 9441
imp 9442 89
imp 5217 9443
imp 9444 5345
imp 9445 89
= 1799 788
imp 5438 9447
imp 5361 9448
imp 9446 9449
imp 9424 9450
imp 9413 9451
imp 9402 9452
imp 9363 9453
imp 9352 9454
imp 9328 9455
all 9456
all 9457
all 9458
all 9459
= 59 4341
imp 9461 89
all 9462
imp 9463 89
= 1 4075
imp 1231 9465
imp 9464 9466
all 9467
imp 9468 89
imp 5263 9469
imp 9470 89
+ 4341 1
= 9472 51
imp 9473 89
all 9474
imp 9475 89
imp 9476 4894
= 9301 0
imp 9478 4894
* 5 7601
s 9480
+ 9481 1
= 9482 496
imp 9483 89
all 9484
imp 9485 89
+ 501 9480
= 142 9487
imp 9488 89
all 9489
imp 9490 89
imp 9491 89
imp 9486 9492
imp 9493 89
imp 420 9494
imp 7391 9495
all 9496
all 9497
= 284 7397
imp 9499 89
all 9500
imp 9501 89
+ 7402 127
= 17 9503
imp 9504 89
all 9505
imp 9506 89
imp 9507 89
imp 9502 9508
imp 9509 89
imp 9510 89
imp 9498 9511
imp 9512 89
imp 9513 89
imp 485 9514
imp 9515 89
imp 9516 89
all 9517
imp 9518 89
imp 9519 89
all 9520
imp 9521 89
* 4075 4786
= 64 9523
imp 9524 89
imp 9522 9525
imp 9526 89
imp 9527 89
all 9528
imp 9529 89
= 470 4341
imp 9531 89
all 9532
imp 9533 89
imp 9478 89
* 4341 1
= 9536 5
imp 9537 89
all 9538
imp 9539 89
imp 9540 89
imp 9535 9541
imp 9534 9542
imp 9543 89
imp 9530 9544
imp 9545 89
imp 9546 89
imp 9479 9547
imp 9548 89
imp 9549 89
imp 9477 9550
imp 9551 89
imp 9552 89
all 9553
imp 9554 89
imp 9471 9555
imp 9471 89
imp 9557 4664
imp 9558 89
imp 9556 9559
imp 9560 89
= 6281 7125
imp 9562 89
all 9563
imp 9564 89
+ 7130 2635
= 17 9566
imp 9567 89
all 9568
imp 9569 89
imp 9570 89
imp 9565 9571
imp 9572 89
imp 9573 89
imp 9087 9574
imp 9575 89
imp 9576 89
imp 485 9577
imp 9578 89
imp 9579 89
all 9580
imp 9581 89
imp 9582 89
all 9583
imp 9584 89
= 6308 9301
imp 9586 89
imp 4750 9587
imp 9588 89
imp 9589 89
all 9590
imp 9591 89
imp 4746 9592
imp 9593 89
imp 6306 9594
imp 9595 89
imp 9476 2779
imp 5105 2779
imp 2808 9495
all 9599
all 9600
imp 9601 2827
imp 9602 89
imp 9603 89
imp 485 9604
imp 9605 89
imp 9606 89
all 9607
imp 9608 89
imp 9609 89
all 9610
imp 9611 89
imp 9612 5122
imp 9613 89
imp 9614 89
all 9615
imp 9616 89
imp 5128 9541
imp 9534 9618
imp 9619 89
imp 9617 9620
imp 9621 89
imp 9622 89
imp 9598 9623
imp 9624 89
imp 9625 89
imp 9597 9626
imp 9627 89
imp 9628 89
all 9629
imp 9630 89
imp 9471 9631
imp 9557 1507
imp 9633 89
imp 9632 9634
imp 9635 89
imp 2869 5029
all 9637
all 9638
imp 9639 2890
imp 9640 89
imp 9641 89
imp 485 9642
imp 9643 89
imp 9644 89
all 9645
imp 9646 89
imp 9647 89
all 9648
imp 9649 89
= 2910 2635
imp 9651 89
imp 2909 9652
imp 9653 89
imp 9654 89
all 9655
imp 9656 89
imp 2905 9657
imp 9658 89
imp 1798 9659
imp 9660 89
imp 9476 1244
= 4541 0
imp 9663 1244
imp 1512 9495
all 9665
all 9666
imp 9667 1532
imp 9668 89
imp 9669 89
imp 485 9670
imp 9671 89
imp 9672 89
all 9673
imp 9674 89
imp 9675 89
all 9676
imp 9677 89
= 64 4786
imp 9679 89
imp 9678 9680
imp 9681 89
imp 9682 89
all 9683
imp 9684 89
imp 9663 89
imp 9686 9541
imp 9534 9687
imp 9688 89
imp 9685 9689
imp 9690 89
imp 9691 89
imp 9664 9692
imp 9693 89
imp 9694 89
imp 9662 9695
imp 9696 89
imp 9697 89
all 9698
imp 9699 89
imp 9471 9700
imp 9557 318
imp 9702 89
imp 9701 9703
imp 9704 89
imp 626 5029
all 9706
all 9707
imp 9708 1401
imp 9709 89
imp 9710 89
imp 485 9711
imp 9712 89
imp 9713 89
all 9714
imp 9715 89
imp 9716 89
all 9717
imp 9718 89
= 365 4541
imp 9720 89
imp 364 9721
imp 9722 89
imp 9723 89
all 9724
imp 9725 89
imp 689 9726
imp 9727 89
imp 1302 9728
imp 9729 89
= 2299 788
imp 9730 9731
imp 9719 9732
imp 9705 9733
imp 9661 9734
imp 9650 9735
imp 9636 9736
imp 9596 9737
imp 9585 9738
imp 9561 9739
all 9740
all 9741
all 9742
all 9743
all 9744
= 59 4541
imp 9746 89
all 9747
imp 9748 89
= 1 4341
imp 1231 9750
imp 9749 9751
all 9752
imp 9753 89
imp 9534 9754
imp 9755 89
+ 4541 1
= 9757 51
imp 9758 89
all 9759
imp 9760 89
imp 9761 5105
= 9523 0
imp 9763 5105
v n24
* 5 9765
s 9766
+ 9767 1
= 9768 496
imp 9769 89
all 9770
imp 9771 89
+ 501 9766
= 142 9773
imp 9774 89
all 9775
imp 9776 89
imp 9777 89
imp 9772 9778
imp 9779 89
imp 420 9780
imp 7495 9781
all 9782
all 9783
= 284 7501
imp 9785 89
all 9786
imp 9787 89
+ 7506 127
= 17 9789
imp 9790 89
all 9791
imp 9792 89
imp 9793 89
imp 9788 9794
imp 9795 89
imp 9796 89
imp 9784 9797
imp 9798 89
imp 9799 89
imp 485 9800
imp 9801 89
imp 9802 89
all 9803
imp 9804 89
imp 9805 89
all 9806
imp 9807 89
* 4341 5013
= 64 9809
imp 9810 89
imp 9808 9811
imp 9812 89
imp 9813 89
all 9814
imp 9815 89
= 470 4541
imp 9817 89
all 9818
imp 9819 89
imp 9763 89
* 4541 1
= 9822 5
imp 9823 89
all 9824
imp 9825 89
imp 9826 89
imp 9821 9827
imp 9820 9828
imp 9829 89
imp 9816 9830
imp 9831 89
imp 9832 89
imp 9764 9833
imp 9834 89
imp 9835 89
imp 9762 9836
imp 9837 89
imp 9838 89
all 9839
imp 9840 89
imp 9756 9841
imp 9756 89
imp 9843 4894
imp 9844 89
imp 9842 9845
imp 9846 89
= 6387 7253
imp 9848 89
all 9849
imp 9850 89
+ 7258 4075
= 17 9852
imp 9853 89
all 9854
imp 9855 89
imp 9856 89
imp 9851 9857
imp 9858 89
imp 9859 89
imp 9276 9860
imp 9861 89
imp 9862 89
imp 485 9863
imp 9864 89
imp 9865 89
all 9866
imp 9867 89
imp 9868 89
all 9869
imp 9870 89
= 6414 9523
imp 9872 89
imp 4981 9873
imp 9874 89
imp 9875 89
all 9876
imp 9877 89
imp 4977 9878
imp 9879 89
imp 6412 9880
imp 9881 89
imp 9761 2779
imp 5305 2779
imp 2808 9781
all 9885
all 9886
imp 9887 2827
imp 9888 89
imp 9889 89
imp 485 9890
imp 9891 89
imp 9892 89
all 9893
imp 9894 89
imp 9895 89
all 9896
imp 9897 89
imp 9898 5322
imp 9899 89
imp 9900 89
all 9901
imp 9902 89
imp 5328 9827
imp 9820 9904
imp 9905 89
imp 9903 9906
imp 9907 89
imp 9908 89
imp 9884 9909
imp 9910 89
imp 9911 89
imp 9883 9912
imp 9913 89
imp 9914 89
all 9915
imp 9916 89
imp 9756 9917
imp 9843 1507
imp 9919 89
imp 9918 9920
imp 9921 89
imp 2869 5240
all 9923
all 9924
imp 9925 2890
imp 9926 89
imp 9927 89
imp 485 9928
imp 9929 89
imp 9930 89
all 9931
imp 9932 89
imp 9933 89
all 9934
imp 9935 89
= 2910 4075
imp 9937 89
imp 2909 9938
imp 9939 89
imp 9940 89
all 9941
imp 9942 89
imp 2905 9943
imp 9944 89
imp 1798 9945
imp 9946 89
imp 9761 1244
= 4786 0
imp 9949 1244
imp 1512 9781
all 9951
all 9952
imp 9953 1532
imp 9954 89
imp 9955 89
imp 485 9956
imp 9957 89
imp 9958 89
all 9959
imp 9960 89
imp 9961 89
all 9962
imp 9963 89
= 64 5013
imp 9965 89
imp 9964 9966
imp 9967 89
imp 9968 89
all 9969
imp 9970 89
imp 9949 89
imp 9972 9827
imp 9820 9973
imp 9974 89
imp 9971 9975
imp 9976 89
imp 9977 89
imp 9950 9978
imp 9979 89
imp 9980 89
imp 9948 9981
imp 9982 89
imp 9983 89
all 9984
imp 9985 89
imp 9756 9986
imp 9843 318
imp 9988 89
imp 9987 9989
imp 9990 89
imp 626 5240
all 9992
all 9993
imp 9994 1401
imp 9995 89
imp 9996 89
imp 485 9997
imp 9998 89
imp 9999 89
all 10000
imp 10001 89
imp 10002 89
all 10003
imp 10004 89
= 365 4786
imp 10006 89
imp 364 10007
imp 10008 89
imp 10009 89
all 10010
imp 10011 89
imp 689 10012
imp 10013 89
imp 1302 10014
imp 10015 89
imp 10016 2991
imp 10005 10017
imp 9991 10018
imp 9947 10019
imp 9936 10020
imp 9922 10021
imp 9882 10022
imp 9871 10023
imp 9847 10024
all 10025
all 10026
all 10027
all 10028
all 10029
all 10030
= 59 4786
imp 10032 89
all 10033
imp 10034 89
= 1 4541
imp 1231 10036
imp 10035 10037
all 10038
imp 10039 89
imp 9820 10040
imp 10041 89
+ 4786 1
= 10043 51
imp 10044 89
all 10045
imp 10046 89
imp 10047 5305
= 9809 0
imp 10049 5305
v n25
* 5 10051
s 10052
+ 10053 1
= 10054 496
imp 10055 89
all 10056
imp 10057 89
+ 501 10052
= 142 10059
imp 10060 89
all 10061
imp 10062 89
imp 10063 89
imp 10058 10064
imp 10065 89
imp 420 10066
imp 7605 10067
all 10068
all 10069
= 284 7611
imp 10071 89
all 10072
imp 10073 89
+ 7616 127
= 17 10075
imp 10076 89
all 10077
imp 10078 89
imp 10079 89
imp 10074 10080
imp 10081 89
imp 10082 89
imp 10070 10083
imp 10084 89
imp 10085 89
imp 485 10086
imp 10087 89
imp 10088 89
all 10089
imp 10090 89
imp 10091 89
all 10092
imp 10093 89
* 4541 5224
= 64 10095
imp 10096 89
imp 10094 10097
imp 10098 89
imp 10099 89
all 10100
imp 10101 89
= 470 4786
imp 10103 89
all 10104
imp 10105 89
imp 10049 89
* 4786 1
= 10108 5
imp 10109 89
all 10110
imp 10111 89
imp 10112 89
imp 10107 10113
imp 10106 10114
imp 10115 89
imp 10102 10116
imp 10117 89
imp 10118 89
imp 10050 10119
imp 10120 89
imp 10121 89
imp 10048 10122
imp 10123 89
imp 10124 89
all 10125
imp 10126 89
imp 10042 10127
imp 10042 89
imp 10129 5105
imp 10130 89
imp 10128 10131
imp 10132 89
= 2749 7397
imp 10134 89
all 10135
imp 10136 89
+ 7402 1426
= 17 10138
imp 10139 89
all 10140
imp 10141 89
imp 10142 89
imp 10137 10143
imp 10144 89
imp 10145 89
imp 9498 10146
imp 10147 89
imp 10148 89
imp 485 10149
imp 10150 89
imp 10151 89
all 10152
imp 10153 89
imp 10154 89
all 10155
imp 10156 89
= 2790 9809
imp 10158 89
imp 2788 10159
imp 10160 89
imp 10161 89
all 10162
imp 10163 89
imp 2784 10164
imp 10165 89
imp 2780 10166
imp 10167 89
imp 10047 2779
imp 5401 2779
imp 2808 10067
all 10171
all 10172
imp 10173 2827
imp 10174 89
imp 10175 89
imp 485 10176
imp 10177 89
imp 10178 89
all 10179
imp 10180 89
imp 10181 89
all 10182
imp 10183 89
imp 10184 5404
imp 10185 89
imp 10186 89
all 10187
imp 10188 89
imp 5410 10113
imp 10106 10190
imp 10191 89
imp 10189 10192
imp 10193 89
imp 10194 89
imp 10170 10195
imp 10196 89
imp 10197 89
imp 10169 10198
imp 10199 89
imp 10200 89
all 10201
imp 10202 89
imp 10042 10203
imp 10129 1507
imp 10205 89
imp 10204 10206
imp 10207 89
imp 2869 9495
all 10209
all 10210
imp 10211 2890
imp 10212 89
imp 10213 89
imp 485 10214
imp 10215 89
imp 10216 89
all 10217
imp 10218 89
imp 10219 89
all 10220
imp 10221 89
= 2910 4341
imp 10223 89
imp 2909 10224
imp 10225 89
imp 10226 89
all 10227
imp 10228 89
imp 2905 10229
imp 10230 89
imp 1798 10231
imp 10232 89
imp 10047 1244
= 5013 0
imp 10235 1244
imp 1512 10067
all 10237
all 10238
imp 10239 1532
imp 10240 89
imp 10241 89
imp 485 10242
imp 10243 89
imp 10244 89
all 10245
imp 10246 89
imp 10247 89
all 10248
imp 10249 89
= 64 5224
imp 10251 89
imp 10250 10252
imp 10253 89
imp 10254 89
all 10255
imp 10256 89
imp 10235 89
imp 10258 10113
imp 10106 10259
imp 10260 89
imp 10257 10261
imp 10262 89
imp 10263 89
imp 10236 10264
imp 10265 89
imp 10266 89
imp 10234 10267
imp 10268 89
imp 10269 89
all 10270
imp 10271 89
imp 10042 10272
imp 10129 318
imp 10274 89
imp 10273 10275
imp 10276 89
imp 626 9495
all 10278
all 10279
imp 10280 1401
imp 10281 89
imp 10282 89
imp 485 10283
imp 10284 89
imp 10285 89
all 10286
imp 10287 89
imp 10288 89
all 10289
imp 10290 89
= 365 5013
imp 10292 89
imp 364 10293
imp 10294 89
imp 10295 89
all 10296
imp 10297 89
imp 689 10298
imp 10299 89
imp 1302 10300
imp 10301 89
imp 10302 2991
imp 10291 10303
imp 10277 10304
imp 10233 10305
imp 10222 10306
imp 10208 10307
imp 10168 10308
imp 10157 10309
imp 10133 10310
all 10311
all 10312
all 10313
all 10314
all 10315
all 10316
all 10317
= 59 5013
imp 10319 89
all 10320
imp 10321 89
= 1 4786
imp 1231 10323
imp 10322 10324
all 10325
imp 10326 89
imp 10106 10327
imp 10328 89
+ 5013 1
= 10330 51
imp 10331 89
all 10332
imp 10333 89
imp 10334 2625
= 10095 0
imp 10336 2625
v n26
* 5 10338
s 10339
+ 10340 1
= 10341 496
imp 10342 89
all 10343
imp 10344 89
+ 501 10339
= 142 10346
imp 10347 89
all 10348
imp 10349 89
imp 10350 89
imp 10345 10351
imp 10352 89
imp 420 10353
imp 2634 10354
all 10355
all 10356
imp 10357 2672
imp 10358 89
imp 10359 89
imp 485 10360
imp 10361 89
imp 10362 89
all 10363
imp 10364 89
imp 10365 89
all 10366
imp 10367 89
* 4786 7601
= 64 10369
imp 10370 89
imp 10368 10371
imp 10372 89
imp 10373 89
all 10374
imp 10375 89
= 470 5013
imp 10377 89
all 10378
imp 10379 89
imp 10336 89
* 5013 1
= 10382 5
imp 10383 89
all 10384
imp 10385 89
imp 10386 89
imp 10381 10387
imp 10380 10388
imp 10389 89
imp 10376 10390
imp 10391 89
imp 10392 89
imp 10337 10393
imp 10394 89
imp 10395 89
imp 10335 10396
imp 10397 89
imp 10398 89
all 10399
imp 10400 89
imp 10329 10401
imp 10329 89
imp 10403 2719
imp 10404 89
imp 10402 10405
imp 10406 89
imp 2727 9781
all 10408
all 10409
imp 10410 2766
imp 10411 89
imp 10412 89
imp 485 10413
imp 10414 89
imp 10415 89
all 10416
imp 10417 89
imp 10418 89
all 10419
imp 10420 89
= 2790 10095
imp 10422 89
imp 2788 10423
imp 10424 89
imp 10425 89
all 10426
imp 10427 89
imp 2784 10428
imp 10429 89
imp 2780 10430
imp 10431 89
imp 10334 2779
imp 9663 2779
imp 2808 10354
all 10435
all 10436
imp 10437 2827
imp 10438 89
imp 10439 89
imp 485 10440
imp 10441 89
imp 10442 89
all 10443
imp 10444 89
imp 10445 89
all 10446
imp 10447 89
imp 10448 9680
imp 10449 89
imp 10450 89
all 10451
imp 10452 89
imp 9686 10387
imp 10380 10454
imp 10455 89
imp 10453 10456
imp 10457 89
imp 10458 89
imp 10434 10459
imp 10460 89
imp 10461 89
imp 10433 10462
imp 10463 89
imp 10464 89
all 10465
imp 10466 89
imp 10329 10467
imp 10403 1507
imp 10469 89
imp 10468 10470
imp 10471 89
imp 2869 9781
all 10473
all 10474
imp 10475 2890
imp 10476 89
imp 10477 89
imp 485 10478
imp 10479 89
imp 10480 89
all 10481
imp 10482 89
imp 10483 89
all 10484
imp 10485 89
= 2910 4541
imp 10487 89
imp 2909 10488
imp 10489 89
imp 10490 89
all 10491
imp 10492 89
imp 2905 10493
imp 10494 89
imp 1798 10495
imp 10496 89
imp 10334 1244
= 5224 0
imp 10499 1244
imp 1512 10354
all 10501
all 10502
imp 10503 1532
imp 10504 89
imp 10505 89
imp 485 10506
imp 10507 89
imp 10508 89
all 10509
imp 10510 89
imp 10511 89
all 10512
imp 10513 89
= 64 7601
imp 10515 89
imp 10514 10516
imp 10517 89
imp 10518 89
all 10519
imp 10520 89
imp 10499 89
imp 10522 10387
imp 10380 10523
imp 10524 89
imp 10521 10525
imp 10526 89
imp 10527 89
imp 10500 10528
imp 10529 89
imp 10530 89
imp 10498 10531
imp 10532 89
imp 10533 89
all 10534
imp 10535 89
imp 10329 10536
imp 10403 318
imp 10538 89
imp 10537 10539
imp 10540 89
imp 626 9781
all 10542
all 10543
imp 10544 1401
imp 10545 89
imp 10546 89
imp 485 10547
imp 10548 89
imp 10549 89
all 10550
imp 10551 89
imp 10552 89
all 10553
imp 10554 89
= 365 5224
imp 10556 89
imp 364 10557
imp 10558 89
imp 10559 89
all 10560
imp 10561 89
imp 689 10562
imp 10563 89
imp 1302 10564
imp 10565 89
imp 10566 2991
imp 10555 10567
imp 10541 10568
imp 10497 10569
imp 10486 10570
imp 10472 10571
imp 10432 10572
imp 10421 10573
imp 10407 10574
all 10575
all 10576
all 10577
all 10578
all 10579
all 10580
all 10581
all 10582
= 10369 0
imp 10584 2625
* 5013 9765
= 64 10586
imp 10587 89
imp 2683 10588
imp 10589 89
imp 10590 89
all 10591
imp 10592 89
imp 10584 89
imp 10594 2702
imp 2695 10595
imp 10596 89
imp 10593 10597
imp 10598 89
imp 10599 89
imp 10585 10600
imp 10601 89
imp 10602 89
imp 2626 10603
imp 10604 89
imp 10605 89
all 10606
imp 10607 89
imp 2619 10608
imp 10609 2721
imp 10610 89
= 2790 10369
imp 10612 89
imp 2788 10613
imp 10614 89
imp 10615 89
all 10616
imp 10617 89
imp 2784 10618
imp 10619 89
imp 2780 10620
imp 10621 89
imp 9949 2779
imp 2838 9966
imp 10624 89
imp 10625 89
all 10626
imp 10627 89
imp 9972 2702
imp 2695 10629
imp 10630 89
imp 10628 10631
imp 10632 89
imp 10633 89
imp 10623 10634
imp 10635 89
imp 10636 89
imp 2802 10637
imp 10638 89
imp 10639 89
all 10640
imp 10641 89
imp 2619 10642
imp 10643 2863
imp 10644 89
= 2910 4786
imp 10646 89
imp 2909 10647
imp 10648 89
imp 10649 89
all 10650
imp 10651 89
imp 2905 10652
imp 10653 89
imp 1798 10654
imp 10655 89
= 7601 0
imp 10657 1244
= 64 9765
imp 10659 89
imp 2938 10660
imp 10661 89
imp 10662 89
all 10663
imp 10664 89
imp 10657 89
imp 10666 2702
imp 2695 10667
imp 10668 89
imp 10665 10669
imp 10670 89
imp 10671 89
imp 10658 10672
imp 10673 89
imp 10674 89
imp 2922 10675
imp 10676 89
imp 10677 89
all 10678
imp 10679 89
imp 2619 10680
imp 10681 2963
imp 10682 89
= 365 7601
imp 10684 89
imp 364 10685
imp 10686 89
imp 10687 89
all 10688
imp 10689 89
imp 689 10690
imp 10691 89
imp 1302 10692
imp 10693 89
imp 10694 2991
imp 2979 10695
imp 10683 10696
imp 10656 10697
imp 2901 10698
imp 10645 10699
imp 10622 10700
imp 2777 10701
imp 10611 10702
all 10703
all 10704
all 10705
all 10706
all 10707
all 10708
all 10709
all 10710
all 10711
* 5013 1799
= 10713 0
imp 10714 2625
* 5224 2299
= 64 10716
imp 10717 89
imp 2683 10718
imp 10719 89
imp 10720 89
all 10721
imp 10722 89
imp 10714 89
imp 10724 2702
imp 2695 10725
imp 10726 89
imp 10723 10727
imp 10728 89
imp 10729 89
imp 10715 10730
imp 10731 89
imp 10732 89
imp 2626 10733
imp 10734 89
imp 10735 89
all 10736
imp 10737 89
imp 2619 10738
imp 10739 2721
imp 10740 89
= 2790 10713
imp 10742 89
imp 2788 10743
imp 10744 89
imp 10745 89
all 10746
imp 10747 89
imp 2784 10748
imp 10749 89
imp 2780 10750
imp 10751 89
imp 10235 2779
imp 2838 10252
imp 10754 89
imp 10755 89
all 10756
imp 10757 89
imp 10258 2702
imp 2695 10759
imp 10760 89
imp 10758 10761
imp 10762 89
imp 10763 89
imp 10753 10764
imp 10765 89
imp 10766 89
imp 2802 10767
imp 10768 89
imp 10769 89
all 10770
imp 10771 89
imp 2619 10772
imp 10773 2863
imp 10774 89
= 2910 5013
imp 10776 89
imp 2909 10777
imp 10778 89
imp 10779 89
all 10780
imp 10781 89
imp 2905 10782
imp 10783 89
imp 1798 10784
imp 10785 89
imp 10786 2994
imp 2901 10787
imp 10775 10788
imp 10752 10789
imp 2777 10790
imp 10741 10791
all 10792
all 10793
all 10794
all 10795
all 10796
all 10797
all 10798
all 10799
all 10800
all 10801
spec 3011 1089 5455
spec 10802 2299 10803
spec 10712 1426 10804
spec 10583 627 10805
spec 10318 575 10806
spec 10031 490 10807
spec 9745 17 10808
spec 9460 5 10809
spec 9270 1 10810
spec 9081 262 10811
spec 8954 142 10812
spec 8807 127 10813
mp 8685 10814 5455
mp 6015 10815 5455
mp 8657 10816 5455
mp 8249 10817 5455
mp 6066 10818 5455
mp 3386 10819 5455
mp 8645 10820 5455
mp 8606 10821 5455
mp 5103 10822 5455
subst 8228 674 127 8595 10823
mp 8227 5455 10824
intro 10825
gen 10826
mp 8221 8226 10827
intro 10828
dne 10829
mp 8219 5455 10830
intro 10831
gen 10832
mp 8199 8218 10833
intro 10834
dne 10835
mp 8183 5455 10836
intro 10837
gen 10838
mp 8155 8182 10839
intro 10840
dne 10841
intro 10842
intro 10843
intro 10844
intro 10845
intro 10846
intro 10847
intro 10848
gen 10849
gen 10850
gen 10851
gen 10852
gen 10853
gen 10854
gen 10855
intro 10856
gen 10857
gen 10858
gen 10859
mp 3405 8119 10860
intro 10861
= 17 208
imp 10863 89
all 10864
spec 213 5 5455
= 0 5
= 0 1
imp 10868 89
imp 250 10869
spec 204 0 5455
spec 10870 5 10871
+ 627 1
= 10873 51
imp 10874 89
all 10875
imp 10876 89
imp 10877 1320
imp 3559 3951
imp 10879 89
imp 10880 89
imp 485 10881
imp 10882 89
imp 10883 89
all 10884
imp 10885 89
imp 10886 89
all 10887
imp 10888 89
imp 10889 1545
imp 10890 89
imp 10891 89
all 10892
imp 10893 89
= 7848 5
imp 10895 89
all 10896
imp 10897 89
imp 10898 89
imp 1551 10899
imp 3222 10900
imp 10901 89
imp 10894 10902
imp 10903 89
imp 10904 89
imp 3913 10905
imp 10906 89
imp 10907 89
imp 10878 10908
imp 10909 89
imp 10910 89
all 10911
imp 10912 89
imp 2292 10913
imp 2292 89
imp 10915 1244
imp 10916 89
imp 10914 10917
imp 10918 89
imp 1325 1815
all 10920
all 10921
imp 10922 1344
imp 10923 89
imp 10924 89
imp 485 10925
imp 10926 89
imp 10927 89
all 10928
imp 10929 89
imp 10930 89
all 10931
imp 10932 89
imp 10933 250
imp 10919 10934
imp 3238 318
imp 2779 318
imp 3986 1344
imp 10938 89
imp 10939 89
imp 485 10940
imp 10941 89
imp 10942 89
all 10943
imp 10944 89
imp 10945 89
all 10946
imp 10947 89
= 64 575
imp 10949 89
imp 10948 10950
imp 10951 89
imp 10952 89
all 10953
imp 10954 89
imp 2779 89
imp 10956 3275
imp 3268 10957
imp 10958 89
imp 10955 10959
imp 10960 89
imp 10961 89
imp 10937 10962
imp 10963 89
imp 10964 89
imp 10936 10965
imp 10966 89
imp 10967 89
all 10968
imp 10969 89
imp 3233 10970
imp 3291 319
imp 10972 89
imp 10971 10973
imp 10974 89
imp 701 2315
all 10976
all 10977
imp 10978 719
imp 10979 89
imp 10980 89
imp 485 10981
imp 10982 89
imp 10983 89
all 10984
imp 10985 89
imp 10986 89
all 10987
imp 10988 89
imp 10989 250
imp 10975 10990
all 10991
imp 2778 318
imp 1355 3524
imp 10994 89
imp 10995 89
all 10996
imp 10997 89
imp 3530 1207
imp 1200 10999
imp 11000 89
imp 10998 11001
imp 11002 89
imp 11003 89
imp 10993 11004
imp 11005 89
imp 11006 89
imp 1319 11007
imp 11008 89
imp 11009 89
all 11010
imp 11011 89
imp 1318 11012
imp 11013 1381
imp 11014 89
imp 11015 731
all 11016
all 11017
spec 1387 127 5455
spec 11018 262 11019
spec 10992 17 11020
spec 10935 5 11021
mp 3145 11022 5455
mp 3156 11023 5455
mp 689 10872 11024
refl 5
law 11026
subst 1232 5 0 5455 11027
mp 10867 11025 11028
intro 11029
mp 2471 10866 11030
= 5 51
* 51 208
= 236 11033
= 235 11033
= 17 51
imp 11035 11036
* 127 208
= 11038 236
imp 11039 305
all 11040
spec 244 5 5455
spec 11041 51 11042
spec 11037 1 11043
= 70 55
= 2203 1
* 51 17
= 329 1
* 51 127
= 1 11049
spec 56 17 5455
refl 11047
law 11052
subst 11050 11047 17 11051 11053
imp 2869 1815
all 11055
all 11056
imp 11057 2890
imp 11058 89
imp 11059 89
imp 485 11060
imp 11061 89
imp 11062 89
all 11063
imp 11064 89
imp 11065 89
all 11066
imp 11067 89
= 3987 2876
imp 11069 89
all 11070
imp 11071 89
+ 2881 262
= 17 11073
imp 11074 89
all 11075
imp 11076 89
imp 11077 89
imp 11072 11078
imp 11079 89
imp 11080 89
imp 11057 11081
imp 11082 89
imp 11083 89
imp 485 11084
imp 11085 89
imp 11086 89
all 11087
imp 11088 89
imp 11089 89
all 11090
imp 11091 89
imp 3881 2315
all 11093
all 11094
= 3102 3887
imp 11096 89
all 11097
imp 11098 89
+ 3892 490
= 17 11100
imp 11101 89
all 11102
imp 11103 89
imp 11104 89
imp 11099 11105
imp 11106 89
imp 11107 89
imp 11095 11108
imp 11109 89
imp 11110 89
imp 485 11111
imp 11112 89
imp 11113 89
all 11114
imp 11115 89
imp 11116 89
all 11117
imp 11118 89
imp 11095 4221
imp 11120 89
imp 11121 89
imp 485 11122
imp 11123 89
imp 11124 89
all 11125
imp 11126 89
imp 11127 89
all 11128
imp 11129 89
imp 11130 3387
imp 11119 11131
imp 2808 3437
all 11133
all 11134
imp 11135 6970
imp 11136 89
imp 11137 89
imp 485 11138
imp 11139 89
imp 11140 89
all 11141
imp 11142 89
imp 11143 89
all 11144
imp 11145 89
imp 11135 2827
imp 11147 89
imp 11148 89
imp 485 11149
imp 11150 89
imp 11151 89
all 11152
imp 11153 89
imp 11154 89
all 11155
imp 11156 89
imp 11157 119
imp 11146 11158
all 11159
imp 2968 662
imp 11161 89
imp 11162 89
imp 485 11163
imp 11164 89
imp 11165 89
all 11166
imp 11167 89
imp 11168 89
all 11169
imp 11170 89
imp 11171 119
imp 2979 11172
all 11173
all 11174
spec 1417 490 5455
spec 11175 262 11176
spec 11160 17 11177
spec 11132 142 11178
imp 973 2315
all 11180
all 11181
* 283 5
s 11183
= 3102 11184
imp 11185 89
all 11186
imp 11187 89
* 1 11184
+ 11189 490
= 17 11190
imp 11191 89
all 11192
imp 11193 89
imp 11194 89
imp 11188 11195
imp 11196 89
imp 11197 89
imp 11182 11198
imp 11199 89
imp 11200 89
imp 485 11201
imp 11202 89
imp 11203 89
all 11204
imp 11205 89
imp 11206 89
all 11207
imp 11208 89
imp 11095 3901
imp 11210 89
imp 11211 89
imp 485 11212
imp 11213 89
imp 11214 89
all 11215
imp 11216 89
imp 11217 89
all 11218
imp 11219 89
imp 3238 319
imp 2779 319
imp 11171 10950
imp 11223 89
imp 11224 89
all 11225
imp 11226 89
imp 11227 10959
imp 11228 89
imp 11229 89
imp 11222 11230
imp 11231 89
imp 11232 89
imp 11221 11233
imp 11234 89
imp 11235 89
all 11236
imp 11237 89
imp 3233 11238
imp 3291 206
imp 11240 89
imp 11239 11241
imp 11242 89
imp 11243 2562
imp 11220 11244
imp 8132 1191
imp 11246 89
imp 11247 89
all 11248
imp 11249 89
imp 1201 3536
imp 2608 11251
imp 11252 89
imp 11250 11253
imp 11254 89
imp 11255 89
imp 320 11256
imp 11257 89
imp 11258 89
imp 8120 11259
imp 11260 89
imp 11261 89
all 11262
imp 11263 89
imp 3486 11264
imp 11265 8151
imp 11266 89
imp 11267 2286
imp 11146 11268
all 11269
imp 2624 319
imp 6662 1191
imp 11272 89
imp 11273 89
all 11274
imp 11275 89
imp 1201 2702
imp 2695 11277
imp 11278 89
imp 11276 11279
imp 11280 89
imp 11281 89
imp 320 11282
imp 11283 89
imp 11284 89
imp 11271 11285
imp 11286 89
imp 11287 89
all 11288
imp 11289 89
imp 2619 11290
imp 2718 206
imp 11292 89
imp 11291 11293
imp 11294 89
imp 11295 1232
imp 2979 11296
all 11297
all 11298
imp 3233 11299
spec 3100 490 5455
spec 11300 262 11301
mp 2292 11302 5455
spec 11270 142 11303
spec 11245 127 11304
mp 11068 11305 5455
mp 10919 11306 5455
subst 11209 127 262 11307 5455
mp 11092 11179 11308
mp 11068 11309 5455
refl 17
law 11311
subst 1312 17 142 11310 11312
subst 4292 17 11047 11054 11313
= 330 262
imp 11315 89
imp 328 11316
imp 11317 89
imp 11318 89
all 11319
imp 11320 89
imp 324 11321
imp 11322 89
imp 320 11323
imp 11324 89
imp 10922 4000
imp 11326 89
imp 11327 89
imp 485 11328
imp 11329 89
imp 11330 89
all 11331
imp 11332 89
imp 11333 89
all 11334
imp 11335 89
imp 3238 1507
imp 3884 4221
imp 11338 89
imp 11339 89
imp 485 11340
imp 11341 89
imp 11342 89
all 11343
imp 11344 89
imp 11345 89
all 11346
imp 11347 89
imp 11348 10950
imp 11349 89
imp 11350 89
all 11351
imp 11352 89
imp 11353 10959
imp 11354 89
imp 11355 89
imp 4182 11356
imp 11357 89
imp 11358 89
imp 11337 11359
imp 11360 89
imp 11361 89
all 11362
imp 11363 89
imp 3233 11364
imp 3291 1320
imp 11366 89
imp 11365 11367
imp 11368 89
imp 2318 3115
imp 11370 89
imp 11371 89
imp 485 11372
imp 11373 89
imp 11374 89
all 11375
imp 11376 89
imp 11377 89
all 11378
imp 11379 89
imp 1244 206
= 300 490
imp 11382 89
imp 298 11383
imp 11384 89
imp 11385 89
all 11386
imp 11387 89
imp 849 11388
imp 11389 89
imp 11381 11390
imp 11391 89
imp 11392 2172
imp 11380 11393
imp 11369 11394
= 261 2876
imp 11396 89
all 11397
imp 11398 89
+ 2881 142
= 17 11400
imp 11401 89
all 11402
imp 11403 89
imp 11404 89
imp 11399 11405
imp 11406 89
imp 11407 89
imp 3559 11408
imp 11409 89
imp 11410 89
imp 485 11411
imp 11412 89
imp 11413 89
all 11414
imp 11415 89
imp 11416 89
all 11417
imp 11418 89
= 365 575
imp 11420 89
imp 364 11421
imp 11422 89
imp 11423 89
all 11424
imp 11425 89
imp 689 11426
imp 11427 89
imp 1302 11428
imp 11429 89
imp 11430 2180
imp 11419 11431
imp 3556 11432
all 11433
imp 2938 3852
imp 11435 89
imp 11436 89
all 11437
imp 11438 89
imp 11439 3861
imp 11440 89
imp 11441 89
imp 4649 11442
imp 11443 89
imp 11444 89
imp 2922 11445
imp 11446 89
imp 11447 89
all 11448
imp 11449 89
imp 2619 11450
imp 11451 2963
imp 11452 89
= 365 627
imp 11454 89
imp 364 11455
imp 11456 89
imp 11457 89
all 11458
imp 11459 89
imp 689 11460
imp 11461 89
imp 1302 11462
imp 11463 89
imp 11464 2558
imp 2979 11465
imp 11453 11466
all 11467
all 11468
imp 1543 3725
imp 11470 89
imp 11471 89
all 11472
imp 11473 89
imp 3731 1556
imp 1468 11475
imp 11476 89
imp 11474 11477
imp 11478 89
imp 11479 89
imp 3723 11480
imp 11481 89
imp 11482 89
imp 1506 11483
imp 11484 89
imp 11485 89
all 11486
imp 11487 89
imp 1505 11488
imp 11489 1574
imp 11490 89
imp 3759 2282
imp 1412 11492
imp 11491 11493
all 11494
all 11495
all 11496
spec 1594 142 5455
spec 11497 490 11498
spec 11469 127 11499
spec 11434 17 11500
spec 11395 5 11501
mp 10919 11502 5455
mp 11336 11503 5455
mp 11325 11504 5455
subst 11048 142 11047 11314 11505
= 1 329
* 5 17
= 788 674
spec 66 17 5455
spec 11509 5 11510
refl 69
law 11512
subst 11507 69 11508 11511 11513
subst 11046 69 11047 11506 11514
subst 11045 17 208 5455 11515
mp 11034 11044 11516
mp 11032 5455 11517
intro 11518
gen 11519
mp 10865 11031 11520
intro 11521
dne 11522
intro 11523
intro 11524
intro 11525
intro 11526
gen 11527
gen 11528
gen 11529
gen 11530
intro 11531
gen 11532
gen 11533
mp 3178 10862 11534
intro 11535
imp 1328 4000
imp 11537 89
imp 11538 89
imp 485 11539
imp 11540 89
imp 11541 89
all 11542
imp 11543 89
imp 11544 89
all 11545
imp 11546 89
imp 1873 1247
imp 11548 89
imp 11549 89
all 11550
imp 11551 89
imp 1257 1883
imp 1840 11553
imp 11554 89
imp 11552 11555
imp 11556 89
imp 11557 89
imp 1245 11558
imp 11559 89
imp 11560 89
imp 1858 11561
imp 11562 89
imp 11563 89
all 11564
imp 11565 89
imp 11566 1312
imp 11547 11567
imp 1515 4269
imp 11569 89
imp 11570 89
imp 485 11571
imp 11572 89
imp 11573 89
all 11574
imp 11575 89
imp 11576 89
all 11577
imp 11578 89
imp 2528 1191
imp 11580 89
imp 11581 89
all 11582
imp 11583 89
imp 1201 2378
imp 2281 11585
imp 11586 89
imp 11584 11587
imp 11588 89
imp 11589 89
imp 320 11590
imp 11591 89
imp 11592 89
imp 2514 11593
imp 11594 89
imp 11595 89
all 11596
imp 11597 89
imp 11598 1499
imp 11579 11599
all 11600
imp 1862 1401
imp 11602 89
imp 11603 89
imp 485 11604
imp 11605 89
imp 11606 89
all 11607
imp 11608 89
imp 11609 89
all 11610
imp 11611 89
imp 10877 319
imp 3623 662
imp 11614 89
imp 11615 89
imp 485 11616
imp 11617 89
imp 11618 89
all 11619
imp 11620 89
imp 11621 89
all 11622
imp 11623 89
imp 11624 1191
imp 11625 89
imp 11626 89
all 11627
imp 11628 89
imp 1201 10899
imp 3222 11630
imp 11631 89
imp 11629 11632
imp 11633 89
imp 11634 89
imp 320 11635
imp 11636 89
imp 11637 89
imp 11613 11638
imp 11639 89
imp 11640 89
all 11641
imp 11642 89
imp 11643 1232
imp 11612 11644
all 11645
all 11646
imp 1468 11647
spec 3083 127 5455
spec 11648 17 11649
mp 1200 5455 5455
intro 11651
intro 11652
mp 1504 5455 11653
intro 11654
dne 11655
mp 1200 11650 11656
spec 11601 5 11657
spec 11568 1 11658
mp 1412 11659 5455
= 1 262
imp 1231 11661
imp 2183 11662
all 11663
imp 11664 89
imp 1468 11665
imp 11666 89
imp 11667 11566
imp 11667 89
imp 11669 206
imp 11670 89
imp 11668 11671
imp 11672 89
imp 11673 11566
imp 11667 11674
imp 673 1357
imp 11676 89
imp 11677 89
all 11678
imp 11679 89
imp 1363 1262
imp 1256 11681
imp 11682 89
imp 11680 11683
imp 11684 89
imp 11685 89
imp 1859 11686
imp 11687 89
imp 11688 89
imp 1243 11689
imp 11690 89
imp 11691 89
all 11692
imp 11693 89
imp 1238 11694
imp 11695 1280
imp 11696 89
imp 11697 11694
imp 1238 11698
all 11699
spec 3088 5 5455
spec 11700 127 11701
spec 11675 1 11702
mp 1505 11703 5455
mp 3094 11704 5455
mp 3077 11660 11705
intro 11706
intro 11707
gen 11708
gen 11709
intro 11710
gen 11711
gen 11712
mp 3101 11536 11713
intro 11714
mp 1277 5455 5455
intro 11716
intro 11717
mp 1281 5455 11718
intro 11719
dne 11720
mp 1238 11721 5455
intro 11722
intro 11723
gen 11724
gen 11725
gen 11726
mp 3089 11715 11727
intro 11728
imp 319 318
= 52 17
imp 11731 89
imp 1355 11732
imp 11733 89
imp 11734 89
all 11735
imp 11736 89
= 1202 51
imp 11738 89
all 11739
imp 11740 89
imp 11741 89
imp 2471 11742
imp 1200 11743
imp 11744 89
imp 11737 11745
imp 11746 89
imp 11747 89
imp 11730 11748
imp 11749 89
imp 11750 89
imp 1319 11751
imp 11752 89
imp 318 1244
imp 1543 1191
imp 11755 89
imp 11756 89
all 11757
imp 11758 89
imp 11759 3066
imp 11760 89
imp 11761 89
imp 11754 11762
imp 11763 89
imp 11764 89
imp 1506 11765
imp 11766 89
imp 2544 1499
all 11768
imp 11767 11769
imp 1507 319
imp 11624 1545
imp 11772 89
imp 11773 89
all 11774
imp 11775 89
imp 11776 10902
imp 11777 89
imp 11778 89
imp 11771 11779
imp 11780 89
imp 11781 89
imp 11613 11782
imp 11783 89
imp 11784 89
all 11785
imp 11786 89
imp 11787 1232
all 11788
imp 11563 11789
all 11790
imp 11171 1357
imp 11792 89
imp 11793 89
all 11794
imp 11795 89
imp 1363 3275
imp 3268 11797
imp 11798 89
imp 11796 11799
imp 11800 89
imp 11801 89
imp 1859 11802
imp 11803 89
imp 11804 89
imp 11221 11805
imp 11806 89
imp 11807 89
all 11808
imp 11809 89
imp 11810 1232
all 11811
imp 11595 11812
all 11813
all 11814
spec 1911 127 5455
spec 11815 5 11816
spec 11791 17 11817
spec 11770 51 11818
imp 206 1244
imp 1543 3031
imp 11821 89
imp 11822 89
all 11823
imp 11824 89
= 1469 51
imp 11826 89
all 11827
imp 11828 89
imp 11829 89
imp 207 11830
imp 1468 11831
imp 11832 89
imp 11825 11833
imp 11834 89
imp 11835 89
imp 11820 11836
imp 11837 89
imp 11838 89
imp 1506 11839
imp 11840 89
imp 1355 11841
imp 1468 11842
imp 701 1442
all 11844
all 11845
imp 11846 719
imp 11847 89
imp 11848 89
imp 485 11849
imp 11850 89
imp 11851 89
all 11852
imp 11853 89
imp 11854 89
all 11855
imp 11856 89
imp 1873 3031
imp 11858 89
imp 11859 89
all 11860
imp 11861 89
= 1841 51
imp 11863 89
all 11864
imp 11865 89
imp 11866 89
imp 207 11867
imp 1840 11868
imp 11869 89
imp 11862 11870
imp 11871 89
imp 11872 89
imp 3029 11873
imp 11874 89
imp 11875 89
imp 1858 11876
imp 11877 89
imp 11857 11878
imp 1840 11879
all 11880
spec 3056 127 5455
spec 11881 17 11882
spec 11843 5 11883
mp 1200 11884 5455
mp 1412 11885 5455
mp 11753 11819 11886
spec 11567 1 11887
mp 3077 11888 5455
intro 11889
intro 11890
gen 11891
gen 11892
intro 11893
gen 11894
gen 11895
mp 3084 11729 11896
intro 11897
= 470 51
imp 11899 89
all 11900
imp 11901 89
spec 196 51 5455
imp 1021 3182
imp 1200 11904
imp 123 3182
imp 1230 11906
all 11907
spec 140 469 5455
spec 11908 17 11909
spec 11905 51 11910
mp 1256 11911 5455
mp 1242 11912 5455
mp 11902 11903 11913
intro 11914
dne 11915
intro 11916
mp 1243 5455 11917
spec 10870 1 10871
imp 673 250
imp 1618 250
all 11921
spec 734 17 5455
spec 8037 17 8042
mp 8035 11924 8044
mp 1256 11925 5455
mp 324 11923 11926
spec 11922 5 11927
spec 11920 1 11928
mp 730 11929 5455
mp 250 11919 11930
subst 3183 1 0 5455 6675
mp 10868 11931 11932
intro 11933
mp 206 11934 5455
intro 11935
dne 11936
intro 11937
mp 3029 5455 11938
imp 53 89
imp 730 11940
imp 11941 89
spec 3034 1 5455
mp 730 5455 5455
spec 53 1 5455
mp 53 11944 11945
intro 11946
mp 11942 11943 11947
intro 11948
mp 3036 5455 11949
= 51 17
= 51 1
imp 11952 89
imp 3182 11953
spec 204 51 5455
spec 11954 17 11955
mp 1256 11956 5455
subst 1312 17 51 5455 11312
mp 11951 11957 11958
intro 11959
spec 3027 17 5455
mp 3040 11961 5455
mp 11036 11960 11962
intro 11963
intro 11964
intro 11965
mp 3043 11950 11966
intro 11967
mp 3046 11939 11968
intro 11969
mp 3049 11918 11970
intro 11971
intro 11972
intro 11973
gen 11974
gen 11975
gen 11976
mp 3057 11898 11977
intro 11978
spec 3025 1 5455
spec 3024 51 11980
mp 2229 11981 5455
spec 97 1 5455
mp 97 11982 11983
intro 11984
gen 11985
mp 3028 11979 11986
intro 11987
imp 811 306
imp 136 11989
spec 229 5 5455
spec 11990 1 11991
imp 207 136
imp 1261 11993
spec 3015 5 5455
spec 11994 1 11995
mp 1599 11996 5455
mp 207 11997 5455
mp 123 11992 11998
spec 3015 1 5455
spec 3014 5 12000
mp 815 12001 5455
mp 2471 12002 5455
mp 219 11999 12003
mp 119 5455 12004
intro 12005
subst 119 0 5 11028 5455
intro 12007
= 48 17
imp 12009 89
all 12010
imp 12011 89
spec 3021 5 5455
subst 901 1 0 5455 5455
mp 12012 12013 12014
mp 319 12008 12015
subst 3183 1 5 12016 6675
mp 119 5455 12017
intro 12018
mp 207 12006 12019
intro 12020
dne 12021
mp 119 5455 12022
intro 12023
subst 306 0 1 11932 5455
intro 12025
spec 3021 1 5455
subst 815 5 0 5455 5455
mp 3020 12027 12028
mp 206 12026 12029
mp 119 5455 12030
intro 12031
mp 2471 12024 12032
intro 12033
dne 12034
intro 12035
intro 12036
gen 12037
gen 12038
mp 3026 11988 12039
intro 12040
spec 49 1 5455
* 0 5
= 1 12043
refl 48
law 12045
subst 12044 48 5 5455 12046
subst 306 48 0 12042 12047
mp 319 5455 12048
intro 12049
gen 12050
mp 3019 5455 12051
intro 12052
dne 12053
intro 12054
gen 12055
mp 3022 12041 12056
intro 12057
= 343 17
imp 12059 89
all 12060
imp 12061 89
= 128 163
imp 12063 89
all 12064
imp 12065 89
= 143 161
imp 12067 89
all 12068
imp 12069 89
= 162 5
imp 12071 89
all 12072
imp 12073 89
imp 12074 1021
imp 12070 12075
= 1419 17
imp 12077 89
all 12078
imp 12079 89
= 1419 5
imp 12081 89
all 12082
imp 12083 89
imp 123 12084
imp 12080 12085
all 12086
spec 140 17 5455
spec 12087 70 12088
spec 12076 5 12089
= 143 299
imp 12091 89
all 12092
imp 12093 89
imp 250 12094
spec 806 17 5455
spec 12095 1 12096
imp 10869 250
imp 112 12098
spec 225 0 5455
spec 12099 1 12100
spec 112 1 5455
mp 112 12101 12102
refl 0
law 12104
subst 206 0 1 5455 12105
mp 206 5455 12106
intro 12107
mp 10869 12103 12108
mp 250 12097 12109
mp 12066 12090 12110
= 163 1
imp 12112 12074
spec 125 70 5455
spec 12113 5 12114
mp 1596 12115 5455
mp 12062 12111 12116
intro 12117
* 17 0
mul0 17
law 12120
= 163 788
refl 70
law 12123
subst 12122 1 0 5455 12124
subst 12112 12119 0 12121 12125
= 1 163
subst 12127 70 5 5455 12124
subst 306 70 0 12126 12128
mp 319 5455 12129
intro 12130
mp 207 12118 12131
mp 132 5455 12132
intro 12133
gen 12134
mp 1598 5455 12135
intro 12136
dne 12137
intro 12138
intro 12139
gen 12140
gen 12141
mp 3016 12058 12142
intro 12143
= 627 208
imp 12145 89
all 12146
spec 213 575 5455
= 0 575
spec 10870 575 10871
imp 4068 3322
imp 7280 3322
imp 4540 4091
all 12153
all 12154
imp 12155 4577
imp 12156 89
imp 12157 89
imp 485 12158
imp 12159 89
imp 12160 89
all 12161
imp 12162 89
imp 12163 89
all 12164
imp 12165 89
imp 12166 7297
imp 12167 89
imp 12168 89
all 12169
imp 12170 89
imp 7303 4137
imp 4131 12172
imp 12173 89
imp 12171 12174
imp 12175 89
imp 12176 89
imp 12152 12177
imp 12178 89
imp 12179 89
imp 12151 12180
imp 12181 89
imp 12182 89
all 12183
imp 12184 89
imp 4063 12185
imp 4153 2625
imp 12187 89
imp 12186 12188
imp 12189 89
imp 4074 3508
all 12191
all 12192
imp 12193 4111
imp 12194 89
imp 12195 89
imp 485 12196
imp 12197 89
imp 12198 89
all 12199
imp 12200 89
imp 12201 89
all 12202
imp 12203 89
imp 12204 250
imp 12190 12205
imp 4338 318
imp 7423 318
imp 1325 4357
all 12209
all 12210
imp 12211 1344
imp 12212 89
imp 12213 89
imp 485 12214
imp 12215 89
imp 12216 89
all 12217
imp 12218 89
imp 12219 89
all 12220
imp 12221 89
imp 12222 7427
imp 12223 89
imp 12224 89
all 12225
imp 12226 89
imp 7433 4386
imp 4380 12228
imp 12229 89
imp 12227 12230
imp 12231 89
imp 12232 89
imp 12208 12233
imp 12234 89
imp 12235 89
imp 12207 12236
imp 12237 89
imp 12238 89
all 12239
imp 12240 89
imp 4333 12241
imp 4402 319
imp 12243 89
imp 12242 12244
imp 12245 89
imp 12246 8029
all 12247
= 7425 0
imp 12249 318
* 2635 2630
= 64 12251
imp 12252 89
imp 1355 12253
imp 12254 89
imp 12255 89
all 12256
imp 12257 89
imp 12249 89
imp 12259 1207
imp 1200 12260
imp 12261 89
imp 12258 12262
imp 12263 89
imp 12264 89
imp 12250 12265
imp 12266 89
imp 12267 89
imp 1319 12268
imp 12269 89
imp 12270 89
all 12271
imp 12272 89
imp 1318 12273
imp 12274 1381
imp 12275 89
imp 12276 731
all 12277
all 12278
spec 1387 5953 5455
spec 12279 1089 12280
spec 12248 627 12281
spec 12206 575 12282
mp 2723 12283 5455
mp 2777 12284 5455
mp 2784 12150 12285
subst 3227 575 0 5455 8085
mp 12149 12286 12287
intro 12288
mp 3530 12148 12289
= 575 299
* 575 208
* 299 208
= 12292 12293
* 627 208
* 262 17
* 12296 208
= 12295 12297
= 627 12296
imp 12298 12299
* 1089 208
= 12301 236
= 1089 5
imp 12302 12303
all 12304
spec 244 575 5455
spec 12305 299 12306
spec 12300 1 12307
* 12296 1
= 7848 12309
* 627 1089
= 12311 1
* 299 627
= 5481 1
= 2684 1
* 2393 69
* 2434 329
= 12317 1
* 12296 299
* 490 127
* 12320 12296
= 12321 1
* 627 299
* 1089 12296
= 12324 1
* 142 627
* 5 12326
* 12296 1089
= 1 12328
= 12328 1
* 5 142
* 12331 627
* 2193 1
* 17 1469
= 12333 12334
* 163 1
* 127 59
= 12336 12337
all 12338
spec 86 5 5455
spec 12339 142 12340
spec 12335 627 12341
= 12328 8062
* 1 262
= 1469 12344
spec 66 142 5455
spec 12345 5 12346
refl 12313
law 12348
subst 12343 299 12331 12347 12349
subst 12330 12332 12327 12342 12350
subst 12329 12313 12327 12351 12349
* 627 12331
* 1089 2193
= 12354 1
* 627 142
* 5 12356
* 1089 262
* 17 12358
= 12359 70
spec 8063 142 8064
refl 12357
law 12362
subst 12360 12356 12326 12361 12363
* 628 142
* 17 1089
* 12366 1
* 17 3270
= 12367 12368
spec 12339 627 12340
spec 12369 142 12370
* 627 5
* 12372 142
* 1089 17
* 12374 262
= 12375 12344
spec 8063 5 8064
refl 12373
law 12378
subst 12376 12372 628 12377 12379
= 1 12375
* 12374 1
* 1089 70
= 12382 12383
* 5508 1
* 1426 59
= 12385 12386
all 12387
spec 86 627 5455
spec 12388 5 12389
spec 12384 142 12390
subst 12381 12373 12353 12391 12379
subst 12355 12373 12365 12380 12392
subst 12355 12365 12357 12371 12393
subst 12355 12357 12327 12364 12394
= 12324 3270
refl 12323
law 12397
subst 12396 299 12331 12347 12398
subst 12325 12353 12327 12395 12399
subst 12325 12327 12313 12352 12400
* 1 12296
= 12321 12402
+ 1799 627
= 184 12404
imp 12405 89
all 12406
imp 12407 89
imp 12408 3508
all 12409
all 12410
* 627 262
s 12412
+ 12413 1
+ 1089 490
s 12415
* 12416 5
s 12417
= 12414 12418
imp 12419 89
all 12420
imp 12421 89
* 1 12418
+ 12423 12412
= 17 12424
imp 12425 89
all 12426
imp 12427 89
imp 12428 89
imp 12422 12429
imp 12430 89
imp 12431 89
imp 12411 12432
imp 12433 89
imp 12434 89
imp 485 12435
imp 12436 89
imp 12437 89
all 12438
imp 12439 89
imp 12440 89
all 12441
imp 12442 89
= 4624 12418
imp 12444 89
all 12445
imp 12446 89
+ 12423 1799
= 17 12448
imp 12449 89
all 12450
imp 12451 89
imp 12452 89
imp 12447 12453
imp 12454 89
imp 12455 89
imp 12411 12456
imp 12457 89
imp 12458 89
imp 485 12459
imp 12460 89
imp 12461 89
all 12462
imp 12463 89
imp 12464 89
all 12465
imp 12466 89
+ 2299 1089
= 184 12468
imp 12469 89
all 12470
imp 12471 89
imp 12472 2651
all 12473
all 12474
+ 1426 575
s 12476
* 12477 5
s 12478
= 5793 12479
imp 12480 89
all 12481
imp 12482 89
* 1 12479
+ 12484 2299
= 17 12485
imp 12486 89
all 12487
imp 12488 89
imp 12489 89
imp 12483 12490
imp 12491 89
imp 12492 89
imp 12475 12493
imp 12494 89
imp 12495 89
imp 485 12496
imp 12497 89
imp 12498 89
all 12499
imp 12500 89
imp 12501 89
all 12502
imp 12503 89
= 284 12479
imp 12505 89
all 12506
imp 12507 89
+ 12484 127
= 17 12509
imp 12510 89
all 12511
imp 12512 89
imp 12513 89
imp 12508 12514
imp 12515 89
imp 12516 89
imp 12475 12517
imp 12518 89
imp 12519 89
imp 485 12520
imp 12521 89
imp 12522 89
all 12523
imp 12524 89
imp 12525 89
all 12526
imp 12527 89
= 1089 1
imp 12528 12529
imp 12504 12530
+ 2655 1426
= 184 12532
imp 12533 89
all 12534
imp 12535 89
imp 12536 4091
all 12537
all 12538
s 12404
* 12540 5
s 12541
= 261 12542
imp 12543 89
all 12544
imp 12545 89
* 1 12542
+ 12547 142
= 17 12548
imp 12549 89
all 12550
imp 12551 89
imp 12552 89
imp 12546 12553
imp 12554 89
imp 12555 89
imp 12539 12556
imp 12557 89
imp 12558 89
imp 485 12559
imp 12560 89
imp 12561 89
all 12562
imp 12563 89
imp 12564 89
all 12565
imp 12566 89
= 284 12542
imp 12568 89
all 12569
imp 12570 89
+ 12547 127
= 17 12572
imp 12573 89
all 12574
imp 12575 89
imp 12576 89
imp 12571 12577
imp 12578 89
imp 12579 89
imp 12539 12580
imp 12581 89
imp 12582 89
imp 485 12583
imp 12584 89
imp 12585 89
all 12586
imp 12587 89
imp 12588 89
all 12589
imp 12590 89
imp 12591 119
imp 12567 12592
all 12593
imp 4939 662
imp 12595 89
imp 12596 89
imp 485 12597
imp 12598 89
imp 12599 89
all 12600
imp 12601 89
imp 12602 89
all 12603
imp 12604 89
imp 12605 119
imp 4950 12606
all 12607
all 12608
+ 490 127
spec 1417 1426 5455
spec 12609 12610 12611
spec 12594 627 12612
spec 12531 12296 12613
imp 973 2651
all 12615
all 12616
= 5793 11184
imp 12618 89
all 12619
imp 12620 89
+ 11189 2299
= 17 12622
imp 12623 89
all 12624
imp 12625 89
imp 12626 89
imp 12621 12627
imp 12628 89
imp 12629 89
imp 12617 12630
imp 12631 89
imp 12632 89
imp 485 12633
imp 12634 89
imp 12635 89
all 12636
imp 12637 89
imp 12638 89
all 12639
imp 12640 89
imp 4068 1320
imp 2803 1320
imp 2869 4091
all 12644
all 12645
imp 12646 3951
imp 12647 89
imp 12648 89
imp 485 12649
imp 12650 89
imp 12651 89
all 12652
imp 12653 89
imp 12654 89
all 12655
imp 12656 89
imp 12657 2840
imp 12658 89
imp 12659 89
all 12660
imp 12661 89
imp 12662 4240
imp 12663 89
imp 12664 89
imp 12643 12665
imp 12666 89
imp 12667 89
imp 12642 12668
imp 12669 89
imp 12670 89
all 12671
imp 12672 89
imp 4063 12673
imp 4153 1244
imp 12675 89
imp 12674 12676
imp 12677 89
imp 4068 2778
imp 4419 2778
imp 2727 4091
all 12681
all 12682
imp 12683 3839
imp 12684 89
imp 12685 89
imp 485 12686
imp 12687 89
imp 12688 89
all 12689
imp 12690 89
imp 12691 89
all 12692
imp 12693 89
imp 12694 4436
imp 12695 89
imp 12696 89
all 12697
imp 12698 89
imp 12699 8629
imp 12700 89
imp 12701 89
imp 12680 12702
imp 12703 89
imp 12704 89
imp 12679 12705
imp 12706 89
imp 12707 89
all 12708
imp 12709 89
imp 4063 12710
imp 4153 2779
imp 12712 89
imp 12711 12713
imp 12714 89
imp 4338 2923
imp 7423 2923
imp 4785 4357
all 12718
all 12719
imp 12720 4822
imp 12721 89
imp 12722 89
imp 485 12723
imp 12724 89
imp 12725 89
all 12726
imp 12727 89
imp 12728 89
all 12729
imp 12730 89
imp 12731 7427
imp 12732 89
imp 12733 89
all 12734
imp 12735 89
imp 12736 12230
imp 12737 89
imp 12738 89
imp 12717 12739
imp 12740 89
imp 12741 89
imp 12716 12742
imp 12743 89
imp 12744 89
all 12745
imp 12746 89
imp 4333 12747
imp 4402 3322
imp 12749 89
imp 12748 12750
imp 12751 89
imp 4338 2719
imp 4664 2719
imp 4074 4357
all 12755
all 12756
imp 12757 4111
imp 12758 89
imp 12759 89
imp 485 12760
imp 12761 89
imp 12762 89
all 12763
imp 12764 89
imp 12765 89
all 12766
imp 12767 89
imp 12768 4681
imp 12769 89
imp 12770 89
all 12771
imp 12772 89
imp 12773 8759
imp 12774 89
imp 12775 89
imp 12754 12776
imp 12777 89
imp 12778 89
imp 12753 12779
imp 12780 89
imp 12781 89
all 12782
imp 12783 89
imp 4333 12784
imp 4402 2778
imp 12786 89
imp 12785 12787
imp 12788 89
imp 4338 319
imp 4419 319
imp 12605 4436
imp 12792 89
imp 12793 89
all 12794
imp 12795 89
imp 12796 4445
imp 12797 89
imp 12798 89
imp 12791 12799
imp 12800 89
imp 12801 89
imp 12790 12802
imp 12803 89
imp 12804 89
all 12805
imp 12806 89
imp 4333 12807
imp 4402 206
imp 12809 89
imp 12808 12810
imp 12811 89
= 1426 2293
imp 12812 12813
imp 12789 12814
imp 12752 12815
imp 4534 2803
imp 12249 2803
imp 6993 4557
all 12819
all 12820
imp 12821 8973
imp 12822 89
imp 12823 89
imp 485 12824
imp 12825 89
imp 12826 89
all 12827
imp 12828 89
imp 12829 89
all 12830
imp 12831 89
imp 12832 12253
imp 12833 89
imp 12834 89
all 12835
imp 12836 89
imp 12259 4603
imp 4597 12838
imp 12839 89
imp 12837 12840
imp 12841 89
imp 12842 89
imp 12818 12843
imp 12844 89
imp 12845 89
imp 12817 12846
imp 12847 89
imp 12848 89
all 12849
imp 12850 89
imp 4529 12851
imp 4619 2923
imp 12853 89
imp 12852 12854
imp 12855 89
imp 4534 318
imp 4894 318
imp 1325 4557
all 12859
all 12860
imp 12861 1344
imp 12862 89
imp 12863 89
imp 485 12864
imp 12865 89
imp 12866 89
all 12867
imp 12868 89
imp 12869 89
all 12870
imp 12871 89
imp 12872 4911
imp 12873 89
imp 12874 89
all 12875
imp 12876 89
imp 12877 8916
imp 12878 89
imp 12879 89
imp 12858 12880
imp 12881 89
imp 12882 89
imp 12857 12883
imp 12884 89
imp 12885 89
all 12886
imp 12887 89
imp 4529 12888
imp 4619 319
imp 12890 89
imp 12889 12891
imp 12892 89
imp 4534 319
imp 4664 319
imp 5150 662
imp 12896 89
imp 12897 89
imp 485 12898
imp 12899 89
imp 12900 89
all 12901
imp 12902 89
imp 12903 89
all 12904
imp 12905 89
imp 12906 4681
imp 12907 89
imp 12908 89
all 12909
imp 12910 89
imp 12911 4690
imp 12912 89
imp 12913 89
imp 12895 12914
imp 12915 89
imp 12916 89
imp 12894 12917
imp 12918 89
imp 12919 89
all 12920
imp 12921 89
imp 4529 12922
imp 4619 206
imp 12924 89
imp 12923 12925
imp 12926 89
= 1799 8
imp 12927 12928
imp 12893 12929
imp 12856 12930
all 12931
= 12251 0
imp 12933 1244
* 4075 2635
= 64 12935
imp 12936 89
imp 4909 12937
imp 12938 89
imp 12939 89
all 12940
imp 12941 89
imp 12933 89
imp 12943 4848
imp 4842 12944
imp 12945 89
imp 12942 12946
imp 12947 89
imp 12948 89
imp 12934 12949
imp 12950 89
imp 12951 89
imp 4893 12952
imp 12953 89
imp 12954 89
all 12955
imp 12956 89
imp 4774 12957
imp 12958 4934
imp 12959 89
imp 4779 318
imp 5105 318
imp 1325 4802
all 12963
all 12964
imp 12965 1344
imp 12966 89
imp 12967 89
imp 485 12968
imp 12969 89
imp 12970 89
all 12971
imp 12972 89
imp 12973 89
all 12974
imp 12975 89
imp 12976 5122
imp 12977 89
imp 12978 89
all 12979
imp 12980 89
imp 12981 9055
imp 12982 89
imp 12983 89
imp 12962 12984
imp 12985 89
imp 12986 89
imp 12961 12987
imp 12988 89
imp 12989 89
all 12990
imp 12991 89
imp 4774 12992
imp 4864 319
imp 12994 89
imp 12993 12995
imp 12996 89
imp 4779 319
imp 4894 319
imp 5350 662
imp 13000 89
imp 13001 89
imp 485 13002
imp 13003 89
imp 13004 89
all 13005
imp 13006 89
imp 13007 89
all 13008
imp 13009 89
imp 13010 4911
imp 13011 89
imp 13012 89
all 13013
imp 13014 89
imp 13015 4920
imp 13016 89
imp 13017 89
imp 12999 13018
imp 13019 89
imp 13020 89
imp 12998 13021
imp 13022 89
imp 13023 89
all 13024
imp 13025 89
imp 4774 13026
imp 4864 206
imp 13028 89
imp 13027 13029
imp 13030 89
imp 13031 2545
imp 12997 13032
imp 12960 13033
all 13034
all 13035
* 4075 142
= 13037 0
imp 13038 1244
* 4341 262
= 64 13040
imp 13041 89
imp 5120 13042
imp 13043 89
imp 13044 89
all 13045
imp 13046 89
imp 13038 89
imp 13048 5058
imp 5052 13049
imp 13050 89
imp 13047 13051
imp 13052 89
imp 13053 89
imp 13039 13054
imp 13055 89
imp 13056 89
imp 5104 13057
imp 13058 89
imp 13059 89
all 13060
imp 13061 89
imp 5005 13062
imp 13063 5145
imp 13064 89
imp 5010 318
imp 5305 318
imp 1325 5029
all 13068
all 13069
imp 13070 1344
imp 13071 89
imp 13072 89
imp 485 13073
imp 13074 89
imp 13075 89
all 13076
imp 13077 89
imp 13078 89
all 13079
imp 13080 89
imp 13081 5322
imp 13082 89
imp 13083 89
all 13084
imp 13085 89
imp 13086 9243
imp 13087 89
imp 13088 89
imp 13067 13089
imp 13090 89
imp 13091 89
imp 13066 13092
imp 13093 89
imp 13094 89
all 13095
imp 13096 89
imp 5005 13097
imp 5074 319
imp 13099 89
imp 13098 13100
imp 13101 89
imp 5010 319
imp 9708 662
imp 13104 89
imp 13105 89
imp 485 13106
imp 13107 89
imp 13108 89
all 13109
imp 13110 89
imp 13111 89
all 13112
imp 13113 89
imp 13114 1357
imp 13115 89
imp 13116 89
all 13117
imp 13118 89
imp 13119 8520
imp 13120 89
imp 13121 89
imp 1859 13122
imp 13123 89
imp 13124 89
imp 13103 13125
imp 13126 89
imp 13127 89
all 13128
imp 13129 89
imp 5005 13130
imp 5074 206
imp 13132 89
imp 13131 13133
imp 13134 89
imp 13135 2545
imp 13102 13136
imp 13065 13137
all 13138
all 13139
all 13140
imp 207 13141
imp 4442 13142
imp 5320 2474
imp 13144 89
imp 13145 89
all 13146
imp 13147 89
imp 2442 5269
imp 5263 13149
imp 13150 89
imp 13148 13151
imp 13152 89
imp 13153 89
imp 2472 13154
imp 13155 89
imp 13156 89
imp 5304 13157
imp 13158 89
imp 13159 89
all 13160
imp 13161 89
imp 5217 13162
imp 13163 5345
imp 13164 89
imp 5222 318
imp 1325 5240
all 13167
all 13168
imp 13169 1344
imp 13170 89
imp 13171 89
imp 485 13172
imp 13173 89
imp 13174 89
all 13175
imp 13176 89
imp 13177 89
all 13178
imp 13179 89
imp 13180 1545
imp 13181 89
imp 13182 89
all 13183
imp 13184 89
imp 1551 5269
imp 5263 13186
imp 13187 89
imp 13185 13188
imp 13189 89
imp 13190 89
imp 2494 13191
imp 13192 89
imp 13193 89
imp 13166 13194
imp 13195 89
imp 13196 89
all 13197
imp 13198 89
imp 5217 13199
imp 5285 319
imp 13201 89
imp 13200 13202
imp 13203 89
imp 5222 319
imp 9994 662
imp 13206 89
imp 13207 89
imp 485 13208
imp 13209 89
imp 13210 89
all 13211
imp 13212 89
imp 13213 89
all 13214
imp 13215 89
imp 13216 1357
imp 13217 89
imp 13218 89
all 13219
imp 13220 89
imp 13221 8559
imp 13222 89
imp 13223 89
imp 1859 13224
imp 13225 89
imp 13226 89
imp 13205 13227
imp 13228 89
imp 13229 89
all 13230
imp 13231 89
imp 5217 13232
imp 5285 206
imp 13234 89
imp 13233 13235
imp 13236 89
imp 13237 2545
imp 13204 13238
imp 13165 13239
all 13240
all 13241
all 13242
imp 207 13243
imp 2471 13244
all 13245
spec 2594 1426 5455
spec 13246 2299 13247
spec 13143 1799 13248
mp 2846 13249 5455
mp 2946 13250 5455
spec 13036 1089 13251
spec 12932 490 13252
spec 12816 127 13253
mp 12190 13254 5455
mp 12715 13255 5455
mp 12678 13256 5455
subst 12641 1089 12610 13257 5455
mp 12467 12614 13258
imp 1325 3508
all 13260
all 13261
imp 13262 4000
imp 13263 89
imp 13264 89
imp 485 13265
imp 13266 89
imp 13267 89
all 13268
imp 13269 89
imp 13270 89
all 13271
imp 13272 89
* 1089 127
s 13274
+ 13275 1
= 13276 12479
imp 13277 89
all 13278
imp 13279 89
+ 12484 13274
= 17 13281
imp 13282 89
all 13283
imp 13284 89
imp 13285 89
imp 13280 13286
imp 13287 89
imp 13288 89
imp 12475 13289
imp 13290 89
imp 13291 89
imp 485 13292
imp 13293 89
imp 13294 89
all 13295
imp 13296 89
imp 13297 89
all 13298
imp 13299 89
imp 2938 13300
imp 701 4091
all 13302
all 13303
imp 13304 719
imp 13305 89
imp 13306 89
imp 485 13307
imp 13308 89
imp 13309 89
all 13310
imp 13311 89
imp 13312 89
all 13313
imp 13314 89
+ 2655 490
= 184 13316
imp 13317 89
all 13318
imp 13319 89
imp 13320 4091
all 13321
all 13322
* 1426 127
s 13324
+ 13325 1
+ 1799 142
s 13327
* 13328 5
s 13329
= 13326 13330
imp 13331 89
all 13332
imp 13333 89
* 1 13330
+ 13335 13324
= 17 13336
imp 13337 89
all 13338
imp 13339 89
imp 13340 89
imp 13334 13341
imp 13342 89
imp 13343 89
imp 13323 13344
imp 13345 89
imp 13346 89
imp 485 13347
imp 13348 89
imp 13349 89
all 13350
imp 13351 89
imp 13352 89
all 13353
imp 13354 89
imp 13315 13355
all 13356
imp 3881 3508
all 13358
all 13359
imp 13360 3901
imp 13361 89
imp 13362 89
imp 485 13363
imp 13364 89
imp 13365 89
all 13366
imp 13367 89
imp 13368 89
all 13369
imp 13370 89
imp 701 4357
all 13372
all 13373
imp 13374 719
imp 13375 89
imp 13376 89
imp 485 13377
imp 13378 89
imp 13379 89
all 13380
imp 13381 89
imp 13382 89
all 13383
imp 13384 89
+ 2728 490
= 184 13386
imp 13387 89
all 13388
imp 13389 89
imp 13390 4357
all 13391
all 13392
+ 2299 142
s 13394
* 13395 5
s 13396
= 1629 13397
imp 13398 89
all 13399
imp 13400 89
* 1 13397
+ 13402 1627
= 17 13403
imp 13404 89
all 13405
imp 13406 89
imp 13407 89
imp 13401 13408
imp 13409 89
imp 13410 89
imp 13393 13411
imp 13412 89
imp 13413 89
imp 485 13414
imp 13415 89
imp 13416 89
all 13417
imp 13418 89
imp 13419 89
all 13420
imp 13421 89
imp 13385 13422
all 13423
all 13424
imp 2838 13425
imp 701 4557
all 13427
all 13428
imp 13429 719
imp 13430 89
imp 13431 89
imp 485 13432
imp 13433 89
imp 13434 89
all 13435
imp 13436 89
imp 13437 89
all 13438
imp 13439 89
imp 1623 4557
all 13441
all 13442
imp 13443 1647
imp 13444 89
imp 13445 89
imp 485 13446
imp 13447 89
imp 13448 89
all 13449
imp 13450 89
imp 13451 89
all 13452
imp 13453 89
imp 13440 13454
all 13455
all 13456
imp 13315 13457
all 13458
spec 1664 1426 5455
spec 13459 490 13460
spec 13426 262 13461
mp 13371 13462 5455
spec 13357 127 13463
spec 13301 17 13464
mp 13273 13465 5455
mp 12443 13259 13466
refl 627
law 13468
subst 3480 627 12296 13467 13469
refl 12319
law 13471
subst 12403 12296 627 13470 13472
subst 12322 12323 12313 12401 13473
* 142 262
* 17 13475
* 5 13476
= 1 12321
* 2193 12331
* 127 490
* 13480 2193
= 13481 1
* 5 13475
* 17 13483
* 262 490
* 17 13485
* 127 13486
= 13487 1
* 11508 13475
* 2203 1
* 17 788
= 13490 13491
spec 12339 17 12340
spec 13492 13475 13493
* 69 13475
* 329 13485
* 1 13485
= 13496 13497
refl 13495
law 13499
subst 13498 69 11508 11511 13500
= 1 13496
* 127 70
= 1698 13503
* 299 1
* 142 59
= 13505 13506
all 13507
spec 86 17 5455
spec 13508 5 13509
spec 13504 13475 13510
subst 13502 13495 13484 13511 13500
subst 13488 13495 13489 13501 13512
subst 13488 13489 13477 13494 13513
* 262 12331
* 17 13515
* 490 2193
* 127 13517
= 13518 788
= 13517 1
* 5 2393
* 17 2434
= 13522 70
* 1 490
= 1841 13524
spec 66 262 5455
spec 13525 142 13526
refl 13521
law 13528
subst 13523 2393 13475 13527 13529
* 739 142
* 17 490
* 13532 1
* 17 1841
= 13533 13534
spec 12339 262 12340
spec 13535 142 13536
* 2012 142
* 490 17
* 13539 262
= 13540 12344
spec 13525 5 13526
refl 13538
law 13543
subst 13541 2012 739 13542 13544
= 1 13540
* 13539 1
* 490 70
= 13547 13548
* 575 5
* 13550 1
* 575 59
= 13551 13552
all 13553
spec 86 262 5455
spec 13554 5 13555
spec 13549 142 13556
subst 13546 13538 13515 13557 13544
subst 13520 13538 13531 13545 13558
subst 13520 13531 13521 13537 13559
subst 13520 13521 13483 13530 13560
refl 13516
law 13562
subst 13519 13515 13483 13561 13563
* 13480 1
* 127 1841
= 13565 13566
spec 13508 262 13509
spec 13567 12331 13568
subst 13482 13516 13484 13564 13569
subst 13482 13484 13477 13514 13570
* 2193 299
* 13480 12296
= 13573 13565
refl 13572
law 13575
subst 13574 299 12331 12347 13576
spec 13525 17 13526
subst 12403 12296 2193 13578 13472
subst 12322 13572 13479 13577 13579
subst 12322 13479 13477 13571 13580
subst 13478 12319 13477 13581 13472
* 13475 11508
* 13485 2203
= 13584 1
* 5 2193
* 142 13586
* 17 13480
* 262 13588
= 13589 1
* 142 2193
* 5 13591
* 262 13480
* 17 13593
= 13594 70
= 13593 1
* 2198 262
* 1124 1
* 127 1469
= 13598 13599
spec 13508 142 13509
spec 13600 262 13601
* 161 262
* 1627 490
= 13604 13524
spec 12345 17 12346
refl 13603
law 13607
subst 13605 161 2198 13606 13608
= 1 13604
* 1627 1
* 262 788
= 13611 13612
* 6861 1
* 490 59
= 13614 13615
all 13616
spec 86 142 5455
spec 13617 17 13618
spec 13613 262 13619
subst 13610 13603 13591 13620 13608
subst 13596 13603 13597 13609 13621
subst 13596 13597 13476 13602 13622
refl 13592
law 13624
subst 13595 13591 13476 13623 13625
* 12331 2193
spec 12335 2193 12341
* 299 2193
* 12296 13480
* 1 13480
= 13630 13631
refl 13629
law 13633
subst 13632 299 12331 12347 13634
= 1 13630
* 262 70
= 12309 13637
spec 13617 5 13618
spec 13638 2193 13639
subst 13636 13629 13587 13640 13634
subst 13590 13629 13627 13635 13641
subst 13590 13627 13592 13628 13642
subst 13590 13592 13477 13626 13643
* 262 11508
* 142 13645
* 490 2203
* 262 13647
= 13648 1469
= 13647 1
* 5 12296
* 17 12320
= 13652 70
refl 13651
law 13654
subst 13653 12296 2193 13578 13655
* 739 17
spec 13535 17 13536
* 2012 17
* 13539 127
= 13660 674
refl 13659
law 13662
subst 13661 2012 739 13542 13663
= 1 13660
spec 13549 17 13556
subst 13665 13659 13645 13666 13663
subst 13650 13659 13657 13664 13667
subst 13650 13657 13651 13658 13668
subst 13650 13651 13586 13656 13669
refl 13646
law 13671
subst 13649 13645 13586 13670 13672
* 13485 1
* 262 1841
= 13674 13675
spec 13617 262 13618
spec 13676 11508 13677
subst 13585 13646 13587 13673 13678
subst 13585 13587 13477 13644 13679
* 13475 69
* 13485 329
= 13682 13674
refl 13681
law 13684
subst 13683 69 11508 11511 13685
* 1 329
= 12317 13687
refl 12316
law 13689
subst 13688 2393 13475 13527 13690
subst 12318 13681 13583 13686 13691
subst 12318 13583 13477 13680 13692
subst 12318 13477 12319 13582 13693
subst 12318 12319 12313 13474 13694
= 2684 13687
= 1 2434
= 3922 2655
imp 13698 89
imp 3921 13699
imp 13700 89
imp 13701 89
all 13702
imp 13703 89
imp 3917 13704
imp 13705 89
imp 3913 13706
imp 13707 89
imp 2811 4170
imp 13709 89
imp 13710 89
imp 485 13711
imp 13712 89
imp 13713 89
all 13714
imp 13715 89
imp 13716 89
all 13717
imp 13718 89
imp 2779 206
+ 13550 1
= 13721 2728
imp 13722 89
imp 4190 13723
imp 13724 89
imp 13725 89
all 13726
imp 13727 89
imp 4186 13728
imp 13729 89
imp 13720 13730
imp 13731 89
= 1841 2655
imp 13732 13733
imp 13719 13734
imp 12789 13735
imp 4534 2625
imp 4894 2625
imp 2634 4557
all 13739
all 13740
imp 13741 2672
imp 13742 89
imp 13743 89
imp 485 13744
imp 13745 89
imp 13746 89
all 13747
imp 13748 89
imp 13749 89
all 13750
imp 13751 89
imp 13752 4911
imp 13753 89
imp 13754 89
all 13755
imp 13756 89
imp 13757 8916
imp 13758 89
imp 13759 89
imp 13738 13760
imp 13761 89
imp 13762 89
imp 13737 13763
imp 13764 89
imp 13765 89
all 13766
imp 13767 89
imp 4529 13768
imp 4619 2719
imp 13770 89
imp 13769 13771
imp 13772 89
= 261 2752
imp 13774 89
all 13775
imp 13776 89
+ 2757 142
= 17 13778
imp 13779 89
all 13780
imp 13781 89
imp 13782 89
imp 13777 13783
imp 13784 89
imp 13785 89
imp 12683 13786
imp 13787 89
imp 13788 89
imp 485 13789
imp 13790 89
imp 13791 89
all 13792
imp 13793 89
imp 13794 89
all 13795
imp 13796 89
imp 4961 4519
imp 13797 13798
imp 13773 13799
all 13800
imp 5172 4764
imp 4950 13802
imp 9069 13803
all 13804
all 13805
imp 1543 5322
imp 13807 89
imp 13808 89
all 13809
imp 13810 89
imp 5328 1556
imp 1468 13812
imp 13813 89
imp 13811 13814
imp 13815 89
imp 13816 89
imp 5306 13817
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
imp 5372 4995
imp 1412 13829
imp 13828 13830
all 13831
all 13832
all 13833
spec 1594 2299 5455
spec 13834 1426 13835
spec 13806 490 13836
spec 13801 262 13837
spec 13736 142 13838
mp 12715 13839 5455
mp 13371 13840 5455
mp 13708 13841 5455
refl 2393
law 13843
subst 13697 2393 2299 13842 13844
= 2684 4381
= 330 2299
imp 13847 89
imp 328 13848
imp 13849 89
imp 13850 89
all 13851
imp 13852 89
imp 324 13853
imp 13854 89
imp 320 13855
imp 13856 89
imp 4338 1507
imp 4419 1507
imp 3881 4357
all 13860
all 13861
imp 13862 4221
imp 13863 89
imp 13864 89
imp 485 13865
imp 13866 89
imp 13867 89
all 13868
imp 13869 89
imp 13870 89
all 13871
imp 13872 89
imp 13873 4436
imp 13874 89
imp 13875 89
all 13876
imp 13877 89
imp 13878 4445
imp 13879 89
imp 13880 89
imp 13859 13881
imp 13882 89
imp 13883 89
imp 13858 13884
imp 13885 89
imp 13886 89
all 13887
imp 13888 89
imp 4333 13889
imp 4402 1320
imp 13891 89
imp 13890 13892
imp 13893 89
imp 2927 3115
imp 13895 89
imp 13896 89
imp 485 13897
imp 13898 89
imp 13899 89
all 13900
imp 13901 89
imp 13902 89
all 13903
imp 13904 89
= 300 2655
imp 13906 89
imp 298 13907
imp 13908 89
imp 13909 89
all 13910
imp 13911 89
imp 849 13912
imp 13913 89
imp 11381 13914
imp 13915 89
= 788 2299
imp 13916 13917
imp 13905 13918
imp 13894 13919
imp 4534 2779
imp 2808 4557
all 13922
all 13923
imp 13924 2827
imp 13925 89
imp 13926 89
imp 485 13927
imp 13928 89
imp 13929 89
all 13930
imp 13931 89
imp 13932 89
all 13933
imp 13934 89
imp 13935 4681
imp 13936 89
imp 13937 89
all 13938
imp 13939 89
imp 13940 4690
imp 13941 89
imp 13942 89
imp 6412 13943
imp 13944 89
imp 13945 89
imp 13921 13946
imp 13947 89
imp 13948 89
all 13949
imp 13950 89
imp 4529 13951
imp 4619 1507
imp 13953 89
imp 13952 13954
imp 13955 89
imp 12646 11408
imp 13957 89
imp 13958 89
imp 485 13959
imp 13960 89
imp 13961 89
all 13962
imp 13963 89
imp 13964 89
all 13965
imp 13966 89
imp 4731 4323
imp 13967 13968
imp 13956 13969
all 13970
imp 4950 13798
imp 4936 13972
all 13973
all 13974
imp 1543 5122
imp 13976 89
imp 13977 89
all 13978
imp 13979 89
imp 5128 1556
imp 1468 13981
imp 13982 89
imp 13980 13983
imp 13984 89
imp 13985 89
imp 5106 13986
imp 13987 89
imp 13988 89
imp 1506 13989
imp 13990 89
imp 13991 89
all 13992
imp 13993 89
imp 1505 13994
imp 13995 1574
imp 13996 89
imp 1412 13802
imp 13997 13998
all 13999
all 14000
all 14001
spec 1594 1799 5455
spec 14002 1426 14003
spec 13975 127 14004
spec 13971 17 14005
spec 13920 5 14006
mp 12678 14007 5455
mp 13273 14008 5455
mp 13857 14009 5455
subst 11507 69 1799 14010 11513
refl 2627
law 14012
subst 13846 1799 69 14011 14013
subst 13696 2299 2393 13845 14014
subst 12315 12316 12313 13695 14015
= 5482 2684
imp 14017 89
imp 3786 14018
imp 14019 89
imp 14020 89
all 14021
imp 14022 89
imp 3782 14023
imp 14024 89
imp 3823 14025
imp 14026 89
imp 12193 4637
imp 14028 89
imp 14029 89
imp 485 14030
imp 14031 89
imp 14032 89
all 14033
imp 14034 89
imp 14035 89
all 14036
imp 14037 89
imp 2654 8848
imp 14039 89
imp 14040 89
imp 485 14041
imp 14042 89
imp 14043 89
all 14044
imp 14045 89
imp 14046 89
all 14047
imp 14048 89
= 5509 6307
imp 14050 89
imp 3808 14051
imp 14052 89
imp 14053 89
all 14054
imp 14055 89
imp 3804 14056
imp 14057 89
imp 5507 14058
imp 14059 89
= 3270 2684
imp 14060 14061
imp 14049 14062
imp 12752 14063
= 261 4563
imp 14065 89
all 14066
imp 14067 89
+ 4568 142
= 17 14069
imp 14070 89
all 14071
imp 14072 89
imp 14073 89
imp 14068 14074
imp 14075 89
imp 14076 89
imp 12155 14077
imp 14078 89
imp 14079 89
imp 485 14080
imp 14081 89
imp 14082 89
all 14083
imp 14084 89
imp 14085 89
all 14086
imp 14087 89
= 365 7425
imp 14089 89
imp 364 14090
imp 14091 89
imp 14092 89
all 14093
imp 14094 89
imp 689 14095
imp 14096 89
imp 1302 14097
imp 14098 89
= 59 6307
imp 14099 14100
imp 14088 14101
imp 12856 14102
all 14103
= 365 12251
imp 14105 89
imp 364 14106
imp 14107 89
imp 14108 89
all 14109
imp 14110 89
imp 689 14111
imp 14112 89
imp 1302 14113
imp 14114 89
= 59 7425
imp 14115 14116
imp 4950 14117
imp 12960 14118
all 14119
all 14120
= 12935 0
imp 14122 1244
* 4341 4075
= 64 14124
imp 14125 89
imp 1543 14126
imp 14127 89
imp 14128 89
all 14129
imp 14130 89
imp 14122 89
imp 14132 1556
imp 1468 14133
imp 14134 89
imp 14131 14135
imp 14136 89
imp 14137 89
imp 14123 14138
imp 14139 89
imp 14140 89
imp 1506 14141
imp 14142 89
imp 14143 89
all 14144
imp 14145 89
imp 1505 14146
imp 14147 1574
imp 14148 89
= 365 12935
imp 14150 89
imp 364 14151
imp 14152 89
imp 14153 89
all 14154
imp 14155 89
imp 689 14156
imp 14157 89
imp 1302 14158
imp 14159 89
= 59 12251
imp 14160 14161
imp 1412 14162
imp 14149 14163
all 14164
all 14165
all 14166
spec 1594 2627 5455
spec 14167 1426 14168
spec 14121 1089 14169
spec 14104 627 14170
spec 14064 575 14171
mp 12190 14172 5455
mp 14038 14173 5455
mp 14027 14174 5455
subst 12314 2627 12313 14016 14175
= 1 5481
* 575 627
spec 8063 575 8064
refl 2789
law 14180
subst 14177 2789 14178 14179 14181
subst 12312 2789 12313 14176 14182
subst 12310 627 208 5455 14183
mp 12294 12308 14184
mp 12291 5455 14185
intro 14186
gen 14187
mp 12147 12290 14188
intro 14189
dne 14190
mp 2991 5455 14191
intro 14192
= 1 299
= 1202 0
= 343 2299
imp 14196 89
imp 328 14197
imp 14198 89
imp 14199 89
all 14200
imp 14201 89
imp 324 14202
imp 14203 89
imp 342 14204
imp 14205 89
imp 14206 206
imp 13273 14207
imp 12678 14208
imp 2923 14209
imp 2927 4269
imp 14211 89
imp 14212 89
imp 485 14213
imp 14214 89
imp 14215 89
all 14216
imp 14217 89
imp 14218 89
all 14219
imp 14220 89
imp 4486 206
imp 14221 14222
imp 13894 14223
imp 2803 14224
all 14225
imp 4731 206
imp 4720 14227
imp 4706 14228
imp 4419 14229
all 14230
all 14231
imp 1543 4911
imp 14233 89
imp 14234 89
all 14235
imp 14236 89
imp 4917 1556
imp 1468 14238
imp 14239 89
imp 14237 14240
imp 14241 89
imp 14242 89
imp 4895 14243
imp 14244 89
imp 14245 89
imp 1506 14246
imp 14247 89
imp 14248 89
all 14249
imp 14250 89
imp 1505 14251
imp 14252 1574
imp 14253 89
imp 4961 206
imp 1412 14255
imp 14254 14256
imp 4664 14257
all 14258
all 14259
all 14260
spec 2603 1426 5455
spec 14261 1089 14262
spec 14232 17 14263
spec 14226 5 14264
spec 14210 1 14265
mp 3322 14266 5455
mp 2965 14267 5455
mp 2979 14268 5455
mp 2990 14269 5455
subst 3183 1 0 14270 6675
mul0 127
law 14272
subst 14195 0 1 14271 14273
refl 788
law 14275
subst 14194 788 0 14274 14276
= 7871 2684
imp 14278 89
imp 3786 14279
imp 14280 89
imp 14281 89
all 14282
imp 14283 89
imp 3782 14284
imp 14285 89
imp 7870 14286
imp 14287 89
imp 14288 206
imp 14038 14289
imp 12190 14290
imp 2628 14291
= 261 2658
imp 14293 89
all 14294
imp 14295 89
+ 2663 142
= 17 14297
imp 14298 89
all 14299
imp 14300 89
imp 14301 89
imp 14296 14302
imp 14303 89
imp 14304 89
imp 2654 14305
imp 14306 89
imp 14307 89
imp 485 14308
imp 14309 89
imp 14310 89
all 14311
imp 14312 89
imp 14313 89
all 14314
imp 14315 89
= 365 6307
imp 14317 89
imp 364 14318
imp 14319 89
imp 14320 89
all 14321
imp 14322 89
imp 689 14323
imp 14324 89
imp 1302 14325
imp 14326 89
imp 14327 206
imp 14316 14328
imp 12752 14329
imp 7280 14330
all 14331
imp 12249 1244
imp 4679 12253
imp 14334 89
imp 14335 89
all 14336
imp 14337 89
imp 14338 12840
imp 14339 89
imp 14340 89
imp 14333 14341
imp 14342 89
imp 14343 89
imp 4663 14344
imp 14345 89
imp 14346 89
all 14347
imp 14348 89
imp 4529 14349
imp 14350 4704
imp 14351 89
imp 14099 206
imp 4720 14353
imp 14352 14354
imp 7423 14355
all 14356
all 14357
imp 1543 12937
imp 14359 89
imp 14360 89
all 14361
imp 14362 89
imp 12943 1556
imp 1468 14364
imp 14365 89
imp 14363 14366
imp 14367 89
imp 14368 89
imp 12934 14369
imp 14370 89
imp 14371 89
imp 1506 14372
imp 14373 89
imp 14374 89
all 14375
imp 14376 89
imp 1505 14377
imp 14378 1574
imp 14379 89
imp 14115 206
imp 1412 14381
imp 14380 14382
imp 12249 14383
all 14384
all 14385
all 14386
spec 2603 5953 5455
spec 14387 1089 14388
spec 14358 627 14389
spec 14332 575 14390
spec 14292 490 14391
= 4132 0
refl 1426
law 14394
subst 4057 1426 0 5455 14395
mul0 1799
law 14397
subst 14393 0 1426 14396 14398
mp 7025 14392 14399
mp 2723 14400 5455
mp 2777 14401 5455
mp 2801 14402 5455
subst 8228 0 788 14277 14403
mp 2991 5455 14404
intro 14405
mp 3345 14193 14406
intro 14407
dne 14408
mp 2991 5455 14409
intro 14410
= 6862 2655
imp 14412 89
imp 3921 14413
imp 14414 89
imp 14415 89
all 14416
imp 14417 89
imp 3917 14418
imp 14419 89
imp 6860 14420
imp 14421 89
imp 14422 206
imp 13371 14423
imp 12715 14424
imp 2803 14425
imp 2811 6970
imp 14427 89
imp 14428 89
imp 485 14429
imp 14430 89
imp 14431 89
all 14432
imp 14433 89
imp 14434 89
all 14435
imp 14436 89
imp 14437 14227
imp 12789 14438
imp 4419 14439
all 14440
imp 4679 4911
imp 14442 89
imp 14443 89
all 14444
imp 14445 89
imp 14446 8916
imp 14447 89
imp 14448 89
imp 4895 14449
imp 14450 89
imp 14451 89
imp 4663 14452
imp 14453 89
imp 14454 89
all 14455
imp 14456 89
imp 4529 14457
imp 14458 4704
imp 14459 89
imp 4720 14255
imp 14460 14461
imp 4664 14462
all 14463
all 14464
imp 5172 206
imp 1412 14466
imp 13997 14467
imp 4894 14468
all 14469
all 14470
all 14471
spec 2603 1799 5455
spec 14472 1089 14473
spec 14465 262 14474
spec 14441 142 14475
spec 14426 127 14476
mp 2923 14477 5455
mp 2865 14478 5455
mp 2901 14479 5455
mp 2921 14480 5455
refl 127
law 14482
subst 1499 127 0 14481 14483
subst 1764 0 127 14484 12042
subst 14194 788 0 14485 14276
* 1 1799
= 14487 0
refl 1799
law 14489
subst 4327 1799 0 5455 14490
spec 49 1426 5455
subst 14488 0 1799 14491 14492
mp 7025 14392 14493
mp 2723 14494 5455
mp 2777 14495 5455
mp 2801 14496 5455
subst 8228 0 788 14486 14497
mp 2991 5455 14498
intro 14499
mp 2946 14411 14500
intro 14501
dne 14502
intro 14503
intro 14504
intro 14505
intro 14506
intro 14507
intro 14508
intro 14509
intro 14510
intro 14511
gen 14512
gen 14513
gen 14514
gen 14515
gen 14516
gen 14517
gen 14518
gen 14519
gen 14520
gen 14521
gen 14522
gen 14523
mp 3012 12144 14524
intro 14525
imp 1796 1320
imp 2779 1320
imp 11057 3951
imp 14529 89
imp 14530 89
imp 485 14531
imp 14532 89
imp 14533 89
all 14534
imp 14535 89
imp 14536 89
all 14537
imp 14538 89
imp 14539 10950
imp 14540 89
imp 14541 89
all 14542
imp 14543 89
imp 10956 1883
imp 1840 14545
imp 14546 89
imp 14544 14547
imp 14548 89
imp 14549 89
imp 14528 14550
imp 14551 89
imp 14552 89
imp 14527 14553
imp 14554 89
imp 14555 89
all 14556
imp 14557 89
imp 11667 14558
imp 11669 1244
imp 14560 89
imp 14559 14561
imp 14562 89
imp 1355 250
imp 14563 14564
imp 2368 3524
imp 14566 89
imp 14567 89
all 14568
imp 14569 89
imp 3530 2378
imp 2281 14571
imp 14572 89
imp 14570 14573
imp 14574 89
imp 14575 89
imp 10993 14576
imp 14577 89
imp 14578 89
imp 2354 14579
imp 14580 89
imp 14581 89
all 14582
imp 14583 89
imp 2568 14584
imp 14585 2577
imp 14586 89
imp 11857 250
imp 14587 14588
all 14589
imp 2719 318
imp 1355 3852
imp 14592 89
imp 14593 89
all 14594
imp 14595 89
imp 3858 1207
imp 1200 14597
imp 14598 89
imp 14596 14599
imp 14600 89
imp 14601 89
imp 14591 14602
imp 14603 89
imp 14604 89
imp 1319 14605
imp 14606 89
imp 14607 89
all 14608
imp 14609 89
imp 1318 14610
imp 14611 1381
imp 14612 89
imp 14613 731
all 14614
all 14615
spec 1387 142 5455
spec 14616 127 14617
spec 14590 17 14618
spec 14565 5 14619
mp 1576 14620 5455
mp 1412 14621 5455
mp 689 10872 14622
mp 10867 14623 11028
intro 14624
mp 2471 10866 14625
* 0 208
= 236 14627
= 235 14627
imp 14629 318
spec 11041 0 11042
spec 14630 1 14631
= 70 48
* 0 17
* 0 127
= 1 14635
spec 49 17 5455
refl 14634
law 14638
subst 14636 14634 0 14637 14639
subst 4487 0 14634 14640 5455
= 330 490
imp 14642 89
imp 328 14643
imp 14644 89
imp 14645 89
all 14646
imp 14647 89
imp 324 14648
imp 14649 89
imp 320 14650
imp 14651 89
imp 2297 1507
imp 2778 1507
imp 11130 3524
imp 14655 89
imp 14656 89
all 14657
imp 14658 89
imp 14659 14573
imp 14660 89
imp 14661 89
imp 14654 14662
imp 14663 89
imp 14664 89
imp 14653 14665
imp 14666 89
imp 14667 89
all 14668
imp 14669 89
imp 2568 14670
imp 2570 1320
imp 14672 89
imp 14671 14673
imp 14674 89
= 300 575
imp 14676 89
imp 298 14677
imp 14678 89
imp 14679 89
all 14680
imp 14681 89
imp 849 14682
imp 14683 89
imp 11381 14684
imp 14685 89
= 788 490
imp 14686 14687
imp 3126 14688
imp 14675 14689
imp 10877 2779
imp 11157 3852
imp 14692 89
imp 14693 89
all 14694
imp 14695 89
imp 3858 10899
imp 3222 14697
imp 14698 89
imp 14696 14699
imp 14700 89
imp 14701 89
imp 3778 14702
imp 14703 89
imp 14704 89
imp 14691 14705
imp 14706 89
imp 14707 89
all 14708
imp 14709 89
imp 2292 14710
imp 10915 1507
imp 14712 89
imp 14711 14713
imp 14714 89
imp 11057 11408
imp 14716 89
imp 14717 89
imp 485 14718
imp 14719 89
imp 14720 89
all 14721
imp 14722 89
imp 14723 89
all 14724
imp 14725 89
imp 14726 11465
imp 14715 14727
all 14728
imp 3375 11492
imp 3748 14730
all 14731
all 14732
imp 1543 3339
imp 14734 89
imp 14735 89
all 14736
imp 14737 89
imp 3345 1556
imp 1468 14739
imp 14740 89
imp 14738 14741
imp 14742 89
imp 14743 89
imp 3323 14744
imp 14745 89
imp 14746 89
imp 1506 14747
imp 14748 89
imp 14749 89
all 14750
imp 14751 89
imp 1505 14752
imp 14753 1574
imp 14754 89
imp 3386 3223
imp 1412 14756
imp 14755 14757
all 14758
all 14759
all 14760
spec 1594 262 5455
spec 14761 142 14762
spec 14733 127 14763
spec 14729 17 14764
spec 14690 5 14765
mp 14563 14766 5455
mp 11547 14767 5455
mp 14652 14768 5455
subst 11048 262 14634 14641 14769
subst 11046 69 14634 14770 11514
subst 14633 17 208 5455 14771
mp 14628 14632 14772
mp 319 5455 14773
intro 14774
gen 14775
mp 10865 14626 14776
intro 14777
dne 14778
intro 14779
intro 14780
intro 14781
intro 14782
gen 14783
gen 14784
gen 14785
gen 14786
gen 14787
mp 2604 14526 14788
intro 14789
= 1 18
= 13 0
mp 2576 5455 5455
intro 14793
intro 14794
mp 2578 5455 14795
intro 14796
dne 14797
mp 2570 14798 5455
subst 1232 5 0 14799 11027
= 2 0
mp 2581 5455 5455
intro 14802
intro 14803
mp 2583 5455 14804
intro 14805
dne 14806
mp 2570 14807 5455
subst 3183 1 0 14808 6675
add0 0
law 14810
subst 14801 0 1 14809 14811
subst 14792 0 5 14800 14812
refl 8
law 14814
subst 14791 8 0 14813 14815
mp 2571 5455 5455
intro 14817
intro 14818
mp 2573 5455 14819
intro 14820
dne 14821
mp 2570 14822 5455
subst 3387 0 8 14816 14823
mp 2545 5455 14824
intro 14825
= 2434 0
imp 14827 1320
= 64 4191
imp 14829 89
imp 10889 14830
imp 14831 89
imp 14832 89
all 14833
imp 14834 89
imp 14827 89
imp 14836 10899
imp 3222 14837
imp 14838 89
imp 14835 14839
imp 14840 89
imp 14841 89
imp 14828 14842
imp 14843 89
imp 14844 89
imp 10878 14845
imp 14846 89
imp 14847 89
all 14848
imp 14849 89
imp 10877 1244
imp 2779 1244
imp 1512 3437
all 14853
all 14854
imp 14855 1532
imp 14856 89
imp 14857 89
imp 485 14858
imp 14859 89
imp 14860 89
all 14861
imp 14862 89
imp 14863 89
all 14864
imp 14865 89
imp 14866 10950
imp 14867 89
imp 14868 89
all 14869
imp 14870 89
imp 10956 10899
imp 3222 14872
imp 14873 89
imp 14871 14874
imp 14875 89
imp 14876 89
imp 14852 14877
imp 14878 89
imp 14879 89
imp 14851 14880
imp 14881 89
imp 14882 89
all 14883
imp 14884 89
= 127 25
imp 11787 14886
imp 14885 14887
imp 14850 14888
= 4191 0
imp 14890 1507
= 64 2789
imp 14892 89
imp 11348 14893
imp 14894 89
imp 14895 89
all 14896
imp 14897 89
imp 14890 89
imp 14899 3275
imp 3268 14900
imp 14901 89
imp 14898 14902
imp 14903 89
imp 14904 89
imp 14891 14905
imp 14906 89
imp 14907 89
imp 11337 14908
imp 14909 89
imp 14910 89
all 14911
imp 14912 89
imp 10948 3524
imp 14914 89
imp 14915 89
all 14916
imp 14917 89
imp 14918 3708
imp 14919 89
imp 14920 89
imp 10993 14921
imp 14922 89
imp 14923 89
imp 10936 14924
imp 14925 89
imp 14926 89
all 14927
imp 14928 89
= 142 8
imp 11238 14930
imp 14929 14931
imp 14913 14932
all 14933
imp 3491 318
imp 13262 1344
imp 14936 89
imp 14937 89
imp 485 14938
imp 14939 89
imp 14940 89
all 14941
imp 14942 89
imp 14943 89
all 14944
imp 14945 89
imp 14946 3852
imp 14947 89
imp 14948 89
all 14949
imp 14950 89
imp 14951 5689
imp 14952 89
imp 14953 89
imp 14591 14954
imp 14955 89
imp 14956 89
imp 14935 14957
imp 14958 89
imp 14959 89
all 14960
imp 14961 89
imp 2778 319
imp 8132 3524
imp 14964 89
imp 14965 89
all 14966
imp 14967 89
imp 14968 3539
imp 14969 89
imp 14970 89
imp 14963 14971
imp 14972 89
imp 14973 89
imp 8120 14974
imp 14975 89
imp 14976 89
all 14977
imp 14978 89
imp 14979 2545
imp 14962 14980
imp 6791 14981
all 14982
all 14983
= 4650 0
imp 14985 1244
* 1426 262
= 64 14987
imp 14988 89
imp 2938 14989
imp 14990 89
imp 14991 89
all 14992
imp 14993 89
imp 14985 89
imp 14995 2702
imp 2695 14996
imp 14997 89
imp 14994 14998
imp 14999 89
imp 15000 89
imp 14986 15001
imp 15002 89
imp 15003 89
imp 2922 15004
imp 15005 89
imp 15006 89
all 15007
imp 15008 89
imp 2624 318
imp 2625 318
imp 8339 1344
imp 15012 89
imp 15013 89
imp 485 15014
imp 15015 89
imp 15016 89
all 15017
imp 15018 89
imp 15019 89
all 15020
imp 15021 89
imp 15022 3725
imp 15023 89
imp 15024 89
all 15025
imp 15026 89
imp 15027 5840
imp 15028 89
imp 15029 89
imp 15011 15030
imp 15031 89
imp 15032 89
imp 15010 15033
imp 15034 89
imp 15035 89
all 15036
imp 15037 89
imp 6662 1357
imp 15039 89
imp 15040 89
all 15041
imp 15042 89
imp 1363 2702
imp 2695 15044
imp 15045 89
imp 15043 15046
imp 15047 89
imp 15048 89
imp 1859 15049
imp 15050 89
imp 15051 89
imp 11271 15052
imp 15053 89
imp 15054 89
all 15055
imp 15056 89
imp 15057 2545
imp 15038 15058
imp 15009 15059
all 15060
all 15061
all 15062
imp 207 15063
imp 1551 15064
imp 2292 15065
imp 6031 2474
imp 15067 89
imp 15068 89
all 15069
imp 15070 89
imp 2442 4137
imp 4131 15072
imp 15073 89
imp 15071 15074
imp 15075 89
imp 15076 89
imp 2472 15077
imp 15078 89
imp 15079 89
imp 6016 15080
imp 15081 89
imp 15082 89
all 15083
imp 15084 89
imp 4068 318
imp 1325 4091
all 15087
all 15088
imp 15089 1344
imp 15090 89
imp 15091 89
imp 485 15092
imp 15093 89
imp 15094 89
all 15095
imp 15096 89
imp 15097 89
all 15098
imp 15099 89
imp 15100 1545
imp 15101 89
imp 15102 89
all 15103
imp 15104 89
imp 1551 4137
imp 4131 15106
imp 15107 89
imp 15105 15108
imp 15109 89
imp 15110 89
imp 2494 15111
imp 15112 89
imp 15113 89
imp 15086 15114
imp 15115 89
imp 15116 89
all 15117
imp 15118 89
imp 4068 319
imp 4709 662
imp 15121 89
imp 15122 89
imp 485 15123
imp 15124 89
imp 15125 89
all 15126
imp 15127 89
imp 15128 89
all 15129
imp 15130 89
imp 15131 1357
imp 15132 89
imp 15133 89
all 15134
imp 15135 89
imp 1363 4137
imp 4131 15137
imp 15138 89
imp 15136 15139
imp 15140 89
imp 15141 89
imp 1859 15142
imp 15143 89
imp 15144 89
imp 15120 15145
imp 15146 89
imp 15147 89
all 15148
imp 15149 89
imp 15150 2545
imp 15119 15151
imp 15085 15152
all 15153
all 15154
all 15155
imp 207 15156
imp 2471 15157
imp 3233 15158
all 15159
spec 2556 262 5455
spec 15160 142 15161
spec 15066 127 15162
mp 2568 15163 5455
mp 1363 15164 5455
mp 1257 15165 5455
spec 14984 17 15166
spec 14934 5 15167
spec 14889 1 15168
mp 2569 5455 5455
intro 15170
intro 15171
mp 2573 5455 15172
intro 15173
dne 15174
mp 2568 15175 5455
mp 2493 15169 15176
mp 2575 5455 5455
intro 15178
intro 15179
mp 2578 5455 15180
intro 15181
dne 15182
mp 2568 15183 5455
mp 2513 15177 15184
mp 2580 5455 5455
intro 15186
intro 15187
mp 2583 5455 15188
intro 15189
dne 15190
mp 2568 15191 5455
mp 2544 15185 15192
mp 2545 5455 15193
intro 15194
mp 2570 14826 15195
intro 15196
dne 15197
intro 15198
intro 15199
intro 15200
gen 15201
gen 15202
gen 15203
intro 15204
intro 15205
gen 15206
gen 15207
gen 15208
mp 2595 14790 15209
intro 15210
= 127 18
imp 10877 318
imp 5759 1344
imp 15214 89
imp 15215 89
imp 485 15216
imp 15217 89
imp 15218 89
all 15219
imp 15220 89
imp 15221 89
all 15222
imp 15223 89
imp 15224 1545
imp 15225 89
imp 15226 89
all 15227
imp 15228 89
imp 15229 10902
imp 15230 89
imp 15231 89
imp 2494 15232
imp 15233 89
imp 15234 89
imp 15213 15235
imp 15236 89
imp 15237 89
all 15238
= 142 2390
imp 6768 319
imp 8132 6771
imp 15242 89
imp 15243 89
all 15244
imp 15245 89
imp 15246 6780
imp 15247 89
imp 15248 89
imp 15241 15249
imp 15250 89
imp 15251 89
imp 8120 15252
imp 15253 89
imp 15254 89
all 15255
imp 15256 89
+ 142 127
= 1 15258
imp 15257 15259
imp 10877 2391
imp 14827 2391
imp 2400 3437
all 15263
all 15264
imp 15265 2421
imp 15266 89
imp 15267 89
imp 485 15268
imp 15269 89
imp 15270 89
all 15271
imp 15272 89
imp 15273 89
all 15274
imp 15275 89
= 2433 4191
imp 15277 89
imp 15276 15278
imp 15279 89
imp 15280 89
all 15281
imp 15282 89
= 7848 69
imp 15284 89
all 15285
imp 15286 89
imp 15287 89
imp 14836 15288
imp 3222 15289
imp 15290 89
imp 15283 15291
imp 15292 89
imp 15293 89
imp 15262 15294
imp 15295 89
imp 15296 89
imp 15261 15297
imp 15298 89
= 15258 0
imp 3238 15300
imp 14890 15300
+ 1426 1089
= 184 15303
imp 15304 89
all 15305
imp 15306 89
imp 15307 2744
all 15308
all 15309
+ 627 575
s 15311
* 15312 5
s 15313
= 284 15314
imp 15315 89
all 15316
imp 15317 89
* 1 15314
+ 15319 127
= 17 15320
imp 15321 89
all 15322
imp 15323 89
imp 15324 89
imp 15318 15325
imp 15326 89
imp 15327 89
imp 15310 15328
imp 15329 89
imp 15330 89
imp 485 15331
imp 15332 89
imp 15333 89
all 15334
imp 15335 89
imp 15336 89
all 15337
imp 15338 89
imp 15339 14893
imp 15340 89
imp 15341 89
all 15342
imp 15343 89
imp 15344 14902
imp 15345 89
imp 15346 89
imp 15302 15347
imp 15348 89
imp 15349 89
imp 15301 15350
imp 15351 89
imp 6822 319
imp 6662 6825
imp 15354 89
imp 15355 89
all 15356
imp 15357 89
imp 15358 6834
imp 15359 89
imp 15360 89
imp 15353 15361
imp 15362 89
imp 15363 89
imp 11271 15364
imp 15365 89
imp 15366 89
all 15367
imp 15368 89
+ 262 142
= 1 15370
imp 15369 15371
all 15372
imp 15352 15373
imp 6908 319
imp 15131 6911
imp 15376 89
imp 15377 89
all 15378
imp 15379 89
imp 15380 6920
imp 15381 89
imp 15382 89
imp 15375 15383
imp 15384 89
imp 15385 89
imp 15120 15386
imp 15387 89
imp 15388 89
all 15389
imp 15390 89
imp 15391 1232
all 15392
imp 15254 15393
all 15394
imp 12605 1357
imp 15396 89
imp 15397 89
all 15398
imp 15399 89
imp 1363 4386
imp 4380 15401
imp 15402 89
imp 15400 15403
imp 15404 89
imp 15405 89
imp 1859 15406
imp 15407 89
imp 15408 89
imp 12790 15409
imp 15410 89
imp 15411 89
all 15412
imp 15413 89
imp 15414 1232
all 15415
imp 11287 15416
all 15417
all 15418
spec 1911 575 5455
spec 15419 2434 15420
spec 15395 2390 15421
spec 15374 59 15422
= 1457 575
imp 15424 89
imp 14866 15425
imp 15426 89
imp 15427 89
all 15428
imp 15429 89
= 7848 17
imp 15431 89
all 15432
imp 15433 89
imp 15434 89
imp 10956 15435
imp 3222 15436
imp 15437 89
imp 15430 15438
imp 15439 89
imp 15440 89
imp 14852 15441
imp 15442 89
imp 15443 89
imp 14851 15444
imp 15445 89
imp 3238 1320
imp 2778 1320
imp 2872 3951
imp 15449 89
imp 15450 89
imp 485 15451
imp 15452 89
imp 15453 89
all 15454
imp 15455 89
imp 15456 89
all 15457
imp 15458 89
= 674 627
imp 15460 89
imp 15459 15461
imp 15462 89
imp 15463 89
all 15464
imp 15465 89
= 3270 127
imp 15467 89
all 15468
imp 15469 89
imp 15470 89
imp 3530 15471
imp 3268 15472
imp 15473 89
imp 15466 15474
imp 15475 89
imp 15476 89
imp 15448 15477
imp 15478 89
imp 15479 89
imp 15447 15480
imp 15481 89
imp 3337 10950
imp 15483 89
imp 15484 89
all 15485
imp 15486 89
imp 15487 10959
imp 15488 89
imp 15489 89
imp 14852 15490
imp 15491 89
imp 15492 89
imp 3321 15493
imp 15494 89
* 1 163
= 15496 2789
imp 15497 89
imp 15339 15498
imp 15499 89
imp 15500 89
all 15501
imp 15502 89
= 3270 163
imp 15504 89
all 15505
imp 15506 89
imp 15507 89
imp 14899 15508
imp 3268 15509
imp 15510 89
imp 15503 15511
imp 15512 89
imp 15513 89
imp 15302 15514
imp 15515 89
imp 15516 89
imp 15301 15517
imp 15518 89
imp 15495 15519
imp 15482 15520
imp 10956 15521
imp 3530 15522
imp 3486 15523
imp 3491 1507
imp 2719 1507
imp 13360 4221
imp 15527 89
imp 15528 89
imp 485 15529
imp 15530 89
imp 15531 89
all 15532
imp 15533 89
imp 15534 89
all 15535
imp 15536 89
= 1457 1089
imp 15538 89
imp 15537 15539
imp 15540 89
imp 15541 89
all 15542
imp 15543 89
= 3531 17
imp 15545 89
all 15546
imp 15547 89
imp 15548 89
imp 3858 15549
imp 2608 15550
imp 15551 89
imp 15544 15552
imp 15553 89
imp 15554 89
imp 15526 15555
imp 15556 89
imp 15557 89
imp 15525 15558
imp 15559 89
imp 5735 3524
imp 15561 89
imp 15562 89
all 15563
imp 15564 89
imp 15565 3539
imp 15566 89
imp 15567 89
imp 15448 15568
imp 15569 89
imp 15570 89
imp 5720 15571
imp 15572 89
= 15370 0
imp 3491 15574
imp 6768 15574
+ 1799 1426
= 184 15577
imp 15578 89
all 15579
imp 15580 89
imp 15581 3508
all 15582
all 15583
s 2396
* 15585 5
s 15586
= 284 15587
imp 15588 89
all 15589
imp 15590 89
* 1 15587
+ 15592 127
= 17 15593
imp 15594 89
all 15595
imp 15596 89
imp 15597 89
imp 15591 15598
imp 15599 89
imp 15600 89
imp 15584 15601
imp 15602 89
imp 15603 89
imp 485 15604
imp 15605 89
imp 15606 89
all 15607
imp 15608 89
imp 15609 89
all 15610
imp 15611 89
= 2433 5481
imp 15613 89
imp 15612 15614
imp 15615 89
imp 15616 89
all 15617
imp 15618 89
= 3531 69
imp 15620 89
all 15621
imp 15622 89
imp 15623 89
imp 6777 15624
imp 2608 15625
imp 15626 89
imp 15619 15627
imp 15628 89
imp 15629 89
imp 15576 15630
imp 15631 89
imp 15632 89
imp 15575 15633
imp 15634 89
imp 15573 15635
imp 15560 15636
imp 3530 15637
imp 3858 15638
imp 2619 15639
all 15640
imp 2625 2779
= 1457 1426
imp 15643 89
imp 2838 15644
imp 15645 89
imp 15646 89
all 15647
imp 15648 89
= 2697 17
imp 15650 89
all 15651
imp 15652 89
imp 15653 89
imp 3731 15654
imp 2695 15655
imp 15656 89
imp 15649 15657
imp 15658 89
imp 15659 89
imp 15642 15660
imp 15661 89
imp 15662 89
imp 2802 15663
imp 15664 89
imp 15022 3852
imp 15666 89
imp 15667 89
all 15668
imp 15669 89
imp 15670 3861
imp 15671 89
imp 15672 89
imp 14591 15673
imp 15674 89
imp 15675 89
imp 15010 15676
imp 15677 89
+ 490 17
= 15679 0
imp 2624 15680
imp 6822 15680
+ 2299 627
= 184 15683
imp 15684 89
all 15685
imp 15686 89
imp 15687 2651
all 15688
all 15689
+ 1426 490
s 15691
* 15692 5
s 15693
= 284 15694
imp 15695 89
all 15696
imp 15697 89
* 1 15694
+ 15699 127
= 17 15700
imp 15701 89
all 15702
imp 15703 89
imp 15704 89
imp 15698 15705
imp 15706 89
imp 15707 89
imp 15690 15708
imp 15709 89
imp 15710 89
imp 485 15711
imp 15712 89
imp 15713 89
all 15714
imp 15715 89
imp 15716 89
all 15717
imp 15718 89
= 2433 5494
imp 15720 89
imp 15719 15721
imp 15722 89
imp 15723 89
all 15724
imp 15725 89
= 2697 69
imp 15727 89
all 15728
imp 15729 89
imp 15730 89
imp 6831 15731
imp 2695 15732
imp 15733 89
imp 15726 15734
imp 15735 89
imp 15736 89
imp 15682 15737
imp 15738 89
imp 15739 89
imp 15681 15740
imp 15741 89
imp 15678 15742
imp 15665 15743
imp 3858 15744
imp 3731 15745
imp 4063 15746
all 15747
all 15748
= 1457 1799
imp 15750 89
imp 6031 15751
imp 15752 89
imp 15753 89
all 15754
imp 15755 89
= 4132 17
imp 15757 89
all 15758
imp 15759 89
imp 15760 89
imp 3345 15761
imp 4131 15762
imp 15763 89
imp 15756 15764
imp 15765 89
imp 15766 89
imp 3323 15767
imp 15768 89
imp 15769 89
imp 6016 15770
imp 15771 89
imp 15100 3725
imp 15773 89
imp 15774 89
all 15775
imp 15776 89
imp 15777 4140
imp 15778 89
imp 15779 89
imp 15011 15780
imp 15781 89
imp 15782 89
imp 15086 15783
imp 15784 89
imp 4068 2391
imp 6908 2391
imp 2400 4091
all 15788
all 15789
imp 15790 2421
imp 15791 89
imp 15792 89
imp 485 15793
imp 15794 89
imp 15795 89
all 15796
imp 15797 89
imp 15798 89
all 15799
imp 15800 89
= 2433 5953
imp 15802 89
imp 15801 15803
imp 15804 89
imp 15805 89
all 15806
imp 15807 89
= 4132 69
imp 15809 89
all 15810
imp 15811 89
imp 15812 89
imp 6917 15813
imp 4131 15814
imp 15815 89
imp 15808 15816
imp 15817 89
imp 15818 89
imp 15787 15819
imp 15820 89
imp 15821 89
imp 15786 15822
imp 15823 89
imp 15785 15824
imp 15772 15825
imp 3731 15826
imp 3345 15827
imp 4333 15828
all 15829
all 15830
all 15831
= 1457 2299
imp 15833 89
imp 4434 15834
imp 15835 89
imp 15836 89
all 15837
imp 15838 89
= 4381 17
imp 15840 89
all 15841
imp 15842 89
imp 15843 89
imp 2946 15844
imp 4380 15845
imp 15846 89
imp 15839 15847
imp 15848 89
imp 15849 89
imp 2924 15850
imp 15851 89
imp 15852 89
imp 4418 15853
imp 15854 89
imp 12222 1357
imp 15856 89
imp 15857 89
all 15858
imp 15859 89
imp 15860 15403
imp 15861 89
imp 15862 89
imp 1321 15863
imp 15864 89
imp 15865 89
imp 12207 15866
imp 15867 89
imp 4338 2391
* 1799 142
= 15870 0
imp 15871 2391
imp 2400 4357
all 15873
all 15874
imp 15875 2421
imp 15876 89
imp 15877 89
imp 485 15878
imp 15879 89
imp 15880 89
all 15881
imp 15882 89
imp 15883 89
all 15884
imp 15885 89
* 2299 262
= 2433 15887
imp 15888 89
imp 15886 15889
imp 15890 89
imp 15891 89
all 15892
imp 15893 89
imp 15871 89
= 4381 69
imp 15896 89
all 15897
imp 15898 89
imp 15899 89
imp 15895 15900
imp 4380 15901
imp 15902 89
imp 15894 15903
imp 15904 89
imp 15905 89
imp 15872 15906
imp 15907 89
imp 15908 89
imp 15869 15909
imp 15910 89
imp 15868 15911
imp 15855 15912
imp 1363 15913
imp 2946 15914
imp 4529 15915
all 15916
all 15917
all 15918
all 15919
imp 4679 2331
imp 15921 89
imp 15922 89
all 15923
imp 15924 89
= 4598 17
imp 15926 89
all 15927
imp 15928 89
imp 15929 89
imp 1551 15930
imp 4597 15931
imp 15932 89
imp 15925 15933
imp 15934 89
imp 15935 89
imp 1508 15936
imp 15937 89
imp 15938 89
imp 4663 15939
imp 15940 89
imp 12872 1357
imp 15942 89
imp 15943 89
all 15944
imp 15945 89
imp 1363 4603
imp 4597 15947
imp 15948 89
imp 15946 15949
imp 15950 89
imp 15951 89
imp 1321 15952
imp 15953 89
imp 15954 89
imp 12857 15955
imp 15956 89
imp 4534 2391
imp 2400 4557
all 15959
all 15960
imp 15961 2421
imp 15962 89
imp 15963 89
imp 485 15964
imp 15965 89
imp 15966 89
all 15967
imp 15968 89
imp 15969 89
all 15970
imp 15971 89
imp 15972 2436
imp 15973 89
imp 15974 89
all 15975
imp 15976 89
= 4598 69
imp 15978 89
all 15979
imp 15980 89
imp 15981 89
imp 2442 15982
imp 4597 15983
imp 15984 89
imp 15977 15985
imp 15986 89
imp 15987 89
imp 2395 15988
imp 15989 89
imp 15990 89
imp 15958 15991
imp 15992 89
imp 15957 15993
imp 15941 15994
imp 1363 15995
imp 1551 15996
imp 4774 15997
all 15998
all 15999
all 16000
all 16001
all 16002
spec 2469 575 5455
spec 16003 490 16004
spec 15920 262 16005
spec 15832 127 16006
spec 15749 17 16007
spec 15641 5 16008
spec 15524 1 16009
mp 3233 16010 5455
mp 10956 16011 5455
mp 1551 16012 5455
mp 15446 16013 5455
mp 15237 16014 5455
mp 15299 15423 16015
spec 15260 142 16016
mp 14913 16017 5455
mp 15240 5455 16018
intro 16019
gen 16020
mp 15239 5455 16021
intro 16022
dne 16023
mp 15212 5455 16024
intro 16025
gen 16026
mp 2512 5455 16027
intro 16028
dne 16029
intro 16030
intro 16031
intro 16032
gen 16033
gen 16034
gen 16035
intro 16036
intro 16037
intro 16038
gen 16039
gen 16040
gen 16041
mp 2557 15211 16042
intro 16043
imp 10877 15300
imp 14827 15300
imp 15307 3437
all 16047
all 16048
imp 16049 15328
imp 16050 89
imp 16051 89
imp 485 16052
imp 16053 89
imp 16054 89
all 16055
imp 16056 89
imp 16057 89
all 16058
imp 16059 89
= 13687 4191
imp 16061 89
imp 16060 16062
imp 16063 89
imp 16064 89
all 16065
imp 16066 89
= 7848 329
imp 16068 89
all 16069
imp 16070 89
imp 16071 89
imp 14836 16072
imp 3222 16073
imp 16074 89
imp 16067 16075
imp 16076 89
imp 16077 89
imp 16046 16078
imp 16079 89
imp 16080 89
imp 16045 16081
imp 16082 89
imp 14866 2331
imp 16084 89
imp 16085 89
all 16086
imp 16087 89
imp 1551 15435
imp 3222 16089
imp 16090 89
imp 16088 16091
imp 16092 89
imp 16093 89
imp 1508 16094
imp 16095 89
imp 16096 89
imp 14851 16097
imp 16098 89
imp 3238 15574
imp 14890 15574
imp 15581 2744
all 16102
all 16103
imp 16104 15601
imp 16105 89
imp 16106 89
imp 485 16107
imp 16108 89
imp 16109 89
all 16110
imp 16111 89
imp 16112 89
all 16113
imp 16114 89
* 1 289
= 16116 2789
imp 16117 89
imp 16115 16118
imp 16119 89
imp 16120 89
all 16121
imp 16122 89
= 3270 289
imp 16124 89
all 16125
imp 16126 89
imp 16127 89
imp 14899 16128
imp 3268 16129
imp 16130 89
imp 16123 16131
imp 16132 89
imp 16133 89
imp 16101 16134
imp 16135 89
imp 16136 89
imp 16100 16137
imp 16138 89
= 3487 5
imp 16140 89
all 16141
imp 16142 89
imp 16143 3182
imp 2608 16144
spec 11908 627 11909
spec 16145 51 16146
mp 3268 5455 5455
intro 16148
intro 16149
mp 3485 5455 16150
intro 16151
dne 16152
mp 3268 16147 16153
mp 3238 16154 5455
mp 11902 11903 16155
intro 16156
dne 16157
intro 16158
mp 16100 5455 16159
= 0 4191
= 246 2789
imp 16162 89
all 16163
imp 16164 89
spec 10870 4191 10871
= 246 7868
imp 16167 89
all 16168
imp 16169 89
imp 250 16170
imp 3782 16171
spec 696 575 5455
spec 16172 490 16173
imp 12149 89
= 2 627
imp 16176 89
all 16177
imp 16178 89
spec 12099 575 12100
spec 112 575 5455
mp 16179 16180 16181
subst 206 0 575 5455 12105
mp 2778 5455 16183
intro 16184
mp 16175 16182 16185
mp 2784 16174 16186
= 0 490
imp 16188 89
= 2 575
imp 16190 89
all 16191
imp 16192 89
spec 12099 490 12100
spec 112 490 5455
mp 16193 16194 16195
subst 206 0 490 5455 12105
mp 2779 5455 16197
intro 16198
mp 16189 16196 16199
mp 4186 16187 16200
mp 16165 16166 16201
= 1 2789
refl 4191
law 16204
subst 16203 4191 0 5455 16205
mp 16161 16202 16206
intro 16207
mp 14890 16208 5455
intro 16209
dne 16210
intro 16211
mp 16101 5455 16212
s 289
+ 16214 1
= 16215 15314
imp 16216 89
all 16217
imp 16218 89
+ 15319 289
= 17 16220
imp 16221 89
all 16222
imp 16223 89
imp 16224 89
imp 16219 16225
imp 16226 89
imp 16227 89
imp 16049 16228
imp 16229 89
imp 16230 89
imp 485 16231
imp 16232 89
imp 16233 89
all 16234
imp 16235 89
imp 16236 89
all 16237
imp 16238 89
* 59 329
= 16240 4191
imp 16241 89
imp 16239 16242
imp 16243 89
spec 16121 59 5455
= 1629 15587
imp 16246 89
all 16247
imp 16248 89
+ 15592 1627
= 17 16250
imp 16251 89
all 16252
imp 16253 89
imp 16254 89
imp 16249 16255
imp 16256 89
imp 16257 89
imp 16104 16258
imp 16259 89
imp 16260 89
imp 485 16261
imp 16262 89
imp 16263 89
all 16264
imp 16265 89
imp 16266 89
all 16267
imp 16268 89
imp 15459 16269
+ 2299 490
= 184 16271
imp 16272 89
all 16273
imp 16274 89
imp 16275 3508
all 16276
all 16277
s 12320
+ 16279 1
+ 1426 142
s 16281
* 16282 5
s 16283
= 16280 16284
imp 16285 89
all 16286
imp 16287 89
* 1 16284
+ 16289 12320
= 17 16290
imp 16291 89
all 16292
imp 16293 89
imp 16294 89
imp 16288 16295
imp 16296 89
imp 16297 89
imp 16278 16298
imp 16299 89
imp 16300 89
imp 485 16301
imp 16302 89
imp 16303 89
all 16304
imp 16305 89
imp 16306 89
all 16307
imp 16308 89
imp 8213 16309
all 16310
imp 13320 2651
all 16312
all 16313
= 1629 13330
imp 16315 89
all 16316
imp 16317 89
+ 13335 1627
= 17 16319
imp 16320 89
all 16321
imp 16322 89
imp 16323 89
imp 16318 16324
imp 16325 89
imp 16326 89
imp 16314 16327
imp 16328 89
imp 16329 89
imp 485 16330
imp 16331 89
imp 16332 89
all 16333
imp 16334 89
imp 16335 89
all 16336
imp 16337 89
imp 8028 16338
all 16339
all 16340
imp 11348 16341
imp 1623 4091
all 16343
all 16344
imp 16345 1647
imp 16346 89
imp 16347 89
imp 485 16348
imp 16349 89
imp 16350 89
all 16351
imp 16352 89
imp 16353 89
all 16354
imp 16355 89
imp 13315 16356
all 16357
all 16358
imp 8213 16359
all 16360
spec 1664 627 5455
spec 16361 262 16362
spec 16342 5 16363
mp 11419 16364 5455
spec 16311 142 16365
spec 16270 1 16366
mp 14866 16367 5455
mp 16239 5455 16368
* 69 289
= 16370 1
* 5 127
* 16372 1457
* 2198 16372
= 16374 1
* 575 1457
* 627 16372
= 16377 7848
refl 16376
law 16379
subst 16378 1457 490 5455 16380
* 1 16372
= 16374 16382
refl 16373
law 16384
subst 16383 16372 575 5455 16385
subst 16375 16376 4191 16381 16386
* 5 2203
* 1 16388
= 1 16374
* 1 2203
* 5 16391
* 5 6719
* 17 16393
= 16394 1
* 64 2203
* 11508 1
* 5 70
= 16397 16398
spec 86 1 5455
spec 85 5 16400
spec 16399 2203 16401
* 59 2203
* 69 6719
* 1 6719
= 16404 16405
= 70 1457
spec 66 5 5455
spec 16407 1 16408
refl 16403
law 16410
subst 16406 59 64 16409 16411
= 1 16404
spec 12339 1 12340
spec 84 2203 16414
subst 16413 16403 16392 16415 16411
subst 16395 16403 16396 16412 16416
subst 16395 16396 16389 16402 16417
* 127 1457
* 5 16419
* 142 16372
* 17 16421
= 16422 70
= 16421 1
* 5 289
= 16425 59
= 1202 8229
spec 66 127 5455
spec 16427 17 16428
refl 13687
law 16430
subst 16426 329 2203 16429 16431
* 674 17
* 12331 1
* 5 1202
= 16434 16435
spec 85 127 16400
spec 16436 17 16437
* 788 17
* 299 127
= 16440 674
spec 16427 1 16428
refl 16439
law 16443
subst 16441 788 674 16442 16444
= 1 16440
* 2012 1
* 262 59
= 16447 16448
all 16449
spec 86 127 5455
spec 16450 1 16451
spec 13507 17 16452
subst 16446 16439 16419 16453 16444
subst 16424 16439 16433 16445 16454
subst 16424 16433 13687 16438 16455
subst 16424 13687 16391 16432 16456
refl 16420
law 16458
subst 16423 16419 16391 16457 16459
* 2198 1
* 17 1202
= 16461 16462
spec 12339 127 12340
spec 16463 1457 16464
subst 16375 16420 16392 16460 16465
subst 16375 16392 16389 16418 16466
subst 16390 16373 16389 16467 16385
* 64 329
* 11508 289
= 16470 16397
refl 16469
law 16472
subst 16471 329 2203 16429 16473
= 16370 16116
refl 16240
law 16476
subst 16475 59 64 16409 16477
subst 16371 16469 16396 16474 16478
subst 16371 16396 16389 16402 16479
subst 16371 16389 16373 16468 16480
subst 16371 16373 4191 16387 16481
mp 16241 16369 16482
intro 16483
mp 16244 16245 16484
intro 16485
mp 16123 5455 16486
= 3270 142
imp 16488 89
all 16489
imp 16490 89
imp 16491 89
= 3531 262
imp 16493 89
all 16494
imp 16495 89
imp 16496 89
= 3531 2012
imp 16498 89
all 16499
imp 16500 89
imp 16501 89
imp 3536 16502
imp 16497 16503
imp 2619 16504
imp 2702 15731
imp 15654 16506
imp 4063 16507
all 16508
spec 2276 627 5455
spec 16509 127 16510
spec 16505 17 16511
mp 3486 16512 5455
= 8229 627
imp 16514 89
imp 11348 16515
imp 16516 89
imp 16517 89
all 16518
imp 16519 89
imp 3530 16492
imp 3268 16521
imp 16522 89
imp 16520 16523
imp 16524 89
imp 16525 89
imp 14654 16526
imp 16527 89
imp 16528 89
imp 11337 16529
imp 16530 89
imp 3522 3852
imp 16532 89
imp 16533 89
all 16534
imp 16535 89
imp 16536 5689
imp 16537 89
imp 16538 89
imp 3778 16539
imp 16540 89
imp 16541 89
imp 3492 16542
imp 16543 89
imp 16544 5688
imp 6662 3725
imp 16546 89
imp 16547 89
all 16548
imp 16549 89
imp 16550 5840
imp 16551 89
imp 16552 89
imp 7979 16553
imp 16554 89
imp 16555 89
imp 11271 16556
imp 16557 89
imp 16558 5839
all 16559
imp 15131 1191
imp 16561 89
imp 16562 89
all 16563
imp 16564 89
imp 1201 4137
imp 4131 16566
imp 16567 89
imp 16565 16568
imp 16569 89
imp 16570 89
imp 320 16571
imp 16572 89
imp 16573 89
imp 15120 16574
imp 16575 89
imp 16576 16567
all 16577
all 16578
spec 1753 627 5455
spec 16579 575 16580
spec 16560 262 16581
spec 16545 127 16582
mp 16531 16583 5455
mp 3268 16584 16153
mp 3530 16585 5455
mp 16492 16513 16586
= 674 575
imp 16588 89
imp 15459 16589
imp 16590 89
imp 16591 89
all 16592
imp 16593 89
imp 10956 15471
imp 3268 16595
imp 16596 89
imp 16594 16597
imp 16598 89
imp 16599 89
imp 14528 16600
imp 16601 89
imp 16602 89
imp 15447 16603
imp 16604 89
imp 15537 3524
imp 16606 89
imp 16607 89
all 16608
imp 16609 89
imp 16610 3539
imp 16611 89
imp 16612 89
imp 14654 16613
imp 16614 89
imp 16615 89
imp 15525 16616
imp 16617 89
imp 16618 3538
imp 6662 3852
imp 16620 89
imp 16621 89
all 16622
imp 16623 89
imp 16624 3861
imp 16625 89
imp 16626 89
imp 8121 16627
imp 16628 89
imp 16629 89
imp 11271 16630
imp 16631 89
imp 16632 3860
all 16633
spec 16579 490 16580
spec 16634 142 16635
spec 16619 17 16636
mp 16605 16637 5455
mp 3268 16638 16153
mp 10956 16639 5455
mp 15471 16587 16640
intro 16641
intro 16642
mp 16130 16487 16643
intro 16644
mp 16133 16213 16645
intro 16646
mp 16136 16160 16647
intro 16648
intro 16649
mp 2330 5455 5455
intro 16651
intro 16652
mp 16084 5455 16653
intro 16654
dne 16655
mp 2330 16650 16656
intro 16657
mp 14866 5455 5455
intro 16659
intro 16660
mp 16084 5455 16661
intro 16662
dne 16663
mp 14866 16658 16664
intro 16665
mp 16085 16666 5455
mp 16139 5455 16667
intro 16668
gen 16669
mp 16087 5455 16670
intro 16671
dne 16672
intro 16673
mp 16090 5455 5455
intro 16675
intro 16676
mp 16092 5455 16677
intro 16678
dne 16679
mp 16090 16674 16680
intro 16681
mp 16088 5455 5455
intro 16683
intro 16684
mp 16092 5455 16685
intro 16686
dne 16687
mp 16088 16682 16688
intro 16689
mp 16093 5455 5455
intro 16691
intro 16692
mp 16095 5455 16693
intro 16694
dne 16695
mp 16093 16690 16696
intro 16697
mp 1508 5455 5455
intro 16699
intro 16700
mp 16095 5455 16701
intro 16702
dne 16703
mp 1508 16698 16704
intro 16705
mp 16096 5455 5455
intro 16707
intro 16708
mp 16098 5455 16709
intro 16710
dne 16711
mp 16096 16706 16712
intro 16713
mp 14851 5455 5455
intro 16715
intro 16716
mp 16098 5455 16717
intro 16718
dne 16719
mp 14851 16714 16720
intro 16721
mp 16099 16722 5455
intro 16723
mp 2332 5455 16653
intro 16725
dne 16726
mp 2330 16724 16727
intro 16728
mp 2329 5455 5455
intro 16730
intro 16731
mp 2332 5455 16732
intro 16733
dne 16734
mp 2329 16729 16735
intro 16736
mp 2333 16737 5455
mp 16083 5455 16738
intro 16739
gen 16740
mp 2335 5455 16741
intro 16742
dne 16743
intro 16744
mp 2344 5455 5455
intro 16746
intro 16747
mp 2346 5455 16748
intro 16749
dne 16750
mp 2344 16745 16751
intro 16752
mp 2336 5455 5455
intro 16754
intro 16755
mp 2346 5455 16756
intro 16757
dne 16758
mp 2336 16753 16759
intro 16760
mp 2347 5455 5455
intro 16762
intro 16763
mp 2349 5455 16764
intro 16765
dne 16766
mp 2347 16761 16767
intro 16768
mp 2349 5455 16701
intro 16770
dne 16771
mp 1508 16769 16772
intro 16773
mp 2350 5455 5455
intro 16775
intro 16776
mp 2352 5455 16777
intro 16778
dne 16779
mp 2350 16774 16780
intro 16781
mp 2298 5455 5455
intro 16783
intro 16784
mp 2352 5455 16785
intro 16786
dne 16787
mp 2298 16782 16788
intro 16789
mp 2353 16790 5455
intro 16791
intro 16792
intro 16793
intro 16794
intro 16795
gen 16796
gen 16797
gen 16798
gen 16799
gen 16800
gen 16801
gen 16802
mp 2470 16044 16803
intro 16804
imp 796 1261
imp 1261 796
imp 16807 89
imp 16806 16808
imp 959 2242
all 16810
imp 857 538
imp 815 16812
all 16813
= 59 161
imp 16815 89
all 16816
imp 16817 89
imp 16818 815
imp 815 16818
imp 16820 89
imp 16819 16821
imp 16822 89
imp 16814 16823
all 16824
spec 2268 5 5455
spec 16825 1 16826
spec 2266 17 16827
mp 1502 5455 5455
intro 16829
intro 16830
mp 1504 5455 16831
intro 16832
dne 16833
spec 1501 1 16834
mp 959 16835 5455
mp 1231 16836 5455
subst 959 1 127 16837 5455
mp 2069 5455 16838
intro 16839
dne 16840
intro 16841
intro 16842
gen 16843
mp 16811 16828 16844
mp 16806 5455 5455
intro 16846
intro 16847
mp 16809 16845 16848
intro 16849
dne 16850
mp 796 16851 5455
mp 1261 5455 16852
intro 16853
intro 16854
intro 16855
intro 16856
gen 16857
gen 16858
gen 16859
mp 2277 16805 16860
intro 16861
imp 2207 815
imp 815 2207
imp 16864 89
imp 16863 16865
= 59 6719
imp 16867 89
all 16868
imp 16869 89
imp 16870 901
imp 901 16870
imp 16872 89
imp 16871 16873
imp 16874 89
imp 16814 16875
imp 16818 959
imp 959 16818
imp 16878 89
imp 16877 16879
imp 16880 89
imp 2244 16881
all 16882
spec 2256 5 5455
spec 16883 17 16884
spec 16876 1 16885
mp 2260 16886 5455
mp 16863 5455 5455
intro 16888
intro 16889
mp 16866 16887 16890
intro 16891
dne 16892
subst 1599 69 11508 11511 5455
mp 2207 16893 16894
intro 16895
mp 2261 5455 16896
= 70 127
imp 16898 89
all 16899
imp 16900 89
= 70 163
imp 16902 89
all 16903
imp 16904 89
imp 16901 16905
spec 799 1 5455
spec 798 5 16907
spec 16906 17 16908
mp 815 16909 5455
subst 1599 11508 69 11514 16910
intro 16911
mp 2262 16897 16912
intro 16913
intro 16914
gen 16915
gen 16916
gen 16917
mp 2269 16862 16918
intro 16919
* 17 51
spec 53 17 5455
= 59 163
imp 16923 89
all 16924
imp 16925 89
imp 901 2229
imp 815 16927
all 16928
imp 16929 89
imp 2225 16930
imp 16931 89
imp 16932 89
imp 97 16933
imp 16934 89
= 55 127
imp 16936 89
all 16937
imp 16938 89
imp 959 2229
imp 901 16940
all 16941
imp 16942 89
imp 16939 16943
imp 16944 89
imp 16945 89
imp 2225 16946
imp 16947 89
= 59 289
imp 16949 89
all 16950
imp 16951 89
* 142 51
= 59 16953
imp 16954 89
all 16955
imp 16956 89
imp 16952 16957
imp 16818 16958
imp 16948 16959
= 55 142
imp 16961 89
all 16962
imp 16963 89
imp 857 2229
imp 959 16965
all 16966
imp 16967 89
imp 16964 16968
imp 16969 89
imp 16970 89
imp 16939 16971
imp 16972 89
= 59 16921
imp 16974 89
all 16975
imp 16976 89
imp 2202 16977
imp 2207 16978
imp 16973 16979
all 16980
imp 2183 959
imp 857 16982
all 16983
imp 16984 89
imp 2175 16985
imp 16986 89
imp 16987 89
imp 2179 16988
imp 16989 89
imp 2197 2207
imp 2202 16991
imp 16990 16992
all 16993
all 16994
spec 2214 1 5455
spec 2213 5 16996
spec 16995 51 16997
spec 16981 17 16998
spec 16960 1 16999
spec 2240 1 5455
spec 2239 5 17001
mp 2244 17002 5455
mp 16935 17000 17003
= 1457 70
spec 16924 17 5455
spec 11509 1 11510
subst 12127 70 1457 17007 12124
mp 17005 17006 17008
intro 17009
mp 16926 17004 17010
mp 2248 17011 5455
subst 1599 16921 17 16922 17012
intro 17013
mp 2249 5455 17014
= 70 142
imp 17016 89
all 17017
imp 17018 89
= 70 299
imp 17020 89
all 17021
imp 17022 89
imp 17019 17023
spec 798 17 16907
spec 17024 5 17025
mp 901 17026 5455
intro 17027
mp 2250 17015 17028
intro 17029
intro 17030
gen 17031
gen 17032
gen 17033
mp 2257 16920 17034
intro 17035
spec 97 5 5455
mp 2225 5455 17037
mp 97 5455 11983
spec 2217 1 5455
spec 2216 51 17040
spec 16810 1 5455
mp 901 17042 5455
mp 815 17043 5455
mp 538 17041 17044
intro 17045
intro 17046
gen 17047
mp 2232 17039 17048
intro 17049
mp 2235 17038 17050
intro 17051
intro 17052
gen 17053
gen 17054
mp 2241 17036 17055
intro 17056
spec 92 5 5455
subst 1261 5 1 5455 17058
intro 17059
gen 17060
gen 17061
mp 2218 17057 17062
intro 17063
= 59 13480
imp 17065 89
all 17066
imp 17067 89
= 59 1124
imp 17069 89
all 17070
imp 17071 89
* 142 575
= 59 17073
imp 17074 89
all 17075
imp 17076 89
* 142 490
= 59 17078
imp 17079 89
all 17080
imp 17081 89
imp 17082 815
imp 17077 17083
all 17084
imp 17085 89
imp 17072 17086
imp 17087 89
imp 17088 89
imp 17068 17089
imp 17090 89
imp 17091 89
all 17092
* 262 627
= 59 17094
imp 17095 89
all 17096
imp 17097 89
imp 17098 1964
all 17099
imp 17100 89
imp 815 17101
imp 17102 89
imp 17103 89
imp 17077 17104
imp 17105 89
imp 17106 89
all 17107
imp 17108 89
spec 2166 12331 5455
spec 17109 16372 17110
= 70 6719
imp 17112 89
all 17113
imp 17114 89
= 788 1124
imp 17116 89
all 17117
imp 17118 89
= 788 13480
imp 17120 89
all 17121
imp 17122 89
mp 17088 5455 5455
intro 17124
intro 17125
mp 17090 5455 17126
intro 17127
dne 17128
mp 17085 5455 5455
intro 17130
intro 17131
mp 17087 17129 17132
intro 17133
dne 17134
spec 17084 17 17135
= 2193 2193
spec 17121 262 5455
refl 2193
law 17139
mp 17137 17138 17140
intro 17141
mp 17123 17136 17142
= 2198 2198
spec 17117 142 5455
refl 2198
law 17146
mp 17144 17145 17147
intro 17148
mp 17119 17143 17149
= 788 13475
imp 17151 89
all 17152
imp 17153 89
= 70 13475
imp 17155 89
all 17156
imp 17157 89
imp 1261 1206
imp 2069 17159
imp 1599 1555
imp 1473 17161
all 17162
spec 1603 17 5455
spec 17163 5 17164
spec 17160 6719 17165
= 788 17078
imp 17167 89
all 17168
imp 17169 89
= 788 17073
imp 17171 89
all 17172
imp 17173 89
* 262 575
= 59 17175
imp 17176 89
all 17177
imp 17178 89
imp 17179 901
imp 17098 17180
= 70 17078
imp 17182 89
all 17183
imp 17184 89
all 17181
imp 17186 89
imp 17185 17187
= 70 17073
imp 17189 89
all 17190
imp 17191 89
imp 17188 89
imp 17193 89
imp 17192 17194
mp 17193 5455 5455
intro 17196
intro 17197
mp 17195 5455 17198
intro 17199
dne 17200
mp 17186 5455 5455
intro 17202
intro 17203
mp 17188 17201 17204
intro 17205
dne 17206
spec 17181 17 17207
mp 17174 17208 5455
mp 17170 17209 5455
mp 792 17166 17210
= 59 13485
imp 17212 89
all 17213
imp 17214 89
= 12309 2012
imp 17216 89
all 17217
imp 17218 89
imp 1599 17219
= 13547 6861
imp 17221 89
all 17222
imp 17223 89
imp 1599 17224
all 17225
spec 2170 127 5455
spec 17226 1 17227
spec 17220 142 17228
imp 2561 2183
imp 2285 17230
= 1469 490
imp 17232 89
all 17233
imp 17234 89
all 17231
imp 17236 89
imp 17235 17237
= 1469 575
imp 17239 89
all 17240
imp 17241 89
imp 17238 89
imp 17243 89
imp 17242 17244
mp 17243 5455 5455
intro 17246
intro 17247
mp 17245 5455 17248
intro 17249
dne 17250
mp 17236 5455 5455
intro 17252
intro 17253
mp 17238 17251 17254
intro 17255
dne 17256
spec 17231 1 17257
= 13505 17073
imp 17259 89
all 17260
imp 17261 89
imp 17219 1599
imp 1363 17263
imp 17224 1599
imp 1551 17265
all 17266
spec 1706 127 5455
spec 17267 1 17268
spec 17264 490 17269
mp 1257 17270 5455
subst 14194 788 5 5455 14276
mp 17192 5455 5455
intro 17273
intro 17274
mp 17195 5455 17275
intro 17276
dne 17277
subst 17098 5 788 17272 17278
mp 17262 17271 17279
mp 2561 17258 17280
= 13505 17078
imp 17282 89
all 17283
imp 17284 89
spec 17264 262 17269
mp 1257 17286 5455
mp 17185 5455 5455
intro 17288
intro 17289
mp 17188 17201 17290
intro 17291
dne 17292
subst 17179 5 788 17272 17293
mp 17285 17287 17294
mp 2183 17281 17295
mp 857 17229 17296
subst 17215 788 5 5455 17297
mp 17158 17211 17298
mp 17154 5455 17299
intro 17300
gen 17301
mp 1260 17150 17302
intro 17303
dne 17304
mp 17115 5455 17305
intro 17306
gen 17307
mp 17093 17111 17308
intro 17309
dne 17310
mp 2207 5455 17311
intro 17312
= 1 2203
= 674 0
subst 17315 0 5 11028 14637
refl 11508
law 17317
subst 17314 11508 0 17316 17318
spec 102 1 5455
subst 1599 0 11508 17319 17320
mp 2207 5455 17321
intro 17322
mp 2471 17313 17323
intro 17324
dne 17325
intro 17326
intro 17327
intro 17328
gen 17329
gen 17330
gen 17331
gen 17332
gen 17333
mp 2215 17064 17334
intro 17335
* 289 1
= 17337 161
imp 17338 89
all 17339
imp 17340 89
spec 17339 1 5455
* 289 5
= 17343 1
* 142 163
= 17345 1202
refl 13503
law 17347
subst 17346 70 5 5455 17348
= 1 17345
= 17345 1
subst 17346 70 1457 17007 17348
subst 17351 16419 16391 16457 17352
subst 17350 13503 16391 17353 17348
* 6719 5
= 17355 1
* 17 674
* 127 12331
= 17358 1
* 1457 127
* 16372 1
* 5 788
= 17361 17362
spec 85 17 16400
spec 17363 127 17364
* 70 127
* 163 142
= 17367 8229
refl 17366
law 17369
subst 17368 70 1457 17007 17370
= 1 17367
spec 13508 1 13509
spec 12338 127 17373
subst 17372 17366 17357 17374 17370
subst 17359 17366 17360 17371 17375
subst 17359 17360 16391 17365 17376
* 127 299
= 17378 788
refl 13491
law 17380
subst 17379 788 674 16442 17381
* 6719 1
* 127 1202
= 17383 17384
spec 13508 127 13509
spec 17385 1 17386
subst 17356 13491 17357 17382 17387
subst 17356 17357 16391 17377 17388
= 17343 64
refl 1698
law 17391
subst 17390 329 2203 16429 17392
subst 17344 13490 16391 17389 17393
subst 17344 16391 13503 17354 17394
subst 17344 13503 163 17349 17395
mp 1699 17342 17396
intro 17397
mp 17341 5455 17398
intro 17399
gen 17400
mp 1598 5455 17401
intro 17402
dne 17403
intro 17404
gen 17405
gen 17406
gen 17407
mp 2171 17336 17408
intro 17409
= 25 17
imp 17411 89
all 17412
imp 17413 89
= 128 127
imp 17415 89
all 17416
imp 17417 89
imp 857 1964
all 17419
imp 17420 89
imp 815 17421
imp 17422 89
imp 17423 89
imp 959 17424
imp 17425 89
imp 17426 89
all 17427
imp 17428 89
imp 17418 17429
= 25 142
imp 17431 89
all 17432
imp 17433 89
imp 17434 2161
all 17435
spec 2164 5 5455
spec 17436 5 17437
spec 17430 1 17438
spec 107 5 5455
mp 17414 17439 17440
gen 17441
gen 17442
mp 2167 17410 17443
intro 17444
= 25 283
imp 17446 89
all 17447
imp 17448 89
imp 17449 2161
all 17450
all 17451
imp 2164 17452
all 17453
= 25 0
imp 17455 89
all 17456
imp 17457 89
imp 17458 2161
all 17459
all 17460
ind 2164
imp 901 1918
all 17463
imp 17464 89
imp 92 17465
imp 17466 89
imp 17467 89
imp 815 17468
imp 17469 89
spec 2159 1 5455
= 70 17
imp 17472 89
all 17473
imp 17474 89
imp 901 901
imp 815 17476
all 17477
imp 17478 89
imp 17475 17479
imp 17480 89
imp 17481 89
imp 1599 17482
imp 17483 89
spec 1916 5 5455
mp 17458 17485 5455
subst 1232 5 0 17486 11027
spec 1926 1 5455
subst 17484 0 5 17487 17488
mp 17470 17471 17489
intro 17490
intro 17491
gen 17492
gen 17493
mp 17461 17462 17494
imp 318 3183
= 1929 17
imp 17497 89
all 17498
imp 17499 89
imp 17500 89
imp 364 17501
imp 17502 89
imp 324 17503
imp 17504 89
imp 17496 17505
imp 17506 89
imp 17507 89
all 17508
spec 1962 1 5455
spec 1961 5 17510
imp 2152 89
all 17512
imp 17513 89
imp 2095 89
all 17515
= 25 262
imp 17517 89
all 17518
imp 17519 89
imp 17520 2161
= 25 490
imp 17522 89
all 17523
imp 17524 89
imp 17525 2161
all 17526
spec 17527 1 5455
spec 17521 17 17528
= 7 260
imp 17530 89
all 17531
imp 17532 89
spec 737 1 5455
spec 736 127 17534
= 128 260
imp 17536 89
all 17537
imp 17538 89
imp 1021 201
imp 2132 17540
= 284 17
imp 17542 89
all 17543
imp 17544 89
= 284 5
imp 17546 89
all 17547
imp 17548 89
imp 123 17549
imp 17545 17550
all 17551
spec 140 208 5455
spec 17552 17 17553
spec 17541 283 17554
mp 17504 5455 5455
intro 17556
intro 17557
mp 17506 5455 17558
intro 17559
dne 17560
= 0 17
imp 17562 89
= 2 127
imp 17564 89
all 17565
imp 17566 89
spec 12099 17 12100
spec 112 17 5455
mp 17567 17568 17569
subst 206 0 17 5455 12105
mp 318 5455 17571
intro 17572
mp 17563 17570 17573
mp 324 17561 17574
mp 364 5455 5455
intro 17576
intro 17577
mp 17502 17575 17578
intro 17579
dne 17580
mp 364 17555 17581
mp 17539 17582 5455
mp 17533 17535 17583
mp 853 17529 17584
imp 2183 2079
all 17586
imp 17587 89
imp 959 17588
imp 17589 89
imp 17590 89
imp 857 17591
imp 17592 89
imp 17593 89
all 17594
imp 17595 89
spec 17594 1 5455
= 17 127
imp 1320 17598
+ 1469 127
= 17600 142
imp 17601 89
all 17602
imp 17603 89
imp 17604 89
imp 288 17605
imp 17606 89
imp 2905 17607
imp 17608 89
imp 17599 17609
imp 17610 89
imp 2183 815
imp 959 17612
all 17613
imp 17614 89
imp 857 17615
imp 17616 89
imp 17617 89
imp 901 17618
imp 17619 89
imp 17620 17593
imp 17611 17621
= 5 142
imp 1507 17623
+ 1841 17
= 17625 262
imp 17626 89
all 17627
imp 17628 89
imp 17629 89
imp 701 17630
imp 17631 89
imp 3917 17632
imp 17633 89
imp 17624 17634
imp 17635 89
imp 2561 815
imp 901 17637
all 17638
imp 17639 89
imp 2183 17640
imp 17641 89
imp 17642 89
imp 815 17643
imp 17644 89
imp 2561 17612
all 17646
imp 17647 89
imp 857 17648
imp 17649 89
imp 17650 89
imp 2183 17651
imp 17652 89
imp 17645 17653
imp 17636 17654
all 17655
imp 2779 2127
+ 2337 17
= 17658 127
imp 17659 89
all 17660
imp 17661 89
imp 17662 89
imp 626 17663
imp 17664 89
imp 4186 17665
imp 17666 89
imp 17657 17667
imp 17668 89
imp 2285 815
imp 901 17670
all 17671
imp 17672 89
imp 2561 17673
imp 17674 89
imp 17675 89
imp 815 17676
imp 17677 89
imp 2285 1973
all 17679
imp 17680 89
imp 901 17681
imp 17682 89
imp 17683 89
imp 2561 17684
imp 17685 89
imp 17678 17686
imp 17669 17687
all 17688
all 17689
spec 2157 127 5455
spec 17690 17 17691
spec 17656 5 17692
spec 17622 1 17693
mp 2144 17694 5455
mp 2095 17695 5455
mp 2152 17597 17696
intro 17697
mp 17596 5455 17698
intro 17699
gen 17700
mp 17516 17585 17701
intro 17702
dne 17703
mp 17514 5455 17704
intro 17705
gen 17706
mp 17509 17511 17707
intro 17708
dne 17709
mp 2161 5455 17710
intro 17711
subst 17484 0 5 11028 17488
mp 17470 17471 17713
intro 17714
mp 2161 5455 17715
intro 17716
mp 2471 17712 17717
intro 17718
dne 17719
intro 17720
gen 17721
gen 17722
intro 17723
gen 17724
mp 17454 17495 17725
mp 2165 17445 17726
intro 17727
imp 857 17612
all 17729
imp 17730 89
imp 857 17731
imp 17732 89
imp 17733 89
imp 959 17734
imp 17735 89
imp 17736 17593
imp 2183 1964
all 17738
imp 17739 89
imp 815 17740
imp 17741 89
imp 17742 89
imp 857 17743
imp 17744 89
imp 901 17612
all 17746
imp 17747 89
imp 857 17748
imp 17749 89
imp 17750 89
imp 815 17751
imp 17752 89
imp 17745 17753
all 17754
spec 1984 17 5455
spec 17755 127 17756
spec 17737 1 17757
+ 142 1469
= 2022 17759
imp 17760 89
all 17761
imp 17762 89
imp 17763 89
all 17764
imp 17765 89
+ 142 6861
+ 262 1841
= 17767 17768
imp 17769 89
all 17770
imp 17771 89
imp 17772 89
all 17773
imp 17774 89
imp 17620 17736
imp 17775 17776
+ 262 13550
+ 127 2337
= 17778 17779
imp 17780 89
all 17781
imp 17782 89
imp 17783 89
all 17784
imp 17785 89
imp 857 17637
all 17787
imp 17788 89
imp 2183 17789
imp 17790 89
imp 17791 89
imp 959 17792
imp 17793 89
imp 17794 17645
imp 17786 17795
all 17796
+ 142 12372
+ 127 7848
= 17798 17799
imp 17800 89
all 17801
imp 17802 89
imp 17803 89
all 17804
imp 17805 89
imp 959 17670
all 17807
imp 17808 89
imp 2561 17809
imp 17810 89
imp 17811 89
imp 901 17812
imp 17813 89
imp 17814 17678
imp 17806 17815
all 17816
all 17817
spec 2100 127 5455
spec 17818 5 17819
spec 17797 17 17820
spec 17777 1 17821
imp 1320 1312
+ 1469 5
= 17824 142
imp 17825 89
all 17826
imp 17827 89
imp 17828 89
imp 298 17829
imp 17830 89
imp 2905 17831
imp 17832 89
imp 17823 17833
imp 17834 89
+ 17 6861
= 17836 17768
imp 17837 89
all 17838
imp 17839 89
imp 17840 89
all 17841
imp 17842 89
imp 17835 17843
imp 319 1499
= 1947 262
imp 17846 89
all 17847
imp 17848 89
imp 17849 89
imp 256 17850
imp 17851 89
imp 689 17852
imp 17853 89
imp 17845 17854
imp 17855 89
+ 490 788
= 2000 17857
imp 17858 89
all 17859
imp 17860 89
imp 17861 89
all 17862
imp 17863 89
imp 17856 17864
all 17865
spec 2125 17 5455
spec 17866 127 17867
spec 17844 5 17868
mp 2144 17869 5455
mp 17766 17822 17870
mp 2095 17871 5455
mp 2087 17758 17872
intro 17873
intro 17874
gen 17875
gen 17876
gen 17877
gen 17878
mp 2158 17728 17879
intro 17880
imp 354 89
all 17882
imp 1587 89
all 17884
imp 17885 89
spec 1310 17 5455
spec 17886 5 17887
+ 262 1202
= 2044 17889
imp 17890 89
all 17891
imp 17892 89
imp 17893 89
all 17894
imp 17895 89
spec 17894 1 5455
+ 5 70
+ 127 12119
= 17898 17899
spec 2117 0 5455
= 2000 1
+ 163 17
= 17903 1
* 127 0
+ 142 17905
= 1 17906
= 17906 1
+ 127 0
add0 127
law 17910
= 17906 143
refl 17899
law 17913
subst 17912 12119 0 12121 17914
subst 17908 17909 127 17911 17915
subst 17907 17899 127 17916 17914
= 5 127
imp 318 17918
+ 788 17
= 17920 142
imp 17921 89
all 17922
imp 17923 89
imp 17924 89
imp 1106 17925
imp 17926 89
imp 324 17927
imp 17928 89
imp 17919 17929
imp 17930 89
= 162 262
imp 17932 89
imp 298 17933
imp 17934 89
imp 17935 89
all 17936
imp 17937 89
imp 849 17938
imp 17939 89
imp 1245 17940
imp 17941 89
imp 1244 1499
+ 1202 5
= 17944 262
imp 17945 89
all 17946
imp 17947 89
imp 17948 89
imp 328 17949
imp 17950 89
imp 849 17951
imp 17952 89
imp 17943 17953
imp 17954 89
imp 17955 344
imp 17942 17956
+ 12296 1
= 17958 490
imp 17959 89
imp 2909 17960
imp 17961 89
imp 17962 89
all 17963
imp 17964 89
imp 2905 17965
imp 17966 89
imp 1859 17967
imp 17968 89
imp 1320 11661
= 17824 490
imp 17971 89
all 17972
imp 17973 89
imp 17974 89
imp 298 17975
imp 17976 89
imp 2905 17977
imp 17978 89
imp 17970 17979
imp 17980 89
imp 17981 301
imp 17969 17982
all 17983
= 330 575
imp 17985 89
imp 328 17986
imp 17987 89
imp 17988 89
all 17989
imp 17990 89
imp 324 17991
imp 17992 89
imp 320 17993
imp 17994 89
imp 318 2562
= 1929 575
imp 17997 89
all 17998
imp 17999 89
imp 18000 89
imp 364 18001
imp 18002 89
imp 324 18003
imp 18004 89
imp 17996 18005
imp 18006 89
= 365 490
imp 18007 18008
imp 17995 18009
all 18010
all 18011
spec 2113 127 5455
spec 18012 17 18013
spec 17984 1 18014
spec 17957 5 18015
mp 354 18016 5455
mp 17931 18017 5455
subst 17904 127 17899 17917 18018
+ 1457 5
= 1 17903
= 17903 42
refl 1947
law 18023
subst 18022 70 1457 17007 18024
subst 18021 1947 18020 18025 18024
+ 5 1457
= 25 42
spec 15 5 5455
spec 18028 1457 18029
= 2000 25
refl 17898
law 18032
subst 18031 70 1457 17007 18033
subst 17902 18027 18020 18030 18034
subst 17902 18020 1947 18026 18035
subst 17902 1947 17899 18019 18036
mp 17900 17901 18037
intro 18038
mp 2119 17897 18039
intro 18040
mp 17896 5455 18041
intro 18042
gen 18043
mp 17883 17888 18044
intro 18045
dne 18046
intro 18047
gen 18048
gen 18049
gen 18050
mp 2126 17881 18051
intro 18052
= 6946 262
imp 18054 89
imp 298 18055
imp 18056 89
imp 18057 89
all 18058
imp 18059 89
imp 849 18060
imp 18061 89
imp 1425 18062
imp 18063 89
imp 17955 334
imp 18064 18065
imp 849 18066
imp 17981 304
imp 17969 18068
imp 2905 18069
all 18070
imp 18008 89
imp 364 18072
imp 18073 89
imp 18007 18074
imp 17995 18075
imp 324 18076
all 18077
all 18078
spec 2107 127 5455
spec 18079 17 18080
spec 18071 5 18081
spec 18067 1 18082
mp 324 18083 17574
mp 341 18084 5455
mp 1940 18085 5455
mp 366 5455 5455
intro 18087
intro 18088
mp 368 18086 18089
intro 18090
dne 18091
mp 366 5455 18092
intro 18093
= 924 1
mp 1928 5455 5455
intro 18096
intro 18097
mp 1939 5455 18098
intro 18099
dne 18100
mp 318 18101 5455
spec 3 1 5455
= 924 13
spec 49 5 5455
= 329 1457
subst 18106 17 0 5455 11513
subst 11048 12043 0 18105 18107
refl 365
law 18109
subst 18104 69 0 18108 18110
subst 18095 2 1 18103 18111
subst 18095 1 127 18102 18112
mp 366 5455 18113
intro 18114
mp 1201 18094 18115
intro 18116
dne 18117
intro 18118
intro 18119
gen 18120
gen 18121
gen 18122
gen 18123
mp 2114 18053 18124
intro 18125
mp 338 5455 5455
intro 18127
intro 18128
mp 340 5455 18129
intro 18130
dne 18131
mp 324 18132 5455
= 924 142
imp 18134 89
imp 2132 18135
imp 18136 89
= 2133 262
imp 18138 89
all 18139
imp 18140 89
imp 18141 89
imp 2132 18142
imp 18143 89
imp 288 18139
imp 18145 89
= 2910 490
imp 18147 89
imp 2909 18148
imp 18149 89
imp 2127 89
imp 3387 18151
+ 289 5
= 18153 262
imp 18154 89
imp 973 18155
imp 18156 89
= 284 490
imp 18158 89
all 18159
imp 18160 89
+ 2393 17
= 18162 490
imp 18163 89
imp 18161 18164
imp 18165 89
+ 2012 1
= 18167 490
imp 18168 89
imp 2909 18169
imp 18170 89
imp 8183 307
imp 18172 89
imp 18171 18173
imp 18166 18174
= 261 575
imp 18176 89
all 18177
imp 18178 89
+ 2434 127
= 18180 575
imp 18181 89
imp 18179 18182
imp 18183 89
= 6862 575
imp 18185 89
imp 3921 18186
imp 18187 89
= 262 5
imp 3387 89
imp 18189 18190
imp 18191 89
imp 18188 18192
imp 18184 18193
all 18194
= 284 627
imp 18196 89
all 18197
imp 18198 89
+ 4191 17
= 18200 627
imp 18201 89
imp 18199 18202
imp 18203 89
= 13721 627
imp 18205 89
imp 4190 18206
imp 18207 89
= 490 5
imp 18209 307
imp 18210 89
imp 18208 18211
imp 18204 18212
all 18213
all 18214
= 284 1089
imp 18216 89
all 18217
imp 18218 89
* 627 127
+ 18220 17
= 18221 1089
imp 18222 89
imp 18219 18223
imp 18224 89
+ 12372 1
= 18226 1089
imp 18227 89
imp 2788 18228
imp 18229 89
imp 18230 309
imp 18225 18231
all 18232
all 18233
all 18234
= 290 1426
imp 18236 89
imp 288 18237
imp 18238 89
= 300 1426
imp 18240 89
imp 298 18241
imp 18242 89
imp 18243 309
imp 18239 18244
all 18245
all 18246
all 18247
all 18248
spec 316 262 5455
spec 18249 142 18250
spec 18235 127 18251
spec 18215 5 18252
spec 18195 1 18253
spec 18175 17 18254
mp 18157 18255 5455
mp 18146 18256 5455
mp 2127 5455 5455
intro 18258
intro 18259
mp 18152 18257 18260
intro 18261
dne 18262
subst 18150 5 17 18263 5455
intro 18264
mp 288 5455 5455
mp 18138 18266 5455
intro 18267
mp 18146 18265 18268
mp 294 5455 18269
intro 18270
gen 18271
mp 18140 5455 18272
intro 18273
dne 18274
intro 18275
mp 18141 5455 5455
intro 18277
intro 18278
mp 18143 5455 18279
intro 18280
dne 18281
mp 18141 18276 18282
intro 18283
mp 2132 5455 5455
intro 18285
intro 18286
mp 18143 5455 18287
intro 18288
dne 18289
mp 2132 18284 18290
intro 18291
imp 1244 17623
imp 849 18144
imp 18294 89
imp 18293 18295
mp 18294 5455 5455
intro 18297
intro 18298
mp 18296 5455 18299
intro 18300
dne 18301
mp 849 18302 5455
mp 18144 18292 18303
intro 18304
mp 331 5455 5455
intro 18306
intro 18307
mp 333 5455 18308
intro 18309
dne 18310
mp 331 18305 18311
intro 18312
mp 328 5455 5455
intro 18314
intro 18315
mp 333 5455 18316
intro 18317
dne 18318
mp 328 18313 18319
intro 18320
mp 334 18321 5455
mp 18137 5455 18322
intro 18323
gen 18324
mp 336 18133 18325
intro 18326
dne 18327
intro 18328
intro 18329
intro 18330
gen 18331
gen 18332
gen 18333
gen 18334
mp 2108 18126 18335
intro 18336
+ 127 69
+ 0 70
= 18338 18339
imp 18340 89
all 18341
imp 18342 89
imp 18343 89
all 18344
imp 18345 89
spec 2010 1 5455
spec 2009 5 18347
+ 142 69
= 18349 18339
imp 18350 89
all 18351
imp 18352 89
imp 18353 89
all 18354
imp 18355 89
+ 142 70
= 18338 18357
imp 18358 89
all 18359
imp 18360 89
imp 18361 89
all 18362
imp 18363 89
+ 142 163
+ 262 788
= 18365 18366
imp 18367 89
all 18368
imp 18369 89
imp 18370 89
all 18371
imp 18372 89
+ 262 163
+ 17 788
= 18374 18375
imp 18376 89
all 18377
imp 18378 89
imp 18379 89
all 18380
imp 18381 89
= 18365 18375
imp 18383 89
all 18384
imp 18385 89
imp 18386 89
all 18387
imp 18388 89
imp 18382 18389
imp 18373 18390
+ 262 299
= 18392 2054
imp 18393 89
all 18394
imp 18395 89
imp 18396 89
all 18397
imp 18398 89
= 18392 2045
imp 18400 89
all 18401
imp 18402 89
imp 18403 89
all 18404
imp 18405 89
imp 2052 18406
imp 18399 18407
all 18408
spec 2042 1 5455
spec 2041 5 18410
spec 18409 17 18411
spec 18391 0 18412
+ 127 70
= 18349 18414
imp 18415 89
all 18416
imp 18417 89
imp 18418 89
all 18419
imp 18420 89
= 2000 18366
imp 18422 89
all 18423
imp 18424 89
imp 18425 89
all 18426
imp 18427 89
imp 18382 18428
spec 2064 1 5455
spec 2063 17 18430
spec 18429 5 18431
= 70 262
imp 18433 89
all 18434
imp 18435 89
+ 262 6861
+ 17 1841
= 18437 18438
imp 18439 89
all 18440
imp 18441 89
imp 18442 89
all 18443
imp 18444 89
imp 18445 18382
imp 18436 18446
imp 14687 89
all 18448
imp 18449 89
+ 127 13550
+ 17 2337
= 18451 18452
imp 18453 89
all 18454
imp 18455 89
imp 18456 89
all 18457
imp 18458 89
imp 18459 2052
imp 18450 18460
all 18461
spec 2074 1 5455
spec 2073 127 18463
spec 18462 17 18464
spec 18447 5 18465
mp 2084 5455 5455
intro 18467
intro 18468
mp 2086 5455 18469
intro 18470
dne 18471
mp 959 5455 5455
intro 18473
intro 18474
mp 2083 18472 18475
intro 18476
dne 18477
mp 959 18466 18478
mp 2021 18479 5455
mp 18421 18432 18480
mp 18364 18413 18481
spec 2077 1 5455
spec 2076 17 18483
mp 901 5455 5455
intro 18485
intro 18486
mp 2086 5455 18487
intro 18488
dne 18489
mp 901 18484 18490
mp 18356 18482 18491
mp 18346 18348 18492
mp 815 5455 18493
mp 959 5455 18478
imp 2183 901
imp 857 18496
all 18497
imp 18498 89
imp 18436 18499
imp 18500 89
imp 18501 89
imp 17019 18502
mp 18501 5455 5455
intro 18504
intro 18505
mp 18503 5455 18506
intro 18507
dne 18508
mp 18498 5455 5455
intro 18510
intro 18511
mp 18500 18509 18512
intro 18513
dne 18514
spec 18497 1 18515
+ 262 69
= 18517 18339
imp 18518 89
all 18519
imp 18520 89
imp 18521 89
all 18522
imp 18523 89
spec 2009 127 18347
= 18517 18357
imp 18526 89
all 18527
imp 18528 89
imp 18529 89
all 18530
imp 18531 89
+ 490 163
= 18533 18366
imp 18534 89
all 18535
imp 18536 89
imp 18537 89
all 18538
imp 18539 89
= 18533 18375
imp 18541 89
all 18542
imp 18543 89
imp 18544 89
all 18545
imp 18546 89
imp 18382 18547
imp 18540 18548
+ 575 299
= 18550 2054
imp 18551 89
all 18552
imp 18553 89
imp 18554 89
all 18555
imp 18556 89
= 18550 2045
imp 18558 89
all 18559
imp 18560 89
imp 18561 89
all 18562
imp 18563 89
imp 2052 18564
imp 18557 18565
all 18566
spec 2041 127 18410
spec 18567 17 18568
spec 18549 0 18569
+ 262 70
= 18349 18571
imp 18572 89
all 18573
imp 18574 89
imp 18575 89
all 18576
imp 18577 89
spec 18429 127 18431
= 70 490
imp 18580 89
all 18581
imp 18582 89
= 17778 18452
imp 18584 89
all 18585
imp 18586 89
imp 18587 89
all 18588
imp 18589 89
imp 18590 18382
imp 18583 18591
= 788 575
imp 18593 89
all 18594
imp 18595 89
+ 127 12372
+ 17 7848
= 18597 18598
imp 18599 89
all 18600
imp 18601 89
imp 18602 89
all 18603
imp 18604 89
imp 18605 2052
imp 18596 18606
all 18607
spec 2073 142 18463
spec 18608 17 18609
spec 18592 127 18610
mp 857 18611 5455
+ 142 1841
= 18437 18613
imp 18614 89
all 18615
imp 18616 89
imp 18617 89
all 18618
imp 18619 89
+ 490 13550
= 18621 18452
imp 18622 89
all 18623
imp 18624 89
imp 18625 89
all 18626
imp 18627 89
+ 17 13550
+ 490 2337
= 18629 18630
imp 18631 89
all 18632
imp 18633 89
imp 18634 89
all 18635
imp 18636 89
imp 18628 18637
+ 17 12372
= 18639 17799
imp 18640 89
all 18641
imp 18642 89
imp 18643 89
all 18644
imp 18645 89
imp 18605 18646
all 18647
spec 2064 142 5455
spec 18648 127 18649
spec 18638 17 18650
mp 18620 18651 5455
mp 17775 18612 18652
mp 18578 18579 18653
mp 18532 18570 18654
mp 901 18484 5455
mp 18356 18655 18656
mp 18524 18525 18657
mp 959 18516 18658
mp 857 18659 5455
intro 18660
intro 18661
gen 18662
mp 2089 18495 18663
intro 18664
mp 2092 18494 18665
intro 18666
intro 18667
intro 18668
gen 18669
gen 18670
gen 18671
gen 18672
mp 2101 18337 18673
intro 18674
+ 0 1202
= 2044 18676
imp 18677 89
all 18678
imp 18679 89
imp 18680 89
all 18681
imp 18682 89
+ 17 17905
= 18684 2001
imp 18685 89
all 18686
imp 18687 89
spec 18681 0 5455
+ 5 12119
= 18690 18339
spec 18686 1 5455
= 18684 1
+ 0 163
= 1 18694
= 18694 1
+ 0 1457
spec 3 1457 5455
= 18694 2
refl 18339
law 18700
subst 18699 70 1457 17007 18701
subst 18696 18697 1457 18698 18702
subst 18695 18339 1457 18703 18701
subst 12112 1457 18339 18704 17007
subst 306 70 18339 18705 12128
+ 5 0
add0 5
law 18708
= 18684 25
refl 18690
law 18711
subst 18710 12119 0 12121 18712
subst 18693 18707 5 18709 18713
subst 18693 5 18339 18706 18714
mp 18691 18692 18715
intro 18716
mp 18688 18689 18717
intro 18718
mp 18683 5455 18719
intro 18720
gen 18721
mp 1598 5455 18722
intro 18723
dne 18724
intro 18725
gen 18726
gen 18727
mp 2078 18675 18728
intro 18729
+ 127 1841
= 17767 18731
imp 18732 89
all 18733
imp 18734 89
imp 18735 89
all 18736
imp 18737 89
+ 142 2337
= 17778 18739
imp 18740 89
all 18741
imp 18742 89
imp 18743 89
all 18744
imp 18745 89
+ 490 12372
+ 262 7848
= 18747 18748
imp 18749 89
all 18750
imp 18751 89
imp 18752 89
all 18753
imp 18754 89
* 575 329
+ 262 18756
= 18757 18739
imp 18758 89
all 18759
imp 18760 89
spec 18753 69 5455
* 490 69
+ 142 18763
+ 127 13548
= 18764 18765
spec 18759 70 5455
= 18757 1
* 13539 5
+ 142 18769
* 575 127
* 18771 17
+ 262 18772
= 18773 1
+ 262 13539
= 18775 1
= 17767 1
+ 127 13547
* 18771 5
+ 142 18779
= 18780 1
* 1 13532
+ 18782 127
* 575 163
+ 142 18784
= 1 18785
= 18785 1
+ 127 18782
+ 1 142
= 143 18789
spec 15 127 5455
spec 18790 18782 18791
= 18785 143
= 18784 1
* 490 1457
* 575 16372
= 18796 1
* 1 13539
* 5 18771
= 18799 59
* 1 575
= 2337 18801
spec 66 490 5455
spec 18802 17 18803
refl 18798
law 18805
subst 18800 13539 13532 18804 18806
* 13524 17
* 576 1
* 5 2337
= 18809 18810
spec 85 490 16400
spec 18811 17 18812
* 1841 17
* 13550 127
= 18815 674
spec 18802 1 18803
refl 18814
law 18818
subst 18816 1841 13524 18817 18819
= 1 18815
* 12372 1
* 627 59
= 18822 18823
all 18824
spec 86 490 5455
spec 18825 1 18826
spec 13553 17 18827
subst 18821 18814 18795 18828 18819
subst 18797 18814 18808 18820 18829
subst 18797 18808 18798 18813 18830
subst 18797 18798 18782 18807 18831
= 18784 2337
refl 13548
law 18834
subst 18833 70 1457 17007 18835
subst 18794 18795 18782 18832 18836
refl 18765
law 18838
subst 18793 13548 18782 18837 18839
subst 18787 18788 18783 18792 18840
subst 18786 18765 18783 18841 18839
= 18780 143
= 18779 1
* 127 575
* 18845 5
= 18846 1
* 17 13524
* 127 576
= 18849 1
* 1457 490
spec 17363 490 17364
* 70 490
* 163 575
= 18854 18801
refl 18853
law 18856
subst 18855 70 1457 17007 18857
= 1 18854
spec 12338 490 17373
subst 18859 18853 18848 18860 18857
subst 18850 18853 18851 18858 18861
subst 18850 18851 18782 18852 18862
* 127 13550
= 18864 788
refl 13534
law 18866
subst 18865 1841 13524 18817 18867
* 18845 1
* 127 2337
= 18869 18870
spec 13508 490 13509
spec 18871 1 18872
subst 18847 13534 18848 18868 18873
subst 18847 18848 18782 18863 18874
= 18779 64
refl 13547
law 18877
subst 18876 13539 13532 18804 18878
subst 18844 13533 18782 18875 18879
refl 18778
law 18881
subst 18843 13547 18782 18880 18882
subst 18781 18788 18783 18792 18883
subst 18781 18783 18765 18842 18884
+ 142 64
= 17767 18886
= 1 18771
refl 13539
law 18889
subst 18888 13539 262 5455 18890
refl 2014
law 18892
subst 18887 262 13539 18891 18893
subst 18777 18778 18765 18885 18894
subst 18776 2014 18765 18895 5455
+ 262 1457
= 18773 18897
refl 18770
law 18899
subst 18898 13539 262 5455 18900
subst 18774 2013 18765 18896 18901
* 5 13532
+ 18903 142
= 1 18773
+ 142 18903
+ 1 262
= 1419 18907
spec 15 142 5455
spec 18908 18903 18909
= 18773 1419
= 18772 1
* 13532 5
* 18845 17
= 18914 1
* 17 491
* 17 575
* 127 18917
= 18918 1
* 11508 490
spec 13492 490 13493
* 69 490
* 329 575
= 18923 18801
refl 18922
law 18925
subst 18924 69 11508 11511 18926
= 1 18923
spec 13504 490 13510
subst 18928 18922 18916 18929 18926
subst 18919 18922 18920 18927 18930
subst 18919 18920 18903 18921 18931
* 17 6861
* 575 17
* 127 18934
= 18935 788
spec 18802 5 18803
refl 18933
law 18938
subst 18936 6861 491 18937 18939
spec 18871 5 18872
subst 18915 18933 18916 18940 18941
subst 18915 18916 18903 18932 18942
= 18772 1457
refl 18769
law 18945
subst 18944 13539 13532 18804 18946
subst 18912 18913 18903 18943 18947
subst 18911 18769 18903 18948 18900
subst 18774 18906 18904 18910 18949
subst 18905 18770 18904 18950 18900
= 18757 1419
= 18756 1
* 490 11508
* 575 2203
= 18955 1
* 5 13539
* 17 18771
= 18958 70
refl 18957
law 18960
subst 18959 13539 13532 18804 18961
* 491 17
* 18917 1
* 17 2337
= 18964 18965
spec 12339 490 12340
spec 18966 17 18967
* 6861 17
* 18934 127
= 18970 674
refl 18969
law 18972
subst 18971 6861 491 18937 18973
= 1 18970
* 18934 1
* 575 70
= 18976 18977
spec 18825 5 18826
spec 18978 17 18979
subst 18975 18969 18954 18980 18973
subst 18956 18969 18963 18974 18981
subst 18956 18963 18957 18968 18982
subst 18956 18957 18903 18962 18983
= 18756 2337
refl 18763
law 18986
subst 18985 69 11508 11511 18987
subst 18953 18954 18903 18984 18988
refl 18764
law 18990
subst 18952 18763 18903 18989 18991
subst 18768 18906 18904 18910 18992
subst 18768 18904 18770 18951 18993
subst 18768 18770 18765 18902 18994
mp 18766 18767 18995
intro 18996
mp 18761 18762 18997
intro 18998
mp 18755 5455 18999
intro 19000
gen 19001
mp 2017 5455 19002
intro 19003
dne 19004
mp 18746 5455 19005
intro 19006
gen 19007
mp 2020 5455 19008
intro 19009
dne 19010
mp 18738 5455 19011
intro 19012
gen 19013
mp 2068 5455 19014
intro 19015
dne 19016
intro 19017
intro 19018
gen 19019
gen 19020
gen 19021
gen 19022
mp 2075 18730 19023
intro 19024
spec 17773 1 5455
= 2045 2044
spec 17761 5 5455
+ 142 12296
= 1 19029
refl 2044
law 19031
subst 19030 2044 2045 5455 19032
mp 19027 19028 19033
intro 19034
mp 17763 19026 19035
intro 19036
mp 17775 5455 19037
intro 19038
gen 19039
mp 2048 5455 19040
intro 19041
dne 19042
mp 17766 5455 19043
intro 19044
gen 19045
mp 2051 5455 19046
intro 19047
dne 19048
intro 19049
gen 19050
gen 19051
gen 19052
mp 2065 19025 19053
intro 19054
= 18437 18731
imp 19056 89
all 19057
imp 19058 89
imp 19059 89
all 19060
imp 19061 89
= 18621 18739
imp 19063 89
all 19064
imp 19065 89
imp 19066 89
all 19067
imp 19068 89
+ 575 12372
= 19070 18748
imp 19071 89
all 19072
imp 19073 89
imp 19074 89
all 19075
imp 19076 89
+ 627 7868
+ 490 3270
= 19078 19079
imp 19080 89
all 19081
imp 19082 89
imp 19083 89
all 19084
imp 19085 89
* 627 148
+ 575 19087
= 19088 18748
imp 19089 89
all 19090
imp 19091 89
spec 19084 150 5455
* 575 150
+ 490 19094
* 575 25
+ 142 19096
= 19095 19097
spec 19090 25 5455
= 19088 1
+ 490 18771
+ 19101 13550
+ 575 12356
* 627 17
+ 19103 19104
= 19105 1
+ 262 18934
+ 19107 13550
+ 490 18220
+ 19109 19104
= 19110 1
+ 17778 18934
+ 490 19104
+ 19113 18220
= 19114 1
+ 18739 18934
+ 262 12372
+ 19117 18220
= 19118 1
+ 18917 142
+ 18801 19120
* 627 150
+ 262 19122
= 1 19123
= 19123 1
+ 18801 18917
+ 142 19126
* 127 627
+ 628 19128
+ 262 19129
= 19130 1
+ 142 18917
+ 18801 19132
+ 262 19128
+ 628 19134
+ 628 1
= 19135 19136
spec 18908 18917 18909
refl 19133
law 19139
subst 19137 19132 19120 19138 19140
+ 262 19136
+ 628 1419
= 19142 19143
+ 490 8
+ 5 1792
= 19145 19146
all 19147
spec 34 142 5455
spec 19148 18801 19149
spec 19144 18917 19150
subst 19131 19133 19121 19141 19151
= 19123 1419
= 19122 1
* 575 42
+ 5 127
* 627 19156
= 19157 1
+ 2337 18934
+ 12372 18220
= 19160 1
+ 18801 18934
+ 628 18220
= 19163 19136
= 7848 8060
spec 66 575 5455
spec 19165 17 19166
refl 19162
law 19168
subst 19164 18934 18917 19167 19169
+ 1 18220
= 19160 19171
spec 19165 1 19166
refl 19159
law 19174
subst 19172 2337 18801 19173 19175
subst 19161 19162 19126 19170 19176
* 627 8
+ 12372 7848
= 19178 19179
* 1089 8
+ 7868 3270
= 19181 19182
all 19183
spec 74 575 5455
spec 19184 1 19185
spec 19180 17 19186
subst 19158 19159 19126 19177 19187
= 19122 7848
+ 1 127
= 128 19190
spec 15 17 5455
spec 19191 1 19192
refl 19096
law 19194
subst 19189 25 42 19193 19195
subst 19154 19155 19126 19188 19196
refl 19097
law 19198
subst 19153 19096 19126 19197 19199
subst 19125 19127 19121 19152 19200
subst 19124 19097 19121 19201 19199
+ 18801 142
+ 19203 18917
+ 628 262
+ 19205 19128
= 19206 1
+ 19205 1
= 19208 19143
+ 12366 5
+ 19210 1
+ 12366 8
= 19211 19212
all 19213
spec 23 18801 5455
spec 19214 142 19215
spec 19209 18917 19216
subst 19207 19133 19121 19141 19217
+ 19203 18934
+ 19205 18220
= 19220 19208
refl 19219
law 19222
subst 19221 18934 18917 19167 19223
= 19118 19171
= 19117 1
+ 142 18801
spec 18908 18801 18909
= 19117 1419
refl 18739
law 19230
subst 19229 2337 18801 19173 19231
subst 19226 19227 19203 19228 19232
refl 19116
law 19234
subst 19225 18739 19203 19233 19235
subst 19119 19219 19204 19224 19236
subst 19119 19204 19121 19218 19237
subst 19119 19121 19097 19202 19238
= 19114 19171
refl 19112
law 19241
subst 19240 17778 18739 5455 19242
subst 19115 19116 19097 19239 19243
+ 18917 262
+ 576 19245
= 1 19114
+ 576 262
+ 19248 18917
* 17 627
+ 19250 490
+ 19251 19128
= 19252 1
+ 262 18917
+ 576 19254
+ 490 19128
+ 19250 19256
+ 19250 1
= 19257 19258
+ 1 490
= 1792 19260
spec 15 262 5455
spec 19261 18917 19262
refl 19255
law 19264
subst 19259 19254 19245 19263 19265
+ 19251 1
+ 19250 1792
= 19267 19268
* 127 1089
+ 19270 5
+ 19271 1
+ 19270 8
= 19272 19273
all 19274
spec 23 576 5455
spec 19275 262 19276
spec 19269 18917 19277
subst 19253 19255 19246 19266 19278
+ 19248 18934
+ 19251 18220
= 19281 19267
refl 19280
law 19283
subst 19282 18934 18917 19167 19284
= 19113 1
+ 262 576
spec 19261 576 19262
= 19113 1792
spec 19165 5 19166
refl 17778
law 19291
subst 19289 13550 576 19290 19292
subst 19286 19287 19248 19288 19293
subst 19240 17778 19248 19294 19242
subst 19115 19280 19249 19285 19295
subst 19115 19249 19246 19279 19296
subst 19247 19112 19246 19297 19242
+ 19245 576
+ 19128 490
+ 19300 19250
= 19301 1
+ 18917 19248
+ 19128 19258
+ 19128 1
+ 19250 19305
= 19304 19306
* 142 1089
+ 19308 8
+ 19308 1
+ 5 19310
= 19309 19311
all 19312
spec 34 18917 5455
spec 19313 576 19314
spec 19307 262 19315
+ 18917 19287
+ 490 19250
+ 19128 19318
= 19319 19305
refl 19317
law 19321
subst 19320 19287 19248 19288 19322
+ 19300 1
+ 19128 1792
= 19324 19325
+ 19308 5
+ 19327 1
= 19328 19309
all 19329
spec 23 18917 5455
spec 19330 262 19331
spec 19326 576 19332
subst 19302 19317 19303 19323 19333
subst 19302 19303 19246 19316 19334
+ 19245 13550
+ 19300 19104
= 19337 19324
refl 19336
law 19339
subst 19338 13550 576 19290 19340
+ 1 19104
= 19110 19342
= 19109 1
= 19109 1792
refl 19107
law 19346
subst 19345 18934 18917 19167 19347
subst 19344 19254 19245 19263 19348
refl 19108
law 19350
subst 19343 19107 19245 19349 19351
subst 19111 19336 19299 19341 19352
subst 19111 19299 19246 19335 19353
subst 19111 19246 19112 19298 19354
subst 19111 19112 19097 19244 19355
= 19105 19342
refl 19102
law 19358
subst 19357 19101 19107 5455 19359
subst 19106 19108 19097 19356 19360
+ 18845 490
+ 576 19362
= 1 19105
+ 19362 576
+ 12326 575
+ 19366 19250
= 19367 1
+ 576 490
+ 18845 19369
+ 12326 19258
+ 12326 1
+ 19250 19372
= 19371 19373
* 262 1089
+ 19375 8
+ 19375 1
+ 5 19377
= 19376 19378
all 19379
spec 34 18845 5455
spec 19380 576 19381
spec 19374 490 19382
+ 490 576
+ 18845 19384
+ 575 19250
+ 12326 19386
= 19387 19372
+ 1 575
= 2293 19389
spec 15 490 5455
spec 19390 576 19391
refl 19385
law 19393
subst 19388 19384 19369 19392 19394
+ 19366 1
+ 12326 2293
= 19396 19397
+ 19375 5
+ 19399 1
= 19400 19376
all 19401
spec 23 18845 5455
spec 19402 490 19403
spec 19398 576 19404
subst 19368 19385 19370 19395 19405
subst 19368 19370 19363 19383 19406
+ 19362 13550
+ 19366 19104
= 19409 19396
refl 19408
law 19411
subst 19410 13550 576 19290 19412
= 19103 1
+ 490 18845
spec 19390 18845 19391
= 19103 2293
spec 19165 127 19166
refl 19101
law 19419
subst 19417 18771 18845 19418 19420
subst 19414 19415 19362 19416 19421
subst 19357 19101 19362 19422 19359
subst 19106 19408 19365 19413 19423
subst 19106 19365 19363 19407 19424
subst 19364 19102 19363 19425 19359
+ 576 18845
+ 490 19427
+ 19250 12326
+ 575 19429
= 19430 1
+ 576 19415
+ 575 12326
+ 19250 19433
= 19434 19258
refl 19432
law 19436
subst 19435 19415 19362 19416 19437
+ 575 19258
+ 19250 2293
= 19439 19440
+ 627 8
+ 5 10873
= 19442 19443
all 19444
spec 34 490 5455
spec 19445 576 19446
spec 19441 18845 19447
subst 19431 19432 19363 19438 19448
= 19088 2293
= 19087 1
* 575 19156
+ 17 142
* 627 19453
= 19454 1
+ 13550 18771
+ 19104 12356
= 19457 1
+ 576 18771
+ 19250 12356
= 19460 19258
refl 19459
law 19462
subst 19461 18771 18845 19418 19463
+ 1 12356
= 19457 19465
refl 19456
law 19467
subst 19466 13550 576 19290 19468
subst 19458 19459 19427 19464 19469
* 627 25
+ 19104 7848
= 19471 19472
spec 19184 5 19185
spec 19473 127 19474
subst 19455 19456 19427 19470 19475
= 19087 7848
spec 18790 5 18791
refl 19094
law 19479
subst 19477 150 19156 19478 19480
subst 19451 19452 19427 19476 19481
refl 19095
law 19483
subst 19450 19094 19427 19482 19484
subst 19100 19428 19363 19449 19485
subst 19100 19363 19102 19426 19486
subst 19100 19102 19097 19361 19487
mp 19098 19099 19488
intro 19489
mp 19092 19093 19490
intro 19491
mp 19086 5455 19492
intro 19493
gen 19494
mp 18742 5455 19495
intro 19496
dne 19497
mp 19077 5455 19498
intro 19499
gen 19500
mp 18745 5455 19501
intro 19502
dne 19503
mp 19069 5455 19504
intro 19505
gen 19506
mp 2017 5455 19507
intro 19508
dne 19509
mp 19062 5455 19510
intro 19511
gen 19512
mp 2020 5455 19513
intro 19514
dne 19515
intro 19516
intro 19517
gen 19518
gen 19519
gen 19520
gen 19521
mp 2043 19055 19522
intro 19523
+ 127 161
= 1202 19525
imp 19526 89
all 19527
imp 19528 89
= 1202 161
imp 19530 89
all 19531
imp 19532 89
+ 142 5
= 1469 19534
imp 19535 89
all 19536
imp 19537 89
= 1469 142
imp 19539 89
all 19540
imp 19541 89
imp 19538 19542
imp 1555 19543
= 1841 18
imp 19545 89
all 19546
imp 19547 89
= 1841 17
imp 19549 89
all 19550
imp 19551 89
imp 19548 19552
imp 1882 19553
all 19554
spec 1998 127 5455
spec 19555 17 19556
spec 19544 163 19557
= 163 163
spec 19531 5 5455
refl 163
law 19561
mp 19559 19560 19562
intro 19563
mp 19533 19558 19564
= 788 2000
spec 19527 1 5455
= 299 1
= 1 19525
refl 2000
law 19570
subst 19569 2000 2001 5455 19571
+ 0 299
= 1 19573
= 19573 1
+ 0 674
spec 3 674 5455
= 19573 2
refl 2001
law 19579
subst 19578 788 674 16442 19580
subst 19575 19576 674 19577 19581
subst 19574 2001 674 19582 19580
subst 19568 674 2001 19583 16442
subst 19568 2001 2000 19572 19584
mp 19566 19567 19585
intro 19586
mp 19529 19565 19587
mp 2069 5455 19588
intro 19589
gen 19590
mp 2004 5455 19591
intro 19592
dne 19593
mp 792 5455 19594
intro 19595
gen 19596
mp 2007 5455 19597
intro 19598
dne 19599
intro 19600
gen 19601
gen 19602
mp 2011 19524 19603
intro 19604
+ 5 17
= 788 19606
imp 19607 89
all 19608
imp 19609 89
= 1202 17
imp 19611 89
all 19612
imp 19613 89
= 1202 18
imp 19615 89
all 19616
imp 19617 89
imp 19618 1206
imp 19614 19619
= 1469 18
imp 19621 89
all 19622
imp 19623 89
imp 19624 1555
imp 1473 19625
all 19626
spec 1993 17 5455
spec 19627 1 19628
spec 19620 5 19629
mp 1261 19630 5455
spec 18028 1 18029
subst 1206 8 13 19632 5455
mp 19610 19631 19633
intro 19634
intro 19635
gen 19636
gen 19637
gen 19638
mp 1999 19605 19639
intro 19640
= 1202 2390
imp 19642 89
all 19643
= 1469 127
imp 19645 89
all 19646
imp 19647 89
+ 15258 1
= 19649 142
imp 19650 89
all 19651
imp 19652 89
subst 1312 17 0 5455 11312
spec 102 142 5455
subst 1882 0 17 19654 19655
intro 19656
= 128 0
imp 19658 89
all 19659
imp 19660 89
spec 1916 17 5455
+ 127 142
+ 19663 1
+ 0 142
= 19664 19665
imp 19666 89
all 19667
imp 19668 89
+ 19534 1
+ 0 5
= 19670 19671
imp 19672 89
all 19673
imp 19674 89
= 143 0
imp 19676 89
all 19677
imp 19678 89
imp 19675 19679
+ 941 1
= 19681 18
imp 19682 89
all 19683
imp 19684 89
imp 19685 12080
all 19686
spec 181 17 5455
spec 19687 0 19688
spec 19680 127 19689
= 19649 19665
imp 19691 89
all 19692
imp 19693 89
= 19664 15258
imp 19695 89
all 19696
imp 19697 89
+ 142 262
+ 19699 1
= 19700 15370
imp 19701 89
all 19702
imp 19703 89
+ 15370 1
= 19705 5
imp 19706 89
all 19707
imp 19708 89
= 19700 5
imp 19710 89
all 19711
imp 19712 89
imp 19709 19713
imp 19704 19714
+ 0 127
+ 262 490
+ 19717 1
= 19718 17
imp 19719 89
all 19720
imp 19721 89
= 19718 5
imp 19723 89
all 19724
imp 19725 89
imp 123 19726
imp 19722 19727
all 19728
+ 17 127
spec 140 19730 5455
spec 19729 2390 19731
spec 19715 19716 19732
= 19730 2390
= 19663 1
imp 19735 19713
spec 125 19730 5455
spec 19736 2390 19737
spec 18790 17 18791
refl 2390
law 19740
subst 15259 2390 19730 19739 19741
mp 19734 19738 19742
mp 19698 19733 19743
= 143 19665
imp 19745 89
all 19746
imp 19747 89
= 19705 262
imp 19749 89
all 19750
imp 19751 89
imp 12084 19709
imp 19752 19753
+ 490 262
+ 19755 1
= 19756 17
imp 19757 89
all 19758
imp 19759 89
= 19756 5
imp 19761 89
all 19762
imp 19763 89
imp 123 19764
imp 19760 19765
all 19766
spec 140 2390 5455
spec 19767 127 19768
spec 19754 19716 19769
mp 19653 19770 5455
= 127 19716
imp 4023 12084
spec 125 127 5455
spec 19773 19716 19774
= 1 19665
spec 3 127 5455
refl 19716
law 19778
subst 19776 19716 127 19777 19779
mp 19772 19775 19780
mp 19748 19771 19781
mp 19694 19744 19782
mp 19669 19690 19783
mp 19661 19662 19784
mp 318 19657 19785
intro 19786
= 18167 142
imp 19788 89
all 19789
imp 19790 89
= 19649 2012
imp 19792 89
all 19793
imp 19794 89
= 19705 13539
imp 19796 89
all 19797
imp 19798 89
+ 13539 1
= 19800 5
imp 19801 89
all 19802
imp 19803 89
imp 19804 19709
imp 19799 19805
spec 19767 1202 19768
spec 19806 127 19807
= 2390 1202
= 15258 1
imp 19810 19709
spec 125 2390 5455
spec 19811 1202 19812
= 1 2012
refl 1202
law 19815
subst 19814 1202 2390 5455 19816
mp 19809 19813 19817
mp 19795 19808 19818
= 17958 142
imp 19820 89
all 19821
imp 19822 89
= 18167 12296
imp 19824 89
all 19825
imp 19826 89
= 19800 12320
imp 19828 89
all 19829
imp 19830 89
+ 12320 1
= 19832 5
imp 19833 89
all 19834
imp 19835 89
imp 19836 19804
imp 19831 19837
+ 18771 1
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
spec 140 1202 5455
spec 19850 299 19851
spec 19838 127 19852
= 1419 262
imp 19854 89
all 19855
imp 19856 89
= 1792 490
imp 19858 89
all 19859
imp 19860 89
= 19800 6861
imp 19862 89
all 19863
imp 19864 89
imp 123 19865
imp 19861 19866
= 2293 575
imp 19868 89
all 19869
imp 19870 89
+ 18934 1
= 19872 13550
imp 19873 89
all 19874
imp 19875 89
imp 123 19876
imp 19871 19877
all 19878
= 10873 127
imp 19880 89
all 19881
imp 19882 89
+ 19104 1
= 19884 163
imp 19885 89
all 19886
imp 19887 89
imp 123 19888
imp 19883 19889
all 19890
all 19891
spec 172 142 5455
spec 19892 142 19893
spec 19879 1 19894
spec 19867 5 19895
spec 107 142 5455
mp 19857 19896 19897
imp 819 811
spec 221 5 5455
spec 19899 1 19900
mp 215 19901 5455
mp 219 19898 19902
mp 19827 19853 19903
= 299 127
= 12296 1
imp 19906 19836
spec 125 299 5455
spec 19907 127 19908
mp 19905 19909 5455
mp 19823 19904 19910
mp 19791 19819 19911
mp 19653 19787 19912
mp 19648 5455 19913
intro 19914
= 1841 142
imp 19916 89
all 19917
imp 19918 89
spec 19917 1 5455
= 17759 15258
+ 1 6861
= 19922 18789
= 6861 142
imp 19923 19924
+ 1 18934
= 19926 13
= 18934 5
imp 19927 19928
all 19929
spec 46 1469 5455
spec 19930 127 19931
spec 19925 142 19932
= 18437 1
+ 12296 1469
+ 12320 6861
= 19936 1
* 262 25
* 490 150
= 19939 1
= 19939 1841
refl 19938
law 19942
subst 19941 25 5 5455 19943
subst 19940 2012 15258 5455 19944
= 1 19939
* 490 128
+ 12320 1841
= 19947 19948
* 575 8
+ 13550 2337
= 19950 19951
all 19952
spec 74 262 5455
spec 19953 17 19954
spec 19949 1 19955
subst 19946 19938 19935 19956 19943
subst 19937 19938 15258 19945 19957
= 18437 19922
= 1 12320
refl 12296
law 19961
subst 19960 12296 142 5455 19962
refl 17759
law 19964
subst 19959 142 12296 19963 19965
subst 19934 19935 15258 19958 19966
mp 19921 19933 19967
mp 19645 19920 19968
intro 19969
mp 19919 5455 19970
intro 19971
gen 19972
mp 122 5455 19973
intro 19974
dne 19975
mp 19648 5455 19976
intro 19977
mp 215 19915 19978
intro 19979
dne 19980
mp 19648 5455 19981
intro 19982
gen 19983
mp 19644 5455 19984
intro 19985
dne 19986
mp 19614 5455 19987
intro 19988
gen 19989
mp 791 5455 19990
intro 19991
dne 19992
intro 19993
intro 19994
gen 19995
gen 19996
gen 19997
mp 1994 19641 19998
intro 19999
mp 1969 5455 5455
intro 20001
intro 20002
mp 1971 5455 20003
intro 20004
dne 20005
mp 815 5455 5455
intro 20007
intro 20008
mp 1968 20006 20009
intro 20010
dne 20011
mp 815 5455 20012
mp 1971 5455 18487
intro 20014
dne 20015
mp 901 5455 20016
imp 959 901
imp 857 20018
all 20019
imp 20020 89
imp 16901 20021
imp 20022 89
imp 20023 89
imp 17019 20024
mp 20023 5455 5455
intro 20026
intro 20027
mp 20025 5455 20028
intro 20029
dne 20030
mp 20020 5455 5455
intro 20032
intro 20033
mp 20022 20031 20034
intro 20035
dne 20036
spec 20019 1 20037
mp 959 20038 5455
mp 901 20039 5455
intro 20040
intro 20041
gen 20042
mp 1975 20017 20043
intro 20044
mp 1978 20013 20045
intro 20046
intro 20047
gen 20048
gen 20049
gen 20050
mp 1985 20000 20051
intro 20052
imp 3163 89
all 20054
imp 20055 89
imp 250 20056
spec 1300 5 5455
spec 20057 1 20058
mp 250 20059 12109
imp 1940 89
all 20061
imp 20062 89
imp 17955 89
all 20064
imp 20065 89
spec 20064 1 5455
imp 334 17955
imp 304 17981
all 20069
imp 18074 18007
all 20071
all 20072
spec 1944 127 5455
spec 20073 17 20074
spec 20070 5 20075
spec 20068 1 20076
mp 369 20077 5455
mp 1940 20067 20078
intro 20079
mp 20066 5455 20080
intro 20081
gen 20082
mp 1294 5455 20083
intro 20084
dne 20085
mp 20063 5455 20086
intro 20087
gen 20088
mp 1297 20060 20089
intro 20090
dne 20091
mp 1961 5455 20092
intro 20093
= 5 5
imp 206 20095
+ 59 17
= 20097 17
imp 20098 89
all 20099
imp 20100 89
imp 20101 89
imp 201 20102
imp 20103 89
imp 250 20104
imp 20105 89
imp 20096 20106
imp 20107 89
spec 1959 5 5455
intro 11027
mp 20096 5455 20110
mp 250 11919 5455
mp 10868 20112 11932
intro 20113
dne 20114
intro 20115
mp 20105 20111 20116
intro 20117
mp 20108 20109 20118
intro 20119
mp 1961 5455 20120
intro 20121
mp 207 20094 20122
intro 20123
dne 20124
gen 20125
gen 20126
mp 1963 20053 20127
intro 20128
spec 10870 17 10871
= 246 183
imp 20131 89
all 20132
imp 20133 89
imp 201 250
imp 20134 20135
spec 8040 208 8041
spec 20136 17 20137
imp 112 545
spec 190 0 5455
spec 20139 1 20140
mp 112 20141 12102
mp 545 20138 20142
mp 368 5455 17578
intro 20144
dne 20145
mp 364 20143 20146
mp 324 20130 20147
mp 17562 20148 19654
intro 20149
dne 20150
intro 20151
mp 1928 5455 20152
mp 364 5455 20146
spec 1931 5 5455
mp 368 5455 18089
intro 20156
dne 20157
mp 366 20155 20158
intro 20159
mp 1933 20154 20160
intro 20161
intro 20162
mp 1937 20153 20163
intro 20164
intro 20165
gen 20166
gen 20167
gen 20168
gen 20169
mp 1945 20129 20170
intro 20171
mp 102 5455 17320
spec 92 1 5455
mp 92 5455 20174
intro 5455
intro 20176
gen 20177
mp 1920 20175 20178
intro 20179
mp 1923 20173 20180
intro 20181
gen 20182
mp 1927 20172 20183
intro 20184
spec 229 1 5455
spec 228 0 20186
mp 1915 20187 5455
mp 112 20188 12102
intro 20189
gen 20190
mp 1917 20185 20191
intro 20192
imp 2368 2331
imp 20194 89
imp 20195 89
all 20196
imp 20197 89
imp 20198 2345
imp 20199 89
imp 20200 89
imp 2494 20201
imp 20202 89
imp 20203 89
imp 2354 20204
imp 20205 89
imp 2297 1320
imp 3298 3951
imp 20208 89
imp 20209 89
imp 485 20210
imp 20211 89
imp 20212 89
all 20213
imp 20214 89
imp 20215 89
all 20216
imp 20217 89
imp 20218 1545
imp 20219 89
imp 20220 89
all 20221
imp 20222 89
imp 20223 2502
imp 20224 89
imp 20225 89
imp 3913 20226
imp 20227 89
imp 20228 89
imp 20207 20229
imp 20230 89
= 17 142
imp 20231 20232
imp 20206 20233
imp 14866 16589
imp 20235 89
imp 20236 89
all 20237
imp 20238 89
= 7848 127
imp 20240 89
all 20241
imp 20242 89
imp 20243 89
imp 10956 20244
imp 3222 20245
imp 20246 89
imp 20239 20247
imp 20248 89
imp 20249 89
imp 14852 20250
imp 20251 89
imp 20252 89
imp 14851 20253
imp 20254 89
imp 11624 10950
imp 20256 89
imp 20257 89
all 20258
imp 20259 89
imp 20260 14874
imp 20261 89
imp 20262 89
imp 11222 20263
imp 20264 89
imp 20265 89
imp 11613 20266
imp 20267 89
imp 20268 305
imp 20255 20269
all 20270
imp 11171 3524
imp 20272 89
imp 20273 89
all 20274
imp 20275 89
imp 20276 3708
imp 20277 89
imp 20278 89
imp 14963 20279
imp 20280 89
imp 20281 89
imp 11221 20282
imp 20283 89
imp 20284 8183
imp 15482 20285
all 20286
all 20287
= 674 1089
imp 20289 89
imp 3596 20290
imp 20291 89
imp 20292 89
all 20293
imp 20294 89
= 3531 127
imp 20296 89
all 20297
imp 20298 89
imp 20299 89
imp 3858 20300
imp 2608 20301
imp 20302 89
imp 20295 20303
imp 20304 89
imp 20305 89
imp 4649 20306
imp 20307 89
imp 20308 89
imp 3582 20309
imp 20310 89
imp 8145 305
imp 20311 20312
all 20313
all 20314
all 20315
imp 2938 1831
imp 20317 89
imp 20318 89
all 20319
imp 20320 89
= 2697 127
imp 20322 89
all 20323
imp 20324 89
imp 20325 89
imp 1363 20326
imp 2695 20327
imp 20328 89
imp 20321 20329
imp 20330 89
imp 20331 89
imp 1798 20332
imp 20333 89
imp 20334 89
imp 2922 20335
imp 20336 89
imp 15054 305
imp 20337 20338
all 20339
all 20340
all 20341
all 20342
spec 1901 262 5455
spec 20343 142 20344
spec 20316 5 20345
spec 20288 1 20346
spec 20271 127 20347
spec 20234 17 20348
mp 1894 20349 5455
mp 1857 20350 5455
mp 17918 5455 20351
intro 20352
gen 20353
mp 1904 5455 20354
intro 20355
dne 20356
intro 20357
gen 20358
intro 20359
gen 20360
gen 20361
gen 20362
gen 20363
mp 1912 20193 20364
intro 20365
imp 1796 89
= 8 262
imp 20368 89
all 20369
imp 20370 89
imp 20371 4023
imp 12084 20372
spec 229 127 5455
spec 20373 5 20374
imp 1829 2183
all 20376
imp 20377 1729
imp 1729 20377
imp 20379 89
imp 20378 20380
imp 1873 1356
all 20382
imp 2368 1544
all 20384
imp 20218 2561
all 20386
= 1419 127
imp 20388 89
all 20389
imp 20390 89
imp 20387 20391
imp 20391 20387
imp 20393 89
imp 20392 20394
imp 20395 89
imp 2378 20396
imp 20385 20397
imp 1551 20398
imp 2281 20399
imp 11624 10949
all 20401
imp 5708 4221
imp 20403 89
imp 20404 89
imp 485 20405
imp 20406 89
imp 20407 89
all 20408
imp 20409 89
imp 20410 89
all 20411
imp 20412 89
imp 20413 2285
all 20414
= 1792 17
imp 20416 89
all 20417
imp 20418 89
imp 20415 20419
imp 20419 20415
imp 20421 89
imp 20420 20422
imp 20423 89
imp 10899 20424
imp 20402 20425
imp 10956 20426
imp 3222 20427
all 20428
imp 11171 1190
all 20430
imp 3256 959
all 20432
= 2293 17
imp 20434 89
all 20435
imp 20436 89
imp 20433 20437
imp 20437 20433
imp 20439 89
imp 20438 20440
imp 20441 89
imp 3275 20442
imp 20431 20443
imp 1201 20444
imp 3268 20445
all 20446
all 20447
imp 8132 1190
all 20449
imp 3596 959
all 20451
imp 20452 1729
imp 1729 20452
imp 20454 89
imp 20453 20455
imp 20456 89
imp 3536 20457
imp 20450 20458
imp 1201 20459
imp 2608 20460
all 20461
all 20462
all 20463
spec 1742 262 5455
spec 20464 127 20465
spec 20448 142 20466
spec 20429 5 20467
spec 20400 1 20468
= 2293 5
imp 20470 89
all 20471
imp 20472 89
imp 20473 89
imp 20474 3921
spec 258 262 5455
spec 20475 51 20476
mp 20367 20477 5455
mp 1840 20469 20478
mp 1363 20479 5455
imp 2510 20385
imp 20268 20402
all 20482
imp 11171 1191
imp 20484 89
imp 20485 89
all 20486
imp 20487 89
imp 1201 3275
imp 3268 20489
imp 20490 89
imp 20488 20491
imp 20492 89
imp 20493 89
imp 320 20494
imp 20495 89
imp 20496 89
imp 11221 20497
imp 20498 89
imp 20499 20431
all 20500
all 20501
spec 1748 262 5455
spec 20502 142 20503
spec 20483 5 20504
spec 20481 1 20505
mp 1894 20506 5455
mp 20383 20480 20507
imp 2510 2501
imp 20268 14873
all 20510
imp 20499 20490
all 20512
all 20513
spec 1753 262 5455
spec 20514 142 20515
spec 20511 5 20516
spec 20509 1 20517
mp 1894 20518 5455
mp 1840 20519 20478
mp 1363 20520 5455
mp 1883 20508 20521
mp 20378 5455 5455
intro 20523
intro 20524
mp 20381 20522 20525
intro 20526
dne 20527
imp 20231 20387
imp 11624 2285
all 20530
imp 20268 20531
all 20532
imp 11171 959
all 20534
imp 20499 20535
all 20536
all 20537
spec 1760 262 5455
spec 20538 142 20539
spec 20533 127 20540
spec 20529 17 20541
mp 1857 20542 5455
mp 20377 20528 20543
mp 1729 20375 20544
imp 1873 2183
all 20546
imp 20547 17434
imp 17434 20547
imp 20549 89
imp 20548 20550
imp 1829 1830
all 20552
imp 20218 1544
all 20554
imp 2368 2561
all 20556
= 128 262
imp 20558 89
all 20559
imp 20560 89
imp 20557 20561
imp 20561 20557
imp 20563 89
imp 20562 20564
imp 20565 89
imp 2378 20566
imp 20555 20567
imp 1551 20568
imp 2281 20569
imp 14866 2285
all 20571
imp 20572 1729
imp 1729 20572
imp 20574 89
imp 20573 20575
imp 20576 89
imp 10899 20577
imp 20402 20578
imp 10956 20579
imp 3222 20580
all 20581
imp 15459 959
all 20583
imp 20584 12080
imp 12080 20584
imp 20586 89
imp 20585 20587
imp 20588 89
imp 3275 20589
imp 20431 20590
imp 1201 20591
imp 3268 20592
all 20593
all 20594
spec 20464 5 20465
spec 20595 142 20596
spec 20582 127 20597
spec 20570 17 20598
mp 1840 20599 20478
mp 1363 20600 5455
imp 20231 20555
spec 20483 127 20504
spec 20602 17 20603
mp 1857 20604 5455
mp 20553 20601 20605
imp 20231 2501
spec 20511 127 20516
spec 20607 17 20608
mp 1857 20609 5455
mp 1840 20610 20478
mp 1363 20611 5455
mp 1846 20606 20612
mp 20548 5455 5455
intro 20614
intro 20615
mp 20551 20613 20616
intro 20617
dne 20618
imp 2510 20557
spec 20533 5 20540
spec 20620 1 20621
mp 1894 20622 5455
mp 20547 20619 20623
mp 17434 20545 20624
mp 305 5455 20625
intro 20626
imp 1873 1765
imp 20628 89
imp 20629 89
all 20630
imp 20631 89
imp 1771 1883
imp 1840 20633
imp 20634 89
imp 20632 20635
imp 20636 89
imp 20637 89
imp 1763 20638
imp 20639 89
imp 20640 89
imp 1858 20641
imp 20642 89
imp 1762 318
imp 2368 1765
imp 20645 89
imp 20646 89
all 20647
imp 20648 89
imp 1771 2378
imp 2281 20650
imp 20651 89
imp 20649 20652
imp 20653 89
imp 20654 89
imp 20644 20655
imp 20656 89
imp 20657 89
imp 2354 20658
imp 20659 89
imp 20660 318
imp 11624 1765
imp 20662 89
imp 20663 89
all 20664
imp 20665 89
imp 1771 10899
imp 3222 20667
imp 20668 89
imp 20666 20669
imp 20670 89
imp 20671 89
imp 1763 20672
imp 20673 89
imp 20674 89
imp 11613 20675
imp 20676 89
imp 20677 319
all 20678
spec 1785 262 5455
spec 20679 5 20680
spec 20661 1 20681
imp 206 318
= 1457 5
imp 20684 89
imp 2368 20685
imp 20686 89
imp 20687 89
all 20688
imp 20689 89
imp 207 2342
imp 2281 20691
imp 20692 89
imp 20690 20693
imp 20694 89
imp 20695 89
imp 20683 20696
imp 20697 89
imp 20698 89
imp 2354 20699
imp 20700 89
subst 20701 142 0 5455 5455
mp 20643 20682 20702
subst 1232 5 0 20703 11027
imp 1762 1244
imp 17315 89
imp 1829 20706
imp 20707 89
imp 20708 89
all 20709
imp 20710 89
imp 1771 1846
imp 1840 20712
imp 20713 89
imp 20711 20714
imp 20715 89
imp 20716 89
imp 20705 20717
imp 20718 89
imp 20719 89
imp 1797 20720
imp 20721 89
imp 1762 1320
imp 20218 1765
imp 20724 89
imp 20725 89
all 20726
imp 20727 89
imp 20728 20652
imp 20729 89
imp 20730 89
imp 20723 20731
imp 20732 89
imp 20733 89
imp 20207 20734
imp 20735 89
imp 20736 1320
spec 20679 127 20680
spec 20737 17 20738
imp 206 1320
= 8229 5
imp 20741 89
imp 20218 20742
imp 20743 89
imp 20744 89
all 20745
imp 20746 89
= 2337 142
imp 20748 89
all 20749
imp 20750 89
imp 20751 89
imp 207 20752
imp 2281 20753
imp 20754 89
imp 20747 20755
imp 20756 89
imp 20757 89
imp 20740 20758
imp 20759 89
imp 20760 89
imp 20207 20761
imp 20762 89
subst 20763 142 0 5455 5455
mp 20722 20739 20764
subst 4023 0 5 20704 20765
mp 305 5455 20766
intro 20767
mp 1363 20627 20768
intro 20769
dne 20770
mp 305 5455 20771
intro 20772
imp 2510 2354
imp 20268 11613
all 20775
imp 20499 11221
all 20777
all 20778
spec 1790 262 5455
spec 20779 142 20780
spec 20776 5 20781
spec 20774 1 20782
mp 1894 20783 5455
mp 1796 20784 5455
subst 1232 5 0 20785 11027
imp 20231 20207
spec 20776 127 20781
spec 20787 17 20788
mp 1857 20789 5455
mp 1796 20790 5455
subst 4023 0 5 20786 20791
mp 305 5455 20792
intro 20793
mp 20367 20773 20794
intro 20795
dne 20796
intro 20797
intro 20798
gen 20799
gen 20800
gen 20801
gen 20802
gen 20803
gen 20804
mp 1902 20366 20805
intro 20806
mp 1158 5455 5455
intro 20808
mp 1209 5455 5455
intro 20810
intro 20811
mp 1211 5455 20812
intro 20813
dne 20814
mp 1209 20809 20815
intro 20816
mp 1196 5455 5455
intro 20818
intro 20819
mp 1211 5455 20820
intro 20821
dne 20822
mp 1196 20817 20823
intro 20824
mp 1212 5455 5455
intro 20826
intro 20827
mp 1214 5455 20828
intro 20829
dne 20830
mp 1212 20825 20831
intro 20832
mp 320 5455 5455
intro 20834
intro 20835
mp 1214 5455 20836
intro 20837
dne 20838
mp 320 20833 20839
intro 20840
mp 1215 5455 5455
intro 20842
intro 20843
mp 1217 5455 20844
intro 20845
dne 20846
mp 1215 20841 20847
intro 20848
mp 1159 5455 5455
intro 20850
intro 20851
mp 1217 5455 20852
intro 20853
dne 20854
mp 1159 20849 20855
intro 20856
mp 1218 20857 5455
intro 20858
intro 20859
gen 20860
gen 20861
gen 20862
gen 20863
mp 1791 20807 20864
intro 20865
mp 1762 5455 12105
intro 20867
mp 1773 5455 5455
intro 20869
intro 20870
mp 1775 5455 20871
intro 20872
dne 20873
mp 1773 20868 20874
intro 20875
mp 1770 5455 5455
intro 20877
intro 20878
mp 1775 5455 20879
intro 20880
dne 20881
mp 1770 20876 20882
intro 20883
mp 1776 5455 5455
intro 20885
intro 20886
mp 1778 5455 20887
intro 20888
dne 20889
mp 1776 20884 20890
intro 20891
mp 1763 5455 5455
intro 20893
intro 20894
mp 1778 5455 20895
intro 20896
dne 20897
mp 1763 20892 20898
intro 20899
mp 1779 5455 5455
intro 20901
intro 20902
mp 1781 5455 20903
intro 20904
dne 20905
mp 1779 20900 20906
intro 20907
mp 1243 5455 5455
intro 20909
intro 20910
mp 1781 5455 20911
intro 20912
dne 20913
mp 1243 20908 20914
intro 20915
mp 1782 20916 5455
intro 20917
gen 20918
gen 20919
gen 20920
mp 1786 20866 20921
intro 20922
spec 957 5 5455
imp 1456 1458
imp 1857 20925
imp 20218 2331
imp 20927 89
imp 20928 89
all 20929
imp 20930 89
imp 20931 2345
imp 20932 89
imp 20933 89
imp 3913 20934
imp 20935 89
imp 20936 89
imp 20207 20937
imp 20938 89
imp 1829 1356
imp 20939 20940
all 20941
imp 15224 15425
imp 20943 89
imp 20944 89
all 20945
imp 20946 89
imp 20947 15438
imp 20948 89
imp 20949 89
imp 10937 20950
imp 20951 89
imp 20952 89
imp 15213 20953
imp 20954 89
imp 2528 1544
imp 20955 20956
all 20957
all 20958
imp 10948 1459
imp 20960 89
imp 20961 89
all 20962
imp 20963 89
= 3270 17
imp 20965 89
all 20966
imp 20967 89
imp 20968 89
imp 1257 20969
imp 3268 20970
imp 20971 89
imp 20964 20972
imp 20973 89
imp 20974 89
imp 1425 20975
imp 20976 89
imp 20977 89
imp 10936 20978
imp 20979 89
imp 11624 1190
imp 20980 20981
all 20982
all 20983
all 20984
spec 1491 142 5455
spec 20985 127 20986
spec 20959 17 20987
spec 20942 5 20988
spec 20926 1 20989
mp 1485 20990 5455
mp 1189 20991 5455
mp 1190 20924 20992
intro 20993
intro 20994
gen 20995
intro 20996
gen 20997
gen 20998
gen 20999
gen 21000
mp 1761 20923 21001
intro 21002
mp 1201 11651 5455
intro 21004
mp 1209 21005 20815
intro 21006
mp 1196 21007 20823
intro 21008
mp 1212 21009 20831
intro 21010
mp 320 21011 20839
intro 21012
mp 1215 21013 20847
intro 21014
mp 1159 21015 20855
intro 21016
mp 1218 21017 5455
intro 21018
intro 21019
intro 21020
gen 21021
gen 21022
gen 21023
gen 21024
mp 1754 21003 21025
intro 21026
intro 20992
gen 21028
intro 21029
gen 21030
gen 21031
gen 21032
gen 21033
mp 1749 21027 21034
intro 21035
imp 1721 89
all 21037
imp 701 1815
all 21039
all 21040
imp 21041 719
imp 21042 89
imp 21043 89
imp 485 21044
imp 21045 89
imp 21046 89
all 21047
imp 21048 89
imp 21049 89
all 21050
imp 21051 89
imp 21052 89
all 21053
imp 21054 89
spec 1291 142 5455
spec 21055 5 21056
imp 14539 89
all 21058
imp 10989 89
all 21060
imp 21061 89
spec 1291 262 5455
spec 21062 142 21063
= 11508 142
= 18964 262
imp 21066 89
all 21067
imp 21068 89
= 2337 127
imp 21070 89
all 21071
imp 21072 89
= 18964 2203
imp 21074 89
all 21075
imp 21076 89
* 19128 1
= 21078 163
imp 21079 89
all 21080
imp 21081 89
imp 21082 10898
imp 1201 21083
* 161 1
= 21085 299
imp 21086 89
all 21087
imp 21088 89
imp 21089 1599
imp 1257 21090
all 21091
spec 1706 5 5455
spec 21092 490 21093
spec 21084 17 21094
subst 17314 11508 142 5455 17318
subst 4292 11508 0 17316 21096
mp 1320 5455 21097
intro 21098
mp 2471 21095 21099
= 21078 5
imp 21101 89
all 21102
imp 21103 89
subst 21104 142 11508 21096 5455
mp 21077 21100 21105
mp 21073 5455 21106
intro 21107
= 18964 5
imp 21109 89
all 21110
imp 21111 89
= 21078 17
imp 21113 89
all 21114
imp 21115 89
imp 1599 21104
imp 21116 21117
* 19308 1
= 21119 17
imp 21120 89
all 21121
imp 21122 89
= 21119 5
imp 21124 89
all 21125
imp 21126 89
imp 1599 21127
imp 21123 21128
all 21129
spec 1603 491 5455
spec 21130 1 21131
spec 21118 142 21132
= 184 2874
imp 21134 89
all 21135
imp 21136 89
imp 21137 1815
all 21138
all 21139
s 19308
+ 21141 1
s 570
* 21143 5
s 21144
= 21142 21145
imp 21146 89
all 21147
imp 21148 89
* 1 21145
+ 21150 19308
= 17 21151
imp 21152 89
all 21153
imp 21154 89
imp 21155 89
imp 21149 21156
imp 21157 89
imp 21158 89
imp 21140 21159
imp 21160 89
imp 21161 89
imp 485 21162
imp 21163 89
imp 21164 89
all 21165
imp 21166 89
imp 21167 89
all 21168
imp 21169 89
= 261 490
imp 21171 89
all 21172
imp 21173 89
= 3987 575
imp 21175 89
all 21176
imp 21177 89
= 184 3193
imp 21179 89
all 21180
imp 21181 89
imp 21182 2315
all 21183
all 21184
* 262 1426
s 21186
+ 21187 1
s 1516
* 21189 5
s 21190
= 21188 21191
imp 21192 89
all 21193
imp 21194 89
* 1 21191
+ 21196 21186
= 17 21197
imp 21198 89
all 21199
imp 21200 89
imp 21201 89
imp 21195 21202
imp 21203 89
imp 21204 89
imp 21185 21205
imp 21206 89
imp 21207 89
imp 485 21208
imp 21209 89
imp 21210 89
all 21211
imp 21212 89
imp 21213 89
all 21214
imp 21215 89
imp 11130 21104
imp 21216 21217
imp 21178 21218
= 3102 627
imp 21220 89
all 21221
imp 21222 89
= 184 2748
imp 21224 89
all 21225
imp 21226 89
imp 21227 3437
all 21228
all 21229
s 2874
* 21231 5
s 21232
= 261 21233
imp 21234 89
all 21235
imp 21236 89
* 1 21233
+ 21238 142
= 17 21239
imp 21240 89
all 21241
imp 21242 89
imp 21243 89
imp 21237 21244
imp 21245 89
imp 21246 89
imp 21230 21247
imp 21248 89
imp 21249 89
imp 485 21250
imp 21251 89
imp 21252 89
all 21253
imp 21254 89
imp 21255 89
all 21256
imp 21257 89
imp 11157 1599
imp 21258 21259
imp 21223 21260
all 21261
= 2873 127
imp 21263 89
all 21264
imp 21265 89
= 184 2750
imp 21267 89
all 21268
imp 21269 89
imp 21270 2744
all 21271
all 21272
s 3193
* 21274 5
s 21275
= 261 21276
imp 21277 89
all 21278
imp 21279 89
* 1 21276
+ 21281 142
= 17 21282
imp 21283 89
all 21284
imp 21285 89
imp 21286 89
imp 21280 21287
imp 21288 89
imp 21289 89
imp 21273 21290
imp 21291 89
imp 21292 89
imp 485 21293
imp 21294 89
imp 21295 89
all 21296
imp 21297 89
imp 21298 89
all 21299
imp 21300 89
imp 11171 1599
imp 21301 21302
imp 21266 21303
all 21304
all 21305
imp 13262 1678
imp 21307 89
imp 21308 89
imp 485 21309
imp 21310 89
imp 21311 89
all 21312
imp 21313 89
imp 21314 89
all 21315
imp 21316 89
imp 8132 1599
imp 21317 21318
imp 147 21319
all 21320
all 21321
all 21322
spec 1696 490 5455
spec 21323 283 21324
spec 21306 262 21325
spec 21262 491 21326
spec 21219 1 21327
= 1792 142
imp 21329 89
all 21330
imp 21331 89
imp 21332 89
spec 20475 127 20476
mp 21333 21334 5455
mp 21174 21328 21335
imp 10922 1678
imp 21337 89
imp 21338 89
imp 485 21339
imp 21340 89
imp 21341 89
all 21342
imp 21343 89
imp 21344 89
all 21345
imp 21346 89
* 127 1426
s 21348
+ 21349 1
= 21350 21191
imp 21351 89
all 21352
imp 21353 89
+ 21196 21348
= 17 21355
imp 21356 89
all 21357
imp 21358 89
imp 21359 89
imp 21354 21360
imp 21361 89
imp 21362 89
imp 21185 21363
imp 21364 89
imp 21365 89
imp 485 21366
imp 21367 89
imp 21368 89
all 21369
imp 21370 89
imp 21371 89
all 21372
imp 21373 89
imp 2329 21374
imp 701 3437
all 21376
all 21377
imp 21378 719
imp 21379 89
imp 21380 89
imp 485 21381
imp 21382 89
imp 21383 89
all 21384
imp 21385 89
imp 21386 89
all 21387
imp 21388 89
imp 574 3437
all 21390
all 21391
* 127 1799
s 21393
+ 21394 1
= 21395 597
imp 21396 89
all 21397
imp 21398 89
+ 602 21393
= 17 21400
imp 21401 89
all 21402
imp 21403 89
imp 21404 89
imp 21399 21405
imp 21406 89
imp 21407 89
imp 21392 21408
imp 21409 89
imp 21410 89
imp 485 21411
imp 21412 89
imp 21413 89
all 21414
imp 21415 89
imp 21416 89
all 21417
imp 21418 89
imp 21389 21419
all 21420
spec 1153 490 5455
spec 21421 127 21422
spec 21375 5 21423
mp 21347 21424 5455
mp 21170 21336 21425
mp 14539 21426 5455
mp 21112 21133 21427
imp 11130 2183
spec 21429 1 5455
mp 14539 21430 5455
mp 857 21428 21431
mp 21069 21108 21432
intro 21433
imp 2329 1830
spec 21435 5 5455
mp 21347 21436 5455
mp 21065 21434 21437
mp 89 5455 21438
intro 21439
gen 21440
mp 21059 21064 21441
intro 21442
dne 21443
mp 89 5455 21444
intro 21445
gen 21446
mp 21038 21057 21447
intro 21448
dne 21449
intro 21450
dne 21451
intro 21452
mp 1730 5455 21453
imp 10933 89
all 21455
spec 21062 17 21063
imp 1599 1206
imp 19614 21458
all 21459
spec 1603 5 5455
spec 21460 1 21461
spec 1601 142 21462
= 2293 262
imp 21464 89
all 21465
imp 21466 89
= 3987 3887
imp 21468 89
all 21469
imp 21470 89
+ 3892 262
= 17 21472
imp 21473 89
all 21474
imp 21475 89
imp 21476 89
imp 21471 21477
imp 21478 89
imp 21479 89
imp 11095 21480
imp 21481 89
imp 21482 89
imp 485 21483
imp 21484 89
imp 21485 89
all 21486
imp 21487 89
imp 21488 89
all 21489
imp 21490 89
imp 2329 1261
imp 21491 21492
imp 21467 21493
= 10873 490
imp 21495 89
all 21496
imp 21497 89
imp 10889 1599
imp 11146 21499
imp 21498 21500
all 21501
= 3234 127
imp 21503 89
all 21504
imp 21505 89
imp 2747 13786
imp 21507 89
imp 21508 89
imp 485 21509
imp 21510 89
imp 21511 89
all 21512
imp 21513 89
imp 21514 89
all 21515
imp 21516 89
imp 21517 21302
imp 21506 21518
all 21519
all 21520
spec 21323 262 21324
spec 21521 127 21522
spec 21502 5 21523
spec 21494 1 21524
mp 21332 21525 5455
mp 14726 21526 5455
mp 10933 21527 5455
mp 1599 21463 21528
spec 855 17 5455
spec 21435 1 5455
mp 10933 21531 5455
mp 1458 21530 21532
intro 21533
mp 857 21529 21534
mp 18436 5455 21535
intro 21536
gen 21537
mp 21456 21457 21538
intro 21539
dne 21540
intro 21541
gen 21542
intro 21543
mp 1731 21454 21544
intro 21545
intro 21546
intro 21547
intro 21548
intro 21549
gen 21550
gen 21551
gen 21552
gen 21553
gen 21554
mp 1743 21036 21555
intro 21556
spec 790 1 5455
= 142 208
imp 21559 89
all 21560
spec 213 127 5455
mp 1257 21562 5455
= 163 17
* 163 208
= 21565 235
* 161 208
= 21567 11038
= 161 127
imp 21568 21569
* 1627 208
= 21571 236
= 1627 5
imp 21572 21573
all 21574
spec 244 163 5455
spec 21575 17 21576
spec 21570 1 21577
= 21085 788
= 13603 1
* 2393 17
= 21581 1
subst 21582 161 2198 13606 5455
= 1 21581
* 13475 17
= 21585 1
= 13591 1
* 16372 142
spec 16463 142 16464
= 13603 12344
spec 16427 5 16428
refl 17367
law 21592
subst 21590 163 16372 21591 21593
= 1 13603
* 142 70
= 21085 21596
spec 16450 5 16451
spec 21597 142 21598
subst 21595 17367 17358 21599 21593
subst 21587 17367 21588 21594 21600
subst 21587 21588 16393 21589 21601
* 142 12296
= 21603 1202
refl 17378
law 21605
subst 21604 299 12331 12347 21606
* 13475 1
* 142 1469
= 21608 21609
spec 16450 142 16451
spec 21610 5 21611
subst 21586 17378 17358 21607 21612
subst 21586 17358 16393 21602 21613
= 21581 1457
spec 12345 127 12346
refl 17343
law 21617
subst 21615 289 6719 21616 21618
subst 21582 17355 16393 21614 21619
subst 21584 17343 16393 21620 21618
subst 21580 21588 16393 21589 21594
subst 21580 16393 17343 21621 21622
subst 21580 17343 2198 21583 21623
subst 21579 142 208 5455 21624
mp 21566 21578 21625
mp 21564 5455 21626
intro 21627
gen 21628
mp 21561 21563 21629
intro 21630
dne 21631
mp 1596 21558 21632
intro 21633
mp 792 5455 21634
intro 21635
gen 21636
mp 1701 5455 21637
intro 21638
dne 21639
intro 21640
intro 21641
gen 21642
gen 21643
gen 21644
mp 1707 21557 21645
intro 21646
spec 21062 1 21063
= 3987 1518
imp 21649 89
all 21650
imp 21651 89
+ 1523 262
= 17 21653
imp 21654 89
all 21655
imp 21656 89
imp 21657 89
imp 21652 21658
imp 21659 89
imp 21660 89
imp 1818 21661
imp 21662 89
imp 21663 89
imp 485 21664
imp 21665 89
imp 21666 89
all 21667
imp 21668 89
imp 21669 89
all 21670
imp 21671 89
= 16280 1518
imp 21673 89
all 21674
imp 21675 89
+ 1523 12320
= 17 21677
imp 21678 89
all 21679
imp 21680 89
imp 21681 89
imp 21676 21682
imp 21683 89
imp 21684 89
imp 1818 21685
imp 21686 89
imp 21687 89
imp 485 21688
imp 21689 89
imp 21690 89
all 21691
imp 21692 89
imp 21693 89
all 21694
imp 21695 89
* 575 142
s 21697
+ 21698 1
= 21699 2876
imp 21700 89
all 21701
imp 21702 89
+ 2881 21697
= 17 21704
imp 21705 89
all 21706
imp 21707 89
imp 21708 89
imp 21703 21709
imp 21710 89
imp 21711 89
imp 3298 21712
imp 21713 89
imp 21714 89
imp 485 21715
imp 21716 89
imp 21717 89
all 21718
imp 21719 89
imp 21720 89
all 21721
imp 21722 89
imp 20218 19568
imp 21723 21724
= 261 3887
imp 21726 89
all 21727
imp 21728 89
+ 3892 142
= 17 21730
imp 21731 89
all 21732
imp 21733 89
imp 21734 89
imp 21729 21735
imp 21736 89
imp 21737 89
imp 5708 21738
imp 21739 89
imp 21740 89
imp 485 21741
imp 21742 89
imp 21743 89
all 21744
imp 21745 89
imp 21746 89
all 21747
imp 21748 89
imp 20413 119
imp 21749 21750
all 21751
spec 11175 142 11176
spec 21752 788 21753
spec 21725 17 21754
= 21699 11184
imp 21756 89
all 21757
imp 21758 89
+ 11189 21697
= 17 21760
imp 21761 89
all 21762
imp 21763 89
imp 21764 89
imp 21759 21765
imp 21766 89
imp 21767 89
imp 11182 21768
imp 21769 89
imp 21770 89
imp 485 21771
imp 21772 89
imp 21773 89
all 21774
imp 21775 89
imp 21776 89
all 21777
imp 21778 89
+ 1799 575
= 184 21780
imp 21781 89
all 21782
imp 21783 89
imp 21784 2315
all 21785
all 21786
s 18771
+ 21788 1
+ 1089 262
s 21790
* 21791 5
s 21792
= 21789 21793
imp 21794 89
all 21795
imp 21796 89
* 1 21793
+ 21798 18771
= 17 21799
imp 21800 89
all 21801
imp 21802 89
imp 21803 89
imp 21797 21804
imp 21805 89
imp 21806 89
imp 21787 21807
imp 21808 89
imp 21809 89
imp 485 21810
imp 21811 89
imp 21812 89
all 21813
imp 21814 89
imp 21815 89
all 21816
imp 21817 89
imp 2528 21818
imp 16275 3437
all 21820
all 21821
s 18220
+ 21823 1
= 21824 16284
imp 21825 89
all 21826
imp 21827 89
+ 16289 18220
= 17 21829
imp 21830 89
all 21831
imp 21832 89
imp 21833 89
imp 21828 21834
imp 21835 89
imp 21836 89
imp 21822 21837
imp 21838 89
imp 21839 89
imp 485 21840
imp 21841 89
imp 21842 89
all 21843
imp 21844 89
imp 21845 89
all 21846
imp 21847 89
imp 21389 21848
all 21849
= 3102 2876
imp 21851 89
all 21852
imp 21853 89
+ 2881 490
= 17 21855
imp 21856 89
all 21857
imp 21858 89
imp 21859 89
imp 21854 21860
imp 21861 89
imp 21862 89
imp 11057 21863
imp 21864 89
imp 21865 89
imp 485 21866
imp 21867 89
imp 21868 89
all 21869
imp 21870 89
imp 21871 89
all 21872
imp 21873 89
imp 13320 2744
all 21875
all 21876
imp 21877 16327
imp 21878 89
imp 21879 89
imp 485 21880
imp 21881 89
imp 21882 89
all 21883
imp 21884 89
imp 21885 89
all 21886
imp 21887 89
imp 8197 21888
all 21889
all 21890
imp 11130 21891
imp 1623 3508
all 21893
all 21894
imp 21895 1647
imp 21896 89
imp 21897 89
imp 485 21898
imp 21899 89
imp 21900 89
all 21901
imp 21902 89
imp 21903 89
all 21904
imp 21905 89
imp 8213 21906
all 21907
all 21908
imp 21389 21909
all 21910
spec 1664 490 5455
spec 21911 262 21912
spec 21892 127 21913
mp 21874 21914 5455
spec 21850 5 21915
spec 21819 1 21916
mp 21052 21917 5455
subst 21779 941 142 5455 21918
mp 21696 21755 21919
mp 21672 21920 5455
= 788 788
= 1202 299
imp 21923 89
spec 21924 1 5455
mp 21922 21925 14276
intro 21926
subst 1555 788 17 21921 21927
mp 2069 5455 21928
intro 21929
gen 21930
mp 21054 21648 21931
intro 21932
dne 21933
mp 792 5455 21934
intro 21935
gen 21936
mp 146 5455 21937
intro 21938
dne 21939
intro 21940
intro 21941
intro 21942
gen 21943
gen 21944
gen 21945
gen 21946
gen 21947
mp 1697 21647 21948
intro 21949
imp 574 1175
all 21951
all 21952
imp 21953 611
imp 21954 89
imp 21955 89
imp 485 21956
imp 21957 89
imp 21958 89
all 21959
imp 21960 89
imp 21961 89
all 21962
imp 21963 89
+ 627 570
= 184 21965
imp 21966 89
all 21967
imp 21968 89
imp 21969 1175
all 21970
all 21971
+ 490 260
s 21973
* 21974 5
s 21975
= 1629 21976
imp 21977 89
all 21978
imp 21979 89
* 1 21976
+ 21981 1627
= 17 21982
imp 21983 89
all 21984
imp 21985 89
imp 21986 89
imp 21980 21987
imp 21988 89
imp 21989 89
imp 21972 21990
imp 21991 89
imp 21992 89
imp 485 21993
imp 21994 89
imp 21995 89
all 21996
imp 21997 89
imp 21998 89
all 21999
imp 22000 89
imp 21964 22001
all 22002
imp 1660 22003
all 22004
imp 489 643
all 22006
all 22007
imp 22008 526
imp 22009 89
imp 22010 89
imp 485 22011
imp 22012 89
imp 22013 89
all 22014
imp 22015 89
imp 22016 89
all 22017
imp 22018 89
+ 575 0
= 184 22020
imp 22021 89
all 22022
imp 22023 89
imp 22024 643
all 22025
all 22026
+ 262 0
s 22028
* 22029 5
s 22030
= 16215 22031
imp 22032 89
all 22033
imp 22034 89
* 1 22031
+ 22036 289
= 17 22037
imp 22038 89
all 22039
imp 22040 89
imp 22041 89
imp 22035 22042
imp 22043 89
imp 22044 89
imp 22027 22045
imp 22046 89
imp 22047 89
imp 485 22048
imp 22049 89
imp 22050 89
all 22051
imp 22052 89
imp 22053 89
all 22054
imp 22055 89
imp 22019 22056
all 22057
ind 1660
+ 627 0
= 184 22060
imp 22061 89
all 22062
imp 22063 89
imp 22064 1175
all 22065
all 22066
+ 490 0
s 22068
* 22069 5
s 22070
= 284 22071
imp 22072 89
all 22073
imp 22074 89
* 1 22071
+ 22076 127
= 17 22077
imp 22078 89
all 22079
imp 22080 89
imp 22081 89
imp 22075 22082
imp 22083 89
imp 22084 89
imp 22067 22085
imp 22086 89
imp 22087 89
imp 485 22088
imp 22089 89
imp 22090 89
all 22091
imp 22092 89
imp 22093 89
all 22094
imp 22095 89
= 1 69
imp 489 1175
all 22098
all 22099
imp 22100 526
imp 22101 89
imp 22102 89
imp 485 22103
imp 22104 89
imp 22105 89
all 22106
imp 22107 89
imp 22108 89
all 22109
imp 22110 89
imp 22111 538
spec 540 127 5455
spec 22112 1 22113
mp 22019 22114 5455
subst 3183 1 51 22115 6675
spec 53 5 5455
subst 17472 51 1 22116 22117
refl 59
law 22119
subst 22097 59 5 22118 22120
imp 973 1175
all 22122
all 22123
= 3987 11184
imp 22125 89
all 22126
imp 22127 89
+ 11189 262
= 17 22129
imp 22130 89
all 22131
imp 22132 89
imp 22133 89
imp 22128 22134
imp 22135 89
imp 22136 89
imp 22124 22137
imp 22138 89
imp 22139 89
imp 485 22140
imp 22141 89
imp 22142 89
all 22143
imp 22144 89
imp 22145 89
all 22146
imp 22147 89
+ 17 0
= 1 17909
add0 17
law 22151
refl 22149
law 22153
subst 22150 22149 17 22152 22154
subst 22148 17 22149 22155 5455
subst 22096 5 59 22121 22156
intro 22157
gen 22158
mp 22058 22059 22159
= 5 12344
imp 22161 89
imp 1721 22162
imp 22163 89
imp 22164 89
all 22165
= 184 1516
imp 22167 89
all 22168
imp 22169 89
imp 22170 1442
all 22171
all 22172
s 263
* 22174 5
s 22175
= 284 22176
imp 22177 89
all 22178
imp 22179 89
* 1 22176
+ 22181 127
= 17 22182
imp 22183 89
all 22184
imp 22185 89
imp 22186 89
imp 22180 22187
imp 22188 89
imp 22189 89
imp 22173 22190
imp 22191 89
imp 22192 89
imp 485 22193
imp 22194 89
imp 22195 89
all 22196
imp 22197 89
imp 22198 89
all 22199
imp 22200 89
= 5 13524
imp 22202 89
imp 10933 22203
imp 22204 89
imp 22205 89
all 22206
imp 22207 89
imp 22201 22208
imp 574 1815
all 22210
all 22211
imp 22212 611
imp 22213 89
imp 22214 89
imp 485 22215
imp 22216 89
imp 22217 89
all 22218
imp 22219 89
imp 22220 89
all 22221
imp 22222 89
= 5 18801
imp 22224 89
imp 2528 22225
imp 22226 89
imp 22227 89
all 22228
imp 22229 89
imp 22223 22230
all 22231
spec 684 142 5455
spec 22232 5 22233
spec 22209 1 22234
mp 21964 22235 5455
+ 1089 1516
= 184 22237
imp 22238 89
all 22239
imp 22240 89
imp 22241 1442
all 22242
all 22243
s 7202
+ 22245 1
+ 575 263
s 22247
* 22248 5
s 22249
= 22246 22250
imp 22251 89
all 22252
imp 22253 89
* 1 22250
+ 22255 7202
= 17 22256
imp 22257 89
all 22258
imp 22259 89
imp 22260 89
imp 22254 22261
imp 22262 89
imp 22263 89
imp 22244 22264
imp 22265 89
imp 22266 89
imp 485 22267
imp 22268 89
imp 22269 89
all 22270
imp 22271 89
imp 22272 89
all 22273
imp 22274 89
+ 1426 2874
= 184 22276
imp 22277 89
all 22278
imp 22279 89
imp 22280 1815
all 22281
all 22282
s 21965
* 22284 5
s 22285
= 284 22286
imp 22287 89
all 22288
imp 22289 89
* 1 22286
+ 22291 127
= 17 22292
imp 22293 89
all 22294
imp 22295 89
imp 22296 89
imp 22290 22297
imp 22298 89
imp 22299 89
imp 22283 22300
imp 22301 89
imp 22302 89
imp 485 22303
imp 22304 89
imp 22305 89
all 22306
imp 22307 89
imp 22308 89
all 22309
imp 22310 89
* 788 262
* 299 490
= 22313 1
* 127 12344
* 142 491
= 22316 1202
subst 1232 5 12344 5455 11027
refl 22315
law 22319
subst 22317 12344 5 22318 22320
* 1 1124
= 1 22316
= 22316 1
* 674 262
spec 16436 262 16437
= 22313 13524
refl 22312
law 22328
subst 22327 788 674 16442 22329
= 1 22313
spec 13507 262 16452
subst 22331 22312 22315 22332 22329
subst 22324 22312 22325 22330 22333
subst 22324 22325 22322 22326 22334
subst 22323 22315 22322 22335 22320
subst 22314 22325 22322 22326 22330
subst 22314 22322 22315 22336 22337
subst 22314 22315 163 22321 22338
imp 973 1815
all 22340
all 22341
* 21697 1089
s 22343
+ 22344 1
= 22345 11184
imp 22346 89
all 22347
imp 22348 89
+ 11189 22343
= 17 22350
imp 22351 89
all 22352
imp 22353 89
imp 22354 89
imp 22349 22355
imp 22356 89
imp 22357 89
imp 22342 22358
imp 22359 89
imp 22360 89
imp 485 22361
imp 22362 89
imp 22363 89
all 22364
imp 22365 89
imp 22366 89
all 22367
imp 22368 89
s 148
+ 142 183
+ 262 127
s 22372
= 22373 1
+ 51 19453
+ 262 283
= 1 22376
= 22376 1
+ 51 17
+ 142 22379
+ 51 127
+ 262 22381
= 22382 1
+ 51 148
+ 51 22372
= 22385 246
spec 18908 17 18909
refl 22384
law 22388
subst 22386 148 19453 22387 22389
+ 262 246
+ 51 1419
= 22391 22392
spec 19148 51 19149
spec 22393 17 22394
subst 22383 22384 22375 22390 22395
= 22376 1419
= 283 1
+ 17 51
spec 19191 51 19192
+ 127 51
= 1 22401
= 22401 1
s 22149
s 17909
= 22405 208
refl 22404
law 22407
subst 22406 22149 17 22152 22408
addS 17 0
law 22410
subst 22403 22404 183 22409 22411
refl 22399
law 22413
subst 22402 22399 183 22412 22414
subst 22398 22399 22379 22400 22415
refl 22371
law 22417
subst 22397 183 22379 22416 22418
subst 22378 22380 22375 22396 22419
subst 22377 22371 22375 22420 22418
+ 19453 51
+ 127 262
+ 22423 51
= 22424 1
+ 51 142
+ 17 22426
+ 127 246
+ 51 128
= 22428 22429
+ 142 8
+ 5 143
= 22431 22432
all 22433
spec 34 17 5455
spec 22434 51 22435
spec 22430 142 22436
+ 142 51
+ 17 22438
+ 262 51
+ 127 22440
= 22441 128
spec 18908 51 18909
refl 22439
law 22444
subst 22442 22438 22426 22443 22445
+ 22423 1
+ 127 1419
= 22447 22448
= 19670 22431
all 22450
spec 23 17 5455
spec 22451 142 22452
spec 22449 51 22453
subst 22425 22439 22427 22446 22454
subst 22425 22427 22375 22437 22455
s 19453
= 1 22424
+ 19453 0
s 22459
+ 22423 0
s 22461
= 22462 208
add0 19453
law 22464
refl 22460
law 22466
subst 22463 22459 19453 22465 22467
addS 19453 0
law 22469
subst 22425 22460 22457 22468 22470
refl 22422
law 22472
subst 22458 22422 22457 22471 22473
= 22373 208
refl 22370
law 22476
subst 22475 148 19453 22387 22477
subst 22374 22457 22422 22474 22478
subst 22374 22422 22375 22456 22479
subst 22374 22375 22371 22421 22480
+ 1089 575
= 184 22482
imp 22483 89
all 22484
imp 22485 89
imp 22486 1442
all 22487
all 22488
+ 575 262
s 22490
* 22491 5
s 22492
= 16280 22493
imp 22494 89
all 22495
imp 22496 89
* 1 22493
+ 22498 12320
= 17 22499
imp 22500 89
all 22501
imp 22502 89
imp 22503 89
imp 22497 22504
imp 22505 89
imp 22506 89
imp 22489 22507
imp 22508 89
imp 22509 89
imp 485 22510
imp 22511 89
imp 22512 89
all 22513
imp 22514 89
imp 22515 89
all 22516
imp 22517 89
+ 1426 627
= 184 22519
imp 22520 89
all 22521
imp 22522 89
imp 22523 1815
all 22524
all 22525
s 1619
* 22527 5
s 22528
= 284 22529
imp 22530 89
all 22531
imp 22532 89
* 1 22529
+ 22534 127
= 17 22535
imp 22536 89
all 22537
imp 22538 89
imp 22539 89
imp 22533 22540
imp 22541 89
imp 22542 89
imp 22526 22543
imp 22544 89
imp 22545 89
imp 485 22546
imp 22547 89
imp 22548 89
all 22549
imp 22550 89
imp 22551 89
all 22552
imp 22553 89
s 22519
= 184 22555
imp 22556 89
all 22557
imp 22558 89
imp 22559 1815
all 22560
all 22561
s 19270
+ 22563 1
s 22527
* 22565 5
s 22566
= 22564 22567
imp 22568 89
all 22569
imp 22570 89
* 1 22567
+ 22572 19270
= 17 22573
imp 22574 89
all 22575
imp 22576 89
imp 22577 89
imp 22571 22578
imp 22579 89
imp 22580 89
imp 22562 22581
imp 22582 89
imp 22583 89
imp 485 22584
imp 22585 89
imp 22586 89
all 22587
imp 22588 89
imp 22589 89
all 22590
imp 22591 89
imp 22554 22592
imp 574 2315
all 22594
all 22595
= 21350 597
imp 22597 89
all 22598
imp 22599 89
+ 602 21348
= 17 22601
imp 22602 89
all 22603
imp 22604 89
imp 22605 89
imp 22600 22606
imp 22607 89
imp 22608 89
imp 22596 22609
imp 22610 89
imp 22611 89
imp 485 22612
imp 22613 89
imp 22614 89
all 22615
imp 22616 89
imp 22617 89
all 22618
imp 22619 89
imp 10989 22620
all 22621
spec 1153 262 5455
spec 22622 148 22623
spec 22593 788 22624
= 21789 22529
imp 22626 89
all 22627
imp 22628 89
+ 22534 18771
= 17 22630
imp 22631 89
all 22632
imp 22633 89
imp 22634 89
imp 22629 22635
imp 22636 89
imp 22637 89
imp 22526 22638
imp 22639 89
imp 22640 89
imp 485 22641
imp 22642 89
imp 22643 89
all 22644
imp 22645 89
imp 22646 89
all 22647
imp 22648 89
imp 10933 22649
spec 22650 1 5455
mp 1721 22651 5455
mp 22518 22625 22652
subst 22369 22370 22371 22481 22653
subst 22311 22312 163 22339 22654
intro 22655
mp 22161 5455 5455
intro 22657
intro 22658
mp 22163 5455 22659
intro 22660
dne 22661
mp 22161 22656 22662
intro 22663
mp 1721 5455 5455
intro 22665
intro 22666
mp 22163 5455 22667
intro 22668
dne 22669
mp 1721 22664 22670
intro 22671
mp 22164 22672 5455
mp 22275 5455 22673
intro 22674
gen 22675
mp 22166 22236 22676
intro 22677
dne 22678
intro 22679
gen 22680
intro 22681
gen 22682
mp 22005 22160 22683
intro 22684
gen 22685
gen 22686
gen 22687
mp 1665 21950 22688
intro 22689
= 13506 17
spec 19646 59 5455
* 262 69
= 22693 1
* 12296 5
= 22695 1
= 22695 64
refl 13505
law 22698
subst 22697 299 127 5455 22699
subst 22696 788 17 5455 22700
= 1 22695
spec 13638 1 13639
subst 22702 13505 13506 22703 22699
subst 22694 13505 17 22701 22704
mp 22691 22692 22705
intro 22706
mp 19648 5455 22707
intro 22708
gen 22709
mp 791 5455 22710
intro 22711
dne 22712
mp 19614 5455 22713
intro 22714
gen 22715
mp 791 5455 22716
intro 22717
dne 22718
intro 22719
intro 22720
gen 22721
gen 22722
gen 22723
mp 1604 22690 22724
intro 22725
imp 1355 2183
imp 14563 22727
imp 11857 2561
imp 14587 22729
all 22730
imp 730 2285
imp 14613 22732
all 22733
all 22734
spec 1497 142 5455
spec 22735 127 22736
spec 22731 17 22737
spec 22728 5 22738
mp 1576 22739 5455
mp 1412 22740 5455
= 69 262
= 343 490
imp 22743 89
imp 328 22744
imp 22745 89
imp 22746 89
all 22747
imp 22748 89
imp 324 22749
imp 22750 89
imp 342 22751
imp 22752 89
= 6946 575
imp 22754 89
imp 298 22755
imp 22756 89
imp 22757 89
all 22758
imp 22759 89
imp 849 22760
imp 22761 89
imp 1425 22762
imp 22763 89
imp 14686 306
imp 22764 22765
= 17958 627
imp 22767 89
imp 2909 22768
imp 22769 89
imp 22770 89
all 22771
imp 22772 89
imp 2905 22773
imp 22774 89
imp 1859 22775
imp 22776 89
imp 1320 206
= 18167 627
imp 22779 89
imp 2909 22780
imp 22781 89
imp 22782 89
all 22783
imp 22784 89
imp 2905 22785
imp 22786 89
imp 22778 22787
imp 22788 89
imp 22789 119
imp 22777 22790
all 22791
= 330 1089
imp 22793 89
imp 328 22794
imp 22795 89
imp 22796 89
all 22797
imp 22798 89
imp 324 22799
imp 22800 89
imp 320 22801
imp 22802 89
= 343 1089
imp 22804 89
imp 328 22805
imp 22806 89
imp 22807 89
all 22808
imp 22809 89
imp 324 22810
imp 22811 89
imp 342 22812
imp 22813 89
imp 22814 119
imp 22803 22815
all 22816
all 22817
spec 359 262 5455
spec 22818 17 22819
spec 22792 5 22820
spec 22766 1 22821
mp 14652 22822 5455
+ 70 0
= 22824 262
imp 22825 89
imp 324 22826
imp 22827 89
= 162 575
imp 22829 89
imp 298 22830
imp 22831 89
imp 22832 89
all 22833
imp 22834 89
imp 849 22835
imp 22836 89
imp 1245 22837
imp 22838 89
imp 22746 22839
imp 14679 22777
all 22841
imp 11457 22803
all 22843
all 22844
spec 373 262 5455
spec 22845 17 22846
spec 22842 1 22847
spec 22840 0 22848
imp 1543 250
imp 14675 22850
imp 15224 3852
imp 22852 89
imp 22853 89
all 22854
imp 22855 89
imp 22856 14699
imp 22857 89
imp 22858 89
imp 14591 22859
imp 22860 89
imp 22861 89
imp 15213 22862
imp 22863 89
imp 22864 89
all 22865
imp 22866 89
imp 2292 22867
imp 10915 319
imp 22869 89
imp 22868 22870
imp 22871 89
imp 21052 250
imp 22872 22873
all 22874
imp 1355 3725
imp 22876 89
imp 22877 89
all 22878
imp 22879 89
imp 3731 1207
imp 1200 22881
imp 22882 89
imp 22880 22883
imp 22884 89
imp 22885 89
imp 15011 22886
imp 22887 89
imp 22888 89
imp 1319 22889
imp 22890 89
imp 22891 89
all 22892
imp 22893 89
imp 1318 22894
imp 22895 1381
imp 22896 89
imp 22897 731
all 22898
all 22899
spec 1387 262 5455
spec 22900 142 22901
spec 22875 127 22902
spec 22851 17 22903
mp 14563 22904 5455
mp 11547 22905 5455
mp 324 5455 22906
+ 163 0
= 22908 1
+ 1457 0
add0 1457
law 22911
= 22908 8072
refl 22824
law 22914
subst 22913 70 1457 17007 22915
subst 22909 22910 1457 22912 22916
subst 22909 1457 70 17008 22917
subst 22909 70 262 5455 22918
mp 22825 22907 22919
intro 22920
mp 22828 22849 22921
mp 22753 22823 22922
subst 1232 5 1 22923 11027
subst 14687 1 5 22924 5455
mp 22742 5455 22925
intro 22926
gen 22927
mp 18435 22741 22928
intro 22929
dne 22930
intro 22931
intro 22932
intro 22933
gen 22934
gen 22935
gen 22936
gen 22937
gen 22938
mp 1595 22726 22939
intro 22940
imp 489 591
all 22942
all 22943
imp 22944 526
imp 22945 89
imp 22946 89
imp 485 22947
imp 22948 89
imp 22949 89
all 22950
imp 22951 89
imp 22952 89
all 22953
imp 22954 89
imp 22019 538
spec 540 17 5455
spec 22956 1 22957
imp 973 643
all 22959
all 22960
= 261 11184
imp 22962 89
all 22963
imp 22964 89
+ 11189 142
= 17 22966
imp 22967 89
all 22968
imp 22969 89
imp 22970 89
imp 22965 22971
imp 22972 89
imp 22973 89
imp 22961 22974
imp 22975 89
imp 22976 89
imp 485 22977
imp 22978 89
imp 22979 89
all 22980
imp 22981 89
imp 22982 89
all 22983
imp 22984 89
mp 1380 5455 5455
intro 22986
intro 22987
mp 1382 5455 22988
intro 22989
dne 22990
mp 1379 22991 5455
subst 22985 5 0 22992 5455
mp 22955 22958 22993
subst 3183 1 51 22994 6675
spec 97 127 5455
subst 857 51 1 22995 22996
mp 959 5455 22997
intro 22998
mp 1378 5455 5455
intro 23000
intro 23001
mp 1382 5455 23002
intro 23003
dne 23004
mp 1318 23005 5455
spec 18434 1 5455
imp 1543 2331
imp 23008 89
imp 23009 89
all 23010
imp 23011 89
imp 1551 1474
imp 1468 23013
imp 23014 89
imp 23012 23015
imp 23016 89
imp 23017 89
imp 1508 23018
imp 23019 89
imp 23020 89
imp 1506 23021
imp 23022 89
imp 1355 1356
imp 23023 23024
imp 14539 15425
imp 23026 89
imp 23027 89
all 23028
imp 23029 89
imp 19552 89
imp 10956 23031
imp 1840 23032
imp 23033 89
imp 23030 23034
imp 23035 89
imp 23036 89
imp 14528 23037
imp 23038 89
imp 23039 89
imp 14527 23040
imp 23041 89
imp 1543 1544
imp 23042 23043
all 23044
= 1457 627
imp 23046 89
imp 2368 23047
imp 23048 89
imp 23049 89
all 23050
imp 23051 89
imp 3530 2342
imp 2281 23053
imp 23054 89
imp 23052 23055
imp 23056 89
imp 23057 89
imp 10993 23058
imp 23059 89
imp 23060 89
imp 2354 23061
imp 23062 89
imp 1873 10949
imp 23063 23064
all 23065
all 23066
imp 15224 1459
imp 23068 89
imp 23069 89
all 23070
imp 23071 89
imp 1257 15435
imp 3222 23073
imp 23074 89
imp 23072 23075
imp 23076 89
imp 23077 89
imp 1425 23078
imp 23079 89
imp 23080 89
imp 15213 23081
imp 23082 89
imp 2528 1190
imp 23083 23084
all 23085
all 23086
all 23087
spec 1491 127 5455
spec 23088 142 23089
spec 23067 17 23090
spec 23045 1 23091
spec 23025 5 23092
mp 1374 23093 5455
mp 1412 23094 5455
mp 956 23007 23095
intro 23096
mp 18436 5455 23097
intro 23098
gen 23099
mp 1376 23006 23100
intro 23101
dne 23102
mp 959 5455 23103
intro 23104
mp 1379 22999 23105
intro 23106
dne 23107
intro 23108
intro 23109
gen 23110
gen 23111
gen 23112
gen 23113
mp 1498 22941 23114
intro 23115
imp 1445 1678
imp 23117 89
imp 23118 89
imp 485 23119
imp 23120 89
imp 23121 89
all 23122
imp 23123 89
imp 23124 89
all 23125
imp 23126 89
imp 1818 4269
imp 23128 89
imp 23129 89
imp 485 23130
imp 23131 89
imp 23132 89
all 23133
imp 23134 89
imp 23135 89
all 23136
imp 23137 89
imp 1829 119
imp 23138 23139
imp 3298 11408
imp 23141 89
imp 23142 89
imp 485 23143
imp 23144 89
imp 23145 89
all 23146
imp 23147 89
imp 23148 89
all 23149
imp 23150 89
imp 20218 119
imp 23151 23152
all 23153
imp 11624 119
imp 3634 23155
all 23156
all 23157
spec 1417 262 5455
spec 23158 127 23159
spec 23154 1 23160
spec 23140 5 23161
mp 1456 23162 5455
mp 23127 23163 5455
subst 1830 1 5 23164 5455
intro 23165
mp 1458 5455 5455
intro 23167
intro 23168
mp 1460 5455 23169
intro 23170
dne 23171
mp 1458 23166 23172
intro 23173
mp 1456 5455 5455
intro 23175
intro 23176
mp 1460 5455 23177
intro 23178
dne 23179
mp 1456 23174 23180
intro 23181
mp 1461 23182 5455
mp 21065 5455 23183
intro 23184
gen 23185
mp 1463 5455 23186
intro 23187
dne 23188
intro 23189
mp 1476 5455 5455
intro 23191
intro 23192
mp 1478 5455 23193
intro 23194
dne 23195
mp 1476 23190 23196
intro 23197
mp 1464 5455 5455
intro 23199
intro 23200
mp 1478 5455 23201
intro 23202
dne 23203
mp 1464 23198 23204
intro 23205
mp 1479 5455 5455
intro 23207
intro 23208
mp 1481 5455 23209
intro 23210
dne 23211
mp 1479 23206 23212
intro 23213
mp 1425 5455 5455
intro 23215
intro 23216
mp 1481 5455 23217
intro 23218
dne 23219
mp 1425 23214 23220
intro 23221
mp 1482 5455 5455
intro 23223
intro 23224
mp 1484 5455 23225
intro 23226
dne 23227
mp 1482 23222 23228
intro 23229
mp 1424 5455 5455
intro 23231
intro 23232
mp 1484 5455 23233
intro 23234
dne 23235
mp 1424 23230 23236
intro 23237
mp 1485 23238 5455
intro 23239
intro 23240
gen 23241
gen 23242
gen 23243
gen 23244
gen 23245
mp 1492 23116 23246
intro 23247
imp 22170 643
all 23249
all 23250
= 261 22176
imp 23252 89
all 23253
imp 23254 89
+ 22181 142
= 17 23256
imp 23257 89
all 23258
imp 23259 89
imp 23260 89
imp 23255 23261
imp 23262 89
imp 23263 89
imp 23251 23264
imp 23265 89
imp 23266 89
imp 485 23267
imp 23268 89
imp 23269 89
all 23270
imp 23271 89
imp 23272 89
all 23273
imp 23274 89
imp 23251 22190
imp 23276 89
imp 23277 89
imp 485 23278
imp 23279 89
imp 23280 89
all 23281
imp 23282 89
imp 23283 89
all 23284
imp 23285 89
imp 23286 119
imp 23275 23287
all 23288
all 23289
imp 1416 23290
all 23291
= 261 472
imp 23293 89
all 23294
imp 23295 89
+ 477 142
= 17 23297
imp 23298 89
all 23299
imp 23300 89
imp 23301 89
imp 23296 23302
imp 23303 89
imp 23304 89
imp 22944 23305
imp 23306 89
imp 23307 89
imp 485 23308
imp 23309 89
imp 23310 89
all 23311
imp 23312 89
imp 23313 89
all 23314
imp 23315 89
imp 22955 119
imp 23316 23317
all 23318
all 23319
ind 1416
mp 22955 22958 5455
subst 3183 1 51 23322 6675
spec 22956 5 22957
mp 23316 23324 5455
subst 306 51 1 23323 23325
intro 23326
intro 23327
gen 23328
gen 23329
mp 23320 23321 23330
= 17 8229
imp 23332 89
imp 1355 23333
imp 23334 89
imp 23335 89
all 23336
imp 21137 1175
all 23338
all 23339
= 284 21145
imp 23341 89
all 23342
imp 23343 89
+ 21150 127
= 17 23345
imp 23346 89
all 23347
imp 23348 89
imp 23349 89
imp 23344 23350
imp 23351 89
imp 23352 89
imp 23340 23353
imp 23354 89
imp 23355 89
imp 485 23356
imp 23357 89
imp 23358 89
all 23359
imp 23360 89
imp 23361 89
all 23362
imp 23363 89
imp 1543 22162
imp 23365 89
imp 23366 89
all 23367
imp 23368 89
imp 23364 23369
imp 574 1442
all 23371
all 23372
imp 23373 611
imp 23374 89
imp 23375 89
imp 485 23376
imp 23377 89
imp 23378 89
all 23379
imp 23380 89
imp 23381 89
all 23382
imp 23383 89
imp 1873 22203
imp 23385 89
imp 23386 89
all 23387
imp 23388 89
imp 23384 23389
all 23390
spec 684 127 5455
spec 23391 17 23392
spec 23370 5 23393
mp 23275 23394 5455
= 17 12344
imp 23396 89
imp 1543 23397
imp 23398 89
imp 23399 89
all 23400
= 261 21145
imp 23402 89
all 23403
imp 23404 89
+ 21150 142
= 17 23406
imp 23407 89
all 23408
imp 23409 89
imp 23410 89
imp 23405 23411
imp 23412 89
imp 23413 89
imp 23340 23414
imp 23415 89
imp 23416 89
imp 485 23417
imp 23418 89
imp 23419 89
all 23420
imp 23421 89
imp 23422 89
all 23423
imp 23424 89
imp 21182 1442
all 23426
all 23427
= 284 21191
imp 23429 89
all 23430
imp 23431 89
+ 21196 127
= 17 23433
imp 23434 89
all 23435
imp 23436 89
imp 23437 89
imp 23432 23438
imp 23439 89
imp 23440 89
imp 23428 23441
imp 23442 89
imp 23443 89
imp 485 23444
imp 23445 89
imp 23446 89
all 23447
imp 23448 89
imp 23449 89
all 23450
imp 23451 89
imp 14539 22203
imp 23453 89
imp 23454 89
all 23455
imp 23456 89
imp 23452 23457
spec 22232 127 22233
spec 23458 5 23459
mp 23425 23460 5455
= 127 17
= 13532 1
mp 23396 5455 5455
intro 23464
intro 23465
mp 23398 5455 23466
intro 23467
dne 23468
subst 1312 17 12344 23469 11312
= 13532 13524
imp 14539 306
imp 11092 23472
imp 11095 21738
imp 23474 89
imp 23475 89
imp 485 23476
imp 23477 89
imp 23478 89
all 23479
imp 23480 89
imp 23481 89
all 23482
imp 23483 89
imp 11130 119
imp 23484 23485
all 23486
spec 23487 5 5455
spec 23473 1 23488
= 127 739
imp 23490 89
imp 11579 23491
mp 11579 5455 5455
intro 23493
intro 23494
mp 23492 5455 23495
intro 23496
dne 23497
mp 11579 23489 23498
mp 1543 5455 5455
intro 23500
intro 23501
mp 23398 5455 23502
intro 23503
dne 23504
mp 1543 23499 23505
refl 739
law 23507
subst 23471 5 1 23506 23508
subst 23463 12344 17 23470 23509
mp 23490 5455 5455
intro 23511
intro 23512
mp 23492 5455 23513
intro 23514
dne 23515
subst 4023 739 17 23510 23516
mp 23462 5455 23517
intro 23518
gen 23519
mp 23401 23461 23520
intro 23521
dne 23522
mp 37 5455 23523
intro 23524
gen 23525
mp 23337 23395 23526
intro 23527
dne 23528
intro 23529
intro 23530
gen 23531
gen 23532
intro 23533
gen 23534
mp 23292 23331 23535
gen 23536
mp 1418 23248 23537
intro 23538
spec 545 0 5455
subst 250 51 1 22995 23540
mp 250 5455 23541
intro 23542
mp 1256 5455 5455
intro 23544
intro 23545
mp 1317 5455 23546
intro 23547
dne 23548
mp 1256 11925 23549
mp 324 11923 23550
spec 11922 5 23551
spec 11920 1 23552
mp 730 23553 5455
mp 250 5455 23554
intro 23555
mp 1379 23543 23556
intro 23557
dne 23558
intro 23559
intro 23560
gen 23561
gen 23562
gen 23563
gen 23564
mp 1388 23539 23565
intro 23566
imp 17883 89
imp 304 89
all 23569
imp 23570 89
imp 849 23571
imp 23572 89
imp 11381 23573
imp 23574 89
imp 23575 89
all 23576
imp 23577 89
spec 23576 5 5455
imp 334 18064
imp 304 17969
all 23581
imp 18074 17995
all 23583
all 23584
spec 373 127 5455
spec 23585 17 23586
spec 23582 5 23587
spec 23580 1 23588
mp 369 23589 5455
mp 341 23579 23590
intro 23591
mp 23578 5455 23592
intro 23593
gen 23594
mp 1294 5455 23595
intro 23596
dne 23597
mp 23568 5455 23598
intro 23599
gen 23600
mp 1297 20060 23601
intro 23602
dne 23603
mp 1309 5455 23604
intro 23605
imp 206 1762
* 5 0
+ 23608 1
= 23609 17
imp 23610 89
imp 256 23611
imp 23612 89
imp 23613 89
all 23614
imp 23615 89
imp 250 23616
imp 23617 89
imp 23607 23618
imp 23619 89
spec 1307 0 5455
intro 12105
mp 23607 5455 23622
mp 23617 23623 20116
intro 23624
mp 23620 23621 23625
intro 23626
mp 1309 5455 23627
intro 23628
mp 207 23606 23629
intro 23630
dne 23631
gen 23632
gen 23633
mp 1311 23567 23634
intro 23635
spec 251 1 5455
mp 250 23637 5455
imp 350 89
all 23639
imp 23640 89
imp 1583 89
all 23642
imp 23643 89
subst 1232 5 208 5455 11027
= 7 183
imp 23646 89
all 23647
imp 23648 89
* 183 1
+ 23650 5
= 23651 142
imp 23652 89
all 23653
imp 23654 89
imp 23655 89
imp 23649 23656
imp 23657 89
imp 23658 89
all 23659
spec 557 1 5455
spec 556 17 23661
+ 11183 1
= 23663 262
imp 23664 89
imp 17533 23665
imp 23666 89
imp 23667 89
all 23668
imp 23669 89
imp 23670 89
all 23671
imp 23672 89
= 7 263
imp 23674 89
all 23675
imp 23676 89
+ 268 1
= 23678 490
imp 23679 89
imp 23677 23680
imp 23681 89
imp 23682 89
all 23683
imp 23684 89
imp 23685 89
all 23686
imp 23687 89
spec 23686 1 5455
imp 378 23653
imp 23690 89
spec 23668 5 5455
mp 378 5455 5455
mp 23652 23693 5455
intro 23694
mp 23691 23692 23695
intro 23696
mp 23670 23689 23697
intro 23698
mp 23688 5455 23699
intro 23700
gen 23701
mp 23654 5455 23702
intro 23703
dne 23704
intro 23705
mp 23655 5455 5455
intro 23707
intro 23708
mp 23657 5455 23709
intro 23710
dne 23711
mp 23655 23706 23712
intro 23713
mp 23649 5455 5455
intro 23715
intro 23716
mp 23657 5455 23717
intro 23718
dne 23719
mp 23649 23714 23720
intro 23721
mp 23658 23722 5455
mp 23673 5455 23723
intro 23724
gen 23725
mp 23660 23662 23726
intro 23727
dne 23728
subst 23644 208 5 23645 23729
mp 23641 5455 23730
intro 23731
gen 23732
mp 211 23638 23733
intro 23734
dne 23735
intro 23736
gen 23737
gen 23738
mp 1301 23636 23739
intro 23740
imp 622 89
all 23742
imp 23743 89
imp 1290 23744
all 23745
imp 537 89
all 23747
imp 23748 89
ind 1290
spec 23747 51 5455
mp 769 23751 6750
intro 23752
mp 23749 23750 23753
imp 23286 89
all 23755
imp 23756 89
spec 23755 1457 5455
s 13480
+ 23759 1
= 23760 22176
imp 23761 89
all 23762
imp 23763 89
+ 22181 13480
= 17 23765
imp 23766 89
all 23767
imp 23768 89
imp 23769 89
imp 23764 23770
imp 23771 89
imp 23772 89
imp 23251 23773
imp 23774 89
imp 23775 89
imp 485 23776
imp 23777 89
imp 23778 89
all 23779
imp 23780 89
imp 23781 89
all 23782
imp 23783 89
imp 673 23784
s 18845
+ 23786 1
= 23787 597
imp 23788 89
all 23789
imp 23790 89
+ 602 18845
= 17 23792
imp 23793 89
all 23794
imp 23795 89
imp 23796 89
imp 23791 23797
imp 23798 89
imp 23799 89
imp 21953 23800
imp 23801 89
imp 23802 89
imp 485 23803
imp 23804 89
imp 23805 89
all 23806
imp 23807 89
imp 23808 89
all 23809
imp 23810 89
imp 1618 23811
all 23812
spec 1153 17 5455
spec 23813 5 23814
spec 23785 1 23815
mp 730 23816 5455
mp 1150 23758 23817
intro 23818
mp 23757 5455 23819
intro 23820
gen 23821
mp 1289 5455 23822
intro 23823
dne 23824
intro 23825
gen 23826
mp 23746 23754 23827
gen 23828
mp 1292 23741 23829
intro 23830
imp 3189 89
= 25 51
imp 23833 89
all 23834
imp 23835 89
imp 23836 1762
imp 318 1762
imp 22955 1191
imp 23839 89
imp 23840 89
all 23841
imp 23842 89
imp 1599 89
imp 1201 23844
imp 1230 23845
imp 23846 89
imp 23843 23847
imp 23848 89
imp 23849 89
imp 23838 23850
imp 23851 89
imp 23852 89
imp 23837 23853
imp 23854 89
imp 23855 89
all 23856
imp 23857 89
imp 3189 23858
imp 23832 1762
imp 23860 89
imp 23859 23861
imp 23862 89
spec 1283 0 5455
mp 3189 5455 5455
intro 23865
dne 23866
intro 23867
mp 23859 5455 23868
mp 23860 23869 23622
intro 23870
mp 23863 23864 23871
intro 23872
mp 1285 5455 23873
intro 23874
imp 1276 89
all 23876
spec 1225 1 5455
spec 1224 5 23878
imp 1189 1357
imp 23880 89
imp 23881 89
all 23882
imp 23883 89
imp 23884 1366
imp 23885 89
imp 23886 89
imp 1859 23887
imp 23888 89
imp 23889 89
imp 1159 23890
imp 23891 89
imp 23892 89
all 23893
imp 23894 89
imp 1318 23895
imp 1379 206
imp 23897 89
imp 23896 23898
imp 23899 89
imp 23900 89
all 23901
imp 23902 89
spec 23901 1 5455
mp 1277 5455 20176
mp 1238 5455 5455
intro 23906
dne 23907
intro 23908
mp 1279 23905 23909
intro 23910
mp 1282 23904 23911
intro 23912
mp 23903 5455 23913
intro 23914
gen 23915
mp 23877 23879 23916
intro 23917
dne 23918
mp 1285 5455 23919
intro 23920
mp 23832 23875 23921
intro 23922
dne 23923
gen 23924
gen 23925
mp 1287 23831 23926
intro 23927
imp 3077 89
all 23929
imp 23930 89
spec 1225 5 5455
spec 23931 1 23932
imp 1721 1247
imp 23934 89
imp 23935 89
all 23936
imp 23937 89
imp 1257 1556
imp 1468 23939
imp 23940 89
imp 23938 23941
imp 23942 89
imp 23943 89
imp 1245 23944
imp 23945 89
imp 23946 89
imp 3058 23947
imp 23948 89
imp 23949 89
all 23950
imp 23951 89
imp 23952 89
all 23953
imp 23954 89
imp 1905 89
all 23956
imp 23957 89
imp 1456 1247
imp 23959 89
imp 23960 89
all 23961
imp 23962 89
imp 23963 23941
imp 23964 89
imp 23965 89
imp 1425 23966
imp 23967 89
imp 23968 89
imp 1424 23969
imp 23970 89
imp 23971 89
all 23972
imp 23973 89
spec 23956 5 5455
spec 23972 1 5455
mp 1218 23976 5455
intro 23977
mp 23974 23975 23978
intro 23979
mp 23958 5455 23980
intro 23981
gen 23982
mp 1220 5455 23983
intro 23984
dne 23985
mp 23955 5455 23986
intro 23987
gen 23988
mp 1223 23933 23989
intro 23990
dne 23991
gen 23992
gen 23993
mp 1226 23928 23994
intro 23995
imp 256 23931
all 23997
all 23998
= 7 6
imp 24000 89
all 24001
imp 24002 89
imp 23649 23931
imp 1873 1191
imp 24005 89
imp 24006 89
all 24007
imp 24008 89
imp 1201 1883
imp 1840 24010
imp 24011 89
imp 24009 24012
imp 24013 89
imp 24014 89
imp 320 24015
imp 24016 89
imp 24017 89
imp 1858 24018
imp 24019 89
imp 24020 89
all 24021
imp 24022 89
imp 24023 89
all 24024
imp 24025 89
imp 256 24026
all 24027
spec 24028 208 5455
spec 24004 1 24029
spec 107 208 5455
mp 24003 24030 24031
gen 24032
intro 24033
all 24004
imp 23998 24035
all 24036
= 7 0
imp 24038 89
all 24039
imp 24040 89
imp 24041 1224
all 24042
ind 23998
spec 196 1 5455
imp 112 201
imp 489 24046
spec 17552 0 17553
spec 24047 1 24048
mp 24041 24049 5455
mp 112 24050 12102
mp 195 24045 24051
intro 24052
dne 24053
intro 24054
gen 24055
mp 24043 24044 24056
imp 1242 89
imp 1158 1762
imp 319 1762
imp 22111 7804
imp 24061 89
imp 24062 89
all 24063
imp 24064 89
imp 2471 1207
imp 1200 24066
imp 24067 89
imp 24065 24068
imp 24069 89
imp 24070 89
imp 24060 24071
imp 24072 89
imp 24073 89
imp 24059 24074
imp 24075 89
imp 24076 89
all 24077
imp 24078 89
spec 23929 0 5455
imp 1242 1762
= 64 5
imp 24082 89
imp 22019 24083
imp 24084 89
imp 24085 89
all 24086
imp 24087 89
imp 207 1262
imp 1256 24089
imp 24090 89
imp 24088 24091
imp 24092 89
imp 24093 89
imp 23607 24094
imp 24095 89
imp 24096 89
imp 24081 24097
imp 24098 89
spec 24077 1 5455
mp 24081 5455 23622
imp 22944 758
imp 24102 89
imp 24103 89
imp 485 24104
imp 24105 89
imp 24106 89
all 24107
imp 24108 89
imp 24109 89
all 24110
imp 24111 89
imp 56 89
imp 24112 24113
imp 24114 89
spec 24086 51 5455
spec 769 17 5455
mp 24112 5455 24117
mp 56 24118 6718
intro 24119
mp 24115 24116 24120
intro 24121
mp 24088 5455 24122
mp 24090 24123 20177
intro 24124
mp 24093 23623 24125
intro 24126
mp 24096 24101 24127
intro 24128
mp 24099 24100 24129
intro 24130
mp 24079 24080 24131
intro 24132
mp 23931 5455 24133
intro 24134
imp 11566 89
all 24136
imp 24137 89
imp 11598 89
all 24139
imp 24140 89
imp 364 24141
spec 24142 1 5455
+ 472 1
= 24144 17
imp 24145 89
all 24146
imp 24147 89
= 7 472
imp 24149 89
all 24150
imp 24151 89
s 11047
= 184 24153
imp 24154 89
all 24155
imp 24156 89
+ 24153 1
= 24158 5
imp 24159 89
all 24160
imp 24161 89
imp 24162 201
imp 24157 24163
s 55
spec 17552 24165 17553
spec 24164 5 24166
= 208 24165
= 6 1
imp 24169 201
spec 125 208 5455
spec 24170 24165 24171
= 1 472
= 472 1
+ 1 51
spec 15 1 5455
spec 14 51 24176
+ 5 51
= 1 24178
= 24178 1
s 8072
s 18707
= 24182 208
add0 1
law 24184
refl 24181
law 24186
subst 24183 8072 1 24185 24187
addS 1 0
law 24189
subst 24180 24181 208 24188 24190
refl 24175
law 24192
subst 24179 24175 208 24191 24193
= 472 208
refl 24165
law 24196
subst 24195 55 1 6718 24197
subst 24174 208 24175 24194 24198
subst 24174 24175 246 24177 24199
subst 24173 24165 246 24200 24197
subst 24169 24175 246 24177 24194
subst 24169 246 24165 24201 24202
mp 24168 24172 24203
mp 24152 24167 24204
= 300 17
imp 24206 89
all 24207
imp 24208 89
= 24144 299
imp 24210 89
all 24211
imp 24212 89
= 24158 12296
imp 24214 89
all 24215
imp 24216 89
= 17958 5
imp 24218 89
all 24219
imp 24220 89
imp 24221 24162
imp 24217 24222
s 11049
+ 24224 1
= 24225 17
imp 24226 89
all 24227
imp 24228 89
= 24225 5
imp 24230 89
all 24231
imp 24232 89
imp 123 24233
imp 24229 24234
all 24235
spec 140 24165 5455
spec 24236 788 24237
spec 24223 5 24238
= 24158 2012
imp 24240 89
all 24241
imp 24242 89
imp 123 24243
imp 689 24244
imp 1468 24245
= 24158 6861
imp 24247 89
all 24248
imp 24249 89
imp 123 24250
imp 689 24251
imp 1840 24252
all 24253
= 24158 163
imp 24255 89
all 24256
imp 24257 89
imp 123 24258
imp 689 24259
imp 1256 24260
all 24261
all 24262
spec 786 51 5455
spec 24263 127 24264
spec 24254 1 24265
spec 24246 1 24266
imp 1158 89
imp 12084 89
imp 24269 298
spec 258 127 5455
spec 24270 51 24271
mp 24268 24272 5455
mp 1200 24267 24273
subst 14195 0 1 11932 14273
subst 306 788 0 24275 17272
mp 319 5455 24276
intro 24277
mp 206 24278 12106
intro 24279
mp 10869 12103 24280
mp 250 24274 24281
spec 107 1 5455
mp 107 24282 24283
mp 24213 24239 24284
imp 19568 24221
spec 125 788 5455
spec 24286 5 24287
mp 1258 24288 5455
mp 24209 24285 24289
mp 24148 24205 24290
mp 256 24143 24291
imp 2544 89
all 24293
imp 24294 89
imp 11787 89
all 24296
imp 24297 89
imp 11238 89
all 24299
imp 24300 89
= 283 0
imp 10877 24302
imp 1507 24302
imp 21182 3437
all 24305
all 24306
imp 24307 23441
imp 24308 89
imp 24309 89
imp 485 24310
imp 24311 89
imp 24312 89
all 24313
imp 24314 89
imp 24315 89
all 24316
imp 24317 89
imp 24318 1545
imp 24319 89
imp 24320 89
all 24321
imp 24322 89
imp 24323 10902
imp 24324 89
imp 24325 89
imp 24304 24326
imp 24327 89
imp 24328 89
imp 24303 24329
imp 24330 89
imp 24331 89
all 24332
imp 24333 89
spec 24299 183 5455
= 183 0
imp 2297 24336
imp 1320 24336
imp 21137 2315
all 24339
all 24340
imp 24341 23353
imp 24342 89
imp 24343 89
imp 485 24344
imp 24345 89
imp 24346 89
all 24347
imp 24348 89
imp 24349 89
all 24350
imp 24351 89
= 1457 262
imp 24353 89
imp 24352 24354
imp 24355 89
imp 24356 89
all 24357
imp 24358 89
imp 1363 2342
imp 2281 24360
imp 24361 89
imp 24359 24362
imp 24363 89
imp 24364 89
imp 24338 24365
imp 24366 89
imp 24367 89
imp 24337 24368
imp 24369 89
spec 24332 5 5455
mp 2297 5455 5455
intro 24372
dne 24373
intro 24374
mp 24337 5455 24375
mp 1320 5455 5455
intro 24377
dne 24378
intro 24379
mp 24338 5455 24380
imp 22170 1815
all 24382
all 24383
= 22564 22176
imp 24385 89
all 24386
imp 24387 89
+ 22181 19270
= 17 24389
imp 24390 89
all 24391
imp 24392 89
imp 24393 89
imp 24388 24394
imp 24395 89
imp 24396 89
imp 24384 24397
imp 24398 89
imp 24399 89
imp 485 24400
imp 24401 89
imp 24402 89
all 24403
imp 24404 89
imp 24405 89
all 24406
imp 24407 89
* 13524 5
= 24409 142
imp 24410 89
imp 24408 24411
imp 24412 89
spec 24357 13524 5455
= 21350 21145
imp 24415 89
all 24416
imp 24417 89
+ 21150 21348
= 17 24419
imp 24420 89
all 24421
imp 24422 89
imp 24423 89
imp 24418 24424
imp 24425 89
imp 24426 89
imp 24341 24427
imp 24428 89
imp 24429 89
imp 485 24430
imp 24431 89
imp 24432 89
all 24433
imp 24434 89
imp 24435 89
all 24436
imp 24437 89
imp 2368 24438
spec 21421 17 21422
spec 24439 1 24440
mp 1873 24441 5455
mp 24408 5455 24442
* 576 17
= 24444 1
* 490 64
* 575 11508
= 24447 1
= 24447 2337
refl 24446
law 24450
subst 24449 64 127 5455 24451
subst 24448 12320 142 5455 24452
* 1 491
= 1 24447
* 1 6861
* 5 18934
= 24457 59
refl 24456
law 24459
subst 24458 6861 491 18937 24460
spec 18811 5 18812
* 1841 5
* 13550 17
= 24464 1457
refl 24463
law 24466
subst 24465 1841 13524 18817 24467
= 1 24464
spec 13553 5 18827
subst 24469 24463 24446 24470 24467
subst 24448 24463 24409 24468 24471
subst 24448 24409 24456 24462 24472
subst 24448 24456 24454 24461 24473
subst 24455 24446 24454 24474 24451
subst 24445 24456 24454 24461 24462
subst 24445 24454 24446 24475 24476
subst 24445 24446 142 24453 24477
mp 24410 24443 24478
intro 24479
mp 24413 24414 24480
intro 24481
mp 24359 5455 24482
mp 2281 5455 5455
= 2337 0
subst 1499 127 0 5455 14483
mul0 490
law 24487
subst 24485 0 127 24486 24488
= 1 21697
refl 12320
law 24491
subst 24490 12320 142 5455 24492
subst 4292 12320 0 24489 24493
mp 1320 5455 24494
intro 24495
mp 1257 24484 24496
intro 24497
intro 24498
mp 24361 24483 24499
intro 24500
mp 24364 24381 24501
intro 24502
mp 24367 24376 24503
intro 24504
mp 24370 24371 24505
intro 24506
mp 24334 24335 24507
intro 24508
intro 24509
mp 1190 5455 5455
intro 24511
intro 24512
mp 24005 5455 24513
intro 24514
dne 24515
mp 1190 24510 24516
intro 24517
mp 1873 5455 5455
intro 24519
intro 24520
mp 24005 5455 24521
intro 24522
dne 24523
mp 1873 24518 24524
intro 24525
mp 24006 24526 5455
mp 24301 5455 24527
intro 24528
gen 24529
mp 24008 5455 24530
intro 24531
dne 24532
intro 24533
mp 24011 5455 5455
intro 24535
intro 24536
mp 24013 5455 24537
intro 24538
dne 24539
mp 24011 24534 24540
intro 24541
mp 24009 5455 5455
intro 24543
intro 24544
mp 24013 5455 24545
intro 24546
dne 24547
mp 24009 24542 24548
intro 24549
mp 24014 5455 5455
intro 24551
intro 24552
mp 24016 5455 24553
intro 24554
dne 24555
mp 24014 24550 24556
intro 24557
mp 24016 5455 20836
intro 24559
dne 24560
mp 320 24558 24561
intro 24562
mp 24017 5455 5455
intro 24564
intro 24565
mp 24019 5455 24566
intro 24567
dne 24568
mp 24017 24563 24569
intro 24570
mp 1858 5455 5455
intro 24572
intro 24573
mp 24019 5455 24574
intro 24575
dne 24576
mp 1858 24571 24577
intro 24578
mp 24020 24579 5455
mp 24298 5455 24580
intro 24581
gen 24582
mp 24022 5455 24583
intro 24584
dne 24585
mp 24295 5455 24586
intro 24587
gen 24588
mp 24025 24292 24589
intro 24590
dne 24591
mp 24138 5455 24592
intro 24593
gen 24594
mp 1260 5455 24595
intro 24596
dne 24597
mp 23931 5455 24598
intro 24599
mp 1262 24135 24600
intro 24601
dne 24602
mp 23931 5455 24603
intro 24604
mp 206 5455 5455
intro 24606
dne 24607
intro 24608
intro 24609
mp 24090 24123 24610
intro 24611
mp 24093 23623 24612
intro 24613
mp 24096 24101 24614
intro 24615
mp 24099 24100 24616
intro 24617
mp 24079 24080 24618
intro 24619
mp 23931 5455 24620
intro 24621
mp 207 24605 24622
intro 24623
dne 24624
mp 23931 5455 24625
intro 24626
intro 11917
mp 24090 24123 24628
intro 24629
mp 24093 23623 24630
intro 24631
mp 24096 24101 24632
intro 24633
mp 24099 24100 24634
intro 24635
mp 24079 24080 24636
intro 24637
mp 23931 5455 24638
intro 24639
mp 24058 24627 24640
intro 24641
dne 24642
intro 24643
imp 328 24141
spec 24645 1 5455
imp 136 201
imp 1106 24647
spec 17552 5 17553
spec 24648 17 24649
mp 256 24650 5455
= 284 6
imp 24652 89
all 24653
imp 24654 89
imp 24655 136
spec 737 5 5455
spec 24656 17 24657
mp 378 24658 5455
mp 864 24651 24659
mp 364 24646 24660
intro 24661
gen 24662
mp 24028 24644 24663
intro 24664
gen 24665
intro 24666
gen 24667
mp 24037 24057 24668
mp 23999 24034 24669
gen 24670
mp 1226 23996 24671
intro 24672
s 17078
+ 24674 1
= 24675 22176
imp 24676 89
all 24677
imp 24678 89
+ 22181 17078
= 17 24680
imp 24681 89
all 24682
imp 24683 89
imp 24684 89
imp 24679 24685
imp 24686 89
imp 24687 89
imp 23251 24688
imp 24689 89
imp 24690 89
imp 485 24691
imp 24692 89
imp 24693 89
all 24694
imp 24695 89
imp 24696 89
all 24697
imp 24698 89
s 17175
+ 24700 1
= 24701 21145
imp 24702 89
all 24703
imp 24704 89
+ 21150 17175
= 17 24706
imp 24707 89
all 24708
imp 24709 89
imp 24710 89
imp 24705 24711
imp 24712 89
imp 24713 89
imp 23340 24714
imp 24715 89
imp 24716 89
imp 485 24717
imp 24718 89
imp 24719 89
all 24720
imp 24721 89
imp 24722 89
all 24723
imp 24724 89
= 7 866
imp 24726 89
all 24727
imp 24728 89
* 1 866
+ 24730 5
= 490 24731
imp 24732 89
all 24733
imp 24734 89
imp 24735 89
imp 24729 24736
imp 24737 89
imp 24738 420
imp 21137 24739
all 24740
all 24741
imp 24742 89
imp 24713 24743
imp 24744 89
imp 24745 89
all 24746
imp 24747 89
imp 24748 89
all 24749
imp 988 420
imp 21182 24751
all 24752
all 24753
imp 24754 89
imp 23440 24755
imp 24756 89
imp 24757 89
all 24758
imp 24759 89
imp 24760 89
all 24761
imp 24762 89
= 1089 1058
imp 24764 89
all 24765
imp 24766 89
imp 24767 89
imp 1056 24768
imp 24769 89
imp 24770 420
imp 701 24771
all 24772
all 24773
imp 24774 89
imp 718 24775
imp 24776 89
imp 24777 89
all 24778
imp 24779 89
imp 24780 89
all 24781
imp 24782 89
all 24783
all 24784
spec 1081 5 5455
spec 24785 1 24786
spec 1079 283 24787
spec 24763 2198 24788
* 490 627
s 24790
+ 24791 1
= 24792 21191
imp 24793 89
all 24794
imp 24795 89
+ 21196 24790
= 17 24797
imp 24798 89
all 24799
imp 24800 89
imp 24801 89
imp 24796 24802
imp 24803 89
imp 24804 89
imp 23428 24805
imp 24806 89
imp 24807 89
imp 485 24808
imp 24809 89
imp 24810 89
all 24811
imp 24812 89
imp 24813 89
all 24814
imp 24815 89
imp 21227 1815
all 24817
all 24818
* 575 1089
s 24820
+ 24821 1
= 24822 21233
imp 24823 89
all 24824
imp 24825 89
+ 21238 24820
= 17 24827
imp 24828 89
all 24829
imp 24830 89
imp 24831 89
imp 24826 24832
imp 24833 89
imp 24834 89
imp 24819 24835
imp 24836 89
imp 24837 89
imp 485 24838
imp 24839 89
imp 24840 89
all 24841
imp 24842 89
imp 24843 89
all 24844
imp 24845 89
= 127 478
imp 24847 89
all 24848
imp 24849 89
imp 24850 89
imp 476 24851
imp 24852 89
= 262 413
imp 24854 89
all 24855
imp 24856 89
imp 24857 89
imp 411 24858
imp 24859 89
= 262 1434
imp 24861 89
all 24862
imp 24863 89
imp 24864 89
imp 1433 24865
imp 24866 89
imp 24860 24867
imp 21182 24868
all 24869
all 24870
= 127 24797
imp 24872 89
all 24873
imp 24874 89
imp 24875 89
imp 24796 24876
imp 24877 89
imp 24878 89
imp 24871 24879
imp 24880 89
imp 24881 89
imp 24853 24882
imp 24883 89
imp 24884 89
all 24885
imp 24886 89
spec 24844 5 5455
spec 24885 1 5455
= 470 24224
imp 24890 89
all 24891
imp 24892 89
* 1 24224
+ 24894 51
= 142 24895
imp 24896 89
all 24897
imp 24898 89
imp 24899 89
imp 24893 24900
imp 24901 89
= 246 570
imp 24903 89
all 24904
imp 24905 89
= 246 1516
imp 24907 89
all 24908
imp 24909 89
* 51 142
s 24911
= 7 24912
imp 24913 89
all 24914
imp 24915 89
* 1 24912
+ 24917 5
= 262 24918
imp 24919 89
all 24920
imp 24921 89
imp 24922 89
imp 24916 24923
imp 24924 89
= 7 24153
imp 24926 89
all 24927
imp 24928 89
* 1 24153
+ 24930 5
= 127 24931
imp 24932 89
all 24933
imp 24934 89
imp 24935 89
imp 24929 24936
imp 24937 89
imp 24925 24938
imp 24910 24939
spec 24741 0 5455
spec 24940 51 24941
spec 545 262 5455
mp 24906 24942 24943
mp 24902 24944 5455
mp 485 5455 24945
= 5 575
imp 24947 89
* 494 262
s 24949
= 1162 24950
imp 24951 89
all 24952
imp 24953 89
* 1 24950
+ 24955 1160
= 490 24956
imp 24957 89
all 24958
imp 24959 89
imp 24960 89
imp 24954 24961
imp 24962 89
+ 494 1
= 24964 2874
imp 24965 89
all 24966
imp 24967 89
s 283
+ 24969 1
= 24970 3193
imp 24971 89
all 24972
imp 24973 89
* 24969 490
s 24975
= 7 24976
imp 24977 89
all 24978
imp 24979 89
* 1 24976
+ 24981 5
= 575 24982
imp 24983 89
all 24984
imp 24985 89
imp 24986 89
imp 24980 24987
imp 24988 89
* 24969 142
s 24990
= 7 24991
imp 24992 89
all 24993
imp 24994 89
* 1 24991
+ 24996 5
= 262 24997
imp 24998 89
all 24999
imp 25000 89
imp 25001 89
imp 24995 25002
imp 25003 89
imp 24989 25004
imp 24974 25005
imp 1065 24738
imp 21227 25007
all 25008
spec 25009 6 5455
spec 25006 8060 25010
= 24970 6
imp 25012 89
all 25013
imp 25014 89
imp 17549 25015
spec 190 6 5455
spec 25016 575 25017
mp 1325 25018 5455
mp 24968 25011 25019
* 283 490
s 25021
= 7 25022
imp 25023 89
all 25024
imp 25025 89
* 1 25022
+ 25027 5
= 575 25028
imp 25029 89
all 25030
imp 25031 89
imp 25032 89
imp 25026 25033
imp 25034 89
= 1429 24976
imp 25036 89
all 25037
imp 25038 89
+ 24981 1427
= 575 25040
imp 25041 89
all 25042
imp 25043 89
imp 25044 89
imp 25039 25045
imp 25046 89
imp 25035 25047
imp 18219 25048
* 494 575
s 25050
= 1802 25051
imp 25052 89
all 25053
imp 25054 89
* 1 25051
+ 25056 1800
= 627 25057
imp 25058 89
all 25059
imp 25060 89
imp 25061 89
imp 25055 25062
imp 25063 89
imp 1065 25064
imp 2869 25065
all 25066
spec 25067 5 5455
spec 25049 1 25068
mp 1325 25069 5455
all 25009
imp 21270 1099
all 25072
all 25073
= 284 3193
imp 25075 89
all 25076
imp 25077 89
imp 461 25035
imp 25078 25079
imp 25074 25080
= 184 4095
imp 25082 89
all 25083
imp 25084 89
* 183 1089
s 25086
= 7 25087
imp 25088 89
all 25089
imp 25090 89
* 1 25087
+ 25092 5
= 1426 25093
imp 25094 89
all 25095
imp 25096 89
imp 25097 89
imp 25091 25098
imp 25099 89
imp 25100 1065
imp 25085 25101
all 25102
all 25103
imp 24738 1065
imp 21227 25105
imp 25104 25106
all 25107
* 183 1426
s 25109
= 7 25110
imp 25111 89
all 25112
imp 25113 89
* 1 25110
+ 25115 5
= 1799 25116
imp 25117 89
all 25118
imp 25119 89
imp 25120 89
imp 25114 25121
imp 25122 89
imp 25123 1098
imp 973 25124
all 25125
all 25126
imp 988 1098
imp 1106 25128
imp 25127 25129
all 25130
all 25131
* 183 1799
s 25133
= 7 25134
imp 25135 89
all 25136
imp 25137 89
* 1 25134
+ 25139 5
= 2299 25140
imp 25141 89
all 25142
imp 25143 89
imp 25144 89
imp 25138 25145
imp 25146 89
= 1426 981
imp 25148 89
all 25149
imp 25150 89
imp 25151 89
imp 979 25152
imp 25153 89
imp 25147 25154
imp 973 25155
all 25156
all 25157
= 627 1029
imp 25159 89
all 25160
imp 25161 89
imp 25162 89
imp 1027 25163
imp 25164 89
imp 25165 25100
imp 1106 25166
imp 25158 25167
all 25168
all 25169
all 25170
* 183 2299
s 25172
= 7 25173
imp 25174 89
all 25175
imp 25176 89
* 1 25173
+ 25178 5
= 2655 25179
imp 25180 89
all 25181
imp 25182 89
imp 25183 89
imp 25177 25184
imp 25185 89
imp 25186 988
imp 973 25187
all 25188
all 25189
imp 1113 25123
imp 1106 25191
imp 25190 25192
all 25193
all 25194
all 25195
all 25196
= 2728 1091
imp 25198 89
all 25199
imp 25200 89
imp 25201 89
imp 1088 25202
imp 25203 89
imp 25204 988
imp 973 25205
all 25206
all 25207
= 2299 981
imp 25209 89
all 25210
imp 25211 89
imp 25212 89
imp 979 25213
imp 25214 89
imp 1113 25215
imp 1106 25216
imp 25208 25217
all 25218
all 25219
all 25220
all 25221
all 25222
spec 1122 262 5455
spec 25223 142 25224
spec 25197 127 25225
spec 25171 17 25226
spec 25132 1516 25227
spec 25108 5 25228
spec 25081 1 25229
mp 25071 25230 5455
mp 21137 25231 5455
mp 420 25232 5455
mp 24738 25070 25233
mp 24963 25020 25234
intro 25235
= 25 627
imp 25237 89
all 25238
imp 25239 89
imp 307 17549
imp 136 25241
spec 225 5 5455
spec 25242 575 25243
spec 24656 575 24657
mp 21137 25245 5455
mp 25240 25244 25246
mp 24948 25247 5455
mp 1325 25236 25248
mp 1174 5455 25249
intro 25250
* 17 1426
s 25252
+ 25253 1
s 6
* 25255 142
s 25256
= 25254 25257
imp 25258 89
all 25259
imp 25260 89
* 1 25257
+ 25262 25252
= 262 25263
imp 25264 89
all 25265
imp 25266 89
imp 25267 89
imp 25261 25268
imp 25269 89
subst 1232 5 575 5455 11027
* 21274 142
s 25272
= 1429 25273
imp 25274 89
all 25275
imp 25276 89
* 1 25273
+ 25278 1427
= 262 25279
imp 25280 89
all 25281
imp 25282 89
imp 25283 89
imp 25277 25284
imp 25285 89
* 2874 127
s 25287
= 7 25288
imp 25289 89
all 25290
imp 25291 89
* 1 25288
+ 25293 5
= 142 25294
imp 25295 89
all 25296
imp 25297 89
imp 25298 89
imp 25292 25299
imp 25300 89
= 2873 25288
imp 25302 89
all 25303
imp 25304 89
+ 25293 575
= 142 25306
imp 25307 89
all 25308
imp 25309 89
imp 25310 89
imp 25305 25311
imp 25312 89
* 3193 142
s 25314
= 3885 25315
imp 25316 89
all 25317
imp 25318 89
* 1 25315
+ 25320 627
= 262 25321
imp 25322 89
all 25323
imp 25324 89
imp 25325 89
imp 25319 25326
imp 25327 89
= 7 25315
imp 25329 89
all 25330
imp 25331 89
+ 25320 5
= 262 25333
imp 25334 89
all 25335
imp 25336 89
imp 25337 89
imp 25332 25338
imp 25339 89
imp 25340 8228
imp 25328 25341
* 2748 262
s 25343
= 184 25344
imp 25345 89
all 25346
imp 25347 89
* 1 25344
+ 25349 17
= 490 25350
imp 25351 89
all 25352
imp 25353 89
imp 25354 89
imp 25348 25355
imp 25356 89
= 7 25344
imp 25358 89
all 25359
imp 25360 89
+ 25349 5
= 490 25362
imp 25363 89
all 25364
imp 25365 89
imp 25366 89
imp 25361 25367
imp 25368 89
imp 25369 119
imp 25357 25370
all 25371
= 184 25022
imp 25373 89
all 25374
imp 25375 89
+ 25027 17
= 575 25377
imp 25378 89
all 25379
imp 25380 89
imp 25381 89
imp 25376 25382
imp 25383 89
imp 25035 119
imp 25384 25385
all 25386
all 25387
= 627 442
imp 25389 89
all 25390
imp 25391 89
imp 25392 89
imp 440 25393
imp 25394 89
= 627 454
imp 25396 89
all 25397
imp 25398 89
imp 25399 89
imp 453 25400
imp 25401 89
imp 25402 119
imp 25395 25403
all 25404
all 25405
all 25406
spec 467 127 5455
spec 25407 17 25408
spec 25388 575 25409
spec 25372 490 25410
spec 25342 1 25411
* 2874 262
s 25413
= 2873 25414
imp 25415 89
all 25416
imp 25417 89
* 1 25414
+ 25419 575
= 490 25420
imp 25421 89
all 25422
imp 25423 89
imp 25424 89
imp 25418 25425
imp 25426 89
= 3885 2874
imp 25428 89
all 25429
imp 25430 89
= 3194 3193
imp 25432 89
all 25433
imp 25434 89
* 3193 490
s 25436
= 7 25437
imp 25438 89
all 25439
imp 25440 89
* 1 25437
+ 25442 5
= 575 25443
imp 25444 89
all 25445
imp 25446 89
imp 25447 89
imp 25441 25448
imp 25449 89
imp 25450 25340
imp 25435 25451
spec 25009 575 5455
spec 25452 490 25453
spec 107 1516 5455
mp 25431 25454 25455
mp 25427 25456 5455
mp 25313 25412 25457
= 184 906
imp 25459 89
all 25460
imp 25461 89
* 1 906
+ 25463 17
= 262 25464
imp 25465 89
all 25466
imp 25467 89
imp 25468 89
imp 25462 25469
imp 25470 89
subst 25471 5 575 5455 5455
mp 25301 25458 25472
subst 25286 490 1 25473 5455
subst 25270 575 5 25271 25474
mp 1174 5455 25475
intro 25476
mp 24948 25251 25477
intro 25478
dne 25479
intro 25480
intro 25481
gen 25482
gen 25483
mp 23340 5455 25484
mp 24713 25485 5455
intro 25486
mp 24716 24946 25487
intro 25488
mp 24719 24889 25489
intro 25490
mp 24887 24888 25491
intro 25492
intro 25493
mp 24742 5455 5455
intro 25495
intro 25496
mp 24744 5455 25497
intro 25498
dne 25499
mp 24742 25494 25500
intro 25501
mp 24713 5455 5455
intro 25503
intro 25504
mp 24744 5455 25505
intro 25506
dne 25507
mp 24713 25502 25508
intro 25509
mp 24745 25510 5455
mp 24846 5455 25511
intro 25512
gen 25513
mp 24747 5455 25514
intro 25515
dne 25516
mp 24816 5455 25517
intro 25518
gen 25519
mp 24750 24789 25520
intro 25521
dne 25522
intro 25523
mp 718 5455 5455
intro 25525
intro 25526
mp 720 5455 25527
intro 25528
dne 25529
mp 718 25524 25530
intro 25531
mp 704 5455 5455
intro 25533
intro 25534
mp 720 5455 25535
intro 25536
dne 25537
mp 704 25532 25538
intro 25539
mp 721 5455 5455
intro 25541
intro 25542
mp 723 5455 25543
intro 25544
dne 25545
mp 721 25540 25546
intro 25547
mp 485 5455 5455
intro 25549
intro 25550
mp 723 5455 25551
intro 25552
dne 25553
mp 485 25548 25554
intro 25555
mp 724 25556 5455
mp 24725 5455 25557
intro 25558
gen 25559
mp 726 5455 25560
intro 25561
dne 25562
mp 24699 5455 25563
intro 25564
gen 25565
mp 729 5455 25566
intro 25567
dne 25568
intro 25569
gen 25570
gen 25571
gen 25572
mp 1154 24673 25573
intro 25574
* 283 575
s 25576
= 7 25577
imp 25578 89
all 25579
imp 25580 89
* 1 25577
+ 25582 5
= 627 25583
imp 25584 89
all 25585
imp 25586 89
imp 25587 89
imp 25581 25588
imp 25589 89
imp 25590 89
all 25591
imp 1098 89
all 25593
imp 25594 89
= 1426 413
imp 25596 89
all 25597
imp 25598 89
imp 25599 89
imp 411 25600
imp 25601 89
imp 25602 89
all 25603
imp 25604 89
all 25605
spec 568 490 5455
spec 25606 262 25607
spec 25595 5 25608
= 184 25577
imp 25610 89
all 25611
imp 25612 89
+ 25582 17
= 627 25614
imp 25615 89
all 25616
imp 25617 89
imp 25618 89
imp 25613 25619
imp 25620 89
* 260 627
s 25622
= 7 25623
imp 25624 89
all 25625
imp 25626 89
* 1 25623
+ 25628 5
= 1089 25629
imp 25630 89
all 25631
imp 25632 89
imp 25633 89
imp 25627 25634
imp 25635 89
= 184 869
imp 25637 89
all 25638
imp 25639 89
* 1 869
+ 25641 17
= 490 25642
imp 25643 89
all 25644
imp 25645 89
imp 25646 89
imp 25640 25647
imp 25648 89
= 7 869
imp 25650 89
all 25651
imp 25652 89
+ 25641 5
= 490 25654
imp 25655 89
all 25656
imp 25657 89
imp 25658 89
imp 25653 25659
imp 25660 89
* 260 490
s 25662
= 184 25663
imp 25664 89
all 25665
imp 25666 89
* 1 25663
+ 25668 17
= 575 25669
imp 25670 89
all 25671
imp 25672 89
imp 25673 89
imp 25667 25674
imp 25675 89
= 7 25663
imp 25677 89
all 25678
imp 25679 89
+ 25668 5
= 575 25681
imp 25682 89
all 25683
imp 25684 89
imp 25685 89
imp 25680 25686
imp 25687 89
imp 25688 119
imp 25676 25689
* 263 575
s 25691
= 184 25692
imp 25693 89
all 25694
imp 25695 89
* 1 25692
+ 25697 17
= 627 25698
imp 25699 89
all 25700
imp 25701 89
imp 25702 89
imp 25696 25703
imp 25704 89
= 7 25692
imp 25706 89
all 25707
imp 25708 89
+ 25697 5
= 627 25710
imp 25711 89
all 25712
imp 25713 89
imp 25714 89
imp 25709 25715
imp 25716 89
imp 25717 119
imp 25705 25718
all 25719
* 283 627
s 25721
= 184 25722
imp 25723 89
all 25724
imp 25725 89
* 1 25722
+ 25727 17
= 1089 25728
imp 25729 89
all 25730
imp 25731 89
imp 25732 89
imp 25726 25733
imp 25734 89
= 7 25722
imp 25736 89
all 25737
imp 25738 89
+ 25727 5
= 1089 25740
imp 25741 89
all 25742
imp 25743 89
imp 25744 89
imp 25739 25745
imp 25746 89
imp 25747 119
imp 25735 25748
all 25749
all 25750
= 1426 442
imp 25752 89
all 25753
imp 25754 89
imp 25755 89
imp 440 25756
imp 25757 89
= 1426 454
imp 25759 89
all 25760
imp 25761 89
imp 25762 89
imp 453 25763
imp 25764 89
imp 25765 119
imp 25758 25766
all 25767
all 25768
all 25769
spec 467 262 5455
spec 25770 142 25771
spec 25751 17 25772
spec 25720 1 25773
spec 25690 5 25774
= 284 142
imp 25776 89
all 25777
imp 25778 89
= 261 262
imp 25780 89
all 25781
imp 25782 89
imp 25636 25688
imp 25783 25784
imp 701 25101
all 25786
spec 25787 17 5455
spec 25785 1 25788
mp 25779 25789 5455
mp 25590 25790 5455
mp 25661 25775 25791
mp 25649 25792 5455
subst 25636 1 5 25793 5455
mp 25621 5455 25794
intro 25795
gen 25796
mp 25592 25609 25797
intro 25798
dne 25799
intro 25800
intro 25801
intro 25802
gen 25803
gen 25804
gen 25805
gen 25806
gen 25807
gen 25808
gen 25809
mp 1123 25575 25810
intro 25811
imp 853 815
imp 250 25813
all 25814
+ 262 17
+ 25816 1
= 25817 5
imp 25818 89
all 25819
imp 25820 89
imp 25821 89
imp 25815 25822
imp 25823 89
imp 25824 89
imp 250 25825
imp 25826 89
imp 25827 89
all 25828
+ 12610 1
= 25830 5
imp 25831 89
all 25832
imp 25833 89
imp 25834 89
imp 818 25835
imp 25836 89
imp 25837 89
imp 250 25838
imp 25839 89
imp 25840 89
all 25841
imp 25842 89
spec 828 128 5455
spec 25843 5 25844
imp 1098 420
imp 626 25846
all 25847
all 25848
imp 25849 89
imp 1400 25850
imp 25851 89
imp 25852 89
all 25853
imp 25854 89
imp 25855 89
all 25856
imp 25857 89
imp 1065 1036
imp 701 25859
all 25860
all 25861
imp 25862 89
all 25863
imp 20371 815
imp 250 25865
all 25866
= 1792 5
imp 25868 89
all 25869
imp 25870 89
imp 1098 1036
imp 626 25872
all 25873
all 25874
imp 25875 89
all 25876
imp 25877 89
imp 25871 25878
imp 25867 25879
imp 250 25880
imp 25100 1036
imp 973 25882
all 25883
all 25884
imp 25885 89
all 25886
imp 25887 89
imp 20473 25888
imp 818 25889
imp 250 25890
all 25891
= 10873 5
imp 25893 89
all 25894
imp 25895 89
= 1799 981
imp 25897 89
all 25898
imp 25899 89
imp 25900 89
imp 979 25901
imp 25902 89
imp 25903 1036
imp 973 25904
all 25905
all 25906
imp 25907 89
all 25908
imp 25909 89
imp 25896 25910
imp 818 25911
imp 250 25912
all 25913
all 25914
spec 1049 142 5455
spec 25915 127 25916
spec 25892 17 25917
spec 25881 1 25918
mp 250 25919 5455
mp 25815 25920 5455
= 1419 25816
imp 25922 89
all 25923
imp 25924 89
= 1792 12610
imp 25926 89
all 25927
imp 25928 89
imp 25834 25871
imp 25929 25930
imp 123 20473
imp 20437 25932
all 25933
spec 140 142 5455
spec 25934 19534 25935
spec 25931 1 25936
= 19534 19534
spec 25923 5 5455
refl 19534
law 25940
mp 25938 25939 25941
intro 25942
mp 25925 25937 25943
mp 25821 25944 5455
mp 12084 25921 25945
imp 25100 420
imp 1325 25947
all 25948
all 25949
imp 25950 89
imp 3999 25951
imp 25952 89
imp 25953 89
all 25954
imp 25955 89
imp 25956 89
all 25957
imp 25958 89
* 263 127
s 25960
= 261 25961
imp 25962 89
all 25963
imp 25964 89
* 1 25961
+ 25966 142
= 5 25967
imp 25968 89
all 25969
imp 25970 89
imp 25971 89
imp 25965 25972
imp 25973 89
= 142 24731
imp 25975 89
all 25976
imp 25977 89
imp 25978 89
imp 24729 25979
imp 25980 89
= 127 24731
imp 25982 89
all 25983
imp 25984 89
imp 25985 89
imp 24729 25986
imp 25987 89
imp 25981 25988
imp 626 25989
all 25990
all 25991
imp 25992 89
imp 25974 25993
imp 25994 89
imp 25995 89
all 25996
imp 20371 901
imp 250 25998
all 25999
= 8 490
imp 26001 89
all 26002
imp 26003 89
imp 26004 959
imp 250 26005
all 26006
* 570 142
s 26008
= 184 26009
imp 26010 89
all 26011
imp 26012 89
* 1 26009
+ 26014 17
= 5 26015
imp 26016 89
all 26017
imp 26018 89
imp 26019 89
imp 26013 26020
imp 26021 89
= 262 981
imp 26023 89
all 26024
imp 26025 89
imp 26026 89
imp 979 26027
imp 26028 89
imp 26029 995
imp 1325 26030
all 26031
all 26032
imp 26033 89
imp 26022 26034
imp 26035 89
imp 26036 89
all 26037
imp 26038 89
imp 811 26039
imp 26007 26040
imp 324 26041
imp 811 857
imp 250 26043
all 26044
= 5 25642
imp 26046 89
all 26047
imp 26048 89
imp 26049 89
imp 25640 26050
imp 26051 89
= 490 1058
imp 26053 89
all 26054
imp 26055 89
imp 26056 89
imp 1056 26057
imp 26058 89
= 127 1058
imp 26060 89
all 26061
imp 26062 89
imp 26063 89
imp 1056 26064
imp 26065 89
imp 26059 26066
imp 973 26067
all 26068
all 26069
imp 26070 89
imp 26052 26071
imp 26072 89
imp 26073 89
all 26074
imp 26075 89
imp 853 26076
imp 26045 26077
imp 849 26078
all 26079
spec 1011 1 5455
spec 1010 5 26081
spec 26080 127 26082
spec 26042 17 26083
mp 689 26084 5455
mp 26000 26085 5455
= 25830 17
imp 26087 89
all 26088
imp 26089 89
= 128 12610
imp 26091 89
all 26092
imp 26093 89
+ 575 142
= 143 26095
imp 26096 89
all 26097
imp 26098 89
+ 26095 1
= 26100 5
imp 26101 89
all 26102
imp 26103 89
imp 26104 1021
imp 26099 26105
spec 12087 25816 12088
spec 26106 5 26107
+ 17 262
= 26109 25816
spec 26092 262 5455
spec 19191 262 19192
mp 26110 26111 26112
intro 26113
mp 26094 26108 26114
mp 26090 26115 5455
mp 132 26086 26116
imp 25123 420
imp 1512 26118
all 26119
all 26120
imp 26121 89
imp 3114 26122
imp 26123 89
imp 26124 89
all 26125
imp 26126 89
imp 26127 89
all 26128
imp 26129 89
spec 26128 1 5455
imp 1098 25988
imp 626 26132
all 26133
all 26134
imp 26135 89
imp 25974 26136
imp 26137 89
spec 25954 17 5455
mp 25974 5455 5455
= 262 25028
imp 26141 89
all 26142
imp 26143 89
imp 26144 89
imp 25026 26145
imp 26146 89
= 142 25028
imp 26148 89
all 26149
imp 26150 89
imp 26151 89
imp 25026 26152
imp 26153 89
imp 26147 26154
imp 18199 26155
= 262 1058
imp 26157 89
all 26158
imp 26159 89
imp 26160 89
imp 1056 26161
imp 26162 89
imp 26059 26163
imp 1512 26164
all 26165
spec 26166 5 5455
spec 26156 1 26167
mp 626 26168 5455
* 283 1089
s 26170
= 7 26171
imp 26172 89
all 26173
imp 26174 89
* 1 26171
+ 26176 5
= 1426 26177
imp 26178 89
all 26179
imp 26180 89
imp 26181 89
imp 26175 26182
imp 26183 89
imp 26184 26147
imp 18199 26185
imp 25123 26059
imp 1512 26187
all 26188
spec 26189 5 5455
spec 26186 1 26190
mp 626 26191 5455
mp 1098 26192 5455
mp 25981 26169 26193
intro 26194
intro 26195
gen 26196
gen 26197
mp 26135 26140 26198
intro 26199
mp 26138 26139 26200
intro 26201
mp 25956 26131 26202
intro 26203
intro 26204
mp 25992 5455 5455
intro 26206
intro 26207
mp 25994 5455 26208
intro 26209
dne 26210
mp 25992 26205 26211
intro 26212
intro 26140
intro 26214
mp 25994 5455 26215
intro 26216
dne 26217
mp 25974 26213 26218
intro 26219
mp 25995 26220 5455
mp 26130 5455 26221
intro 26222
gen 26223
mp 25997 26117 26224
intro 26225
dne 26226
mp 25959 5455 26227
intro 26228
gen 26229
mp 25864 25946 26230
intro 26231
dne 26232
intro 26233
mp 25821 5455 5455
intro 26235
intro 26236
mp 25823 5455 26237
intro 26238
dne 26239
mp 25821 26234 26240
intro 26241
mp 25815 5455 5455
intro 26243
intro 26244
mp 25823 5455 26245
intro 26246
dne 26247
mp 25815 26242 26248
intro 26249
mp 25824 5455 5455
intro 26251
intro 26252
mp 25826 5455 26253
intro 26254
dne 26255
mp 25824 26250 26256
intro 26257
mp 250 5455 5455
intro 26259
intro 26260
mp 25826 5455 26261
intro 26262
dne 26263
mp 250 26258 26264
intro 26265
mp 25827 26266 5455
mp 25858 5455 26267
intro 26268
gen 26269
mp 25829 25845 26270
intro 26271
dne 26272
gen 26273
gen 26274
gen 26275
gen 26276
mp 1082 25812 26277
intro 26278
imp 1065 25988
imp 2132 26280
all 26281
all 26282
imp 26283 89
all 26284
imp 26285 89
imp 811 26286
all 26287
spec 26287 5 5455
mp 17414 26289 17440
intro 26290
= 184 260
imp 26292 89
all 26293
imp 26294 89
imp 26295 26280
all 26296
all 26297
imp 26298 89
all 26299
imp 26300 89
imp 364 26301
imp 26287 26302
all 26303
= 2 17
imp 26305 89
all 26306
imp 26307 89
imp 489 1037
all 26309
all 26310
imp 26311 89
all 26312
imp 26313 89
imp 26308 26314
ind 26287
= 0 413
imp 26317 89
all 26318
imp 26319 89
imp 26320 89
imp 411 26321
imp 26322 89
imp 24738 26323
imp 489 26324
all 26325
all 26326
spec 26312 0 5455
= 184 17
imp 26329 89
all 26330
imp 26331 89
spec 196 5 5455
= 284 0
imp 26334 89
all 26335
imp 26336 89
imp 112 17549
imp 26337 26338
= 261 17
imp 26340 89
all 26341
imp 26342 89
= 261 5
imp 26344 89
all 26345
imp 26346 89
imp 123 26347
imp 26343 26348
all 26349
spec 140 6 5455
spec 26350 0 26351
spec 26339 5 26352
mp 489 26353 5455
spec 112 5 5455
mp 26308 26354 26355
mp 26332 26333 26356
intro 26357
dne 26358
intro 26359
intro 26360
gen 26361
gen 26362
mp 26327 26328 26363
intro 26364
intro 26365
mp 26315 26316 26366
mp 811 5455 5455
= 184 263
imp 26369 89
all 26370
imp 26371 89
imp 1098 995
imp 26372 26373
all 26374
all 26375
imp 26376 89
all 26377
imp 26378 89
imp 25035 89
all 26380
imp 1065 89
all 26382
imp 26383 89
= 1089 413
imp 26385 89
all 26386
imp 26387 89
imp 26388 89
imp 411 26389
imp 26390 89
imp 26391 89
all 26392
imp 26393 89
all 26394
spec 568 262 5455
spec 26395 142 26396
spec 26384 5 26397
imp 25100 26066
imp 574 26399
all 26400
all 26401
imp 26402 89
all 26403
imp 26404 89
* 260 262
s 26406
= 184 26407
imp 26408 89
all 26409
imp 26410 89
* 1 26407
+ 26412 17
= 5 26413
imp 26414 89
all 26415
imp 26416 89
imp 26417 89
imp 26411 26418
imp 26419 89
imp 26163 26066
imp 701 26421
all 26422
all 26423
imp 26424 89
imp 26420 26425
imp 26426 89
imp 26427 89
all 26428
imp 20371 2183
imp 250 26430
all 26431
* 263 490
s 26433
= 184 26434
imp 26435 89
all 26436
imp 26437 89
* 1 26434
+ 26439 17
= 5 26440
imp 26441 89
all 26442
imp 26443 89
imp 26444 89
imp 26438 26445
imp 26446 89
= 490 1091
imp 26448 89
all 26449
imp 26450 89
imp 26451 89
imp 1088 26452
imp 26453 89
= 127 1091
imp 26455 89
all 26456
imp 26457 89
imp 26458 89
imp 1088 26459
imp 26460 89
imp 26454 26461
imp 626 26462
all 26463
all 26464
imp 26465 89
imp 26447 26466
imp 26467 89
imp 26468 89
all 26469
imp 26470 89
imp 20371 26471
imp 26432 26472
imp 2905 26473
imp 811 2561
imp 250 26475
all 26476
= 5 25614
imp 26478 89
all 26479
imp 26480 89
imp 26481 89
imp 25613 26482
imp 26483 89
= 575 25093
imp 26485 89
all 26486
imp 26487 89
imp 26488 89
imp 25091 26489
imp 26490 89
= 127 25093
imp 26492 89
all 26493
imp 26494 89
imp 26495 89
imp 25091 26496
imp 26497 89
imp 26491 26498
imp 973 26499
all 26500
all 26501
imp 26502 89
imp 26484 26503
imp 26504 89
imp 26505 89
all 26506
imp 26507 89
imp 26004 26508
imp 26477 26509
imp 3917 26510
all 26511
= 627 981
imp 26513 89
all 26514
imp 26515 89
imp 26516 89
imp 979 26517
imp 26518 89
imp 26519 995
imp 973 26520
all 26521
all 26522
imp 26523 89
imp 969 26524
imp 26525 89
imp 26526 89
all 26527
imp 26528 89
imp 811 26529
imp 962 26530
imp 324 26531
all 26532
all 26533
spec 1011 5 5455
spec 26534 127 26535
spec 26512 17 26536
spec 26474 1 26537
mp 849 26538 5455
= 8 575
imp 26540 89
all 26541
imp 26542 89
imp 26543 2183
imp 250 26544
spec 26545 1 5455
mp 250 26546 5455
= 143 490
imp 26548 89
all 26549
imp 26550 89
imp 12084 123
imp 17520 26552
spec 140 1 5455
spec 139 127 26554
spec 26553 262 26555
mp 853 26556 5455
mp 26551 26557 5455
mp 26004 26547 26558
intro 26559
intro 26560
gen 26561
mp 860 26539 26562
= 2293 142
imp 26564 89
all 26565
imp 26566 89
imp 25896 123
imp 25240 26568
spec 139 490 26554
spec 26569 127 26570
* 260 575
s 26572
= 7 26573
imp 26574 89
all 26575
imp 26576 89
* 1 26573
+ 26578 5
= 627 26579
imp 26580 89
all 26581
imp 26582 89
imp 26583 89
imp 26577 26584
imp 26585 89
= 8 627
imp 26587 89
all 26588
imp 26589 89
imp 26586 26590
= 8 1089
imp 26592 89
all 26593
imp 26594 89
imp 1098 26595
all 26596
= 8 1426
imp 26598 89
all 26599
imp 26600 89
imp 25602 26601
all 26602
all 26603
spec 1016 490 5455
spec 26604 262 26605
spec 26597 17 26606
spec 26591 1 26607
mp 25035 26608 5455
mp 26543 26571 26609
mp 26567 26610 5455
mp 853 26563 26611
imp 25123 26461
imp 22170 26613
all 26614
all 26615
imp 26616 89
all 26617
imp 26618 89
spec 26617 1 5455
= 5 262
imp 26621 89
= 284 575
imp 26623 89
all 26624
imp 26625 89
= 490 25740
imp 26627 89
all 26628
imp 26629 89
imp 26630 89
imp 25739 26631
imp 26632 89
= 142 25740
imp 26634 89
all 26635
imp 26636 89
imp 26637 89
imp 25739 26638
imp 26639 89
imp 26633 26640
imp 26626 26641
= 262 25093
imp 26643 89
all 26644
imp 26645 89
imp 26646 89
imp 25091 26647
imp 26648 89
imp 26491 26649
imp 1325 26650
all 26651
spec 26652 5 5455
spec 26642 1 26653
mp 701 26654 5455
* 283 1426
s 26656
= 7 26657
imp 26658 89
all 26659
imp 26660 89
* 1 26657
+ 26662 5
= 1799 26663
imp 26664 89
all 26665
imp 26666 89
imp 26667 89
imp 26661 26668
imp 26669 89
imp 26670 26633
imp 26626 26671
imp 25147 26491
imp 1325 26673
all 26674
spec 26675 5 5455
spec 26672 1 26676
mp 701 26677 5455
mp 25100 26678 5455
mp 26163 26655 26679
intro 26680
spec 25242 262 25243
spec 24656 262 24657
mp 574 26683 5455
mp 17525 26682 26684
mp 26622 26685 5455
mp 701 26681 26686
mp 26066 5455 26687
intro 26688
* 6 627
s 26690
= 184 26691
imp 26692 89
all 26693
imp 26694 89
* 1 26691
+ 26696 17
= 142 26697
imp 26698 89
all 26699
imp 26700 89
imp 26701 89
imp 26695 26702
imp 26703 89
subst 1232 5 262 5455 11027
* 570 1089
s 26706
= 7 26707
imp 26708 89
all 26709
imp 26710 89
* 1 26707
+ 26712 5
= 1426 26713
imp 26714 89
all 26715
imp 26716 89
imp 26717 89
imp 26711 26718
imp 26719 89
* 1516 627
s 26721
= 7 26722
imp 26723 89
all 26724
imp 26725 89
* 1 26722
+ 26727 5
= 142 26728
imp 26729 89
all 26730
imp 26731 89
imp 26732 89
imp 26726 26733
imp 26734 89
= 261 26707
imp 26736 89
all 26737
imp 26738 89
+ 26712 142
= 1426 26740
imp 26741 89
all 26742
imp 26743 89
imp 26744 89
imp 26739 26745
imp 26746 89
* 1516 1426
s 26748
= 3987 26749
imp 26750 89
all 26751
imp 26752 89
* 1 26749
+ 26754 262
= 1799 26755
imp 26756 89
all 26757
imp 26758 89
imp 26759 89
imp 26753 26760
imp 26761 89
= 7 26749
imp 26763 89
all 26764
imp 26765 89
+ 26754 5
= 1799 26767
imp 26768 89
all 26769
imp 26770 89
imp 26771 89
imp 26766 26772
imp 26773 89
imp 26774 4023
imp 26762 26775
* 2874 1799
s 26777
= 184 26778
imp 26779 89
all 26780
imp 26781 89
* 1 26778
+ 26783 17
= 2299 26784
imp 26785 89
all 26786
imp 26787 89
imp 26788 89
imp 26782 26789
imp 26790 89
= 7 26778
imp 26792 89
all 26793
imp 26794 89
+ 26783 5
= 2299 26796
imp 26797 89
all 26798
imp 26799 89
imp 26800 89
imp 26795 26801
imp 26802 89
imp 26803 119
imp 26791 26804
all 26805
* 283 2299
s 26807
= 184 26808
imp 26809 89
all 26810
imp 26811 89
* 1 26808
+ 26813 17
= 2655 26814
imp 26815 89
all 26816
imp 26817 89
imp 26818 89
imp 26812 26819
imp 26820 89
= 7 26808
imp 26822 89
all 26823
imp 26824 89
+ 26813 5
= 2655 26826
imp 26827 89
all 26828
imp 26829 89
imp 26830 89
imp 26825 26831
imp 26832 89
imp 26833 119
imp 26821 26834
all 26835
all 26836
= 2728 442
imp 26838 89
all 26839
imp 26840 89
imp 26841 89
imp 440 26842
imp 26843 89
= 2728 454
imp 26845 89
all 26846
imp 26847 89
imp 26848 89
imp 453 26849
imp 26850 89
imp 26851 119
imp 26844 26852
all 26853
all 26854
all 26855
spec 467 1089 5455
spec 26856 627 26857
spec 26837 262 26858
spec 26806 127 26859
spec 26776 1 26860
mp 26747 26861 5455
mp 26720 26862 5455
subst 26735 127 1 26863 5455
intro 26864
* 6 1426
s 26866
= 184 26867
imp 26868 89
all 26869
imp 26870 89
* 1 26867
+ 26872 17
= 1799 26873
imp 26874 89
all 26875
imp 26876 89
imp 26877 89
imp 26871 26878
imp 26879 89
refl 262
law 26881
subst 2562 262 5 26705 26882
subst 26880 5 262 26883 5455
mp 26720 26865 26884
subst 26704 262 5 26705 26885
mp 26066 5455 26886
intro 26887
mp 26622 26689 26888
intro 26889
dne 26890
intro 26891
intro 26892
gen 26893
gen 26894
mp 26402 26620 26895
intro 26896
intro 26897
mp 26424 5455 5455
intro 26899
intro 26900
mp 26426 5455 26901
intro 26902
dne 26903
mp 26424 26898 26904
intro 26905
mp 26420 5455 5455
intro 26907
intro 26908
mp 26426 5455 26909
intro 26910
dne 26911
mp 26420 26906 26912
intro 26913
mp 26427 26914 5455
mp 26619 5455 26915
intro 26916
gen 26917
mp 26429 26612 26918
intro 26919
dne 26920
mp 26405 5455 26921
intro 26922
gen 26923
mp 26381 26398 26924
intro 26925
dne 26926
mp 26379 5455 26927
intro 26928
gen 26929
mp 26285 26368 26930
intro 26931
dne 26932
intro 26933
= 25 183
imp 26935 89
all 26936
imp 26937 89
imp 201 123
imp 26938 26939
spec 139 208 26554
spec 26940 17 26941
spec 117 1 5455
mp 117 26942 26943
mp 364 26944 5455
mp 811 26934 26945
intro 26946
intro 26947
gen 26948
mp 26304 26367 26949
mp 26288 26291 26950
intro 26951
intro 26952
intro 26953
gen 26954
gen 26955
gen 26956
gen 26957
mp 1050 26279 26958
intro 26959
mp 417 5455 5455
intro 26961
intro 26962
mp 419 5455 26963
intro 26964
dne 26965
+ 5 412
= 26967 142
spec 17518 412 5455
* 5 436
+ 17 26970
= 26971 1
refl 142
law 26973
subst 11661 142 413 5455 26974
spec 18028 412 18029
subst 26972 413 142 26975 26976
mp 26968 26969 26977
intro 26978
mp 17520 5455 26979
intro 26980
gen 26981
mp 416 26966 26982
intro 26983
dne 26984
intro 26985
gen 26986
gen 26987
gen 26988
gen 26989
mp 1017 26960 26990
intro 26991
* 6 262
s 26993
* 26994 1
* 26407 17
s 26996
= 26995 26997
imp 26998 89
all 26999
imp 27000 89
imp 328 27001
all 27002
imp 27003 89
all 27004
imp 219 857
imp 250 27006
all 27007
* 6 490
s 27009
* 27010 1
* 25022 17
s 27012
= 27011 27013
imp 27014 89
all 27015
imp 27016 89
imp 364 27017
all 27018
imp 27019 89
all 27020
imp 27021 89
imp 27008 27022
imp 849 27023
spec 921 17 5455
spec 27024 5 27025
mp 324 27026 5455
mp 962 27027 5455
= 284 26407
imp 27029 89
all 27030
imp 27031 89
+ 26412 127
= 5 27033
imp 27034 89
all 27035
imp 27036 89
imp 27037 89
imp 27032 27038
imp 27039 89
imp 1065 26066
imp 701 27041
all 27042
all 27043
imp 27044 89
imp 27040 27045
imp 27046 89
imp 27047 89
all 27048
imp 27049 89
* 436 5
s 27051
* 435 262
+ 27053 17
* 27052 27054
+ 262 27055
= 27056 442
imp 27057 89
all 27058
imp 27059 89
imp 27060 89
imp 440 27061
imp 27062 89
* 26434 127
s 27064
* 26433 575
+ 27066 142
* 27065 27067
+ 575 27068
= 27069 981
imp 27070 89
all 27071
imp 27072 89
imp 27073 89
imp 979 27074
imp 27075 89
imp 988 27076
imp 973 27077
all 27078
all 27079
imp 27080 89
imp 27063 27081
imp 27082 89
s 421
* 406 142
+ 27085 5
* 27084 27086
+ 142 27087
spec 27048 27088 5455
= 25 435
imp 27090 89
all 27091
imp 27092 89
imp 136 24655
spec 190 5 5455
spec 27094 406 27095
= 143 435
imp 27097 89
all 27098
imp 27099 89
imp 12084 136
imp 20561 27101
imp 123 1021
imp 1729 27103
all 27104
spec 140 5 5455
spec 27105 127 27106
spec 27102 406 27107
mp 17434 27108 5455
+ 24911 1
= 27110 435
imp 27111 89
all 27112
imp 27113 89
= 143 24911
imp 27115 89
all 27116
imp 27117 89
* 51 262
= 1419 27119
imp 27120 89
all 27121
imp 27122 89
+ 27119 1
= 27124 5
imp 27125 89
all 27126
imp 27127 89
imp 27128 12084
imp 27123 27129
imp 123 25871
imp 20419 27131
all 27132
spec 140 127 5455
spec 27133 11049 27134
spec 27130 406 27135
= 127 11049
spec 19773 11049 19774
= 1 24911
refl 11049
law 27140
subst 27139 11049 127 8594 27141
mp 27137 27138 27142
mp 27118 27136 27143
= 143 142
imp 27145 89
all 27146
imp 27147 89
= 246 283
imp 27149 89
all 27150
imp 27151 89
= 246 260
imp 27153 89
all 27154
imp 27155 89
= 27124 268
imp 27157 89
all 27158
imp 27159 89
imp 12084 27160
imp 27156 27161
= 246 263
imp 27163 89
all 27164
imp 27165 89
+ 11047 1
= 27167 647
imp 27168 89
all 27169
imp 27170 89
imp 123 27171
imp 27166 27172
all 27173
= 27167 163
imp 27175 89
all 27176
imp 27177 89
imp 123 27178
imp 324 27179
all 27180
all 27181
spec 172 51 5455
spec 27182 183 27183
spec 27174 127 27184
spec 27162 127 27185
spec 545 17 5455
mp 27152 27186 27187
spec 107 127 5455
mp 27148 27188 27189
mp 27114 27144 27190
mp 27100 27109 27191
mp 27093 27096 27192
mp 440 5455 27193
* 1 27086
+ 27195 142
* 27196 407
+ 27197 5
= 27088 27198
spec 27058 27196 5455
s 936
* 27201 27054
+ 262 27202
* 1 27054
+ 27204 262
* 27205 436
+ 27206 17
= 27203 27207
* 26407 1
s 27209
* 26406 490
+ 27211 5
* 27210 27212
+ 490 27213
* 1 27212
+ 27215 490
* 27216 26407
+ 27217 5
= 27214 27218
all 27219
* 26434 1
s 27221
* 26433 17
+ 27223 5
* 27222 27224
+ 17 27225
* 1 27224
+ 27227 17
* 27228 26434
+ 27229 5
= 27226 27230
all 27231
all 27232
spec 934 406 5455
spec 27233 142 27234
spec 27220 5 27235
spec 27208 1 27236
mp 27199 27200 27237
intro 27238
mp 27060 27194 27239
intro 27240
mp 27063 5455 27241
* 975 1
= 27243 27068
imp 27244 89
all 27245
imp 27246 89
* 25577 1
= 27248 5
imp 27249 89
all 27250
imp 27251 89
+ 627 5
= 27253 25614
imp 27254 89
all 27255
imp 27256 89
imp 27257 89
imp 25613 27258
imp 27259 89
imp 27252 27260
imp 25621 27261
+ 27211 127
* 26997 27263
= 184 25623
imp 27265 89
all 27266
imp 27267 89
+ 25628 17
= 1089 27269
imp 27270 89
all 27271
imp 27272 89
imp 27273 89
imp 27268 27274
imp 27275 89
* 25623 1
= 27277 5
imp 27278 89
all 27279
imp 27280 89
+ 1089 5
= 27282 27269
imp 27283 89
all 27284
imp 27285 89
imp 27286 89
imp 27268 27287
imp 27288 89
imp 27281 27289
imp 27276 27290
all 27291
= 184 26171
imp 27293 89
all 27294
imp 27295 89
+ 26176 17
= 1426 27297
imp 27298 89
all 27299
imp 27300 89
imp 27301 89
imp 27296 27302
imp 27303 89
* 26171 1
= 27305 5
imp 27306 89
all 27307
imp 27308 89
+ 1426 5
= 27310 27297
imp 27311 89
all 27312
imp 27313 89
imp 27314 89
imp 27296 27315
imp 27316 89
imp 27309 27317
imp 27304 27318
all 27319
all 27320
= 1799 442
imp 27322 89
all 27323
imp 27324 89
imp 27325 89
imp 440 27326
imp 27327 89
+ 1799 5
= 27329 442
imp 27330 89
all 27331
imp 27332 89
imp 27333 89
imp 440 27334
imp 27335 89
imp 940 27336
imp 27328 27337
all 27338
all 27339
all 27340
spec 954 490 5455
spec 27341 262 27342
spec 27321 5 27343
spec 27292 1 27344
spec 27262 27264 27345
mp 988 27346 5455
= 27243 27065
imp 27348 89
all 27349
imp 27350 89
* 570 575
s 27352
* 27353 142
s 27354
= 27248 27355
imp 27356 89
all 27357
imp 27358 89
* 27355 5
= 27248 27360
imp 27361 89
all 27362
imp 27363 89
imp 27359 27364
= 27277 17
imp 27366 89
all 27367
imp 27368 89
= 27277 69
imp 27370 89
all 27371
imp 27372 89
imp 27369 27373
all 27374
spec 799 26994 5455
spec 27375 26997 27376
spec 27365 27263 27377
* 6 575
s 27379
* 27380 1
= 27381 27355
imp 27382 89
all 27383
imp 27384 89
imp 2909 27385
spec 27386 5 5455
mp 973 27387 5455
mp 27351 27378 27388
mp 27247 27347 27389
intro 27390
intro 27391
gen 27392
gen 27393
mp 27080 27242 27394
intro 27395
mp 27083 27089 27396
intro 27397
mp 27050 5455 27398
intro 27399
gen 27400
mp 27005 27028 27401
intro 27402
dne 27403
intro 27404
intro 27405
intro 27406
gen 27407
gen 27408
gen 27409
gen 27410
mp 1012 26992 27411
intro 27412
mp 440 5455 5455
intro 27414
intro 27415
mp 448 5455 27416
intro 27417
dne 27418
mp 440 5455 27419
mp 446 5455 5455
intro 27421
intro 27422
mp 448 5455 27423
intro 27424
dne 27425
= 15679 27033
imp 27427 89
all 27428
imp 27429 89
= 27209 17
imp 27431 89
all 27432
+ 575 127
+ 26439 142
= 27434 27435
imp 27436 89
all 27437
imp 27438 89
* 8 26407
+ 27440 127
= 15679 27441
spec 27437 8 5455
* 18 26434
+ 27444 142
= 19190 27445
* 5 26407
+ 27447 127
refl 490
law 27449
subst 2286 490 27448 5455 27450
* 17 26434
+ 27452 142
+ 27453 1
= 27454 27445
* 26434 5
= 1 27456
refl 27209
law 27458
subst 27457 27209 17 5455 27459
subst 1312 17 27209 27460 11312
+ 27453 27456
= 27462 1
* 1 13475
+ 739 127
+ 13483 27465
+ 5 27466
+ 12344 27467
+ 27464 27468
+ 1 27469
= 1 27445
= 27445 1
+ 13483 739
+ 5 27473
+ 12344 27474
+ 27464 27475
+ 1 27476
+ 27477 127
* 5 13485
+ 13486 13532
+ 17 27480
+ 491 27481
+ 27479 27482
+ 5 27483
+ 27484 142
= 27485 1
+ 27476 127
+ 1 27487
+ 27483 142
+ 5 27489
= 27490 8
= 27489 1
+ 27475 127
+ 27464 27493
+ 27482 142
+ 27479 27495
+ 27479 1
= 27496 27497
= 27495 1
+ 27474 127
+ 12344 27500
+ 27481 142
+ 491 27502
+ 491 1
= 27503 27504
= 27502 1
+ 27473 127
+ 5 27507
+ 27480 142
+ 17 27509
= 27510 25
+ 27480 1
+ 13532 1
+ 13486 27513
= 27512 27514
* 490 575
* 127 27516
+ 27517 5
+ 27518 1
+ 27517 8
= 27519 27520
all 27521
spec 23 13483 5455
spec 27522 739 27523
spec 27515 127 27524
refl 27508
law 27526
subst 27511 27507 27466 27525 27527
+ 27481 1
+ 17 27512
= 27529 27530
+ 127 8
= 174 27532
all 27533
spec 23 5 5455
spec 27534 27473 27535
spec 27531 127 27536
subst 27506 27508 27467 27528 27537
refl 27501
law 27539
subst 27505 27500 27467 27538 27540
+ 27482 1
+ 491 27529
= 27542 27543
+ 18917 5
+ 27545 1
+ 18917 8
= 27546 27547
all 27548
spec 23 12344 5455
spec 27549 27474 27550
spec 27544 127 27551
subst 27499 27501 27468 27541 27552
refl 27494
law 27554
subst 27498 27493 27468 27553 27555
+ 27483 1
+ 27479 27542
= 27557 27558
* 17 27516
+ 27560 5
+ 27561 1
+ 27560 8
= 27562 27563
all 27564
spec 23 27464 5455
spec 27565 27475 27566
spec 27559 127 27567
subst 27492 27494 27469 27556 27568
refl 27488
law 27570
subst 27491 27487 27469 27569 27571
+ 27484 1
+ 5 27557
= 27573 27574
spec 23 1 5455
spec 22 27476 27576
spec 27575 127 27577
subst 27486 27488 27470 27572 27578
= 27445 18789
= 27444 1
+ 13475 262
+ 51 27582
* 13 27583
+ 13485 490
+ 51 27585
* 19606 27586
= 27587 1
+ 27464 12344
+ 1 27589
+ 27590 27474
+ 27479 491
+ 5 27592
+ 27593 27481
= 27594 1
+ 27589 27474
+ 1 27596
+ 27592 27481
+ 5 27598
= 27599 8
+ 27592 1
+ 27479 27504
= 27601 27602
spec 27565 12344 27566
spec 27603 27474 27604
refl 27597
law 27606
subst 27600 27596 27476 27605 27607
+ 27593 1
+ 5 27601
= 27609 27610
spec 22 27589 27576
spec 27611 27474 27612
subst 27595 27597 27477 27608 27613
* 1 27583
* 5 27583
+ 27615 27616
* 5 27586
* 17 27586
+ 27618 27619
= 27620 1
+ 27590 27616
+ 27593 27619
= 27623 27609
= 27619 1
* 5 51
* 5 27582
+ 27626 27627
* 17 27585
+ 16921 27629
= 27630 1
+ 5 27627
+ 17 27629
= 27633 25
+ 13485 1
* 17 27635
+ 13486 70
= 27636 27637
* 127 8
+ 163 788
= 27639 27640
all 27641
spec 74 5 5455
spec 27642 13475 27643
spec 27638 262 27644
refl 27632
law 27646
subst 27634 27627 27473 27645 27647
+ 1 27629
= 27630 27649
refl 27628
law 27651
subst 27650 27626 5 22117 27652
subst 27631 27632 27474 27648 27653
* 17 246
+ 16921 70
= 27655 27656
spec 27642 51 27643
spec 27657 27582 27658
subst 27625 27628 27474 27654 27659
refl 27622
law 27661
subst 27624 27616 27474 27660 27662
+ 1 27619
= 27620 27664
= 27618 1
* 1 27582
+ 52 27667
* 5 27585
+ 27626 27669
= 27670 1
+ 1 27667
+ 5 27669
= 27673 8
* 5 27635
+ 27479 59
= 27675 27676
spec 74 1 5455
spec 73 13475 27678
spec 27677 262 27679
refl 27672
law 27681
subst 27674 27667 27589 27680 27682
+ 1 27669
= 27670 27684
refl 27668
law 27686
subst 27685 52 1 11945 27687
subst 27671 27672 27590 27683 27688
* 5 246
+ 27626 59
= 27690 27691
spec 73 51 27678
spec 27692 27582 27693
subst 27666 27668 27590 27689 27694
refl 27617
law 27696
subst 27665 27615 27590 27695 27697
subst 27621 27622 27591 27663 27698
* 19606 1
+ 59 70
= 27700 27701
spec 80 1 5455
spec 79 5 27703
spec 27702 27583 27704
subst 27588 27617 27591 27699 27705
subst 27588 27591 27477 27614 27706
* 13 26407
* 19606 26434
= 27709 27700
= 26434 1
+ 27582 51
+ 27585 51
= 27713 1
+ 51 262
+ 13475 27715
+ 13485 246
+ 51 27635
= 27717 27718
+ 27516 8
+ 27516 1
+ 5 27721
= 27720 27722
all 27723
spec 34 13475 5455
spec 27724 51 27725
spec 27719 262 27726
+ 13475 22440
+ 490 51
+ 13485 27729
= 27730 27635
spec 19261 51 19262
refl 27728
law 27733
subst 27731 22440 27715 27732 27734
+ 27585 1
+ 13485 1792
= 27736 27737
+ 27516 5
+ 27739 1
= 27740 27720
all 27741
spec 23 13475 5455
spec 27742 262 27743
spec 27738 51 27744
subst 27714 27728 27716 27735 27745
subst 27714 27716 27583 27727 27746
s 27582
= 1 27713
+ 27582 0
s 27750
+ 27585 0
s 27752
= 27753 208
add0 27582
law 27755
refl 27751
law 27757
subst 27754 27750 27582 27756 27758
addS 27582 0
law 27760
subst 27714 27751 27748 27759 27761
refl 27712
law 27763
subst 27749 27712 27748 27762 27764
= 26434 208
= 26433 1
* 22426 262
* 27715 490
= 27769 1
+ 262 13475
spec 19261 13475 19262
+ 27119 13475
* 51 490
+ 27774 13485
+ 1 13485
= 27775 27776
spec 56 262 5455
refl 27773
law 27779
subst 27777 27119 262 27778 27780
* 27715 1
+ 55 1469
= 27782 27783
+ 51 5
* 27785 1
+ 55 59
= 27786 27787
all 27788
spec 80 51 5455
spec 27789 142 27790
spec 27784 262 27791
subst 27770 27773 27771 27781 27792
subst 27770 27771 27582 27772 27793
= 26433 13524
= 263 1
= 1 22440
= 22440 1
+ 142 0
s 27799
= 22029 208
add0 142
law 27802
refl 27800
law 27804
subst 27801 27799 142 27803 27805
addS 142 0
law 27807
subst 27798 27800 260 27806 27808
refl 22438
law 27810
subst 27797 22438 260 27809 27811
subst 27796 22438 22426 22443 27812
refl 26406
law 27814
subst 27795 260 22426 27813 27815
subst 27767 27768 27582 27794 27816
refl 26407
law 27818
subst 27766 26406 27582 27817 27819
subst 27711 27748 27712 27765 27820
subst 27711 27712 27583 27747 27821
refl 27708
law 27823
subst 27710 26407 27583 27822 27824
= 27444 26439
refl 27440
law 27827
subst 27826 8 13 19632 27828
subst 27581 27708 27584 27825 27829
subst 27581 27584 27477 27707 27830
refl 27441
law 27832
subst 27580 27440 27477 27831 27833
subst 27472 27478 27470 27579 27834
subst 27471 27441 27470 27835 27833
+ 27467 27590
+ 13532 142
+ 13486 27838
+ 17 27839
+ 27840 27593
= 27841 1
+ 12344 27466
+ 27464 27843
+ 1 27844
+ 5 27845
+ 491 27839
+ 27479 27847
+ 5 27848
+ 17 27849
= 27850 1
+ 5 27844
+ 1 27852
+ 17 27848
+ 5 27854
= 27855 8
= 27854 1
+ 5 27843
+ 27464 27858
+ 17 27847
+ 27479 27860
= 27861 27497
+ 17 27504
+ 491 25
= 27863 27864
+ 5 128
= 27532 27866
all 27867
spec 34 5 5455
spec 27868 12344 27869
spec 27865 27466 27870
refl 27859
law 27872
subst 27862 27858 27468 27871 27873
+ 17 27497
+ 27479 25
= 27875 27876
spec 27868 27464 27869
spec 27877 27843 27878
subst 27857 27859 27469 27874 27879
refl 27853
law 27881
subst 27856 27852 27469 27880 27882
spec 27868 1 27869
spec 32 27844 27884
subst 27851 27853 27470 27883 27885
+ 27466 27590
+ 5 27887
+ 27839 27593
+ 17 27889
= 27890 25
= 27889 1
+ 12344 27465
+ 27464 27893
+ 1 27894
+ 13483 27895
+ 491 27838
+ 27479 27897
+ 5 27898
+ 13486 27899
= 27900 1
+ 13483 27894
+ 1 27902
+ 13486 27898
+ 5 27904
= 27905 8
= 27904 1
+ 13483 27893
+ 27464 27908
+ 13486 27897
+ 27479 27910
= 27911 27497
+ 13486 27504
+ 13486 1
+ 491 27914
= 27913 27915
+ 27517 1
+ 5 27917
= 27520 27918
all 27919
spec 34 13483 5455
spec 27920 12344 27921
spec 27916 27465 27922
refl 27909
law 27924
subst 27912 27908 27843 27923 27925
+ 13486 27497
+ 27479 27914
= 27927 27928
spec 27920 27464 27921
spec 27929 27893 27930
subst 27907 27909 27844 27926 27931
refl 27903
law 27933
subst 27906 27902 27844 27932 27934
+ 13486 8
+ 5 27914
= 27936 27937
spec 27920 1 27921
spec 27938 27894 27939
subst 27901 27903 27845 27935 27940
+ 27465 27590
+ 13483 27942
+ 27838 27593
+ 13486 27944
= 27945 27914
= 27944 1
+ 12344 127
+ 27464 27948
+ 1 27949
+ 739 27950
+ 491 142
+ 27479 27952
+ 5 27953
+ 13532 27954
= 27955 1
+ 739 27949
+ 1 27957
+ 13532 27953
+ 5 27959
= 27960 8
= 27959 1
+ 739 27948
+ 27464 27963
+ 13532 27952
+ 27479 27965
= 27966 27497
+ 13532 27504
+ 491 27513
= 27968 27969
+ 18845 8
+ 18845 1
+ 5 27972
= 27971 27973
all 27974
spec 34 739 5455
spec 27975 12344 27976
spec 27970 127 27977
refl 27964
law 27979
subst 27967 27963 27893 27978 27980
+ 13532 27497
+ 27479 27513
= 27982 27983
spec 27975 27464 27976
spec 27984 27948 27985
subst 27962 27964 27894 27981 27986
refl 27958
law 27988
subst 27961 27957 27894 27987 27989
+ 13532 8
+ 5 27513
= 27991 27992
spec 27975 1 27976
spec 27993 27949 27994
subst 27956 27958 27895 27990 27995
+ 127 27590
+ 739 27997
+ 142 27593
+ 13532 27999
= 28000 27513
= 27999 1
+ 127 27589
+ 1 28003
+ 142 27592
+ 5 28005
= 28006 8
= 28005 1
+ 127 12344
+ 27464 28009
+ 142 491
+ 27479 28011
= 28012 27497
spec 18790 12344 18791
refl 28010
law 28015
subst 28013 28009 27948 28014 28016
+ 142 27497
+ 27479 143
= 28018 28019
+ 262 8
+ 5 1419
= 28021 28022
all 28023
spec 34 127 5455
spec 28024 27464 28025
spec 28020 12344 28026
subst 28008 28010 27949 28017 28027
refl 28004
law 28029
subst 28007 28003 27949 28028 28030
spec 28024 1 28025
spec 22433 27589 28032
subst 28002 28004 27950 28031 28033
refl 27998
law 28035
subst 28001 27997 27950 28034 28036
+ 27838 1
+ 13532 143
= 28038 28039
+ 18845 5
+ 28041 1
= 28042 27971
all 28043
spec 23 739 5455
spec 28044 127 28045
spec 28040 27590 28046
subst 27947 27998 27951 28037 28047
subst 27947 27951 27895 27996 28048
refl 27943
law 28050
subst 27946 27942 27895 28049 28051
+ 27839 1
+ 13486 28038
= 28053 28054
spec 27522 27465 27523
spec 28055 27590 28056
subst 27892 27943 27896 28052 28057
subst 27892 27896 27845 27941 28058
refl 27888
law 28060
subst 27891 27887 27845 28059 28061
+ 27840 1
+ 17 28053
= 28063 28064
spec 27534 27466 27535
spec 28065 27590 28066
subst 27842 27888 27846 28062 28067
subst 27842 27846 27470 27886 28068
+ 27467 27209
+ 27840 27456
= 28071 28063
= 27456 1
* 27583 1
* 27586 5
= 28075 1
* 27582 1
+ 55 28077
* 27585 5
+ 471 28079
= 28080 1
+ 1 28077
+ 5 28079
= 28083 8
= 28079 1
+ 21608 1469
* 13485 5
+ 28087 6861
= 28088 1
+ 27464 1469
+ 27479 6861
= 28091 27497
spec 13525 1 13526
refl 28090
law 28094
subst 28092 1469 12344 28093 28095
= 28088 19922
= 28087 1
* 142 12344
* 262 491
= 28100 1
* 8229 262
* 739 1
* 5 1469
= 28103 28104
spec 85 142 16400
spec 28105 262 28106
* 1202 262
* 2012 490
= 28109 13524
spec 12345 1 12346
refl 28108
law 28112
subst 28110 1202 8229 28111 28113
= 1 28109
spec 13617 1 13618
spec 16449 262 28116
subst 28115 28108 28099 28117 28113
subst 28101 28108 28102 28114 28118
subst 28101 28102 27464 28107 28119
* 262 6861
= 28121 1469
refl 21609
law 28123
subst 28122 1469 12344 28093 28124
spec 13676 1 13677
subst 28098 21609 28099 28125 28126
subst 28098 28099 27464 28120 28127
refl 28086
law 28129
subst 28097 21608 27464 28128 28130
subst 28089 28090 27589 28096 28131
* 27585 1
+ 13674 1841
= 28133 28134
* 27739 1
* 27516 1
+ 28137 59
= 28136 28138
all 28139
spec 80 13475 5455
spec 28140 262 28141
spec 28135 1 28142
subst 28085 28086 27589 28132 28143
refl 28082
law 28145
subst 28084 28077 27589 28144 28146
+ 1 28079
= 28080 28148
refl 28078
law 28150
subst 28149 55 1 6718 28151
subst 28081 28082 27590 28147 28152
* 27586 1
+ 55 28133
= 28154 28155
spec 27789 27582 27790
spec 28156 1 28157
subst 28076 28078 27590 28153 28158
= 27456 64
subst 28160 26407 27583 27822 27459
subst 28073 28074 27590 28159 28161
refl 28070
law 28163
subst 28072 27209 27590 28162 28164
+ 1 27456
= 27462 28166
= 27453 1
= 27453 18789
= 27452 1
= 27452 70
refl 27447
law 28172
subst 28171 26407 27583 27822 28173
subst 28170 27616 27474 27660 28174
refl 27448
law 28176
subst 28169 27447 27474 28175 28177
subst 28168 27500 27467 27538 28178
+ 27448 27209
refl 28180
law 28181
subst 28167 27448 27467 28179 28182
subst 27463 28070 27837 28165 28183
subst 27463 27837 27470 28069 28184
subst 27463 27470 27441 27836 28185
subst 27455 27209 17 27461 28186
subst 27446 27448 490 27451 28187
mp 27442 27443 28188
intro 28189
mp 27439 5455 28190
intro 28191
gen 28192
mp 27433 5455 28193
intro 28194
dne 28195
mp 27430 5455 28196
intro 28197
gen 28198
mp 445 27426 28199
intro 28200
dne 28201
mp 945 27420 28202
intro 28203
intro 28204
intro 28205
gen 28206
gen 28207
gen 28208
gen 28209
gen 28210
mp 955 27413 28211
intro 28212
* 705 290
+ 127 28214
= 28215 1
* 127 127
* 17 28217
* 1 28218
+ 17 2203
+ 5 28220
+ 28219 28221
+ 16391 28222
+ 16382 28223
+ 64 28224
* 5 290
+ 28226 127
* 28227 260
+ 28228 17
= 1 28229
= 28229 1
+ 28219 28220
+ 16391 28232
+ 16382 28233
+ 64 28234
+ 28235 5
* 5 2198
* 142 142
* 127 28238
* 5 28239
+ 127 6719
+ 28240 28241
+ 16393 28242
+ 28237 28243
+ 11508 28244
+ 28245 17
= 28246 1
+ 28234 5
+ 64 28248
+ 28244 17
+ 11508 28250
+ 11508 1
= 28251 28252
= 28250 1
+ 28233 5
+ 16382 28255
+ 28243 17
+ 28237 28257
+ 28237 1
= 28258 28259
= 28257 1
+ 28232 5
+ 16391 28262
+ 28242 17
+ 16393 28264
+ 16393 1
= 28265 28266
= 28264 1
+ 28220 5
+ 28219 28269
+ 28241 17
+ 28240 28271
+ 28240 1
= 28272 28273
= 28271 1
+ 5 2203
+ 17 28276
+ 127 25
+ 17 128
= 28278 28279
spec 22434 5 22435
spec 28280 2203 28281
+ 2203 5
+ 17 28283
+ 6719 17
+ 127 28285
= 28286 128
+ 6719 1
+ 1 6719
= 28288 28289
spec 15 2203 5455
spec 28290 5 28291
refl 28284
law 28293
subst 28287 28283 28276 28292 28294
+ 28241 1
+ 127 28288
= 28296 28297
spec 22451 2203 22452
spec 28298 5 28299
subst 28275 28284 28277 28295 28300
subst 28275 28277 28221 28282 28301
refl 28270
law 28303
subst 28274 28269 28221 28302 28304
+ 28242 1
+ 28240 28296
= 28306 28307
* 262 262
* 142 28309
* 17 28310
+ 28311 5
+ 28312 1
+ 28311 8
= 28313 28314
all 28315
spec 23 28219 5455
spec 28316 28220 28317
spec 28308 5 28318
subst 28268 28270 28222 28305 28319
refl 28263
law 28321
subst 28267 28262 28222 28320 28322
+ 28243 1
+ 16393 28306
= 28324 28325
+ 13476 5
+ 28327 1
+ 13476 8
= 28328 28329
all 28330
spec 23 16391 5455
spec 28331 28232 28332
spec 28326 5 28333
subst 28261 28263 28223 28323 28334
refl 28256
law 28336
subst 28260 28255 28223 28335 28337
+ 28244 1
+ 28237 28324
= 28339 28340
* 17 1124
+ 28342 5
+ 28343 1
+ 28342 8
= 28344 28345
all 28346
spec 23 16382 5455
spec 28347 28233 28348
spec 28341 5 28349
subst 28254 28256 28224 28338 28350
refl 28249
law 28352
subst 28253 28248 28224 28351 28353
+ 28245 1
+ 11508 28339
= 28355 28356
+ 28283 1
+ 2203 8
= 28358 28359
all 28360
spec 23 64 5455
spec 28361 28234 28362
spec 28357 5 28363
subst 28247 28249 28225 28354 28364
= 28229 42
= 28228 1
+ 16391 17
+ 64 28368
* 28369 22381
+ 16393 127
+ 11508 28371
* 28372 22426
= 28373 1
+ 64 16382
+ 28375 28233
+ 11508 28237
+ 28377 1
+ 11508 28259
= 28378 28379
spec 28361 16382 28362
spec 28380 28233 28381
* 64 22381
* 28368 22381
+ 28383 28384
* 11508 22426
* 28371 22426
+ 28386 28387
= 28388 1
+ 28375 28384
+ 28377 28387
= 28391 28378
= 28387 1
+ 16391 28219
+ 28394 28220
+ 16393 28240
+ 28396 1
+ 16393 28273
= 28397 28398
spec 28331 28219 28332
spec 28399 28220 28400
* 16391 22381
* 17 22381
+ 28402 28403
* 16393 22426
* 127 22426
+ 28405 28406
= 28407 1
+ 28394 28403
+ 28396 28406
= 28410 28397
= 28406 1
+ 16921 2203
* 127 51
+ 28414 6719
= 28415 28289
refl 28413
law 28417
subst 28416 16921 17 16922 28418
* 127 246
+ 28414 788
= 28420 28421
* 142 8
+ 299 1202
= 28423 28424
all 28425
spec 74 17 5455
spec 28426 51 28427
spec 28422 127 28428
subst 28412 28413 28220 28419 28429
refl 28409
law 28431
subst 28411 28403 28220 28430 28432
+ 1 28406
= 28407 28434
= 28405 1
* 16391 51
* 16391 127
+ 28437 28438
* 16393 51
* 16393 142
+ 28440 28441
= 28442 1
+ 16391 28438
+ 16393 28441
= 28445 28266
= 28441 1
* 2203 127
* 1 28448
* 6719 142
* 5 28450
= 28451 59
spec 17385 127 17386
refl 28449
law 28454
subst 28452 28448 28218 28453 28455
* 16393 1
* 5 17383
= 28457 28458
spec 85 2203 16400
spec 28459 127 28460
subst 28447 28449 28219 28456 28461
refl 28444
law 28463
subst 28446 28438 28219 28462 28464
+ 1 28441
= 28442 28466
spec 53 16391 5455
refl 28439
law 28469
subst 28467 28437 16391 28468 28470
subst 28443 28444 28394 28465 28471
* 16393 246
+ 28440 28457
= 28473 28474
* 13476 8
* 13476 5
* 13476 1
+ 28477 28478
= 28476 28479
all 28480
spec 74 16391 5455
spec 28481 51 28482
spec 28475 127 28483
subst 28436 28439 28394 28472 28484
refl 28404
law 28486
subst 28435 28402 28394 28485 28487
subst 28408 28409 28395 28433 28488
* 28371 1
+ 28457 788
= 28490 28491
* 28327 1
+ 28478 59
= 28493 28494
all 28495
spec 80 16391 5455
spec 28496 17 28497
spec 28492 22381 28498
subst 28393 28404 28395 28489 28499
subst 28393 28395 28233 28401 28500
refl 28390
law 28502
subst 28392 28384 28233 28501 28503
+ 1 28387
= 28388 28505
= 28386 1
* 64 51
* 64 127
+ 28508 28509
* 11508 51
* 11508 142
+ 28511 28512
= 28513 1
+ 64 28509
+ 11508 28512
= 28516 28252
spec 16399 127 16401
refl 28515
law 28519
subst 28517 28509 16382 28518 28520
+ 1 28512
= 28513 28522
spec 53 64 5455
refl 28510
law 28525
subst 28523 28508 64 28524 28526
subst 28514 28515 28375 28521 28527
* 11508 246
+ 28511 16397
= 28529 28530
* 2203 8
* 2203 5
+ 28533 13490
= 28532 28534
all 28535
spec 74 64 5455
spec 28536 51 28537
spec 28531 127 28538
subst 28507 28510 28375 28528 28539
refl 28385
law 28541
subst 28506 28383 28375 28540 28542
subst 28389 28390 28376 28504 28543
* 28372 1
+ 16397 28490
= 28545 28546
* 28283 1
+ 13490 59
= 28548 28549
all 28550
spec 80 64 5455
spec 28551 28368 28552
spec 28547 22381 28553
subst 28374 28385 28376 28544 28554
subst 28374 28376 28235 28382 28555
* 28369 283
* 28372 260
= 28558 28545
= 260 1
spec 18790 51 18791
= 1 22438
= 22438 1
= 27800 208
refl 22405
law 28565
subst 28564 17909 127 17911 28566
addS 127 0
law 28568
subst 28563 22405 283 28567 28569
refl 22401
law 28571
subst 28562 22401 283 28570 28572
subst 28560 22401 22381 28561 28573
refl 28557
law 28575
subst 28559 283 22381 28574 28576
* 1 260
= 28228 28578
= 28227 1
+ 64 16391
+ 28581 17
+ 11508 16393
+ 28583 1
+ 11508 28266
= 28584 28585
spec 28361 16391 28362
spec 28586 17 28587
= 28227 19190
= 28226 1
* 1 28276
* 5 25
+ 11508 59
= 28592 28593
spec 73 5 27678
spec 28594 2203 28595
= 28226 59
= 290 1
= 290 42
refl 924
law 28600
subst 28599 329 2203 16429 28601
subst 28598 28283 28276 28292 28602
refl 927
law 28604
subst 28597 924 28276 28603 28605
subst 28590 28591 28581 28596 28606
refl 928
law 28608
subst 28589 927 28581 28607 28609
subst 28580 28582 28369 28588 28610
refl 929
law 28612
subst 28579 928 28369 28611 28613
subst 28367 28557 28370 28577 28614
subst 28367 28370 28235 28556 28615
refl 930
law 28617
subst 28366 929 28235 28616 28618
subst 28231 28236 28225 28365 28619
subst 28230 930 28225 28620 28618
+ 28219 28276
+ 16391 28622
+ 16382 28623
+ 64 28624
+ 17 28625
+ 17 6719
+ 28240 28627
+ 16393 28628
+ 28237 28629
+ 11508 28630
+ 127 28631
= 28632 1
+ 17 28624
+ 64 28634
+ 127 28630
+ 11508 28636
= 28637 28252
= 28636 1
+ 17 28623
+ 16382 28640
+ 127 28629
+ 28237 28642
= 28643 28259
= 28642 1
+ 17 28622
+ 16391 28646
+ 127 28628
+ 16393 28648
= 28649 28266
= 28648 1
+ 28219 28277
+ 127 28627
+ 28240 28653
= 28654 28273
refl 28652
law 28656
subst 28655 28277 28221 28282 28657
+ 127 28273
+ 28240 128
= 28659 28660
spec 22434 28219 22435
spec 28661 28276 28662
subst 28651 28652 28222 28658 28663
refl 28647
law 28665
subst 28650 28646 28222 28664 28666
+ 127 28266
+ 16393 128
= 28668 28669
spec 22434 16391 22435
spec 28670 28622 28671
subst 28645 28647 28223 28667 28672
refl 28641
law 28674
subst 28644 28640 28223 28673 28675
+ 127 28259
+ 28237 128
= 28677 28678
spec 22434 16382 22435
spec 28679 28623 28680
subst 28639 28641 28224 28676 28681
refl 28635
law 28683
subst 28638 28634 28224 28682 28684
+ 127 28252
+ 11508 128
= 28686 28687
spec 22434 64 22435
spec 28688 28624 28689
subst 28633 28635 28225 28685 28690
= 28215 128
= 28214 1
+ 1 674
+ 51 28694
* 28695 28276
+ 5 12331
+ 51 28697
* 28698 28627
= 28699 1
+ 16382 28394
+ 64 28701
+ 28276 28702
+ 28237 28396
+ 11508 28704
+ 28627 28705
= 28706 1
+ 28219 2203
+ 16391 28708
+ 16382 28709
+ 64 28710
+ 5 28711
+ 28240 6719
+ 16393 28713
+ 28237 28714
+ 11508 28715
+ 17 28716
= 28717 1
+ 5 28710
+ 64 28719
+ 17 28715
+ 11508 28721
= 28722 28252
= 28721 1
+ 5 28709
+ 16382 28725
+ 17 28714
+ 28237 28727
= 28728 28259
= 28727 1
+ 5 28708
+ 16391 28731
+ 17 28713
+ 16393 28733
= 28734 28266
+ 17 28273
+ 28240 25
= 28736 28737
spec 27868 28219 27869
spec 28738 2203 28739
refl 28732
law 28741
subst 28735 28731 28622 28740 28742
+ 17 28266
+ 16393 25
= 28744 28745
spec 27868 16391 27869
spec 28746 28708 28747
subst 28730 28732 28623 28743 28748
refl 28726
law 28750
subst 28729 28725 28623 28749 28751
+ 17 28259
+ 28237 25
= 28753 28754
spec 27868 16382 27869
spec 28755 28709 28756
subst 28724 28726 28624 28752 28757
refl 28720
law 28759
subst 28723 28719 28624 28758 28760
+ 17 28252
+ 11508 25
= 28762 28763
spec 27868 64 27869
spec 28764 28710 28765
subst 28718 28720 28625 28761 28766
+ 2203 28702
+ 5 28768
+ 6719 28705
+ 17 28770
= 28771 25
= 28770 1
+ 2203 28701
+ 64 28774
+ 6719 28704
+ 11508 28776
= 28777 28252
= 28776 1
+ 2203 28394
+ 16382 28780
+ 6719 28396
+ 28237 28782
= 28783 28259
= 28782 1
+ 2203 28219
+ 16391 28786
+ 6719 28240
+ 16393 28788
= 28789 28266
spec 28290 28219 28291
refl 28787
law 28792
subst 28790 28786 28708 28791 28793
+ 6719 28266
+ 16393 28288
= 28795 28796
+ 13475 8
+ 13475 1
+ 5 28799
= 28798 28800
all 28801
spec 34 2203 5455
spec 28802 16391 28803
spec 28797 28219 28804
subst 28785 28787 28709 28794 28805
refl 28781
law 28807
subst 28784 28780 28709 28806 28808
+ 6719 28259
+ 28237 28288
= 28810 28811
spec 28802 16382 28803
spec 28812 28394 28813
subst 28779 28781 28710 28809 28814
refl 28775
law 28816
subst 28778 28774 28710 28815 28817
+ 6719 28252
+ 11508 28288
= 28819 28820
spec 28802 64 28803
spec 28821 28701 28822
subst 28773 28775 28711 28818 28823
refl 28769
law 28825
subst 28772 28768 28711 28824 28826
+ 28627 1
+ 17 28288
= 28828 28829
spec 27534 2203 27535
spec 28830 28702 28831
subst 28707 28769 28712 28827 28832
subst 28707 28712 28625 28767 28833
* 51 28276
* 28694 28276
+ 28835 28836
* 51 28627
* 28697 28627
+ 28838 28839
= 28840 1
+ 28276 28836
+ 28627 28839
= 28843 28828
= 28839 1
+ 16382 28219
+ 28581 28846
+ 28237 28240
+ 28583 28848
= 28849 1
+ 16391 28846
+ 64 28851
+ 16393 28848
+ 11508 28853
= 28854 28252
+ 16393 28259
+ 28237 28266
= 28856 28857
+ 13476 1
+ 5 28859
= 28329 28860
all 28861
spec 34 16391 5455
spec 28862 16382 28863
spec 28858 28219 28864
refl 28852
law 28866
subst 28855 28851 28701 28865 28867
spec 28586 28846 28587
subst 28850 28852 28702 28868 28869
* 674 28276
+ 28591 28871
* 5 28627
* 12331 28627
+ 28873 28874
= 28875 1
+ 28581 28871
+ 28583 28874
= 28878 28584
= 28874 1
* 674 5
* 674 2203
+ 28881 28882
* 12331 17
* 12331 6719
+ 28884 28885
= 28886 1
+ 16382 28882
+ 28237 28885
= 28889 28259
= 28885 1
* 127 2203
* 1 28892
* 142 6719
* 5 28894
= 28895 59
= 28894 1
* 329 127
* 289 142
= 28899 8229
refl 28898
law 28901
subst 28900 329 2203 16429 28902
= 1 28899
* 142 788
= 17337 28905
spec 16450 17 16451
spec 28906 127 28907
subst 28904 28898 28892 28908 28902
subst 28897 28898 28448 28903 28909
subst 28897 28448 28218 28453 28910
refl 28893
law 28912
subst 28896 28892 28218 28911 28913
spec 16436 2203 16437
subst 28891 28893 28219 28914 28915
refl 28888
law 28917
subst 28890 28882 28219 28916 28918
+ 1 28885
= 28886 28920
= 28884 1
* 5 161
= 28923 59
refl 15496
law 28925
subst 28924 163 16372 21591 28926
spec 16436 5 16437
subst 28922 15496 16382 28927 28928
refl 28883
law 28930
subst 28921 28881 16382 28929 28931
subst 28887 28888 28846 28919 28932
* 12331 25
+ 28884 16434
= 28934 28935
* 2193 8
* 2193 5
+ 28938 12333
= 28937 28939
all 28940
spec 74 674 5455
spec 28941 5 28942
spec 28936 2203 28943
subst 28880 28883 28846 28933 28944
refl 28877
law 28946
subst 28879 28871 28846 28945 28947
+ 1 28874
= 28875 28949
refl 28872
law 28951
subst 28950 28591 28581 28596 28952
subst 28876 28877 28847 28948 28953
* 28697 1
+ 59 16434
= 28955 28956
spec 79 674 27703
spec 28957 28276 28958
subst 28845 28872 28847 28954 28959
subst 28845 28847 28702 28870 28960
refl 28842
law 28962
subst 28844 28836 28702 28961 28963
+ 1 28839
= 28840 28965
= 28838 1
* 51 2203
+ 471 28968
* 51 6719
+ 11047 28970
= 28971 1
+ 5 28968
+ 17 28970
= 28974 25
spec 56 2203 5455
refl 28973
law 28977
subst 28975 28968 2203 28976 28978
+ 1 28970
= 28971 28980
spec 56 5 5455
refl 28969
law 28983
subst 28981 471 5 28982 28984
subst 28972 28973 28276 28979 28985
* 51 25
+ 11047 55
= 28987 28988
* 51 8
+ 471 55
= 28990 28991
all 28992
spec 74 51 5455
spec 28993 5 28994
spec 28989 2203 28995
subst 28967 28969 28276 28986 28996
refl 28837
law 28998
subst 28966 28835 28276 28997 28999
subst 28841 28842 28703 28964 29000
* 28698 1
+ 55 28955
= 29002 29003
spec 27789 28694 27790
spec 29004 28276 29005
subst 28700 28837 28703 29001 29006
subst 28700 28703 28625 28834 29007
* 28695 924
* 28698 290
= 29010 29002
refl 29009
law 29012
subst 29011 924 28276 28603 29013
* 1 290
= 28214 29015
= 705 1
+ 28694 51
+ 28697 51
= 29019 1
+ 51 674
+ 1 29021
+ 5 246
+ 51 8
= 29023 29024
spec 34 1 5455
spec 33 51 29026
spec 29025 674 29027
+ 674 51
+ 1 29029
+ 12331 51
+ 5 29031
= 29032 8
+ 12331 1
+ 1 12331
= 29034 29035
spec 15 674 5455
spec 29036 51 29037
refl 29030
law 29039
subst 29033 29029 29021 29038 29040
+ 28697 1
+ 5 29034
= 29042 29043
spec 22 674 27576
spec 29044 51 29045
subst 29020 29030 29022 29041 29046
subst 29020 29022 28695 29028 29047
s 28694
= 1 29019
+ 28694 0
s 29051
+ 28697 0
s 29053
= 29054 208
add0 28694
law 29056
refl 29052
law 29058
subst 29055 29051 28694 29057 29059
addS 28694 0
law 29061
subst 29020 29052 29049 29060 29062
refl 29018
law 29064
subst 29050 29018 29049 29063 29065
= 705 208
= 268 1
* 22381 1
* 22426 5
= 29070 1
+ 55 788
+ 471 299
= 29073 1
+ 1 788
+ 5 299
= 29076 8
refl 29075
law 29078
subst 29077 788 674 16442 29079
+ 1 299
= 29073 29081
refl 29072
law 29083
subst 29082 55 1 6718 29084
subst 29074 29075 28694 29080 29085
* 22426 1
+ 55 1202
= 29087 29088
spec 27789 127 27790
spec 29089 1 29090
subst 29071 29072 28694 29086 29091
= 268 64
refl 379
law 29094
subst 29093 283 22381 28574 29095
subst 29068 29069 28694 29092 29096
refl 923
law 29098
subst 29067 379 28694 29097 29099
subst 29017 29049 29018 29066 29100
subst 29017 29018 28695 29048 29101
refl 925
law 29103
subst 29016 923 28695 29102 29104
subst 28693 29009 28696 29014 29105
subst 28693 28696 28625 29008 29106
refl 926
law 29108
subst 28692 925 28625 29107 29109
subst 28216 28626 28225 28691 29110
subst 28216 28225 930 28621 29111
gen 29112
gen 29113
gen 29114
gen 29115
mp 935 28213 29116
intro 29117
imp 364 27001
all 29119
imp 29120 89
all 29121
imp 29122 89
imp 219 29123
all 29124
spec 29124 1 5455
mp 107 29126 24283
intro 29127
imp 391 27001
all 29129
imp 29130 89
all 29131
imp 29132 89
imp 256 29133
imp 29124 29134
all 29135
imp 24041 913
all 29137
imp 29138 89
all 29139
imp 29140 89
imp 112 29141
ind 29124
* 6 127
s 29144
* 29145 1
* 407 0
s 29147
= 29146 29148
imp 29149 89
all 29150
imp 29151 89
imp 24041 29152
all 29153
spec 29139 0 5455
mp 29154 29155 24056
intro 29156
intro 29157
mp 29142 29143 29158
spec 26940 5 26941
mp 117 29160 26943
mp 256 29161 5455
mp 219 5455 29162
* 26434 17
s 29164
= 27011 29165
imp 29166 89
all 29167
imp 29168 89
imp 17533 29169
all 29170
imp 29171 89
all 29172
imp 29173 89
* 869 5
= 29175 27210
imp 29176 89
all 29177
imp 29178 89
imp 29179 89
all 29180
* 975 5
= 29182 27222
imp 29183 89
all 29184
imp 29185 89
imp 29186 89
all 29187
imp 29188 89
imp 328 29189
imp 27148 29190
imp 26432 29191
imp 2905 29192
imp 26004 2561
imp 250 29194
all 29195
* 1052 5
s 27248
= 29197 29198
imp 29199 89
all 29200
imp 29201 89
imp 29202 89
all 29203
imp 29204 89
imp 256 29205
imp 17520 29206
imp 29196 29207
imp 3917 29208
all 29209
imp 853 2285
imp 250 29211
all 29212
* 1084 5
* 25722 1
s 29215
= 29214 29216
imp 29217 89
all 29218
imp 29219 89
imp 29220 89
all 29221
imp 29222 89
imp 256 29223
imp 864 29224
imp 29213 29225
imp 4186 29226
all 29227
all 29228
spec 885 127 5455
spec 29229 17 29230
spec 29210 17 29231
spec 29193 5 29232
mp 849 29233 5455
mp 860 29234 5455
spec 107 17 5455
mp 17418 29235 29236
mp 1106 29237 5455
* 27353 17
s 29239
= 27381 29240
imp 29241 89
all 29242
imp 29243 89
imp 23677 29244
all 29245
imp 29246 89
all 29247
imp 29248 89
= 7 570
imp 29250 89
all 29251
imp 29252 89
* 26691 1
* 26722 17
s 29255
= 29254 29256
imp 29257 89
all 29258
imp 29259 89
imp 29253 29260
all 29261
imp 29262 89
all 29263
imp 29264 89
* 142 29240
+ 29266 17
* 27353 29267
s 29268
= 27381 29269
imp 29270 89
all 29271
imp 29272 89
imp 23677 29273
all 29274
* 17 27210
+ 29276 1
spec 29263 29277 5455
* 1084 1
= 29279 5
imp 29280 89
all 29281
imp 29282 89
s 27456
* 27065 29284
* 127 29284
+ 29286 5
* 26434 29287
s 29288
= 1 29269
* 27353 1
s 29291
* 142 29292
+ 29293 1
* 27353 29294
s 29295
* 27355 29292
= 29296 29297
* 26722 1
s 29299
* 5 29300
+ 29301 1
* 26722 29302
s 29303
* 26722 5
s 29305
* 29306 29300
= 29304 29307
all 29308
spec 896 26434 5455
spec 29309 127 29310
spec 29298 5 29311
refl 29289
law 29313
subst 29290 29289 29285 29312 29314
imp 1499 89
* 27355 29240
= 27381 29317
imp 29318 89
all 29319
imp 29320 89
* 26722 262
s 29322
= 29279 29323
imp 29324 89
all 29325
imp 29326 89
* 29323 5
= 29279 29328
imp 29329 89
all 29330
imp 29331 89
imp 29327 29332
= 27305 17
imp 29334 89
all 29335
imp 29336 89
= 27305 69
imp 29338 89
all 29339
imp 29340 89
imp 29337 29341
all 29342
* 208 490
s 29344
spec 799 29345 5455
spec 29343 27065 29346
spec 29333 29284 29347
= 29254 29323
imp 29349 89
all 29350
imp 29351 89
imp 2909 29352
spec 29353 1 5455
spec 225 1 5455
spec 224 142 29355
spec 736 142 17534
mp 23677 29357 5455
mp 20371 29356 29358
mp 29316 29359 5455
mp 298 29354 29360
mp 27385 29348 29361
mp 29321 5455 29362
intro 29363
* 26722 127
s 29365
* 29323 29366
= 29254 29367
imp 29368 89
all 29369
imp 29370 89
subst 3183 1 142 5455 6675
* 570 627
s 29373
* 29374 1
= 29375 5
imp 29376 89
all 29377
imp 29378 89
* 29284 27065
= 1 29317
* 27355 1
* 1 27355
= 29382 29383
spec 66 27065 5455
spec 29384 29284 29385
refl 29285
law 29387
subst 29381 29285 29380 29386 29388
* 25692 1
= 29390 29240
imp 29391 89
all 29392
imp 29393 89
= 29375 29366
imp 29395 89
all 29396
imp 29397 89
* 29366 5
= 29375 29399
imp 29400 89
all 29401
imp 29402 89
imp 29398 29403
* 1516 1089
s 29405
* 29406 1
= 29407 17
imp 29408 89
all 29409
imp 29410 89
= 29407 69
imp 29412 89
all 29413
imp 29414 89
imp 29411 29415
all 29416
spec 799 25663 5455
spec 29417 29284 29418
spec 29404 27065 29419
* 25663 17
= 29421 29284
spec 29392 17 5455
mp 29422 29423 5455
intro 29424
mp 29394 29420 29425
subst 29379 29380 29285 29389 29426
subst 29371 142 1 29372 29427
mp 29321 5455 29428
intro 29429
mp 29316 29364 29430
intro 29431
dne 29432
subst 29283 29285 29289 29315 29433
intro 29434
gen 29435
mp 29275 29278 29436
intro 29437
mp 29265 5455 29438
intro 29439
gen 29440
mp 29178 5455 29441
intro 29442
dne 29443
mp 29249 5455 29444
intro 29445
gen 29446
mp 29181 29238 29447
intro 29448
dne 29449
mp 29174 5455 29450
intro 29451
gen 29452
mp 29122 29163 29453
intro 29454
dne 29455
intro 29456
intro 29457
gen 29458
mp 29136 29159 29459
mp 29125 29128 29460
intro 29461
intro 29462
gen 29463
gen 29464
mp 922 29118 29465
intro 29466
s 163
* 17 29468
+ 29469 5
* 127 29470
s 29471
= 29472 1
* 17 17
* 5 29474
* 1 29475
+ 1457 11508
+ 29476 29477
+ 51 29478
s 329
* 29480 29468
= 1 29481
= 29481 1
+ 51 11508
+ 51 1457
* 29484 29485
+ 51 2203
+ 51 16372
* 29487 29488
= 29489 1
+ 29476 11508
+ 29485 29491
* 5 28218
+ 29493 2203
+ 29488 29494
= 29495 1
+ 1457 29491
+ 51 29497
+ 16372 29494
+ 51 29499
= 29500 246
+ 29493 1
+ 16372 29502
+ 16372 1
+ 29493 29504
= 29503 29505
+ 2198 8
+ 2198 1
+ 5 29508
= 29507 29509
all 29510
spec 34 1457 5455
spec 29511 29476 29512
spec 29506 11508 29513
refl 29498
law 29515
subst 29501 29497 29478 29514 29516
+ 29488 1
+ 51 29504
= 29518 29519
+ 27785 1
= 29521 29024
all 29522
spec 23 51 5455
spec 29523 1457 29524
spec 29520 29491 29525
subst 29496 29498 29479 29517 29526
* 51 29485
* 11508 29485
+ 29528 29529
* 51 29488
* 2203 29488
+ 29531 29532
= 29533 1
+ 29485 29529
+ 29488 29532
= 29536 29518
= 29532 1
+ 11508 29476
+ 2203 1
+ 1 2203
= 29540 29541
spec 15 11508 5455
spec 29542 29476 29543
* 11508 1457
+ 28511 29545
* 2203 51
* 2203 16372
+ 29547 29548
= 29549 1
+ 11508 29545
+ 2203 29548
= 29552 29540
= 29548 1
* 1 29474
* 5 29555
* 5 28217
* 17 29557
= 29558 1
* 64 29474
spec 16399 29474 16401
* 59 29474
* 69 28217
* 1 28217
= 29563 29564
refl 29562
law 29566
subst 29565 59 64 16409 29567
= 1 29563
spec 84 29474 16414
subst 29569 29562 29556 29570 29567
subst 29559 29562 29560 29568 29571
subst 29559 29560 29476 29561 29572
* 17 1457
* 5 29574
* 127 16372
* 17 29576
= 29577 70
= 29576 1
* 1457 17
spec 17363 17 17364
* 70 17
* 163 127
= 29583 674
refl 29582
law 29585
subst 29584 70 1457 17007 29586
= 1 29583
spec 12338 17 17373
subst 29588 29582 29574 29589 29586
subst 29579 29582 29580 29587 29590
subst 29579 29580 29555 29581 29591
refl 29575
law 29593
subst 29578 29574 29555 29592 29594
spec 13492 1457 13493
subst 29554 29575 29556 29595 29596
subst 29554 29556 29476 29573 29597
refl 29551
law 29599
subst 29553 29545 29476 29598 29600
+ 1 29548
= 29549 29602
spec 53 11508 5455
refl 29546
law 29605
subst 29603 28511 11508 29604 29606
subst 29550 29551 29539 29601 29607
* 2203 246
+ 29547 13490
= 29609 29610
* 6719 8
+ 17355 17383
= 29612 29613
all 29614
spec 74 11508 5455
spec 29615 51 29616
spec 29611 1457 29617
subst 29538 29546 29539 29608 29618
subst 29538 29539 29491 29544 29619
refl 29535
law 29621
subst 29537 29529 29491 29620 29622
+ 1 29532
= 29533 29624
= 29531 1
* 51 51
* 51 1457
+ 29627 29628
* 51 16372
+ 29627 29630
= 29631 1
+ 51 29628
+ 51 29630
= 29634 246
spec 56 1457 5455
refl 29633
law 29637
subst 29635 29628 1457 29636 29638
+ 1 29630
= 29631 29640
spec 56 51 5455
refl 29629
law 29643
subst 29641 29627 51 29642 29644
subst 29632 29633 29485 29639 29645
* 51 246
+ 29627 55
= 29647 29648
spec 28993 51 28994
spec 29649 1457 29650
subst 29626 29629 29485 29646 29651
refl 29530
law 29653
subst 29625 29528 29485 29652 29654
subst 29534 29535 29492 29623 29655
* 29487 1
+ 55 13490
= 29657 29658
spec 27789 11508 27790
spec 29659 29485 29660
subst 29490 29530 29492 29656 29661
subst 29490 29492 29479 29527 29662
* 29484 887
* 29487 29468
= 29665 29657
= 29468 1
+ 1457 51
+ 1 16372
= 29504 29669
spec 15 1457 5455
spec 29670 51 29671
s 1457
+ 16372 51
= 1 29674
= 29674 1
s 22910
+ 16372 0
s 29678
= 29679 208
refl 29677
law 29681
subst 29680 22910 1457 22912 29682
addS 1457 0
law 29684
subst 29676 29677 29673 29683 29685
refl 29668
law 29687
subst 29675 29668 29673 29686 29688
= 29468 208
refl 887
law 29691
subst 29690 70 1457 17007 29692
subst 29667 29673 29668 29689 29693
subst 29667 29668 29485 29672 29694
refl 29664
law 29696
subst 29666 887 29485 29695 29697
* 1 29468
= 29481 29699
= 29480 1
+ 11508 51
spec 29542 51 29543
s 11508
+ 2203 51
= 1 29705
= 29705 1
+ 11508 0
s 29708
+ 2203 0
s 29710
= 29711 208
add0 11508
law 29713
refl 29709
law 29715
subst 29712 29708 11508 29714 29716
addS 11508 0
law 29718
subst 29707 29709 29704 29717 29719
refl 29702
law 29721
subst 29706 29702 29704 29720 29722
= 29480 208
refl 892
law 29725
subst 29724 69 11508 11511 29726
subst 29701 29704 29702 29723 29727
subst 29701 29702 29484 29703 29728
refl 893
law 29730
subst 29700 892 29484 29729 29731
subst 29483 29664 29486 29698 29732
subst 29483 29486 29479 29663 29733
subst 29482 893 29479 29734 29731
+ 29478 51
+ 16372 2203
+ 29493 29737
+ 29738 51
= 29739 1
+ 51 29477
+ 29476 29741
+ 29493 246
+ 51 29502
= 29743 29744
* 17 28239
+ 29746 8
+ 29746 1
+ 5 29748
= 29747 29749
all 29750
spec 34 29476 5455
spec 29751 51 29752
spec 29745 29477 29753
+ 29477 51
+ 29476 29755
+ 29737 51
+ 29493 29757
= 29758 29502
= 29757 1
+ 1457 29484
+ 16372 246
= 29762 29519
spec 29511 51 29512
spec 29763 11508 29764
+ 1457 29702
+ 16372 29705
= 29767 29504
refl 29766
law 29769
subst 29768 29702 29484 29703 29770
+ 29737 1
+ 16372 29540
= 29772 29773
+ 2198 5
+ 29775 1
= 29776 29507
all 29777
spec 23 1457 5455
spec 29778 11508 29779
spec 29774 51 29780
subst 29760 29766 29761 29771 29781
subst 29760 29761 29741 29765 29782
refl 29756
law 29784
subst 29759 29755 29741 29783 29785
+ 29738 1
+ 29493 29772
= 29787 29788
+ 29746 5
+ 29790 1
= 29791 29747
all 29792
spec 23 29476 5455
spec 29793 29477 29794
spec 29789 51 29795
subst 29740 29756 29742 29786 29796
subst 29740 29742 29479 29754 29797
s 29478
= 1 29739
+ 29478 0
s 29801
+ 29738 0
s 29803
= 29804 208
add0 29478
law 29806
refl 29802
law 29808
subst 29805 29801 29478 29807 29809
addS 29478 0
law 29811
subst 29740 29802 29799 29810 29812
refl 29736
law 29814
subst 29800 29736 29799 29813 29815
= 29472 208
= 29471 1
* 1 11508
+ 29819 5
+ 1 29820
* 17 29821
+ 16388 17
+ 5 29823
* 127 29824
= 29825 1
* 17 29820
+ 70 29827
* 127 29823
+ 163 29829
= 29830 1
+ 1457 29827
+ 16372 29829
= 29833 29504
= 29829 1
* 17 29819
+ 29836 69
* 127 16388
+ 29838 329
= 29839 1
+ 29476 69
+ 29493 329
= 29842 29502
refl 29841
law 29844
subst 29843 69 11508 11511 29845
+ 1 329
= 29839 29847
= 29838 1
* 17 11508
* 1 29850
* 5 28892
= 29852 59
= 28892 1
* 11508 17
spec 13492 17 13493
* 69 17
= 28898 674
refl 29857
law 29859
subst 29858 69 11508 11511 29860
= 1 28898
spec 13504 17 13510
subst 29862 29857 29850 29863 29860
subst 29854 29857 29855 29861 29864
subst 29854 29855 29475 29856 29865
refl 29851
law 29867
subst 29853 29850 29475 29866 29868
* 1457 11508
spec 17363 11508 17364
* 70 11508
* 163 2203
= 29873 16391
refl 29872
law 29875
subst 29874 70 1457 17007 29876
= 1 29873
spec 12338 11508 17373
subst 29878 29872 29836 29879 29876
subst 29849 29872 29870 29877 29880
subst 29849 29870 29851 29871 29881
subst 29849 29851 29476 29869 29882
refl 29837
law 29884
subst 29848 29836 29476 29883 29885
subst 29840 29841 29491 29846 29886
+ 16388 1
* 127 29888
+ 29838 788
= 29889 29890
spec 28426 29819 28427
spec 29891 5 29892
subst 29835 29837 29491 29887 29893
refl 29832
law 29895
subst 29834 29827 29491 29894 29896
+ 1 29829
= 29830 29898
refl 29828
law 29900
subst 29899 70 1457 17007 29901
subst 29831 29832 29497 29897 29902
spec 28426 1 28427
spec 27641 29820 29904
subst 29826 29828 29497 29903 29905
subst 29826 29497 29478 29514 29906
= 29471 788
= 29470 1
+ 29820 1
+ 29823 5
= 29911 1
+ 29819 13
+ 16388 8
+ 5 29888
= 29914 29915
* 17 6719
+ 29917 8
+ 29917 1
+ 5 29919
= 29918 29920
all 29921
spec 34 29819 5455
spec 29922 1 29923
spec 29916 5 29924
+ 29819 8
+ 16388 18
= 29927 29888
refl 29926
law 29929
subst 29928 8 13 19632 29930
+ 29823 1
+ 16388 25
= 29932 29933
+ 29917 5
+ 29935 1
= 29936 29918
all 29937
spec 23 29819 5455
spec 29938 5 29939
spec 29934 1 29940
subst 29912 29926 29913 29931 29941
subst 29912 29913 29821 29925 29942
= 29470 13
= 29469 1
* 5 29485
* 17 29488
= 29947 1
+ 5 29819
spec 18028 29819 18029
* 5 1457
+ 27626 29951
* 17 16372
+ 16921 29953
= 29954 1
+ 5 29951
+ 17 29953
= 29957 25
= 29953 1
* 64 17
spec 16399 17 16401
* 59 17
* 69 127
= 29963 674
refl 29962
law 29965
subst 29964 59 64 16409 29966
= 1 29963
spec 84 17 16414
subst 29968 29962 29951 29969 29966
subst 29959 29962 29960 29967 29970
subst 29959 29960 29819 29961 29971
refl 29956
law 29973
subst 29958 29951 29819 29972 29974
+ 1 29953
= 29954 29976
refl 29952
law 29978
subst 29977 27626 5 22117 29979
subst 29955 29956 29949 29975 29980
spec 27657 1457 27658
subst 29948 29952 29949 29981 29982
subst 29948 29949 29820 29950 29983
= 29469 70
refl 888
law 29986
subst 29985 887 29485 29695 29987
subst 29945 29946 29820 29984 29988
refl 889
law 29990
subst 29944 888 29820 29989 29991
subst 29909 29910 29821 29943 29992
refl 890
law 29994
subst 29908 889 29821 29993 29995
subst 29818 29822 29478 29907 29996
refl 891
law 29998
subst 29817 890 29478 29997 29999
subst 29473 29799 29736 29816 30000
subst 29473 29736 29479 29798 30001
subst 29473 29479 893 29735 30002
gen 30003
gen 30004
gen 30005
mp 897 29467 30006
intro 30007
* 25022 5
* 25663 1
s 30010
= 30009 30011
imp 30012 89
all 30013
imp 30014 89
imp 30015 89
all 30016
imp 30017 89
= 58 262
imp 30019 89
all 30020
spec 26431 208 5455
spec 545 1 5455
mp 545 30022 30023
= 128 142
imp 30025 89
all 30026
imp 30027 89
spec 17541 127 17554
+ 208 5
= 30030 17
spec 362 5 5455
+ 6 17
= 30033 1
+ 51 13
+ 183 5
= 1 30036
= 30036 1
+ 22379 5
= 30039 1
+ 51 18
= 30041 246
refl 29024
law 30043
subst 30042 8 13 19632 30044
+ 22379 1
+ 51 25
= 30046 30047
spec 29523 5 29524
spec 30048 1 30049
subst 30040 29024 30035 30045 30050
= 30036 13
= 183 1
spec 18028 51 18029
= 1 22399
= 22399 1
= 22404 208
refl 24182
law 30058
subst 30057 18707 5 18709 30059
addS 5 0
law 30061
subst 30056 24182 6 30060 30062
refl 24178
law 30064
subst 30055 24178 6 30063 30065
subst 30053 24178 27785 30054 30066
refl 7
law 30068
subst 30052 6 27785 30067 30069
subst 30038 29521 30035 30051 30070
subst 30037 7 30035 30071 30069
+ 246 5
spec 29523 1 29524
spec 29522 5 30074
= 30033 42
refl 30030
law 30077
subst 30076 208 246 24202 30078
subst 30034 30073 30035 30075 30079
subst 30034 30035 7 30072 30080
subst 30034 7 17 5455 30081
mp 30031 30032 30082
intro 30083
mp 364 30029 30084
mp 30028 30085 5455
mp 328 30024 30086
* 26573 5
s 29390
= 30088 30089
imp 30090 89
all 30091
imp 30092 89
imp 30093 89
all 30094
imp 30095 89
* 25022 1
* 25021 25021
* 25021 30098
s 30099
= 30097 30100
imp 30101 89
all 30102
= 246 25021
imp 30104 89
all 30105
imp 30106 89
spec 837 865 5455
= 246 268
imp 30109 89
all 30110
imp 30111 89
imp 250 30112
imp 27156 30113
spec 696 183 5455
spec 30114 262 30115
mp 27152 30116 27187
mp 3917 30117 5455
mp 30107 30108 30118
* 263 627
s 30120
* 30121 5
s 29375
= 30122 30123
imp 30124 89
all 30125
imp 30126 89
imp 30127 89
all 30128
imp 30129 89
* 260 17
* 260 26572
* 30131 30132
+ 30133 5
* 26573 30134
= 30135 30089
imp 30136 89
all 30137
imp 30138 89
* 283 25021
* 11183 30140
+ 30141 1
spec 30128 30142 5455
* 25022 30142
* 25663 30141
s 30145
= 30144 30146
spec 30137 30141 5455
= 30135 1
* 25022 30141
+ 30150 30097
* 26573 30133
+ 30152 30088
= 30153 1
+ 30150 30100
* 26572 26572
* 26572 30156
s 30157
+ 30152 30158
= 30159 1
* 974 30141
s 30161
+ 30150 30162
* 25576 30133
s 30164
+ 30152 30165
= 30166 1
+ 25022 974
* 30168 30141
s 30169
+ 26573 25576
* 30171 30133
s 30172
* 1 30133
s 30174
= 30173 30175
= 1 25692
= 25692 1
+ 283 183
* 30179 490
s 30180
+ 260 283
* 30182 575
s 30183
= 30184 1
+ 25021 974
s 30186
= 1 30171
+ 26573 1
+ 26572 1
s 30190
= 30189 30191
spec 11 25021 5455
spec 30192 974 30193
refl 30168
law 30195
subst 30188 30168 30187 30194 30196
= 30184 208
* 30182 1
+ 271 379
= 30199 30200
+ 263 5
* 30202 1
* 263 1
+ 30204 59
= 30203 30205
all 30206
spec 80 283 5455
spec 30207 183 30208
spec 30201 490 30209
refl 30181
law 30211
subst 30198 30180 30186 30210 30212
subst 30185 30187 30168 30197 30213
s 18801
= 25692 30215
+ 283 17
s 30217
= 1 30182
addS 283 17
law 30220
refl 30179
law 30222
subst 30219 30179 30218 30221 30223
= 263 208
+ 260 127
= 1 30226
refl 30217
law 30228
subst 30227 30217 142 5455 30229
refl 260
law 30231
subst 30225 142 30217 30230 30232
subst 27796 30218 30179 30224 30233
refl 25663
law 30235
subst 30216 260 30179 30234 30236
subst 30178 30181 30168 30214 30237
subst 30177 25663 30168 30238 30236
refl 30170
law 30240
subst 30176 30168 25663 30239 30241
+ 30150 30161
s 30243
+ 30152 30164
s 30245
= 30246 208
= 1 30172
* 30171 1
* 26573 1
* 25576 1
+ 30250 30251
= 30249 30252
+ 30121 5
* 30254 1
* 30121 1
+ 30256 59
= 30255 30257
all 30258
spec 80 25022 5455
spec 30259 974 30260
spec 30253 30141 30261
refl 30169
law 30263
subst 30248 30169 30243 30262 30264
refl 30244
law 30266
subst 30247 30243 30169 30265 30267
addS 30150 30161
law 30269
subst 30167 30244 30170 30268 30270
subst 30167 30170 30146 30242 30271
+ 30152 208
= 30159 30273
= 1 30164
= 30164 1
* 183 11183
* 490 30140
* 30277 30278
* 575 30132
* 1 30280
= 30281 30157
* 283 30131
= 1 30283
= 30283 1
* 183 5
* 283 30286
* 283 17
* 260 30288
= 30289 271
refl 30287
law 30291
subst 30290 30286 490 5455 30292
+ 16388 16372
+ 11508 30294
+ 5 30295
= 1 30289
= 30289 1
+ 5 11508
* 22381 30299
* 22426 28220
= 30301 1
+ 30299 30294
+ 28220 1
+ 17 29540
= 30304 30305
spec 27534 11508 27535
spec 30306 30294 30307
* 51 30299
* 127 30299
+ 30309 30310
* 51 28220
* 142 28220
+ 30312 30313
= 30314 1
+ 30299 30310
+ 28220 30313
= 30317 30304
= 30313 1
+ 16372 16388
+ 1 2198
= 29508 30321
spec 15 16372 5455
spec 30322 16388 30323
* 127 11508
+ 163 30325
* 142 2203
+ 161 30327
= 30328 1
+ 16372 30325
+ 2198 30327
= 30331 29508
= 30327 1
* 5 329
* 17 289
= 30335 70
refl 30334
law 30337
subst 30336 329 2203 16429 30338
* 16372 17
spec 16463 17 16464
* 163 17
* 161 127
= 30343 674
refl 30342
law 30345
subst 30344 163 16372 21591 30346
= 1 30343
spec 21597 17 21598
subst 30348 30342 30325 30349 30346
subst 30333 30342 30340 30347 30350
subst 30333 30340 30334 30341 30351
subst 30333 30334 16388 30339 30352
refl 30330
law 30354
subst 30332 30325 16388 30353 30355
+ 1 30327
= 30328 30357
refl 30326
law 30359
subst 30358 163 16372 21591 30360
subst 30329 30330 30320 30356 30361
* 142 25
+ 161 1202
= 30363 30364
* 262 8
+ 2012 1469
= 30366 30367
all 30368
spec 74 127 5455
spec 30369 5 30370
spec 30365 11508 30371
subst 30319 30326 30320 30362 30372
subst 30319 30320 30294 30324 30373
refl 30316
law 30375
subst 30318 30310 30294 30374 30376
+ 1 30313
= 30314 30378
= 30312 1
* 51 11508
+ 471 30381
+ 11047 28968
= 30383 1
+ 5 30381
+ 17 28968
= 30386 25
spec 56 11508 5455
refl 30385
law 30389
subst 30387 30381 11508 30388 30390
+ 1 28968
= 30383 30392
refl 30382
law 30394
subst 30393 471 5 28982 30395
subst 30384 30385 30299 30391 30396
spec 28989 11508 28995
subst 30380 30382 30299 30397 30398
refl 30311
law 30400
subst 30379 30309 30299 30399 30401
subst 30315 30316 30303 30377 30402
spec 29089 30299 29090
subst 30302 30311 30303 30403 30404
subst 30302 30303 30296 30308 30405
* 22381 30286
* 22426 30288
= 30408 29087
= 30288 1
* 22379 5
* 22381 17
= 30412 1
+ 471 69
+ 11047 329
= 30415 1
+ 5 69
+ 17 329
= 30418 25
refl 30417
law 30420
subst 30419 69 11508 11511 30421
= 30415 29847
refl 30414
law 30424
subst 30423 471 5 28982 30425
subst 30416 30417 30299 30422 30426
= 29069 29072
spec 27789 17 27790
spec 30428 5 30429
subst 30413 30414 30299 30427 30430
= 30288 1457
refl 30286
law 30433
subst 30432 183 22379 22416 30434
subst 30410 30411 30299 30431 30435
refl 30407
law 30437
subst 30409 30286 30299 30436 30438
* 1 30288
= 30289 30440
subst 30441 283 22381 28574 30292
subst 30298 30407 30300 30439 30442
subst 30298 30300 30296 30406 30443
subst 30297 30287 30296 30444 30292
+ 5 16372
* 22379 30446
+ 17 2198
* 22381 30448
= 30449 1
+ 11508 16388
+ 30446 30451
+ 2203 29917
+ 30448 30453
= 30454 1
+ 16372 30451
+ 5 30456
+ 2198 30453
+ 17 30458
= 30459 25
= 30458 1
+ 11508 30320
+ 2198 29917
+ 2203 30463
= 30464 29540
refl 30462
law 30466
subst 30465 30320 30294 30324 30467
+ 2198 29540
+ 2203 29508
= 30469 30470
+ 1124 8
+ 1124 1
+ 5 30473
= 30472 30474
all 30475
spec 34 16372 5455
spec 30476 11508 30477
spec 30471 16388 30478
subst 30461 30462 30295 30468 30479
refl 30457
law 30481
subst 30460 30456 30295 30480 30482
+ 30448 1
+ 17 29508
= 30484 30485
spec 27534 16372 27535
spec 30486 30451 30487
subst 30455 30457 30296 30483 30488
* 51 30446
* 17 30446
+ 30490 30491
* 51 30448
* 127 30448
+ 30493 30494
= 30495 1
+ 30446 30491
+ 30448 30494
= 30498 30484
= 30494 1
+ 69 29953
* 127 2198
+ 329 30502
= 30503 1
+ 11508 29953
+ 2203 30502
= 30506 29540
= 30502 1
* 11508 127
spec 13492 127 13493
* 329 142
= 30511 8229
refl 29963
law 30513
subst 30512 69 11508 11511 30514
= 1 30511
spec 13504 127 13510
subst 30516 29963 29953 30517 30514
subst 30508 29963 30509 30515 30518
subst 30508 30509 16388 30510 30519
refl 30505
law 30521
subst 30507 29953 16388 30520 30522
+ 1 30502
= 30503 30524
refl 30501
law 30526
subst 30525 69 11508 11511 30527
subst 30504 30505 30451 30523 30528
* 127 25
+ 329 788
= 30530 30531
spec 28426 5 28427
spec 30532 16372 30533
subst 30500 30501 30451 30529 30534
refl 30497
law 30536
subst 30499 30491 30451 30535 30537
+ 1 30494
= 30495 30539
= 30493 1
+ 471 29630
* 51 2198
+ 11047 30543
= 30544 1
+ 5 29630
+ 17 30543
= 30547 25
spec 56 16372 5455
refl 30546
law 30550
subst 30548 29630 16372 30549 30551
+ 1 30543
= 30544 30553
refl 30542
law 30555
subst 30554 471 5 28982 30556
subst 30545 30546 30446 30552 30557
spec 28989 16372 28995
subst 30541 30542 30446 30558 30559
refl 30492
law 30561
subst 30540 30490 30446 30560 30562
subst 30496 30497 30452 30538 30563
spec 30428 30446 30429
subst 30450 30492 30452 30564 30565
subst 30450 30452 30296 30489 30566
* 22379 11183
* 22381 30131
= 30569 29069
= 30131 1
* 22381 5
* 22426 17
= 30573 1
+ 471 163
+ 11047 161
= 30576 1
+ 5 163
+ 17 161
= 30579 25
refl 30578
law 30581
subst 30580 163 16372 21591 30582
+ 1 161
= 30576 30584
refl 30575
law 30586
subst 30585 471 5 28982 30587
subst 30577 30578 30446 30583 30588
spec 29089 5 29090
subst 30574 30575 30446 30589 30590
= 30131 1457
refl 11183
law 30593
subst 30592 283 22381 28574 30594
subst 30571 30572 30446 30591 30595
refl 30568
law 30597
subst 30570 11183 30446 30596 30598
* 1 30131
= 30283 30600
refl 30277
law 30602
subst 30601 183 22379 22416 30603
subst 30285 30568 30447 30599 30604
subst 30285 30447 30296 30567 30605
subst 30285 30296 30287 30445 30606
subst 30285 30287 25021 30293 30607
subst 30284 30277 25021 30608 30603
* 26572 1
= 30610 30157
= 1 30280
= 30280 1
* 490 283
* 30614 25021
* 575 260
* 30616 26572
* 1 26572
= 30617 30618
spec 18802 283 18803
refl 30615
law 30621
subst 30619 30614 25021 30620 30622
= 1 30617
* 30616 1
* 575 271
= 30625 30626
spec 18825 283 18826
spec 30627 25021 30628
subst 30624 30615 30278 30629 30622
subst 30613 30615 30098 30623 30630
refl 30278
law 30632
subst 30612 30278 30098 30631 30633
refl 30099
law 30635
subst 30611 30098 30278 30634 30636
subst 30282 25021 30277 30609 30637
* 30131 1
* 25576 30639
* 30283 2337
= 30640 30641
* 25622 59
* 268 7848
= 30643 30644
all 30645
* 263 17
* 30647 59
* 647 70
= 30648 30649
all 30650
all 30651
spec 844 183 5455
spec 30652 490 30653
spec 30646 11183 30654
spec 30642 30140 30655
subst 30276 30279 30099 30638 30656
refl 30161
law 30658
subst 30275 30161 30099 30657 30659
refl 30155
law 30661
subst 30274 30099 30161 30660 30662
subst 30160 30163 30146 30272 30663
+ 30152 1
= 30153 30665
refl 30151
law 30667
subst 30666 30097 30100 5455 30668
subst 30154 30155 30146 30664 30669
+ 30133 1
* 26573 30671
+ 30152 30250
= 30672 30673
* 30121 8
+ 30122 30256
= 30675 30676
all 30677
spec 74 25022 5455
spec 30678 30141 30679
spec 30674 1 30680
subst 30149 30151 30146 30670 30681
mp 30147 30148 30682
intro 30683
mp 30139 30143 30684
intro 30685
mp 30130 5455 30686
intro 30687
gen 30688
mp 30103 30119 30689
intro 30690
dne 30691
mp 30096 5455 30692
intro 30693
gen 30694
mp 30021 30087 30695
intro 30696
dne 30697
mp 30018 5455 30698
intro 30699
gen 30700
mp 255 5455 30701
intro 30702
dne 30703
intro 30704
intro 30705
intro 30706
intro 30707
gen 30708
gen 30709
gen 30710
gen 30711
mp 886 30008 30712
intro 30713
* 289 69
= 30715 1
* 127 83
* 127 69
* 142 30718
= 30719 1
* 127 16398
* 161 163
= 1 30722
spec 21597 70 21598
refl 840
law 30725
subst 30723 840 30721 30724 30726
= 30719 1202
= 30718 1
* 17 163
= 1 30730
= 30730 1
= 30730 70
refl 16398
law 30734
subst 30733 70 1457 17007 30735
subst 30732 29951 29819 29972 30736
subst 30731 16398 29819 30737 30735
* 17 64
= 30325 1
= 30334 59
refl 2433
law 30742
subst 30741 69 11508 11511 30743
* 1457 5
spec 17363 5 17364
* 70 5
= 30342 1457
refl 30747
law 30749
subst 30748 70 1457 17007 30750
= 1 30342
spec 12338 5 17373
subst 30752 30747 30739 30753 30750
subst 30740 30747 30745 30751 30754
subst 30740 30745 2433 30746 30755
subst 30740 2433 29819 30744 30756
= 30718 788
refl 83
law 30759
subst 30758 59 64 16409 30760
subst 30729 30739 29819 30757 30761
subst 30729 29819 16398 30738 30762
refl 30717
law 30764
subst 30728 83 16398 30763 30765
subst 30720 30721 840 30727 30766
spec 28906 59 28907
subst 30716 30717 840 30767 30768
gen 30769
gen 30770
gen 30771
gen 30772
mp 845 30714 30773
intro 30774
* 17 29474
s 30776
= 23650 30777
imp 30778 89
all 30779
imp 30780 89
s 59
* 6 30782
= 30783 832
spec 30779 30782 5455
s 64
* 208 30786
* 1 1
* 1 30788
s 30789
= 30787 30790
* 6 5
s 30792
* 25255 30793
= 30794 1
+ 30788 30789
+ 30788 30796
+ 30788 30797
+ 1 30798
+ 1 30799
+ 1 30800
+ 51 30801
+ 51 30802
* 208 208
* 208 30804
s 30805
* 6 6
* 6 30807
s 30808
= 1 30809
= 30809 1
+ 30802 51
+ 830 831
+ 830 30813
+ 830 30814
+ 5 30815
+ 5 30816
+ 5 30817
+ 51 30818
+ 30819 51
= 30820 1
+ 30801 51
+ 51 30822
+ 30818 51
+ 51 30824
= 30825 246
= 30824 1
+ 51 30800
+ 1 30828
spec 29025 30800 29027
+ 30800 51
+ 1 30831
+ 30817 51
+ 5 30833
= 30834 8
= 30833 1
+ 51 30799
+ 1 30837
spec 29025 30799 29027
+ 30799 51
+ 1 30840
+ 30816 51
+ 5 30842
= 30843 8
= 30842 1
+ 51 30798
+ 1 30846
spec 29025 30798 29027
+ 30798 51
+ 1 30849
+ 30815 51
+ 5 30851
= 30852 8
= 30851 1
+ 51 30797
+ 30788 30855
+ 830 246
+ 830 1
+ 51 30858
= 30857 30859
+ 29474 8
+ 29474 1
+ 5 30862
= 30861 30863
all 30864
spec 34 30788 5455
spec 30865 51 30866
spec 30860 30797 30867
+ 30797 51
+ 30788 30869
+ 30814 51
+ 830 30871
= 30872 30858
= 30871 1
+ 51 30796
+ 30788 30875
spec 30860 30796 30867
+ 30796 51
+ 30788 30878
+ 30813 51
+ 830 30880
= 30881 30858
= 30880 1
+ 51 30789
+ 30788 30884
spec 30860 30789 30867
+ 30789 51
+ 30788 30887
+ 831 51
+ 830 30889
= 30890 30858
+ 831 1
+ 1 831
= 30892 30893
spec 15 30789 5455
spec 30894 51 30895
refl 30888
law 30897
subst 30891 30887 30884 30896 30898
+ 30813 1
+ 830 30892
= 30900 30901
+ 29474 5
+ 30903 1
= 30904 30861
all 30905
spec 23 30788 5455
spec 30906 30789 30907
spec 30902 51 30908
subst 30883 30888 30885 30899 30909
subst 30883 30885 30875 30886 30910
refl 30879
law 30912
subst 30882 30878 30875 30911 30913
+ 30814 1
+ 830 30900
= 30915 30916
spec 30906 30796 30907
spec 30917 51 30918
subst 30874 30879 30876 30914 30919
subst 30874 30876 30855 30877 30920
refl 30870
law 30922
subst 30873 30869 30855 30921 30923
+ 30815 1
+ 830 30915
= 30925 30926
spec 30906 30797 30907
spec 30927 51 30928
subst 30854 30870 30856 30924 30929
subst 30854 30856 30846 30868 30930
refl 30850
law 30932
subst 30853 30849 30846 30931 30933
+ 30816 1
+ 5 30925
= 30935 30936
spec 22 30798 27576
spec 30937 51 30938
subst 30845 30850 30847 30934 30939
subst 30845 30847 30837 30848 30940
refl 30841
law 30942
subst 30844 30840 30837 30941 30943
+ 30817 1
+ 5 30935
= 30945 30946
spec 22 30799 27576
spec 30947 51 30948
subst 30836 30841 30838 30944 30949
subst 30836 30838 30828 30839 30950
refl 30832
law 30952
subst 30835 30831 30828 30951 30953
+ 30818 1
+ 5 30945
= 30955 30956
spec 22 30800 27576
spec 30957 51 30958
subst 30827 30832 30829 30954 30959
subst 30827 30829 30802 30830 30960
refl 30823
law 30962
subst 30826 30822 30802 30961 30963
+ 30819 1
+ 51 30955
= 30965 30966
spec 29523 30801 29524
spec 30967 51 30968
subst 30821 30823 30803 30964 30969
s 30802
= 1 30820
+ 30802 0
s 30973
+ 30819 0
s 30975
= 30976 208
add0 30802
law 30978
refl 30974
law 30980
subst 30977 30973 30802 30979 30981
addS 30802 0
law 30983
subst 30821 30974 30971 30982 30984
refl 30812
law 30986
subst 30972 30812 30971 30985 30987
= 30809 208
= 30808 1
+ 1 30788
+ 1 30991
+ 51 30992
* 246 30993
+ 5 830
+ 5 30995
+ 51 30996
* 27785 30997
= 30998 1
+ 1 30797
+ 30993 31000
+ 5 30814
+ 30997 31002
= 31003 1
+ 30992 31000
+ 51 31005
+ 30996 31002
+ 51 31007
= 31008 246
= 31007 1
+ 30991 31000
+ 1 31011
+ 30995 31002
+ 5 31013
= 31014 8
= 31013 1
+ 30788 31000
+ 1 31017
+ 830 31002
+ 5 31019
= 31020 8
+ 830 8
+ 5 30858
= 31022 31023
spec 30865 1 30866
spec 31024 30797 31025
refl 31018
law 31027
subst 31021 31017 30799 31026 31028
+ 30995 1
= 31030 31023
spec 22 30788 27576
spec 31031 31000 31032
subst 31016 31018 30800 31029 31033
refl 31012
law 31035
subst 31015 31011 30800 31034 31036
+ 30996 1
+ 5 31030
= 31038 31039
spec 22 30991 27576
spec 31040 31000 31041
subst 31010 31012 30801 31037 31042
refl 31006
law 31044
subst 31009 31005 30801 31043 31045
+ 30997 1
+ 51 31038
= 31047 31048
spec 29523 30992 29524
spec 31049 31000 31050
subst 31004 31006 30802 31046 31051
* 51 30993
* 1 30993
+ 31053 31054
* 51 30997
* 5 30997
+ 31056 31057
= 31058 1
+ 30993 31054
+ 30997 31057
= 31061 31047
= 31057 1
* 1 30992
+ 52 31064
* 5 30996
+ 27626 31066
= 31067 1
+ 1 31064
+ 5 31066
= 31070 8
= 31066 1
* 1 30991
+ 30788 31073
* 5 30995
+ 830 31075
= 31076 30858
* 5 8
+ 830 59
= 31078 31079
spec 73 1 27678
spec 31080 30788 31081
refl 31074
law 31083
subst 31077 31073 30796 31082 31084
spec 31080 30991 31081
subst 31072 31074 30797 31085 31086
refl 31069
law 31088
subst 31071 31064 30797 31087 31089
+ 1 31066
= 31067 31091
refl 31065
law 31093
subst 31092 52 1 11945 31094
subst 31068 31069 31000 31090 31095
spec 27692 30992 27693
subst 31063 31065 31000 31096 31097
refl 31060
law 31099
subst 31062 31054 31000 31098 31100
+ 1 31057
= 31058 31102
= 31056 1
* 51 30992
+ 29627 31105
* 51 30996
+ 29627 31107
= 31108 1
+ 51 31105
+ 51 31107
= 31111 246
= 31107 1
* 51 30991
+ 55 31114
* 51 30995
+ 471 31116
= 31117 1
+ 1 31114
+ 5 31116
= 31120 8
= 31116 1
* 51 30788
+ 55 31123
* 51 830
+ 471 31125
= 31126 1
+ 1 31123
+ 5 31125
= 31129 8
spec 56 30788 5455
refl 31128
law 31132
subst 31130 31123 30788 31131 31133
+ 1 31125
= 31126 31135
refl 31124
law 31137
subst 31136 55 1 6718 31138
subst 31127 31128 30991 31134 31139
spec 28993 1 28994
spec 28992 30788 31141
subst 31122 31124 30991 31140 31142
refl 31119
law 31144
subst 31121 31114 30991 31143 31145
+ 1 31116
= 31117 31147
refl 31115
law 31149
subst 31148 55 1 6718 31150
subst 31118 31119 30992 31146 31151
spec 28992 30991 31141
subst 31113 31115 30992 31152 31153
refl 31110
law 31155
subst 31112 31105 30992 31154 31156
+ 1 31107
= 31108 31158
refl 31106
law 31160
subst 31159 29627 51 29642 31161
subst 31109 31110 30993 31157 31162
spec 29649 30992 29650
subst 31104 31106 30993 31163 31164
refl 31055
law 31166
subst 31103 31053 30993 31165 31167
subst 31059 31060 31001 31101 31168
spec 27789 1 27790
spec 27788 30993 31170
subst 30999 31055 31001 31169 31171
subst 30999 31001 30802 31052 31172
* 246 30804
* 27785 30807
= 31175 27786
= 30807 1
* 246 246
* 27785 27785
= 31179 1
+ 246 30991
spec 29522 30991 30074
* 1 246
+ 29647 31183
* 51 27785
* 5 27785
+ 31185 31186
= 31187 1
+ 246 31183
+ 27785 31186
= 31190 29521
= 31186 1
+ 52 30788
+ 27626 830
+ 1 830
= 31194 31195
refl 31193
law 31197
subst 31196 52 1 11945 31198
spec 27692 1 27693
subst 31192 31193 30991 31199 31200
refl 31189
law 31202
subst 31191 31183 30991 31201 31203
+ 1 31186
= 31187 31205
= 31185 1
+ 29627 471
= 31208 1
+ 51 55
+ 51 471
= 31211 246
refl 31210
law 31213
subst 31212 55 1 6718 31214
+ 1 471
= 31208 31216
refl 29648
law 31218
subst 31217 29627 51 29642 31219
subst 31209 31210 246 31215 31220
spec 29649 1 29650
subst 31207 29648 246 31221 31222
refl 31184
law 31224
subst 31206 29647 246 31223 31225
subst 31188 31189 31181 31204 31226
spec 27788 246 31170
subst 31180 31184 31181 31227 31228
subst 31180 31181 30993 31182 31229
* 246 208
* 27785 6
= 31232 27786
refl 31231
law 31234
subst 31233 208 246 24202 31235
* 1 6
= 30807 31237
refl 30804
law 31239
subst 31238 208 246 24202 31240
subst 31177 31231 31178 31236 31241
subst 31177 31178 30993 31230 31242
refl 31174
law 31244
subst 31176 30804 30993 31243 31245
* 1 30807
= 30808 31247
refl 30805
law 31249
subst 31248 208 246 24202 31250
subst 30990 31174 30994 31246 31251
subst 30990 30994 30802 31173 31252
refl 30806
law 31254
subst 30989 30805 30802 31253 31255
subst 30811 30971 30812 30988 31256
subst 30811 30812 30803 30970 31257
subst 30810 30806 30803 31258 31255
+ 51 246
+ 51 30991
* 31260 31261
+ 51 27785
+ 51 30995
* 31263 31264
= 31265 1
+ 1 31000
+ 51 31267
+ 31261 31268
+ 5 31002
+ 51 31270
+ 31264 31271
= 31272 1
+ 30991 31268
+ 51 31274
+ 30995 31271
+ 51 31276
= 31277 246
= 31276 1
+ 30788 31268
+ 1 31280
+ 830 31271
+ 5 31282
= 31283 8
= 31282 1
+ 30788 31267
+ 51 31286
+ 830 31270
+ 51 31288
= 31289 246
= 31288 1
spec 31024 31000 31025
subst 31291 31018 30800 31029 31292
refl 31287
law 31294
subst 31290 31286 30800 31293 31295
spec 30860 31267 30867
subst 31285 31287 30828 31296 31297
refl 31281
law 31299
subst 31284 31280 30828 31298 31300
spec 31031 31268 31032
subst 31279 31281 30829 31301 31302
subst 31279 30829 30802 30830 31303
refl 31275
law 31305
subst 31278 31274 30802 31304 31306
+ 31264 1
+ 51 31030
= 31308 31309
spec 29523 30991 29524
spec 31310 31268 31311
subst 31273 31275 30803 31307 31312
* 51 31261
* 246 31261
+ 31314 31315
* 51 31264
* 27785 31264
+ 31317 31318
= 31319 1
+ 31261 31315
+ 31264 31318
= 31322 31308
= 31318 1
+ 1 30796
+ 31261 31325
+ 5 30813
+ 31264 31327
= 31328 1
+ 30991 31325
+ 51 31330
+ 30995 31327
+ 51 31332
= 31333 246
= 31332 1
+ 30788 31325
+ 1 31336
+ 830 31327
+ 5 31338
= 31339 8
spec 31024 30796 31025
refl 31337
law 31342
subst 31340 31336 31000 31341 31343
spec 31031 31325 31032
subst 31335 31337 31267 31344 31345
refl 31331
law 31347
subst 31334 31330 31267 31346 31348
spec 31310 31325 31311
subst 31329 31331 31268 31349 31350
* 1 31261
+ 31314 31352
* 5 31264
+ 31317 31354
= 31355 1
+ 31261 31352
+ 31264 31354
= 31358 31308
= 31354 1
+ 52 31073
+ 27626 31075
= 31362 1
+ 1 31073
+ 5 31075
= 31365 8
refl 31364
law 31367
subst 31366 31073 30796 31082 31368
+ 1 31075
= 31362 31370
refl 31361
law 31372
subst 31371 52 1 11945 31373
subst 31363 31364 31325 31369 31374
spec 27692 30991 27693
subst 31360 31361 31325 31375 31376
refl 31357
law 31378
subst 31359 31352 31325 31377 31379
+ 1 31354
= 31355 31381
= 31317 1
+ 29627 31114
+ 29627 31116
= 31385 1
+ 51 31114
+ 51 31116
= 31388 246
refl 31387
law 31390
subst 31389 31114 30991 31143 31391
= 31385 31147
refl 31384
law 31394
subst 31393 29627 51 29642 31395
subst 31386 31387 31261 31392 31396
spec 29649 30991 29650
subst 31383 31384 31261 31397 31398
refl 31353
law 31400
subst 31382 31314 31261 31399 31401
subst 31356 31357 31326 31380 31402
spec 27788 31261 31170
subst 31324 31353 31326 31403 31404
subst 31324 31326 31268 31351 31405
refl 31321
law 31407
subst 31323 31315 31268 31406 31408
+ 1 31318
= 31319 31410
refl 31316
law 31412
subst 31411 31314 31261 31399 31413
subst 31320 31321 31269 31409 31414
* 31263 1
+ 55 27786
= 31416 31417
spec 27789 246 27790
spec 31418 31261 31419
subst 31266 31316 31269 31415 31420
subst 31266 31269 30803 31313 31421
* 208 1
s 31423
* 31260 31424
* 31263 30793
= 31426 31416
= 30793 1
+ 30991 51
+ 30995 51
= 31430 1
+ 51 30788
+ 1 31432
spec 29025 30788 29027
+ 30788 51
+ 1 31435
+ 830 51
+ 5 31437
= 31438 8
= 30858 31195
spec 15 30788 5455
spec 31440 51 31441
refl 31436
law 31443
subst 31439 31435 31432 31442 31444
spec 31031 51 31032
subst 31431 31436 31433 31445 31446
subst 31431 31433 31261 31434 31447
s 30991
= 1 31430
+ 30991 0
s 31451
+ 30995 0
s 31453
= 31454 208
add0 30991
law 31456
refl 31452
law 31458
subst 31455 31451 30991 31457 31459
addS 30991 0
law 31461
subst 31431 31452 31449 31460 31462
refl 31429
law 31464
subst 31450 31429 31449 31463 31465
= 30793 208
= 30792 1
* 246 1
* 27785 5
= 31470 1
+ 55 30788
+ 471 830
= 31473 31195
refl 31472
law 31475
subst 31474 55 1 6718 31476
spec 27788 1 31170
subst 31471 31472 30991 31477 31478
= 30792 64
refl 31423
law 31481
subst 31480 208 246 24202 31482
subst 31468 31469 30991 31479 31483
refl 31424
law 31485
subst 31467 31423 30991 31484 31486
subst 31428 31449 31429 31466 31487
subst 31428 31429 31261 31448 31488
refl 31425
law 31490
subst 31427 31424 31261 31489 31491
* 1 30793
= 30794 31493
s 208
= 25255 1
+ 246 51
+ 27785 51
= 31498 1
+ 51 24175
+ 51 24178
= 31501 246
refl 31500
law 31503
subst 31502 24175 246 24177 31504
spec 29522 51 30074
subst 31499 31500 31260 31505 31506
s 246
= 1 31498
+ 246 0
s 31510
+ 27785 0
s 31512
= 31513 208
add0 246
law 31515
refl 31511
law 31517
subst 31514 31510 246 31516 31518
addS 246 0
law 31520
subst 31499 31511 31508 31519 31521
refl 31497
law 31523
subst 31509 31497 31508 31522 31524
= 25255 208
refl 31495
law 31527
subst 31526 208 246 24202 31528
subst 31496 31508 31497 31525 31529
subst 31496 31497 31260 31507 31530
* 31495 31424
refl 31532
law 31533
subst 31494 31495 31260 31531 31534
subst 30795 31425 31262 31492 31535
subst 30795 31262 30803 31422 31536
subst 30795 30803 30806 31259 31537
subst 30791 208 5 23645 31538
mp 30784 30785 31539
intro 31540
mp 30781 5455 31541
intro 31542
gen 31543
mp 211 23638 31544
intro 31545
dne 31546
intro 31547
gen 31548
mp 838 30775 31549
intro 31550
= 8 283
imp 31552 89
all 31553
imp 31554 89
imp 31555 815
imp 250 31556
all 31557
imp 31558 819
imp 31559 89
imp 31560 89
imp 250 31561
imp 31562 89
imp 31563 89
all 31564
imp 31565 89
imp 827 31566
all 31567
imp 1915 815
imp 250 31569
all 31570
imp 31571 215
imp 31572 89
imp 31573 89
imp 250 31574
imp 31575 89
imp 31576 89
all 31577
imp 31578 89
ind 827
= 59 183
imp 31581 89
all 31582
imp 31583 89
imp 1915 31584
imp 250 31585
all 31586
imp 117 89
imp 31587 31588
imp 31589 89
imp 31590 89
imp 545 31591
imp 31592 89
spec 31577 208 5455
mp 545 5455 30023
= 246 0
imp 31596 89
all 31597
imp 31598 89
spec 196 0 5455
spec 8040 1 8041
spec 8039 0 31601
mp 250 31602 5455
mp 1915 31603 5455
mp 31599 31600 31604
intro 31605
dne 31606
intro 31607
intro 31608
gen 31609
mp 31587 5455 31610
mp 117 31611 26943
intro 31612
mp 31590 31595 31613
intro 31614
mp 31593 31594 31615
intro 31616
mp 31579 31580 31617
= 8 260
imp 31619 89
all 31620
imp 31621 89
imp 31622 815
imp 250 31623
all 31624
imp 1021 89
imp 31625 31626
imp 31627 89
imp 31628 89
imp 250 31629
imp 31630 89
imp 31631 89
all 31632
imp 31633 89
* 5 183
= 246 31635
imp 31636 89
all 31637
imp 31638 89
* 17 283
= 59 31640
imp 31641 89
all 31642
imp 31643 89
imp 31555 31644
imp 250 31645
all 31646
= 128 31635
imp 31648 89
all 31649
imp 31650 89
imp 31651 89
imp 31647 31652
imp 31653 89
imp 31654 89
imp 31639 31655
imp 31656 89
spec 31632 31237 5455
spec 696 1 5455
spec 695 6 31659
mp 250 31660 5455
spec 545 5 5455
mp 20134 31661 31662
mp 31639 5455 31663
= 1 183
imp 31665 89
spec 16906 183 16908
imp 853 901
imp 250 31668
spec 31669 1 5455
mp 250 31670 5455
spec 736 17 17534
spec 224 183 29355
mp 31555 31673 5455
mp 31666 31674 5455
mp 391 31672 31675
mp 811 31671 31676
mp 815 31667 31677
mp 31644 5455 31678
intro 31679
= 64 31635
spec 31642 5 5455
= 1457 31640
subst 3183 1 183 5455 6675
* 1 283
= 379 31685
spec 66 183 5455
spec 31686 5 31687
subst 31683 183 1 31684 31688
mp 31681 31682 31689
intro 31690
mp 31644 5455 31691
intro 31692
mp 31666 31680 31693
intro 31694
dne 31695
intro 31696
intro 31697
gen 31698
mp 31647 5455 31699
= 8 31635
imp 31701 89
all 31702
imp 31703 89
spec 12087 1 12088
spec 27104 31237 31705
mp 136 31706 5455
spec 806 1 5455
spec 805 6 31708
mp 20134 31709 31662
mp 31704 31707 31710
mp 31651 31700 31711
intro 31712
mp 31654 31664 31713
intro 31714
mp 31657 31658 31715
intro 31716
intro 31717
mp 136 5455 5455
intro 31719
intro 31720
mp 820 5455 31721
intro 31722
dne 31723
mp 136 31718 31724
intro 31725
mp 818 5455 5455
intro 31727
intro 31728
mp 820 5455 31729
intro 31730
dne 31731
mp 818 31726 31732
intro 31733
mp 821 5455 5455
intro 31735
intro 31736
mp 823 5455 31737
intro 31738
dne 31739
mp 821 31734 31740
intro 31741
mp 823 5455 26261
intro 31743
dne 31744
mp 250 31742 31745
intro 31746
mp 824 31747 5455
mp 31634 5455 31748
intro 31749
gen 31750
mp 826 5455 31751
intro 31752
dne 31753
intro 31754
gen 31755
mp 31568 31618 31756
gen 31757
mp 829 31551 31758
intro 31759
+ 16921 1
= 31761 69
imp 31762 89
all 31763
imp 31764 89
= 25 16921
imp 31766 89
all 31767
imp 31768 89
= 128 28414
imp 31770 89
all 31771
imp 31772 89
+ 28414 1
= 31774 5
imp 31775 89
all 31776
imp 31777 89
imp 31778 136
imp 31773 31779
spec 27105 27626 27106
spec 31780 59 31781
= 5 27626
imp 306 136
spec 125 5 5455
spec 31784 27626 31785
= 1 16921
refl 27626
law 31788
subst 31787 27626 5 22117 31789
mp 31783 31786 31790
mp 31769 31782 31791
= 31774 163
imp 31793 89
all 31794
imp 31795 89
imp 250 31796
imp 17418 31797
= 162 299
imp 31799 89
all 31800
imp 31801 89
imp 123 31802
imp 27148 31803
all 31804
= 17958 163
imp 31806 89
all 31807
imp 31808 89
imp 123 31809
imp 20391 31810
all 31811
all 31812
spec 172 5 5455
spec 31813 5 31814
spec 31805 51 31815
spec 31798 1 31816
mp 17414 31817 17440
mp 250 31818 5455
mp 31765 31792 31819
intro 31820
gen 31821
gen 31822
mp 807 31760 31823
intro 31824
= 1202 329
imp 31826 89
all 31827
imp 31828 89
* 127 64
= 31830 69
spec 31827 64 5455
* 142 11508
= 31833 1
* 788 5
* 299 17
= 31836 1457
refl 31835
law 31838
subst 31837 788 17 5455 31839
= 1 31836
spec 13507 5 16452
subst 31841 31835 31830 31842 31839
subst 31834 31835 69 31840 31843
mp 31831 31832 31844
intro 31845
mp 31829 5455 31846
intro 31847
gen 31848
mp 791 5455 31849
intro 31850
dne 31851
intro 31852
gen 31853
gen 31854
gen 31855
mp 800 31825 31856
intro 31857
+ 30131 1
= 31859 163
imp 31860 89
all 31861
imp 31862 89
= 776 30131
imp 31864 89
all 31865
imp 31866 89
= 1629 25960
imp 31868 89
all 31869
imp 31870 89
+ 25960 1
= 31872 5
imp 31873 89
all 31874
imp 31875 89
= 1629 5
imp 31877 89
all 31878
imp 31879 89
imp 31876 31880
imp 31871 31881
= 22246 17
imp 31883 89
all 31884
imp 31885 89
= 22246 5
imp 31887 89
all 31888
imp 31889 89
imp 123 31890
imp 31886 31891
all 31892
spec 140 29468 5455
spec 31893 11183 31894
spec 31882 70 31895
+ 161 51
+ 31897 1
= 31898 30131
imp 31899 89
all 31900
imp 31901 89
= 776 31897
imp 31903 89
all 31904
imp 31905 89
+ 1627 51
= 1629 31907
imp 31908 89
all 31909
imp 31910 89
+ 31907 1
= 31912 5
imp 31913 89
all 31914
imp 31915 89
imp 31916 31880
imp 31911 31917
+ 163 51
spec 31893 31919 31894
spec 31918 11183 31920
= 29468 31919
= 775 1
imp 31923 31880
spec 125 29468 5455
spec 31924 31919 31925
= 1 31897
= 31897 1
spec 30322 51 30323
= 31897 24175
refl 31919
law 31931
subst 31930 163 16372 21591 31932
subst 31928 29674 29488 31929 31933
subst 31927 31919 29488 31934 31932
s 16372
+ 2198 51
= 1 31937
= 31937 1
+ 2198 0
s 31940
= 31941 208
add0 16372
law 31943
refl 29679
law 31945
subst 31942 29678 16372 31944 31946
addS 16372 0
law 31948
subst 31939 29679 31936 31947 31949
refl 29674
law 31951
subst 31938 29674 31936 31950 31952
= 775 208
refl 29468
law 31955
subst 31954 163 16372 21591 31956
subst 31923 31936 29674 31953 31957
subst 31923 29674 29488 31929 31958
subst 31923 29488 31919 31935 31959
mp 31922 31926 31960
mp 31906 31921 31961
+ 161 17
+ 31963 1
= 31964 30131
imp 31965 89
all 31966
imp 31967 89
= 31898 31963
imp 31969 89
all 31970
imp 31971 89
+ 1627 127
= 31912 31973
imp 31974 89
all 31975
imp 31976 89
+ 31973 1
= 31978 5
imp 31979 89
all 31980
imp 31981 89
imp 31982 31916
imp 31977 31983
+ 7202 51
+ 31985 1
= 31986 17
imp 31987 89
all 31988
imp 31989 89
= 31986 5
imp 31991 89
all 31992
imp 31993 89
imp 123 31994
imp 31990 31995
all 31996
+ 163 5
spec 140 31919 5455
spec 31997 31998 31999
spec 31984 11183 32000
= 162 161
imp 32002 89
all 32003
imp 32004 89
+ 1627 1
= 32006 1627
imp 32007 89
all 32008
imp 32009 89
+ 1627 5
= 31912 32011
imp 32012 89
all 32013
imp 32014 89
imp 250 32015
imp 32010 32016
= 7203 7202
imp 32018 89
all 32019
imp 32020 89
+ 7202 17
+ 32022 1
+ 7202 5
= 32023 32024
imp 32025 89
all 32026
imp 32027 89
imp 123 32028
imp 32021 32029
all 32030
* 575 262
+ 32032 1
= 32033 127
imp 32034 89
all 32035
imp 32036 89
+ 32032 17
+ 32038 1
= 32039 150
imp 32040 89
all 32041
imp 32042 89
imp 123 32043
imp 32037 32044
all 32045
all 32046
spec 159 163 5455
spec 32047 163 32048
spec 32031 51 32049
spec 32017 5 32050
spec 107 163 5455
mp 32005 32051 32052
mp 689 32053 5455
mp 31972 32001 32054
= 31998 11183
= 31963 1
imp 32057 31982
spec 125 31998 5455
spec 32058 11183 32059
= 1 30131
subst 32061 11183 30446 30596 30594
+ 16372 5
spec 30322 5 30323
= 31963 42
refl 31998
law 32066
subst 32065 163 16372 21591 32067
subst 32057 32063 30446 32064 32068
subst 32057 30446 11183 32062 32069
mp 32056 32060 32070
mp 31968 32055 32071
mp 31902 31962 32072
mp 31867 31896 32073
= 3987 142
imp 32075 89
all 32076
imp 32077 89
= 31872 299
imp 32079 89
all 32080
imp 32081 89
imp 136 32082
imp 32078 32083
= 3102 262
imp 32085 89
all 32086
imp 32087 89
* 570 17
+ 32089 1
= 32090 2012
imp 32091 89
all 32092
imp 32093 89
imp 123 32094
imp 32088 32095
all 32096
* 1516 17
+ 32098 1
= 32099 163
imp 32100 89
all 32101
imp 32102 89
imp 123 32103
imp 21266 32104
all 32105
all 32106
spec 172 283 5455
spec 32107 17 32108
spec 32097 5 32109
spec 32084 1 32110
mp 774 32111 5455
mp 123 32112 5455
mp 31863 32074 32113
intro 32114
intro 32115
intro 32116
gen 32117
gen 32118
gen 32119
gen 32120
mp 787 31858 32121
intro 32122
= 51 478
imp 32124 89
all 32125
imp 32126 89
imp 32127 89
imp 476 32128
imp 32129 89
= 51 413
imp 32131 89
all 32132
imp 32133 89
imp 32134 89
imp 411 32135
imp 32136 89
s 12331
+ 32138 1
= 32139 496
imp 32140 89
all 32141
imp 32142 89
+ 501 12331
= 51 32144
imp 32145 89
all 32146
imp 32147 89
imp 32148 89
imp 32143 32149
imp 32150 89
imp 32137 32151
imp 489 32152
all 32153
all 32154
imp 32130 89
imp 32155 32156
imp 32157 89
imp 32158 89
imp 32130 32159
imp 32160 89
imp 32161 89
all 32162
imp 32163 89
spec 767 51 5455
s 29627
= 470 32166
imp 32167 89
all 32168
imp 32169 89
* 1 32166
+ 32171 51
= 51 32172
imp 32173 89
all 32174
imp 32175 89
imp 32176 89
imp 32170 32177
imp 32178 89
* 183 51
s 32180
= 7 32181
imp 32182 89
all 32183
imp 32184 89
* 1 32181
+ 32186 5
= 51 32187
imp 32188 89
all 32189
imp 32190 89
imp 32191 89
imp 32185 32192
imp 32193 89
+ 31936 1
* 494 51
s 32196
= 32195 32197
imp 32198 89
all 32199
imp 32200 89
* 1 32197
+ 32202 16372
= 51 32203
imp 32204 89
all 32205
imp 32206 89
imp 32207 89
imp 32201 32208
imp 32209 89
imp 32194 32210
imp 489 32211
all 32212
all 32213
imp 32179 89
imp 32214 32215
imp 32216 89
imp 32217 89
imp 32179 32218
imp 32219 89
spec 32162 51 5455
+ 469 0
= 32222 32166
spec 32168 0 5455
= 32222 1
+ 51 51
= 1 32166
= 32166 1
= 1 32226
= 32226 1
+ 51 0
s 32231
= 32232 208
add0 51
law 32234
refl 32232
law 32236
subst 32233 32231 51 32235 32237
addS 51 0
law 32239
subst 32230 32232 469 32238 32240
refl 32226
law 32242
subst 32229 32226 469 32241 32243
= 32166 208
refl 32166
law 32246
subst 32245 29627 51 29642 32247
subst 32228 469 32226 32244 32248
subst 32227 32166 32226 32249 32247
+ 32226 0
add0 32226
law 32252
= 32222 8072
refl 32222
law 32255
subst 32254 469 32226 32244 32256
subst 32225 32251 32226 32253 32257
subst 32225 32226 32166 32250 32258
mp 32223 32224 32259
intro 32260
mp 32170 5455 32261
* 0 32166
+ 32263 51
= 51 32264
spec 32174 0 5455
= 1 32264
= 32264 1
+ 0 51
spec 3 51 5455
= 32264 24175
= 32263 1
* 0 32226
spec 49 32226 5455
= 32263 48
refl 32263
law 32276
subst 32275 32166 32226 32249 32277
subst 32272 32273 0 32274 32278
refl 32264
law 32280
subst 32271 32263 0 32279 32281
subst 32268 32269 51 32270 32282
subst 32267 32264 51 32283 32281
mp 32265 32266 32284
intro 32285
mp 32176 32262 32286
intro 32287
mp 32179 5455 32288
mp 32214 5455 26363
mp 32179 32290 32288
intro 32291
mp 32217 32289 32292
intro 32293
mp 32220 32221 32294
intro 32295
mp 32164 32165 32296
intro 32297
gen 32298
mp 770 32123 32299
intro 32300
+ 22399 1
= 32302 24178
imp 32303 89
all 32304
imp 32305 89
= 19670 18
imp 32307 89
all 32308
imp 32309 89
imp 32310 1729
all 32311
spec 181 5 5455
spec 32312 1 32313
spec 179 51 32314
= 184 24178
imp 32316 89
all 32317
imp 32318 89
= 32302 183
imp 32320 89
all 32321
imp 32322 89
+ 22401 1
= 32324 283
imp 32325 89
all 32326
imp 32327 89
= 32324 5
imp 32329 89
all 32330
imp 32331 89
imp 17549 32332
imp 32328 32333
+ 22438 1
= 32335 17
imp 32336 89
all 32337
imp 32338 89
= 32335 5
imp 32340 89
all 32341
imp 32342 89
imp 123 32343
imp 32339 32344
all 32345
spec 140 24178 5455
spec 32346 6 32347
spec 32334 24175 32348
= 24178 6
imp 30056 32332
spec 125 24178 5455
spec 32351 6 32352
refl 6
law 32354
subst 31665 6 27785 30067 32355
subst 30056 27785 6 32356 30054
mp 32350 32353 32357
mp 32323 32349 32358
= 7 24178
imp 32360 89
all 32361
imp 32362 89
= 284 183
imp 32364 89
all 32365
imp 32366 89
imp 201 17549
imp 32367 32368
spec 26350 208 26351
spec 32369 24175 32370
mp 188 32371 5455
= 208 24175
spec 24170 24175 24171
subst 24179 24175 246 24177 24193
subst 24169 246 24175 32375 24202
mp 32373 32374 32376
mp 32363 32372 32377
mp 32319 32359 32378
mp 32306 32315 32379
intro 32380
gen 32381
gen 32382
mp 738 32301 32383
intro 32384
imp 622 250
all 32386
imp 732 32387
all 32388
imp 537 250
all 32390
ind 732
imp 22955 538
spec 540 5 5455
spec 32393 1 32394
mp 537 32395 5455
subst 3183 1 51 32396 6675
spec 107 51 5455
subst 250 51 1 32397 32398
intro 32399
gen 32400
mp 32391 32392 32401
= 5 8229
imp 32403 89
imp 1355 32404
imp 32405 89
imp 32406 89
all 32407
imp 32408 89
imp 23286 32409
imp 22166 89
imp 21964 32411
all 32412
spec 684 17 5455
spec 32413 5 32414
spec 32410 1 32415
mp 622 32416 5455
mp 675 5455 5455
intro 32418
intro 32419
mp 677 5455 32420
intro 32421
dne 32422
subst 1232 5 674 32423 11027
spec 695 127 31659
spec 14564 1 5455
mp 673 5455 5455
intro 32427
intro 32428
mp 677 5455 32429
intro 32430
dne 32431
mp 673 32426 32432
mp 250 32425 32433
mp 849 32434 5455
subst 250 674 5 32424 32435
mp 689 5455 32436
intro 32437
gen 32438
mp 680 32417 32439
intro 32440
dne 32441
intro 32442
gen 32443
intro 32444
gen 32445
mp 32389 32402 32446
intro 32447
gen 32448
mp 735 32385 32449
intro 32450
+ 29627 1
= 32452 69
imp 32453 89
all 32454
imp 32455 89
= 246 29627
imp 32457 89
all 32458
imp 32459 89
= 32452 5
imp 32461 89
all 32462
imp 32463 89
imp 32464 250
imp 32460 32465
spec 8040 29627 8041
spec 32466 59 32467
= 51 29627
imp 11952 250
spec 125 51 5455
spec 32470 29627 32471
= 1 29627
refl 29627
law 32474
subst 32473 29627 51 29642 32475
mp 32469 32472 32476
mp 32460 32468 32477
= 32452 163
imp 32479 89
all 32480
imp 32481 89
imp 250 32482
imp 324 32483
= 27167 299
imp 32485 89
all 32486
imp 32487 89
imp 123 32488
imp 849 32489
all 32490
spec 27182 5 27183
spec 32491 51 32492
spec 32484 1 32493
mp 689 32494 5455
mp 250 32495 5455
mp 32456 32478 32496
intro 32497
intro 32498
gen 32499
gen 32500
mp 697 32451 32501
intro 32502
imp 23337 89
= 127 12344
imp 32505 89
imp 1543 32506
imp 32507 89
imp 32508 89
all 32509
imp 32510 89
s 30647
= 7 32512
imp 32513 89
all 32514
imp 32515 89
* 1 32512
+ 32517 5
= 127 32518
imp 32519 89
all 32520
imp 32521 89
imp 32522 89
imp 32516 32523
imp 32524 89
imp 32525 89
all 32526
imp 24860 89
all 32528
imp 32529 89
all 32530
spec 568 5 5455
spec 32531 1 32532
spec 566 127 32533
= 142 13524
imp 32535 89
imp 14539 32536
imp 32537 89
imp 32538 89
all 32539
imp 32540 89
spec 32539 1 5455
= 142 478
imp 32543 89
all 32544
imp 32545 89
imp 32546 89
imp 476 32547
imp 32548 89
= 490 413
imp 32550 89
all 32551
imp 32552 89
imp 32553 89
imp 411 32554
imp 32555 89
= 490 1167
imp 32557 89
all 32558
imp 32559 89
imp 32560 89
imp 1166 32561
imp 32562 89
imp 32556 32563
imp 1325 32564
all 32565
all 32566
= 184 1330
imp 32568 89
all 32569
imp 32570 89
+ 1335 17
= 142 32572
imp 32573 89
all 32574
imp 32575 89
imp 32576 89
imp 32571 32577
imp 32578 89
imp 32579 89
imp 32567 32580
imp 32581 89
imp 32582 89
imp 32549 32583
imp 32584 89
imp 32585 89
all 32586
imp 32587 89
spec 1541 17 5455
= 470 24153
imp 32590 89
all 32591
imp 32592 89
+ 24930 51
= 127 32594
imp 32595 89
all 32596
imp 32597 89
imp 32598 89
imp 32593 32599
imp 32600 89
* 494 142
s 32602
= 630 32603
imp 32604 89
all 32605
imp 32606 89
* 1 32603
+ 32608 628
= 262 32609
imp 32610 89
all 32611
imp 32612 89
imp 32613 89
imp 32607 32614
imp 32615 89
imp 1113 32616
imp 626 32617
all 32618
all 32619
imp 32620 32526
imp 32621 89
imp 32622 89
imp 32601 32623
imp 32624 89
spec 32586 5 5455
mp 32601 5455 5455
= 284 2874
imp 32628 89
all 32629
imp 32630 89
* 24969 262
s 32632
= 1162 32633
imp 32634 89
all 32635
imp 32636 89
* 1 32633
+ 32638 1160
= 490 32639
imp 32640 89
all 32641
imp 32642 89
imp 32643 89
imp 32637 32644
imp 32645 89
imp 25661 32646
imp 32631 32647
* 494 490
s 32649
= 1429 32650
imp 32651 89
all 32652
imp 32653 89
* 1 32650
+ 32655 1427
= 575 32656
imp 32657 89
all 32658
imp 32659 89
imp 32660 89
imp 32654 32661
imp 32662 89
imp 988 32663
imp 21182 32664
all 32665
spec 32666 5 5455
spec 32648 1 32667
= 2293 1516
imp 32669 89
all 32670
imp 32671 89
imp 25896 17549
imp 18199 32673
spec 26350 490 26351
spec 32674 570 32675
mp 626 32676 5455
spec 117 490 5455
mp 32672 32677 32678
mp 22170 32668 32679
mp 1113 32680 5455
intro 32681
intro 32682
gen 32683
gen 32684
mp 32620 5455 32685
mp 32525 32686 5455
intro 32687
mp 32622 32627 32688
intro 32689
mp 32625 32626 32690
intro 32691
mp 32588 32589 32692
intro 32693
mp 1543 5455 32694
* 22174 17
s 32696
= 493 32697
imp 32698 89
all 32699
imp 32700 89
* 1 32697
+ 32702 491
= 127 32703
imp 32704 89
all 32705
imp 32706 89
imp 32707 89
imp 32701 32708
imp 32709 89
= 261 32697
imp 32711 89
all 32712
imp 32713 89
+ 32702 142
= 127 32715
imp 32716 89
all 32717
imp 32718 89
imp 32719 89
imp 32714 32720
imp 32721 89
* 21143 127
s 32723
= 3987 32724
imp 32725 89
all 32726
imp 32727 89
* 1 32724
+ 32729 262
= 142 32730
imp 32731 89
all 32732
imp 32733 89
imp 32734 89
imp 32728 32735
imp 32736 89
= 7 32724
imp 32738 89
all 32739
imp 32740 89
+ 32729 5
= 142 32742
imp 32743 89
all 32744
imp 32745 89
imp 32746 89
imp 32741 32747
imp 32748 89
imp 32749 4023
imp 32737 32750
* 21189 142
s 32752
= 184 32753
imp 32754 89
all 32755
imp 32756 89
* 1 32753
+ 32758 17
= 262 32759
imp 32760 89
all 32761
imp 32762 89
imp 32763 89
imp 32757 32764
imp 32765 89
= 7 32753
imp 32767 89
all 32768
imp 32769 89
+ 32758 5
= 262 32771
imp 32772 89
all 32773
imp 32774 89
imp 32775 89
imp 32770 32776
imp 32777 89
imp 32778 119
imp 32766 32779
all 32780
imp 25661 119
imp 25649 32782
all 32783
all 32784
= 575 442
imp 32786 89
all 32787
imp 32788 89
imp 32789 89
imp 440 32790
imp 32791 89
= 575 454
imp 32793 89
all 32794
imp 32795 89
imp 32796 89
imp 453 32797
imp 32798 89
imp 32799 119
imp 32792 32800
all 32801
all 32802
all 32803
spec 467 17 5455
spec 32804 5 32805
spec 32785 260 32806
spec 32781 127 32807
spec 32751 12344 32808
mp 32722 32809 5455
= 3987 263
imp 32811 89
all 32812
imp 32813 89
= 3102 570
imp 32815 89
all 32816
imp 32817 89
* 570 127
s 32819
= 7 32820
imp 32821 89
all 32822
imp 32823 89
* 1 32820
+ 32825 5
= 142 32826
imp 32827 89
all 32828
imp 32829 89
imp 32830 89
imp 32824 32831
imp 32832 89
= 578 32724
imp 32834 89
all 32835
imp 32836 89
+ 32729 576
= 142 32838
imp 32839 89
all 32840
imp 32841 89
imp 32842 89
imp 32837 32843
imp 32844 89
imp 32833 32845
imp 32818 32846
imp 22170 32617
all 32848
spec 32849 142 5455
spec 32847 1 32850
spec 107 260 5455
mp 32814 32851 32852
mp 32525 32853 5455
mp 32710 32810 32854
mp 32505 32695 32855
intro 32856
mp 32508 32542 32857
intro 32858
mp 32541 5455 32859
intro 32860
gen 32861
mp 32527 32534 32862
intro 32863
dne 32864
intro 32865
mp 610 5455 5455
intro 32867
intro 32868
mp 612 5455 32869
intro 32870
dne 32871
mp 610 32866 32872
intro 32873
mp 594 5455 5455
intro 32875
intro 32876
mp 612 5455 32877
intro 32878
dne 32879
mp 594 32874 32880
intro 32881
mp 613 5455 5455
intro 32883
intro 32884
mp 615 5455 32885
intro 32886
dne 32887
mp 613 32882 32888
intro 32889
mp 615 5455 25551
intro 32891
dne 32892
mp 485 32890 32893
intro 32894
mp 616 32895 5455
mp 32511 5455 32896
intro 32897
gen 32898
mp 618 5455 32899
intro 32900
dne 32901
mp 32504 5455 32902
intro 32903
gen 32904
mp 621 5455 32905
intro 32906
dne 32907
intro 32908
gen 32909
gen 32910
gen 32911
mp 685 32503 32912
intro 32913
imp 429 89
all 32915
+ 936 5
= 32917 17
imp 32918 89
all 32919
imp 32920 89
imp 32921 89
imp 453 32922
imp 32923 89
imp 32924 89
all 32925
imp 32926 89
* 208 5
spec 557 32928 5455
spec 32927 17 32929
imp 461 89
all 32931
imp 32932 89
spec 32931 1 5455
= 32917 262
imp 32935 89
all 32936
imp 32937 89
imp 32938 89
imp 453 32939
imp 32940 89
imp 32941 461
* 866 1
+ 32943 5
= 32944 490
imp 32945 89
all 32946
imp 32947 89
imp 32948 89
imp 24729 32949
imp 32950 89
imp 32951 24738
all 32952
= 422 575
imp 32954 89
all 32955
imp 32956 89
imp 32957 89
imp 411 32958
imp 32959 89
= 575 413
imp 32961 89
all 32962
imp 32963 89
imp 32964 89
imp 411 32965
imp 32966 89
imp 32960 32967
all 32968
all 32969
spec 562 127 5455
spec 32970 17 32971
spec 32953 5 32972
spec 32942 1 32973
mp 429 32974 5455
mp 420 32934 32975
intro 32976
mp 32933 5455 32977
intro 32978
gen 32979
mp 32916 32930 32980
intro 32981
dne 32982
gen 32983
gen 32984
gen 32985
mp 569 32914 32986
intro 32987
mp 411 5455 5455
intro 32989
intro 32990
mp 428 5455 32991
intro 32992
dne 32993
mp 411 5455 32994
mp 426 5455 5455
intro 32996
intro 32997
mp 428 5455 32998
intro 32999
dne 33000
spec 444 1 5455
+ 27051 17
= 33003 42
= 936 441
spec 66 407 5455
spec 33005 1 33006
refl 422
law 33008
subst 33004 421 412 33007 33009
= 1 33003
subst 33011 422 142 5455 33009
subst 4292 422 413 33010 33012
mp 414 33002 33013
intro 33014
mp 446 5455 33015
intro 33016
gen 33017
mp 425 33001 33018
intro 33019
dne 33020
mp 417 32995 33021
intro 33022
intro 33023
gen 33024
gen 33025
gen 33026
gen 33027
mp 563 32988 33028
intro 33029
= 392 183
imp 33031 89
all 33032
imp 33033 89
imp 33034 89
imp 391 33035
imp 33036 89
imp 33037 89
all 33038
imp 33039 89
imp 556 33040
all 33041
= 23651 0
imp 33043 89
all 33044
imp 33045 89
imp 33046 89
imp 23649 33047
imp 33048 89
imp 33049 89
all 33050
imp 33051 89
ind 556
+ 58 0
= 33054 0
imp 33055 89
all 33056
imp 33057 89
imp 33058 89
imp 545 33059
imp 33060 89
spec 33050 0 5455
* 208 0
+ 33063 0
= 33064 0
spec 33056 0 5455
* 6 0
+ 33067 0
= 33068 1
mul0 208
law 33070
add0 33063
law 33072
subst 33069 33063 0 33071 33073
mp 33065 33066 33074
intro 33075
mp 33058 31595 33076
intro 33077
mp 33061 33062 33078
intro 33079
mp 33052 33053 33080
+ 271 5
= 33082 283
imp 33083 89
all 33084
imp 33085 89
imp 33086 89
imp 17533 33087
imp 33088 89
imp 33089 89
all 33090
imp 33091 89
mp 550 5455 5455
intro 33093
intro 33094
mp 552 5455 33095
intro 33096
dne 33097
+ 30204 5
= 33099 260
imp 33100 89
all 33101
imp 33102 89
imp 33103 89
imp 23677 33104
imp 33105 89
imp 33106 89
all 33107
imp 33108 89
= 6 283
imp 33110 89
= 24964 260
imp 33112 89
all 33113
imp 33114 89
+ 271 183
= 33116 283
imp 33117 89
all 33118
imp 33119 89
imp 33120 89
imp 33115 33121
imp 33122 89
spec 33107 6 5455
imp 30053 89
= 24970 5
imp 33126 89
all 33127
imp 33128 89
imp 33125 33129
imp 17549 33130
spec 225 6 5455
spec 33131 283 33132
mp 26295 33133 5455
mp 33111 33134 5455
mp 33115 5455 33135
+ 379 6
= 33137 183
spec 33118 1 5455
+ 268 183
= 33140 1
s 392
+ 268 17
s 33143
= 33144 208
refl 33142
law 33146
subst 33145 392 17 5455 33147
addS 379 5
law 33149
subst 33141 33142 183 33148 33150
mp 33138 33139 33151
intro 33152
mp 33120 33136 33153
intro 33154
mp 33123 33124 33155
intro 33156
mp 33109 5455 33157
intro 33158
+ 271 0
= 33160 283
imp 33161 89
all 33162
imp 33163 89
imp 33164 89
imp 27156 33165
imp 33166 89
spec 33107 0 5455
spec 545 127 5455
mp 27156 5455 33169
* 283 208
+ 33171 0
= 33172 183
spec 33162 208 5455
* 260 6
+ 33175 0
= 33176 1
+ 379 283
+ 268 260
= 33179 1
+ 64 1
+ 64 183
= 33181 33182
= 1 260
subst 31665 6 283 5455 32355
refl 283
law 33186
subst 33184 283 6 33185 33187
+ 58 6
refl 33189
law 33190
subst 33183 6 283 33188 33191
subst 33180 33137 183 33151 33192
mulS 283 1
law 33194
add0 33171
law 33196
subst 33177 33171 33178 33195 33197
subst 33177 33178 183 33193 33198
mp 33173 33174 33199
intro 33200
mp 33164 33170 33201
intro 33202
mp 33167 33168 33203
intro 33204
mp 33109 5455 33205
intro 33206
mp 33111 33159 33207
intro 33208
dne 33209
mp 33109 5455 33210
intro 33211
gen 33212
mp 549 33098 33213
intro 33214
dne 33215
intro 33216
mp 391 5455 5455
intro 33218
intro 33219
mp 552 5455 33220
intro 33221
dne 33222
mp 391 33217 33223
mp 33092 5455 33224
intro 33225
gen 33226
mp 555 5455 33227
intro 33228
dne 33229
intro 33230
gen 33231
mp 33042 33081 33232
gen 33233
mp 558 33030 33234
intro 33235
gen 20142
mp 546 33236 33237
intro 33238
= 261 24153
imp 33240 89
all 33241
imp 33242 89
+ 24930 142
= 127 33244
imp 33245 89
all 33246
imp 33247 89
imp 33248 89
imp 33243 33249
imp 33250 89
imp 24938 3387
imp 33251 33252
= 184 24224
imp 33254 89
all 33255
imp 33256 89
+ 24894 17
= 142 33258
imp 33259 89
all 33260
imp 33261 89
imp 33262 89
imp 33257 33263
imp 33264 89
= 7 24224
imp 33266 89
all 33267
imp 33268 89
+ 24894 5
= 142 33270
imp 33271 89
all 33272
imp 33273 89
imp 33274 89
imp 33269 33275
imp 33276 89
imp 33277 119
imp 33265 33278
all 33279
= 490 442
imp 33281 89
all 33282
imp 33283 89
imp 33284 89
imp 440 33285
imp 33286 89
= 490 454
imp 33288 89
all 33289
imp 33290 89
imp 33291 89
imp 453 33292
imp 33293 89
imp 33294 119
imp 33287 33295
all 33296
all 33297
all 33298
spec 467 5 5455
spec 33299 1 33300
spec 465 0 33301
spec 33280 17 33302
spec 33253 51 33303
mp 525 33304 5455
mp 485 33305 5455
intro 33306
mp 525 5455 5455
intro 33308
intro 33309
mp 527 5455 33310
intro 33311
dne 33312
mp 525 33307 33313
intro 33314
mp 513 5455 5455
intro 33316
intro 33317
mp 527 5455 33318
intro 33319
dne 33320
mp 513 33315 33321
intro 33322
mp 528 5455 5455
intro 33324
intro 33325
mp 530 5455 33326
intro 33327
dne 33328
mp 528 33323 33329
intro 33330
mp 530 5455 25551
intro 33332
dne 33333
mp 485 33331 33334
intro 33335
mp 531 33336 5455
mp 11036 5455 33337
intro 33338
gen 33339
mp 533 5455 33340
intro 33341
dne 33342
mp 11032 5455 33343
intro 33344
gen 33345
mp 536 5455 33346
intro 33347
dne 33348
intro 33349
gen 33350
gen 33351
mp 541 33239 33352
intro 33353
+ 936 17
= 33355 262
imp 33356 89
all 33357
imp 33358 89
imp 33359 89
imp 440 33360
imp 33361 89
+ 27209 127
= 33363 490
imp 33364 89
all 33365
imp 33366 89
imp 33367 89
imp 27032 33368
imp 33369 89
= 7 26407
imp 33371 89
all 33372
imp 33373 89
+ 27209 5
= 33375 490
imp 33376 89
all 33377
imp 33378 89
imp 33379 89
imp 33374 33380
imp 33381 89
imp 33382 306
imp 33370 33383
+ 27221 17
= 33385 575
imp 33386 89
all 33387
imp 33388 89
imp 33389 89
imp 26438 33390
imp 33391 89
= 7 26434
imp 33393 89
all 33394
imp 33395 89
+ 27221 5
= 33397 575
imp 33398 89
all 33399
imp 33400 89
imp 33401 89
imp 33396 33402
imp 33403 89
imp 33404 119
imp 33392 33405
all 33406
= 380 627
imp 33408 89
all 33409
imp 33410 89
imp 33411 89
imp 378 33412
imp 33413 89
= 392 627
imp 33415 89
all 33416
imp 33417 89
imp 33418 89
imp 391 33419
imp 33420 89
imp 33421 119
imp 33414 33422
all 33423
all 33424
spec 404 142 5455
spec 33425 406 33426
spec 33407 5 33427
spec 33384 1 33428
+ 26412 5
= 490 33430
imp 33431 89
all 33432
imp 33433 89
imp 33434 89
imp 33374 33435
imp 33436 89
imp 33437 33382
+ 27243 5
= 33439 575
imp 33440 89
all 33441
imp 33442 89
imp 33443 89
imp 979 33444
imp 33445 89
imp 988 33446
all 33447
= 627 413
imp 33449 89
all 33450
imp 33451 89
imp 33452 89
imp 411 33453
imp 33454 89
= 422 627
imp 33456 89
all 33457
imp 33458 89
imp 33459 89
imp 411 33460
imp 33461 89
imp 33455 33462
all 33463
all 33464
spec 433 142 5455
spec 33465 127 33466
spec 33448 17 33467
spec 33438 5 33468
mp 449 33469 5455
mp 33362 33429 33470
spec 33438 1 33468
mp 461 33472 5455
mp 32941 33471 33473
intro 33474
intro 33475
gen 33476
gen 33477
gen 33478
gen 33479
gen 33480
mp 468 33354 33481
intro 33482
mp 419 5455 32991
intro 33484
dne 33485
mp 411 5455 33486
spec 33357 1 5455
= 33003 1
subst 33489 413 142 26975 33010
mp 423 33488 33490
intro 33491
mp 33359 5455 33492
intro 33493
gen 33494
mp 416 26966 33495
intro 33496
dne 33497
mp 426 33487 33498
intro 33499
intro 33500
gen 33501
gen 33502
gen 33503
gen 33504
mp 434 33483 33505
intro 33506
imp 273 89
all 33508
= 269 33143
= 18789 19190
= 142 127
imp 33511 33512
= 18907 13
imp 33514 18189
all 33515
spec 46 127 5455
spec 33516 17 33517
spec 33513 268 33518
+ 30647 142
= 33520 1
+ 30204 127
+ 30647 127
= 33522 33523
= 284 263
imp 33525 89
all 33526
imp 33527 89
= 261 570
imp 33529 89
all 33530
imp 33531 89
+ 647 127
= 33533 490
+ 30204 142
= 33535 490
imp 33536 219
imp 33534 33537
imp 33532 33538
= 3987 1516
imp 33540 89
all 33541
imp 33542 89
+ 1329 142
= 33544 575
* 570 1
+ 33546 262
= 33547 575
imp 33548 219
imp 33545 33549
imp 33543 33550
all 33551
= 3102 2874
imp 33553 89
all 33554
imp 33555 89
+ 1517 262
= 33557 627
* 1516 1
+ 33559 17
= 33560 627
imp 33561 219
imp 33558 33562
imp 33556 33563
all 33564
all 33565
= 261 3193
imp 33567 89
all 33568
imp 33569 89
+ 2875 127
= 33571 1089
* 2874 1
+ 33573 17
= 33574 1089
imp 33575 219
imp 33572 33576
imp 33570 33577
all 33578
all 33579
all 33580
= 269 1426
= 272 1426
imp 33583 219
imp 33582 33584
imp 267 33585
all 33586
all 33587
all 33588
all 33589
spec 281 262 5455
spec 33590 142 33591
spec 33581 17 33592
spec 33566 127 33593
spec 33552 1 33594
spec 33539 5 33595
mp 33528 33596 5455
mp 273 33597 5455
mp 270 33598 5455
mp 123 11992 33599
= 3987 570
imp 33601 89
all 33602
imp 33603 89
= 33520 490
= 33522 490
imp 33606 811
imp 33605 33607
imp 33604 33608
= 3102 1516
imp 33610 89
all 33611
imp 33612 89
+ 1329 262
= 33614 575
+ 33546 142
= 33616 575
imp 33617 219
imp 33615 33618
imp 33613 33619
all 33620
= 2873 2874
imp 33622 89
all 33623
imp 33624 89
+ 1517 490
= 33626 627
imp 33627 33562
imp 33625 33628
all 33629
all 33630
spec 33581 127 33592
spec 33631 17 33632
spec 33621 5 33633
spec 33609 1 33634
mp 267 33635 5455
mp 270 33636 5455
mp 273 33637 5455
mp 219 33600 33638
subst 1232 5 1 33639 11027
subst 3183 1 5 33640 6675
refl 33143
law 33642
subst 33524 5 1 33641 33643
= 1 33533
refl 272
law 33646
subst 33645 272 262 5455 33647
subst 4487 272 33143 33644 33648
subst 33521 262 33143 33649 5455
mp 33510 33519 33650
mp 23462 5455 33651
intro 33652
gen 33653
mp 33509 5455 33654
intro 33655
dne 33656
mp 37 5455 33657
intro 33658
gen 33659
mp 383 5455 33660
intro 33661
dne 33662
intro 33663
mp 396 5455 5455
intro 33665
intro 33666
mp 398 5455 33667
intro 33668
dne 33669
mp 396 33664 33670
intro 33671
mp 398 5455 33220
intro 33673
dne 33674
mp 391 33672 33675
intro 33676
mp 399 33677 5455
intro 33678
mp 384 5455 5455
intro 33680
intro 33681
mp 386 5455 33682
intro 33683
dne 33684
mp 384 33679 33685
intro 33686
intro 23693
intro 33688
mp 386 5455 33689
intro 33690
dne 33691
mp 378 33687 33692
intro 33693
mp 387 33694 5455
intro 33695
intro 33696
gen 33697
gen 33698
gen 33699
gen 33700
mp 405 33507 33701
intro 33702
mp 320 5455 20152
spec 335 1 5455
mp 369 33705 5455
intro 33706
intro 33707
mp 338 33704 33708
intro 33709
intro 33710
gen 33711
gen 33712
gen 33713
gen 33714
mp 374 33703 33715
intro 33716
mp 324 18132 17574
mp 17939 5455 5455
intro 33719
intro 33720
mp 17941 5455 33721
intro 33722
dne 33723
= 0 127
imp 33725 89
= 2 142
imp 33727 89
all 33728
imp 33729 89
spec 12099 127 12100
spec 112 127 5455
mp 33730 33731 33732
subst 206 0 127 5455 12105
mp 1244 5455 33734
intro 33735
mp 33726 33733 33736
mp 849 33724 33737
imp 23462 202
= 32006 490
imp 33740 89
imp 2909 33741
imp 33742 89
imp 33512 307
imp 33744 89
imp 33743 33745
imp 18166 33746
spec 18195 17 18253
spec 33747 1 33748
mp 18157 33749 5455
mp 17935 33750 5455
mp 23462 5455 5455
intro 33752
intro 33753
mp 33739 33751 33754
intro 33755
dne 33756
intro 33757
mp 17932 5455 5455
intro 33759
intro 33760
mp 17934 5455 33761
intro 33762
dne 33763
mp 17932 33758 33764
intro 33765
mp 298 5455 5455
intro 33767
intro 33768
mp 17934 5455 33769
intro 33770
dne 33771
mp 298 33766 33772
intro 33773
mp 17935 33774 5455
mp 23462 5455 33775
intro 33776
gen 33777
mp 17937 33738 33778
intro 33779
dne 33780
intro 33781
mp 331 33782 18311
intro 33783
mp 328 33784 18319
intro 33785
mp 334 33786 5455
mp 37 5455 33787
intro 33788
gen 33789
mp 336 33718 33790
intro 33791
dne 33792
mp 119 5455 33793
intro 33794
mp 342 5455 5455
intro 33796
intro 33797
mp 353 5455 33798
intro 33799
dne 33800
mp 318 33801 5455
subst 3183 1 0 33802 6675
mp 340 5455 20836
intro 33804
dne 33805
mp 318 33806 5455
subst 306 0 1 33803 33807
mp 119 5455 33808
intro 33809
mp 1201 33795 33810
intro 33811
dne 33812
intro 33813
intro 33814
gen 33815
gen 33816
gen 33817
gen 33818
mp 360 33717 33819
intro 33820
= 262 208
imp 33822 89
all 33823
spec 251 142 5455
imp 26347 250
imp 27156 33826
spec 8040 183 8041
spec 33827 142 33828
spec 20139 17 20140
mp 17567 33830 17569
mp 27152 33829 33831
intro 18266
intro 33833
mp 293 5455 33834
intro 33835
dne 33836
mp 288 33832 33837
mp 2905 33825 33838
= 142 17
imp 305 89
imp 33840 33841
imp 33842 89
= 261 6
imp 33844 89
all 33845
imp 33846 89
* 208 142
+ 33848 127
= 33849 490
imp 33850 89
imp 33847 33851
imp 33852 89
* 208 17
+ 33854 5
= 33855 490
imp 33856 89
imp 188 33857
imp 33858 89
imp 26004 4292
imp 25871 33860
spec 229 142 5455
spec 33861 17 33862
+ 29144 17
= 33864 575
+ 58 142
= 33866 575
imp 33867 853
imp 33865 33868
imp 32367 33869
= 261 283
imp 33871 89
all 33872
imp 33873 89
+ 30286 127
= 33875 627
+ 23650 262
= 33877 627
imp 33878 219
imp 33876 33879
imp 33874 33880
all 33881
= 3987 260
imp 33883 89
all 33884
imp 33885 89
+ 11183 142
= 33887 1089
= 380 1089
imp 33889 219
imp 33888 33890
imp 33886 33891
all 33892
all 33893
= 269 1799
= 272 1799
imp 33896 219
imp 33895 33897
imp 267 33898
all 33899
all 33900
all 33901
all 33902
spec 281 490 5455
spec 33903 1 33904
spec 33589 5 33905
spec 33894 127 33906
spec 33882 17 33907
spec 33870 142 33908
mp 188 33909 5455
mp 33856 33910 5455
mp 33850 33911 5455
mp 20391 33863 33912
= 3987 183
imp 33914 89
all 33915
imp 33916 89
+ 26993 142
= 33918 575
+ 58 17
= 33920 575
imp 33921 26004
imp 33919 33922
imp 33917 33923
= 3102 283
imp 33925 89
all 33926
imp 33927 89
+ 30286 262
= 33929 627
+ 23650 127
= 33931 627
imp 33932 219
imp 33930 33933
imp 33928 33934
all 33935
= 2873 260
imp 33937 89
all 33938
imp 33939 89
+ 11183 490
= 33941 1089
imp 33942 33890
imp 33940 33943
all 33944
all 33945
spec 33589 127 33905
spec 33946 5 33947
spec 33936 142 33948
spec 33924 17 33949
mp 33847 33950 5455
mp 33850 33951 5455
mp 33856 33952 5455
mp 20561 33913 33953
mp 33840 5455 33954
+ 33848 5
= 33849 33956
= 18789 42
imp 33958 33840
spec 33516 5 33517
spec 33959 33848 33960
= 33918 1
= 33864 33920
subst 11661 142 17 33954 26974
refl 33855
law 33965
subst 33963 17 142 33964 33966
= 1 33864
subst 33968 33855 490 5455 33966
subst 8228 33855 33956 33967 33969
subst 33962 490 33956 33970 5455
mp 33957 33961 33971
mp 305 33955 33972
intro 33973
intro 33974
mp 33856 5455 5455
intro 33976
intro 33977
mp 33858 5455 33978
intro 33979
dne 33980
mp 33856 33975 33981
intro 33982
mp 188 5455 5455
intro 33984
intro 33985
mp 33858 5455 33986
intro 33987
dne 33988
mp 188 33983 33989
intro 33990
+ 674 17
= 33992 575
imp 33993 89
imp 17549 33994
imp 33995 89
subst 33996 262 208 5455 5455
mp 33859 33991 33997
intro 33998
mp 33850 5455 5455
intro 34000
intro 34001
mp 33852 5455 34002
intro 34003
dne 34004
mp 33850 33999 34005
intro 34006
mp 33847 5455 5455
intro 34008
intro 34009
mp 33852 5455 34010
intro 34011
dne 34012
mp 33847 34007 34013
intro 34014
= 3987 5
imp 34016 89
all 34017
imp 34018 89
+ 12344 142
= 34020 575
imp 34021 89
imp 34019 34022
imp 34023 89
subst 34024 262 208 5455 5455
mp 33853 34015 34025
mp 33843 5455 34026
intro 34027
gen 34028
mp 33824 33839 34029
intro 34030
dne 34031
intro 34032
intro 34033
gen 34034
gen 34035
gen 34036
gen 34037
gen 34038
gen 34039
mp 317 33821 34040
intro 34041
s 33520
+ 34043 1
= 34044 33520
imp 34045 89
all 34046
imp 34047 89
spec 196 269 5455
+ 33533 1
= 34050 33520
imp 34051 89
all 34052
imp 34053 89
= 34044 33533
imp 34055 89
all 34056
imp 34057 89
+ 32819 262
s 34059
+ 34060 1
+ 32089 142
= 34061 34062
imp 34063 89
all 34064
imp 34065 89
+ 34062 1
= 34067 5
imp 34068 89
all 34069
imp 34070 89
= 34061 5
imp 34072 89
all 34073
imp 34074 89
imp 34071 34075
imp 34066 34076
* 1516 142
+ 34078 490
s 34079
+ 34080 1
= 34081 17
imp 34082 89
all 34083
imp 34084 89
= 34081 5
imp 34086 89
all 34087
imp 34088 89
imp 123 34089
imp 34085 34090
all 34091
s 269
spec 140 34093 5455
spec 34092 272 34094
spec 34077 269 34095
+ 30647 263
+ 34097 1
= 34098 33533
imp 34099 89
all 34100
imp 34101 89
= 34044 34097
imp 34103 89
all 34104
imp 34105 89
+ 32819 570
= 34061 34107
imp 34108 89
all 34109
imp 34110 89
+ 34107 1
= 34112 5
imp 34113 89
all 34114
imp 34115 89
imp 34116 34075
imp 34111 34117
spec 34092 33179 34094
spec 34118 272 34119
+ 30647 260
+ 34121 1
= 34122 34097
imp 34123 89
all 34124
imp 34125 89
= 34044 34121
imp 34127 89
all 34128
imp 34129 89
+ 32819 263
= 34061 34131
imp 34132 89
all 34133
imp 34134 89
+ 34131 1
= 34136 5
imp 34137 89
all 34138
imp 34139 89
imp 34140 34075
imp 34135 34141
+ 268 283
spec 34092 34143 34094
spec 34142 33179 34144
= 34093 34143
= 34043 1
imp 34147 34075
spec 125 34093 5455
spec 34148 34143 34149
= 1 34121
addS 268 127
law 34152
refl 34143
law 34154
subst 34151 34143 34093 34153 34155
mp 34146 34150 34156
mp 34130 34145 34157
+ 30647 1
= 34159 30647
imp 34160 89
all 34161
imp 34162 89
+ 32819 1
= 34164 32819
imp 34165 89
all 34166
imp 34167 89
+ 32819 5
= 34136 34169
imp 34170 89
all 34171
imp 34172 89
imp 34019 34173
imp 34168 34174
+ 34078 1
= 34176 34078
imp 34177 89
all 34178
imp 34179 89
+ 34078 17
+ 34181 1
+ 34078 5
= 34182 34183
imp 34184 89
all 34185
imp 34186 89
imp 123 34187
imp 34180 34188
all 34189
+ 25413 1
= 34191 127
imp 34192 89
all 34193
imp 34194 89
+ 25413 17
+ 34196 1
= 34197 150
imp 34198 89
all 34199
imp 34200 89
imp 123 34201
imp 34195 34202
all 34203
all 34204
spec 159 268 5455
spec 34205 268 34206
spec 34190 283 34207
spec 34175 260 34208
spec 107 268 5455
mp 34163 34209 34210
mp 267 34211 5455
mp 34126 34158 34212
mp 34106 34120 34213
+ 647 1
= 34215 33533
imp 34216 89
all 34217
imp 34218 89
= 34098 647
imp 34220 89
all 34221
imp 34222 89
= 34112 32089
imp 34224 89
all 34225
imp 34226 89
= 32090 5
imp 34228 89
all 34229
imp 34230 89
imp 34231 34116
imp 34227 34232
+ 34078 1516
+ 34234 1
= 34235 17
imp 34236 89
all 34237
imp 34238 89
= 34235 5
imp 34240 89
all 34241
imp 34242 89
imp 123 34243
imp 34239 34244
all 34245
spec 140 33179 5455
spec 34246 271 34247
spec 34233 272 34248
* 263 183
+ 34250 1
= 34251 647
imp 34252 89
all 34253
imp 34254 89
= 34098 34250
imp 34256 89
all 34257
imp 34258 89
* 570 283
= 34112 34260
imp 34261 89
all 34262
imp 34263 89
+ 34260 1
= 34265 5
imp 34266 89
all 34267
imp 34268 89
imp 34269 34116
imp 34264 34270
spec 34246 33175 34247
spec 34271 271 34272
= 33179 33175
= 34097 1
imp 34275 34116
spec 125 33179 5455
spec 34276 33175 34277
= 1 34250
mulS 260 5
law 34280
refl 33175
law 34282
subst 34279 33175 33179 34281 34283
mp 34274 34278 34284
mp 34259 34273 34285
= 34265 1329
imp 34287 89
all 34288
imp 34289 89
imp 17549 34290
imp 32818 34291
= 2873 1516
imp 34293 89
all 34294
imp 34295 89
= 32099 1517
imp 34297 89
all 34298
imp 34299 89
imp 123 34300
imp 34296 34301
all 34302
= 3885 127
imp 34304 89
all 34305
imp 34306 89
* 2874 17
+ 34308 1
= 34309 163
imp 34310 89
all 34311
imp 34312 89
imp 123 34313
imp 34307 34314
all 34315
all 34316
spec 172 260 5455
spec 34317 260 34318
spec 34303 6 34319
spec 34292 1 34320
mp 32814 34321 32852
mp 201 34322 5455
mp 34255 34286 34323
mp 34223 34249 34324
= 272 272
spec 34217 17 5455
mp 34326 34327 33647
intro 34328
mp 34219 34325 34329
mp 34102 34214 34330
mp 34058 34096 34331
= 272 269
= 33533 1
imp 34334 34071
spec 125 272 5455
spec 34335 269 34336
= 1 33520
refl 269
law 34339
subst 34338 269 262 5455 34340
subst 34334 262 269 34341 5455
mp 34333 34337 34342
mp 34054 34332 34343
mp 34048 34049 34344
intro 34345
imp 219 89
spec 258 1 5455
spec 257 5 34348
mp 34347 34349 5455
mp 201 34346 34350
intro 34351
dne 34352
intro 34353
intro 34354
intro 34355
gen 34356
gen 34357
gen 34358
gen 34359
gen 34360
gen 34361
mp 282 34042 34362
intro 34363
imp 3183 89
spec 224 5 29355
mp 219 34366 19902
spec 31784 1 31785
subst 3183 1 5 5455 6675
mp 119 34368 34369
mp 123 5455 34370
intro 34371
mp 34365 34367 34372
intro 34373
gen 34374
gen 34375
mp 259 34364 34376
intro 34377
spec 213 1 5455
mp 207 34379 20114
intro 34380
gen 34381
mp 252 34378 34382
intro 34383
imp 132 89
= 236 235
= 235 11038
imp 34387 17598
imp 30028 34388
imp 1729 11040
all 34390
spec 241 5 5455
spec 34391 17 34392
spec 34389 1 34393
imp 31626 853
spec 221 17 5455
spec 34395 5 34396
mp 34385 34397 5455
mp 864 34394 34398
* 127 6
= 1 34400
refl 235
law 34402
subst 34401 235 236 5455 34403
mp 34386 34399 34404
subst 1232 5 17 34405 11027
mp 37 5455 34406
intro 34407
= 11038 235
imp 34409 23462
imp 147 34410
* 142 208
= 34412 236
imp 34413 8183
imp 12080 34414
all 34415
spec 241 17 5455
spec 34416 5 34417
spec 34411 1 34418
mp 132 34419 5455
mp 237 34420 5455
mp 37 5455 34421
intro 34422
mp 34385 34408 34423
intro 34424
dne 34425
intro 34426
gen 34427
gen 34428
gen 34429
mp 245 34384 34430
intro 34431
= 31237 0
= 142 143
= 1 27799
refl 17909
law 34436
subst 34435 17909 127 17911 34437
subst 34434 0 1 11932 34438
subst 4023 128 17 5455 34439
intro 34440
= 33181 0
= 28252 0
imp 34443 206
spec 233 64 5455
spec 34444 1 34445
+ 11508 5
= 34447 1
= 1 31635
mulS 1 5
law 34450
refl 31237
law 34452
subst 34449 31237 33181 34451 34453
subst 34448 31237 0 5455 34454
mp 34442 34446 34455
mp 206 34441 34456
intro 34457
+ 34400 31237
+ 34400 0
= 34459 34460
+ 1 31635
= 34462 8072
= 31635 0
imp 34463 34464
+ 1 31640
= 34466 13
= 31640 5
imp 34467 34468
all 34469
spec 46 31237 5455
spec 34470 0 34471
spec 34465 34400 34472
* 142 183
+ 34474 31635
= 34475 1
* 128 6
* 19534 183
= 34478 1
* 17 6
* 127 183
= 34481 1
+ 34474 0
= 1 34483
add0 34400
law 34485
refl 34460
law 34487
subst 34484 34460 34400 34486 34488
= 1 34474
refl 34400
law 34491
subst 34490 34400 34480 5455 34492
subst 34482 34400 34460 34489 34493
* 1 183
= 34478 34495
refl 34477
law 34497
subst 34496 128 17 5455 34498
subst 34479 34480 34460 34494 34499
+ 16372 127
+ 64 34501
+ 1 34502
= 1 34478
* 19190 27785
+ 5 142
* 34506 22379
= 34507 1
+ 1 64
+ 34509 34501
+ 30299 1
+ 5 28252
= 34511 34512
spec 22 64 27576
spec 34513 34501 34514
* 1 27785
* 127 27785
+ 34516 34517
* 5 22379
* 142 22379
+ 34519 34520
= 34521 1
+ 34509 34517
+ 30299 34520
= 34524 34511
= 34520 1
+ 127 16372
spec 18790 16372 18791
+ 28414 163
+ 16953 161
= 34530 1
+ 127 163
+ 142 161
= 34533 143
refl 34532
law 34535
subst 34534 163 16372 21591 34536
= 34530 30584
spec 53 127 5455
refl 34529
law 34540
subst 34538 28414 127 34539 34541
subst 34531 34532 34527 34537 34542
* 142 246
+ 16953 1202
= 34544 34545
spec 30369 51 30370
spec 34546 5 34547
subst 34526 34529 34527 34543 34548
subst 34526 34527 34501 34528 34549
refl 34523
law 34551
subst 34525 34517 34501 34550 34552
+ 1 34520
= 34521 34554
= 34519 1
+ 52 64
+ 27626 11508
+ 1 11508
= 34558 34559
refl 34557
law 34561
subst 34560 52 1 11945 34562
spec 27692 5 27693
subst 34556 34557 34509 34563 34564
refl 34518
law 34566
subst 34555 34516 34509 34565 34567
subst 34522 34523 34510 34553 34568
* 34506 1
+ 59 1202
= 34570 34571
spec 79 127 27703
spec 34572 27785 34573
subst 34508 34518 34510 34569 34574
subst 34508 34510 34503 34515 34575
* 19190 6
* 34506 183
= 34578 34570
refl 34577
law 34580
subst 34579 6 27785 30067 34581
spec 18790 1 18791
subst 34496 128 19190 34583 34498
subst 34479 34577 34505 34582 34584
subst 34479 34505 34503 34576 34585
subst 34504 34477 34503 34586 34498
+ 34501 34509
+ 2198 142
+ 34589 30299
= 34590 1
+ 64 127
+ 1 34592
+ 16372 34593
+ 11508 142
+ 5 34595
+ 2198 34596
= 34597 1
+ 16372 34592
+ 1 34599
+ 2198 34595
+ 5 34601
= 34602 8
+ 2198 28252
+ 11508 29508
= 34604 34605
spec 30476 64 30477
spec 34606 127 34607
refl 34600
law 34609
subst 34603 34599 34502 34608 34610
spec 30476 1 30477
spec 29510 34592 34612
subst 34598 34600 34503 34611 34613
+ 127 34509
+ 16372 34615
+ 142 30299
+ 2198 34617
= 34618 29508
= 34617 1
+ 127 64
+ 1 34621
+ 142 11508
+ 5 34623
= 34624 8
spec 18790 64 18791
refl 34622
law 34627
subst 34625 34621 34592 34626 34628
spec 22433 64 28032
subst 34620 34622 34593 34629 34630
refl 34616
law 34632
subst 34619 34615 34593 34631 34633
+ 34589 1
+ 2198 143
= 34635 34636
+ 1124 5
+ 34638 1
= 34639 30472
all 34640
spec 23 16372 5455
spec 34641 127 34642
spec 34637 34509 34643
subst 34591 34616 34594 34634 34644
subst 34591 34594 34503 34614 34645
+ 34501 31237
+ 34589 31635
= 34648 34635
= 31635 1
= 31635 59
subst 34651 6 27785 30067 34453
subst 34650 34516 34509 34565 34652
refl 34647
law 34654
subst 34649 31237 34509 34653 34655
= 34475 34462
= 34474 1
= 34474 1202
subst 34659 6 27785 30067 34492
subst 34658 34517 34501 34550 34660
refl 34459
law 34662
subst 34657 34400 34501 34661 34663
subst 34476 34647 34588 34656 34664
subst 34476 34588 34503 34646 34665
subst 34476 34503 34477 34587 34666
subst 34476 34477 34460 34500 34667
mp 34461 34473 34668
mp 34433 34458 34669
mp 23462 5455 34670
intro 34671
gen 34672
mp 131 5455 34673
intro 34674
dne 34675
intro 34676
intro 34677
gen 34678
gen 34679
gen 34680
mp 242 34432 34681
intro 34682
+ 5 208
= 34684 0
= 208 0
imp 34685 34686
imp 232 34687
all 34688
= 8072 0
imp 34690 1762
ind 232
mp 34691 34692 23622
= 9 0
nz 8
law 34695
s 18
= 34697 1
+ 17 6
= 1 34699
addS 5 1
law 34701
refl 34684
law 34703
subst 34700 34684 9 34702 34704
subst 34698 34684 0 5455 34705
mp 34694 34696 34706
intro 34707
dne 34708
intro 34709
intro 34710
gen 34711
mp 34689 34693 34712
gen 34713
mp 234 34683 34714
intro 34715
spec 26350 1 26351
spec 17551 5 34717
spec 25242 1 25243
mp 123 34719 5455
mp 202 34720 5455
mp 201 34718 34721
mp 219 34722 5455
mp 26332 26333 34723
intro 34724
dne 34725
intro 34726
intro 34727
gen 34728
gen 34729
mp 230 34716 34730
intro 34731
mp 207 34379 5455
spec 772 1 5455
+ 260 5
= 34735 1
= 1 148
refl 150
law 34738
subst 34737 150 17 5455 34739
subst 1312 17 150 34740 11312
= 34735 143
+ 51 19190
+ 127 208
+ 142 6
= 1 34745
= 34745 1
+ 142 27785
= 34748 1
+ 51 19534
= 34750 246
refl 22429
law 34752
subst 34751 128 19190 34583 34753
+ 142 246
+ 51 143
= 34755 34756
spec 28024 51 28025
spec 34757 1 34758
subst 34749 22429 34743 34754 34759
= 34745 143
refl 34744
law 34762
subst 34761 208 246 24202 34763
subst 34747 22428 34743 34760 34764
subst 34746 34744 34743 34765 34763
+ 22381 1
+ 22426 5
= 34768 1
+ 22426 1
= 34770 34756
spec 29523 127 29524
spec 34771 1 34772
subst 34769 22429 34743 34754 34773
= 34735 13
refl 284
law 34776
subst 34775 283 22381 28574 34777
subst 34736 34767 34743 34774 34778
subst 34736 34743 34744 34766 34779
subst 34742 208 5 23645 34780
subst 34736 150 17 34741 34781
mp 17542 34734 34782
intro 34783
mp 774 5455 34784
intro 34785
gen 34786
mp 211 34733 34787
intro 34788
dne 34789
mp 17545 5455 34790
intro 34791
= 127 128
subst 34793 0 1 11932 22155
subst 3387 25 5 5455 34794
mp 37 5455 34795
intro 34796
dne 34797
mp 17545 5455 34798
intro 34799
mp 207 34792 34800
intro 34801
dne 34802
mp 17545 5455 34803
intro 34804
gen 34805
mp 122 5455 34806
intro 34807
dne 34808
intro 34809
intro 34810
gen 34811
gen 34812
mp 226 34732 34813
intro 34814
imp 201 89
= 8 183
imp 34817 89
all 34818
imp 34819 89
imp 34816 34820
all 34821
imp 221 34822
all 34823
imp 112 89
imp 34825 1915
all 34826
ind 221
mp 112 5455 12102
intro 34829
dne 34830
intro 34831
gen 34832
mp 34827 34828 34833
spec 190 1 5455
spec 189 17 34835
spec 34395 1 5455
imp 1021 33847
spec 190 17 5455
spec 34838 1 34839
mp 136 34840 5455
subst 26347 208 5 23645 34841
mp 17545 5455 34842
intro 34843
mp 819 34837 34844
mp 811 34836 34845
subst 31622 208 5 23645 34846
mp 17449 5455 34847
intro 34848
gen 34849
mp 211 34733 34850
intro 34851
dne 34852
mp 34820 5455 34853
intro 34854
spec 112 6 5455
subst 31555 0 1 11932 34856
mp 34820 5455 34857
intro 34858
mp 207 34855 34859
intro 34860
dne 34861
intro 34862
gen 34863
intro 34864
gen 34865
mp 34824 34834 34866
mp 222 34815 34867
intro 34868
imp 34686 89
= 6 208
imp 34871 89
all 34872
imp 34873 89
imp 34870 34874
imp 213 34875
all 34876
= 0 208
imp 34878 89
all 34879
imp 34880 89
imp 1771 34881
ind 213
dne 20868
intro 34884
mp 34882 34883 34885
= 208 208
spec 34872 1 5455
refl 208
law 34889
mp 34887 34888 34890
intro 34891
intro 34892
intro 34893
gen 34894
mp 34877 34886 34895
mp 214 34869 34896
intro 34897
mp 201 34718 5455
spec 125 1 5455
spec 124 5 34900
subst 1232 5 1 5455 11027
mp 3183 34901 34902
mp 219 34899 34903
mp 26332 26333 34904
intro 34905
intro 34906
gen 34907
gen 34908
mp 205 34898 34909
intro 34910
nz 1
law 34912
= 34684 18707
+ 1 6
= 34915 8072
= 6 0
imp 34916 34917
+ 1 183
= 34919 13
= 183 5
imp 34920 34921
all 34922
spec 46 208 5455
spec 34923 0 34924
spec 34918 5 34925
= 34699 1
= 1 22149
refl 18707
law 34929
subst 34928 18707 5 18709 34930
subst 30038 5 18707 34931 5455
+ 17 27785
= 34933 1
+ 17 246
= 34935 30047
spec 27868 51 27869
spec 34936 1 34937
subst 34934 29024 30035 30045 34938
= 34699 25
subst 34940 208 246 24202 34704
subst 34927 29023 30035 34939 34941
subst 34927 30035 7 30072 34942
subst 34927 7 18707 34932 34943
mp 34914 34926 34944
mp 34686 34913 34945
mp 89 5455 34946
intro 34947
gen 34948
mp 194 5455 34949
intro 34950
dne 34951
intro 34952
gen 34953
mp 197 34911 34954
intro 34955
spec 32365 1 5455
+ 283 5
= 34958 208
= 1 150
refl 25
law 34961
subst 34960 25 5 5455 34962
subst 1232 5 25 34963 11027
= 34958 1
+ 51 42
s 25
s 150
= 1 34968
= 34968 1
+ 42 51
+ 19156 51
= 34972 1
+ 1 22379
spec 29025 17 29027
+ 1 22399
+ 5 22401
= 34977 8
refl 34976
law 34979
subst 34978 22399 22379 22400 34980
+ 19156 1
= 34982 27866
spec 22 17 27576
spec 34983 51 34984
subst 34973 34976 34974 34981 34985
subst 34973 34974 34966 34975 34986
s 42
= 1 34972
+ 42 0
s 34990
+ 19156 0
s 34992
= 34993 208
add0 42
law 34995
refl 34991
law 34997
subst 34994 34990 42 34996 34998
addS 42 0
law 35000
subst 34973 34991 34988 34999 35001
refl 34971
law 35003
subst 34989 34971 34988 35002 35004
= 34968 208
refl 34967
law 35007
subst 35006 25 42 19193 35008
subst 34970 34988 34971 35005 35009
subst 34970 34971 34966 34987 35010
subst 34969 34967 34966 35011 35008
+ 22381 5
= 35013 1
+ 51 150
= 35015 246
refl 30047
law 35017
subst 35016 25 42 19193 35018
= 34767 22429
spec 29523 17 29524
spec 35020 1 35021
subst 35014 30047 34966 35019 35022
= 34958 13
refl 184
law 35025
subst 35024 183 22379 22416 35026
subst 34965 30046 34966 35023 35027
subst 34965 34966 34967 35012 35028
subst 34959 25 5 34964 35029
mp 185 34957 35030
intro 35031
mp 32367 5455 35032
intro 35033
gen 35034
mp 122 5455 35035
intro 35036
dne 35037
intro 35038
gen 35039
gen 35040
mp 191 34956 35041
intro 35042
spec 145 1 5455
+ 128 5
= 35045 18
= 19670 128
= 19534 127
imp 35047 35048
= 25817 8
= 25816 5
imp 35050 35051
all 35052
spec 40 128 5455
spec 35053 17 35054
spec 35049 5 35055
+ 19534 17
= 35057 1
+ 1 19156
+ 148 5
= 1 35060
= 35060 1
+ 19453 5
= 35063 1
+ 5 19190
spec 32 127 27884
+ 17 19534
= 35067 25
refl 27866
law 35069
subst 35068 128 19190 34583 35070
+ 19453 1
+ 17 143
= 35072 35073
spec 27534 127 27535
spec 35074 1 35075
subst 35064 27866 35065 35071 35076
subst 35064 35065 35059 35066 35077
= 35060 13
refl 174
law 35080
subst 35079 150 19156 19478 35081
subst 35062 34982 35059 35078 35082
subst 35061 174 35059 35083 35081
+ 19190 5
+ 34506 17
= 35086 1
+ 1 150
+ 5 148
= 35089 8
refl 35088
law 35091
subst 35090 150 19156 19478 35092
+ 34506 1
= 35094 22432
spec 22 127 27576
spec 35095 5 35096
subst 35087 35088 35059 35093 35097
= 35057 42
refl 35045
law 35100
subst 35099 128 19190 34583 35101
subst 35058 35085 35059 35098 35102
subst 35058 35059 174 35084 35103
subst 35058 174 18 5455 35104
mp 35046 35056 35105
mp 129 35044 35106
intro 35107
mp 147 5455 35108
intro 35109
gen 35110
mp 177 5455 35111
intro 35112
dne 35113
intro 35114
gen 35115
gen 35116
gen 35117
mp 182 35043 35118
intro 35119
= 32006 161
imp 35121 89
all 35122
imp 35123 89
= 7203 1627
imp 35125 89
all 35126
imp 35127 89
+ 16372 1202
+ 1627 35129
= 35130 161
spec 35126 35129 5455
+ 2198 64
+ 7202 35133
= 35134 674
= 1 15679
refl 941
law 35137
subst 35136 941 142 5455 35138
subst 11661 142 941 35139 26974
* 15679 5
+ 2198 35141
+ 7202 35142
* 15679 1
= 35143 35144
= 1 19534
refl 128
law 35147
subst 35146 128 17 5455 35148
subst 1312 17 128 35149 11312
= 35143 1
+ 16372 1124
+ 12344 35152
+ 64 35153
* 941 128
* 15679 19534
= 1 35156
= 35156 1
+ 5 262
* 35159 19190
+ 17 490
* 35161 34506
= 35162 1
+ 64 16372
+ 12344 1124
+ 35164 35165
+ 11508 2198
+ 491 17078
+ 35167 35168
= 35169 1
+ 16372 35165
+ 64 35171
+ 2198 35168
+ 11508 35173
= 35174 28252
+ 2198 27504
+ 491 29508
= 35176 35177
spec 30476 12344 30477
spec 35178 1124 35179
refl 35172
law 35181
subst 35175 35171 35153 35180 35182
+ 35167 1
= 35184 34605
spec 28361 16372 28362
spec 35185 35165 35186
subst 35170 35172 35154 35183 35187
* 5 19190
* 262 19190
+ 35189 35190
* 17 34506
* 490 34506
+ 35192 35193
= 35194 1
+ 35164 35190
+ 35167 35193
= 35197 35184
= 35193 1
+ 1469 1627
+ 6861 7202
= 35201 1
+ 12344 1627
+ 491 7202
= 35204 27504
spec 13525 127 13526
refl 35203
law 35207
subst 35205 1627 1124 35206 35208
+ 1 7202
= 35201 35210
refl 35200
law 35212
subst 35211 1469 12344 28093 35213
subst 35202 35203 35165 35209 35214
* 490 8
+ 6861 1841
= 35216 35217
spec 19953 1 19954
spec 35218 127 35219
subst 35199 35200 35165 35215 35220
refl 35196
law 35222
subst 35198 35190 35165 35221 35223
+ 1 35193
= 35194 35225
= 35192 1
+ 59 16372
+ 69 2198
= 35229 30321
refl 35228
law 35231
subst 35230 59 64 16409 35232
spec 27642 1 27643
spec 72 127 35234
subst 35227 35228 35164 35233 35235
refl 35191
law 35237
subst 35226 35189 35164 35236 35238
subst 35195 35196 35166 35224 35239
* 35161 1
+ 70 1841
= 35241 35242
* 150 1
+ 788 59
= 35244 35245
all 35246
spec 80 5 5455
spec 35247 262 35248
spec 35243 19190 35249
subst 35163 35191 35166 35240 35250
subst 35163 35166 35154 35188 35251
* 35159 128
* 35161 19534
= 35254 35241
refl 35253
law 35256
subst 35255 128 19190 34583 35257
* 1 19534
= 35156 35259
spec 19261 5 19262
refl 35155
law 35262
subst 35260 941 35159 35261 35263
subst 35158 35253 35160 35258 35264
subst 35158 35160 35154 35252 35265
subst 35157 35155 35154 35266 35263
+ 12344 16372
+ 64 35268
+ 1124 35269
+ 491 2198
+ 11508 35271
+ 17078 35272
= 35273 1
+ 1124 35268
+ 64 35275
+ 17078 35271
+ 11508 35277
= 35278 28252
= 35277 1
+ 1124 16372
+ 12344 35281
+ 17078 2198
+ 491 35283
= 35284 27504
+ 17078 1
+ 1 17078
= 35286 35287
spec 15 1124 5455
spec 35288 16372 35289
refl 35282
law 35291
subst 35285 35281 35152 35290 35292
+ 17078 27504
+ 491 35286
= 35294 35295
+ 17175 8
+ 17175 1
+ 5 35298
= 35297 35299
all 35300
spec 34 1124 5455
spec 35301 12344 35302
spec 35296 16372 35303
subst 35280 35282 35153 35293 35304
refl 35276
law 35306
subst 35279 35275 35153 35305 35307
+ 17078 28252
+ 11508 35286
= 35309 35310
spec 35301 64 35302
spec 35311 35268 35312
subst 35274 35276 35154 35308 35313
* 941 1
+ 16372 35315
+ 1124 35316
+ 17078 35142
= 35318 35286
= 35142 1
+ 64 12344
+ 16372 35321
+ 11508 491
+ 2198 35323
= 35324 1
+ 16372 12344
+ 64 35326
+ 2198 491
+ 11508 35328
= 35329 28252
spec 30322 12344 30323
refl 35327
law 35332
subst 35330 35326 35268 35331 35333
spec 34606 12344 34607
subst 35325 35327 35269 35334 35335
= 35142 29508
= 35141 1
* 35159 1
* 35161 5
= 35340 1
+ 59 1469
+ 69 6861
= 35343 1
+ 64 1469
+ 11508 6861
= 35346 28252
refl 35345
law 35348
subst 35347 1469 12344 28093 35349
= 35343 19922
refl 35342
law 35352
subst 35351 59 64 16409 35353
subst 35344 35345 35321 35350 35354
spec 35243 1 35249
subst 35341 35342 35321 35355 35356
= 35141 64
refl 35315
law 35359
subst 35358 941 35159 35261 35360
subst 35338 35339 35321 35357 35361
refl 35316
law 35363
subst 35337 35315 35321 35362 35364
subst 35320 35322 35269 35336 35365
refl 35317
law 35367
subst 35319 35316 35269 35366 35368
+ 1 35142
= 35143 35370
+ 1627 35316
refl 35372
law 35373
subst 35371 1627 1124 35206 35374
subst 35151 35317 35270 35369 35375
subst 35151 35270 35154 35314 35376
subst 35151 35154 35155 35267 35377
subst 35145 128 17 35150 35378
subst 35135 941 142 35140 35379
mp 35131 35132 35380
intro 35381
mp 35128 5455 35382
intro 35383
gen 35384
mp 131 5455 35385
intro 35386
dne 35387
mp 35124 5455 35388
intro 35389
gen 35390
mp 146 5455 35391
intro 35392
dne 35393
intro 35394
intro 35395
gen 35396
gen 35397
gen 35398
gen 35399
mp 173 35120 35400
intro 35401
+ 22372 1
= 35403 148
imp 35404 89
all 35405
imp 35406 89
+ 1630 1
= 35408 22372
imp 35409 89
all 35410
imp 35411 89
+ 22372 8
= 35413 148
spec 35410 8 5455
+ 1630 18
= 35416 19190
+ 15679 1
= 35416 35418
= 35416 1
+ 5 22423
+ 1 35421
+ 941 128
+ 15679 19534
= 1 35424
= 35424 1
+ 35159 19190
+ 35161 34506
= 35428 1
+ 1 22423
+ 5 35430
spec 32 22423 27884
+ 262 19190
+ 5 35433
+ 490 34506
+ 17 35435
= 35436 25
= 35435 1
+ 1 22372
+ 5 1630
= 35440 8
spec 19261 127 19262
refl 35439
law 35443
subst 35441 22372 22423 35442 35444
+ 575 8
+ 5 2293
= 35446 35447
all 35448
spec 34 262 5455
spec 35449 1 35450
spec 19147 127 35451
subst 35438 35439 35430 35445 35452
refl 35434
law 35454
subst 35437 35433 35430 35453 35455
+ 35161 1
+ 17 1792
= 35457 35458
spec 27534 262 27535
spec 35459 19190 35460
subst 35429 35434 35431 35456 35461
subst 35429 35431 35422 35432 35462
+ 35159 128
+ 35161 19534
= 35465 35457
refl 35464
law 35467
subst 35466 128 19190 34583 35468
+ 1 19534
= 35424 35470
refl 35423
law 35472
subst 35471 941 35159 35261 35473
subst 35426 35464 35427 35469 35474
subst 35426 35427 35422 35463 35475
subst 35425 35423 35422 35476 35473
+ 22423 13
+ 142 490
+ 35479 19606
= 35480 1
+ 1 35159
+ 127 35482
+ 5 35161
+ 142 35484
= 35485 1
+ 127 35159
+ 1 35487
+ 142 35161
+ 5 35489
= 35490 8
+ 142 25
= 35492 35073
spec 28024 5 28025
spec 35493 262 35494
refl 35488
law 35496
subst 35491 35487 35421 35495 35497
spec 22433 35159 28032
subst 35486 35488 35422 35498 35499
+ 262 13
+ 127 35501
+ 490 19606
+ 142 35503
= 35504 143
= 35503 1
+ 1 941
+ 5 15679
= 35508 8
refl 35507
law 35510
subst 35509 941 35159 35261 35511
spec 19147 5 35451
subst 35506 35507 35482 35512 35513
refl 35502
law 35515
subst 35505 35501 35482 35514 35516
+ 35479 1
+ 142 1792
= 35518 35519
= 19681 28021
all 35521
spec 23 127 5455
spec 35522 262 35523
spec 35520 13 35524
subst 35481 35502 35483 35517 35525
subst 35481 35483 35422 35500 35526
+ 22423 8
+ 35479 18
= 35529 35518
refl 35528
law 35531
subst 35530 8 13 19632 35532
+ 1 18
= 35416 35534
refl 35413
law 35536
subst 35535 22372 22423 35442 35537
subst 35420 35528 35478 35533 35538
subst 35420 35478 35422 35527 35539
subst 35420 35422 35423 35477 35540
subst 35419 128 17 35150 35541
subst 35417 941 142 35140 35542
mp 35414 35415 35543
intro 35544
mp 35412 5455 35545
intro 35546
gen 35547
mp 131 5455 35548
intro 35549
dne 35550
mp 35407 5455 35551
intro 35552
gen 35553
mp 146 5455 35554
intro 35555
dne 35556
intro 35557
intro 35558
gen 35559
gen 35560
gen 35561
gen 35562
mp 160 35402 35563
intro 35564
= 22431 17
spec 20389 8 5455
+ 262 18
= 35568 1
= 35568 13
= 1 25816
subst 35571 19534 127 5455 25941
subst 1499 127 19534 35572 14483
+ 1 34506
+ 25816 5
= 1 35575
= 35575 1
+ 26109 5
= 35578 1
+ 5 18789
spec 32 142 27884
+ 17 941
= 35582 25
spec 18908 1 18909
refl 22432
law 35585
subst 35583 143 18789 35584 35586
+ 26109 1
+ 17 1419
= 35588 35589
spec 27534 142 27535
spec 35590 1 35591
subst 35579 22432 35580 35587 35592
subst 35579 35580 35574 35581 35593
= 35575 13
spec 18908 5 18909
refl 19670
law 35597
subst 35595 19534 34506 35596 35598
subst 35577 35094 35574 35594 35599
subst 35576 19670 35574 35600 35598
+ 142 13
+ 262 19606
= 35603 1
+ 5 25816
= 35605 8
refl 35470
law 35607
subst 35606 19534 34506 35596 35608
spec 19148 1 19149
spec 28023 5 35610
subst 35604 35470 35574 35609 35611
= 35568 1419
refl 22431
law 35614
subst 35613 8 13 19632 35615
subst 35569 35602 35574 35612 35616
subst 35569 35574 19670 35601 35617
subst 35570 19534 127 35573 35618
subst 35569 128 17 35150 35619
mp 35566 35567 35620
intro 35621
mp 20391 5455 35622
intro 35623
gen 35624
mp 131 5455 35625
intro 35626
dne 35627
mp 1729 5455 35628
intro 35629
gen 35630
mp 131 5455 35631
intro 35632
dne 35633
intro 35634
intro 35635
gen 35636
gen 35637
gen 35638
mp 141 35565 35639
intro 35640
= 18707 1
spec 121 0 5455
= 22149 1
subst 35644 5 1 5455 18709
mp 35642 35643 35645
intro 35646
intro 35647
gen 35648
gen 35649
mp 126 35641 35650
intro 35651
= 24175 208
spec 115 51 5455
= 1 6
subst 35655 208 246 24202 34890
subst 24180 246 208 35656 24177
mp 35653 35654 35657
intro 35658
gen 35659
mp 118 35652 35660
intro 35661
spec 110 1 5455
mp 3 35663 18103
intro 35664
gen 35665
mp 113 35662 35666
intro 35667
= 8072 1
spec 105 0 5455
mp 35669 35670 24185
intro 35671
gen 35672
mp 108 35668 35673
intro 35674
* 1 0
= 35676 0
spec 100 0 5455
mul0 1
law 35679
mp 35677 35678 35680
intro 35681
gen 35682
mp 103 35675 35683
intro 35684
spec 95 1 5455
mp 56 35686 6718
intro 35687
gen 35688
mp 98 35685 35689
intro 35690
spec 90 51 5455
mp 53 35692 11945
intro 35693
gen 35694
mp 93 35691 35695
intro 35696
* 69 208
* 17 236
= 35698 35699
imp 84 35700
all 35701
* 59 0
* 5 35676
= 35703 35704
ind 84
* 69 0
= 35707 1
= 12119 70
= 1 23608
refl 35676
law 35711
subst 35710 35676 0 35680 35712
refl 23608
law 35714
subst 35709 0 35676 35713 35715
= 1 12119
mul0 5
law 35718
subst 35717 23608 0 35719 35715
subst 10868 23608 35704 35716 35720
mul0 59
law 35722
subst 35708 0 35704 35721 35723
mp 35705 35706 35724
* 329 6
= 35726 1
+ 82 69
* 329 5
+ 35729 329
= 35730 1
+ 83 69
+ 30718 329
= 35733 1
+ 59 5
* 17 35735
+ 69 17
* 127 35737
= 35738 788
= 1 34480
mulS 5 1
law 35741
refl 236
law 35743
subst 35740 236 35735 35742 35744
refl 35736
law 35746
subst 35739 35735 236 35745 35747
= 1 35738
* 127 365
+ 30718 788
= 35750 35751
spec 28426 59 28427
spec 35752 5 35753
subst 35749 35736 35732 35754 35747
subst 35734 35736 35699 35748 35755
= 35730 29847
refl 35728
law 35758
subst 35757 82 83 5455 35759
subst 35731 35732 35699 35756 35760
mulS 69 1
law 35762
subst 35727 35728 35699 35761 35763
intro 35764
gen 35765
mp 35702 35725 35766
gen 35767
gen 35768
mp 87 35697 35769
intro 35770
* 2390 5
= 35772 1
* 1 18
* 5 2390
= 35775 1
+ 1457 64
+ 16372 11508
= 35778 1
+ 70 64
+ 163 11508
= 35781 343
spec 66 1 5455
spec 65 5 35783
refl 35780
law 35785
subst 35782 64 59 35784 35786
= 35778 34559
spec 65 17 35783
refl 35777
law 35790
subst 35788 1457 70 35789 35791
subst 35779 35780 77 35787 35792
* 5 128
+ 16372 59
= 35794 35795
spec 73 17 27678
spec 35796 5 35797
subst 35776 35777 77 35793 35798
* 2390 1
* 1 2390
= 35800 35801
spec 66 18 5455
spec 35802 1 35803
subst 35773 35774 77 35799 35804
gen 35805
gen 35806
gen 35807
mp 81 35771 35808
intro 35809
* 17 34684
+ 69 235
= 35811 35812
imp 72 35813
all 35814
* 5 8072
+ 59 23608
= 35816 35817
ind 72
* 17 18707
= 35820 1
= 69 1
+ 59 0
+ 69 0
= 35824 365
refl 35823
law 35826
subst 35825 0 23608 35720 35827
= 1 35824
add0 59
law 35830
subst 35829 35823 59 35831 35827
subst 35822 35823 35817 35828 35832
= 35820 70
refl 35816
law 35835
subst 35834 8072 1 24185 35836
subst 35821 59 35817 35833 35837
mp 35818 35819 35838
* 127 34699
= 35840 1
* 17 9
* 127 34697
= 35843 1
+ 68 17
* 127 18
+ 35846 127
= 35847 1
+ 71 17
+ 329 163
+ 35850 127
= 35851 1
+ 70 17
+ 69 35853
+ 163 127
+ 329 35855
= 35856 330
mulS 17 1
law 35858
subst 34401 235 35853 35859 34403
refl 35854
law 35861
subst 35857 35853 235 35860 35862
+ 35850 1
+ 329 343
= 35864 35865
+ 18153 1
+ 289 8
= 35867 35868
all 35869
spec 23 69 5455
spec 35870 70 35871
spec 35866 17 35872
subst 35852 35854 35812 35863 35873
= 35847 19190
refl 35845
law 35876
subst 35875 68 71 5455 35877
subst 35848 35849 35812 35874 35878
mulS 17 8
law 35880
subst 35844 35845 35812 35879 35881
= 35840 788
refl 35811
law 35884
subst 35883 34684 9 34702 35885
subst 35841 35842 35812 35882 35886
intro 35887
gen 35888
mp 35815 35839 35889
gen 35890
gen 35891
mp 75 35810 35892
intro 35893
= 236 32928
imp 65 35895
all 35896
= 35676 48
ind 65
= 23608 1
subst 12044 48 0 12042 12046
subst 35900 0 48 35901 35680
mp 35898 35899 35902
= 34480 1
= 35737 1
+ 64 5
* 6 17
= 1 35907
spec 62 1 5455
spec 61 5 35909
refl 32928
law 35911
subst 35908 32928 35906 35910 35912
= 35737 42
refl 35735
law 35915
subst 35914 59 64 5455 35916
subst 35905 35906 32928 35913 35917
subst 35904 35735 32928 35918 35742
intro 35919
gen 35920
mp 35897 35903 35921
gen 35922
mp 67 35894 35923
intro 35924
* 6 208
+ 236 208
= 35926 35927
imp 61 35928
all 35929
+ 35676 0
= 33063 35931
ind 61
= 33067 1
+ 23608 0
= 1 35935
add0 35676
law 35937
refl 35931
law 35939
subst 35936 35931 35676 35938 35940
subst 10868 35676 35931 35941 35713
subst 35934 0 35931 35942 33071
mp 35932 35933 35943
* 183 6
= 35945 1
+ 30286 183
= 35947 1
+ 60 6
+ 69 5
+ 35950 183
= 35951 1
+ 60 5
s 35953
+ 35950 17
s 35955
= 35956 1
+ 35735 1
s 35958
+ 35737 5
s 35960
= 35961 1
+ 35735 208
+ 35737 6
= 35964 34915
refl 35963
law 35966
subst 35965 35735 236 35745 35967
= 1 35964
addS 35735 1
law 35970
subst 35969 35963 35959 35971 35967
subst 35962 35963 35927 35968 35972
= 35956 208
+ 35950 1
+ 365 5
= 35975 35976
+ 924 1
+ 330 5
= 35978 35979
all 35980
spec 29 59 5455
spec 35981 1 35982
spec 35977 5 35983
refl 35954
law 35985
subst 35974 35953 35958 35984 35986
subst 35957 35959 35927 35973 35987
addS 60 5
law 35989
subst 35952 35954 35927 35988 35990
= 35947 34919
subst 35992 58 60 5455 33191
subst 35948 35949 35927 35991 35993
mulS 6 1
law 35995
subst 35946 33189 35927 35994 35996
intro 35997
gen 35998
mp 35930 35944 35999
gen 36000
mp 63 35925 36001
intro 36002
= 11033 208
imp 56 36004
all 36005
* 51 0
= 36007 0
ind 56
mul0 51
law 36010
mp 36008 36009 36011
* 51 6
= 36013 1
+ 55 51
+ 471 51
= 36016 1
+ 55 0
s 36018
+ 471 0
s 36020
= 36021 1
subst 24195 55 1 5455 24197
= 36021 208
add0 55
law 36025
refl 36019
law 36027
subst 36024 36018 55 36026 36028
subst 36022 24165 208 36023 36029
addS 55 0
law 36031
subst 36017 36019 208 36030 36032
mulS 51 1
law 36034
subst 36014 36015 208 36033 36035
intro 36036
gen 36037
mp 36006 36012 36038
mp 57 36003 36039
intro 36040
= 27626 1
+ 35676 1
+ 23608 5
= 36044 1
= 36044 13
refl 36043
law 36047
subst 36046 35676 0 35680 36048
subst 36045 2 1 18103 36049
mulS 1 0
law 36051
subst 36042 36043 1 36050 36052
gen 36053
mp 54 36041 36054
intro 36055
= 14627 0
imp 49 36057
all 36058
* 0 0
= 36060 0
ind 49
mul0 0
law 36063
mp 36061 36062 36064
* 0 6
= 36066 1
+ 48 0
+ 12043 0
= 36069 1
add0 48
law 36071
subst 36070 48 0 5455 36072
mulS 0 1
law 36074
subst 36067 36068 0 36073 36075
intro 36076
gen 36077
mp 36059 36065 36078
mp 50 36056 36079
intro 36080
= 128 25
imp 36082 23462
= 143 8
imp 36084 8183
all 36085
spec 40 17 5455
spec 36086 5 36087
spec 36083 1 36088
= 150 1
= 19156 1
spec 14 5 24176
subst 36091 13 8 36092 5455
subst 36090 42 8 36093 19193
mp 36 36089 36094
intro 36095
gen 36096
gen 36097
gen 36098
mp 47 36081 36099
intro 36100
+ 17 208
= 36102 34684
imp 36103 37
imp 38 36104
all 36105
= 18707 8072
imp 36107 119
ind 38
subst 35644 8072 1 24185 5455
subst 306 18707 1 36110 34931
intro 36111
mp 36108 36109 36112
= 34967 9
inj 25 8
law 36115
+ 127 6
= 36117 1
subst 36118 34684 9 34702 5455
= 1 36117
addS 17 1
law 36121
refl 36102
law 36123
subst 36120 36102 34967 36122 36124
subst 34970 36102 9 36119 36125
mp 36114 36116 36126
mp 36 5455 36127
intro 36128
intro 36129
gen 36130
mp 36106 36113 36131
gen 36132
gen 36133
mp 41 36101 36134
intro 36135
+ 127 18
= 36137 1
+ 2390 5
= 36139 1
+ 19606 1
+ 19730 1
= 36142 28279
spec 27534 17 27535
spec 36143 1 36144
= 36139 13
spec 19191 5 19192
refl 19
law 36148
subst 36146 18 19606 36147 36149
subst 36140 36141 31 36145 36150
= 1 36139
+ 2390 1
= 36153 28278
spec 22451 5 22452
spec 36154 1 36155
subst 36152 19 20 36156 36149
subst 36138 19 31 36151 36157
gen 36158
gen 36159
gen 36160
mp 35 36136 36161
intro 36162
+ 17 13
+ 150 17
= 1 36165
spec 22451 1 22452
spec 27533 5 36167
refl 26
law 36169
subst 36166 26 36164 36168 36170
= 36137 128
refl 20
law 36173
subst 36172 8 13 19632 36174
subst 36138 36164 26 36171 36175
subst 36140 20 26 36176 36156
gen 36177
gen 36178
gen 36179
mp 30 36163 36180
intro 36181
+ 18 208
+ 17 34684
= 36183 36184
imp 21 36185
all 36186
+ 8 0
+ 5 8072
= 36188 36189
ind 21
+ 18 0
= 36192 1
= 18 25
= 1 18707
refl 8072
law 36196
subst 36195 8072 1 24185 36197
subst 36194 1 8072 36198 14815
add0 8
law 36200
subst 36193 8 36189 36199 36201
mp 36190 36191 36202
+ 2390 6
= 36204 1
s 19
s 36139
= 36207 1
s 20
s 36137
= 36210 1
+ 17 9
+ 127 34697
= 36213 128
refl 36212
law 36215
subst 36214 9 34684 34705 36216
= 1 36213
addS 17 8
law 36219
subst 36218 36212 36209 36220 36216
subst 36211 36212 36184 36217 36221
= 36207 208
refl 36206
law 36224
subst 36223 19 20 5455 36225
subst 36208 36209 36184 36222 36226
addS 18 1
law 36228
subst 36205 36206 36184 36227 36229
intro 36230
gen 36231
mp 36187 36203 36232
gen 36233
gen 36234
mp 24 36182 36235
intro 36236
= 34684 30030
imp 14 36238
all 36239
= 8072 2
ind 14
= 1 19671
refl 2
law 36244
subst 36243 2 1 18103 36245
subst 35642 1 2 36246 24185
mp 36241 36242 36247
s 13
= 1 30033
spec 11 1 5455
spec 10 5 36251
subst 36250 30030 36249 36252 30078
= 34697 208
refl 9
law 36255
subst 36254 8 13 5455 36256
subst 34698 36249 30030 36253 36257
subst 34927 9 30030 36258 34702
intro 36259
gen 36260
mp 36240 36248 36261
gen 36262
mp 16 36237 36263
intro 36264
+ 6 208
s 34684
= 36266 36267
imp 10 36268
all 36269
+ 208 0
= 36271 24181
ind 10
+ 6 0
= 36274 1
subst 34871 1 8072 36198 34890
add0 208
law 36277
subst 36275 208 24181 36276 36278
mp 36272 36273 36279
+ 183 6
= 36281 1
s 7
s 30036
= 36284 1
s 9
s 34697
= 36287 208
refl 36286
law 36289
subst 36288 9 34684 34705 36290
= 36284 208
refl 36283
law 36293
subst 36292 7 9 5455 36294
subst 36285 36286 36267 36291 36295
addS 6 1
law 36297
subst 36282 36283 36267 36296 36298
intro 36299
gen 36300
mp 36270 36280 36301
gen 36302
mp 12 36265 36303
intro 36304
+ 0 208
= 36306 208
imp 3 36307
all 36308
+ 0 0
= 36310 0
ind 3
mp 36311 36312 14811
+ 0 6
= 36314 1
s 2
s 19671
= 36317 208
refl 36316
law 36319
subst 36318 2 1 5455 36320
addS 0 1
law 36322
subst 36315 36316 208 36321 36323
intro 36324
gen 36325
mp 36309 36313 36326
mp 4 36305 36327"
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
noncomputable def part17 := take Peanis.Theory.pa part16.rest 11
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
    (link Peanis.Theory.pa target part16.rest 11 result17 bodyOk))))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((((n1 = 0) → (n2 = 0)) → ((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n1) → False)) → False) → ((∀ n10 : Nat, (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n1) → False)) → False) → ((((n1 * n2) + n10) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((n1 = 0) → (n3 = 0)) → ((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n1) → False)) → False) → ((∀ n10 : Nat, (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n1) → False)) → False) → ((((n1 * n3) + n10) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = n1) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n1) → False)) → False) → (((n10 = (Nat.succ 0)) → False) → (n10 = n1)))) → False)) → False) → ((∀ n10 : Nat, ((((((∀ n11 : Nat, (((n1 + n11) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → (((((n3 = 0) → (n4 = 0)) → (((((∀ n11 : Nat, (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n4) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ (n15 * n1)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n4) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n4) * n13))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n11 * n10) = n3) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = n1) → False)) → False) → (((n3 = 0) → False) → (((∀ n11 : Nat, (((n1 * n11) = n10) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = n1) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n1) → False)) → False) → (((n10 = (Nat.succ 0)) → False) → (n10 = n1)))) → False)) → False) → False) → (n4 = 0)) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n4) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 * n1)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n5) + n12) = (Nat.succ ((Nat.succ n4) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n4) * n11))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n5 = 0) → (n6 = 0)) → ((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n5) → False)) → False) → ((∀ n10 : Nat, (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n5) → False)) → False) → ((((n5 * n6) + n10) = n2) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = n1) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n1) → False)) → False) → (((n10 = (Nat.succ 0)) → False) → (n10 = n1)))) → False)) → False) → ((∀ n10 : Nat, ((((((∀ n11 : Nat, (((n1 + n11) = (Nat.succ 0)) → False)) → False) → (n7 = 0)) → (((((n0 = 0) → (n7 = 0)) → (((((∀ n11 : Nat, (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n7) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ (n15 * n1)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n7) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n7) * n13))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n11 * n10) = n0) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = n1) → False)) → False) → (((n0 = 0) → False) → (((∀ n11 : Nat, (((n1 * n11) = n10) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = n1) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n1) → False)) → False) → (((n10 = (Nat.succ 0)) → False) → (n10 = n1)))) → False)) → False) → False) → (n7 = 0)) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n7) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 * n1)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n7) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n7) * n11))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n8 = 0) → (n9 = 0)) → ((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n8) → False)) → False) → ((∀ n10 : Nat, (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n8) → False)) → False) → ((((n8 * n9) + n10) = n0) → False)) → False) → False)) → False)) → False)) → False) → (n6 = n9))))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1))))) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((((n1 = 0) → (n2 = 0)) ∧ ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n1)) → (∃ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n10) + n11) = n1)) ∧ (((n1 * n2) + n10) = n0))))) → ((((n1 = 0) → (n3 = 0)) ∧ ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n1)) → (∃ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n10) + n11) = n1)) ∧ (((n1 * n3) + n10) = n0))))) → (((((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = n1)) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n1)) → (((n10 = (Nat.succ 0)) → False) → (n10 = n1))))) → (∃ n10 : Nat, (((∃ n11 : Nat, ((n1 + n11) = (Nat.succ 0))) → (n4 = 0)) ∧ (((n3 = 0) → (n4 = 0)) ∧ ((∃ n11 : Nat, ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n4)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ (n15 * n1)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * n1))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n4) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n4) * n13))) + n11)))))))) ∧ ((n11 * n10) = n3))) ∧ ((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = n1)) → (((n3 = 0) → False) → ((∃ n11 : Nat, ((n1 * n11) = n10)) → False)))))))) ∧ ((((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = n1)) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n1)) → (((n10 = (Nat.succ 0)) → False) → (n10 = n1))))) → False) → (n4 = 0))) → ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n4)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 * n1)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n1))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n5) + n12) = (Nat.succ ((Nat.succ n4) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n4) * n11))) + n5)))))))) → ((((n5 = 0) → (n6 = 0)) ∧ ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n5)) → (∃ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n10) + n11) = n5)) ∧ (((n5 * n6) + n10) = n2))))) → (((((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = n1)) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n1)) → (((n10 = (Nat.succ 0)) → False) → (n10 = n1))))) → (∃ n10 : Nat, (((∃ n11 : Nat, ((n1 + n11) = (Nat.succ 0))) → (n7 = 0)) ∧ (((n0 = 0) → (n7 = 0)) ∧ ((∃ n11 : Nat, ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n7)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ (n15 * n1)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * n1))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n7) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n7) * n13))) + n11)))))))) ∧ ((n11 * n10) = n0))) ∧ ((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = n1)) → (((n0 = 0) → False) → ((∃ n11 : Nat, ((n1 * n11) = n10)) → False)))))))) ∧ ((((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = n1)) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n1)) → (((n10 = (Nat.succ 0)) → False) → (n10 = n1))))) → False) → (n7 = 0))) → ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n7)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 * n1)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n1))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n7) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n7) * n11))) + n8)))))))) → ((((n8 = 0) → (n9 = 0)) ∧ ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n8)) → (∃ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n10) + n11) = n8)) ∧ (((n8 * n9) + n10) = n0))))) → (n6 = n9))))))))))))))))))))) :=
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
