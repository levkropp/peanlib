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
+ 13 3
= 27 1
imp 28 7
all 29
imp 30 7
v n2
= 32 0
imp 31 33
= 13 0
imp 35 33
* 1 11
s 37
= 4 38
imp 39 7
all 40
imp 41 7
* 3 38
+ 43 1
= 32 44
imp 45 7
all 46
imp 47 7
imp 48 7
imp 42 49
imp 50 7
s 32
+ 52 3
v n8
= 53 54
imp 55 7
all 56
imp 57 7
s 11
+ 59 3
* 52 5
s 61
= 60 62
imp 63 7
all 64
imp 65 7
* 3 62
+ 67 11
= 13 68
imp 69 7
all 70
imp 71 7
imp 72 7
imp 66 73
imp 74 7
v n9
* 11 76
s 77
+ 78 3
s 52
* 80 5
s 81
= 79 82
imp 83 7
all 84
imp 85 7
* 3 82
+ 87 77
= 13 88
imp 89 7
all 90
imp 91 7
imp 92 7
imp 86 93
imp 94 7
imp 75 95
imp 58 96
all 97
all 98
s 5
+ 100 3
v n6
s 102
* 103 11
s 104
= 101 105
imp 106 7
all 107
imp 108 7
* 3 105
+ 110 5
= 32 111
imp 112 7
all 113
imp 114 7
imp 115 7
imp 109 116
imp 117 7
imp 118 7
imp 99 119
imp 120 7
imp 121 7
imp 51 122
imp 123 7
imp 124 7
all 125
imp 126 7
imp 127 7
all 128
imp 129 7
* 3 11
v n5
= 131 132
imp 133 7
imp 130 134
imp 135 7
imp 136 7
all 137
imp 138 7
= 4 13
imp 140 7
all 141
imp 142 7
imp 35 7
* 13 3
= 145 11
imp 146 7
all 147
imp 148 7
imp 149 7
imp 144 150
imp 143 151
imp 152 7
imp 139 153
imp 154 7
imp 155 7
imp 36 156
imp 157 7
imp 158 7
imp 34 159
imp 160 7
imp 161 7
all 162
imp 163 7
imp 26 164
imp 26 7
= 11 0
imp 166 167
imp 168 7
imp 165 169
imp 170 7
= 53 102
imp 172 7
all 173
imp 174 7
v n7
* 11 176
s 177
+ 178 3
= 179 82
imp 180 7
all 181
imp 182 7
+ 87 177
= 13 184
imp 185 7
all 186
imp 187 7
imp 188 7
imp 183 189
imp 190 7
imp 75 191
imp 175 192
all 193
all 194
s 13
* 196 11
s 197
= 101 198
imp 199 7
all 200
imp 201 7
* 3 198
+ 203 5
= 32 204
imp 205 7
all 206
imp 207 7
imp 208 7
imp 202 209
imp 210 7
imp 211 7
imp 195 212
imp 213 7
imp 214 7
imp 51 215
imp 216 7
imp 217 7
all 218
imp 219 7
imp 220 7
all 221
imp 222 7
+ 1 3
= 224 11
imp 225 7
all 226
imp 227 7
imp 223 228
imp 171 229
all 230
all 231
all 232
all 233"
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
= 8 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 2 5
imp 94 89
all 95
imp 96 89
all 97
= 8 6
imp 99 89
all 100
imp 101 89
all 102
= 5 1
= 25 5
imp 105 89
all 106
imp 107 89
imp 104 108
all 109
all 110
v n3
+ 112 1
= 113 17
imp 114 89
all 115
imp 116 89
= 113 5
imp 118 89
all 119
imp 120 89
imp 108 121
imp 117 122
all 123
all 124
all 125
v n4
+ 127 1
= 128 112
imp 129 89
all 130
imp 131 89
+ 127 17
+ 133 1
+ 112 5
= 134 135
imp 136 89
all 137
imp 138 89
imp 108 139
imp 132 140
all 141
all 142
all 143
all 144
* 127 17
+ 146 1
* 112 5
= 147 148
imp 149 89
all 150
imp 151 89
imp 108 152
imp 132 153
all 154
all 155
all 156
all 157
s 17
+ 159 1
= 160 6
imp 161 89
all 162
imp 163 89
imp 108 164
all 165
all 166
= 7 5
imp 168 89
all 169
imp 170 89
imp 171 89
all 172
= 1 0
imp 174 89
s 1
= 5 176
imp 177 89
all 178
imp 179 89
imp 175 180
all 181
imp 108 89
= 8 17
imp 184 89
all 185
imp 186 89
imp 183 187
all 188
all 189
imp 104 89
= 160 5
imp 192 89
all 193
imp 194 89
imp 191 195
imp 108 196
all 197
all 198
imp 187 104
imp 108 200
all 201
all 202
= 7 17
imp 204 89
all 205
imp 206 89
imp 183 207
all 208
all 209
s 127
+ 211 1
v n5
s 213
= 212 214
imp 215 89
all 216
imp 217 89
* 211 5
+ 219 112
= 220 213
* 211 1
+ 222 17
= 223 213
imp 224 187
imp 221 225
imp 218 226
all 227
all 228
all 229
all 230
all 231
all 232
s 112
= 160 234
imp 235 89
all 236
imp 237 89
* 234 1
+ 239 17
= 240 127
imp 241 89
all 242
imp 243 89
imp 244 89
imp 238 245
imp 246 89
= 7 234
imp 248 89
all 249
imp 250 89
+ 239 5
= 252 127
imp 253 89
all 254
imp 255 89
imp 256 89
imp 251 257
imp 258 89
imp 259 104
imp 247 260
all 261
all 262
all 263
all 264
* 159 112
s 266
= 7 267
imp 268 89
all 269
imp 270 89
* 1 267
+ 272 5
= 127 273
imp 274 89
all 275
imp 276 89
imp 277 89
imp 271 278
imp 279 89
* 267 1
+ 281 5
= 282 127
imp 283 89
all 284
imp 285 89
imp 286 89
imp 271 287
imp 288 89
imp 280 289
all 290
all 291
all 292
all 293
* 234 127
s 295
= 160 296
imp 297 89
all 298
imp 299 89
* 1 296
+ 301 17
= 213 302
imp 303 89
all 304
imp 305 89
imp 306 89
imp 300 307
imp 308 89
= 7 296
imp 310 89
all 311
imp 312 89
+ 301 5
= 213 314
imp 315 89
all 316
imp 317 89
imp 318 89
imp 313 319
imp 320 89
imp 321 104
imp 309 322
all 323
all 324
all 325
all 326
all 327
s 51
+ 329 1
* 51 5
s 331
= 330 332
imp 333 89
all 334
imp 335 89
* 1 332
+ 337 51
= 17 338
imp 339 89
all 340
imp 341 89
imp 342 89
imp 336 343
imp 344 89
= 160 0
imp 346 89
all 347
imp 348 89
v n6
* 5 350
s 351
+ 352 1
s 159
* 354 112
s 355
= 353 356
imp 357 89
all 358
imp 359 89
* 1 356
+ 361 351
= 127 362
imp 363 89
all 364
imp 365 89
imp 366 89
imp 360 367
imp 368 89
imp 280 369
imp 349 370
all 371
all 372
+ 234 1
= 374 332
imp 375 89
all 376
imp 377 89
+ 337 112
= 17 379
imp 380 89
all 381
imp 382 89
imp 383 89
imp 378 384
imp 385 89
imp 386 89
imp 373 387
imp 388 89
imp 389 89
imp 345 390
imp 391 89
imp 392 89
all 393
imp 394 89
imp 395 89
all 396
imp 397 89
= 1 51
imp 398 399
all 400
all 401
+ 51 1
= 403 6
imp 404 89
all 405
imp 406 89
all 407
= 252 17
imp 409 89
all 410
imp 411 89
imp 412 89
imp 251 413
imp 414 89
imp 415 89
all 416
imp 417 89
all 418
all 419
imp 289 280
all 421
all 422
all 423
all 424
imp 280 89
all 426
imp 427 89
all 428
all 429
all 430
s 350
= 160 432
imp 433 89
all 434
imp 435 89
v n7
* 5 437
s 438
+ 439 1
= 440 356
imp 441 89
all 442
imp 443 89
+ 361 438
= 127 445
imp 446 89
all 447
imp 448 89
imp 449 89
imp 444 450
imp 451 89
imp 280 452
imp 436 453
all 454
all 455
s 211
* 457 5
s 458
= 374 459
imp 460 89
all 461
imp 462 89
* 1 459
+ 464 112
= 17 465
imp 466 89
all 467
imp 468 89
imp 469 89
imp 463 470
imp 471 89
imp 472 89
imp 456 473
imp 474 89
imp 475 89
imp 345 476
imp 477 89
imp 478 89
all 479
imp 480 89
imp 481 89
all 482
imp 483 89
= 160 437
imp 485 89
all 486
imp 487 89
v n8
* 5 489
s 490
+ 491 1
= 492 356
imp 493 89
all 494
imp 495 89
+ 361 490
= 127 497
imp 498 89
all 499
imp 500 89
imp 501 89
imp 496 502
imp 503 89
imp 280 504
imp 488 505
all 506
all 507
* 214 5
s 509
= 374 510
imp 511 89
all 512
imp 513 89
* 1 510
+ 515 112
= 17 516
imp 517 89
all 518
imp 519 89
imp 520 89
imp 514 521
imp 522 89
imp 523 89
imp 508 524
imp 525 89
imp 526 89
imp 345 527
imp 528 89
imp 529 89
all 530
imp 531 89
imp 532 89
all 533
imp 534 89
* 1 112
= 5 536
imp 537 89
imp 535 538
imp 539 89
imp 540 89
all 541
imp 542 89
imp 484 543
all 544
all 545
all 546
= 403 17
imp 548 89
all 549
imp 550 89
= 403 5
imp 552 89
all 553
imp 554 89
= 403 69
imp 556 89
all 557
imp 558 89
imp 555 559
imp 551 560
all 561
all 562
= 160 350
imp 564 89
all 565
imp 566 89
imp 567 453
all 568
all 569
s 219
= 374 571
imp 572 89
all 573
imp 574 89
* 1 571
+ 576 112
= 17 577
imp 578 89
all 579
imp 580 89
imp 581 89
imp 575 582
imp 583 89
imp 584 89
imp 570 585
imp 586 89
imp 587 89
imp 345 588
imp 589 89
imp 590 89
all 591
imp 592 89
imp 593 89
all 594
imp 595 89
imp 596 555
all 597
all 598
imp 555 599
all 600
= 330 112
imp 602 89
all 603
imp 604 89
= 59 127
imp 606 89
all 607
imp 608 89
imp 399 89
= 1 112
imp 610 611
imp 609 612
all 613
imp 614 89
imp 605 615
imp 616 89
imp 617 89
hyp
= 1 5
imp 349 453
all 621
all 622
imp 623 387
imp 624 89
imp 625 89
imp 345 626
imp 627 89
imp 628 89
all 629
imp 630 89
imp 631 89
all 632
imp 633 89
imp 349 505
all 635
all 636
imp 637 387
imp 638 89
imp 639 89
imp 345 640
imp 641 89
imp 642 89
all 643
imp 644 89
imp 645 89
all 646
imp 647 89
imp 648 399
spec 401 17 619
spec 649 1 650
= 160 213
imp 652 89
all 653
imp 654 89
imp 655 505
all 656
all 657
* 234 5
s 659
= 212 660
imp 661 89
all 662
imp 663 89
* 1 660
+ 665 127
= 17 666
imp 667 89
all 668
imp 669 89
imp 670 89
imp 664 671
imp 672 89
imp 673 89
imp 658 674
imp 675 89
imp 676 89
imp 345 677
imp 678 89
imp 679 89
all 680
imp 681 89
imp 682 89
all 683
imp 684 89
= 128 51
imp 686 89
all 687
imp 688 89
= 17 0
imp 689 690
= 127 0
imp 692 690
= 160 489
imp 694 89
all 695
imp 696 89
v n9
* 5 698
s 699
+ 700 1
= 701 356
imp 702 89
all 703
imp 704 89
+ 361 699
= 127 706
imp 707 89
all 708
imp 709 89
imp 710 89
imp 705 711
imp 712 89
imp 280 713
imp 697 714
all 715
all 716
* 432 5
s 718
= 374 719
imp 720 89
all 721
imp 722 89
* 1 719
+ 724 112
= 17 725
imp 726 89
all 727
imp 728 89
imp 729 89
imp 723 730
imp 731 89
imp 732 89
imp 717 733
imp 734 89
imp 735 89
imp 345 736
imp 737 89
imp 738 89
all 739
imp 740 89
imp 741 89
all 742
imp 743 89
= 64 213
imp 745 89
imp 744 746
imp 747 89
imp 748 89
all 749
imp 750 89
= 330 127
imp 752 89
all 753
imp 754 89
imp 692 89
* 127 1
= 757 5
imp 758 89
all 759
imp 760 89
imp 761 89
imp 756 762
imp 755 763
imp 764 89
imp 751 765
imp 766 89
imp 767 89
imp 693 768
imp 769 89
imp 770 89
imp 691 771
imp 772 89
imp 773 89
all 774
imp 775 89
imp 617 776
= 5 0
imp 618 778
imp 779 89
imp 777 780
mp 779 619 619
intro 782
intro 783
mp 781 619 784
intro 785
dne 786
mp 618 787 619
subst 685 5 0 788 619
mp 634 651 789
refl 1
law 791
subst 620 1 51 790 792
spec 407 0 619
subst 555 51 1 793 794
mp 555 619 795
intro 796
imp 535 555
imp 567 714
all 799
all 800
imp 801 585
imp 802 89
imp 803 89
imp 345 804
imp 805 89
imp 806 89
all 807
imp 808 89
imp 809 89
all 810
imp 811 89
imp 812 555
all 813
= 403 112
imp 815 89
all 816
imp 817 89
spec 600 17 619
= 403 329
imp 820 89
all 821
imp 822 89
= 330 5
imp 824 89
all 825
imp 826 89
imp 827 555
imp 823 828
imp 108 555
imp 551 830
all 831
spec 125 51 619
spec 832 329 833
spec 829 17 834
spec 102 51 619
mp 823 835 836
mp 605 619 619
intro 838
intro 839
mp 616 619 840
intro 841
dne 842
mp 605 837 843
mp 818 819 844
spec 814 5 845
spec 798 1 846
mp 596 847 619
mp 555 619 848
intro 849
mp 618 797 850
intro 851
dne 852
intro 853
intro 854
gen 855
gen 856
gen 857
gen 858
intro 859
imp 484 555
all 861
imp 598 862
all 863
imp 398 555
all 865
ind 598
imp 634 399
spec 401 5 619
spec 868 1 869
mp 398 870 619
subst 620 1 51 871 792
spec 92 51 619
subst 555 51 1 872 873
intro 874
gen 875
mp 866 867 876
s 437
= 160 878
imp 879 89
all 880
imp 881 89
imp 882 505
all 883
all 884
s 214
* 886 5
s 887
= 374 888
imp 889 89
all 890
imp 891 89
* 1 888
+ 893 112
= 17 894
imp 895 89
all 896
imp 897 89
imp 898 89
imp 892 899
imp 900 89
imp 901 89
imp 885 902
imp 903 89
imp 904 89
imp 345 905
imp 906 89
imp 907 89
all 908
imp 909 89
imp 910 89
all 911
imp 912 89
* 1 127
= 5 914
imp 915 89
imp 744 916
imp 917 89
imp 918 89
all 919
imp 920 89
imp 913 921
imp 436 714
all 923
all 924
imp 925 473
imp 926 89
imp 927 89
imp 345 928
imp 929 89
imp 930 89
all 931
imp 932 89
imp 933 89
all 934
imp 935 89
v n10
* 5 937
s 938
+ 939 1
= 940 356
imp 941 89
all 942
imp 943 89
+ 361 938
= 127 945
imp 946 89
all 947
imp 948 89
imp 949 89
imp 944 950
imp 951 89
imp 280 952
imp 488 953
all 954
all 955
imp 956 524
imp 957 89
imp 958 89
imp 345 959
imp 960 89
imp 961 89
all 962
imp 963 89
imp 964 89
all 965
imp 966 89
* 1 213
= 5 968
imp 969 89
imp 967 970
imp 971 89
imp 972 89
all 973
imp 974 89
imp 936 975
all 976
spec 546 17 619
spec 977 5 978
spec 922 1 979
mp 484 980 619
= 1 17
mp 537 619 619
intro 983
intro 984
mp 539 619 985
intro 986
dne 987
refl 5
law 989
subst 982 5 536 988 990
= 403 127
imp 992 89
all 993
imp 994 89
spec 562 1 619
spec 561 112 996
imp 744 555
spec 998 1 619
mp 535 619 619
intro 1000
intro 1001
mp 539 619 1002
intro 1003
dne 1004
mp 535 999 1005
mp 555 997 1006
mp 995 1007 619
subst 555 536 5 991 1008
mp 551 619 1009
intro 1010
gen 1011
mp 542 981 1012
intro 1013
dne 1014
intro 1015
gen 1016
intro 1017
gen 1018
mp 864 877 1019
intro 1020
gen 1021
mp 601 860 1022
intro 1023
* 51 51
+ 1025 1
= 1026 69
imp 1027 89
all 1028
imp 1029 89
= 403 1025
imp 1031 89
all 1032
imp 1033 89
= 1026 5
imp 1035 89
all 1036
imp 1037 89
imp 1038 555
imp 1034 1039
spec 832 1025 833
spec 1040 59 1041
= 51 1025
= 51 1
imp 1044 555
spec 110 51 619
spec 1045 1025 1046
= 1 1025
spec 56 51 619
refl 1025
law 1050
subst 1048 1025 51 1049 1051
mp 1043 1047 1052
mp 1034 1042 1053
= 1026 148
imp 1055 89
all 1056
imp 1057 89
imp 555 1058
imp 818 1059
* 51 17
+ 1061 1
* 127 5
= 1062 1063
imp 1064 89
all 1065
imp 1066 89
imp 108 1067
imp 995 1068
all 1069
= 1062 148
imp 1071 89
all 1072
imp 1073 89
imp 108 1074
imp 818 1075
all 1076
all 1077
spec 157 51 619
spec 1078 5 1079
spec 1070 51 1080
spec 1060 1 1081
mp 551 1082 619
mp 555 1083 619
mp 1030 1054 1084
intro 1085
intro 1086
gen 1087
gen 1088
mp 563 1024 1089
intro 1090
= 17 914
imp 1092 89
imp 744 1093
imp 1094 89
imp 1095 89
all 1096
imp 1097 89
= 160 698
imp 1099 89
all 1100
imp 1101 89
imp 1102 953
all 1103
all 1104
* 878 5
s 1106
= 374 1107
imp 1108 89
all 1109
imp 1110 89
* 1 1107
+ 1112 112
= 17 1113
imp 1114 89
all 1115
imp 1116 89
imp 1117 89
imp 1111 1118
imp 1119 89
imp 1120 89
imp 1105 1121
imp 1122 89
imp 1123 89
imp 345 1124
imp 1125 89
imp 1126 89
all 1127
imp 1128 89
imp 1129 89
all 1130
imp 1131 89
= 112 968
imp 1133 89
imp 1132 1134
imp 1135 89
imp 1136 89
all 1137
imp 1138 89
* 214 17
s 1140
= 7 1141
imp 1142 89
all 1143
imp 1144 89
* 1 1141
+ 1146 5
= 112 1147
imp 1148 89
all 1149
imp 1150 89
imp 1151 89
imp 1145 1152
imp 1153 89
imp 1154 89
all 1155
= 213 273
imp 1157 89
all 1158
imp 1159 89
imp 1160 89
imp 271 1161
imp 1162 89
imp 1163 89
all 1164
imp 1165 89
all 1166
spec 430 5 619
spec 1167 1 1168
spec 428 112 1169
= 160 937
imp 1171 89
all 1172
imp 1173 89
v n11
* 5 1175
s 1176
+ 1177 1
= 1178 356
imp 1179 89
all 1180
imp 1181 89
+ 361 1176
= 127 1183
imp 1184 89
all 1185
imp 1186 89
imp 1187 89
imp 1182 1188
imp 1189 89
imp 280 1190
imp 1174 1191
all 1192
all 1193
s 489
* 1195 5
s 1196
= 374 1197
imp 1198 89
all 1199
imp 1200 89
* 1 1197
+ 1202 112
= 17 1203
imp 1204 89
all 1205
imp 1206 89
imp 1207 89
imp 1201 1208
imp 1209 89
imp 1210 89
imp 1194 1211
imp 1212 89
imp 1213 89
imp 345 1214
imp 1215 89
imp 1216 89
all 1217
imp 1218 89
imp 1219 89
all 1220
imp 1221 89
* 1 350
= 127 1223
imp 1224 89
imp 1222 1225
imp 1226 89
imp 1227 89
all 1228
imp 1229 89
spec 1228 1 619
= 127 338
imp 1232 89
all 1233
imp 1234 89
imp 1235 89
imp 336 1236
imp 1237 89
= 350 273
imp 1239 89
all 1240
imp 1241 89
imp 1242 89
imp 271 1243
imp 1244 89
= 350 706
imp 1246 89
all 1247
imp 1248 89
imp 1249 89
imp 705 1250
imp 1251 89
imp 1245 1252
imp 697 1253
all 1254
all 1255
= 160 719
imp 1257 89
all 1258
imp 1259 89
+ 724 17
= 127 1261
imp 1262 89
all 1263
imp 1264 89
imp 1265 89
imp 1260 1266
imp 1267 89
imp 1268 89
imp 1256 1269
imp 1270 89
imp 1271 89
imp 1238 1272
imp 1273 89
imp 1274 89
all 1275
imp 1276 89
spec 1130 17 619
s 1061
= 330 1279
imp 1280 89
all 1281
imp 1282 89
* 1 1279
+ 1284 51
= 112 1285
imp 1286 89
all 1287
imp 1288 89
imp 1289 89
imp 1283 1290
imp 1291 89
* 159 127
s 1293
= 7 1294
imp 1295 89
all 1296
imp 1297 89
* 1 1294
+ 1299 5
= 213 1300
imp 1301 89
all 1302
imp 1303 89
imp 1304 89
imp 1298 1305
imp 1306 89
* 354 127
s 1308
= 492 1309
imp 1310 89
all 1311
imp 1312 89
* 1 1309
+ 1314 490
= 213 1315
imp 1316 89
all 1317
imp 1318 89
imp 1319 89
imp 1313 1320
imp 1321 89
imp 1307 1322
imp 488 1323
all 1324
all 1325
imp 1326 1155
imp 1327 89
imp 1328 89
imp 1292 1329
imp 1330 89
spec 1275 5 619
mp 1292 619 619
= 374 1195
imp 1334 89
all 1335
imp 1336 89
* 234 213
s 1338
= 7 1339
imp 1340 89
all 1341
imp 1342 89
* 1 1339
+ 1344 5
= 350 1345
imp 1346 89
all 1347
imp 1348 89
imp 1349 89
imp 1343 1350
imp 1351 89
s 234
* 1353 213
s 1354
= 701 1355
imp 1356 89
all 1357
imp 1358 89
* 1 1355
+ 1360 699
= 350 1361
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
imp 1359 1366
imp 1367 89
imp 1352 1368
imp 1337 1369
s 698
= 160 1371
imp 1372 89
all 1373
imp 1374 89
* 159 350
s 1376
= 7 1377
imp 1378 89
all 1379
imp 1380 89
* 1 1377
+ 1382 5
= 437 1383
imp 1384 89
all 1385
imp 1386 89
imp 1387 89
imp 1381 1388
imp 1389 89
* 354 350
s 1391
= 940 1392
imp 1393 89
all 1394
imp 1395 89
* 1 1392
+ 1397 938
= 437 1398
imp 1399 89
all 1400
imp 1401 89
imp 1402 89
imp 1396 1403
imp 1404 89
imp 1390 1405
imp 1375 1406
all 1407
spec 1408 5 619
spec 1370 1 1409
+ 437 1
= 1411 878
imp 1412 89
all 1413
imp 1414 89
= 374 489
imp 1416 89
all 1417
imp 1418 89
+ 489 1
= 1420 5
imp 1421 89
all 1422
imp 1423 89
= 374 5
imp 1425 89
all 1426
imp 1427 89
imp 1424 1428
imp 1419 1429
= 212 17
imp 1431 89
all 1432
imp 1433 89
= 212 5
imp 1435 89
all 1436
imp 1437 89
imp 108 1438
imp 1434 1439
all 1440
spec 125 6 619
spec 1441 350 1442
spec 1430 432 1443
mp 488 1444 619
spec 102 350 619
mp 1415 1445 1446
mp 882 1410 1447
mp 1307 1448 619
intro 1449
intro 1450
gen 1451
gen 1452
mp 1326 619 1453
mp 1154 1454 619
intro 1455
mp 1328 1333 1456
intro 1457
mp 1331 1332 1458
intro 1459
mp 1277 1278 1460
intro 1461
mp 1132 619 1462
* 886 17
s 1464
= 353 1465
imp 1466 89
all 1467
imp 1468 89
* 1 1465
+ 1470 351
= 112 1471
imp 1472 89
all 1473
imp 1474 89
imp 1475 89
imp 1469 1476
imp 1477 89
= 212 1465
imp 1479 89
all 1480
imp 1481 89
+ 1470 127
= 112 1483
imp 1484 89
all 1485
imp 1486 89
imp 1487 89
imp 1482 1488
imp 1489 89
+ 214 1
s 432
* 1492 112
s 1493
= 1491 1494
imp 1495 89
all 1496
imp 1497 89
* 1 1494
+ 1499 213
= 127 1500
imp 1501 89
all 1502
imp 1503 89
imp 1504 89
imp 1498 1505
imp 1506 89
= 7 1494
imp 1508 89
all 1509
imp 1510 89
+ 1499 5
= 127 1512
imp 1513 89
all 1514
imp 1515 89
imp 1516 89
imp 1511 1517
imp 1518 89
= 127 1
imp 1519 1520
imp 1507 1521
s 878
* 1523 127
s 1524
= 160 1525
imp 1526 89
all 1527
imp 1528 89
* 1 1525
+ 1530 17
= 213 1531
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
imp 1529 1536
imp 1537 89
= 7 1525
imp 1539 89
all 1540
imp 1541 89
+ 1530 5
= 213 1543
imp 1544 89
all 1545
imp 1546 89
imp 1547 89
imp 1542 1548
imp 1549 89
imp 1550 104
imp 1538 1551
all 1552
= 160 1339
imp 1554 89
all 1555
imp 1556 89
+ 1344 17
= 350 1558
imp 1559 89
all 1560
imp 1561 89
imp 1562 89
imp 1557 1563
imp 1564 89
imp 1352 104
imp 1565 1566
all 1567
all 1568
= 437 302
imp 1570 89
all 1571
imp 1572 89
imp 1573 89
imp 300 1574
imp 1575 89
= 437 314
imp 1577 89
all 1578
imp 1579 89
imp 1580 89
imp 313 1581
imp 1582 89
imp 1583 104
imp 1576 1584
all 1585
all 1586
all 1587
spec 327 17 619
spec 1588 5 1589
spec 1569 211 1590
spec 1553 112 1591
spec 1522 968 1592
mp 1490 1593 619
= 1491 214
imp 1595 89
all 1596
imp 1597 89
+ 432 1
= 1599 432
imp 1600 89
all 1601
imp 1602 89
* 432 112
s 1604
= 7 1605
imp 1606 89
all 1607
imp 1608 89
* 1 1605
+ 1610 5
= 127 1611
imp 1612 89
all 1613
imp 1614 89
imp 1615 89
imp 1609 1616
imp 1617 89
= 440 1494
imp 1619 89
all 1620
imp 1621 89
+ 1499 438
= 127 1623
imp 1624 89
all 1625
imp 1626 89
imp 1627 89
imp 1622 1628
imp 1629 89
imp 1618 1630
imp 1603 1631
imp 882 1323
all 1633
spec 1634 127 619
spec 1632 1 1635
spec 92 211 619
mp 1598 1636 1637
mp 1154 1638 619
mp 1478 1594 1639
mp 1133 1463 1640
intro 1641
mp 1136 1231 1642
intro 1643
mp 1230 619 1644
intro 1645
gen 1646
mp 1156 1170 1647
intro 1648
dne 1649
intro 1650
mp 472 619 619
intro 1652
intro 1653
mp 474 619 1654
intro 1655
dne 1656
mp 472 1651 1657
intro 1658
mp 456 619 619
intro 1660
intro 1661
mp 474 619 1662
intro 1663
dne 1664
mp 456 1659 1665
intro 1666
mp 475 619 619
intro 1668
intro 1669
mp 477 619 1670
intro 1671
dne 1672
mp 475 1667 1673
intro 1674
mp 345 619 619
intro 1676
intro 1677
mp 477 619 1678
intro 1679
dne 1680
mp 345 1675 1681
intro 1682
mp 478 1683 619
mp 1139 619 1684
intro 1685
gen 1686
mp 480 619 1687
intro 1688
dne 1689
mp 1098 619 1690
intro 1691
gen 1692
mp 483 619 1693
intro 1694
dne 1695
intro 1696
gen 1697
gen 1698
gen 1699
mp 547 1091 1700
intro 1701
imp 289 89
all 1703
* 296 1
+ 1705 5
= 1706 17
imp 1707 89
all 1708
imp 1709 89
imp 1710 89
imp 313 1711
imp 1712 89
imp 1713 89
all 1714
imp 1715 89
* 176 5
spec 419 1717 619
spec 1716 17 1718
imp 321 89
all 1720
imp 1721 89
spec 1720 1 619
= 1706 213
imp 1724 89
all 1725
imp 1726 89
imp 1727 89
imp 313 1728
imp 1729 89
imp 1730 321
* 159 213
s 1732
= 7 1733
imp 1734 89
all 1735
imp 1736 89
* 1733 1
+ 1738 5
= 1739 350
imp 1740 89
all 1741
imp 1742 89
imp 1743 89
imp 1737 1744
imp 1745 89
* 1 1733
+ 1747 5
= 350 1748
imp 1749 89
all 1750
imp 1751 89
imp 1752 89
imp 1737 1753
imp 1754 89
imp 1746 1755
all 1756
= 282 437
imp 1758 89
all 1759
imp 1760 89
imp 1761 89
imp 271 1762
imp 1763 89
= 437 273
imp 1765 89
all 1766
imp 1767 89
imp 1768 89
imp 271 1769
imp 1770 89
imp 1764 1771
all 1772
all 1773
spec 424 112 619
spec 1774 17 1775
spec 1757 5 1776
spec 1731 1 1777
mp 289 1778 619
mp 280 1723 1779
intro 1780
mp 1722 619 1781
intro 1782
gen 1783
mp 1704 1719 1784
intro 1785
dne 1786
gen 1787
gen 1788
gen 1789
mp 431 1702 1790
intro 1791
mp 271 619 619
intro 1793
intro 1794
mp 288 619 1795
intro 1796
dne 1797
mp 271 619 1798
mp 286 619 619
intro 1800
intro 1801
mp 288 619 1802
intro 1803
dne 1804
spec 304 1 619
= 213 1
* 296 5
+ 1808 17
= 1809 42
= 1705 301
spec 66 267 619
spec 1811 1 1812
refl 282
law 1814
subst 1810 281 272 1813 1815
= 1 1809
subst 1817 282 127 619 1815
subst 1807 282 273 1816 1818
mp 274 1806 1819
intro 1820
mp 306 619 1821
intro 1822
gen 1823
mp 285 1805 1824
intro 1825
dne 1826
mp 277 1799 1827
intro 1828
intro 1829
gen 1830
gen 1831
gen 1832
gen 1833
mp 425 1792 1834
intro 1835
= 252 159
imp 1837 89
all 1838
imp 1839 89
imp 1840 89
imp 251 1841
imp 1842 89
imp 1843 89
all 1844
imp 1845 89
imp 418 1846
all 1847
= 7 159
imp 1849 89
all 1850
imp 1851 89
* 159 1
+ 1853 5
= 1854 0
imp 1855 89
all 1856
imp 1857 89
imp 1858 89
imp 1852 1859
imp 1860 89
imp 1861 89
all 1862
imp 1863 89
ind 418
+ 58 0
= 1866 0
imp 1867 89
all 1868
imp 1869 89
imp 1870 89
imp 407 1871
imp 1872 89
spec 1862 0 619
spec 407 1 619
mp 407 619 1875
* 176 0
+ 1877 0
= 1878 0
spec 1868 0 619
* 6 0
+ 1881 0
= 1882 1
mul0 176
law 1884
add0 1877
law 1886
subst 1883 1877 0 1885 1887
mp 1879 1880 1888
intro 1889
mp 1870 1876 1890
intro 1891
mp 1873 1874 1892
intro 1893
mp 1864 1865 1894
= 7 211
imp 1896 89
all 1897
imp 1898 89
+ 222 5
= 1900 234
imp 1901 89
all 1902
imp 1903 89
imp 1904 89
imp 1899 1905
imp 1906 89
imp 1907 89
all 1908
imp 1909 89
mp 412 619 619
intro 1911
intro 1912
mp 414 619 1913
intro 1914
dne 1915
= 7 214
imp 1917 89
all 1918
imp 1919 89
* 214 1
+ 1921 5
= 1922 211
imp 1923 89
all 1924
imp 1925 89
imp 1926 89
imp 1920 1927
imp 1928 89
imp 1929 89
all 1930
imp 1931 89
= 6 234
imp 1933 89
+ 354 1
= 1935 211
imp 1936 89
all 1937
imp 1938 89
+ 222 159
= 1940 234
imp 1941 89
all 1942
imp 1943 89
imp 1944 89
imp 1939 1945
imp 1946 89
spec 1930 6 619
= 160 211
imp 1949 89
all 1950
imp 1951 89
= 159 1
imp 1953 89
+ 1353 1
= 1955 5
imp 1956 89
all 1957
imp 1958 89
imp 1954 1959
imp 1428 1960
spec 198 6 619
spec 1961 234 1962
mp 1952 1963 619
mp 1934 1964 619
mp 1939 619 1965
+ 239 6
= 1967 159
spec 1942 1 619
+ 219 159
= 1970 1
s 252
+ 219 17
s 1973
= 1974 176
refl 1972
law 1976
subst 1975 252 17 619 1977
addS 239 5
law 1979
subst 1971 1972 159 1978 1980
mp 1968 1969 1981
intro 1982
mp 1944 1966 1983
intro 1984
mp 1947 1948 1985
intro 1986
mp 1932 619 1987
intro 1988
= 403 211
imp 1990 89
all 1991
imp 1992 89
+ 222 0
= 1994 234
imp 1995 89
all 1996
imp 1997 89
imp 1998 89
imp 1993 1999
imp 2000 89
spec 1930 0 619
spec 407 112 619
mp 1993 619 2003
* 234 176
+ 2005 0
= 2006 159
spec 1996 176 619
* 211 6
+ 2009 0
= 2010 1
+ 239 234
+ 219 211
= 2013 1
+ 64 1
+ 64 159
= 2015 2016
= 1 211
= 1 159
refl 6
law 2020
subst 2019 6 234 619 2021
refl 234
law 2023
subst 2018 234 6 2022 2024
+ 58 6
refl 2026
law 2027
subst 2017 6 234 2025 2028
subst 2014 1967 159 1981 2029
mulS 234 1
law 2031
add0 2005
law 2033
subst 2011 2005 2012 2032 2034
subst 2011 2012 159 2030 2035
mp 2007 2008 2036
intro 2037
mp 1998 2004 2038
intro 2039
mp 2001 2002 2040
intro 2041
mp 1932 619 2042
intro 2043
mp 1934 1989 2044
intro 2045
dne 2046
mp 1932 619 2047
intro 2048
gen 2049
mp 411 1916 2050
intro 2051
dne 2052
intro 2053
mp 251 619 619
intro 2055
intro 2056
mp 414 619 2057
intro 2058
dne 2059
mp 251 2054 2060
mp 1910 619 2061
intro 2062
gen 2063
mp 417 619 2064
intro 2065
dne 2066
intro 2067
gen 2068
mp 1848 1895 2069
gen 2070
mp 420 1836 2071
intro 2072
imp 97 407
spec 166 0 619
spec 2074 1 2075
spec 97 1 619
mp 97 2076 2077
gen 2078
mp 408 2073 2079
intro 2080
= 5 51
= 17 51
= 212 1279
imp 2084 89
all 2085
imp 2086 89
+ 1284 127
= 112 2088
imp 2089 89
all 2090
imp 2091 89
imp 2092 89
imp 2087 2093
imp 2094 89
= 7 1279
imp 2096 89
all 2097
imp 2098 89
+ 1284 5
= 112 2100
imp 2101 89
all 2102
imp 2103 89
imp 2104 89
imp 2099 2105
imp 2106 89
= 112 1
imp 2107 2108
imp 2095 2109
* 51 112
s 2111
= 160 2112
imp 2113 89
all 2114
imp 2115 89
* 1 2112
+ 2117 17
= 127 2118
imp 2119 89
all 2120
imp 2121 89
imp 2122 89
imp 2116 2123
imp 2124 89
= 7 2112
imp 2126 89
all 2127
imp 2128 89
+ 2117 5
= 127 2130
imp 2131 89
all 2132
imp 2133 89
imp 2134 89
imp 2129 2135
imp 2136 89
imp 2137 104
imp 2125 2138
all 2139
= 350 302
imp 2141 89
all 2142
imp 2143 89
imp 2144 89
imp 300 2145
imp 2146 89
= 350 314
imp 2148 89
all 2149
imp 2150 89
imp 2151 89
imp 313 2152
imp 2153 89
imp 2154 104
imp 2147 2155
all 2156
all 2157
all 2158
spec 327 5 619
spec 2159 1 2160
spec 325 0 2161
spec 2140 17 2162
spec 2110 51 2163
mp 386 2164 619
mp 345 2165 619
intro 2166
mp 386 619 619
intro 2168
intro 2169
mp 388 619 2170
intro 2171
dne 2172
mp 386 2167 2173
intro 2174
mp 373 619 619
intro 2176
intro 2177
mp 388 619 2178
intro 2179
dne 2180
mp 373 2175 2181
intro 2182
mp 389 619 619
intro 2184
intro 2185
mp 391 619 2186
intro 2187
dne 2188
mp 389 2183 2189
intro 2190
mp 391 619 1678
intro 2192
dne 2193
mp 345 2191 2194
intro 2195
mp 392 2196 619
mp 2083 619 2197
intro 2198
gen 2199
mp 394 619 2200
intro 2201
dne 2202
mp 2082 619 2203
intro 2204
gen 2205
mp 397 619 2206
intro 2207
dne 2208
intro 2209
gen 2210
gen 2211
mp 402 2081 2212
intro 2213
+ 1705 17
= 2215 213
imp 2216 89
all 2217
imp 2218 89
imp 2219 89
imp 300 2220
imp 2221 89
* 211 213
s 2223
= 374 2224
imp 2225 89
all 2226
imp 2227 89
* 2224 1
+ 2229 112
= 2230 350
imp 2231 89
all 2232
imp 2233 89
imp 2234 89
imp 2228 2235
imp 2236 89
= 7 2224
imp 2238 89
all 2239
imp 2240 89
+ 2229 5
= 2242 350
imp 2243 89
all 2244
imp 2245 89
imp 2246 89
imp 2241 2247
imp 2248 89
= 17 1
imp 2249 2250
imp 2237 2251
* 214 350
s 2253
= 160 2254
imp 2255 89
all 2256
imp 2257 89
* 2254 1
+ 2259 17
= 2260 437
imp 2261 89
all 2262
imp 2263 89
imp 2264 89
imp 2258 2265
imp 2266 89
= 7 2254
imp 2268 89
all 2269
imp 2270 89
+ 2259 5
= 2272 437
imp 2273 89
all 2274
imp 2275 89
imp 2276 89
imp 2271 2277
imp 2278 89
imp 2279 104
imp 2267 2280
all 2281
= 240 489
imp 2283 89
all 2284
imp 2285 89
imp 2286 89
imp 238 2287
imp 2288 89
= 252 489
imp 2290 89
all 2291
imp 2292 89
imp 2293 89
imp 251 2294
imp 2295 89
imp 2296 104
imp 2289 2297
all 2298
all 2299
spec 264 127 619
spec 2300 266 2301
spec 2282 5 2302
spec 2252 1 2303
* 1 2224
+ 2305 5
= 350 2306
imp 2307 89
all 2308
imp 2309 89
imp 2310 89
imp 2241 2311
imp 2312 89
imp 2313 2249
* 1377 1
+ 2315 5
= 2316 437
imp 2317 89
all 2318
imp 2319 89
imp 2320 89
imp 1381 2321
imp 2322 89
imp 1390 2323
all 2324
= 489 273
imp 2326 89
all 2327
imp 2328 89
imp 2329 89
imp 271 2330
imp 2331 89
= 282 489
imp 2333 89
all 2334
imp 2335 89
imp 2336 89
imp 271 2337
imp 2338 89
imp 2332 2339
all 2340
all 2341
spec 293 127 619
spec 2342 112 2343
spec 2325 17 2344
spec 2314 5 2345
mp 309 2346 619
mp 2222 2304 2347
spec 2314 1 2345
mp 321 2349 619
mp 1730 2348 2350
intro 2351
intro 2352
gen 2353
gen 2354
gen 2355
gen 2356
gen 2357
mp 328 2214 2358
intro 2359
mp 279 619 1795
intro 2361
dne 2362
mp 271 619 2363
mp 277 619 619
intro 2365
intro 2366
mp 279 619 2367
intro 2368
dne 2369
spec 2217 1 619
= 1809 1
= 1 213
refl 127
law 2374
subst 2373 127 273 619 2375
subst 2372 273 127 2376 1816
mp 283 2371 2377
intro 2378
mp 2219 619 2379
intro 2380
gen 2381
mp 276 2370 2382
intro 2383
dne 2384
mp 286 2364 2385
intro 2386
intro 2387
gen 2388
gen 2389
gen 2390
gen 2391
mp 294 2360 2392
intro 2393
imp 224 89
all 2395
= 112 17
= 220 1973
+ 1 127
+ 1 112
= 2399 2400
= 127 112
imp 2401 2402
+ 1 213
= 2404 13
= 213 5
imp 2405 2406
all 2407
spec 46 112 619
spec 2408 17 2409
spec 2403 219 2410
+ 1140 127
= 2412 1
= 350 1
+ 1921 112
+ 1140 112
= 2415 2416
= 8 112
imp 2418 89
all 2419
imp 2420 89
imp 2421 2250
imp 121 2422
spec 202 5 619
spec 2423 1 2424
= 374 214
imp 2426 89
all 2427
imp 2428 89
= 212 432
imp 2430 89
all 2431
imp 2432 89
+ 509 112
= 2434 350
+ 1921 127
= 2436 350
imp 2437 187
imp 2435 2438
imp 2433 2439
= 1491 878
imp 2441 89
all 2442
imp 2443 89
+ 718 127
= 2445 437
* 432 1
+ 2447 213
= 2448 437
imp 2449 187
imp 2446 2450
imp 2444 2451
all 2452
= 1599 1195
imp 2454 89
all 2455
imp 2456 89
+ 1106 213
= 2458 489
* 878 1
+ 2460 17
= 2461 489
imp 2462 187
imp 2459 2463
imp 2457 2464
all 2465
all 2466
= 212 1371
imp 2468 89
all 2469
imp 2470 89
+ 1196 112
= 2472 698
* 1195 1
+ 2474 17
= 2475 698
imp 2476 187
imp 2473 2477
imp 2471 2478
all 2479
all 2480
all 2481
= 220 937
= 223 937
imp 2484 187
imp 2483 2485
imp 218 2486
all 2487
all 2488
all 2489
all 2490
spec 232 213 619
spec 2491 127 2492
spec 2482 17 2493
spec 2467 112 2494
spec 2453 1 2495
spec 2440 5 2496
mp 2429 2497 619
mp 224 2498 619
mp 221 2499 619
mp 108 2425 2500
= 1491 432
imp 2502 89
all 2503
imp 2504 89
= 2412 350
= 2415 350
imp 2507 2421
imp 2506 2508
imp 2505 2509
= 1599 878
imp 2511 89
all 2512
imp 2513 89
+ 718 213
= 2515 437
+ 2447 127
= 2517 437
imp 2518 187
imp 2516 2519
imp 2514 2520
all 2521
+ 878 1
= 2523 1195
imp 2524 89
all 2525
imp 2526 89
+ 1106 350
= 2528 489
imp 2529 2463
imp 2527 2530
all 2531
all 2532
spec 2482 112 2493
spec 2533 17 2534
spec 2522 5 2535
spec 2510 1 2536
mp 218 2537 619
mp 221 2538 619
mp 224 2539 619
mp 187 2501 2540
subst 982 5 1 2541 990
subst 620 1 5 2542 792
refl 1973
law 2544
subst 2417 5 1 2543 2545
= 1 2434
refl 223
law 2548
subst 2547 223 213 619 2549
subst 2414 223 1973 2546 2550
subst 2413 213 1973 2551 619
mp 2398 2411 2552
mp 2397 619 2553
intro 2554
gen 2555
mp 2396 619 2556
intro 2557
dne 2558
mp 37 619 2559
intro 2560
gen 2561
mp 243 619 2562
intro 2563
dne 2564
intro 2565
mp 256 619 619
intro 2567
intro 2568
mp 258 619 2569
intro 2570
dne 2571
mp 256 2566 2572
intro 2573
mp 258 619 2057
intro 2575
dne 2576
mp 251 2574 2577
intro 2578
mp 259 2579 619
intro 2580
mp 244 619 619
intro 2582
intro 2583
mp 246 619 2584
intro 2585
dne 2586
mp 244 2581 2587
intro 2588
mp 238 619 619
intro 2590
intro 2591
mp 246 619 2592
intro 2593
dne 2594
mp 238 2589 2595
intro 2596
mp 247 2597 619
intro 2598
intro 2599
gen 2600
gen 2601
gen 2602
gen 2603
mp 265 2394 2604
intro 2605
s 2412
+ 2607 1
= 2608 2412
imp 2609 89
all 2610
imp 2611 89
spec 172 220 619
+ 2434 1
= 2614 2412
imp 2615 89
all 2616
imp 2617 89
= 2608 2434
imp 2619 89
all 2620
imp 2621 89
+ 1604 213
s 2623
+ 2624 1
* 432 17
+ 2626 127
= 2625 2627
imp 2628 89
all 2629
imp 2630 89
+ 2627 1
= 2632 5
imp 2633 89
all 2634
imp 2635 89
= 2625 5
imp 2637 89
all 2638
imp 2639 89
imp 2636 2640
imp 2631 2641
* 878 127
+ 2643 350
s 2644
+ 2645 1
= 2646 17
imp 2647 89
all 2648
imp 2649 89
= 2646 5
imp 2651 89
all 2652
imp 2653 89
imp 108 2654
imp 2650 2655
all 2656
s 220
spec 125 2658 619
spec 2657 223 2659
spec 2642 220 2660
+ 1140 214
+ 2662 1
= 2663 2434
imp 2664 89
all 2665
imp 2666 89
= 2608 2662
imp 2668 89
all 2669
imp 2670 89
+ 1604 432
= 2625 2672
imp 2673 89
all 2674
imp 2675 89
+ 2672 1
= 2677 5
imp 2678 89
all 2679
imp 2680 89
imp 2681 2640
imp 2676 2682
spec 2657 2013 2659
spec 2683 223 2684
+ 1140 211
+ 2686 1
= 2687 2662
imp 2688 89
all 2689
imp 2690 89
= 2608 2686
imp 2692 89
all 2693
imp 2694 89
+ 1604 214
= 2625 2696
imp 2697 89
all 2698
imp 2699 89
+ 2696 1
= 2701 5
imp 2702 89
all 2703
imp 2704 89
imp 2705 2640
imp 2700 2706
+ 219 234
spec 2657 2708 2659
spec 2707 2013 2709
= 2658 2708
= 2607 1
imp 2712 2640
spec 110 2658 619
spec 2713 2708 2714
= 1 2686
addS 219 112
law 2717
refl 2708
law 2719
subst 2716 2708 2658 2718 2720
mp 2711 2715 2721
mp 2695 2710 2722
+ 1140 1
= 2724 1140
imp 2725 89
all 2726
imp 2727 89
+ 1604 1
= 2729 1604
imp 2730 89
all 2731
imp 2732 89
= 1491 5
imp 2734 89
all 2735
imp 2736 89
+ 1604 5
= 2701 2738
imp 2739 89
all 2740
imp 2741 89
imp 2737 2742
imp 2733 2743
+ 2643 1
= 2745 2643
imp 2746 89
all 2747
imp 2748 89
+ 2643 17
+ 2750 1
+ 2643 5
= 2751 2752
imp 2753 89
all 2754
imp 2755 89
imp 108 2756
imp 2749 2757
all 2758
* 1195 213
+ 2760 1
= 2761 112
imp 2762 89
all 2763
imp 2764 89
+ 2760 17
+ 2766 1
= 2767 135
imp 2768 89
all 2769
imp 2770 89
imp 108 2771
imp 2765 2772
all 2773
all 2774
spec 144 219 619
spec 2775 219 2776
spec 2759 234 2777
spec 2744 211 2778
spec 92 219 619
mp 2728 2779 2780
mp 218 2781 619
mp 2691 2723 2782
mp 2671 2685 2783
+ 509 1
= 2785 2434
imp 2786 89
all 2787
imp 2788 89
= 2663 509
imp 2790 89
all 2791
imp 2792 89
= 2677 2626
imp 2794 89
all 2795
imp 2796 89
+ 2626 1
= 2798 5
imp 2799 89
all 2800
imp 2801 89
imp 2802 2681
imp 2797 2803
+ 2643 878
+ 2805 1
= 2806 17
imp 2807 89
all 2808
imp 2809 89
= 2806 5
imp 2811 89
all 2812
imp 2813 89
imp 108 2814
imp 2810 2815
all 2816
spec 125 2013 619
spec 2817 222 2818
spec 2804 223 2819
* 214 159
+ 2821 1
= 2822 509
imp 2823 89
all 2824
imp 2825 89
= 2663 2821
imp 2827 89
all 2828
imp 2829 89
* 432 234
= 2677 2831
imp 2832 89
all 2833
imp 2834 89
+ 2831 1
= 2836 5
imp 2837 89
all 2838
imp 2839 89
imp 2840 2681
imp 2835 2841
spec 2817 2009 2818
spec 2842 222 2843
= 2013 2009
= 2662 1
imp 2846 2681
spec 110 2013 619
spec 2847 2009 2848
= 1 2821
mulS 211 5
law 2851
refl 2009
law 2853
subst 2850 2009 2013 2852 2854
mp 2845 2849 2855
mp 2830 2844 2856
= 2836 718
imp 2858 89
all 2859
imp 2860 89
imp 1428 2861
imp 1603 2862
= 2523 878
imp 2864 89
all 2865
imp 2866 89
* 878 17
+ 2868 1
= 2869 1106
imp 2870 89
all 2871
imp 2872 89
imp 108 2873
imp 2867 2874
all 2875
+ 1195 1
= 2877 112
imp 2878 89
all 2879
imp 2880 89
* 1195 17
+ 2882 1
= 2883 148
imp 2884 89
all 2885
imp 2886 89
imp 108 2887
imp 2881 2888
all 2889
all 2890
spec 157 211 619
spec 2891 211 2892
spec 2876 6 2893
spec 2863 1 2894
mp 1598 2895 1637
mp 195 2896 619
mp 2826 2857 2897
mp 2793 2820 2898
= 223 223
spec 2787 17 619
mp 2900 2901 2549
intro 2902
mp 2789 2899 2903
mp 2667 2784 2904
mp 2622 2661 2905
= 223 220
= 2434 1
imp 2908 2636
spec 110 223 619
spec 2909 220 2910
= 1 2412
refl 220
law 2913
subst 2912 220 213 619 2914
subst 2908 213 220 2915 619
mp 2907 2911 2916
mp 2618 2906 2917
mp 2612 2613 2918
intro 2919
imp 187 89
spec 209 1 619
spec 208 5 2922
mp 2921 2923 619
mp 195 2920 2924
intro 2925
dne 2926
intro 2927
intro 2928
intro 2929
gen 2930
gen 2931
gen 2932
gen 2933
gen 2934
gen 2935
mp 233 2606 2936
intro 2937
imp 620 89
spec 198 1 619
spec 197 5 2940
imp 121 89
imp 2942 2421
spec 189 5 619
spec 2943 1 2944
mp 183 2945 619
mp 187 2941 2946
imp 2250 121
spec 110 5 619
spec 2948 1 2949
subst 620 1 5 619 792
mp 104 2950 2951
mp 108 619 2952
intro 2953
mp 2939 2947 2954
intro 2955
gen 2956
gen 2957
mp 210 2938 2958
intro 2959
= 160 17
imp 2961 89
all 2962
imp 2963 89
spec 172 5 619
= 374 17
imp 2966 89
all 2967
imp 2968 89
imp 108 1428
imp 2969 2970
spec 1441 1 1442
spec 2971 5 2972
imp 2250 89
imp 2974 1428
imp 121 2975
spec 198 5 619
spec 2976 1 2977
mp 108 2978 619
mp 191 2979 619
mp 195 2973 2980
mp 187 2981 619
mp 2964 2965 2982
intro 2983
dne 2984
intro 2985
intro 2986
gen 2987
gen 2988
mp 203 2960 2989
intro 2990
spec 181 1 619
mp 175 2992 619
= 212 112
imp 2994 89
all 2995
imp 2996 89
spec 2995 1 619
+ 211 5
= 2999 1
= 1 133
refl 135
law 3002
subst 3001 135 17 619 3003
refl 17
law 3005
subst 611 17 135 3004 3006
= 2999 128
subst 982 5 176 619 990
+ 51 2400
+ 112 176
+ 127 6
= 1 3012
= 3012 1
+ 112 403
+ 51 5
+ 127 3016
= 3017 1
+ 51 113
+ 127 5
+ 51 3020
= 3021 403
= 128 2399
spec 15 112 619
spec 3023 1 3024
refl 3019
law 3026
subst 3022 113 2400 3025 3027
+ 127 403
+ 51 128
= 3029 3030
+ 213 8
+ 213 1
+ 5 3033
= 3032 3034
all 3035
spec 34 112 619
spec 3036 51 3037
spec 3031 1 3038
subst 3018 3019 3010 3028 3039
= 3012 128
= 6 1
+ 1 51
spec 15 1 619
spec 14 51 3044
+ 5 51
= 1 3046
= 3046 1
+ 1 0
s 3049
+ 5 0
s 3051
= 3052 176
add0 1
law 3054
refl 3050
law 3056
subst 3053 3049 1 3055 3057
addS 1 0
law 3059
subst 3048 3050 176 3058 3060
refl 3043
law 3062
subst 3047 3043 176 3061 3063
subst 3042 3043 403 3045 3064
refl 3011
law 3066
subst 3041 176 403 3065 3067
subst 3014 3015 3010 3040 3068
subst 3013 3011 3010 3069 3067
+ 51 112
+ 3071 1
+ 51 127
+ 3073 5
= 3074 1
+ 3073 1
= 3076 3030
+ 3016 1
+ 51 8
= 3078 3079
all 3080
spec 23 51 619
spec 3081 112 3082
spec 3077 1 3083
subst 3075 3019 3010 3028 3084
= 2999 13
= 211 1
+ 112 51
spec 3023 51 3024
+ 127 51
= 1 3090
= 3090 1
+ 112 0
s 3093
+ 127 0
s 3095
= 3096 176
add0 112
law 3098
refl 3094
law 3100
subst 3097 3093 112 3099 3101
addS 112 0
law 3103
subst 3092 3094 234 3102 3104
refl 3088
law 3106
subst 3091 3088 234 3105 3107
subst 3087 3088 3071 3089 3108
refl 374
law 3110
subst 3086 234 3071 3109 3111
subst 3000 3072 3010 3085 3112
subst 3000 3010 3011 3070 3113
subst 3008 176 5 3009 3114
subst 3000 135 17 3007 3115
mp 2966 2998 3116
intro 3117
mp 2997 619 3118
intro 3119
gen 3120
mp 179 2993 3121
intro 3122
dne 3123
mp 2969 619 3124
intro 3125
= 112 113
subst 620 1 0 619 792
= 1 3093
+ 17 0
add0 17
law 3131
refl 3130
law 3133
subst 3129 3130 17 3132 3134
subst 3127 0 1 3128 3135
subst 2108 25 5 619 3136
mp 37 619 3137
intro 3138
dne 3139
mp 2969 619 3140
intro 3141
mp 175 3126 3142
intro 3143
dne 3144
mp 2969 619 3145
intro 3146
gen 3147
mp 107 619 3148
intro 3149
dne 3150
intro 3151
intro 3152
gen 3153
gen 3154
mp 199 2991 3155
intro 3156
imp 195 89
= 8 159
imp 3159 89
all 3160
imp 3161 89
imp 3158 3162
all 3163
imp 189 3164
all 3165
imp 97 89
= 8 0
imp 3168 89
all 3169
imp 3170 89
imp 3167 3171
all 3172
ind 189
mp 97 619 2077
intro 3175
dne 3176
intro 3177
gen 3178
mp 3173 3174 3179
= 25 234
imp 3181 89
all 3182
imp 3183 89
= 8 211
imp 3185 89
all 3186
imp 3187 89
spec 166 1 619
spec 165 17 3189
= 128 5
imp 3191 89
all 3192
imp 3193 89
imp 3194 89
= 8 127
imp 3196 89
all 3197
imp 3198 89
imp 3195 3199
spec 3200 1 619
= 212 6
imp 3202 89
all 3203
imp 3204 89
imp 3194 3205
spec 166 17 619
spec 3206 1 3207
mp 121 3208 619
subst 1438 176 5 3009 3209
mp 2969 619 3210
intro 3211
mp 2942 3201 3212
mp 2421 3190 3213
subst 3188 176 5 3009 3214
mp 3184 619 3215
intro 3216
gen 3217
mp 179 2993 3218
intro 3219
dne 3220
mp 3162 619 3221
intro 3222
= 8 234
imp 3224 89
all 3225
imp 3226 89
spec 97 6 619
subst 3227 0 1 3128 3228
mp 3162 619 3229
intro 3230
mp 175 3223 3231
intro 3232
dne 3233
intro 3234
gen 3235
intro 3236
gen 3237
mp 3166 3180 3238
mp 190 3157 3239
intro 3240
= 176 0
imp 3242 89
= 6 176
imp 3244 89
all 3245
imp 3246 89
imp 3243 3247
imp 181 3248
all 3249
= 0 0
imp 3251 89
= 0 176
imp 3253 89
all 3254
imp 3255 89
imp 3252 3256
ind 181
refl 0
law 3259
mp 3251 619 3260
intro 3261
dne 3262
intro 3263
mp 3257 3258 3264
= 176 176
spec 3245 1 619
refl 176
law 3268
mp 3266 3267 3269
intro 3270
intro 3271
intro 3272
gen 3273
mp 3250 3265 3274
mp 182 3241 3275
intro 3276
nz 1
law 3278
+ 5 176
= 3280 3051
+ 1 6
= 3282 3049
= 6 0
imp 3283 3284
+ 1 159
= 3286 13
= 159 5
imp 3287 3288
all 3289
spec 46 176 619
spec 3290 0 3291
spec 3285 5 3292
+ 17 6
= 3294 1
+ 159 5
= 3296 1
= 1 3130
add0 5
law 3299
refl 3051
law 3301
subst 3298 3051 5 3300 3302
subst 3297 5 3051 3303 619
+ 51 13
= 1 3296
+ 51 17
+ 3307 5
= 3308 1
+ 51 18
= 3310 403
= 25 42
spec 15 5 619
spec 3312 1 3313
refl 3079
law 3315
subst 3311 8 13 3314 3316
+ 3307 1
+ 51 25
= 3318 3319
spec 3081 5 3082
spec 3320 1 3321
subst 3309 3079 3305 3317 3322
= 3296 13
spec 3312 51 3313
+ 17 51
= 1 3326
= 3326 1
s 3130
= 3329 176
refl 3052
law 3331
subst 3330 3051 5 3300 3332
addS 5 0
law 3334
subst 3328 3052 6 3333 3335
refl 3046
law 3337
subst 3327 3046 6 3336 3338
subst 1953 3046 3016 3325 3339
refl 7
law 3341
subst 3324 6 3016 3340 3342
subst 3297 3078 3305 3323 3343
subst 3306 7 3305 3344 3342
+ 5 403
+ 17 3016
= 3347 1
+ 17 403
= 3349 3319
+ 112 8
+ 5 113
= 3351 3352
all 3353
spec 34 5 619
spec 3354 51 3355
spec 3350 1 3356
subst 3348 3079 3305 3317 3357
= 3294 25
refl 3280
law 3360
subst 3359 176 403 3065 3361
subst 3295 3346 3305 3358 3362
subst 3295 3305 7 3345 3363
subst 3295 7 3051 3304 3364
mp 3281 3293 3365
mp 3242 3279 3366
mp 89 619 3367
intro 3368
gen 3369
mp 170 619 3370
intro 3371
dne 3372
intro 3373
gen 3374
mp 173 3277 3375
intro 3376
= 374 159
imp 3378 89
all 3379
imp 3380 89
spec 3379 1 619
+ 234 5
= 3383 176
= 1 135
refl 25
law 3386
subst 3385 25 5 619 3387
subst 982 5 25 3388 990
= 3383 1
+ 51 42
s 25
s 135
= 1 3393
= 3393 1
+ 42 51
+ 5 112
+ 3397 51
= 3398 1
+ 1 3307
= 3346 3079
spec 34 1 619
spec 33 51 3402
spec 3401 17 3403
+ 1 3326
+ 5 3088
= 3406 8
= 113 2400
spec 15 17 619
spec 3408 51 3409
refl 3405
law 3411
subst 3407 3326 3307 3410 3412
+ 3397 1
= 3414 3352
spec 23 1 619
spec 22 17 3416
spec 3415 51 3417
subst 3399 3405 3400 3413 3418
subst 3399 3400 3391 3404 3419
s 42
= 1 3398
+ 42 0
s 3423
+ 3397 0
s 3425
= 3426 176
add0 42
law 3428
refl 3424
law 3430
subst 3427 3423 42 3429 3431
addS 42 0
law 3433
subst 3399 3424 3421 3432 3434
refl 3396
law 3436
subst 3422 3396 3421 3435 3437
= 3393 176
spec 3408 1 3409
refl 3392
law 3441
subst 3439 25 42 3440 3442
subst 3395 3421 3396 3438 3443
subst 3395 3396 3391 3420 3444
subst 3394 3392 3391 3445 3442
+ 3071 5
= 3447 1
+ 51 135
= 3449 403
refl 3319
law 3451
subst 3450 25 42 3440 3452
= 3072 3019
spec 3081 17 3082
spec 3454 1 3455
subst 3448 3319 3391 3453 3456
= 3383 13
= 234 1
= 1 3088
= 3088 1
= 3094 176
refl 3329
law 3463
subst 3462 3130 17 3132 3464
addS 17 0
law 3466
subst 3461 3329 159 3465 3467
refl 3326
law 3469
subst 3460 3326 159 3468 3470
subst 3459 3326 3307 3410 3471
refl 160
law 3473
subst 3458 159 3307 3472 3474
subst 3390 3318 3391 3457 3475
subst 3390 3391 3392 3446 3476
subst 3384 25 5 3389 3477
mp 161 3382 3478
intro 3479
mp 3381 619 3480
intro 3481
gen 3482
mp 107 619 3483
intro 3484
dne 3485
intro 3486
gen 3487
gen 3488
mp 167 3377 3489
intro 3490
* 213 112
+ 3492 1
= 3493 146
imp 3494 89
all 3495
imp 3496 89
* 350 127
+ 3498 1
= 3499 3492
imp 3500 89
all 3501
imp 3502 89
* 5 112
+ 3504 757
+ 3492 3505
= 3506 146
spec 3501 3505 619
* 17 127
+ 3509 64
+ 3498 3510
= 3511 536
+ 213 5
+ 350 17
= 1 3514
refl 3513
law 3516
subst 3515 3513 127 619 3517
subst 2373 127 3513 3518 2375
* 3514 5
+ 3509 3520
+ 3498 3521
* 3514 1
= 3522 3523
= 1 3020
refl 113
law 3526
subst 3525 113 17 619 3527
subst 611 17 113 3528 3006
= 3522 1
* 112 213
+ 3504 3531
+ 968 3532
+ 64 3533
* 3513 113
* 3514 3020
= 1 3536
= 3536 1
+ 5 213
* 3539 2400
+ 17 350
+ 5 127
* 3541 3542
= 3543 1
+ 64 3504
+ 968 3531
+ 3545 3546
* 5 17
+ 3548 3509
* 127 350
+ 351 3550
+ 3549 3551
= 3552 1
+ 3504 3546
+ 64 3554
+ 3509 3551
+ 3548 3556
+ 3548 1
= 3557 3558
+ 351 1
+ 3509 3560
+ 3509 1
+ 351 3562
= 3561 3563
+ 3531 8
+ 3531 1
+ 5 3566
= 3565 3567
all 3568
spec 34 3504 619
spec 3569 968 3570
spec 3564 3531 3571
refl 3555
law 3573
subst 3559 3554 3533 3572 3574
+ 3549 1
+ 3548 3562
= 3576 3577
* 17 112
+ 3579 5
+ 3580 1
+ 3579 8
= 3581 3582
all 3583
spec 23 64 619
spec 3584 3504 3585
spec 3578 3546 3586
subst 3553 3555 3534 3575 3587
* 5 2400
* 213 2400
+ 3589 3590
* 17 3542
* 350 3542
+ 3592 3593
= 3594 1
+ 3545 3590
+ 3549 3593
= 3597 3576
= 3593 1
* 213 1
+ 3600 3492
* 350 5
+ 3602 3498
= 3603 1
+ 968 3492
+ 351 3498
= 3606 3560
* 350 1
= 3608 1223
spec 66 213 619
spec 3609 112 3610
refl 3605
law 3612
subst 3607 3492 3531 3611 3613
+ 1 3498
= 3603 3615
spec 3609 1 3610
refl 3601
law 3618
subst 3616 3600 968 3617 3619
subst 3604 3605 3546 3614 3620
* 350 8
+ 3602 3608
= 3622 3623
* 437 8
* 437 5
* 437 1
+ 3626 3627
= 3625 3628
all 3629
spec 74 213 619
spec 3630 1 3631
spec 3624 112 3632
subst 3599 3601 3546 3621 3633
refl 3596
law 3635
subst 3598 3590 3546 3634 3636
+ 1 3593
= 3594 3638
= 3592 1
+ 59 3504
+ 69 3509
+ 1 3509
= 3642 3643
* 1 17
= 70 3645
spec 66 5 619
spec 3646 1 3647
refl 3641
law 3649
subst 3644 59 64 3648 3650
* 112 8
* 112 1
+ 148 3653
= 3652 3654
all 3655
spec 74 5 619
spec 3656 1 3657
spec 72 112 3658
subst 3640 3641 3545 3651 3659
refl 3591
law 3661
subst 3639 3589 3545 3660 3662
subst 3595 3596 3547 3637 3663
* 3541 1
+ 70 3608
= 3665 3666
* 135 1
+ 3653 59
= 3668 3669
all 3670
spec 80 5 619
spec 3671 213 3672
spec 3667 2400 3673
subst 3544 3591 3547 3664 3674
subst 3544 3547 3534 3588 3675
* 3539 113
* 3541 3020
= 3678 3665
refl 3677
law 3680
subst 3679 113 2400 3025 3681
* 1 3020
= 3536 3683
+ 350 1
+ 1 350
= 3685 3686
spec 15 213 619
spec 3687 5 3688
refl 3535
law 3690
subst 3684 3513 3539 3689 3691
subst 3538 3677 3540 3682 3692
subst 3538 3540 3534 3676 3693
subst 3537 3535 3534 3694 3691
+ 968 3504
+ 64 3696
+ 3531 3697
+ 351 3509
+ 3548 3699
+ 3550 3700
= 3701 1
+ 3531 3696
+ 64 3703
+ 3550 3699
+ 3548 3705
= 3706 3558
= 3705 1
+ 3531 3504
+ 968 3709
+ 3550 3509
+ 351 3711
= 3712 3560
+ 3550 1
+ 1 3550
= 3714 3715
spec 15 3531 619
spec 3716 3504 3717
refl 3710
law 3719
subst 3713 3709 3532 3718 3720
+ 3550 3560
+ 351 3714
= 3722 3723
* 213 437
+ 3725 8
+ 3725 1
+ 5 3727
= 3726 3728
all 3729
spec 34 3531 619
spec 3730 968 3731
spec 3724 3504 3732
subst 3708 3710 3533 3721 3733
refl 3704
law 3735
subst 3707 3703 3533 3734 3736
+ 3550 3558
+ 3548 3714
= 3738 3739
spec 3730 64 3731
spec 3740 3696 3741
subst 3702 3704 3534 3737 3742
* 3513 1
+ 3504 3744
+ 3531 3745
+ 3550 3521
= 3747 3714
= 3521 1
+ 64 968
+ 3504 3750
+ 3548 351
+ 3509 3752
= 3753 1
+ 3504 968
+ 64 3755
+ 3509 351
+ 3548 3757
= 3758 3558
= 3562 3643
spec 15 3504 619
spec 3760 968 3761
refl 3756
law 3763
subst 3759 3755 3696 3762 3764
+ 3509 3558
= 3766 3577
spec 3569 64 3570
spec 3767 968 3768
subst 3754 3756 3697 3765 3769
= 3521 3562
= 3520 1
* 3539 1
* 3541 5
= 3774 1
+ 59 3600
+ 69 3602
= 3777 1
+ 64 3600
+ 3548 3602
= 3780 3558
refl 3779
law 3782
subst 3781 3600 968 3617 3783
+ 1 3602
= 3777 3785
refl 3776
law 3787
subst 3786 59 64 3648 3788
subst 3778 3779 3750 3784 3789
spec 3667 1 3673
subst 3775 3776 3750 3790 3791
= 3520 64
refl 3744
law 3794
subst 3793 3513 3539 3689 3795
subst 3772 3773 3750 3792 3796
refl 3745
law 3798
subst 3771 3744 3750 3797 3799
subst 3749 3751 3697 3770 3800
refl 3746
law 3802
subst 3748 3745 3697 3801 3803
+ 1 3521
= 3522 3805
+ 3492 3745
refl 3807
law 3808
subst 3806 3492 3531 3611 3809
subst 3530 3746 3698 3804 3810
subst 3530 3698 3534 3743 3811
subst 3530 3534 3535 3695 3812
subst 3524 113 17 3529 3813
subst 3512 3513 127 3519 3814
mp 3507 3508 3815
intro 3816
mp 3503 619 3817
intro 3818
gen 3819
mp 116 619 3820
intro 3821
dne 3822
mp 3497 619 3823
intro 3824
gen 3825
mp 131 619 3826
intro 3827
dne 3828
intro 3829
intro 3830
gen 3831
gen 3832
gen 3833
gen 3834
mp 158 3491 3835
intro 3836
+ 213 112
+ 3838 1
= 3839 133
imp 3840 89
all 3841
imp 3842 89
+ 350 127
+ 3844 1
= 3845 3838
imp 3846 89
all 3847
imp 3848 89
+ 3838 8
= 3850 133
spec 3847 8 619
+ 3844 18
= 3853 2400
+ 3514 1
= 3853 3855
= 3853 1
+ 112 213
+ 5 3858
+ 1 3859
+ 3513 113
+ 3514 3020
= 1 3862
= 3862 1
+ 3539 2400
+ 3541 3542
= 3866 1
+ 1 3858
+ 5 3868
spec 3354 1 3355
spec 32 3858 3870
+ 213 2400
+ 5 3872
+ 350 3542
+ 17 3874
= 3875 25
= 3874 1
+ 1 3838
+ 5 3844
= 3879 8
spec 3687 112 3688
refl 3878
law 3882
subst 3880 3838 3858 3881 3883
+ 350 8
+ 5 3685
= 3885 3886
+ 437 8
+ 5 1411
= 3888 3889
all 3890
spec 34 213 619
spec 3891 1 3892
spec 3887 112 3893
subst 3877 3878 3868 3884 3894
refl 3873
law 3896
subst 3876 3872 3868 3895 3897
+ 3541 1
+ 17 3685
= 3899 3900
+ 135 1
= 3902 3351
all 3903
spec 23 5 619
spec 3904 213 3905
spec 3901 2400 3906
subst 3867 3873 3869 3898 3907
subst 3867 3869 3860 3871 3908
+ 3539 113
+ 3541 3020
= 3911 3899
refl 3910
law 3913
subst 3912 113 2400 3025 3914
+ 1 3020
= 3862 3916
refl 3861
law 3918
subst 3917 3513 3539 3689 3919
subst 3864 3910 3865 3915 3920
subst 3864 3865 3860 3909 3921
subst 3863 3861 3860 3922 3919
+ 3858 13
+ 127 350
+ 5 17
+ 3925 3926
= 3927 1
+ 1 3539
+ 112 3929
+ 5 3541
+ 127 3931
= 3932 1
+ 112 3539
+ 1 3934
+ 127 3541
+ 5 3936
= 3937 8
+ 127 25
+ 17 128
= 3939 3940
spec 3036 5 3037
spec 3941 213 3942
refl 3935
law 3944
subst 3938 3934 3859 3943 3945
+ 127 8
+ 5 128
= 3947 3948
spec 3036 1 3037
spec 3949 3539 3950
subst 3933 3935 3860 3946 3951
+ 213 13
+ 112 3953
+ 350 3926
+ 127 3955
= 3956 128
= 3955 1
+ 1 3513
+ 5 3514
= 3960 8
refl 3959
law 3962
subst 3961 3513 3539 3689 3963
spec 3887 5 3893
subst 3958 3959 3929 3964 3965
refl 3954
law 3967
subst 3957 3953 3929 3966 3968
+ 3925 1
+ 127 3685
= 3970 3971
+ 3513 1
= 3973 3032
all 3974
spec 23 112 619
spec 3975 213 3976
spec 3972 13 3977
subst 3928 3954 3930 3969 3978
subst 3928 3930 3860 3952 3979
+ 3858 8
+ 3925 18
= 3982 3970
refl 3981
law 3984
subst 3983 8 13 3314 3985
+ 1 18
= 3853 3987
refl 3850
law 3989
subst 3988 3838 3858 3881 3990
subst 3857 3981 3924 3986 3991
subst 3857 3924 3860 3980 3992
subst 3857 3860 3861 3923 3993
subst 3856 113 17 3529 3994
subst 3854 3513 127 3519 3995
mp 3851 3852 3996
intro 3997
mp 3849 619 3998
intro 3999
gen 4000
mp 116 619 4001
intro 4002
dne 4003
mp 3843 619 4004
intro 4005
gen 4006
mp 131 619 4007
intro 4008
dne 4009
intro 4010
intro 4011
gen 4012
gen 4013
gen 4014
gen 4015
mp 145 3837 4016
intro 4017
= 128 17
imp 4019 89
all 4020
imp 4021 89
= 3033 112
imp 4023 89
all 4024
imp 4025 89
= 3947 17
spec 4024 8 619
+ 213 18
= 4029 1
= 4029 13
= 1 127
+ 213 17
= 1 4033
refl 3020
law 4035
subst 4034 3020 112 619 4036
refl 112
law 4038
subst 4032 112 3020 4037 4039
+ 1 3542
+ 3020 1
+ 4033 5
= 1 4043
= 4043 1
+ 3542 1
+ 17 213
+ 4047 5
= 4048 1
+ 5 2399
spec 32 127 3870
+ 17 3513
= 4052 25
= 3033 2404
spec 15 127 619
spec 4054 1 4055
refl 3948
law 4057
subst 4053 128 2399 4056 4058
+ 4047 1
+ 17 3033
= 4060 4061
spec 3904 127 3905
spec 4062 1 4063
subst 4049 3948 4050 4059 4064
subst 4049 4050 4041 4051 4065
= 4043 13
spec 4054 5 4055
refl 4042
law 4069
subst 4067 3020 3542 4068 4070
subst 4045 4046 4041 4066 4071
subst 4044 4042 4041 4072 4070
+ 127 13
+ 213 3926
= 4075 1
+ 5 4033
= 4077 8
refl 3916
law 4079
subst 4078 3020 3542 4068 4080
all 3887
spec 34 127 619
spec 4082 1 4083
spec 3035 5 4084
subst 4076 3916 4041 4081 4085
= 4029 3033
refl 3947
law 4088
subst 4087 8 13 3314 4089
subst 4030 4074 4041 4086 4090
subst 4030 4041 4042 4073 4091
subst 4031 3020 112 4040 4092
subst 4030 113 17 3529 4093
mp 4027 4028 4094
intro 4095
mp 4026 619 4096
intro 4097
gen 4098
mp 116 619 4099
intro 4100
dne 4101
mp 4022 619 4102
intro 4103
gen 4104
mp 116 619 4105
intro 4106
dne 4107
intro 4108
intro 4109
gen 4110
gen 4111
gen 4112
mp 126 4018 4113
intro 4114
= 3051 1
spec 106 0 619
= 3130 1
subst 4118 5 1 619 3300
mp 4116 4117 4119
intro 4120
intro 4121
gen 4122
gen 4123
mp 111 4115 4124
intro 4125
= 3043 176
spec 100 51 619
= 1 6
subst 4129 176 403 3065 3269
subst 3048 403 176 4130 3045
mp 4127 4128 4131
intro 4132
gen 4133
mp 103 4126 4134
intro 4135
spec 95 1 619
spec 3 1 619
mp 3 4137 4138
intro 4139
gen 4140
mp 98 4136 4141
intro 4142
= 3049 1
spec 90 0 619
mp 4144 4145 3055
intro 4146
gen 4147
mp 93 4143 4148
intro 4149
* 69 176
* 5 176
* 17 4152
= 4151 4153
imp 84 4154
all 4155
* 59 0
* 1 0
* 5 4158
= 4157 4159
ind 84
* 69 0
= 4162 1
= 0 1
* 5 0
* 17 0
= 4166 70
= 1 4165
mul0 1
law 4169
refl 4158
law 4171
subst 4168 4158 0 4170 4172
refl 4165
law 4174
subst 4167 0 4158 4173 4175
= 1 4166
mul0 5
law 4178
subst 4177 4165 0 4179 4175
subst 4164 4165 4159 4176 4180
mul0 59
law 4182
subst 4163 0 4159 4181 4183
mp 4160 4161 4184
* 112 17
* 4186 6
= 4187 1
+ 82 69
* 4186 5
+ 4190 4186
= 4191 1
+ 83 69
* 112 69
+ 4194 4186
= 4195 1
+ 59 5
* 17 4197
+ 69 17
* 112 4199
= 4200 3653
* 17 6
= 1 4202
mulS 5 1
law 4204
refl 4152
law 4206
subst 4203 4152 4197 4205 4207
refl 4198
law 4209
subst 4201 4197 4152 4208 4210
= 1 4200
+ 69 1
* 112 4213
+ 4194 3653
= 4214 4215
* 127 8
+ 1063 757
= 4217 4218
all 4219
spec 74 17 619
spec 4220 59 4221
spec 4216 5 4222
subst 4212 4198 4193 4223 4210
subst 4196 4198 4153 4211 4224
+ 1 4186
= 4191 4226
refl 4189
law 4228
subst 4227 82 83 619 4229
subst 4192 4193 4153 4225 4230
mulS 69 1
law 4232
subst 4188 4189 4153 4231 4233
intro 4234
gen 4235
mp 4156 4185 4236
gen 4237
gen 4238
mp 87 4150 4239
intro 4240
+ 112 17
* 4242 5
= 4243 1
* 1 18
* 5 4242
= 4246 1
+ 3645 64
+ 3504 3548
= 4249 1
+ 70 64
+ 148 3548
+ 148 1
= 4252 4253
spec 66 1 619
spec 65 5 4255
refl 4251
law 4257
subst 4254 64 59 4256 4258
+ 1 3548
= 4249 4260
spec 65 17 4255
refl 4248
law 4263
subst 4261 3645 70 4262 4264
subst 4250 4251 77 4259 4265
* 5 113
+ 3504 59
= 4267 4268
spec 74 1 619
spec 73 17 4270
spec 4269 5 4271
subst 4247 4248 77 4266 4272
* 4242 1
* 1 4242
= 4274 4275
spec 66 18 619
spec 4276 1 4277
subst 4244 4245 77 4273 4278
gen 4279
gen 4280
gen 4281
mp 81 4241 4282
intro 4283
* 17 3280
* 17 176
+ 69 4286
= 4285 4287
imp 72 4288
all 4289
* 5 3049
+ 59 4165
= 4291 4292
ind 72
* 17 3051
= 4295 1
= 69 1
+ 59 0
+ 69 0
= 4299 4213
refl 4298
law 4301
subst 4300 0 4165 4180 4302
= 1 4299
add0 59
law 4305
subst 4304 4298 59 4306 4302
subst 4297 4298 4292 4303 4307
= 4295 70
refl 4291
law 4310
subst 4309 3049 1 3055 4311
subst 4296 59 4292 4308 4312
mp 4293 4294 4313
* 112 3294
= 4315 1
* 17 9
s 18
* 112 4318
= 4319 1
+ 68 17
* 112 18
+ 4322 112
= 4323 1
+ 71 17
+ 4186 148
+ 4326 112
= 4327 1
+ 70 17
+ 69 4329
+ 148 112
+ 4186 4331
+ 4186 1
= 4332 4333
* 112 6
= 1 4335
mulS 17 1
law 4337
refl 4286
law 4339
subst 4336 4286 4329 4338 4340
refl 4330
law 4342
subst 4334 4329 4286 4341 4343
+ 4326 1
+ 4186 4253
= 4345 4346
* 127 112
+ 4348 5
+ 4349 1
+ 4348 8
= 4350 4351
all 4352
spec 23 69 619
spec 4353 70 4354
spec 4347 17 4355
subst 4328 4330 4287 4344 4356
= 4323 2400
refl 4321
law 4359
subst 4358 68 71 619 4360
subst 4324 4325 4287 4357 4361
mulS 17 8
law 4363
subst 4320 4321 4287 4362 4364
= 4315 3653
addS 5 1
law 4367
refl 4285
law 4369
subst 4366 3280 9 4368 4370
subst 4316 4317 4287 4365 4371
intro 4372
gen 4373
mp 4290 4314 4374
gen 4375
gen 4376
mp 75 4284 4377
intro 4378
= 4152 1717
imp 65 4380
all 4381
= 4158 48
ind 65
= 4165 1
* 0 5
= 1 4386
spec 49 1 619
refl 48
law 4389
subst 4387 48 0 4388 4390
subst 4385 0 48 4391 4170
mp 4383 4384 4392
= 4202 1
= 4199 1
+ 64 5
* 6 17
= 1 4397
spec 62 1 619
spec 61 5 4399
refl 1717
law 4401
subst 4398 1717 4396 4400 4402
= 4199 42
refl 4197
law 4405
subst 4404 59 64 619 4406
subst 4395 4396 1717 4403 4407
subst 4394 4197 1717 4408 4205
intro 4409
gen 4410
mp 4382 4393 4411
gen 4412
mp 67 4379 4413
intro 4414
* 6 176
+ 4152 176
= 4416 4417
imp 61 4418
all 4419
+ 4158 0
= 1877 4421
ind 61
= 1881 1
+ 4165 0
= 1 4425
add0 4158
law 4427
refl 4421
law 4429
subst 4426 4421 4158 4428 4430
subst 4164 4158 4421 4431 4173
subst 4424 0 4421 4432 1885
mp 4422 4423 4433
* 159 6
= 4435 1
* 159 5
+ 4437 159
= 4438 1
+ 60 6
+ 69 5
+ 4441 159
= 4442 1
+ 60 5
s 4444
+ 4441 17
s 4446
= 4447 1
+ 4197 1
s 4449
+ 4199 5
s 4451
= 4452 1
+ 4197 176
+ 4199 6
= 4455 3282
refl 4454
law 4457
subst 4456 4197 4152 4208 4458
= 1 4455
addS 4197 1
law 4461
subst 4460 4454 4450 4462 4458
subst 4453 4454 4417 4459 4463
= 4447 176
+ 4441 1
+ 4213 5
= 4466 4467
+ 4186 5
+ 4469 1
+ 4333 5
= 4470 4471
all 4472
spec 29 59 619
spec 4473 1 4474
spec 4468 5 4475
refl 4445
law 4477
subst 4465 4444 4449 4476 4478
subst 4448 4450 4417 4464 4479
addS 60 5
law 4481
subst 4443 4445 4417 4480 4482
= 4438 3286
subst 4484 58 60 619 2028
subst 4439 4440 4417 4483 4485
mulS 6 1
law 4487
subst 4436 2026 4417 4486 4488
intro 4489
gen 4490
mp 4420 4434 4491
gen 4492
mp 63 4415 4493
intro 4494
* 51 176
= 4496 176
imp 56 4497
all 4498
* 51 0
= 4500 0
ind 56
mul0 51
law 4503
mp 4501 4502 4504
* 51 6
= 4506 1
+ 55 51
+ 331 51
= 4509 1
+ 55 0
s 4511
+ 331 0
s 4513
= 4514 1
s 55
= 332 176
refl 4516
law 4518
subst 4517 55 1 619 4519
= 4514 176
add0 55
law 4522
refl 4512
law 4524
subst 4521 4511 55 4523 4525
subst 4515 4516 176 4520 4526
addS 55 0
law 4528
subst 4510 4512 176 4527 4529
mulS 51 1
law 4531
subst 4507 4508 176 4530 4532
intro 4533
gen 4534
mp 4499 4505 4535
mp 57 4495 4536
intro 4537
* 5 51
= 4539 1
+ 4158 1
+ 4165 5
= 4542 1
= 4542 13
refl 4541
law 4545
subst 4544 4158 0 4170 4546
subst 4543 2 1 4138 4547
mulS 1 0
law 4549
subst 4540 4541 1 4548 4550
gen 4551
mp 54 4538 4552
intro 4553
* 0 176
= 4555 0
imp 49 4556
all 4557
* 0 0
= 4559 0
ind 49
mul0 0
law 4562
mp 4560 4561 4563
* 0 6
= 4565 1
+ 48 0
+ 4386 0
= 4568 1
add0 48
law 4570
subst 4569 48 0 619 4571
mulS 0 1
law 4573
subst 4566 4567 0 4572 4574
intro 4575
gen 4576
mp 4558 4564 4577
mp 50 4554 4578
intro 4579
= 113 25
imp 4581 2397
= 128 8
= 127 5
imp 4583 4584
all 4585
spec 40 17 619
spec 4586 5 4587
spec 4582 1 4588
= 135 1
= 3397 1
spec 14 5 3044
subst 4591 13 8 4592 619
subst 4590 42 8 4593 3440
mp 36 4589 4594
intro 4595
gen 4596
gen 4597
gen 4598
mp 47 4580 4599
intro 4600
+ 17 176
= 4602 3280
imp 4603 37
imp 38 4604
all 4605
= 3051 3049
imp 4607 104
ind 38
subst 4118 3049 1 3055 619
subst 2250 3051 1 4610 3303
intro 4611
mp 4608 4609 4612
= 3392 9
inj 25 8
law 4615
+ 112 6
= 4617 1
subst 4618 3280 9 4368 619
= 1 4617
addS 17 1
law 4621
refl 4602
law 4623
subst 4620 4602 3392 4622 4624
subst 3395 4602 9 4619 4625
mp 4614 4616 4626
mp 36 619 4627
intro 4628
intro 4629
gen 4630
mp 4606 4613 4631
gen 4632
gen 4633
mp 41 4601 4634
intro 4635
+ 112 18
= 4637 1
+ 4242 5
= 4639 1
+ 3926 1
+ 17 112
+ 4642 1
+ 17 113
= 4643 4644
spec 3904 17 3905
spec 4645 1 4646
= 4639 13
spec 3408 5 3409
refl 19
law 4650
subst 4648 18 3926 4649 4651
subst 4640 4641 31 4647 4652
= 1 4639
+ 4242 1
+ 112 25
= 4655 4656
= 4042 3947
all 4658
spec 23 17 619
spec 4659 5 4660
spec 4657 1 4661
subst 4654 19 20 4662 4651
subst 4638 19 31 4653 4663
gen 4664
gen 4665
gen 4666
mp 35 4636 4667
intro 4668
+ 17 13
+ 135 17
= 1 4671
spec 4659 1 4660
spec 3903 5 4673
refl 26
law 4675
subst 4672 26 4670 4674 4676
= 4637 113
refl 20
law 4679
subst 4678 8 13 3314 4680
subst 4638 4670 26 4677 4681
subst 4640 20 26 4682 4662
gen 4683
gen 4684
gen 4685
mp 30 4669 4686
intro 4687
+ 18 176
+ 17 3280
= 4689 4690
imp 21 4691
all 4692
+ 8 0
+ 5 3049
= 4694 4695
ind 21
+ 18 0
= 4698 1
= 18 25
= 1 3051
refl 3049
law 4702
subst 4701 3049 1 3055 4703
refl 8
law 4705
subst 4700 1 3049 4704 4706
add0 8
law 4708
subst 4699 8 4695 4707 4709
mp 4696 4697 4710
+ 4242 6
= 4712 1
s 19
s 4639
= 4715 1
s 20
s 4637
= 4718 1
+ 17 9
+ 112 4318
= 4721 113
= 1 3294
subst 4723 3280 9 4368 3361
refl 4720
law 4725
subst 4722 9 3280 4724 4726
= 1 4721
addS 17 8
law 4729
subst 4728 4720 4717 4730 4726
subst 4719 4720 4690 4727 4731
= 4715 176
refl 4714
law 4734
subst 4733 19 20 619 4735
subst 4716 4717 4690 4732 4736
addS 18 1
law 4738
subst 4713 4714 4690 4737 4739
intro 4740
gen 4741
mp 4693 4711 4742
gen 4743
gen 4744
mp 24 4688 4745
intro 4746
+ 176 5
= 3280 4748
imp 14 4749
all 4750
= 3049 2
ind 14
+ 0 5
= 1 4754
refl 2
law 4756
subst 4755 2 1 4138 4757
subst 4116 1 2 4758 3055
mp 4752 4753 4759
= 4318 1
s 13
+ 6 17
= 1 4763
spec 11 1 619
spec 10 5 4765
refl 4748
law 4767
subst 4764 4748 4762 4766 4768
= 4318 176
refl 9
law 4771
subst 4770 8 13 619 4772
subst 4761 4762 4748 4769 4773
subst 3295 9 4748 4774 4368
intro 4775
gen 4776
mp 4751 4760 4777
gen 4778
mp 16 4747 4779
intro 4780
+ 6 176
s 3280
= 4782 4783
imp 10 4784
all 4785
+ 176 0
= 4787 3050
ind 10
+ 6 0
= 4790 1
subst 3244 1 3049 4704 3269
add0 176
law 4793
subst 4791 176 3050 4792 4794
mp 4788 4789 4795
+ 159 6
= 4797 1
s 7
s 3296
= 4800 1
s 9
s 4318
= 4803 176
refl 4802
law 4805
subst 4804 9 3280 4724 4806
= 4800 176
refl 4799
law 4809
subst 4808 7 9 619 4810
subst 4801 4802 4783 4807 4811
addS 6 1
law 4813
subst 4798 4799 4783 4812 4814
intro 4815
gen 4816
mp 4786 4796 4817
gen 4818
mp 12 4781 4819
intro 4820
+ 0 176
= 4822 176
imp 3 4823
all 4824
+ 0 0
= 4826 0
ind 3
add0 0
law 4829
mp 4827 4828 4830
+ 0 6
= 4832 1
s 2
s 4754
= 4835 176
refl 4834
law 4837
subst 4836 2 1 619 4838
addS 0 1
law 4840
subst 4833 4834 176 4839 4841
intro 4842
gen 4843
mp 4825 4831 4844
mp 4 4821 4845"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 6
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 6 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1)))) → False)) → False) → ((∀ n4 : Nat, ((((((∀ n5 : Nat, (((n1 + n5) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n0 = 0) → (n2 = 0)) → (((((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n5 * n4) = n0) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n1) → False)) → False) → (((n0 = 0) → False) → (((∀ n5 : Nat, (((n1 * n5) = n4) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1)))) → False)) → False) → False) → (n2 = 0)) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n3) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n1)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1))))) → (∃ n4 : Nat, (((∃ n5 : Nat, ((n1 + n5) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n0 = 0) → (n2 = 0)) ∧ ((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)))))))) ∧ ((n5 * n4) = n0))) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n1)) → (((n0 = 0) → False) → ((∃ n5 : Nat, ((n1 * n5) = n4)) → False)))))))) ∧ ((((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n1)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1))))) → False) → (n2 = 0))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) → (∃ n4 : Nat, (((Nat.succ 0) + n4) = n3)))))))) :=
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
