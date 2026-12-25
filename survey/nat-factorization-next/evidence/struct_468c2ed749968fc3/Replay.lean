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
v n2
= 8 9
imp 10 3
all 11
imp 12 3
* 0 7
v n3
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
imp 33 2
= 15 1
imp 35 2
* 5 0
s 37
= 8 38
imp 39 3
all 40
imp 41 3
* 7 38
+ 43 5
= 9 44
imp 45 3
all 46
imp 47 3
imp 48 3
imp 42 49
imp 50 3
s 9
+ 52 7
v n7
= 53 54
imp 55 3
all 56
imp 57 3
s 0
+ 59 7
* 52 15
s 61
= 60 62
imp 63 3
all 64
imp 65 3
v n4
* 7 62
+ 68 0
= 67 69
imp 70 3
all 71
imp 72 3
imp 73 3
imp 66 74
imp 75 3
v n8
* 0 77
s 78
+ 79 7
s 52
* 81 15
s 82
= 80 83
imp 84 3
all 85
imp 86 3
* 7 83
+ 88 78
= 67 89
imp 90 3
all 91
imp 92 3
imp 93 3
imp 87 94
imp 95 3
imp 76 96
imp 58 97
all 98
all 99
s 15
+ 101 7
v n5
s 103
* 104 0
s 105
= 102 106
imp 107 3
all 108
imp 109 3
* 7 106
+ 111 15
= 9 112
imp 113 3
all 114
imp 115 3
imp 116 3
imp 110 117
imp 118 3
imp 119 3
imp 100 120
imp 121 3
imp 122 3
imp 51 123
imp 124 3
imp 125 3
all 126
imp 127 3
imp 128 3
all 129
imp 130 3
* 7 0
= 132 67
imp 133 3
imp 131 134
imp 135 3
imp 136 3
all 137
imp 138 3
= 8 15
imp 140 3
all 141
imp 142 3
imp 35 3
* 15 7
= 145 0
imp 146 3
all 147
imp 148 3
imp 149 3
imp 144 150
imp 143 151
imp 152 3
imp 139 153
imp 154 3
imp 155 3
imp 36 156
imp 157 3
imp 158 3
imp 34 159
imp 160 3
imp 161 3
all 162
imp 163 3
imp 28 164
imp 28 3
= 7 1
imp 166 167
imp 168 3
imp 165 169
imp 170 3
= 60 15
imp 172 3
all 173
imp 174 3
imp 171 175
all 176
imp 4 177
all 178
all 179"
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
+ 135 1
= 159 18
imp 160 89
all 161
imp 162 89
imp 163 117
all 164
all 165
all 166
s 17
+ 168 1
= 169 6
imp 170 89
all 171
imp 172 89
imp 108 173
all 174
all 175
= 7 5
imp 177 89
all 178
imp 179 89
imp 180 89
all 181
= 169 5
imp 183 89
all 184
imp 185 89
imp 104 89
imp 186 187
all 188
all 189
= 1 0
imp 191 89
s 1
= 5 193
imp 194 89
all 195
imp 196 89
imp 192 197
all 198
imp 108 89
= 8 17
imp 201 89
all 202
imp 203 89
imp 200 204
all 205
all 206
imp 187 186
imp 108 208
all 209
all 210
imp 204 104
imp 108 212
all 213
all 214
s 51
+ 216 1
* 51 5
s 218
= 217 219
imp 220 89
all 221
imp 222 89
* 1 219
+ 224 51
= 17 225
imp 226 89
all 227
imp 228 89
imp 229 89
imp 223 230
imp 231 89
= 169 0
imp 233 89
all 234
imp 235 89
* 168 112
s 237
= 7 238
imp 239 89
all 240
imp 241 89
* 1 238
+ 243 5
= 127 244
imp 245 89
all 246
imp 247 89
imp 248 89
imp 242 249
imp 250 89
v n5
* 5 252
s 253
+ 254 1
s 168
* 256 112
s 257
= 255 258
imp 259 89
all 260
imp 261 89
* 1 258
+ 263 253
= 127 264
imp 265 89
all 266
imp 267 89
imp 268 89
imp 262 269
imp 270 89
imp 251 271
imp 236 272
all 273
all 274
imp 232 89
imp 275 276
imp 277 89
imp 278 89
imp 232 279
imp 280 89
imp 281 89
all 282
imp 283 89
imp 284 89
all 285
imp 286 89
all 287
+ 51 1
= 289 6
imp 290 89
all 291
imp 292 89
all 293
= 289 17
imp 295 89
all 296
imp 297 89
= 289 5
imp 299 89
all 300
imp 301 89
= 289 69
imp 303 89
all 304
imp 305 89
imp 302 306
imp 298 307
all 308
all 309
* 112 1
= 311 17
imp 312 89
all 313
imp 314 89
= 311 69
imp 316 89
all 317
imp 318 89
imp 315 319
all 320
all 321
all 322
imp 173 108
all 324
all 325
= 25 69
imp 327 89
all 328
imp 329 89
imp 302 330
all 331
all 332
= 8 112
imp 334 89
all 335
imp 336 89
= 59 17
imp 338 89
all 339
imp 340 89
imp 337 341
imp 302 342
all 343
imp 121 89
imp 344 345
imp 346 89
imp 347 89
imp 302 348
imp 349 89
imp 350 89
all 351
imp 352 89
all 353
all 354
s 112
= 7 356
imp 357 89
all 358
imp 359 89
* 356 1
+ 361 5
= 362 17
imp 363 89
all 364
imp 365 89
imp 366 89
imp 360 367
imp 368 89
imp 369 89
all 370
imp 371 89
all 372
all 373
* 238 1
+ 375 5
= 376 127
imp 377 89
all 378
imp 379 89
imp 380 89
imp 242 381
imp 382 89
imp 383 251
all 384
all 385
all 386
all 387
imp 251 89
all 389
imp 390 89
all 391
all 392
all 393
imp 302 197
all 395
* 5 5
* 5 397
s 398
= 58 399
imp 400 89
all 401
imp 402 89
imp 302 403
all 404
* 112 17
* 406 59
* 148 70
= 407 408
all 409
all 410
all 411
all 412
= 289 127
imp 414 89
all 415
imp 416 89
= 8 127
imp 418 89
all 419
imp 420 89
= 59 252
imp 422 89
all 423
imp 424 89
imp 421 425
imp 302 426
all 427
= 25 112
imp 429 89
all 430
imp 431 89
= 7 17
imp 433 89
all 434
imp 435 89
* 168 252
s 437
* 438 5
* 356 252
s 440
* 441 1
s 442
= 439 443
imp 444 89
all 445
imp 446 89
imp 447 89
all 448
imp 449 89
imp 436 450
imp 432 451
imp 428 452
imp 417 453
all 454
all 455
all 456
all 457
s 70
* 5 459
+ 460 1
* 17 461
s 462
s 69
* 464 459
= 463 465
all 466
all 467
all 468
= 59 112
imp 470 89
all 471
imp 472 89
imp 204 473
imp 302 474
all 475
= 7 112
imp 477 89
all 478
imp 479 89
* 6 127
s 481
* 482 1
* 356 127
s 484
* 485 17
s 486
= 483 487
imp 488 89
all 489
imp 490 89
imp 480 491
all 492
imp 493 89
all 494
imp 495 89
imp 476 496
imp 298 497
all 498
all 499
s 361
+ 406 5
* 501 502
+ 17 503
* 1 502
+ 505 17
* 506 356
+ 507 5
= 504 508
all 509
all 510
all 511
all 512
= 169 485
imp 514 89
all 515
imp 516 89
* 1 485
+ 518 17
= 252 519
imp 520 89
all 521
imp 522 89
imp 523 89
imp 517 524
imp 525 89
* 485 1
= 527 5
imp 528 89
all 529
imp 530 89
+ 252 5
= 532 519
imp 533 89
all 534
imp 535 89
imp 536 89
imp 517 537
imp 538 89
imp 531 539
imp 526 540
all 541
all 542
all 543
all 544
all 545
= 289 112
imp 547 89
all 548
imp 549 89
= 59 127
imp 551 89
all 552
imp 553 89
imp 337 554
imp 302 555
all 556
= 5 519
imp 558 89
all 559
imp 560 89
imp 561 89
imp 517 562
imp 563 89
= 169 252
imp 565 89
all 566
imp 567 89
v n6
* 168 569
s 570
= 7 571
imp 572 89
all 573
imp 574 89
v n7
* 1 571
+ 577 5
= 576 578
imp 579 89
all 580
imp 581 89
imp 582 89
imp 575 583
imp 584 89
= 112 578
imp 586 89
all 587
imp 588 89
imp 589 89
imp 575 590
imp 591 89
imp 585 592
imp 568 593
all 594
all 595
imp 596 89
imp 564 597
imp 598 89
imp 599 89
all 600
imp 601 89
imp 337 602
imp 557 603
imp 550 604
all 605
all 606
all 607
all 608
imp 251 421
all 610
all 611
all 612
all 613
imp 200 436
all 615
all 616
s 127
+ 618 1
s 252
= 619 620
imp 621 89
all 622
imp 623 89
* 618 5
+ 625 112
= 626 252
* 618 1
+ 628 17
= 629 252
imp 630 204
imp 627 631
imp 624 632
all 633
all 634
all 635
all 636
all 637
all 638
= 169 356
imp 640 89
all 641
imp 642 89
+ 361 17
= 644 127
imp 645 89
all 646
imp 647 89
imp 648 89
imp 643 649
imp 650 89
= 362 127
imp 652 89
all 653
imp 654 89
imp 655 89
imp 360 656
imp 657 89
imp 658 104
imp 651 659
all 660
all 661
all 662
all 663
imp 251 383
all 665
all 666
all 667
all 668
= 7 485
imp 670 89
all 671
imp 672 89
+ 518 5
= 252 674
imp 675 89
all 676
imp 677 89
imp 678 89
imp 673 679
imp 680 89
imp 681 104
imp 526 682
all 683
all 684
all 685
all 686
all 687
= 128 5
imp 689 89
all 690
imp 691 89
* 168 127
s 693
= 7 694
imp 695 89
all 696
imp 697 89
* 1 694
+ 699 5
= 112 700
imp 701 89
all 702
imp 703 89
imp 704 89
imp 698 705
imp 706 89
imp 585 707
imp 568 708
all 709
all 710
imp 711 89
all 712
imp 713 89
imp 692 714
imp 344 715
imp 302 716
all 717
all 718
all 719
all 720
+ 356 1
s 625
= 722 723
imp 724 89
all 725
imp 726 89
* 1 723
+ 728 112
= 17 729
imp 730 89
all 731
imp 732 89
imp 733 89
imp 727 734
imp 735 89
= 169 569
imp 737 89
all 738
imp 739 89
* 168 576
s 741
= 7 742
imp 743 89
all 744
imp 745 89
v n8
* 1 742
+ 748 5
= 747 749
imp 750 89
all 751
imp 752 89
imp 753 89
imp 746 754
imp 755 89
imp 756 251
imp 740 757
all 758
all 759
imp 760 89
imp 736 761
imp 762 89
imp 763 89
all 764
imp 765 89
imp 766 89
all 767
imp 768 89
all 769
all 770
all 771
all 772
* 168 747
s 774
= 7 775
imp 776 89
all 777
imp 778 89
v n9
* 1 775
+ 781 5
= 780 782
imp 783 89
all 784
imp 785 89
imp 786 89
imp 779 787
imp 788 89
imp 789 585
imp 568 790
all 791
all 792
= 169 112
imp 794 89
all 795
imp 796 89
= 252 700
imp 798 89
all 799
imp 800 89
imp 801 89
imp 698 802
imp 803 89
imp 804 585
imp 797 805
imp 793 806
all 807
all 808
all 809
all 810
all 811
all 812
all 813
* 5 576
s 815
+ 816 1
= 817 258
imp 818 89
all 819
imp 820 89
+ 263 815
= 127 822
imp 823 89
all 824
imp 825 89
imp 826 89
imp 821 827
imp 828 89
imp 251 829
imp 740 830
all 831
all 832
imp 736 89
imp 833 834
imp 835 89
imp 836 89
imp 232 837
imp 838 89
imp 839 89
all 840
imp 841 89
imp 842 89
all 843
imp 844 89
s 569
= 169 846
imp 847 89
all 848
imp 849 89
imp 850 830
all 851
all 852
* 112 252
s 854
+ 855 1
s 618
* 857 5
s 858
= 856 859
imp 860 89
all 861
imp 862 89
* 1 859
+ 864 854
= 17 865
imp 866 89
all 867
imp 868 89
imp 869 89
imp 863 870
imp 871 89
imp 872 89
imp 853 873
imp 874 89
imp 875 89
imp 232 876
imp 877 89
imp 878 89
all 879
imp 880 89
imp 881 89
all 882
imp 883 89
imp 845 884
all 885
all 886
all 887
imp 845 89
all 889
imp 890 89
all 891
all 892
* 5 569
s 894
+ 895 1
= 896 258
imp 897 89
all 898
imp 899 89
+ 263 894
= 127 901
imp 902 89
all 903
imp 904 89
imp 905 89
imp 900 906
imp 907 89
imp 251 908
imp 236 909
all 910
all 911
= 722 219
imp 913 89
all 914
imp 915 89
+ 224 112
= 17 917
imp 918 89
all 919
imp 920 89
imp 921 89
imp 916 922
imp 923 89
imp 924 89
imp 912 925
imp 926 89
imp 927 89
imp 232 928
imp 929 89
imp 930 89
all 931
imp 932 89
imp 933 89
all 934
imp 935 89
= 1 51
imp 936 937
all 938
all 939
= 619 112
imp 941 89
all 942
imp 943 89
s 146
+ 945 1
= 946 148
imp 947 89
all 948
imp 949 89
imp 108 950
imp 298 951
imp 944 952
all 953
all 954
all 955
all 956
= 722 859
imp 958 89
all 959
imp 960 89
+ 864 112
= 17 962
imp 963 89
all 964
imp 965 89
imp 966 89
imp 961 967
imp 968 89
imp 969 89
imp 853 970
imp 971 89
imp 972 89
imp 232 973
imp 974 89
imp 975 89
all 976
imp 977 89
imp 978 89
all 979
imp 980 89
= 169 576
imp 982 89
all 983
imp 984 89
* 5 747
s 986
+ 987 1
= 988 258
imp 989 89
all 990
imp 991 89
+ 263 986
= 127 993
imp 994 89
all 995
imp 996 89
imp 997 89
imp 992 998
imp 999 89
imp 251 1000
imp 985 1001
all 1002
all 1003
* 620 5
s 1005
= 722 1006
imp 1007 89
all 1008
imp 1009 89
* 1 1006
+ 1011 112
= 17 1012
imp 1013 89
all 1014
imp 1015 89
imp 1016 89
imp 1010 1017
imp 1018 89
imp 1019 89
imp 1004 1020
imp 1021 89
imp 1022 89
imp 232 1023
imp 1024 89
imp 1025 89
all 1026
imp 1027 89
imp 1028 89
all 1029
imp 1030 89
* 1 112
= 5 1032
imp 1033 89
imp 1031 1034
imp 1035 89
imp 1036 89
all 1037
imp 1038 89
imp 981 1039
all 1040
all 1041
all 1042
imp 845 302
all 1044
all 1045
imp 302 1046
all 1047
= 70 5
imp 1049 89
all 1050
imp 1051 89
imp 192 108
imp 1052 1053
all 1054
all 1055
= 619 1006
imp 1057 89
all 1058
imp 1059 89
+ 1011 127
= 17 1061
imp 1062 89
all 1063
imp 1064 89
imp 1065 89
imp 1060 1066
imp 1067 89
imp 1068 89
imp 1004 1069
imp 1070 89
imp 1071 89
imp 232 1072
imp 1073 89
imp 1074 89
all 1075
imp 1076 89
imp 1077 89
all 1078
imp 1079 89
imp 1031 104
imp 1080 1081
all 1082
all 1083
all 1084
all 1085
* 5 780
s 1087
+ 1088 1
= 1089 258
imp 1090 89
all 1091
imp 1092 89
+ 263 1087
= 127 1094
imp 1095 89
all 1096
imp 1097 89
imp 1098 89
imp 1093 1099
imp 1100 89
imp 251 1101
imp 740 1102
all 1103
all 1104
imp 1105 834
imp 1106 89
imp 1107 89
imp 232 1108
imp 1109 89
imp 1110 89
all 1111
imp 1112 89
imp 1113 89
all 1114
imp 1115 89
+ 747 569
= 169 1117
imp 1118 89
all 1119
imp 1120 89
imp 1121 1102
all 1122
all 1123
* 252 112
s 1125
+ 1126 1
+ 569 127
s 1128
* 1129 5
s 1130
= 1127 1131
imp 1132 89
all 1133
imp 1134 89
* 1 1131
+ 1136 1125
= 17 1137
imp 1138 89
all 1139
imp 1140 89
imp 1141 89
imp 1135 1142
imp 1143 89
imp 1144 89
imp 1124 1145
imp 1146 89
imp 1147 89
imp 232 1148
imp 1149 89
imp 1150 89
all 1151
imp 1152 89
imp 1153 89
all 1154
imp 1155 89
imp 1116 1156
all 1157
all 1158
imp 845 1159
all 1160
all 1161
all 1162
= 169 747
imp 1164 89
all 1165
imp 1166 89
imp 1167 1102
all 1168
all 1169
* 846 5
s 1171
= 619 1172
imp 1173 89
all 1174
imp 1175 89
* 1 1172
+ 1177 127
= 17 1178
imp 1179 89
all 1180
imp 1181 89
imp 1182 89
imp 1176 1183
imp 1184 89
imp 1185 89
imp 1170 1186
imp 1187 89
imp 1188 89
imp 232 1189
imp 1190 89
imp 1191 89
all 1192
imp 1193 89
imp 1194 89
all 1195
imp 1196 89
imp 985 1102
all 1198
all 1199
imp 1200 1020
imp 1201 89
imp 1202 89
imp 232 1203
imp 1204 89
imp 1205 89
all 1206
imp 1207 89
imp 1208 89
all 1209
imp 1210 89
imp 1211 1052
imp 1197 1212
imp 132 1213
all 1214
all 1215
all 1216
all 1217
all 1218
= 289 252
imp 1220 89
all 1221
imp 1222 89
imp 1211 108
imp 1197 1224
imp 132 1225
imp 1223 1226
all 1227
all 1228
all 1229
all 1230
all 1231
= 217 252
imp 1233 89
all 1234
imp 1235 89
imp 1211 186
imp 1197 1237
imp 944 1238
imp 1236 1239
all 1240
all 1241
all 1242
all 1243
all 1244
= 217 5
imp 1246 89
all 1247
imp 1248 89
imp 845 186
all 1250
all 1251
imp 1249 1252
all 1253
+ 252 1
= 1255 51
imp 1256 89
all 1257
imp 1258 89
= 17 0
imp 1259 1260
= 112 0
imp 1262 1260
v n10
* 5 1264
s 1265
+ 1266 1
= 1267 258
imp 1268 89
all 1269
imp 1270 89
+ 263 1265
= 127 1272
imp 1273 89
all 1274
imp 1275 89
imp 1276 89
imp 1271 1277
imp 1278 89
imp 251 1279
imp 1167 1280
all 1281
all 1282
= 722 1172
imp 1284 89
all 1285
imp 1286 89
+ 1177 112
= 17 1288
imp 1289 89
all 1290
imp 1291 89
imp 1292 89
imp 1287 1293
imp 1294 89
imp 1295 89
imp 1283 1296
imp 1297 89
imp 1298 89
imp 232 1299
imp 1300 89
imp 1301 89
all 1302
imp 1303 89
imp 1304 89
all 1305
imp 1306 89
* 1 17
= 1308 127
imp 1309 89
imp 1307 1310
imp 1311 89
imp 1312 89
all 1313
imp 1314 89
imp 1262 89
* 252 1
= 1317 17
imp 1318 89
all 1319
imp 1320 89
imp 1321 89
imp 1316 1322
imp 1236 1323
imp 1324 89
imp 1315 1325
imp 1326 89
imp 1327 89
imp 1263 1328
imp 1329 89
imp 1330 89
imp 1261 1331
imp 1332 89
= 64 112
imp 1211 1334
imp 1333 1335
all 1336
all 1337
all 1338
all 1339
all 1340
= 128 51
imp 1342 89
all 1343
imp 1344 89
= 5 0
imp 1345 1346
imp 1260 1346
imp 1334 89
imp 1211 1349
imp 1350 89
imp 1351 89
all 1352
imp 1353 89
= 217 127
imp 1355 89
all 1356
imp 1357 89
imp 1260 89
* 127 1
= 1360 5
imp 1361 89
all 1362
imp 1363 89
imp 1364 89
imp 1359 1365
imp 1358 1366
imp 1367 89
imp 1354 1368
imp 1369 89
imp 1370 89
imp 1348 1371
imp 1372 89
imp 1373 89
imp 1347 1374
imp 1375 89
imp 1376 1347
all 1377
all 1378
all 1379
all 1380
imp 1376 89
all 1382
imp 1383 89
imp 1384 436
all 1385
imp 192 1386
all 1387
all 1388
= 217 17
imp 1390 89
all 1391
imp 1392 89
imp 937 89
= 1 17
imp 1394 1395
imp 473 1396
all 1397
imp 1398 89
imp 1393 1399
imp 1400 89
imp 1401 89
hyp
= 7 127
imp 1404 89
all 1405
imp 1406 89
= 1 5
= 113 51
imp 1409 89
all 1410
imp 1411 89
imp 1412 1346
imp 1262 1346
= 64 127
imp 1415 89
imp 1031 1416
imp 1417 89
imp 1418 89
all 1419
imp 1420 89
= 217 112
imp 1422 89
all 1423
imp 1424 89
= 311 5
imp 1426 89
all 1427
imp 1428 89
imp 1429 89
imp 1316 1430
imp 1425 1431
imp 1432 89
imp 1421 1433
imp 1434 89
imp 1435 89
imp 1414 1436
imp 1437 89
imp 1438 89
imp 1413 1439
imp 1440 89
imp 1441 89
all 1442
imp 1443 89
imp 1401 1444
imp 1402 191
imp 1446 89
imp 1445 1447
mp 1446 1403 1403
intro 1449
intro 1450
mp 1448 1403 1451
intro 1452
dne 1453
mp 1402 1454 1403
refl 1
law 1456
subst 1408 1 0 1455 1457
= 0 17
imp 1459 89
= 2 112
imp 1461 89
all 1462
imp 1463 89
= 0 1
imp 1465 89
imp 1466 302
imp 97 1467
spec 210 0 1403
spec 1468 17 1469
spec 97 17 1403
mp 1464 1470 1471
refl 0
law 1473
subst 191 0 17 1403 1474
mp 1260 1403 1475
intro 1476
mp 1460 1472 1477
subst 1407 0 1 1458 1478
mp 480 1403 1479
intro 1480
= 127 0
imp 1482 1346
= 64 252
imp 1484 89
imp 1211 1485
imp 1486 89
imp 1487 89
all 1488
imp 1489 89
imp 1482 89
imp 1491 1365
imp 1358 1492
imp 1493 89
imp 1490 1494
imp 1495 89
imp 1496 89
imp 1483 1497
imp 1498 89
imp 1499 89
imp 1347 1500
imp 1501 89
imp 1502 89
all 1503
imp 1504 89
imp 1505 1407
imp 1259 1346
imp 985 1280
all 1508
all 1509
imp 1510 1020
imp 1511 89
imp 1512 89
imp 232 1513
imp 1514 89
imp 1515 89
all 1516
imp 1517 89
imp 1518 89
all 1519
imp 1520 89
imp 1521 1349
imp 1522 89
imp 1523 89
all 1524
imp 1525 89
= 1317 5
imp 1527 89
all 1528
imp 1529 89
imp 1530 89
imp 1359 1531
imp 1236 1532
imp 1533 89
imp 1526 1534
imp 1535 89
imp 1536 89
imp 1348 1537
imp 1538 89
imp 1539 89
imp 1507 1540
imp 1541 89
imp 1542 89
all 1543
imp 1544 89
imp 1545 436
all 1546
imp 192 1547
spec 1388 5 1403
spec 1548 17 1549
mp 1359 1550 1403
spec 1506 1 1551
mp 1445 1403 1403
intro 1553
intro 1554
mp 1448 1403 1555
intro 1556
dne 1557
mp 1401 1558 1403
mp 1444 1552 1559
mp 480 1403 1560
intro 1561
mp 1402 1481 1562
intro 1563
dne 1564
intro 1565
gen 1566
intro 1567
gen 1568
gen 1569
intro 1570
imp 1345 89
imp 1211 89
all 1573
imp 740 1280
all 1575
all 1576
imp 1577 834
imp 1578 89
imp 1579 89
imp 232 1580
imp 1581 89
imp 1582 89
all 1583
imp 1584 89
imp 1585 89
all 1586
imp 1587 89
imp 1588 89
all 1589
imp 1590 89
spec 892 112 1403
spec 1591 5 1592
= 722 127
imp 1594 89
all 1595
imp 1596 89
= 722 5
imp 1598 89
all 1599
imp 1600 89
= 619 17
imp 1602 89
all 1603
imp 1604 89
= 619 5
imp 1606 89
all 1607
imp 1608 89
imp 108 1609
imp 1605 1610
+ 620 1
= 1612 17
imp 1613 89
all 1614
imp 1615 89
= 1612 5
imp 1617 89
all 1618
imp 1619 89
imp 108 1620
imp 1616 1621
all 1622
spec 125 168 1403
spec 1623 1 1624
spec 1611 112 1625
imp 1307 1609
v n11
* 5 1628
s 1629
+ 1630 1
= 1631 258
imp 1632 89
all 1633
imp 1634 89
+ 263 1629
= 127 1636
imp 1637 89
all 1638
imp 1639 89
imp 1640 89
imp 1635 1641
imp 1642 89
imp 251 1643
imp 740 1644
all 1645
all 1646
imp 1647 834
imp 1648 89
imp 1649 89
imp 232 1650
imp 1651 89
imp 1652 89
all 1653
imp 1654 89
imp 1655 89
all 1656
imp 1657 89
imp 1658 186
all 1659
spec 1253 127 1403
imp 1259 89
+ 569 1
= 1663 5
imp 1664 89
all 1665
imp 1666 89
imp 1667 89
= 7 569
imp 1669 89
all 1670
imp 1671 89
imp 1668 1672
spec 616 127 1403
spec 1673 51 1674
mp 1662 1675 1403
mp 1236 1661 1676
spec 1660 17 1677
spec 1627 1 1678
mp 1211 1679 1403
mp 1601 1626 1680
spec 1055 1 1403
spec 1054 112 1682
spec 552 5 1403
= 1663 51
imp 1685 89
all 1686
imp 1687 89
imp 1688 1262
imp 1482 1262
= 169 780
imp 1691 89
all 1692
imp 1693 89
imp 1694 1644
all 1695
all 1696
s 576
* 1698 5
s 1699
= 722 1700
imp 1701 89
all 1702
imp 1703 89
* 1 1700
+ 1705 112
= 17 1706
imp 1707 89
all 1708
imp 1709 89
imp 1710 89
imp 1704 1711
imp 1712 89
imp 1713 89
imp 1697 1714
imp 1715 89
imp 1716 89
imp 232 1717
imp 1718 89
imp 1719 89
all 1720
imp 1721 89
imp 1722 89
all 1723
imp 1724 89
= 1032 252
imp 1726 89
imp 1725 1727
imp 1728 89
imp 1729 89
all 1730
imp 1731 89
= 217 569
imp 1733 89
all 1734
imp 1735 89
* 569 1
= 1737 112
imp 1738 89
all 1739
imp 1740 89
imp 1741 89
imp 1491 1742
imp 1736 1743
imp 1744 89
imp 1732 1745
imp 1746 89
imp 1747 89
imp 1690 1748
imp 1749 89
imp 1750 89
imp 1689 1751
imp 1752 89
imp 1307 1309
imp 1753 1754
+ 576 1
= 1756 51
imp 1757 89
all 1758
imp 1759 89
imp 1760 1482
= 252 0
imp 1762 1482
= 169 1264
imp 1764 89
all 1765
imp 1766 89
v n12
* 5 1768
s 1769
+ 1770 1
= 1771 258
imp 1772 89
all 1773
imp 1774 89
+ 263 1769
= 127 1776
imp 1777 89
all 1778
imp 1779 89
imp 1780 89
imp 1775 1781
imp 1782 89
imp 251 1783
imp 1767 1784
all 1785
all 1786
s 747
* 1788 5
s 1789
= 722 1790
imp 1791 89
all 1792
imp 1793 89
* 1 1790
+ 1795 112
= 17 1796
imp 1797 89
all 1798
imp 1799 89
imp 1800 89
imp 1794 1801
imp 1802 89
imp 1803 89
imp 1787 1804
imp 1805 89
imp 1806 89
imp 232 1807
imp 1808 89
imp 1809 89
all 1810
imp 1811 89
imp 1812 89
all 1813
imp 1814 89
= 1308 569
imp 1816 89
imp 1815 1817
imp 1818 89
imp 1819 89
all 1820
imp 1821 89
= 217 576
imp 1823 89
all 1824
imp 1825 89
imp 1762 89
* 576 1
= 1828 17
imp 1829 89
all 1830
imp 1831 89
imp 1832 89
imp 1827 1833
imp 1826 1834
imp 1835 89
imp 1822 1836
imp 1837 89
imp 1838 89
imp 1763 1839
imp 1840 89
imp 1841 89
imp 1761 1842
imp 1843 89
imp 1725 1484
imp 1844 1845
all 1846
+ 747 1
= 1848 51
imp 1849 89
all 1850
imp 1851 89
imp 1852 1260
= 569 0
imp 1854 1260
v n13
* 5 1856
s 1857
+ 1858 1
= 1859 258
imp 1860 89
all 1861
imp 1862 89
+ 263 1857
= 127 1864
imp 1865 89
all 1866
imp 1867 89
imp 1868 89
imp 1863 1869
imp 1870 89
imp 251 1871
imp 1167 1872
all 1873
all 1874
imp 1875 1296
imp 1876 89
imp 1877 89
imp 232 1878
imp 1879 89
imp 1880 89
all 1881
imp 1882 89
imp 1883 89
all 1884
imp 1885 89
= 1308 576
imp 1887 89
imp 1886 1888
imp 1889 89
imp 1890 89
all 1891
imp 1892 89
= 217 747
imp 1894 89
all 1895
imp 1896 89
imp 1854 89
* 747 1
= 1899 17
imp 1900 89
all 1901
imp 1902 89
imp 1903 89
imp 1898 1904
imp 1897 1905
imp 1906 89
imp 1893 1907
imp 1908 89
imp 1909 89
imp 1855 1910
imp 1911 89
imp 1912 89
imp 1853 1913
imp 1914 89
imp 985 1784
all 1916
all 1917
imp 1918 1020
imp 1919 89
imp 1920 89
imp 232 1921
imp 1922 89
imp 1923 89
all 1924
imp 1925 89
imp 1926 89
all 1927
imp 1928 89
= 64 569
imp 1929 1930
imp 1915 1931
all 1932
all 1933
+ 780 1
= 1935 51
imp 1936 89
all 1937
imp 1938 89
imp 1939 1260
v n14
* 5 1941
s 1942
+ 1943 1
= 1944 258
imp 1945 89
all 1946
imp 1947 89
+ 263 1942
= 127 1949
imp 1950 89
all 1951
imp 1952 89
imp 1953 89
imp 1948 1954
imp 1955 89
imp 251 1956
imp 1167 1957
all 1958
all 1959
imp 1960 1296
imp 1961 89
imp 1962 89
imp 232 1963
imp 1964 89
imp 1965 89
all 1966
imp 1967 89
imp 1968 89
all 1969
imp 1970 89
imp 1971 1310
imp 1972 89
imp 1973 89
all 1974
imp 1975 89
= 217 780
imp 1977 89
all 1978
imp 1979 89
* 780 1
= 1981 17
imp 1982 89
all 1983
imp 1984 89
imp 1985 89
imp 1316 1986
imp 1980 1987
imp 1988 89
imp 1976 1989
imp 1990 89
imp 1991 89
imp 1263 1992
imp 1993 89
imp 1994 89
imp 1940 1995
imp 1996 89
imp 985 1872
all 1998
all 1999
imp 2000 1020
imp 2001 89
imp 2002 89
imp 232 2003
imp 2004 89
imp 2005 89
all 2006
imp 2007 89
imp 2008 89
all 2009
imp 2010 89
imp 2011 1334
imp 1997 2012
all 2013
all 2014
all 2015
spec 1340 127 1403
spec 2016 112 2017
spec 1934 17 2018
spec 1847 5 2019
spec 1755 1 2020
mp 1333 2021 1403
mp 1211 2022 1403
mp 1334 1684 2023
intro 2024
mp 554 1683 2025
mp 1316 2026 1403
mp 421 1681 2027
mp 1597 1403 2028
intro 2029
gen 2030
mp 1574 1593 2031
intro 2032
dne 2033
mp 797 1403 2034
intro 2035
imp 1307 1416
imp 2037 89
imp 2038 89
all 2039
imp 2040 89
imp 1316 1531
imp 1236 2042
imp 2043 89
imp 2041 2044
imp 2045 89
imp 2046 89
imp 1263 2047
imp 2048 89
imp 2049 89
imp 1261 2050
imp 2051 89
imp 2052 1261
imp 1688 1346
imp 985 1644
all 2055
all 2056
imp 2057 1020
imp 2058 89
imp 2059 89
imp 232 2060
imp 2061 89
imp 2062 89
all 2063
imp 2064 89
imp 2065 89
all 2066
imp 2067 89
imp 2068 1485
imp 2069 89
imp 2070 89
all 2071
imp 2072 89
= 1737 5
imp 2074 89
all 2075
imp 2076 89
imp 2077 89
imp 1491 2078
imp 1736 2079
imp 2080 89
imp 2073 2081
imp 2082 89
imp 2083 89
imp 1483 2084
imp 2085 89
imp 2086 89
imp 2054 2087
imp 2088 89
imp 2089 2054
all 2090
imp 1760 1346
imp 1929 1349
imp 2093 89
imp 2094 89
all 2095
imp 2096 89
= 1828 5
imp 2098 89
all 2099
imp 2100 89
imp 2101 89
imp 1359 2102
imp 1826 2103
imp 2104 89
imp 2097 2105
imp 2106 89
imp 2107 89
imp 1348 2108
imp 2109 89
imp 2110 89
imp 2092 2111
imp 2112 89
imp 2113 2092
all 2114
all 2115
spec 1380 112 1403
spec 2116 17 2117
spec 2091 5 2118
spec 2053 1 2119
mp 1376 2120 1403
mp 1345 2121 1403
refl 5
law 2123
subst 1395 5 0 2122 2124
subst 1407 0 5 2125 1478
mp 797 1403 2126
intro 2127
mp 1572 2036 2128
intro 2129
dne 2130
mp 797 1403 2131
intro 2132
gen 2133
mp 1383 1403 2134
intro 2135
dne 2136
intro 2137
gen 2138
intro 2139
gen 2140
gen 2141
mp 1389 1571 2142
intro 2143
mp 1345 1403 1403
intro 2145
mp 1367 1403 1403
intro 2147
intro 2148
mp 1369 1403 2149
intro 2150
dne 2151
mp 1367 2146 2152
intro 2153
mp 1354 1403 1403
intro 2155
intro 2156
mp 1369 1403 2157
intro 2158
dne 2159
mp 1354 2154 2160
intro 2161
mp 1370 1403 1403
intro 2163
intro 2164
mp 1372 1403 2165
intro 2166
dne 2167
mp 1370 2162 2168
intro 2169
mp 1348 1403 1403
intro 2171
intro 2172
mp 1372 1403 2173
intro 2174
dne 2175
mp 1348 2170 2176
intro 2177
mp 1373 1403 1403
intro 2179
intro 2180
mp 1375 1403 2181
intro 2182
dne 2183
mp 1373 2178 2184
intro 2185
mp 1347 1403 1403
intro 2187
intro 2188
mp 1375 1403 2189
intro 2190
dne 2191
mp 1347 2186 2192
intro 2193
mp 1376 2194 1403
intro 2195
intro 2196
gen 2197
gen 2198
gen 2199
gen 2200
mp 1381 2144 2201
intro 2202
* 5 17
= 2204 127
imp 1283 1186
imp 2206 89
imp 2207 89
imp 232 2208
imp 2209 89
imp 2210 89
all 2211
imp 2212 89
imp 2213 89
all 2214
imp 2215 89
= 619 1700
imp 2217 89
all 2218
imp 2219 89
+ 1705 127
= 17 2221
imp 2222 89
all 2223
imp 2224 89
imp 2225 89
imp 2220 2226
imp 2227 89
imp 2228 89
imp 1697 2229
imp 2230 89
imp 2231 89
imp 232 2232
imp 2233 89
imp 2234 89
all 2235
imp 2236 89
imp 2237 89
all 2238
imp 2239 89
imp 1725 104
imp 2240 2241
= 619 1790
imp 2243 89
all 2244
imp 2245 89
+ 1795 127
= 17 2247
imp 2248 89
all 2249
imp 2250 89
imp 2251 89
imp 2246 2252
imp 2253 89
imp 2254 89
imp 1787 2255
imp 2256 89
imp 2257 89
imp 232 2258
imp 2259 89
imp 2260 89
all 2261
imp 2262 89
imp 2263 89
all 2264
imp 2265 89
imp 1815 104
imp 2266 2267
all 2268
imp 2000 1069
imp 2270 89
imp 2271 89
imp 232 2272
imp 2273 89
imp 2274 89
all 2275
imp 2276 89
imp 2277 89
all 2278
imp 2279 89
imp 2011 104
imp 2280 2281
all 2282
all 2283
spec 1085 252 1403
spec 2284 112 2285
spec 2269 1 2286
spec 2242 5 2287
mp 1307 2288 1403
mp 2216 2289 1403
subst 1726 1 5 2290 1403
intro 2291
mp 1309 1403 1403
intro 2293
intro 2294
mp 1311 1403 2295
intro 2296
dne 2297
mp 1309 2292 2298
intro 2299
mp 1307 1403 1403
intro 2301
intro 2302
mp 1311 1403 2303
intro 2304
dne 2305
mp 1307 2300 2306
intro 2307
mp 1312 2308 1403
mp 2205 1403 2309
intro 2310
gen 2311
mp 1314 1403 2312
intro 2313
dne 2314
intro 2315
mp 1324 1403 1403
intro 2317
intro 2318
mp 1326 1403 2319
intro 2320
dne 2321
mp 1324 2316 2322
intro 2323
mp 1315 1403 1403
intro 2325
intro 2326
mp 1326 1403 2327
intro 2328
dne 2329
mp 1315 2324 2330
intro 2331
mp 1327 1403 1403
intro 2333
intro 2334
mp 1329 1403 2335
intro 2336
dne 2337
mp 1327 2332 2338
intro 2339
mp 1263 1403 1403
intro 2341
intro 2342
mp 1329 1403 2343
intro 2344
dne 2345
mp 1263 2340 2346
intro 2347
mp 1330 1403 1403
intro 2349
intro 2350
mp 1332 1403 2351
intro 2352
dne 2353
mp 1330 2348 2354
intro 2355
mp 1261 1403 1403
intro 2357
intro 2358
mp 1332 1403 2359
intro 2360
dne 2361
mp 1261 2356 2362
intro 2363
mp 1333 2364 1403
intro 2365
intro 2366
gen 2367
gen 2368
gen 2369
gen 2370
gen 2371
mp 1341 2203 2372
intro 2373
+ 256 1
= 2375 5
imp 2376 89
all 2377
imp 2378 89
imp 981 2379
all 2380
imp 1251 2381
all 2382
imp 936 302
all 2384
ind 1251
imp 236 830
all 2387
all 2388
imp 2389 925
imp 2390 89
imp 2391 89
imp 232 2392
imp 2393 89
imp 2394 89
all 2395
imp 2396 89
imp 2397 89
all 2398
imp 2399 89
imp 2400 937
spec 939 5 1403
spec 2401 1 2402
mp 936 2403 1403
subst 1408 1 51 2404 1457
spec 92 51 1403
subst 302 51 1 2405 2406
intro 2407
gen 2408
mp 2385 2386 2409
imp 1031 89
all 2411
imp 1116 89
all 2413
imp 2414 89
spec 892 17 1403
spec 2415 5 2416
s 356
+ 2418 1
= 2419 17
imp 2420 89
all 2421
imp 2422 89
= 2419 6
imp 2424 89
all 2425
imp 2426 89
+ 857 1
= 2428 168
imp 2429 89
all 2430
imp 2431 89
= 2428 5
imp 2433 89
all 2434
imp 2435 89
imp 186 2436
imp 2432 2437
s 620
+ 2439 1
= 2440 17
imp 2441 89
all 2442
imp 2443 89
= 2440 5
imp 2445 89
all 2446
imp 2447 89
imp 108 2448
imp 2444 2449
all 2450
spec 125 256 1403
spec 2451 193 2452
spec 2438 5 2453
= 2428 6
imp 2455 89
all 2456
imp 2457 89
imp 1609 2458
spec 175 168 1403
spec 2459 1 2460
imp 1170 1296
imp 2462 89
imp 2463 89
imp 232 2464
imp 2465 89
imp 2466 89
all 2467
imp 2468 89
imp 2469 89
all 2470
imp 2471 89
imp 2472 1609
spec 2473 1 1403
mp 1031 2474 1403
mp 1601 2461 2475
mp 2427 2454 2476
= 169 1698
imp 2478 89
all 2479
imp 2480 89
imp 2481 1001
all 2482
all 2483
* 2439 5
s 2485
= 619 2486
imp 2487 89
all 2488
imp 2489 89
* 1 2486
+ 2491 127
= 17 2492
imp 2493 89
all 2494
imp 2495 89
imp 2496 89
imp 2490 2497
imp 2498 89
imp 2499 89
imp 2484 2500
imp 2501 89
imp 2502 89
imp 232 2503
imp 2504 89
imp 2505 89
all 2506
imp 2507 89
imp 2508 89
all 2509
imp 2510 89
= 722 356
imp 2512 89
all 2513
imp 2514 89
= 619 618
imp 2516 89
all 2517
imp 2518 89
= 169 1788
imp 2520 89
all 2521
imp 2522 89
imp 2523 1102
all 2524
all 2525
s 846
* 2527 5
s 2528
= 722 2529
imp 2530 89
all 2531
imp 2532 89
* 1 2529
+ 2534 112
= 17 2535
imp 2536 89
all 2537
imp 2538 89
imp 2539 89
imp 2533 2540
imp 2541 89
imp 2542 89
imp 2526 2543
imp 2544 89
imp 2545 89
imp 232 2546
imp 2547 89
imp 2548 89
all 2549
imp 2550 89
imp 2551 89
all 2552
imp 2553 89
imp 2554 186
imp 1197 2555
imp 2519 2556
imp 1236 2557
= 1612 620
imp 2559 89
all 2560
imp 2561 89
imp 1694 1280
all 2563
all 2564
imp 2565 2229
imp 2566 89
imp 2567 89
imp 232 2568
imp 2569 89
imp 2570 89
all 2571
imp 2572 89
imp 2573 89
all 2574
imp 2575 89
s 780
= 169 2577
imp 2578 89
all 2579
imp 2580 89
imp 2581 1280
all 2582
all 2583
s 1698
* 2585 5
s 2586
= 722 2587
imp 2588 89
all 2589
imp 2590 89
* 1 2587
+ 2592 112
= 17 2593
imp 2594 89
all 2595
imp 2596 89
imp 2597 89
imp 2591 2598
imp 2599 89
imp 2600 89
imp 2584 2601
imp 2602 89
imp 2603 89
imp 232 2604
imp 2605 89
imp 2606 89
all 2607
imp 2608 89
imp 2609 89
all 2610
imp 2611 89
imp 2612 186
imp 2576 2613
imp 2562 2614
imp 1736 2615
all 2616
+ 846 1
= 2618 112
imp 2619 89
all 2620
imp 2621 89
imp 1767 1644
all 2623
all 2624
imp 2625 2255
imp 2626 89
imp 2627 89
imp 232 2628
imp 2629 89
imp 2630 89
all 2631
imp 2632 89
imp 2633 89
all 2634
imp 2635 89
imp 2068 186
imp 2636 2637
imp 2622 2638
imp 1826 2639
all 2640
all 2641
imp 1167 1784
all 2643
all 2644
imp 2645 1186
imp 2646 89
imp 2647 89
imp 232 2648
imp 2649 89
imp 2650 89
all 2651
imp 2652 89
imp 2653 89
all 2654
imp 2655 89
imp 1929 186
imp 2656 2657
imp 944 2658
imp 1897 2659
all 2660
all 2661
all 2662
spec 1244 112 1403
spec 2663 17 2664
spec 2642 168 2665
spec 2617 1 2666
spec 2558 5 2667
mp 1358 2668 1403
spec 92 168 1403
mp 2515 2669 2670
mp 1031 2671 1403
mp 2511 2672 1403
mp 436 2477 2673
mp 2423 1403 2674
intro 2675
gen 2676
mp 2412 2417 2677
intro 2678
dne 2679
intro 2680
gen 2681
intro 2682
gen 2683
mp 2383 2410 2684
intro 2685
gen 2686
mp 1254 2374 2687
intro 2688
* 17 252
+ 2690 1
= 2691 5
imp 2692 89
all 2693
imp 2694 89
= 169 2690
imp 2696 89
all 2697
imp 2698 89
* 112 569
= 722 2700
imp 2701 89
all 2702
imp 2703 89
+ 2700 1
= 2705 5
imp 2706 89
all 2707
imp 2708 89
imp 2709 1601
imp 2704 2710
all 1611
* 5 127
spec 125 6 1403
spec 2712 2713 2714
spec 2711 1 2715
* 51 17
s 2717
+ 2718 1
= 2719 2690
imp 2720 89
all 2721
imp 2722 89
= 169 2718
imp 2724 89
all 2725
imp 2726 89
* 51 112
s 2728
= 722 2729
imp 2730 89
all 2731
imp 2732 89
+ 2729 1
= 2734 5
imp 2735 89
all 2736
imp 2737 89
imp 2738 1601
imp 2733 2739
spec 2712 219 2714
spec 2740 2713 2741
= 6 219
= 168 1
imp 2744 1601
spec 110 6 1403
spec 2745 219 2746
+ 51 5
= 1 2718
= 2718 1
+ 5 51
= 25 42
spec 15 5 1403
spec 2752 51 2753
+ 17 51
= 1 2755
= 2755 1
+ 5 0
s 2758
+ 17 0
s 2760
= 2761 193
add0 5
law 2763
refl 2759
law 2765
subst 2762 2758 5 2764 2766
addS 5 0
law 2768
subst 2757 2759 6 2767 2769
refl 2751
law 2771
subst 2756 2751 6 2770 2772
= 2718 193
spec 56 5 1403
refl 219
law 2776
subst 2774 218 5 2775 2777
subst 2750 6 2751 2773 2778
subst 2750 2751 2748 2754 2779
subst 2749 219 2748 2780 2777
subst 2744 2751 2748 2754 2773
subst 2744 2748 219 2781 2782
mp 2743 2747 2783
mp 2727 2742 2784
* 252 17
+ 2786 1
= 2787 2690
imp 2788 89
all 2789
imp 2790 89
= 2719 2786
imp 2792 89
all 2793
imp 2794 89
* 569 112
= 2734 2796
imp 2797 89
all 2798
imp 2799 89
+ 2796 1
= 2801 5
imp 2802 89
all 2803
imp 2804 89
imp 2805 2738
imp 2800 2806
* 51 127
s 2808
+ 2809 1
= 2810 17
imp 2811 89
all 2812
imp 2813 89
= 2810 5
imp 2815 89
all 2816
imp 2817 89
imp 108 2818
imp 2814 2819
all 2820
* 127 5
spec 125 219 1403
spec 2821 2822 2823
spec 2807 2713 2824
= 25 17
imp 2826 89
all 2827
imp 2828 89
* 569 5
= 2734 2830
imp 2831 89
all 2832
imp 2833 89
imp 121 2834
imp 550 2835
imp 1736 2836
* 576 5
= 2719 2838
imp 2839 89
all 2840
imp 2841 89
imp 108 2842
imp 298 2843
imp 1826 2844
all 2845
= 2719 148
imp 2847 89
all 2848
imp 2849 89
imp 108 2850
imp 298 2851
imp 1425 2852
all 2853
all 2854
spec 956 51 1403
spec 2855 127 2856
spec 2846 5 2857
spec 2837 5 2858
mp 1236 2859 1403
imp 2565 1714
imp 2861 89
imp 2862 89
imp 232 2863
imp 2864 89
imp 2865 89
all 2866
imp 2867 89
imp 2868 89
all 2869
imp 2870 89
imp 2871 302
imp 1658 302
all 2873
spec 1047 127 1403
= 289 216
imp 2876 89
all 2877
imp 2878 89
imp 1249 302
imp 2879 2880
imp 108 302
imp 298 2882
all 2883
spec 125 51 1403
spec 2884 216 2885
spec 2881 127 2886
spec 102 51 1403
mp 2879 2887 2888
mp 1236 2889 1403
mp 1223 2875 2890
spec 2874 112 2891
spec 2872 5 2892
mp 1197 2893 1403
mp 298 2860 2894
spec 92 5 1403
mp 2829 2895 2896
mp 2795 2825 2897
= 2822 2713
= 2786 1
imp 2900 2805
spec 110 2822 1403
spec 2901 2713 2902
* 1 252
= 1317 2904
spec 66 127 1403
spec 2905 5 2906
mp 2899 2903 2907
mp 2791 2898 2908
mp 2723 2785 2909
mp 2699 2716 2910
* 127 576
s 2912
+ 2913 1
= 2914 2529
imp 2915 89
all 2916
imp 2917 89
+ 2534 2912
= 17 2919
imp 2920 89
all 2921
imp 2922 89
imp 2923 89
imp 2918 2924
imp 2925 89
imp 2926 89
imp 2526 2927
imp 2928 89
imp 2929 89
imp 232 2930
imp 2931 89
imp 2932 89
all 2933
imp 2934 89
imp 2935 89
all 2936
imp 2937 89
= 289 569
imp 2939 89
all 2940
imp 2941 89
= 1612 127
imp 2943 89
all 2944
imp 2945 89
* 252 747
s 2947
+ 2948 1
= 2949 2587
imp 2950 89
all 2951
imp 2952 89
+ 2592 2947
= 17 2954
imp 2955 89
all 2956
imp 2957 89
imp 2958 89
imp 2953 2959
imp 2960 89
imp 2961 89
imp 2584 2962
imp 2963 89
imp 2964 89
imp 232 2965
imp 2966 89
imp 2967 89
all 2968
imp 2969 89
imp 2970 89
all 2971
imp 2972 89
imp 1307 2709
imp 2973 2974
imp 2946 2975
imp 2942 2976
= 289 576
imp 2978 89
all 2979
imp 2980 89
= 2618 252
imp 2982 89
all 2983
imp 2984 89
s 1264
= 169 2986
imp 2987 89
all 2988
imp 2989 89
imp 2990 1644
all 2991
all 2992
s 1788
* 2994 5
s 2995
= 619 2996
imp 2997 89
all 2998
imp 2999 89
* 1 2996
+ 3001 127
= 17 3002
imp 3003 89
all 3004
imp 3005 89
imp 3006 89
imp 3000 3007
imp 3008 89
imp 3009 89
imp 2993 3010
imp 3011 89
imp 3012 89
imp 232 3013
imp 3014 89
imp 3015 89
all 3016
imp 3017 89
imp 3018 89
all 3019
imp 3020 89
imp 1725 108
imp 3021 3022
imp 2985 3023
imp 2981 3024
all 3025
= 289 747
imp 3027 89
all 3028
imp 3029 89
+ 1698 1
= 3031 112
imp 3032 89
all 3033
imp 3034 89
s 1628
= 169 3036
imp 3037 89
all 3038
imp 3039 89
imp 3040 1784
all 3041
all 3042
s 2577
* 3044 5
s 3045
= 619 3046
imp 3047 89
all 3048
imp 3049 89
* 1 3046
+ 3051 127
= 17 3052
imp 3053 89
all 3054
imp 3055 89
imp 3056 89
imp 3050 3057
imp 3058 89
imp 3059 89
imp 3043 3060
imp 3061 89
imp 3062 89
imp 232 3063
imp 3064 89
imp 3065 89
all 3066
imp 3067 89
imp 3068 89
all 3069
imp 3070 89
imp 1929 108
imp 3071 3072
imp 3035 3073
imp 3030 3074
all 3075
all 3076
= 289 780
imp 3078 89
all 3079
imp 3080 89
imp 1875 1186
imp 3082 89
imp 3083 89
imp 232 3084
imp 3085 89
imp 3086 89
all 3087
imp 3088 89
imp 3089 89
all 3090
imp 3091 89
imp 2011 108
imp 3092 3093
imp 132 3094
imp 3081 3095
all 3096
all 3097
all 3098
spec 1231 127 1403
spec 3099 356 3100
spec 3077 17 3101
spec 3026 2713 3102
spec 2977 1 3103
mp 1223 3104 2890
mp 944 3105 1403
* 112 747
s 3107
+ 3108 1
= 3109 2587
imp 3110 89
all 3111
imp 3112 89
+ 2592 3107
= 17 3114
imp 3115 89
all 3116
imp 3117 89
imp 3118 89
imp 3113 3119
imp 3120 89
imp 3121 89
imp 2584 3122
imp 3123 89
imp 3124 89
imp 232 3125
imp 3126 89
imp 3127 89
all 3128
imp 3129 89
imp 3130 89
all 3131
imp 3132 89
imp 2871 3133
imp 850 1644
all 3135
all 3136
* 112 780
s 3138
+ 3139 1
= 3140 859
imp 3141 89
all 3142
imp 3143 89
+ 864 3138
= 17 3145
imp 3146 89
all 3147
imp 3148 89
imp 3149 89
imp 3144 3150
imp 3151 89
imp 3152 89
imp 3137 3153
imp 3154 89
imp 3155 89
imp 232 3156
imp 3157 89
imp 3158 89
all 3159
imp 3160 89
imp 3161 89
all 3162
imp 3163 89
imp 1658 3164
all 3165
spec 887 127 1403
spec 3166 112 3167
spec 3134 5 3168
mp 1197 3169 1403
mp 2938 3106 3170
mp 1211 3171 1403
mp 2695 2911 3172
intro 3173
intro 3174
intro 3175
intro 3176
gen 3177
gen 3178
gen 3179
gen 3180
gen 3181
mp 1245 2689 3182
intro 3183
imp 192 121
imp 1429 3185
spec 1055 5 1403
spec 3186 1 3187
= 1255 127
imp 3189 89
all 3190
imp 3191 89
= 1612 1700
imp 3193 89
all 3194
imp 3195 89
+ 1705 252
= 17 3197
imp 3198 89
all 3199
imp 3200 89
imp 3201 89
imp 3196 3202
imp 3203 89
imp 3204 89
imp 2565 3205
imp 3206 89
imp 3207 89
imp 232 3208
imp 3209 89
imp 3210 89
all 3211
imp 3212 89
imp 3213 89
all 3214
imp 3215 89
imp 1307 1429
imp 3216 3217
imp 3192 3218
= 1663 252
imp 3220 89
all 3221
imp 3222 89
imp 1725 1052
imp 2636 3224
imp 3223 3225
all 3226
= 1756 112
imp 3228 89
all 3229
imp 3230 89
= 169 1628
imp 3232 89
all 3233
imp 3234 89
imp 3235 1784
all 3236
all 3237
* 2577 5
s 3239
= 619 3240
imp 3241 89
all 3242
imp 3243 89
* 1 3240
+ 3245 127
= 17 3246
imp 3247 89
all 3248
imp 3249 89
imp 3250 89
imp 3244 3251
imp 3252 89
imp 3253 89
imp 3238 3254
imp 3255 89
imp 3256 89
imp 232 3257
imp 3258 89
imp 3259 89
all 3260
imp 3261 89
imp 3262 89
all 3263
imp 3264 89
imp 1929 1052
imp 3265 3266
imp 3231 3267
all 3268
all 3269
imp 2011 1052
imp 3092 3271
imp 132 3272
all 3273
all 3274
all 3275
spec 1218 127 1403
spec 3276 112 3277
spec 3270 17 3278
spec 3227 5 3279
spec 3219 1 3280
mp 132 3281 1403
mp 1197 3282 1403
mp 1211 3283 1403
mp 1052 3188 3284
imp 302 1466
spec 189 0 1403
spec 3286 1 3287
imp 1307 302
mp 1223 2875 1403
spec 2874 17 3290
spec 3289 1 3291
mp 1211 3292 1403
mp 302 3288 3293
subst 1408 1 0 1403 1457
mp 1465 3294 3295
intro 3296
mp 192 3285 3297
intro 3298
intro 3299
intro 3300
intro 3301
gen 3302
gen 3303
gen 3304
gen 3305
gen 3306
mp 1232 3184 3307
intro 3308
imp 1658 89
all 3310
imp 740 1784
all 3312
all 3313
imp 3314 834
imp 3315 89
imp 3316 89
imp 232 3317
imp 3318 89
imp 3319 89
all 3320
imp 3321 89
imp 3322 89
all 3323
imp 3324 89
imp 3325 89
all 3326
imp 3327 89
spec 892 252 1403
spec 3328 1 3329
= 1360 112
imp 3331 89
all 3332
imp 3333 89
imp 1697 3205
imp 3335 89
imp 3336 89
imp 232 3337
imp 3338 89
imp 3339 89
all 3340
imp 3341 89
imp 3342 89
all 3343
imp 3344 89
s 2796
+ 3346 1
= 3347 1700
imp 3348 89
all 3349
imp 3350 89
+ 1705 2796
= 17 3352
imp 3353 89
all 3354
imp 3355 89
imp 3356 89
imp 3351 3357
imp 3358 89
imp 3359 89
imp 1697 3360
imp 3361 89
imp 3362 89
imp 232 3363
imp 3364 89
imp 3365 89
all 3366
imp 3367 89
imp 3368 89
all 3369
imp 3370 89
* 576 127
s 3372
+ 3373 1
= 3374 1790
imp 3375 89
all 3376
imp 3377 89
+ 1795 3372
= 17 3379
imp 3380 89
all 3381
imp 3382 89
imp 3383 89
imp 3378 3384
imp 3385 89
imp 3386 89
imp 1787 3387
imp 3388 89
imp 3389 89
imp 232 3390
imp 3391 89
imp 3392 89
all 3393
imp 3394 89
imp 3395 89
all 3396
imp 3397 89
= 2822 1
imp 1815 3399
imp 3398 3400
imp 3235 1872
all 3402
all 3403
imp 3404 3254
imp 3405 89
imp 3406 89
imp 232 3407
imp 3408 89
imp 3409 89
all 3410
imp 3411 89
imp 3412 89
all 3413
imp 3414 89
= 722 3240
imp 3416 89
all 3417
imp 3418 89
+ 3245 112
= 17 3420
imp 3421 89
all 3422
imp 3423 89
imp 3424 89
imp 3419 3425
imp 3426 89
imp 3427 89
imp 3404 3428
imp 3429 89
imp 3430 89
imp 232 3431
imp 3432 89
imp 3433 89
all 3434
imp 3435 89
imp 3436 89
all 3437
imp 3438 89
imp 3439 104
imp 3415 3440
all 3441
imp 985 1957
all 3443
all 3444
imp 3445 1069
imp 3446 89
imp 3447 89
imp 232 3448
imp 3449 89
imp 3450 89
all 3451
imp 3452 89
imp 3453 89
all 3454
imp 3455 89
imp 3445 1020
imp 3457 89
imp 3458 89
imp 232 3459
imp 3460 89
imp 3461 89
all 3462
imp 3463 89
imp 3464 89
all 3465
imp 3466 89
imp 3467 104
imp 3456 3468
all 3469
all 3470
spec 1085 569 1403
spec 3471 127 3472
spec 3442 311 3473
spec 3401 17 3474
imp 568 1784
all 3476
all 3477
* 356 5
s 3479
= 3374 3480
imp 3481 89
all 3482
imp 3483 89
* 1 3480
+ 3485 3372
= 17 3486
imp 3487 89
all 3488
imp 3489 89
imp 3490 89
imp 3484 3491
imp 3492 89
imp 3493 89
imp 3478 3494
imp 3495 89
imp 3496 89
imp 232 3497
imp 3498 89
imp 3499 89
all 3500
imp 3501 89
imp 3502 89
all 3503
imp 3504 89
+ 1628 576
= 169 3506
imp 3507 89
all 3508
imp 3509 89
imp 3510 1784
all 3511
all 3512
* 576 112
s 3514
+ 3515 1
+ 780 252
s 3517
* 3518 5
s 3519
= 3516 3520
imp 3521 89
all 3522
imp 3523 89
* 1 3520
+ 3525 3514
= 17 3526
imp 3527 89
all 3528
imp 3529 89
imp 3530 89
imp 3524 3531
imp 3532 89
imp 3533 89
imp 3513 3534
imp 3535 89
imp 3536 89
imp 232 3537
imp 3538 89
imp 3539 89
all 3540
imp 3541 89
imp 3542 89
all 3543
imp 3544 89
imp 1929 3545
imp 740 1872
all 3547
all 3548
imp 3549 834
imp 3550 89
imp 3551 89
imp 232 3552
imp 3553 89
imp 3554 89
all 3555
imp 3556 89
imp 3557 89
all 3558
imp 3559 89
+ 1768 569
= 169 3561
imp 3562 89
all 3563
imp 3564 89
imp 3565 1872
all 3566
all 3567
* 747 112
s 3569
+ 3570 1
+ 1264 127
s 3572
* 3573 5
s 3574
= 3571 3575
imp 3576 89
all 3577
imp 3578 89
* 1 3575
+ 3580 3569
= 17 3581
imp 3582 89
all 3583
imp 3584 89
imp 3585 89
imp 3579 3586
imp 3587 89
imp 3588 89
imp 3568 3589
imp 3590 89
imp 3591 89
imp 232 3592
imp 3593 89
imp 3594 89
all 3595
imp 3596 89
imp 3597 89
all 3598
imp 3599 89
imp 3560 3600
all 3601
= 2618 1790
imp 3603 89
all 3604
imp 3605 89
+ 1795 569
= 17 3607
imp 3608 89
all 3609
imp 3610 89
imp 3611 89
imp 3606 3612
imp 3613 89
imp 3614 89
imp 2625 3615
imp 3616 89
imp 3617 89
imp 232 3618
imp 3619 89
imp 3620 89
all 3621
imp 3622 89
imp 3623 89
all 3624
imp 3625 89
imp 3238 3428
imp 3627 89
imp 3628 89
imp 232 3629
imp 3630 89
imp 3631 89
all 3632
imp 3633 89
imp 3634 89
all 3635
imp 3636 89
imp 740 1957
all 3638
all 3639
imp 3640 834
imp 3641 89
imp 3642 89
imp 232 3643
imp 3644 89
imp 3645 89
all 3646
imp 3647 89
imp 3648 89
all 3649
imp 3650 89
+ 1856 569
= 169 3652
imp 3653 89
all 3654
imp 3655 89
imp 3656 1957
all 3657
all 3658
+ 1628 127
s 3660
* 3661 5
s 3662
= 1127 3663
imp 3664 89
all 3665
imp 3666 89
* 1 3663
+ 3668 1125
= 17 3669
imp 3670 89
all 3671
imp 3672 89
imp 3673 89
imp 3667 3674
imp 3675 89
imp 3676 89
imp 3659 3677
imp 3678 89
imp 3679 89
imp 232 3680
imp 3681 89
imp 3682 89
all 3683
imp 3684 89
imp 3685 89
all 3686
imp 3687 89
imp 3651 3688
all 3689
all 3690
imp 3637 3691
v n15
* 5 3693
s 3694
+ 3695 1
= 3696 258
imp 3697 89
all 3698
imp 3699 89
+ 263 3694
= 127 3701
imp 3702 89
all 3703
imp 3704 89
imp 3705 89
imp 3700 3706
imp 3707 89
imp 251 3708
imp 740 3709
all 3710
all 3711
imp 3712 834
imp 3713 89
imp 3714 89
imp 232 3715
imp 3716 89
imp 3717 89
all 3718
imp 3719 89
imp 3720 89
all 3721
imp 3722 89
imp 1121 3709
all 3724
all 3725
imp 3726 1145
imp 3727 89
imp 3728 89
imp 232 3729
imp 3730 89
imp 3731 89
all 3732
imp 3733 89
imp 3734 89
all 3735
imp 3736 89
imp 3723 3737
all 3738
all 3739
imp 3560 3740
all 3741
spec 1162 569 1403
spec 3742 252 3743
spec 3692 112 3744
mp 3626 3745 1403
spec 3602 5 3746
spec 3546 1 3747
mp 1658 3748 1403
subst 3505 532 127 1403 3749
mp 3371 3475 3750
mp 3345 3751 1403
= 311 311
= 1360 2822
imp 3754 89
spec 3755 1 1403
refl 311
law 3757
mp 3753 3756 3758
intro 3759
subst 1530 311 17 3752 3760
mp 3334 1403 3761
intro 3762
gen 3763
mp 3311 3330 3764
intro 3765
dne 3766
mp 315 1403 3767
intro 3768
gen 3769
mp 131 1403 3770
intro 3771
dne 3772
intro 3773
intro 3774
intro 3775
gen 3776
gen 3777
gen 3778
gen 3779
gen 3780
mp 1219 3309 3781
intro 3782
imp 850 1102
all 3784
all 3785
imp 3786 970
imp 3787 89
imp 3788 89
imp 232 3789
imp 3790 89
imp 3791 89
all 3792
imp 3793 89
imp 3794 89
all 3795
imp 3796 89
+ 747 846
= 169 3798
imp 3799 89
all 3800
imp 3801 89
imp 3802 1102
all 3803
all 3804
+ 569 618
s 3806
* 3807 5
s 3808
= 1127 3809
imp 3810 89
all 3811
imp 3812 89
* 1 3809
+ 3814 1125
= 17 3815
imp 3816 89
all 3817
imp 3818 89
imp 3819 89
imp 3813 3820
imp 3821 89
imp 3822 89
imp 3805 3823
imp 3824 89
imp 3825 89
imp 232 3826
imp 3827 89
imp 3828 89
all 3829
imp 3830 89
imp 3831 89
all 3832
imp 3833 89
imp 3797 3834
all 3835
imp 1158 3836
all 3837
imp 236 1001
all 3839
all 3840
imp 3841 925
imp 3842 89
imp 3843 89
imp 232 3844
imp 3845 89
imp 3846 89
all 3847
imp 3848 89
imp 3849 89
all 3850
imp 3851 89
+ 576 0
= 169 3853
imp 3854 89
all 3855
imp 3856 89
imp 3857 1001
all 3858
all 3859
* 127 112
s 3861
+ 3862 1
+ 252 0
s 3864
* 3865 5
s 3866
= 3863 3867
imp 3868 89
all 3869
imp 3870 89
* 1 3867
+ 3872 3861
= 17 3873
imp 3874 89
all 3875
imp 3876 89
imp 3877 89
imp 3871 3878
imp 3879 89
imp 3880 89
imp 3860 3881
imp 3882 89
imp 3883 89
imp 232 3884
imp 3885 89
imp 3886 89
all 3887
imp 3888 89
imp 3889 89
all 3890
imp 3891 89
imp 3852 3892
all 3893
ind 1158
+ 747 0
= 169 3896
imp 3897 89
all 3898
imp 3899 89
imp 3900 1102
all 3901
all 3902
+ 569 0
s 3904
* 3905 5
s 3906
= 722 3907
imp 3908 89
all 3909
imp 3910 89
* 1 3907
+ 3912 112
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
imp 232 3924
imp 3925 89
imp 3926 89
all 3927
imp 3928 89
imp 3929 89
all 3930
imp 3931 89
= 1 69
= 70 17
imp 236 1102
all 3935
all 3936
imp 3937 925
imp 3938 89
imp 3939 89
imp 232 3940
imp 3941 89
imp 3942 89
all 3943
imp 3944 89
imp 3945 89
all 3946
imp 3947 89
imp 3948 937
spec 939 112 1403
spec 3949 1 3950
mp 3852 3951 1403
subst 1408 1 51 3952 1457
spec 53 5 1403
subst 3934 51 1 3953 3954
refl 59
law 3956
subst 3933 59 5 3955 3957
imp 568 1102
all 3959
all 3960
= 1612 3480
imp 3962 89
all 3963
imp 3964 89
+ 3485 252
= 17 3966
imp 3967 89
all 3968
imp 3969 89
imp 3970 89
imp 3965 3971
imp 3972 89
imp 3973 89
imp 3961 3974
imp 3975 89
imp 3976 89
imp 232 3977
imp 3978 89
imp 3979 89
all 3980
imp 3981 89
imp 3982 89
all 3983
imp 3984 89
+ 112 0
= 1 3986
add0 17
law 3988
refl 2760
law 3990
subst 3987 2760 17 3989 3991
subst 3985 17 2760 3992 1403
subst 3932 5 59 3958 3993
intro 3994
gen 3995
mp 3894 3895 3996
= 5 2904
imp 3998 89
imp 1521 3999
imp 4000 89
imp 4001 89
all 4002
imp 2481 1280
all 4004
all 4005
= 722 2486
imp 4007 89
all 4008
imp 4009 89
+ 2491 112
= 17 4011
imp 4012 89
all 4013
imp 4014 89
imp 4015 89
imp 4010 4016
imp 4017 89
imp 4018 89
imp 4006 4019
imp 4020 89
imp 4021 89
imp 232 4022
imp 4023 89
imp 4024 89
all 4025
imp 4026 89
imp 4027 89
all 4028
imp 4029 89
imp 1167 1644
all 4031
all 4032
imp 4033 1296
imp 4034 89
imp 4035 89
imp 232 4036
imp 4037 89
imp 4038 89
all 4039
imp 4040 89
imp 4041 89
all 4042
imp 4043 89
* 1 569
= 5 4045
imp 4046 89
imp 4044 4047
imp 4048 89
imp 4049 89
all 4050
imp 4051 89
imp 4030 4052
imp 3137 970
imp 4054 89
imp 4055 89
imp 232 4056
imp 4057 89
imp 4058 89
all 4059
imp 4060 89
imp 4061 89
all 4062
imp 4063 89
* 1 576
= 5 4065
imp 4066 89
imp 1929 4067
imp 4068 89
imp 4069 89
all 4070
imp 4071 89
imp 4064 4072
all 4073
spec 1042 127 1403
spec 4074 5 4075
spec 4053 1 4076
mp 3797 4077 1403
+ 780 1698
= 169 4079
imp 4080 89
all 4081
imp 4082 89
imp 4083 1280
all 4084
all 4085
* 569 127
s 4087
+ 4088 1
+ 576 620
s 4090
* 4091 5
s 4092
= 4089 4093
imp 4094 89
all 4095
imp 4096 89
* 1 4093
+ 4098 4087
= 17 4099
imp 4100 89
all 4101
imp 4102 89
imp 4103 89
imp 4097 4104
imp 4105 89
imp 4106 89
imp 4086 4107
imp 4108 89
imp 4109 89
imp 232 4110
imp 4111 89
imp 4112 89
all 4113
imp 4114 89
imp 4115 89
all 4116
imp 4117 89
+ 1264 1788
= 169 4119
imp 4120 89
all 4121
imp 4122 89
imp 4123 1644
all 4124
all 4125
s 3798
* 4127 5
s 4128
= 722 4129
imp 4130 89
all 4131
imp 4132 89
* 1 4129
+ 4134 112
= 17 4135
imp 4136 89
all 4137
imp 4138 89
imp 4139 89
imp 4133 4140
imp 4141 89
imp 4142 89
imp 4126 4143
imp 4144 89
imp 4145 89
imp 232 4146
imp 4147 89
imp 4148 89
all 4149
imp 4150 89
imp 4151 89
all 4152
imp 4153 89
* 311 252
* 2822 569
= 4156 1
* 112 2904
* 127 894
= 4159 1360
subst 1395 5 2904 1403 2124
refl 4158
law 4162
subst 4160 2904 5 4161 4163
* 1 854
= 1 4159
= 4159 1
* 1032 252
* 2713 1
* 5 1360
= 4169 4170
spec 86 1 1403
spec 85 112 4172
spec 4171 252 4173
= 4156 4045
* 1 127
= 1360 4176
spec 66 112 1403
spec 4177 1 4178
refl 4155
law 4180
subst 4175 311 1032 4179 4181
= 1 4156
* 2822 1
* 127 59
= 4184 4185
* 252 5
* 4187 1
* 252 59
= 4188 4189
all 4190
spec 86 112 1403
spec 4191 1 4192
spec 4186 252 4193
subst 4183 4155 4158 4194 4181
subst 4167 4155 4168 4182 4195
subst 4167 4168 4165 4174 4196
subst 4166 4158 4165 4197 4163
subst 4157 4168 4165 4174 4182
subst 4157 4165 4158 4198 4199
subst 4157 4158 148 4164 4200
imp 568 1644
all 4202
all 4203
* 3372 780
s 4205
+ 4206 1
= 4207 3480
imp 4208 89
all 4209
imp 4210 89
+ 3485 4205
= 17 4212
imp 4213 89
all 4214
imp 4215 89
imp 4216 89
imp 4211 4217
imp 4218 89
imp 4219 89
imp 4204 4220
imp 4221 89
imp 4222 89
imp 232 4223
imp 4224 89
imp 4225 89
all 4226
imp 4227 89
imp 4228 89
all 4229
imp 4230 89
s 133
+ 127 168
+ 252 112
s 4234
= 4235 1
+ 17 127
+ 51 4237
+ 252 356
= 1 4239
= 4239 1
+ 51 17
+ 127 4242
+ 51 112
+ 252 4244
= 4245 1
+ 51 133
+ 51 4234
= 4248 289
+ 1 252
= 1255 4250
spec 15 127 1403
spec 4251 17 4252
refl 4247
law 4254
subst 4249 133 4237 4253 4255
+ 252 289
+ 51 1255
= 4257 4258
+ 569 8
+ 5 1663
= 4260 4261
all 4262
spec 34 127 1403
spec 4263 51 4264
spec 4259 17 4265
subst 4246 4247 4238 4256 4266
= 4239 1255
= 356 1
+ 1 112
= 113 4270
spec 15 17 1403
spec 4271 51 4272
+ 112 51
= 1 4274
= 4274 1
s 3986
= 4277 193
refl 2761
law 4279
subst 4278 2760 17 3989 4280
addS 17 0
law 4282
subst 4276 2761 168 4281 4283
refl 2755
law 4285
subst 4275 2755 168 4284 4286
subst 4269 2755 4242 4273 4287
refl 4233
law 4289
subst 4268 168 4242 4288 4290
subst 4241 4243 4238 4267 4291
subst 4240 4233 4238 4292 4290
+ 4237 51
+ 112 252
+ 4295 51
= 4296 1
+ 51 127
+ 17 4298
+ 112 289
+ 51 113
= 4300 4301
+ 127 8
+ 5 128
= 4303 4304
all 4305
spec 34 17 1403
spec 4306 51 4307
spec 4302 127 4308
+ 127 51
+ 17 4310
+ 252 51
+ 112 4312
= 4313 113
spec 4251 51 4252
refl 4311
law 4316
subst 4314 4310 4298 4315 4317
+ 4295 1
+ 112 1255
= 4319 4320
+ 127 5
+ 4322 1
= 4323 4303
all 4324
spec 23 17 1403
spec 4325 127 4326
spec 4321 51 4327
subst 4297 4311 4299 4318 4328
subst 4297 4299 4238 4309 4329
s 4237
= 1 4296
+ 4237 0
s 4333
+ 4295 0
s 4335
= 4336 193
add0 4237
law 4338
refl 4334
law 4340
subst 4337 4333 4237 4339 4341
addS 4237 0
law 4343
subst 4297 4334 4331 4342 4344
refl 4294
law 4346
subst 4332 4294 4331 4345 4347
= 4235 193
refl 4232
law 4350
subst 4349 133 4237 4253 4351
subst 4236 4331 4294 4348 4352
subst 4236 4294 4238 4330 4353
subst 4236 4238 4233 4293 4354
+ 780 576
= 169 4356
imp 4357 89
all 4358
imp 4359 89
imp 4360 1280
all 4361
all 4362
+ 576 252
s 4364
* 4365 5
s 4366
= 3347 4367
imp 4368 89
all 4369
imp 4370 89
* 1 4367
+ 4372 2796
= 17 4373
imp 4374 89
all 4375
imp 4376 89
imp 4377 89
imp 4371 4378
imp 4379 89
imp 4380 89
imp 4363 4381
imp 4382 89
imp 4383 89
imp 232 4384
imp 4385 89
imp 4386 89
all 4387
imp 4388 89
imp 4389 89
all 4390
imp 4391 89
+ 1264 747
= 169 4393
imp 4394 89
all 4395
imp 4396 89
imp 4397 1644
all 4398
all 4399
s 1117
* 4401 5
s 4402
= 722 4403
imp 4404 89
all 4405
imp 4406 89
* 1 4403
+ 4408 112
= 17 4409
imp 4410 89
all 4411
imp 4412 89
imp 4413 89
imp 4407 4414
imp 4415 89
imp 4416 89
imp 4400 4417
imp 4418 89
imp 4419 89
imp 232 4420
imp 4421 89
imp 4422 89
all 4423
imp 4424 89
imp 4425 89
all 4426
imp 4427 89
s 4393
= 169 4429
imp 4430 89
all 4431
imp 4432 89
imp 4433 1644
all 4434
all 4435
s 4401
* 4437 5
s 4438
= 3140 4439
imp 4440 89
all 4441
imp 4442 89
* 1 4439
+ 4444 3138
= 17 4445
imp 4446 89
all 4447
imp 4448 89
imp 4449 89
imp 4443 4450
imp 4451 89
imp 4452 89
imp 4436 4453
imp 4454 89
imp 4455 89
imp 232 4456
imp 4457 89
imp 4458 89
all 4459
imp 4460 89
imp 4461 89
all 4462
imp 4463 89
imp 4428 4464
imp 850 1784
all 4466
all 4467
* 112 1264
s 4469
+ 4470 1
= 4471 859
imp 4472 89
all 4473
imp 4474 89
+ 864 4469
= 17 4476
imp 4477 89
all 4478
imp 4479 89
imp 4480 89
imp 4475 4481
imp 4482 89
imp 4483 89
imp 4468 4484
imp 4485 89
imp 4486 89
imp 232 4487
imp 4488 89
imp 4489 89
all 4490
imp 4491 89
imp 4492 89
all 4493
imp 4494 89
imp 3325 4495
all 4496
spec 887 252 1403
spec 4497 133 4498
spec 4465 311 4499
= 3516 4403
imp 4501 89
all 4502
imp 4503 89
+ 4408 3514
= 17 4505
imp 4506 89
all 4507
imp 4508 89
imp 4509 89
imp 4504 4510
imp 4511 89
imp 4512 89
imp 4400 4513
imp 4514 89
imp 4515 89
imp 232 4516
imp 4517 89
imp 4518 89
all 4519
imp 4520 89
imp 4521 89
all 4522
imp 4523 89
imp 4044 4524
spec 4525 1 1403
mp 1521 4526 1403
mp 4392 4500 4527
subst 4231 4232 4233 4355 4528
subst 4154 4155 148 4201 4529
intro 4530
mp 3998 1403 1403
intro 4532
intro 4533
mp 4000 1403 4534
intro 4535
dne 4536
mp 3998 4531 4537
intro 4538
mp 1521 1403 1403
intro 4540
intro 4541
mp 4000 1403 4542
intro 4543
dne 4544
mp 1521 4539 4545
intro 4546
mp 4001 4547 1403
mp 4118 1403 4548
intro 4549
gen 4550
mp 4003 4078 4551
intro 4552
dne 4553
intro 4554
gen 4555
intro 4556
gen 4557
mp 3838 3997 4558
intro 4559
gen 4560
gen 4561
gen 4562
mp 1163 3783 4563
intro 4564
imp 2484 4019
imp 4566 89
imp 4567 89
imp 232 4568
imp 4569 89
imp 4570 89
all 4571
imp 4572 89
imp 4573 89
all 4574
imp 4575 89
imp 4576 104
imp 2511 4577
all 4578
all 4579
imp 1084 4580
all 4581
= 619 219
imp 4583 89
all 4584
imp 4585 89
+ 224 127
= 17 4587
imp 4588 89
all 4589
imp 4590 89
imp 4591 89
imp 4586 4592
imp 4593 89
imp 4594 89
imp 2389 4595
imp 4596 89
imp 4597 89
imp 232 4598
imp 4599 89
imp 4600 89
all 4601
imp 4602 89
imp 4603 89
all 4604
imp 4605 89
imp 2400 104
imp 4606 4607
all 4608
all 4609
ind 1084
= 17 1
imp 3852 937
spec 939 17 1403
spec 4613 1 4614
mp 2400 4615 1403
subst 1408 1 51 4616 1457
spec 4613 5 4614
mp 4606 4618 1403
subst 4612 51 1 4617 4619
intro 4620
intro 4621
gen 4622
gen 4623
mp 4610 4611 4624
= 17 4176
imp 4626 89
imp 2472 4627
imp 4628 89
imp 4629 89
all 4630
imp 2871 3999
imp 4632 89
imp 4633 89
all 4634
imp 4635 89
imp 2554 4636
imp 850 1280
all 4638
all 4639
imp 4640 970
imp 4641 89
imp 4642 89
imp 232 4643
imp 4644 89
imp 4645 89
all 4646
imp 4647 89
imp 4648 89
all 4649
imp 4650 89
imp 2068 4047
imp 4652 89
imp 4653 89
all 4654
imp 4655 89
imp 4651 4656
all 4657
spec 1042 112 1403
spec 4658 17 4659
spec 4637 5 4660
mp 2511 4661 1403
= 17 2904
imp 4663 89
imp 2871 4664
imp 4665 89
imp 4666 89
all 4667
= 619 2529
imp 4669 89
all 4670
imp 4671 89
+ 2534 127
= 17 4673
imp 4674 89
all 4675
imp 4676 89
imp 4677 89
imp 4672 4678
imp 4679 89
imp 4680 89
imp 2526 4681
imp 4682 89
imp 4683 89
imp 232 4684
imp 4685 89
imp 4686 89
all 4687
imp 4688 89
imp 4689 89
all 4690
imp 4691 89
imp 2625 1804
imp 4693 89
imp 4694 89
imp 232 4695
imp 4696 89
imp 4697 89
all 4698
imp 4699 89
imp 4700 89
all 4701
imp 4702 89
imp 4703 4047
imp 4704 89
imp 4705 89
all 4706
imp 4707 89
imp 2612 4708
spec 4074 112 4075
spec 4709 5 4710
mp 4692 4711 1403
= 112 17
= 127 1
* 17 569
= 4715 1
= 1 112
mp 4663 1403 1403
intro 4718
intro 4719
mp 4665 1403 4720
intro 4721
dne 4722
refl 17
law 4724
subst 4717 17 2904 4723 4725
= 4715 4045
= 1612 1790
imp 4728 89
all 4729
imp 4730 89
+ 1795 252
= 17 4732
imp 4733 89
all 4734
imp 4735 89
imp 4736 89
imp 4731 4737
imp 4738 89
imp 4739 89
imp 2625 4740
imp 4741 89
imp 4742 89
imp 232 4743
imp 4744 89
imp 4745 89
all 4746
imp 4747 89
imp 4748 89
all 4749
imp 4750 89
imp 4703 4612
imp 4751 4752
imp 3637 104
imp 3265 4754
all 4755
spec 4756 5 1403
spec 4753 1 4757
= 112 253
imp 4759 89
imp 2576 4760
mp 2576 1403 1403
intro 4762
intro 4763
mp 4761 1403 4764
intro 4765
dne 4766
mp 2576 4758 4767
mp 2871 1403 1403
intro 4769
intro 4770
mp 4665 1403 4771
intro 4772
dne 4773
mp 2871 4768 4774
refl 253
law 4776
subst 4727 5 1 4775 4777
subst 4716 2904 17 4726 4778
mp 4759 1403 1403
intro 4780
intro 4781
mp 4761 1403 4782
intro 4783
dne 4784
subst 4714 253 17 4779 4785
mp 4713 1403 4786
intro 4787
gen 4788
mp 4668 4712 4789
intro 4790
dne 4791
mp 37 1403 4792
intro 4793
gen 4794
mp 4631 4662 4795
intro 4796
dne 4797
intro 4798
intro 4799
gen 4800
gen 4801
intro 4802
gen 4803
mp 4582 4625 4804
gen 4805
mp 1086 4565 4806
intro 4807
+ 148 1
= 4809 17
imp 4810 89
all 4811
imp 4812 89
= 113 148
imp 4814 89
all 4815
imp 4816 89
= 128 146
imp 4818 89
all 4819
imp 4820 89
= 147 5
imp 4822 89
all 4823
imp 4824 89
imp 4825 692
imp 4821 4826
= 1255 17
imp 4828 89
all 4829
imp 4830 89
= 1255 5
imp 4832 89
all 4833
imp 4834 89
imp 108 4835
imp 4831 4836
all 4837
spec 125 17 1403
spec 4838 70 4839
spec 4827 5 4840
= 128 2822
imp 4842 89
all 4843
imp 4844 89
imp 302 4845
spec 332 17 1403
spec 4846 1 4847
spec 1468 1 1469
spec 97 1 1403
mp 97 4849 4850
subst 191 0 1 1403 1474
mp 191 1403 4852
intro 4853
mp 1466 4851 4854
mp 302 4848 4855
mp 4817 4841 4856
= 148 1
imp 4858 4825
spec 110 70 1403
spec 4859 5 4860
mp 1049 4861 1403
mp 4813 4857 4862
intro 4863
* 17 0
mul0 17
law 4866
= 148 311
refl 70
law 4869
subst 4868 1 0 1403 4870
subst 4858 4865 0 4867 4871
= 1 148
subst 4873 70 5 1403 4870
subst 4612 70 0 4872 4874
mp 1346 1403 4875
intro 4876
mp 192 4864 4877
mp 117 1403 4878
intro 4879
gen 4880
mp 1051 1403 4881
intro 4882
dne 4883
intro 4884
intro 4885
gen 4886
gen 4887
mp 1056 4808 4888
intro 4889
imp 981 302
all 4891
imp 1045 4892
all 4893
ind 1045
mp 2385 4895 2409
= 5 4176
imp 4897 89
imp 2472 4898
imp 4899 89
imp 4900 89
all 4901
imp 4902 89
imp 4576 4903
imp 4003 89
imp 3797 4905
all 4906
spec 1042 17 1403
spec 4907 5 4908
spec 4904 1 4909
mp 981 4910 1403
mp 1033 1403 1403
intro 4912
intro 4913
mp 1035 1403 4914
intro 4915
dne 4916
subst 1395 5 1032 4917 2124
spec 309 1 1403
spec 308 112 4919
imp 2472 302
spec 4921 1 1403
mp 1031 1403 1403
intro 4923
intro 4924
mp 1035 1403 4925
intro 4926
dne 4927
mp 1031 4922 4928
mp 302 4920 4929
mp 417 4930 1403
subst 302 1032 5 4918 4931
mp 298 1403 4932
intro 4933
gen 4934
mp 1038 4911 4935
intro 4936
dne 4937
intro 4938
gen 4939
intro 4940
gen 4941
mp 4894 4896 4942
intro 4943
gen 4944
mp 1048 4890 4945
intro 4946
imp 4631 89
= 112 2904
imp 4949 89
imp 2871 4950
imp 4951 89
imp 4952 89
all 4953
imp 4954 89
* 620 17
s 4956
= 7 4957
imp 4958 89
all 4959
imp 4960 89
* 1 4957
+ 4962 5
= 112 4963
imp 4964 89
all 4965
imp 4966 89
imp 4967 89
imp 4961 4968
imp 4969 89
imp 4970 89
all 4971
= 252 244
imp 4973 89
all 4974
imp 4975 89
imp 4976 89
imp 242 4977
imp 4978 89
imp 4979 89
all 4980
imp 4981 89
all 4982
spec 393 5 1403
spec 4983 1 4984
spec 391 112 4985
= 127 4045
imp 4987 89
imp 4703 4988
imp 4989 89
imp 4990 89
all 4991
imp 4992 89
spec 4991 1 1403
= 127 225
imp 4995 89
all 4996
imp 4997 89
imp 4998 89
imp 223 4999
imp 5000 89
= 569 244
imp 5002 89
all 5003
imp 5004 89
imp 5005 89
imp 242 5006
imp 5007 89
= 569 1094
imp 5009 89
all 5010
imp 5011 89
imp 5012 89
imp 1093 5013
imp 5014 89
imp 5008 5015
imp 1167 5016
all 5017
all 5018
= 169 1172
imp 5020 89
all 5021
imp 5022 89
+ 1177 17
= 127 5024
imp 5025 89
all 5026
imp 5027 89
imp 5028 89
imp 5023 5029
imp 5030 89
imp 5031 89
imp 5019 5032
imp 5033 89
imp 5034 89
imp 5001 5035
imp 5036 89
imp 5037 89
all 5038
imp 5039 89
spec 2869 17 1403
= 217 2718
imp 5042 89
all 5043
imp 5044 89
* 1 2718
+ 5046 51
= 112 5047
imp 5048 89
all 5049
imp 5050 89
imp 5051 89
imp 5045 5052
imp 5053 89
* 256 127
s 5055
= 988 5056
imp 5057 89
all 5058
imp 5059 89
* 1 5056
+ 5061 986
= 252 5062
imp 5063 89
all 5064
imp 5065 89
imp 5066 89
imp 5060 5067
imp 5068 89
imp 804 5069
imp 985 5070
all 5071
all 5072
imp 5073 4971
imp 5074 89
imp 5075 89
imp 5054 5076
imp 5077 89
spec 5038 5 1403
mp 5054 1403 1403
= 722 1788
imp 5081 89
all 5082
imp 5083 89
= 7 441
imp 5085 89
all 5086
imp 5087 89
* 1 441
+ 5089 5
= 569 5090
imp 5091 89
all 5092
imp 5093 89
imp 5094 89
imp 5088 5095
imp 5096 89
* 2418 252
s 5098
= 1089 5099
imp 5100 89
all 5101
imp 5102 89
* 1 5099
+ 5104 1087
= 569 5105
imp 5106 89
all 5107
imp 5108 89
imp 5109 89
imp 5103 5110
imp 5111 89
imp 5097 5112
imp 5084 5113
* 256 569
s 5115
= 1267 5116
imp 5117 89
all 5118
imp 5119 89
* 1 5116
+ 5121 1265
= 576 5122
imp 5123 89
all 5124
imp 5125 89
imp 5126 89
imp 5120 5127
imp 5128 89
imp 585 5129
imp 2581 5130
all 5131
spec 5132 5 1403
spec 5114 1 5133
= 1756 1698
imp 5135 89
all 5136
imp 5137 89
= 722 747
imp 5139 89
all 5140
imp 5141 89
= 1848 5
imp 5143 89
all 5144
imp 5145 89
imp 5146 1601
imp 5142 5147
spec 2712 569 2714
spec 5148 846 5149
mp 985 5150 1403
spec 102 569 1403
mp 5138 5151 5152
mp 2481 5134 5153
mp 804 5154 1403
intro 5155
intro 5156
gen 5157
gen 5158
mp 5073 1403 5159
mp 4970 5160 1403
intro 5161
mp 5075 5080 5162
intro 5163
mp 5078 5079 5164
intro 5165
mp 5040 5041 5166
intro 5167
mp 2871 1403 5168
* 2439 17
s 5170
= 896 5171
imp 5172 89
all 5173
imp 5174 89
* 1 5171
+ 5176 894
= 112 5177
imp 5178 89
all 5179
imp 5180 89
imp 5181 89
imp 5175 5182
imp 5183 89
= 619 5171
imp 5185 89
all 5186
imp 5187 89
+ 5176 127
= 112 5189
imp 5190 89
all 5191
imp 5192 89
imp 5193 89
imp 5188 5194
imp 5195 89
* 2527 112
s 5197
= 1612 5198
imp 5199 89
all 5200
imp 5201 89
* 1 5198
+ 5203 252
= 127 5204
imp 5205 89
all 5206
imp 5207 89
imp 5208 89
imp 5202 5209
imp 5210 89
= 7 5198
imp 5212 89
all 5213
imp 5214 89
+ 5203 5
= 127 5216
imp 5217 89
all 5218
imp 5219 89
imp 5220 89
imp 5215 5221
imp 5222 89
imp 5223 4714
imp 5211 5224
* 2585 127
s 5226
= 169 5227
imp 5228 89
all 5229
imp 5230 89
* 1 5227
+ 5232 17
= 252 5233
imp 5234 89
all 5235
imp 5236 89
imp 5237 89
imp 5231 5238
imp 5239 89
= 7 5227
imp 5241 89
all 5242
imp 5243 89
+ 5232 5
= 252 5245
imp 5246 89
all 5247
imp 5248 89
imp 5249 89
imp 5244 5250
imp 5251 89
imp 5252 104
imp 5240 5253
all 5254
= 169 441
imp 5256 89
all 5257
imp 5258 89
+ 5089 17
= 569 5260
imp 5261 89
all 5262
imp 5263 89
imp 5264 89
imp 5259 5265
imp 5266 89
imp 5097 104
imp 5267 5268
all 5269
all 5270
= 576 519
imp 5272 89
all 5273
imp 5274 89
imp 5275 89
imp 517 5276
imp 5277 89
= 576 674
imp 5279 89
all 5280
imp 5281 89
imp 5282 89
imp 673 5283
imp 5284 89
imp 5285 104
imp 5278 5286
all 5287
all 5288
all 5289
spec 687 17 1403
spec 5290 5 5291
spec 5271 618 5292
spec 5255 112 5293
spec 5225 2904 5294
mp 5196 5295 1403
= 2618 846
imp 5297 89
all 5298
imp 5299 89
* 846 112
s 5301
= 7 5302
imp 5303 89
all 5304
imp 5305 89
* 1 5302
+ 5307 5
= 127 5308
imp 5309 89
all 5310
imp 5311 89
imp 5312 89
imp 5306 5313
imp 5314 89
= 817 5198
imp 5316 89
all 5317
imp 5318 89
+ 5203 815
= 127 5320
imp 5321 89
all 5322
imp 5323 89
imp 5324 89
imp 5319 5325
imp 5326 89
imp 5315 5327
imp 5300 5328
imp 2481 5070
all 5330
spec 5331 127 1403
spec 5329 1 5332
spec 92 618 1403
mp 2562 5333 5334
mp 4970 5335 1403
mp 5184 5296 5336
mp 4949 5169 5337
intro 5338
mp 4952 4994 5339
intro 5340
mp 4993 1403 5341
intro 5342
gen 5343
mp 4972 4986 5344
intro 5345
dne 5346
intro 5347
mp 969 1403 1403
intro 5349
intro 5350
mp 971 1403 5351
intro 5352
dne 5353
mp 969 5348 5354
intro 5355
mp 853 1403 1403
intro 5357
intro 5358
mp 971 1403 5359
intro 5360
dne 5361
mp 853 5356 5362
intro 5363
mp 972 1403 1403
intro 5365
intro 5366
mp 974 1403 5367
intro 5368
dne 5369
mp 972 5364 5370
intro 5371
mp 232 1403 1403
intro 5373
intro 5374
mp 974 1403 5375
intro 5376
dne 5377
mp 232 5372 5378
intro 5379
mp 975 5380 1403
mp 4955 1403 5381
intro 5382
gen 5383
mp 977 1403 5384
intro 5385
dne 5386
mp 4948 1403 5387
intro 5388
gen 5389
mp 980 1403 5390
intro 5391
dne 5392
intro 5393
gen 5394
gen 5395
gen 5396
mp 1043 4947 5397
intro 5398
* 618 17
+ 5400 1
= 5401 148
imp 5402 89
all 5403
imp 5404 89
= 946 5400
imp 5406 89
all 5407
imp 5408 89
* 620 112
= 1127 5410
imp 5411 89
all 5412
imp 5413 89
+ 5410 1
= 5415 5
imp 5416 89
all 5417
imp 5418 89
= 1127 5
imp 5420 89
all 5421
imp 5422 89
imp 5419 5423
imp 5414 5424
= 4089 17
imp 5426 89
all 5427
imp 5428 89
= 4089 5
imp 5430 89
all 5431
imp 5432 89
imp 108 5433
imp 5429 5434
all 5435
s 148
spec 125 5437 1403
spec 5436 3479 5438
spec 5425 70 5439
+ 146 51
+ 5441 1
= 5442 5400
imp 5443 89
all 5444
imp 5445 89
= 946 5441
imp 5447 89
all 5448
imp 5449 89
+ 1125 51
= 1127 5451
imp 5452 89
all 5453
imp 5454 89
+ 5451 1
= 5456 5
imp 5457 89
all 5458
imp 5459 89
imp 5460 5423
imp 5455 5461
+ 148 51
spec 5436 5463 5438
spec 5462 3479 5464
= 5437 5463
= 945 1
imp 5467 5423
spec 110 5437 1403
spec 5468 5463 5469
* 5 112
+ 51 5471
= 1 5441
= 5441 1
+ 5471 51
* 17 127
+ 5476 1
+ 1 5476
= 5477 5478
spec 15 5471 1403
spec 5479 51 5480
+ 1 51
= 5441 5482
spec 4177 5 4178
refl 5463
law 5485
subst 5483 148 5471 5484 5486
subst 5474 5475 5472 5481 5487
subst 5473 5463 5472 5488 5486
s 5471
+ 5476 51
= 1 5491
= 5491 1
+ 5471 0
s 5494
+ 5476 0
s 5496
= 5497 193
add0 5471
law 5499
refl 5495
law 5501
subst 5498 5494 5471 5500 5502
addS 5471 0
law 5504
subst 5493 5495 5490 5503 5505
refl 5475
law 5507
subst 5492 5475 5490 5506 5508
= 945 193
refl 5437
law 5511
subst 5510 148 5471 5484 5512
subst 5467 5490 5475 5509 5513
subst 5467 5475 5472 5481 5514
subst 5467 5472 5463 5489 5515
mp 5466 5470 5516
mp 5450 5465 5517
+ 146 17
+ 5519 1
= 5520 5400
imp 5521 89
all 5522
imp 5523 89
= 5442 5519
imp 5525 89
all 5526
imp 5527 89
+ 1125 112
= 5456 5529
imp 5530 89
all 5531
imp 5532 89
+ 5529 1
= 5534 5
imp 5535 89
all 5536
imp 5537 89
imp 5538 5460
imp 5533 5539
+ 4087 51
+ 5541 1
= 5542 17
imp 5543 89
all 5544
imp 5545 89
= 5542 5
imp 5547 89
all 5548
imp 5549 89
imp 108 5550
imp 5546 5551
all 5552
+ 148 5
spec 125 5463 1403
spec 5553 5554 5555
spec 5540 3479 5556
= 147 146
imp 5558 89
all 5559
imp 5560 89
+ 1125 1
= 5562 1125
imp 5563 89
all 5564
imp 5565 89
+ 1125 5
= 5456 5567
imp 5568 89
all 5569
imp 5570 89
imp 302 5571
imp 5566 5572
+ 4087 1
= 5574 4087
imp 5575 89
all 5576
imp 5577 89
+ 4087 17
+ 5579 1
+ 4087 5
= 5580 5581
imp 5582 89
all 5583
imp 5584 89
imp 108 5585
imp 5578 5586
all 5587
* 576 252
+ 5589 1
= 5590 112
imp 5591 89
all 5592
imp 5593 89
+ 5589 17
+ 5595 1
= 5596 135
imp 5597 89
all 5598
imp 5599 89
imp 108 5600
imp 5594 5601
all 5602
all 5603
spec 144 148 1403
spec 5604 148 5605
spec 5588 51 5606
spec 5573 5 5607
spec 92 148 1403
mp 5561 5608 5609
mp 298 5610 1403
mp 5528 5557 5611
= 5554 3479
= 5519 1
imp 5614 5538
spec 110 5554 1403
spec 5615 3479 5616
+ 5 5471
= 1 5400
= 5400 1
* 4244 5
* 4298 17
= 5622 1
+ 218 148
+ 2717 146
= 5625 1
+ 5 148
+ 17 146
= 5628 25
refl 5627
law 5630
subst 5629 148 5471 5484 5631
+ 1 146
= 5625 5633
refl 5624
law 5635
subst 5634 218 5 2775 5636
subst 5626 5627 5618 5632 5637
* 4298 1
+ 55 1360
= 5639 5640
* 2748 1
+ 55 59
= 5642 5643
all 5644
spec 80 51 1403
spec 5645 112 5646
spec 5641 5 5647
subst 5623 5624 5618 5638 5648
= 5400 1308
= 618 1
+ 1 127
= 128 5652
spec 15 112 1403
spec 5653 51 5654
= 1 4310
= 4310 1
+ 127 0
s 5658
= 5659 193
add0 112
law 5661
refl 4277
law 5663
subst 5660 3986 112 5662 5664
addS 112 0
law 5666
subst 5657 4277 356 5665 5667
refl 4274
law 5669
subst 5656 4274 356 5668 5670
subst 5651 4274 4244 5655 5671
refl 3479
law 5673
subst 5650 356 4244 5672 5674
subst 5620 5621 5618 5649 5675
subst 5619 3479 5618 5676 5674
+ 5471 5
spec 5479 5 5480
= 5519 42
refl 5554
law 5681
subst 5680 148 5471 5484 5682
subst 5614 5678 5618 5679 5683
subst 5614 5618 3479 5677 5684
mp 5613 5617 5685
mp 5524 5612 5686
mp 5446 5518 5687
mp 5409 5440 5688
= 5415 2822
imp 5690 89
all 5691
imp 5692 89
imp 121 5693
imp 2946 5694
* 846 17
+ 5696 1
= 5697 4187
imp 5698 89
all 5699
imp 5700 89
imp 108 5701
imp 2985 5702
all 5703
* 1698 17
+ 5705 1
= 5706 148
imp 5707 89
all 5708
imp 5709 89
imp 108 5710
imp 3035 5711
all 5712
all 5713
spec 157 356 1403
spec 5714 17 5715
spec 5704 5 5716
spec 5695 1 5717
mp 944 5718 1403
mp 108 5719 1403
mp 5405 5689 5720
intro 5721
intro 5722
intro 5723
gen 5724
gen 5725
gen 5726
gen 5727
mp 957 5399 5728
intro 5729
= 5 51
= 17 51
= 619 2718
imp 5733 89
all 5734
imp 5735 89
+ 5046 127
= 112 5737
imp 5738 89
all 5739
imp 5740 89
imp 5741 89
imp 5736 5742
imp 5743 89
= 7 2718
imp 5745 89
all 5746
imp 5747 89
+ 5046 5
= 112 5749
imp 5750 89
all 5751
imp 5752 89
imp 5753 89
imp 5748 5754
imp 5755 89
= 112 1
imp 5756 5757
imp 5744 5758
= 169 2729
imp 5760 89
all 5761
imp 5762 89
* 1 2729
+ 5764 17
= 127 5765
imp 5766 89
all 5767
imp 5768 89
imp 5769 89
imp 5763 5770
imp 5771 89
= 7 2729
imp 5773 89
all 5774
imp 5775 89
+ 5764 5
= 127 5777
imp 5778 89
all 5779
imp 5780 89
imp 5781 89
imp 5776 5782
imp 5783 89
imp 5784 104
imp 5772 5785
all 5786
= 569 519
imp 5788 89
all 5789
imp 5790 89
imp 5791 89
imp 517 5792
imp 5793 89
= 569 674
imp 5795 89
all 5796
imp 5797 89
imp 5798 89
imp 673 5799
imp 5800 89
imp 5801 104
imp 5794 5802
all 5803
all 5804
all 5805
spec 687 5 1403
spec 5806 1 5807
spec 685 0 5808
spec 5787 17 5809
spec 5759 51 5810
mp 924 5811 1403
mp 232 5812 1403
intro 5813
mp 924 1403 1403
intro 5815
intro 5816
mp 926 1403 5817
intro 5818
dne 5819
mp 924 5814 5820
intro 5821
mp 912 1403 1403
intro 5823
intro 5824
mp 926 1403 5825
intro 5826
dne 5827
mp 912 5822 5828
intro 5829
mp 927 1403 1403
intro 5831
intro 5832
mp 929 1403 5833
intro 5834
dne 5835
mp 927 5830 5836
intro 5837
mp 929 1403 5375
intro 5839
dne 5840
mp 232 5838 5841
intro 5842
mp 930 5843 1403
mp 5732 1403 5844
intro 5845
gen 5846
mp 932 1403 5847
intro 5848
dne 5849
mp 5731 1403 5850
intro 5851
gen 5852
mp 935 1403 5853
intro 5854
dne 5855
intro 5856
gen 5857
gen 5858
mp 940 5730 5859
intro 5860
imp 981 89
all 5862
imp 5863 89
imp 891 5864
all 5865
imp 936 89
all 5867
imp 5868 89
ind 891
spec 5867 51 1403
spec 287 1 1403
mp 287 5871 5872
intro 5873
mp 5869 5870 5874
imp 4576 89
all 5876
imp 5877 89
spec 5876 1308 1403
s 2700
+ 5880 1
= 5881 2486
imp 5882 89
all 5883
imp 5884 89
+ 2491 2700
= 17 5886
imp 5887 89
all 5888
imp 5889 89
imp 5890 89
imp 5885 5891
imp 5892 89
imp 5893 89
imp 2484 5894
imp 5895 89
imp 5896 89
imp 232 5897
imp 5898 89
imp 5899 89
all 5900
imp 5901 89
imp 5902 89
all 5903
imp 5904 89
imp 1031 5905
* 112 576
s 5907
+ 5908 1
= 5909 859
imp 5910 89
all 5911
imp 5912 89
+ 864 5907
= 17 5914
imp 5915 89
all 5916
imp 5917 89
imp 5918 89
imp 5913 5919
imp 5920 89
imp 5921 89
imp 3786 5922
imp 5923 89
imp 5924 89
imp 232 5925
imp 5926 89
imp 5927 89
all 5928
imp 5929 89
imp 5930 89
all 5931
imp 5932 89
imp 1116 5933
all 5934
spec 887 17 1403
spec 5935 5 5936
spec 5906 1 5937
mp 845 5938 1403
mp 884 5879 5939
intro 5940
mp 5878 1403 5941
intro 5942
gen 5943
mp 890 1403 5944
intro 5945
dne 5946
intro 5947
gen 5948
mp 5866 5875 5949
gen 5950
mp 893 5861 5951
intro 5952
* 127 569
s 5954
+ 5955 1
= 5956 2486
imp 5957 89
all 5958
imp 5959 89
+ 2491 5954
= 17 5961
imp 5962 89
all 5963
imp 5964 89
imp 5965 89
imp 5960 5966
imp 5967 89
imp 5968 89
imp 2484 5969
imp 5970 89
imp 5971 89
imp 232 5972
imp 5973 89
imp 5974 89
all 5975
imp 5976 89
imp 5977 89
all 5978
imp 5979 89
* 252 576
s 5981
+ 5982 1
= 5983 2529
imp 5984 89
all 5985
imp 5986 89
+ 2534 5981
= 17 5988
imp 5989 89
all 5990
imp 5991 89
imp 5992 89
imp 5987 5993
imp 5994 89
imp 5995 89
imp 2526 5996
imp 5997 89
imp 5998 89
imp 232 5999
imp 6000 89
imp 6001 89
all 6002
imp 6003 89
imp 6004 89
all 6005
imp 6006 89
= 7 438
imp 6008 89
all 6009
imp 6010 89
* 1 438
+ 6012 5
= 569 6013
imp 6014 89
all 6015
imp 6016 89
imp 6017 89
imp 6011 6018
imp 6019 89
imp 6020 251
imp 2523 6021
all 6022
all 6023
imp 6024 89
imp 5995 6025
imp 6026 89
imp 6027 89
all 6028
imp 6029 89
imp 6030 89
all 6031
imp 585 251
imp 2581 6033
all 6034
all 6035
imp 6036 89
imp 2600 6037
imp 6038 89
imp 6039 89
all 6040
imp 6041 89
imp 6042 89
all 6043
imp 6044 89
= 780 749
imp 6046 89
all 6047
imp 6048 89
imp 6049 89
imp 746 6050
imp 6051 89
imp 6052 251
imp 740 6053
all 6054
all 6055
imp 6056 89
imp 736 6057
imp 6058 89
imp 6059 89
all 6060
imp 6061 89
imp 6062 89
all 6063
imp 6064 89
all 6065
all 6066
spec 772 5 1403
spec 6067 1 6068
spec 770 356 6069
spec 6045 5476 6070
* 569 747
s 6072
+ 6073 1
= 6074 2587
imp 6075 89
all 6076
imp 6077 89
+ 2592 6072
= 17 6079
imp 6080 89
all 6081
imp 6082 89
imp 6083 89
imp 6078 6084
imp 6085 89
imp 6086 89
imp 2584 6087
imp 6088 89
imp 6089 89
imp 232 6090
imp 6091 89
imp 6092 89
all 6093
imp 6094 89
imp 6095 89
all 6096
imp 6097 89
* 576 780
s 6099
+ 6100 1
= 6101 2996
imp 6102 89
all 6103
imp 6104 89
+ 3001 6099
= 17 6106
imp 6107 89
all 6108
imp 6109 89
imp 6110 89
imp 6105 6111
imp 6112 89
imp 6113 89
imp 2993 6114
imp 6115 89
imp 6116 89
imp 232 6117
imp 6118 89
imp 6119 89
all 6120
imp 6121 89
imp 6122 89
all 6123
imp 6124 89
= 112 225
imp 6126 89
all 6127
imp 6128 89
imp 6129 89
imp 223 6130
imp 6131 89
= 252 1272
imp 6133 89
all 6134
imp 6135 89
imp 6136 89
imp 1271 6137
imp 6138 89
imp 4979 6139
imp 2581 6140
all 6141
all 6142
= 112 6079
imp 6144 89
all 6145
imp 6146 89
imp 6147 89
imp 6078 6148
imp 6149 89
imp 6150 89
imp 6143 6151
imp 6152 89
imp 6153 89
imp 6132 6154
imp 6155 89
imp 6156 89
all 6157
imp 6158 89
spec 6123 5 1403
spec 6157 1 1403
= 217 2729
imp 6162 89
all 6163
imp 6164 89
+ 5764 51
= 127 6166
imp 6167 89
all 6168
imp 6169 89
imp 6170 89
imp 6165 6171
imp 6172 89
= 289 846
imp 6174 89
all 6175
imp 6176 89
= 289 1698
imp 6178 89
all 6179
imp 6180 89
= 7 2809
imp 6182 89
all 6183
imp 6184 89
* 1 2809
+ 6186 5
= 252 6187
imp 6188 89
all 6189
imp 6190 89
imp 6191 89
imp 6185 6192
imp 6193 89
imp 6194 5756
imp 6181 6195
spec 6023 0 1403
spec 6196 51 6197
spec 293 252 1403
mp 6177 6198 6199
mp 6173 6200 1403
mp 232 1403 6201
= 5 576
imp 6203 89
* 256 252
s 6205
= 1089 6206
imp 6207 89
all 6208
imp 6209 89
* 1 6206
+ 6211 1087
= 569 6212
imp 6213 89
all 6214
imp 6215 89
imp 6216 89
imp 6210 6217
imp 6218 89
= 2375 1788
imp 6220 89
all 6221
imp 6222 89
= 2419 2577
imp 6224 89
all 6225
imp 6226 89
* 2418 569
s 6228
= 7 6229
imp 6230 89
all 6231
imp 6232 89
* 1 6229
+ 6234 5
= 576 6235
imp 6236 89
all 6237
imp 6238 89
imp 6239 89
imp 6233 6240
imp 6241 89
* 2418 127
s 6243
= 7 6244
imp 6245 89
all 6246
imp 6247 89
* 1 6244
+ 6249 5
= 252 6250
imp 6251 89
all 6252
imp 6253 89
imp 6254 89
imp 6248 6255
imp 6256 89
imp 6242 6257
imp 6227 6258
* 1 747
imp 756 6020
imp 2990 6261
all 6262
spec 6263 6 1403
spec 6259 6260 6264
imp 1601 2427
spec 175 6 1403
spec 6266 576 6267
mp 1167 6268 1403
mp 6223 6265 6269
= 722 780
imp 6271 89
all 6272
imp 6273 89
* 356 569
s 6275
= 7 6276
imp 6277 89
all 6278
imp 6279 89
* 1 6276
+ 6281 5
= 576 6282
imp 6283 89
all 6284
imp 6285 89
imp 6286 89
imp 6280 6287
imp 6288 89
= 1267 6229
imp 6290 89
all 6291
imp 6292 89
+ 6234 1265
= 576 6294
imp 6295 89
all 6296
imp 6297 89
imp 6298 89
imp 6293 6299
imp 6300 89
imp 6289 6301
imp 6274 6302
* 256 576
s 6304
= 1631 6305
imp 6306 89
all 6307
imp 6308 89
* 1 6305
+ 6310 1629
= 747 6311
imp 6312 89
all 6313
imp 6314 89
imp 6315 89
imp 6309 6316
imp 6317 89
imp 756 6318
imp 1767 6319
all 6320
spec 6321 5 1403
spec 6303 1 6322
mp 1167 6323 1403
all 6263
imp 3040 790
all 6326
all 6327
= 722 2577
imp 6329 89
all 6330
imp 6331 89
imp 681 6289
imp 6332 6333
imp 6328 6334
s 1768
= 169 6336
imp 6337 89
all 6338
imp 6339 89
* 168 780
s 6341
= 7 6342
imp 6343 89
all 6344
imp 6345 89
* 1 6342
+ 6347 5
= 1264 6348
imp 6349 89
all 6350
imp 6351 89
imp 6352 89
imp 6346 6353
imp 6354 89
imp 6355 756
imp 6340 6356
all 6357
all 6358
imp 6020 756
imp 2990 6360
imp 6359 6361
all 6362
* 168 1264
s 6364
= 7 6365
imp 6366 89
all 6367
imp 6368 89
* 1 6365
+ 6370 5
= 1628 6371
imp 6372 89
all 6373
imp 6374 89
imp 6375 89
imp 6369 6376
imp 6377 89
imp 6378 789
imp 568 6379
all 6380
all 6381
imp 585 789
imp 797 6383
imp 6382 6384
all 6385
all 6386
* 168 1628
s 6388
= 7 6389
imp 6390 89
all 6391
imp 6392 89
* 1 6389
+ 6394 5
= 1768 6395
imp 6396 89
all 6397
imp 6398 89
imp 6399 89
imp 6393 6400
imp 6401 89
= 1264 578
imp 6403 89
all 6404
imp 6405 89
imp 6406 89
imp 575 6407
imp 6408 89
imp 6402 6409
imp 568 6410
all 6411
all 6412
= 747 700
imp 6414 89
all 6415
imp 6416 89
imp 6417 89
imp 698 6418
imp 6419 89
imp 6420 6355
imp 797 6421
imp 6413 6422
all 6423
all 6424
all 6425
* 168 1768
s 6427
= 7 6428
imp 6429 89
all 6430
imp 6431 89
* 1 6428
+ 6433 5
= 1856 6434
imp 6435 89
all 6436
imp 6437 89
imp 6438 89
imp 6432 6439
imp 6440 89
imp 6441 585
imp 568 6442
all 6443
all 6444
imp 804 6378
imp 797 6446
imp 6445 6447
all 6448
all 6449
all 6450
all 6451
= 1941 782
imp 6453 89
all 6454
imp 6455 89
imp 6456 89
imp 779 6457
imp 6458 89
imp 6459 585
imp 568 6460
all 6461
all 6462
= 1768 578
imp 6464 89
all 6465
imp 6466 89
imp 6467 89
imp 575 6468
imp 6469 89
imp 804 6470
imp 797 6471
imp 6463 6472
all 6473
all 6474
all 6475
all 6476
all 6477
spec 813 252 1403
spec 6478 127 6479
spec 6452 112 6480
spec 6426 17 6481
spec 6387 1698 6482
spec 6363 5 6483
spec 6335 1 6484
mp 6325 6485 1403
mp 2523 6486 1403
mp 251 6487 1403
mp 6020 6324 6488
mp 6219 6270 6489
intro 6490
= 25 747
imp 6492 89
all 6493
imp 6494 89
imp 4612 89
imp 6496 1601
imp 121 6497
spec 210 5 1403
spec 6498 576 6499
= 722 6
imp 6501 89
all 6502
imp 6503 89
imp 6504 121
spec 325 5 1403
spec 6505 576 6506
mp 2523 6507 1403
mp 6495 6500 6508
mp 6204 6509 1403
mp 1167 6491 6510
mp 1101 1403 6511
intro 6512
* 17 1264
s 6514
+ 6515 1
s 6
* 6517 127
s 6518
= 6516 6519
imp 6520 89
all 6521
imp 6522 89
* 1 6519
+ 6524 6514
= 252 6525
imp 6526 89
all 6527
imp 6528 89
imp 6529 89
imp 6523 6530
imp 6531 89
subst 1395 5 576 1403 2124
* 3044 127
s 6534
= 1267 6535
imp 6536 89
all 6537
imp 6538 89
* 1 6535
+ 6540 1265
= 252 6541
imp 6542 89
all 6543
imp 6544 89
imp 6545 89
imp 6539 6546
imp 6547 89
* 1788 112
s 6549
= 7 6550
imp 6551 89
all 6552
imp 6553 89
* 1 6550
+ 6555 5
= 127 6556
imp 6557 89
all 6558
imp 6559 89
imp 6560 89
imp 6554 6561
imp 6562 89
= 3031 6550
imp 6564 89
all 6565
imp 6566 89
+ 6555 576
= 127 6568
imp 6569 89
all 6570
imp 6571 89
imp 6572 89
imp 6567 6573
imp 6574 89
+ 1788 1
* 2577 127
s 6577
= 6576 6578
imp 6579 89
all 6580
imp 6581 89
* 1 6578
+ 6583 747
= 252 6584
imp 6585 89
all 6586
imp 6587 89
imp 6588 89
imp 6582 6589
imp 6590 89
= 7 6578
imp 6592 89
all 6593
imp 6594 89
+ 6583 5
= 252 6596
imp 6597 89
all 6598
imp 6599 89
imp 6600 89
imp 6595 6601
imp 6602 89
= 576 1
imp 6603 6604
imp 6591 6605
* 2986 252
s 6607
= 169 6608
imp 6609 89
all 6610
imp 6611 89
* 1 6608
+ 6613 17
= 569 6614
imp 6615 89
all 6616
imp 6617 89
imp 6618 89
imp 6612 6619
imp 6620 89
= 7 6608
imp 6622 89
all 6623
imp 6624 89
+ 6613 5
= 569 6626
imp 6627 89
all 6628
imp 6629 89
imp 6630 89
imp 6625 6631
imp 6632 89
imp 6633 104
imp 6621 6634
all 6635
= 169 6276
imp 6637 89
all 6638
imp 6639 89
+ 6281 17
= 576 6641
imp 6642 89
all 6643
imp 6644 89
imp 6645 89
imp 6640 6646
imp 6647 89
imp 6289 104
imp 6648 6649
all 6650
all 6651
= 747 519
imp 6653 89
all 6654
imp 6655 89
imp 6656 89
imp 517 6657
imp 6658 89
= 747 674
imp 6660 89
all 6661
imp 6662 89
imp 6663 89
imp 673 6664
imp 6665 89
imp 6666 104
imp 6659 6667
all 6668
all 6669
all 6670
spec 687 112 1403
spec 6671 17 6672
spec 6652 576 6673
spec 6636 569 6674
spec 6606 1 6675
* 1788 252
s 6677
= 3031 6678
imp 6679 89
all 6680
imp 6681 89
* 1 6678
+ 6683 576
= 569 6684
imp 6685 89
all 6686
imp 6687 89
imp 6688 89
imp 6682 6689
imp 6690 89
= 6576 1788
imp 6692 89
all 6693
imp 6694 89
+ 2577 1
= 6696 2577
imp 6697 89
all 6698
imp 6699 89
* 2577 569
s 6701
= 7 6702
imp 6703 89
all 6704
imp 6705 89
* 1 6702
+ 6707 5
= 576 6708
imp 6709 89
all 6710
imp 6711 89
imp 6712 89
imp 6706 6713
imp 6714 89
imp 6715 6603
imp 6700 6716
spec 6263 576 1403
spec 6717 569 6718
spec 92 1698 1403
mp 6695 6719 6720
mp 6691 6721 1403
mp 6575 6676 6722
= 169 482
imp 6724 89
all 6725
imp 6726 89
* 1 482
+ 6728 17
= 252 6729
imp 6730 89
all 6731
imp 6732 89
imp 6733 89
imp 6727 6734
imp 6735 89
subst 6736 5 576 1403 1403
mp 6563 6723 6737
subst 6548 569 1 6738 1403
subst 6532 576 5 6533 6739
mp 1101 1403 6740
intro 6741
mp 6204 6513 6742
intro 6743
dne 6744
intro 6745
intro 6746
gen 6747
gen 6748
mp 2526 1403 6749
mp 5995 6750 1403
intro 6751
mp 5998 6202 6752
intro 6753
mp 6001 6161 6754
intro 6755
mp 6159 6160 6756
intro 6757
intro 6758
mp 6024 1403 1403
intro 6760
intro 6761
mp 6026 1403 6762
intro 6763
dne 6764
mp 6024 6759 6765
intro 6766
mp 5995 1403 1403
intro 6768
intro 6769
mp 6026 1403 6770
intro 6771
dne 6772
mp 5995 6767 6773
intro 6774
mp 6027 6775 1403
mp 6125 1403 6776
intro 6777
gen 6778
mp 6029 1403 6779
intro 6780
dne 6781
mp 6098 1403 6782
intro 6783
gen 6784
mp 6032 6071 6785
intro 6786
dne 6787
intro 6788
mp 736 1403 1403
intro 6790
intro 6791
mp 835 1403 6792
intro 6793
dne 6794
mp 736 6789 6795
intro 6796
mp 833 1403 1403
intro 6798
intro 6799
mp 835 1403 6800
intro 6801
dne 6802
mp 833 6797 6803
intro 6804
mp 836 1403 1403
intro 6806
intro 6807
mp 838 1403 6808
intro 6809
dne 6810
mp 836 6805 6811
intro 6812
mp 838 1403 5375
intro 6814
dne 6815
mp 232 6813 6816
intro 6817
mp 839 6818 1403
mp 6007 1403 6819
intro 6820
gen 6821
mp 841 1403 6822
intro 6823
dne 6824
mp 5980 1403 6825
intro 6826
gen 6827
mp 844 1403 6828
intro 6829
dne 6830
intro 6831
gen 6832
gen 6833
gen 6834
mp 888 5953 6835
intro 6836
* 356 576
s 6838
= 7 6839
imp 6840 89
all 6841
imp 6842 89
* 1 6839
+ 6844 5
= 747 6845
imp 6846 89
all 6847
imp 6848 89
imp 6849 89
imp 6843 6850
imp 6851 89
imp 6852 89
all 6853
imp 789 89
all 6855
imp 6856 89
= 1264 244
imp 6858 89
all 6859
imp 6860 89
imp 6861 89
imp 242 6862
imp 6863 89
imp 6864 89
all 6865
imp 6866 89
all 6867
spec 393 569 1403
spec 6868 252 6869
spec 6857 5 6870
= 169 6839
imp 6872 89
all 6873
imp 6874 89
+ 6844 17
= 747 6876
imp 6877 89
all 6878
imp 6879 89
imp 6880 89
imp 6875 6881
imp 6882 89
* 618 747
s 6884
= 7 6885
imp 6886 89
all 6887
imp 6888 89
* 1 6885
+ 6890 5
= 780 6891
imp 6892 89
all 6893
imp 6894 89
imp 6895 89
imp 6889 6896
imp 6897 89
* 618 569
s 6899
= 169 6900
imp 6901 89
all 6902
imp 6903 89
* 1 6900
+ 6905 17
= 576 6906
imp 6907 89
all 6908
imp 6909 89
imp 6910 89
imp 6904 6911
imp 6912 89
= 7 6900
imp 6914 89
all 6915
imp 6916 89
+ 6905 5
= 576 6918
imp 6919 89
all 6920
imp 6921 89
imp 6922 89
imp 6917 6923
imp 6924 89
imp 6925 104
imp 6913 6926
* 620 576
s 6928
= 169 6929
imp 6930 89
all 6931
imp 6932 89
* 1 6929
+ 6934 17
= 747 6935
imp 6936 89
all 6937
imp 6938 89
imp 6939 89
imp 6933 6940
imp 6941 89
= 7 6929
imp 6943 89
all 6944
imp 6945 89
+ 6934 5
= 747 6947
imp 6948 89
all 6949
imp 6950 89
imp 6951 89
imp 6946 6952
imp 6953 89
imp 6954 104
imp 6942 6955
all 6956
* 356 747
s 6958
= 169 6959
imp 6960 89
all 6961
imp 6962 89
* 1 6959
+ 6964 17
= 780 6965
imp 6966 89
all 6967
imp 6968 89
imp 6969 89
imp 6963 6970
imp 6971 89
= 7 6959
imp 6973 89
all 6974
imp 6975 89
+ 6964 5
= 780 6977
imp 6978 89
all 6979
imp 6980 89
imp 6981 89
imp 6976 6982
imp 6983 89
imp 6984 104
imp 6972 6985
all 6986
all 6987
= 1264 519
imp 6989 89
all 6990
imp 6991 89
imp 6992 89
imp 517 6993
imp 6994 89
= 1264 674
imp 6996 89
all 6997
imp 6998 89
imp 6999 89
imp 673 7000
imp 7001 89
imp 7002 104
imp 6995 7003
all 7004
all 7005
all 7006
spec 687 252 1403
spec 7007 127 7008
spec 6988 17 7009
spec 6957 1 7010
spec 6927 5 7011
= 619 252
imp 7013 89
all 7014
imp 7015 89
imp 6898 6925
imp 7016 7017
imp 740 6356
all 7019
spec 7020 17 1403
spec 7018 1 7021
mp 1597 7022 1403
mp 6852 7023 1403
mp 5097 7012 7024
mp 5267 7025 1403
subst 6898 1 5 7026 1403
mp 6883 1403 7027
intro 7028
gen 7029
mp 6854 6871 7030
intro 7031
dne 7032
intro 7033
intro 7034
intro 7035
gen 7036
gen 7037
gen 7038
gen 7039
gen 7040
gen 7041
gen 7042
mp 814 6837 7043
intro 7044
imp 421 341
imp 302 7046
all 7047
+ 252 17
+ 7049 1
= 7050 5
imp 7051 89
all 7052
imp 7053 89
imp 7054 89
imp 7048 7055
imp 7056 89
imp 7057 89
imp 302 7058
imp 7059 89
imp 7060 89
all 7061
+ 569 112
+ 7063 1
= 7064 5
imp 7065 89
all 7066
imp 7067 89
imp 7068 89
imp 344 7069
imp 7070 89
imp 7071 89
imp 302 7072
imp 7073 89
imp 7074 89
all 7075
imp 7076 89
spec 354 113 1403
spec 7077 5 7078
imp 789 251
imp 985 7080
all 7081
all 7082
imp 7083 89
imp 1068 7084
imp 7085 89
imp 7086 89
all 7087
imp 7088 89
imp 7089 89
all 7090
imp 7091 89
imp 756 707
imp 740 7093
all 7094
all 7095
imp 7096 89
all 7097
= 8 252
imp 7099 89
all 7100
imp 7101 89
imp 7102 341
imp 302 7103
all 7104
imp 789 707
imp 985 7106
all 7107
all 7108
imp 7109 89
all 7110
imp 7111 89
imp 1667 7112
imp 7105 7113
imp 302 7114
= 1756 5
imp 7116 89
all 7117
imp 7118 89
imp 6355 707
imp 568 7120
all 7121
all 7122
imp 7123 89
all 7124
imp 7125 89
imp 7119 7126
imp 344 7127
imp 302 7128
all 7129
= 1628 578
imp 7131 89
all 7132
imp 7133 89
imp 7134 89
imp 575 7135
imp 7136 89
imp 7137 707
imp 568 7138
all 7139
all 7140
imp 7141 89
all 7142
imp 7143 89
imp 5146 7144
imp 344 7145
imp 302 7146
all 7147
all 7148
spec 720 127 1403
spec 7149 112 7150
spec 7130 17 7151
spec 7115 1 7152
mp 302 7153 1403
mp 7048 7154 1403
= 1255 7049
imp 7156 89
all 7157
imp 7158 89
= 1663 7063
imp 7160 89
all 7161
imp 7162 89
imp 7068 1667
imp 7163 7164
= 1756 17
imp 7166 89
all 7167
imp 7168 89
imp 108 7119
imp 7169 7170
all 7171
spec 125 127 1403
spec 7172 4322 7173
spec 7165 1 7174
= 4322 4322
spec 7157 5 1403
refl 4322
law 7178
mp 7176 7177 7179
intro 7180
mp 7159 7175 7181
mp 7054 7182 1403
mp 4835 7155 7183
= 1612 1172
imp 7185 89
all 7186
imp 7187 89
+ 1177 252
= 17 7189
imp 7190 89
all 7191
imp 7192 89
imp 7193 89
imp 7188 7194
imp 7195 89
imp 6355 251
imp 1167 7197
all 7198
all 7199
imp 7200 89
imp 7196 7201
imp 7202 89
imp 7203 89
all 7204
imp 7205 89
imp 7206 89
all 7207
imp 7208 89
s 5410
= 619 7210
imp 7211 89
all 7212
imp 7213 89
* 1 7210
+ 7215 127
= 5 7216
imp 7217 89
all 7218
imp 7219 89
imp 7220 89
imp 7214 7221
imp 7222 89
= 127 6013
imp 7224 89
all 7225
imp 7226 89
imp 7227 89
imp 6011 7228
imp 7229 89
= 112 6013
imp 7231 89
all 7232
imp 7233 89
imp 7234 89
imp 6011 7235
imp 7236 89
imp 7230 7237
imp 985 7238
all 7239
all 7240
imp 7241 89
imp 7223 7242
imp 7243 89
imp 7244 89
all 7245
imp 7102 473
imp 302 7247
all 7248
= 8 569
imp 7250 89
all 7251
imp 7252 89
imp 7253 554
imp 302 7254
all 7255
* 846 127
s 7257
= 169 7258
imp 7259 89
all 7260
imp 7261 89
* 1 7258
+ 7263 17
= 5 7264
imp 7265 89
all 7266
imp 7267 89
imp 7268 89
imp 7262 7269
imp 7270 89
= 252 578
imp 7272 89
all 7273
imp 7274 89
imp 7275 89
imp 575 7276
imp 7277 89
imp 7278 592
imp 1167 7279
all 7280
all 7281
imp 7282 89
imp 7271 7283
imp 7284 89
imp 7285 89
all 7286
imp 7287 89
imp 337 7288
imp 7256 7289
imp 550 7290
imp 337 425
imp 302 7292
all 7293
= 5 5260
imp 7295 89
all 7296
imp 7297 89
imp 7298 89
imp 5259 7299
imp 7300 89
= 569 749
imp 7302 89
all 7303
imp 7304 89
imp 7305 89
imp 746 7306
imp 7307 89
= 112 749
imp 7309 89
all 7310
imp 7311 89
imp 7312 89
imp 746 7313
imp 7314 89
imp 7308 7315
imp 568 7316
all 7317
all 7318
imp 7319 89
imp 7301 7320
imp 7321 89
imp 7322 89
all 7323
imp 7324 89
imp 421 7325
imp 7294 7326
imp 417 7327
all 7328
spec 608 1 1403
spec 607 5 7330
spec 7329 112 7331
spec 7291 17 7332
mp 298 7333 1403
mp 7249 7334 1403
= 7064 17
imp 7336 89
all 7337
imp 7338 89
= 113 7063
imp 7340 89
all 7341
imp 7342 89
+ 576 127
= 128 7344
imp 7345 89
all 7346
imp 7347 89
+ 7344 1
= 7349 5
imp 7350 89
all 7351
imp 7352 89
imp 7353 692
imp 7348 7354
spec 4838 7049 4839
spec 7355 5 7356
+ 17 252
= 7358 7049
spec 7341 252 1403
spec 4271 252 4272
mp 7359 7360 7361
intro 7362
mp 7343 7357 7363
mp 7339 7364 1403
mp 117 7335 7365
= 2618 1700
imp 7367 89
all 7368
imp 7369 89
+ 1705 569
= 17 7371
imp 7372 89
all 7373
imp 7374 89
imp 7375 89
imp 7370 7376
imp 7377 89
imp 6378 251
imp 1694 7379
all 7380
all 7381
imp 7382 89
imp 7378 7383
imp 7384 89
imp 7385 89
all 7386
imp 7387 89
imp 7388 89
all 7389
imp 7390 89
spec 7389 1 1403
imp 789 7237
imp 985 7393
all 7394
all 7395
imp 7396 89
imp 7223 7397
imp 7398 89
spec 7204 17 1403
mp 7223 1403 1403
= 252 6282
imp 7402 89
all 7403
imp 7404 89
imp 7405 89
imp 6280 7406
imp 7407 89
= 127 6282
imp 7409 89
all 7410
imp 7411 89
imp 7412 89
imp 6280 7413
imp 7414 89
imp 7408 7415
imp 5142 7416
= 252 749
imp 7418 89
all 7419
imp 7420 89
imp 7421 89
imp 746 7422
imp 7423 89
imp 7308 7424
imp 1694 7425
all 7426
spec 7427 5 1403
spec 7417 1 7428
mp 985 7429 1403
* 356 780
s 7431
= 7 7432
imp 7433 89
all 7434
imp 7435 89
* 1 7432
+ 7437 5
= 1264 7438
imp 7439 89
all 7440
imp 7441 89
imp 7442 89
imp 7436 7443
imp 7444 89
imp 7445 7408
imp 5142 7446
imp 6378 7308
imp 1694 7448
all 7449
spec 7450 5 1403
spec 7447 1 7451
mp 985 7452 1403
mp 789 7453 1403
mp 7230 7430 7454
intro 7455
intro 7456
gen 7457
gen 7458
mp 7396 7401 7459
intro 7460
mp 7399 7400 7461
intro 7462
mp 7206 7392 7463
intro 7464
intro 7465
mp 7241 1403 1403
intro 7467
intro 7468
mp 7243 1403 7469
intro 7470
dne 7471
mp 7241 7466 7472
intro 7473
intro 7401
intro 7475
mp 7243 1403 7476
intro 7477
dne 7478
mp 7223 7474 7479
intro 7480
mp 7244 7481 1403
mp 7391 1403 7482
intro 7483
gen 7484
mp 7246 7366 7485
intro 7486
dne 7487
mp 7209 1403 7488
intro 7489
gen 7490
mp 7098 7184 7491
intro 7492
dne 7493
intro 7494
mp 7054 1403 1403
intro 7496
intro 7497
mp 7056 1403 7498
intro 7499
dne 7500
mp 7054 7495 7501
intro 7502
mp 7048 1403 1403
intro 7504
intro 7505
mp 7056 1403 7506
intro 7507
dne 7508
mp 7048 7503 7509
intro 7510
mp 7057 1403 1403
intro 7512
intro 7513
mp 7059 1403 7514
intro 7515
dne 7516
mp 7057 7511 7517
intro 7518
mp 302 1403 1403
intro 7520
intro 7521
mp 7059 1403 7522
intro 7523
dne 7524
mp 302 7519 7525
intro 7526
mp 7060 7527 1403
mp 7092 1403 7528
intro 7529
gen 7530
mp 7062 7079 7531
intro 7532
dne 7533
gen 7534
gen 7535
gen 7536
gen 7537
mp 773 7045 7538
intro 7539
= 169 127
imp 7541 89
all 7542
imp 7543 89
imp 756 7237
imp 7544 7545
all 7546
all 7547
imp 7548 89
all 7549
imp 7550 89
imp 337 7551
all 7552
spec 7552 5 1403
mp 2829 7554 2896
intro 7555
= 169 618
imp 7557 89
all 7558
imp 7559 89
imp 7560 7545
all 7561
all 7562
imp 7563 89
all 7564
imp 7565 89
imp 480 7566
imp 7552 7567
all 7568
= 2 17
imp 7570 89
all 7571
imp 7572 89
imp 236 708
all 7574
all 7575
imp 7576 89
all 7577
imp 7578 89
imp 7573 7579
ind 7552
= 0 244
imp 7582 89
all 7583
imp 7584 89
imp 7585 89
imp 242 7586
imp 7587 89
imp 6020 7588
imp 236 7589
all 7590
all 7591
spec 7577 0 1403
= 169 17
imp 7594 89
all 7595
imp 7596 89
spec 181 5 1403
= 722 0
imp 7599 89
all 7600
imp 7601 89
imp 97 1601
imp 7602 7603
spec 2712 0 2714
spec 7604 5 7605
mp 236 7606 1403
spec 97 5 1403
mp 7573 7607 7608
mp 7597 7598 7609
intro 7610
dne 7611
intro 7612
intro 7613
gen 7614
gen 7615
mp 7592 7593 7616
intro 7617
intro 7618
mp 7580 7581 7619
mp 337 1403 1403
= 169 620
imp 7622 89
all 7623
imp 7624 89
imp 789 592
imp 7625 7626
all 7627
all 7628
imp 7629 89
all 7630
imp 7631 89
imp 6289 89
all 7633
imp 756 89
all 7635
imp 7636 89
= 780 244
imp 7638 89
all 7639
imp 7640 89
imp 7641 89
imp 242 7642
imp 7643 89
imp 7644 89
all 7645
imp 7646 89
all 7647
spec 393 252 1403
spec 7648 127 7649
spec 7637 5 7650
imp 6355 7315
imp 850 7652
all 7653
all 7654
imp 7655 89
all 7656
imp 7657 89
* 618 252
s 7659
= 169 7660
imp 7661 89
all 7662
imp 7663 89
* 1 7660
+ 7665 17
= 5 7666
imp 7667 89
all 7668
imp 7669 89
imp 7670 89
imp 7664 7671
imp 7672 89
imp 7424 7315
imp 740 7674
all 7675
all 7676
imp 7677 89
imp 7673 7678
imp 7679 89
imp 7680 89
all 7681
= 59 569
imp 7683 89
all 7684
imp 7685 89
imp 7102 7686
imp 302 7687
all 7688
* 620 569
s 7690
= 169 7691
imp 7692 89
all 7693
imp 7694 89
* 1 7691
+ 7696 17
= 5 7697
imp 7698 89
all 7699
imp 7700 89
imp 7701 89
imp 7695 7702
imp 7703 89
= 569 782
imp 7705 89
all 7706
imp 7707 89
imp 7708 89
imp 779 7709
imp 7710 89
= 112 782
imp 7712 89
all 7713
imp 7714 89
imp 7715 89
imp 779 7716
imp 7717 89
imp 7711 7718
imp 985 7719
all 7720
all 7721
imp 7722 89
imp 7704 7723
imp 7724 89
imp 7725 89
all 7726
imp 7727 89
imp 7102 7728
imp 7689 7729
imp 1223 7730
= 59 576
imp 7732 89
all 7733
imp 7734 89
imp 337 7735
imp 302 7736
all 7737
= 5 6876
imp 7739 89
all 7740
imp 7741 89
imp 7742 89
imp 6875 7743
imp 7744 89
= 576 6348
imp 7746 89
all 7747
imp 7748 89
imp 7749 89
imp 6346 7750
imp 7751 89
= 112 6348
imp 7753 89
all 7754
imp 7755 89
imp 7756 89
imp 6346 7757
imp 7758 89
imp 7752 7759
imp 568 7760
all 7761
all 7762
imp 7763 89
imp 7745 7764
imp 7765 89
imp 7766 89
all 7767
imp 7768 89
imp 7253 7769
imp 7738 7770
imp 2942 7771
all 7772
= 747 578
imp 7774 89
all 7775
imp 7776 89
imp 7777 89
imp 575 7778
imp 7779 89
imp 7780 592
imp 568 7781
all 7782
all 7783
imp 7784 89
imp 564 7785
imp 7786 89
imp 7787 89
all 7788
imp 7789 89
imp 337 7790
imp 557 7791
imp 550 7792
all 7793
all 7794
spec 608 5 1403
spec 7795 112 7796
spec 7773 17 7797
spec 7731 1 7798
mp 417 7799 1403
= 8 576
imp 7801 89
all 7802
imp 7803 89
imp 7804 7686
imp 302 7805
spec 7806 1 1403
mp 302 7807 1403
= 128 569
imp 7809 89
all 7810
imp 7811 89
= 25 252
imp 7813 89
all 7814
imp 7815 89
imp 4835 108
imp 7816 7817
spec 125 1 1403
spec 124 112 7819
spec 7818 252 7820
mp 421 7821 1403
mp 7812 7822 1403
mp 7253 7808 7823
intro 7824
intro 7825
gen 7826
mp 428 7800 7827
= 1756 127
imp 7829 89
all 7830
imp 7831 89
imp 5146 108
imp 6495 7833
spec 124 569 7819
spec 7834 112 7835
* 618 576
s 7837
= 7 7838
imp 7839 89
all 7840
imp 7841 89
* 1 7838
+ 7843 5
= 747 7844
imp 7845 89
all 7846
imp 7847 89
imp 7848 89
imp 7842 7849
imp 7850 89
= 8 747
imp 7852 89
all 7853
imp 7854 89
imp 7851 7855
= 8 780
imp 7857 89
all 7858
imp 7859 89
imp 789 7860
all 7861
= 8 1264
imp 7863 89
all 7864
imp 7865 89
imp 6864 7866
all 7867
all 7868
spec 613 569 1403
spec 7869 252 7870
spec 7862 17 7871
spec 7856 1 7872
mp 6289 7873 1403
mp 7804 7836 7874
mp 7832 7875 1403
mp 421 7828 7876
imp 6378 7718
imp 2481 7878
all 7879
all 7880
imp 7881 89
all 7882
imp 7883 89
spec 7882 1 1403
= 5 252
imp 7886 89
= 722 576
imp 7888 89
all 7889
imp 7890 89
= 569 6977
imp 7892 89
all 7893
imp 7894 89
imp 7895 89
imp 6976 7896
imp 7897 89
= 127 6977
imp 7899 89
all 7900
imp 7901 89
imp 7902 89
imp 6976 7903
imp 7904 89
imp 7898 7905
imp 7891 7906
= 252 6348
imp 7908 89
all 7909
imp 7910 89
imp 7911 89
imp 6346 7912
imp 7913 89
imp 7752 7914
imp 1167 7915
all 7916
spec 7917 5 1403
spec 7907 1 7918
mp 740 7919 1403
* 356 1264
s 7921
= 7 7922
imp 7923 89
all 7924
imp 7925 89
* 1 7922
+ 7927 5
= 1628 7928
imp 7929 89
all 7930
imp 7931 89
imp 7932 89
imp 7926 7933
imp 7934 89
imp 7935 7898
imp 7891 7936
imp 6402 7752
imp 1167 7938
all 7939
spec 7940 5 1403
spec 7937 1 7941
mp 740 7942 1403
mp 6355 7943 1403
mp 7424 7920 7944
intro 7945
= 25 569
imp 7947 89
all 7948
imp 7949 89
spec 6498 252 6499
spec 6505 252 6506
mp 850 7952 1403
mp 7950 7951 7953
mp 7887 7954 1403
mp 740 7946 7955
mp 7315 1403 7956
intro 7957
* 6 747
s 7959
= 169 7960
imp 7961 89
all 7962
imp 7963 89
* 1 7960
+ 7965 17
= 127 7966
imp 7967 89
all 7968
imp 7969 89
imp 7970 89
imp 7964 7971
imp 7972 89
subst 1395 5 252 1403 2124
* 846 780
s 7975
= 7 7976
imp 7977 89
all 7978
imp 7979 89
* 1 7976
+ 7981 5
= 1264 7982
imp 7983 89
all 7984
imp 7985 89
imp 7986 89
imp 7980 7987
imp 7988 89
* 1698 747
s 7990
= 7 7991
imp 7992 89
all 7993
imp 7994 89
* 1 7991
+ 7996 5
= 127 7997
imp 7998 89
all 7999
imp 8000 89
imp 8001 89
imp 7995 8002
imp 8003 89
= 619 7976
imp 8005 89
all 8006
imp 8007 89
+ 7981 127
= 1264 8009
imp 8010 89
all 8011
imp 8012 89
imp 8013 89
imp 8008 8014
imp 8015 89
* 1698 1264
s 8017
= 1612 8018
imp 8019 89
all 8020
imp 8021 89
* 1 8018
+ 8023 252
= 1628 8024
imp 8025 89
all 8026
imp 8027 89
imp 8028 89
imp 8022 8029
imp 8030 89
= 7 8018
imp 8032 89
all 8033
imp 8034 89
+ 8023 5
= 1628 8036
imp 8037 89
all 8038
imp 8039 89
imp 8040 89
imp 8035 8041
imp 8042 89
imp 8043 4714
imp 8031 8044
* 1788 1628
s 8046
= 169 8047
imp 8048 89
all 8049
imp 8050 89
* 1 8047
+ 8052 17
= 1768 8053
imp 8054 89
all 8055
imp 8056 89
imp 8057 89
imp 8051 8058
imp 8059 89
= 7 8047
imp 8061 89
all 8062
imp 8063 89
+ 8052 5
= 1768 8065
imp 8066 89
all 8067
imp 8068 89
imp 8069 89
imp 8064 8070
imp 8071 89
imp 8072 104
imp 8060 8073
all 8074
* 356 1768
s 8076
= 169 8077
imp 8078 89
all 8079
imp 8080 89
* 1 8077
+ 8082 17
= 1856 8083
imp 8084 89
all 8085
imp 8086 89
imp 8087 89
imp 8081 8088
imp 8089 89
= 7 8077
imp 8091 89
all 8092
imp 8093 89
+ 8082 5
= 1856 8095
imp 8096 89
all 8097
imp 8098 89
imp 8099 89
imp 8094 8100
imp 8101 89
imp 8102 104
imp 8090 8103
all 8104
all 8105
= 1941 519
imp 8107 89
all 8108
imp 8109 89
imp 8110 89
imp 517 8111
imp 8112 89
= 1941 674
imp 8114 89
all 8115
imp 8116 89
imp 8117 89
imp 673 8118
imp 8119 89
imp 8120 104
imp 8113 8121
all 8122
all 8123
all 8124
spec 687 780 1403
spec 8125 747 8126
spec 8106 252 8127
spec 8075 112 8128
spec 8045 1 8129
mp 8016 8130 1403
mp 7989 8131 1403
subst 8004 112 1 8132 1403
intro 8133
* 6 1264
s 8135
= 169 8136
imp 8137 89
all 8138
imp 8139 89
* 1 8136
+ 8141 17
= 1628 8142
imp 8143 89
all 8144
imp 8145 89
imp 8146 89
imp 8140 8147
imp 8148 89
= 1 569
refl 252
law 8151
subst 8150 252 5 7974 8152
subst 8149 5 252 8153 1403
mp 7989 8134 8154
subst 7973 252 5 7974 8155
mp 7315 1403 8156
intro 8157
mp 7887 7958 8158
intro 8159
dne 8160
intro 8161
intro 8162
gen 8163
gen 8164
mp 7655 7885 8165
intro 8166
intro 8167
mp 7677 1403 1403
intro 8169
intro 8170
mp 7679 1403 8171
intro 8172
dne 8173
mp 7677 8168 8174
intro 8175
mp 7673 1403 1403
intro 8177
intro 8178
mp 7679 1403 8179
intro 8180
dne 8181
mp 7673 8176 8182
intro 8183
mp 7680 8184 1403
mp 7884 1403 8185
intro 8186
gen 8187
mp 7682 7877 8188
intro 8189
dne 8190
mp 7658 1403 8191
intro 8192
gen 8193
mp 7634 7651 8194
intro 8195
dne 8196
mp 7632 1403 8197
intro 8198
gen 8199
mp 7550 7621 8200
intro 8201
dne 8202
intro 8203
= 25 168
imp 8205 89
all 8206
imp 8207 89
imp 186 108
imp 8208 8209
spec 124 193 7819
spec 8210 17 8211
spec 102 1 1403
mp 102 8212 8213
mp 480 8214 1403
mp 337 8204 8215
intro 8216
intro 8217
gen 8218
mp 7569 7620 8219
mp 7553 7556 8220
intro 8221
intro 8222
intro 8223
gen 8224
gen 8225
gen 8226
gen 8227
mp 721 7540 8228
intro 8229
+ 527 5
= 8231 252
imp 8232 89
all 8233
imp 8234 89
imp 8235 89
imp 673 8236
imp 8237 89
+ 527 17
= 8239 252
imp 8240 89
all 8241
imp 8242 89
imp 8243 89
imp 517 8244
imp 8245 89
= 722 7660
imp 8247 89
all 8248
imp 8249 89
* 7660 1
+ 8251 112
= 8252 569
imp 8253 89
all 8254
imp 8255 89
imp 8256 89
imp 8250 8257
imp 8258 89
= 7 7660
imp 8260 89
all 8261
imp 8262 89
+ 8251 5
= 8264 569
imp 8265 89
all 8266
imp 8267 89
imp 8268 89
imp 8263 8269
imp 8270 89
imp 8271 4612
imp 8259 8272
* 7691 1
+ 8274 17
= 8275 576
imp 8276 89
all 8277
imp 8278 89
imp 8279 89
imp 7695 8280
imp 8281 89
= 7 7691
imp 8283 89
all 8284
imp 8285 89
+ 8274 5
= 8287 576
imp 8288 89
all 8289
imp 8290 89
imp 8291 89
imp 8286 8292
imp 8293 89
imp 8294 104
imp 8282 8295
all 8296
= 644 747
imp 8298 89
all 8299
imp 8300 89
imp 8301 89
imp 643 8302
imp 8303 89
= 362 747
imp 8305 89
all 8306
imp 8307 89
imp 8308 89
imp 360 8309
imp 8310 89
imp 8311 104
imp 8304 8312
all 8313
all 8314
spec 663 127 1403
spec 8315 237 8316
spec 8297 5 8317
spec 8273 1 8318
+ 7665 5
= 569 8320
imp 8321 89
all 8322
imp 8323 89
imp 8324 89
imp 8263 8325
imp 8326 89
imp 8327 8271
* 571 1
+ 8329 5
= 8330 576
imp 8331 89
all 8332
imp 8333 89
imp 8334 89
imp 575 8335
imp 8336 89
imp 585 8337
all 8338
= 747 244
imp 8340 89
all 8341
imp 8342 89
imp 8343 89
imp 242 8344
imp 8345 89
= 376 747
imp 8347 89
all 8348
imp 8349 89
imp 8350 89
imp 242 8351
imp 8352 89
imp 8346 8353
all 8354
all 8355
spec 668 127 1403
spec 8356 112 8357
spec 8339 17 8358
spec 8328 5 8359
mp 526 8360 1403
mp 8246 8319 8361
spec 8328 1 8359
mp 681 8363 1403
mp 8238 8362 8364
intro 8365
intro 8366
gen 8367
gen 8368
gen 8369
gen 8370
gen 8371
mp 688 8230 8372
intro 8373
mp 242 1403 1403
intro 8375
intro 8376
mp 250 1403 8377
intro 8378
dne 8379
mp 242 1403 8380
mp 248 1403 1403
intro 8382
intro 8383
mp 250 1403 8384
intro 8385
dne 8386
spec 8241 1 1403
* 485 5
+ 8389 17
= 8390 1
= 1 252
refl 127
law 8393
subst 8392 127 244 1403 8394
= 8390 42
= 527 518
spec 66 238 1403
spec 8397 1 8398
refl 376
law 8400
subst 8396 375 243 8399 8401
subst 8391 244 127 8395 8402
mp 377 8388 8403
intro 8404
mp 8243 1403 8405
intro 8406
gen 8407
mp 247 8387 8408
intro 8409
dne 8410
mp 380 8381 8411
intro 8412
intro 8413
gen 8414
gen 8415
gen 8416
gen 8417
mp 669 8374 8418
intro 8419
imp 630 89
all 8421
+ 625 17
= 626 8423
= 5652 4270
= 127 112
imp 8425 8426
= 4250 13
= 252 5
imp 8428 8429
all 8430
spec 46 112 1403
spec 8431 17 8432
spec 8427 625 8433
+ 4956 127
= 8435 1
= 569 1
* 620 1
+ 8438 112
+ 4956 112
= 8439 8440
imp 337 4612
imp 121 8442
spec 214 5 1403
spec 8443 1 8444
= 722 620
imp 8446 89
all 8447
imp 8448 89
= 619 846
imp 8450 89
all 8451
imp 8452 89
+ 1005 112
= 8454 569
+ 8438 127
= 8456 569
imp 8457 204
imp 8455 8458
imp 8453 8459
= 1612 1698
imp 8461 89
all 8462
imp 8463 89
+ 1171 127
= 8465 576
* 846 1
+ 8467 252
= 8468 576
imp 8469 204
imp 8466 8470
imp 8464 8471
all 8472
= 2618 1788
imp 8474 89
all 8475
imp 8476 89
+ 1699 252
= 8478 747
* 1698 1
+ 8480 17
= 8481 747
imp 8482 204
imp 8479 8483
imp 8477 8484
all 8485
all 8486
= 619 2577
imp 8488 89
all 8489
imp 8490 89
+ 1789 112
= 8492 780
* 1788 1
+ 8494 17
= 8495 780
imp 8496 204
imp 8493 8497
imp 8491 8498
all 8499
all 8500
all 8501
= 626 1264
= 629 1264
imp 8504 204
imp 8503 8505
imp 624 8506
all 8507
all 8508
all 8509
all 8510
spec 638 252 1403
spec 8511 127 8512
spec 8502 17 8513
spec 8487 112 8514
spec 8473 1 8515
spec 8460 5 8516
mp 8449 8517 1403
mp 630 8518 1403
mp 627 8519 1403
mp 108 8445 8520
= 1612 846
imp 8522 89
all 8523
imp 8524 89
= 8435 569
= 8439 569
imp 8527 337
imp 8526 8528
imp 8525 8529
= 2618 1698
imp 8531 89
all 8532
imp 8533 89
+ 1171 252
= 8535 576
+ 8467 127
= 8537 576
imp 8538 204
imp 8536 8539
imp 8534 8540
all 8541
= 3031 1788
imp 8543 89
all 8544
imp 8545 89
+ 1699 569
= 8547 747
imp 8548 8483
imp 8546 8549
all 8550
all 8551
spec 8502 112 8513
spec 8552 17 8553
spec 8542 5 8554
spec 8530 1 8555
mp 624 8556 1403
mp 627 8557 1403
mp 630 8558 1403
mp 204 8521 8559
subst 1395 5 1 8560 2124
subst 1408 1 5 8561 1457
refl 8423
law 8563
subst 8441 5 1 8562 8564
= 1 8454
refl 629
law 8567
subst 8566 629 252 1403 8568
subst 8437 629 8423 8565 8569
subst 8436 252 8423 8570 1403
mp 8424 8434 8571
mp 4713 1403 8572
intro 8573
gen 8574
mp 8422 1403 8575
intro 8576
dne 8577
mp 37 1403 8578
intro 8579
gen 8580
mp 647 1403 8581
intro 8582
dne 8583
intro 8584
mp 655 1403 1403
intro 8586
intro 8587
mp 657 1403 8588
intro 8589
dne 8590
mp 655 8585 8591
intro 8592
mp 360 1403 1403
intro 8594
intro 8595
mp 657 1403 8596
intro 8597
dne 8598
mp 360 8593 8599
intro 8600
mp 658 8601 1403
intro 8602
mp 648 1403 1403
intro 8604
intro 8605
mp 650 1403 8606
intro 8607
dne 8608
mp 648 8603 8609
intro 8610
mp 643 1403 1403
intro 8612
intro 8613
mp 650 1403 8614
intro 8615
dne 8616
mp 643 8611 8617
intro 8618
mp 651 8619 1403
intro 8620
intro 8621
gen 8622
gen 8623
gen 8624
gen 8625
mp 664 8420 8626
intro 8627
s 8435
+ 8629 1
= 8630 8435
imp 8631 89
all 8632
imp 8633 89
spec 181 626 1403
+ 8454 1
= 8636 8435
imp 8637 89
all 8638
imp 8639 89
= 8630 8454
imp 8641 89
all 8642
imp 8643 89
+ 5301 252
s 8645
+ 8646 1
+ 5696 127
= 8647 8648
imp 8649 89
all 8650
imp 8651 89
+ 8648 1
= 8653 5
imp 8654 89
all 8655
imp 8656 89
= 8647 5
imp 8658 89
all 8659
imp 8660 89
imp 8657 8661
imp 8652 8662
* 1698 127
+ 8664 569
s 8665
+ 8666 1
= 8667 17
imp 8668 89
all 8669
imp 8670 89
= 8667 5
imp 8672 89
all 8673
imp 8674 89
imp 108 8675
imp 8671 8676
all 8677
s 626
spec 125 8679 1403
spec 8678 629 8680
spec 8663 626 8681
+ 4956 620
+ 8683 1
= 8684 8454
imp 8685 89
all 8686
imp 8687 89
= 8630 8683
imp 8689 89
all 8690
imp 8691 89
+ 5301 846
= 8647 8693
imp 8694 89
all 8695
imp 8696 89
+ 8693 1
= 8698 5
imp 8699 89
all 8700
imp 8701 89
imp 8702 8661
imp 8697 8703
+ 625 618
spec 8678 8705 8680
spec 8704 629 8706
+ 4956 618
+ 8708 1
= 8709 8683
imp 8710 89
all 8711
imp 8712 89
= 8630 8708
imp 8714 89
all 8715
imp 8716 89
+ 5301 620
= 8647 8718
imp 8719 89
all 8720
imp 8721 89
+ 8718 1
= 8723 5
imp 8724 89
all 8725
imp 8726 89
imp 8727 8661
imp 8722 8728
+ 625 356
spec 8678 8730 8680
spec 8729 8705 8731
= 8679 8730
= 8629 1
imp 8734 8661
spec 110 8679 1403
spec 8735 8730 8736
= 1 8708
addS 625 112
law 8739
refl 8730
law 8741
subst 8738 8730 8679 8740 8742
mp 8733 8737 8743
mp 8717 8732 8744
+ 4956 1
= 8746 4956
imp 8747 89
all 8748
imp 8749 89
+ 5301 1
= 8751 5301
imp 8752 89
all 8753
imp 8754 89
+ 5301 5
= 8723 8756
imp 8757 89
all 8758
imp 8759 89
imp 1620 8760
imp 8755 8761
+ 8664 1
= 8763 8664
imp 8764 89
all 8765
imp 8766 89
+ 8664 17
+ 8768 1
+ 8664 5
= 8769 8770
imp 8771 89
all 8772
imp 8773 89
imp 108 8774
imp 8767 8775
all 8776
+ 6677 1
= 8778 112
imp 8779 89
all 8780
imp 8781 89
+ 6677 17
+ 8783 1
= 8784 135
imp 8785 89
all 8786
imp 8787 89
imp 108 8788
imp 8782 8789
all 8790
all 8791
spec 144 625 1403
spec 8792 625 8793
spec 8777 356 8794
spec 8762 618 8795
spec 92 625 1403
mp 8750 8796 8797
mp 624 8798 1403
mp 8713 8745 8799
mp 8692 8707 8800
+ 1005 1
= 8802 8454
imp 8803 89
all 8804
imp 8805 89
= 8684 1005
imp 8807 89
all 8808
imp 8809 89
= 8698 5696
imp 8811 89
all 8812
imp 8813 89
= 5697 5
imp 8815 89
all 8816
imp 8817 89
imp 8818 8702
imp 8814 8819
+ 8664 1698
+ 8821 1
= 8822 17
imp 8823 89
all 8824
imp 8825 89
= 8822 5
imp 8827 89
all 8828
imp 8829 89
imp 108 8830
imp 8826 8831
all 8832
spec 125 8705 1403
spec 8833 628 8834
spec 8820 629 8835
* 620 168
+ 8837 1
= 8838 1005
imp 8839 89
all 8840
imp 8841 89
= 8684 8837
imp 8843 89
all 8844
imp 8845 89
* 846 356
= 8698 8847
imp 8848 89
all 8849
imp 8850 89
+ 8847 1
= 8852 5
imp 8853 89
all 8854
imp 8855 89
imp 8856 8702
imp 8851 8857
* 618 6
spec 8833 8859 8834
spec 8858 628 8860
= 8705 8859
= 8683 1
imp 8863 8702
spec 110 8705 1403
spec 8864 8859 8865
= 1 8837
mulS 618 5
law 8868
refl 8859
law 8870
subst 8867 8859 8705 8869 8871
mp 8862 8866 8872
mp 8846 8861 8873
= 8852 1171
imp 8875 89
all 8876
imp 8877 89
imp 1601 8878
imp 5300 8879
= 3031 1698
imp 8881 89
all 8882
imp 8883 89
= 5706 1699
imp 8885 89
all 8886
imp 8887 89
imp 108 8888
imp 8884 8889
all 8890
= 6576 112
imp 8892 89
all 8893
imp 8894 89
* 1788 17
+ 8896 1
= 8897 148
imp 8898 89
all 8899
imp 8900 89
imp 108 8901
imp 8895 8902
all 8903
all 8904
spec 157 618 1403
spec 8905 618 8906
spec 8891 6 8907
spec 8880 1 8908
mp 2562 8909 5334
mp 186 8910 1403
mp 8842 8874 8911
mp 8810 8836 8912
= 629 629
spec 8804 17 1403
mp 8914 8915 8568
intro 8916
mp 8806 8913 8917
mp 8688 8801 8918
mp 8644 8682 8919
= 629 626
= 8454 1
imp 8922 8657
spec 110 629 1403
spec 8923 626 8924
= 1 8435
refl 626
law 8927
subst 8926 626 252 1403 8928
subst 8922 252 626 8929 1403
mp 8921 8925 8930
mp 8640 8920 8931
mp 8634 8635 8932
intro 8933
imp 204 89
spec 616 1 1403
spec 615 5 8936
mp 8935 8937 1403
mp 186 8934 8938
intro 8939
dne 8940
intro 8941
intro 8942
intro 8943
gen 8944
gen 8945
gen 8946
gen 8947
gen 8948
gen 8949
mp 639 8628 8950
intro 8951
imp 1408 89
spec 210 1 1403
spec 209 5 8954
imp 345 337
spec 206 5 1403
spec 8956 1 8957
mp 200 8958 1403
mp 204 8955 8959
imp 4612 121
spec 110 5 1403
spec 8961 1 8962
subst 1408 1 5 1403 1457
mp 104 8963 8964
mp 108 1403 8965
intro 8966
mp 8953 8960 8967
intro 8968
gen 8969
gen 8970
mp 617 8952 8971
intro 8972
+ 5 243
= 8974 127
spec 7814 243 1403
* 5 485
+ 17 8977
= 8978 1
spec 2752 243 2753
subst 8979 244 127 8395 8980
mp 8975 8976 8981
intro 8982
mp 7816 1403 8983
intro 8984
gen 8985
mp 247 8387 8986
intro 8987
dne 8988
intro 8989
gen 8990
gen 8991
gen 8992
gen 8993
mp 614 8973 8994
intro 8995
* 6 252
s 8997
* 8998 1
* 7660 17
s 9000
= 8999 9001
imp 9002 89
all 9003
imp 9004 89
imp 1407 9005
all 9006
imp 9007 89
all 9008
imp 204 425
imp 302 9010
all 9011
* 6 569
s 9013
* 9014 1
* 6276 17
s 9016
= 9015 9017
imp 9018 89
all 9019
imp 9020 89
imp 480 9021
all 9022
imp 9023 89
all 9024
imp 9025 89
imp 9012 9026
imp 417 9027
spec 499 17 1403
spec 9028 5 9029
mp 550 9030 1403
mp 557 9031 1403
+ 7665 112
= 5 9033
imp 9034 89
all 9035
imp 9036 89
imp 9037 89
imp 8250 9038
imp 9039 89
imp 756 7315
imp 740 9041
all 9042
all 9043
imp 9044 89
imp 9040 9045
imp 9046 89
imp 9047 89
all 9048
imp 9049 89
s 8389
* 484 252
+ 9052 17
* 9051 9053
+ 252 9054
= 9055 519
imp 9056 89
all 9057
imp 9058 89
imp 9059 89
imp 517 9060
imp 9061 89
* 7691 112
s 9063
* 7690 576
+ 9065 127
* 9064 9066
+ 576 9067
= 9068 578
imp 9069 89
all 9070
imp 9071 89
imp 9072 89
imp 575 9073
imp 9074 89
imp 585 9075
imp 568 9076
all 9077
all 9078
imp 9079 89
imp 9062 9080
imp 9081 89
s 375
* 237 127
+ 9084 5
* 9083 9085
+ 127 9086
spec 9048 9087 1403
= 25 484
imp 9089 89
all 9090
imp 9091 89
imp 121 6504
spec 175 5 1403
spec 9093 237 9094
= 128 484
imp 9096 89
all 9097
imp 9098 89
= 25 127
imp 9100 89
all 9101
imp 9102 89
= 113 252
imp 9104 89
all 9105
imp 9106 89
imp 4835 121
imp 9107 9108
= 128 17
imp 9110 89
all 9111
imp 9112 89
imp 108 692
imp 9113 9114
all 9115
spec 125 5 1403
spec 9116 112 9117
spec 9109 237 9118
mp 9103 9119 1403
+ 2808 1
= 9121 484
imp 9122 89
all 9123
imp 9124 89
= 128 2808
imp 9126 89
all 9127
imp 9128 89
* 51 252
= 1255 9130
imp 9131 89
all 9132
imp 9133 89
+ 9130 1
= 9135 5
imp 9136 89
all 9137
imp 9138 89
imp 9139 4835
imp 9134 9140
= 1663 17
imp 9142 89
all 9143
imp 9144 89
imp 108 1667
imp 9145 9146
all 9147
spec 125 112 1403
spec 9148 2728 9149
spec 9141 237 9150
= 112 2728
imp 4714 4835
spec 110 112 1403
spec 9153 2728 9154
= 1 2808
spec 56 112 1403
refl 2728
law 9158
subst 9156 2728 112 9157 9159
mp 9152 9155 9160
mp 9129 9151 9161
= 128 127
imp 9163 89
all 9164
imp 9165 89
= 289 356
imp 9167 89
all 9168
imp 9169 89
= 289 618
imp 9171 89
all 9172
imp 9173 89
= 9135 625
imp 9175 89
all 9176
imp 9177 89
imp 4835 9178
imp 9174 9179
= 289 620
imp 9181 89
all 9182
imp 9183 89
+ 2717 1
= 9185 1005
imp 9186 89
all 9187
imp 9188 89
imp 108 9189
imp 9184 9190
all 9191
= 9185 148
imp 9193 89
all 9194
imp 9195 89
imp 108 9196
imp 550 9197
all 9198
all 9199
spec 157 51 1403
spec 9200 168 9201
spec 9192 112 9202
spec 9180 112 9203
spec 293 17 1403
mp 9170 9204 9205
spec 92 112 1403
mp 9166 9206 9207
mp 9125 9162 9208
mp 9099 9120 9209
mp 9092 9095 9210
mp 517 1403 9211
* 1 9085
+ 9213 127
* 9214 238
+ 9215 5
= 9087 9216
spec 9057 9214 1403
s 527
* 9219 9053
+ 252 9220
* 1 9053
+ 9222 252
* 9223 485
+ 9224 17
= 9221 9225
s 8251
* 7659 569
+ 9228 5
* 9227 9229
+ 569 9230
* 1 9229
+ 9232 569
* 9233 7660
+ 9234 5
= 9231 9235
all 9236
s 8274
* 7690 17
+ 9239 5
* 9238 9240
+ 17 9241
* 1 9240
+ 9243 17
* 9244 7691
+ 9245 5
= 9242 9246
all 9247
all 9248
spec 512 237 1403
spec 9249 127 9250
spec 9237 5 9251
spec 9226 1 9252
mp 9217 9218 9253
intro 9254
mp 9059 9212 9255
intro 9256
mp 9062 1403 9257
= 8329 9067
imp 9259 89
all 9260
imp 9261 89
* 6839 1
= 9263 5
imp 9264 89
all 9265
imp 9266 89
+ 747 5
= 9268 6876
imp 9269 89
all 9270
imp 9271 89
imp 9272 89
imp 6875 9273
imp 9274 89
imp 9267 9275
imp 6883 9276
+ 9228 112
* 9001 9278
= 169 6885
imp 9280 89
all 9281
imp 9282 89
+ 6890 17
= 780 9284
imp 9285 89
all 9286
imp 9287 89
imp 9288 89
imp 9283 9289
imp 9290 89
* 6885 1
= 9292 5
imp 9293 89
all 9294
imp 9295 89
+ 780 5
= 9297 9284
imp 9298 89
all 9299
imp 9300 89
imp 9301 89
imp 9283 9302
imp 9303 89
imp 9296 9304
imp 9291 9305
all 9306
= 169 7432
imp 9308 89
all 9309
imp 9310 89
+ 7437 17
= 1264 9312
imp 9313 89
all 9314
imp 9315 89
imp 9316 89
imp 9311 9317
imp 9318 89
* 7432 1
= 9320 5
imp 9321 89
all 9322
imp 9323 89
+ 1264 5
= 9325 9312
imp 9326 89
all 9327
imp 9328 89
imp 9329 89
imp 9311 9330
imp 9331 89
imp 9324 9332
imp 9319 9333
all 9334
all 9335
= 1628 519
imp 9337 89
all 9338
imp 9339 89
imp 9340 89
imp 517 9341
imp 9342 89
+ 1628 5
= 9344 519
imp 9345 89
all 9346
imp 9347 89
imp 9348 89
imp 517 9349
imp 9350 89
imp 531 9351
imp 9343 9352
all 9353
all 9354
all 9355
spec 545 569 1403
spec 9356 252 9357
spec 9336 5 9358
spec 9307 1 9359
spec 9277 9279 9360
mp 585 9361 1403
= 8329 9064
imp 9363 89
all 9364
imp 9365 89
* 846 576
s 9367
* 9368 127
s 9369
= 9263 9370
imp 9371 89
all 9372
imp 9373 89
* 9370 5
= 9263 9375
imp 9376 89
all 9377
imp 9378 89
imp 9374 9379
= 9292 17
imp 9381 89
all 9382
imp 9383 89
= 9292 69
imp 9385 89
all 9386
imp 9387 89
imp 9384 9388
all 9389
spec 322 8998 1403
spec 9390 9001 9391
spec 9380 9278 9392
* 6 576
s 9394
* 9395 1
= 9396 9370
imp 9397 89
all 9398
imp 9399 89
imp 1672 9400
spec 9401 5 1403
mp 568 9402 1403
mp 9366 9393 9403
mp 9262 9362 9404
intro 9405
intro 9406
gen 9407
gen 9408
mp 9079 9258 9409
intro 9410
mp 9082 9088 9411
intro 9412
mp 9050 1403 9413
intro 9414
gen 9415
mp 9009 9032 9416
intro 9417
dne 9418
intro 9419
intro 9420
intro 9421
gen 9422
gen 9423
gen 9424
gen 9425
mp 609 8996 9426
intro 9427
mp 517 1403 1403
intro 9429
intro 9430
mp 525 1403 9431
intro 9432
dne 9433
mp 517 1403 9434
mp 523 1403 1403
intro 9436
intro 9437
mp 525 1403 9438
intro 9439
dne 9440
+ 569 17
= 9442 9033
imp 9443 89
all 9444
imp 9445 89
= 8251 17
imp 9447 89
all 9448
+ 576 112
+ 7696 127
= 9450 9451
imp 9452 89
all 9453
imp 9454 89
* 8 7660
+ 9456 112
= 9442 9457
spec 9453 8 1403
* 18 7691
+ 9460 127
= 4270 9461
* 5 7660
+ 9463 112
= 1 576
refl 569
law 9466
subst 9465 569 9464 1403 9467
* 17 7691
+ 9469 127
+ 9470 1
= 9471 9461
* 7691 5
= 1 9473
refl 8251
law 9475
subst 9474 8251 17 1403 9476
subst 4717 17 8251 9477 4725
+ 9470 9473
= 9479 1
* 127 252
* 1 9481
* 5 9481
+ 253 112
+ 9483 9484
+ 5 9485
+ 2904 9486
+ 9482 9487
+ 1 9488
= 1 9461
= 9461 1
+ 9483 253
+ 5 9492
+ 2904 9493
+ 9482 9494
+ 1 9495
+ 9496 112
* 252 569
* 5 9498
* 17 9498
+ 9500 4715
+ 17 9501
+ 894 9502
+ 9499 9503
+ 5 9504
+ 9505 127
= 9506 1
+ 9495 112
+ 1 9508
+ 9504 127
+ 5 9510
= 9511 8
= 9510 1
+ 9494 112
+ 9482 9514
+ 9503 127
+ 9499 9516
+ 9499 1
= 9517 9518
= 9516 1
+ 9493 112
+ 2904 9521
+ 9502 127
+ 894 9523
+ 894 1
= 9524 9525
= 9523 1
+ 9492 112
+ 5 9528
+ 9501 127
+ 17 9530
= 9531 25
+ 9501 1
+ 4715 1
+ 9500 9534
= 9533 9535
* 569 576
* 112 9537
+ 9538 5
+ 9539 1
+ 9538 8
= 9540 9541
all 9542
spec 23 9483 1403
spec 9543 253 9544
spec 9536 112 9545
refl 9529
law 9547
subst 9532 9528 9485 9546 9548
+ 9502 1
+ 17 9533
= 9550 9551
+ 112 8
= 159 9553
all 9554
spec 23 5 1403
spec 9555 9492 9556
spec 9552 112 9557
subst 9527 9529 9486 9549 9558
refl 9522
law 9560
subst 9526 9521 9486 9559 9561
+ 9503 1
+ 894 9550
= 9563 9564
* 17 576
+ 9566 5
+ 9567 1
+ 9566 8
= 9568 9569
all 9570
spec 23 2904 1403
spec 9571 9493 9572
spec 9565 112 9573
subst 9520 9522 9487 9562 9574
refl 9515
law 9576
subst 9519 9514 9487 9575 9577
+ 9504 1
+ 9499 9563
= 9579 9580
* 17 9537
+ 9582 5
+ 9583 1
+ 9582 8
= 9584 9585
all 9586
spec 23 9482 1403
spec 9587 9494 9588
spec 9581 112 9589
subst 9513 9515 9488 9578 9590
refl 9509
law 9592
subst 9512 9508 9488 9591 9593
+ 9505 1
+ 5 9579
= 9595 9596
spec 23 1 1403
spec 22 9495 9598
spec 9597 112 9599
subst 9507 9509 9489 9594 9600
= 9461 5652
= 9460 1
+ 9481 252
+ 51 9604
* 13 9605
+ 5 17
+ 9498 569
+ 51 9608
* 9607 9609
= 9610 1
+ 9482 2904
+ 1 9612
+ 9613 9493
+ 9499 894
+ 5 9615
+ 9616 9502
= 9617 1
+ 9612 9493
+ 1 9619
+ 9615 9502
+ 5 9621
= 9622 8
+ 9615 1
+ 9499 9525
= 9624 9625
spec 9587 2904 9588
spec 9626 9493 9627
refl 9620
law 9629
subst 9623 9619 9495 9628 9630
+ 9616 1
+ 5 9624
= 9632 9633
spec 22 9612 9598
spec 9634 9493 9635
subst 9618 9620 9496 9631 9636
* 1 9605
* 5 9605
+ 9638 9639
* 5 9609
* 17 9609
+ 9641 9642
= 9643 1
+ 9613 9639
+ 9616 9642
= 9646 9632
= 9642 1
* 5 51
* 5 9604
+ 9649 9650
* 17 51
* 17 9608
+ 9652 9653
= 9654 1
+ 5 9650
+ 17 9653
= 9657 25
+ 9498 1
* 17 9659
+ 9500 70
= 9660 9661
* 112 8
+ 148 311
= 9663 9664
all 9665
spec 74 5 1403
spec 9666 9481 9667
spec 9662 252 9668
refl 9656
law 9670
subst 9658 9650 9492 9669 9671
+ 1 9653
= 9654 9673
refl 9651
law 9675
subst 9674 9649 5 3954 9676
subst 9655 9656 9493 9672 9677
* 17 289
+ 9652 70
= 9679 9680
spec 9666 51 9667
spec 9681 9604 9682
subst 9648 9651 9493 9678 9683
refl 9645
law 9685
subst 9647 9639 9493 9684 9686
+ 1 9642
= 9643 9688
= 9641 1
* 1 9604
+ 52 9691
* 5 9608
+ 9649 9693
= 9694 1
+ 1 9691
+ 5 9693
= 9697 8
* 5 9659
+ 9499 59
= 9699 9700
spec 74 1 1403
spec 73 9481 9702
spec 9701 252 9703
refl 9696
law 9705
subst 9698 9691 9612 9704 9706
+ 1 9693
= 9694 9708
spec 53 1 1403
refl 9692
law 9711
subst 9709 52 1 9710 9712
subst 9695 9696 9613 9707 9713
* 5 289
+ 9649 59
= 9715 9716
spec 73 51 9702
spec 9717 9604 9718
subst 9690 9692 9613 9714 9719
refl 9640
law 9721
subst 9689 9638 9613 9720 9722
subst 9644 9645 9614 9687 9723
* 9607 1
+ 59 70
= 9725 9726
spec 80 1 1403
spec 79 5 9728
spec 9727 9605 9729
subst 9611 9640 9614 9724 9730
subst 9611 9614 9496 9637 9731
* 13 7660
* 9607 7691
= 9734 9725
= 7691 1
+ 9604 51
+ 9608 51
= 9738 1
+ 51 252
+ 9481 9740
+ 9498 289
+ 51 9659
= 9742 9743
+ 9537 8
+ 9537 1
+ 5 9746
= 9745 9747
all 9748
spec 34 9481 1403
spec 9749 51 9750
spec 9744 252 9751
+ 9481 4312
+ 569 51
+ 9498 9754
= 9755 9659
+ 1 569
= 1663 9757
spec 15 252 1403
spec 9758 51 9759
refl 9753
law 9761
subst 9756 4312 9740 9760 9762
+ 9608 1
+ 9498 1663
= 9764 9765
+ 9537 5
+ 9767 1
= 9768 9745
all 9769
spec 23 9481 1403
spec 9770 252 9771
spec 9766 51 9772
subst 9739 9753 9741 9763 9773
subst 9739 9741 9605 9752 9774
s 9604
= 1 9738
+ 9604 0
s 9778
+ 9608 0
s 9780
= 9781 193
add0 9604
law 9783
refl 9779
law 9785
subst 9782 9778 9604 9784 9786
addS 9604 0
law 9788
subst 9739 9779 9776 9787 9789
refl 9737
law 9791
subst 9777 9737 9776 9790 9792
= 7691 193
= 7690 1
* 4298 252
* 9740 569
= 9797 1
+ 252 9481
spec 9758 9481 9759
+ 9130 9481
* 51 569
+ 9802 9498
+ 1 9498
= 9803 9804
spec 56 252 1403
refl 9801
law 9807
subst 9805 9130 252 9806 9808
* 9740 1
+ 55 1317
= 9810 9811
spec 5645 127 5646
spec 9812 252 9813
subst 9798 9801 9799 9809 9814
subst 9798 9799 9604 9800 9815
= 7690 4045
= 620 1
= 1 4312
= 4312 1
= 3865 193
add0 127
law 9822
refl 5659
law 9824
subst 9821 5658 127 9823 9825
addS 127 0
law 9827
subst 9820 5659 618 9826 9828
refl 4310
law 9830
subst 9819 4310 618 9829 9831
subst 9818 4310 4298 4315 9832
refl 7659
law 9834
subst 9817 618 4298 9833 9835
subst 9795 9796 9604 9816 9836
refl 7660
law 9838
subst 9794 7659 9604 9837 9839
subst 9736 9776 9737 9793 9840
subst 9736 9737 9605 9775 9841
refl 9733
law 9843
subst 9735 7660 9605 9842 9844
= 9460 7696
spec 2752 1 2753
refl 9456
law 9848
subst 9846 8 13 9847 9849
subst 9603 9733 9606 9845 9850
subst 9603 9606 9496 9732 9851
refl 9457
law 9853
subst 9602 9456 9496 9852 9854
subst 9491 9497 9489 9601 9855
subst 9490 9457 9489 9856 9854
+ 9486 9613
+ 4715 127
+ 9500 9859
+ 17 9860
+ 9861 9616
= 9862 1
+ 2904 9485
+ 9482 9864
+ 1 9865
+ 5 9866
+ 894 9860
+ 9499 9868
+ 5 9869
+ 17 9870
= 9871 1
+ 5 9865
+ 1 9873
+ 17 9869
+ 5 9875
= 9876 8
= 9875 1
+ 5 9864
+ 9482 9879
+ 17 9868
+ 9499 9881
= 9882 9518
+ 17 9525
+ 894 25
= 9884 9885
+ 5 113
= 9553 9887
all 9888
spec 34 5 1403
spec 9889 2904 9890
spec 9886 9485 9891
refl 9880
law 9893
subst 9883 9879 9487 9892 9894
+ 17 9518
+ 9499 25
= 9896 9897
spec 9889 9482 9890
spec 9898 9864 9899
subst 9878 9880 9488 9895 9900
refl 9874
law 9902
subst 9877 9873 9488 9901 9903
spec 9889 1 9890
spec 32 9865 9905
subst 9872 9874 9489 9904 9906
+ 9485 9613
+ 5 9908
+ 9860 9616
+ 17 9910
= 9911 25
= 9910 1
+ 2904 9484
+ 9482 9914
+ 1 9915
+ 9483 9916
+ 894 9859
+ 9499 9918
+ 5 9919
+ 9500 9920
= 9921 1
+ 9483 9915
+ 1 9923
+ 9500 9919
+ 5 9925
= 9926 8
= 9925 1
+ 9483 9914
+ 9482 9929
+ 9500 9918
+ 9499 9931
= 9932 9518
+ 9500 9525
+ 9500 1
+ 894 9935
= 9934 9936
+ 9538 1
+ 5 9938
= 9541 9939
all 9940
spec 34 9483 1403
spec 9941 2904 9942
spec 9937 9484 9943
refl 9930
law 9945
subst 9933 9929 9864 9944 9946
+ 9500 9518
+ 9499 9935
= 9948 9949
spec 9941 9482 9942
spec 9950 9914 9951
subst 9928 9930 9865 9947 9952
refl 9924
law 9954
subst 9927 9923 9865 9953 9955
+ 9500 8
+ 5 9935
= 9957 9958
spec 9941 1 9942
spec 9959 9915 9960
subst 9922 9924 9866 9956 9961
+ 9484 9613
+ 9483 9963
+ 9859 9616
+ 9500 9965
= 9966 9935
= 9965 1
+ 2904 112
+ 9482 9969
+ 1 9970
+ 253 9971
+ 894 127
+ 9499 9973
+ 5 9974
+ 4715 9975
= 9976 1
+ 253 9970
+ 1 9978
+ 4715 9974
+ 5 9980
= 9981 8
= 9980 1
+ 253 9969
+ 9482 9984
+ 4715 9973
+ 9499 9986
= 9987 9518
+ 4715 9525
+ 894 9534
= 9989 9990
+ 5907 8
+ 5907 1
+ 5 9993
= 9992 9994
all 9995
spec 34 253 1403
spec 9996 2904 9997
spec 9991 112 9998
refl 9985
law 10000
subst 9988 9984 9914 9999 10001
+ 4715 9518
+ 9499 9534
= 10003 10004
spec 9996 9482 9997
spec 10005 9969 10006
subst 9983 9985 9915 10002 10007
refl 9979
law 10009
subst 9982 9978 9915 10008 10010
+ 4715 8
+ 5 9534
= 10012 10013
spec 9996 1 9997
spec 10014 9970 10015
subst 9977 9979 9916 10011 10016
+ 112 9613
+ 253 10018
+ 127 9616
+ 4715 10020
= 10021 9534
= 10020 1
+ 112 9612
+ 1 10024
+ 127 9615
+ 5 10026
= 10027 8
= 10026 1
+ 112 2904
+ 9482 10030
+ 127 894
+ 9499 10032
= 10033 9518
spec 5653 2904 5654
refl 10031
law 10036
subst 10034 10030 9969 10035 10037
+ 127 9518
+ 9499 128
= 10039 10040
+ 252 8
+ 5 1255
= 10042 10043
all 10044
spec 34 112 1403
spec 10045 9482 10046
spec 10041 2904 10047
subst 10029 10031 9970 10038 10048
refl 10025
law 10050
subst 10028 10024 9970 10049 10051
spec 10045 1 10046
spec 4305 9612 10053
subst 10023 10025 9971 10052 10054
refl 10019
law 10056
subst 10022 10018 9971 10055 10057
+ 9859 1
+ 4715 128
= 10059 10060
+ 5907 5
+ 10062 1
= 10063 9992
all 10064
spec 23 253 1403
spec 10065 112 10066
spec 10061 9613 10067
subst 9968 10019 9972 10058 10068
subst 9968 9972 9916 10017 10069
refl 9964
law 10071
subst 9967 9963 9916 10070 10072
+ 9860 1
+ 9500 10059
= 10074 10075
spec 9543 9484 9544
spec 10076 9613 10077
subst 9913 9964 9917 10073 10078
subst 9913 9917 9866 9962 10079
refl 9909
law 10081
subst 9912 9908 9866 10080 10082
+ 9861 1
+ 17 10074
= 10084 10085
spec 9555 9485 9556
spec 10086 9613 10087
subst 9863 9909 9867 10083 10088
subst 9863 9867 9489 9907 10089
+ 9486 8251
+ 9861 9473
= 10092 10084
= 9473 1
* 9605 1
* 9609 5
= 10096 1
* 9604 1
+ 55 10098
* 9608 5
+ 218 10100
= 10101 1
+ 1 10098
+ 5 10100
= 10104 8
= 10100 1
* 9481 1
+ 10107 1317
* 9498 5
+ 10109 2830
= 10110 1
+ 9482 1317
+ 9499 2830
= 10113 9518
= 1737 4045
spec 66 252 1403
spec 10115 1 10116
refl 10112
law 10118
subst 10114 1317 2904 10117 10119
+ 1 2830
= 10110 10121
= 10109 1
* 127 2904
* 252 894
= 10125 1
* 4176 252
* 253 1
* 5 1317
= 10128 10129
spec 85 127 4172
spec 10130 252 10131
* 1360 252
* 4187 569
= 10134 4045
spec 2905 1 2906
refl 10133
law 10137
subst 10135 1360 4176 10136 10138
= 1 10134
* 2830 1
* 569 59
= 10141 10142
all 10143
spec 86 127 1403
spec 10144 1 10145
spec 4190 252 10146
subst 10140 10133 10124 10147 10138
subst 10126 10133 10127 10139 10148
subst 10126 10127 9482 10132 10149
* 127 1317
* 252 2830
= 10152 1317
refl 10151
law 10154
subst 10153 1317 2904 10117 10155
* 9498 1
* 252 1737
= 10157 10158
spec 10144 252 10145
spec 10159 1 10160
subst 10123 10151 10124 10156 10161
subst 10123 10124 9482 10150 10162
refl 10108
law 10164
subst 10122 10107 9482 10163 10165
subst 10111 10112 9612 10120 10166
* 9608 1
+ 10157 1737
= 10168 10169
* 9767 1
* 9537 1
+ 10172 59
= 10171 10173
all 10174
spec 80 9481 1403
spec 10175 252 10176
spec 10170 1 10177
subst 10106 10108 9612 10167 10178
refl 10103
law 10180
subst 10105 10098 9612 10179 10181
+ 1 10100
= 10101 10183
spec 56 1 1403
refl 10099
law 10186
subst 10184 55 1 10185 10187
subst 10102 10103 9613 10182 10188
* 9609 1
+ 55 10168
= 10190 10191
spec 5645 9604 5646
spec 10192 1 10193
subst 10097 10099 9613 10189 10194
= 9473 64
subst 10196 7660 9605 9842 9476
subst 10094 10095 9613 10195 10197
refl 10091
law 10199
subst 10093 8251 9613 10198 10200
+ 1 9473
= 9479 10202
= 9470 1
= 9470 5652
= 9469 1
= 9469 70
refl 9463
law 10208
subst 10207 7660 9605 9842 10209
subst 10206 9639 9493 9684 10210
refl 9464
law 10212
subst 10205 9463 9493 10211 10213
subst 10204 9521 9486 9559 10214
+ 9464 8251
refl 10216
law 10217
subst 10203 9464 9486 10215 10218
subst 9480 10091 9858 10201 10219
subst 9480 9858 9489 10090 10220
subst 9480 9489 9457 9857 10221
subst 9472 8251 17 9478 10222
subst 9462 9464 569 9468 10223
mp 9458 9459 10224
intro 10225
mp 9455 1403 10226
intro 10227
gen 10228
mp 9449 1403 10229
intro 10230
dne 10231
mp 9446 1403 10232
intro 10233
gen 10234
mp 522 9441 10235
intro 10236
dne 10237
mp 536 9435 10238
intro 10239
intro 10240
intro 10241
gen 10242
gen 10243
gen 10244
gen 10245
gen 10246
mp 546 9428 10247
intro 10248
+ 3861 17
* 723 10250
+ 112 10251
= 10252 1
* 1 5471
* 17 112
* 1 10255
* 112 112
* 17 10257
* 1 10258
+ 17 10255
+ 5 10260
+ 10259 10261
+ 10256 10262
+ 10254 10263
+ 64 10264
* 5 10250
+ 10266 112
* 10267 618
+ 10268 17
= 1 10269
= 10269 1
+ 10259 10260
+ 10256 10272
+ 10254 10273
+ 64 10274
+ 10275 5
* 5 5476
* 112 127
* 5 10278
* 127 127
* 112 10280
* 5 10281
+ 112 10278
+ 10282 10283
+ 10279 10284
+ 10277 10285
+ 2204 10286
+ 10287 17
= 10288 1
+ 10274 5
+ 64 10290
+ 10286 17
+ 2204 10292
+ 2204 1
= 10293 10294
= 10292 1
+ 10273 5
+ 10254 10297
+ 10285 17
+ 10277 10299
+ 10277 1
= 10300 10301
= 10299 1
+ 10272 5
+ 10256 10304
+ 10284 17
+ 10279 10306
+ 10279 1
= 10307 10308
= 10306 1
+ 10260 5
+ 10259 10311
+ 10283 17
+ 10282 10313
+ 10282 1
= 10314 10315
= 10313 1
+ 5 10255
+ 17 10318
+ 112 25
+ 17 113
= 10320 10321
spec 4306 5 4307
spec 10322 10255 10323
+ 10255 5
+ 17 10325
+ 10278 17
+ 112 10327
= 10328 113
+ 10278 1
+ 1 10278
= 10330 10331
spec 15 10255 1403
spec 10332 5 10333
refl 10326
law 10335
subst 10329 10325 10318 10334 10336
+ 10283 1
+ 112 10330
= 10338 10339
spec 4325 10255 4326
spec 10340 5 10341
subst 10317 10326 10319 10337 10342
subst 10317 10319 10261 10324 10343
refl 10312
law 10345
subst 10316 10311 10261 10344 10346
+ 10284 1
+ 10282 10338
= 10348 10349
* 252 252
* 127 10351
* 17 10352
+ 10353 5
+ 10354 1
+ 10353 8
= 10355 10356
all 10357
spec 23 10259 1403
spec 10358 10260 10359
spec 10350 5 10360
subst 10310 10312 10262 10347 10361
refl 10305
law 10363
subst 10309 10304 10262 10362 10364
+ 10285 1
+ 10279 10348
= 10366 10367
* 17 9481
+ 10369 5
+ 10370 1
+ 10369 8
= 10371 10372
all 10373
spec 23 10256 1403
spec 10374 10272 10375
spec 10368 5 10376
subst 10303 10305 10263 10365 10377
refl 10298
law 10379
subst 10302 10297 10263 10378 10380
+ 10286 1
+ 10277 10366
= 10382 10383
* 17 854
+ 10385 5
+ 10386 1
+ 10385 8
= 10387 10388
all 10389
spec 23 10254 1403
spec 10390 10273 10391
spec 10384 5 10392
subst 10296 10298 10264 10381 10393
refl 10291
law 10395
subst 10295 10290 10264 10394 10396
+ 10287 1
+ 2204 10382
= 10398 10399
+ 10325 1
+ 10255 8
= 10401 10402
all 10403
spec 23 64 1403
spec 10404 10274 10405
spec 10400 5 10406
subst 10289 10291 10265 10397 10407
= 10269 42
= 10268 1
+ 10256 17
+ 64 10411
* 10412 4244
+ 10279 112
+ 2204 10414
* 10415 4298
= 10416 1
+ 64 10254
+ 10418 10273
+ 2204 10277
+ 10420 1
+ 2204 10301
= 10421 10422
spec 10404 10254 10405
spec 10423 10273 10424
* 64 4244
* 10411 4244
+ 10426 10427
* 2204 4298
* 10414 4298
+ 10429 10430
= 10431 1
+ 10418 10427
+ 10420 10430
= 10434 10421
= 10430 1
+ 10256 10259
+ 10437 10260
+ 10279 10282
+ 10439 1
+ 10279 10315
= 10440 10441
spec 10374 10259 10375
spec 10442 10260 10443
* 10256 4244
* 17 4244
+ 10445 10446
* 10279 4298
* 112 4298
+ 10448 10449
= 10450 1
+ 10437 10446
+ 10439 10449
= 10453 10440
= 10449 1
+ 9652 10255
* 112 51
+ 10457 10278
= 10458 10331
spec 53 17 1403
refl 10456
law 10461
subst 10459 9652 17 10460 10462
* 112 289
+ 10457 311
= 10464 10465
* 127 8
+ 2822 1360
= 10467 10468
all 10469
spec 74 17 1403
spec 10470 51 10471
spec 10466 112 10472
subst 10455 10456 10260 10463 10473
refl 10452
law 10475
subst 10454 10446 10260 10474 10476
+ 1 10449
= 10450 10478
= 10448 1
* 10256 51
* 10256 112
+ 10481 10482
* 10279 51
* 10279 127
+ 10484 10485
= 10486 1
+ 10256 10482
+ 10279 10485
= 10489 10308
= 10485 1
* 10255 112
* 1 10492
* 10278 127
* 5 10494
= 10495 59
* 10278 1
* 112 1360
= 10497 10498
all 4186
spec 86 17 1403
spec 10500 112 10501
spec 10499 112 10502
refl 10493
law 10504
subst 10496 10492 10258 10503 10505
* 10279 1
* 5 10497
= 10507 10508
spec 85 10255 4172
spec 10509 112 10510
subst 10491 10493 10259 10506 10511
refl 10488
law 10513
subst 10490 10482 10259 10512 10514
+ 1 10485
= 10486 10516
spec 53 10256 1403
refl 10483
law 10519
subst 10517 10481 10256 10518 10520
subst 10487 10488 10437 10515 10521
* 10279 289
+ 10484 10507
= 10523 10524
* 10369 8
* 10369 5
* 10369 1
+ 10527 10528
= 10526 10529
all 10530
spec 74 10256 1403
spec 10531 51 10532
spec 10525 112 10533
subst 10480 10483 10437 10522 10534
refl 10447
law 10536
subst 10479 10445 10437 10535 10537
subst 10451 10452 10438 10477 10538
* 10414 1
+ 10507 311
= 10540 10541
* 10370 1
+ 10528 59
= 10543 10544
all 10545
spec 80 10256 1403
spec 10546 17 10547
spec 10542 4244 10548
subst 10436 10447 10438 10539 10549
subst 10436 10438 10273 10444 10550
refl 10433
law 10552
subst 10435 10427 10273 10551 10553
+ 1 10430
= 10431 10555
= 10429 1
* 64 51
* 64 112
+ 10558 10559
* 2204 51
* 2204 127
+ 10561 10562
= 10563 1
+ 64 10559
+ 2204 10562
= 10566 10294
* 2204 1
* 5 70
= 10568 10569
spec 85 5 4172
spec 10570 112 10571
refl 10565
law 10573
subst 10567 10559 10254 10572 10574
+ 1 10562
= 10563 10576
spec 53 64 1403
refl 10560
law 10579
subst 10577 10558 64 10578 10580
subst 10564 10565 10418 10575 10581
* 2204 289
+ 10561 10568
= 10583 10584
* 10255 8
* 10255 5
* 10255 1
+ 10587 10588
= 10586 10589
all 10590
spec 74 64 1403
spec 10591 51 10592
spec 10585 112 10593
subst 10557 10560 10418 10582 10594
refl 10428
law 10596
subst 10556 10426 10418 10595 10597
subst 10432 10433 10419 10554 10598
* 10415 1
+ 10568 10540
= 10600 10601
* 10325 1
+ 10588 59
= 10603 10604
all 10605
spec 80 64 1403
spec 10606 10411 10607
spec 10602 4244 10608
subst 10417 10428 10419 10599 10609
subst 10417 10419 10275 10425 10610
* 10412 356
* 10415 618
= 10613 10600
refl 10612
law 10615
subst 10614 356 4244 5672 10616
* 1 618
= 10268 10618
= 10267 1
+ 64 10256
+ 10621 17
+ 2204 10279
+ 10623 1
+ 2204 10308
= 10624 10625
spec 10404 10256 10405
spec 10626 17 10627
= 10267 4270
= 10266 1
* 1 10318
* 5 25
+ 2204 59
= 10632 10633
spec 73 5 9702
spec 10634 10255 10635
= 10266 59
= 10250 1
= 10250 42
spec 4177 17 4178
refl 502
law 10641
subst 10639 406 10255 10640 10642
subst 10638 10325 10318 10334 10643
refl 505
law 10645
subst 10637 502 10318 10644 10646
subst 10630 10631 10621 10636 10647
refl 506
law 10649
subst 10629 505 10621 10648 10650
subst 10620 10622 10412 10628 10651
refl 507
law 10653
subst 10619 506 10412 10652 10654
subst 10410 10612 10413 10617 10655
subst 10410 10413 10275 10611 10656
refl 508
law 10658
subst 10409 507 10275 10657 10659
subst 10271 10276 10265 10408 10660
subst 10270 508 10265 10661 10659
+ 10259 10318
+ 10256 10663
+ 10254 10664
+ 64 10665
+ 17 10666
+ 17 10278
+ 10282 10668
+ 10279 10669
+ 10277 10670
+ 2204 10671
+ 112 10672
= 10673 1
+ 17 10665
+ 64 10675
+ 112 10671
+ 2204 10677
= 10678 10294
= 10677 1
+ 17 10664
+ 10254 10681
+ 112 10670
+ 10277 10683
= 10684 10301
= 10683 1
+ 17 10663
+ 10256 10687
+ 112 10669
+ 10279 10689
= 10690 10308
= 10689 1
+ 10259 10319
+ 112 10668
+ 10282 10694
= 10695 10315
refl 10693
law 10697
subst 10696 10319 10261 10324 10698
+ 112 10315
+ 10282 113
= 10700 10701
spec 4306 10259 4307
spec 10702 10318 10703
subst 10692 10693 10262 10699 10704
refl 10688
law 10706
subst 10691 10687 10262 10705 10707
+ 112 10308
+ 10279 113
= 10709 10710
spec 4306 10256 4307
spec 10711 10663 10712
subst 10686 10688 10263 10708 10713
refl 10682
law 10715
subst 10685 10681 10263 10714 10716
+ 112 10301
+ 10277 113
= 10718 10719
spec 4306 10254 4307
spec 10720 10664 10721
subst 10680 10682 10264 10717 10722
refl 10676
law 10724
subst 10679 10675 10264 10723 10725
+ 112 10294
+ 2204 113
= 10727 10728
spec 4306 64 4307
spec 10729 10665 10730
subst 10674 10676 10265 10726 10731
= 10252 113
= 10251 1
+ 1 1032
+ 51 10735
* 10736 10318
+ 5 2713
+ 51 10738
* 10739 10668
= 10740 1
+ 10254 10437
+ 64 10742
+ 10318 10743
+ 10277 10439
+ 2204 10745
+ 10668 10746
= 10747 1
+ 10259 10255
+ 10256 10749
+ 10254 10750
+ 64 10751
+ 5 10752
+ 10282 10278
+ 10279 10754
+ 10277 10755
+ 2204 10756
+ 17 10757
= 10758 1
+ 5 10751
+ 64 10760
+ 17 10756
+ 2204 10762
= 10763 10294
= 10762 1
+ 5 10750
+ 10254 10766
+ 17 10755
+ 10277 10768
= 10769 10301
= 10768 1
+ 5 10749
+ 10256 10772
+ 17 10754
+ 10279 10774
= 10775 10308
+ 17 10315
+ 10282 25
= 10777 10778
spec 9889 10259 9890
spec 10779 10255 10780
refl 10773
law 10782
subst 10776 10772 10663 10781 10783
+ 17 10308
+ 10279 25
= 10785 10786
spec 9889 10256 9890
spec 10787 10749 10788
subst 10771 10773 10664 10784 10789
refl 10767
law 10791
subst 10770 10766 10664 10790 10792
+ 17 10301
+ 10277 25
= 10794 10795
spec 9889 10254 9890
spec 10796 10750 10797
subst 10765 10767 10665 10793 10798
refl 10761
law 10800
subst 10764 10760 10665 10799 10801
+ 17 10294
+ 2204 25
= 10803 10804
spec 9889 64 9890
spec 10805 10751 10806
subst 10759 10761 10666 10802 10807
+ 10255 10743
+ 5 10809
+ 10278 10746
+ 17 10811
= 10812 25
= 10811 1
+ 10255 10742
+ 64 10815
+ 10278 10745
+ 2204 10817
= 10818 10294
= 10817 1
+ 10255 10437
+ 10254 10821
+ 10278 10439
+ 10277 10823
= 10824 10301
= 10823 1
+ 10255 10259
+ 10256 10827
+ 10278 10282
+ 10279 10829
= 10830 10308
spec 10332 10259 10333
refl 10828
law 10833
subst 10831 10827 10749 10832 10834
+ 10278 10308
+ 10279 10330
= 10836 10837
+ 9481 8
+ 9481 1
+ 5 10840
= 10839 10841
all 10842
spec 34 10255 1403
spec 10843 10256 10844
spec 10838 10259 10845
subst 10826 10828 10750 10835 10846
refl 10822
law 10848
subst 10825 10821 10750 10847 10849
+ 10278 10301
+ 10277 10330
= 10851 10852
spec 10843 10254 10844
spec 10853 10437 10854
subst 10820 10822 10751 10850 10855
refl 10816
law 10857
subst 10819 10815 10751 10856 10858
+ 10278 10294
+ 2204 10330
= 10860 10861
spec 10843 64 10844
spec 10862 10742 10863
subst 10814 10816 10752 10859 10864
refl 10810
law 10866
subst 10813 10809 10752 10865 10867
+ 10668 1
+ 17 10330
= 10869 10870
spec 9555 10255 9556
spec 10871 10743 10872
subst 10748 10810 10753 10868 10873
subst 10748 10753 10666 10808 10874
* 51 10318
* 10735 10318
+ 10876 10877
* 51 10668
* 10738 10668
+ 10879 10880
= 10881 1
+ 10318 10877
+ 10668 10880
= 10884 10869
= 10880 1
+ 10254 10259
+ 10621 10887
+ 10277 10282
+ 10623 10889
= 10890 1
+ 10256 10887
+ 64 10892
+ 10279 10889
+ 2204 10894
= 10895 10294
+ 10279 10301
+ 10277 10308
= 10897 10898
+ 10369 1
+ 5 10900
= 10372 10901
all 10902
spec 34 10256 1403
spec 10903 10254 10904
spec 10899 10259 10905
refl 10893
law 10907
subst 10896 10892 10742 10906 10908
spec 10626 10887 10627
subst 10891 10893 10743 10909 10910
* 1032 10318
+ 10631 10912
* 5 10668
* 2713 10668
+ 10914 10915
= 10916 1
+ 10621 10912
+ 10623 10915
= 10919 10624
= 10915 1
* 1032 5
* 1032 10255
+ 10922 10923
* 2713 17
* 2713 10278
+ 10925 10926
= 10927 1
+ 10254 10923
+ 10277 10926
= 10930 10301
= 10926 1
* 112 10255
* 1 10933
* 127 10278
* 5 10935
= 10936 59
= 10935 1
* 406 112
* 3861 127
= 10940 4176
refl 10939
law 10942
subst 10941 406 10255 10640 10943
= 1 10940
* 3861 1
* 127 311
= 10946 10947
spec 4191 17 4192
spec 10948 112 10949
subst 10945 10939 10933 10950 10943
subst 10938 10939 10492 10944 10951
subst 10938 10492 10258 10503 10952
refl 10934
law 10954
subst 10937 10933 10258 10953 10955
spec 4171 10255 4173
subst 10932 10934 10259 10956 10957
refl 10929
law 10959
subst 10931 10923 10259 10958 10960
+ 1 10926
= 10927 10962
= 10925 1
* 1 148
* 5 146
= 10966 59
refl 10965
law 10968
subst 10967 148 5471 5484 10969
spec 4171 5 4173
subst 10964 10965 10254 10970 10971
refl 10924
law 10973
subst 10963 10922 10254 10972 10974
subst 10928 10929 10887 10961 10975
* 2713 25
+ 10925 4169
= 10977 10978
* 2690 8
* 2690 5
* 2690 1
+ 10981 10982
= 10980 10983
all 10984
spec 74 1032 1403
spec 10985 5 10986
spec 10979 10255 10987
subst 10921 10924 10887 10976 10988
refl 10918
law 10990
subst 10920 10912 10887 10989 10991
+ 1 10915
= 10916 10993
refl 10913
law 10995
subst 10994 10631 10621 10636 10996
subst 10917 10918 10888 10992 10997
* 10738 1
+ 59 4169
= 10999 11000
spec 79 1032 9728
spec 11001 10318 11002
subst 10886 10913 10888 10998 11003
subst 10886 10888 10743 10911 11004
refl 10883
law 11006
subst 10885 10877 10743 11005 11007
+ 1 10880
= 10881 11009
= 10879 1
* 51 10255
+ 218 11012
* 51 10278
+ 2717 11014
= 11015 1
+ 5 11012
+ 17 11014
= 11018 25
spec 56 10255 1403
refl 11017
law 11021
subst 11019 11012 10255 11020 11022
+ 1 11014
= 11015 11024
refl 11013
law 11026
subst 11025 218 5 2775 11027
subst 11016 11017 10318 11023 11028
* 51 25
+ 2717 55
= 11030 11031
* 51 8
+ 218 55
= 11033 11034
all 11035
spec 74 51 1403
spec 11036 5 11037
spec 11032 10255 11038
subst 11011 11013 10318 11029 11039
refl 10878
law 11041
subst 11010 10876 10318 11040 11042
subst 10882 10883 10744 11008 11043
* 10739 1
+ 55 10999
= 11045 11046
spec 5645 10735 5646
spec 11047 10318 11048
subst 10741 10878 10744 11044 11049
subst 10741 10744 10666 10875 11050
* 10736 502
* 10739 10250
= 11053 11045
refl 11052
law 11055
subst 11054 502 10318 10644 11056
* 1 10250
= 10251 11058
= 723 1
+ 10735 51
+ 10738 51
= 11062 1
+ 51 1032
+ 1 11064
+ 5 289
+ 51 8
= 11066 11067
spec 34 1 1403
spec 33 51 11069
spec 11068 1032 11070
+ 1032 51
+ 1 11072
+ 2713 51
+ 5 11074
= 11075 8
+ 2713 1
+ 1 2713
= 11077 11078
spec 15 1032 1403
spec 11079 51 11080
refl 11073
law 11082
subst 11076 11072 11064 11081 11083
+ 10738 1
+ 5 11077
= 11085 11086
spec 22 1032 9598
spec 11087 51 11088
subst 11063 11073 11065 11084 11089
subst 11063 11065 10736 11071 11090
s 10735
= 1 11062
+ 10735 0
s 11094
+ 10738 0
s 11096
= 11097 193
add0 10735
law 11099
refl 11095
law 11101
subst 11098 11094 10735 11100 11102
addS 10735 0
law 11104
subst 11063 11095 11092 11103 11105
refl 11061
law 11107
subst 11093 11061 11092 11106 11108
= 723 193
= 625 1
* 4244 1
* 4298 5
= 11113 1
+ 55 311
+ 218 2822
= 11116 1
+ 1 311
+ 5 2822
= 11119 8
refl 11118
law 11121
subst 11120 311 1032 4179 11122
+ 1 2822
= 11116 11124
refl 11115
law 11126
subst 11125 55 1 10185 11127
subst 11117 11118 10735 11123 11128
spec 5641 1 5647
subst 11114 11115 10735 11129 11130
= 625 64
refl 361
law 11133
subst 11132 356 4244 5672 11134
subst 11111 11112 10735 11131 11135
refl 501
law 11137
subst 11110 361 10735 11136 11138
subst 11060 11092 11061 11109 11139
subst 11060 11061 10736 11091 11140
refl 503
law 11142
subst 11059 501 10736 11141 11143
subst 10734 11052 10737 11057 11144
subst 10734 10737 10666 11051 11145
refl 504
law 11147
subst 10733 503 10666 11146 11148
subst 10253 10667 10265 10732 11149
subst 10253 10265 508 10662 11150
gen 11151
gen 11152
gen 11153
gen 11154
mp 513 10249 11155
intro 11156
imp 480 9005
all 11158
imp 11159 89
all 11160
imp 11161 89
imp 204 11162
all 11163
spec 11163 1 1403
spec 92 1 1403
mp 92 11165 11166
intro 11167
imp 360 9005
all 11169
imp 11170 89
all 11171
imp 11172 89
imp 436 11173
imp 11163 11174
all 11175
= 7 0
imp 11177 89
all 11178
imp 11179 89
imp 11180 491
all 11181
imp 11182 89
all 11183
imp 11184 89
imp 97 11185
ind 11163
* 6 112
s 11188
* 11189 1
* 238 0
s 11191
= 11190 11192
imp 11193 89
all 11194
imp 11195 89
imp 11180 11196
all 11197
spec 11183 0 1403
spec 181 1 1403
imp 97 186
imp 236 11201
= 722 17
imp 11203 89
all 11204
imp 11205 89
imp 108 1601
imp 11206 11207
all 11208
spec 125 193 1403
spec 11209 0 11210
spec 11202 1 11211
mp 11180 11212 1403
mp 97 11213 4850
mp 180 11200 11214
intro 11215
dne 11216
intro 11217
gen 11218
mp 11198 11199 11219
intro 11220
intro 11221
mp 11186 11187 11222
spec 8210 5 8211
mp 102 11224 8213
mp 436 11225 1403
mp 204 1403 11226
= 7 618
imp 11228 89
all 11229
imp 11230 89
* 7691 17
s 11232
= 9015 11233
imp 11234 89
all 11235
imp 11236 89
imp 11231 11237
all 11238
imp 11239 89
all 11240
imp 11241 89
* 441 5
= 11243 9227
imp 11244 89
all 11245
imp 11246 89
imp 11247 89
all 11248
= 113 112
imp 11250 89
all 11251
imp 11252 89
* 571 5
= 11254 9238
imp 11255 89
all 11256
imp 11257 89
imp 11258 89
all 11259
imp 11260 89
imp 1407 11261
imp 9166 11262
imp 7689 11263
imp 1223 11264
imp 7253 7735
imp 302 11266
all 11267
* 742 5
s 9263
= 11269 11270
imp 11271 89
all 11272
imp 11273 89
imp 11274 89
all 11275
imp 11276 89
imp 436 11277
imp 7816 11278
imp 11268 11279
imp 2942 11280
all 11281
= 59 747
imp 11283 89
all 11284
imp 11285 89
imp 421 11286
imp 302 11287
all 11288
* 775 5
* 6959 1
s 11291
= 11290 11292
imp 11293 89
all 11294
imp 11295 89
imp 11296 89
all 11297
imp 11298 89
imp 436 11299
imp 432 11300
imp 11289 11301
imp 2981 11302
all 11303
all 11304
spec 457 112 1403
spec 11305 17 11306
spec 11282 17 11307
spec 11265 5 11308
mp 417 11309 1403
mp 428 11310 1403
spec 92 17 1403
mp 11253 11311 11312
mp 797 11313 1403
= 7 620
imp 11315 89
all 11316
imp 11317 89
* 9368 17
s 11319
= 9396 11320
imp 11321 89
all 11322
imp 11323 89
imp 11318 11324
all 11325
imp 11326 89
all 11327
imp 11328 89
= 7 846
imp 11330 89
all 11331
imp 11332 89
* 7960 1
* 7991 17
s 11335
= 11334 11336
imp 11337 89
all 11338
imp 11339 89
imp 11333 11340
all 11341
imp 11342 89
all 11343
imp 11344 89
* 127 11320
+ 11346 17
* 9368 11347
s 11348
= 9396 11349
imp 11350 89
all 11351
imp 11352 89
imp 11318 11353
all 11354
* 17 9227
+ 11356 1
spec 11343 11357 1403
* 775 1
= 11359 5
imp 11360 89
all 11361
imp 11362 89
s 9473
* 9064 11364
* 112 11364
+ 11366 5
* 7691 11367
s 11368
= 1 11349
* 9368 1
s 11371
* 127 11372
+ 11373 1
* 9368 11374
s 11375
* 9370 11372
= 11376 11377
* 7991 1
s 11379
* 5 11380
+ 11381 1
* 7991 11382
s 11383
* 7991 5
s 11385
* 11386 11380
= 11384 11387
all 11388
spec 468 7691 1403
spec 11389 112 11390
spec 11378 5 11391
refl 11369
law 11393
subst 11370 11369 11365 11392 11394
= 1 127
imp 11396 89
* 9370 11320
= 9396 11398
imp 11399 89
all 11400
imp 11401 89
* 7991 252
s 11403
= 11359 11404
imp 11405 89
all 11406
imp 11407 89
* 11404 5
= 11359 11409
imp 11410 89
all 11411
imp 11412 89
imp 11408 11413
= 9320 17
imp 11415 89
all 11416
imp 11417 89
= 9320 69
imp 11419 89
all 11420
imp 11421 89
imp 11418 11422
all 11423
* 193 569
s 11425
spec 322 11426 1403
spec 11424 9064 11427
spec 11414 11364 11428
= 7 252
imp 11430 89
all 11431
imp 11432 89
= 11334 11404
imp 11434 89
all 11435
imp 11436 89
imp 1672 11437
spec 11438 1 1403
spec 209 127 8954
spec 325 1 1403
spec 324 127 11441
mp 11318 11442 1403
mp 7102 11440 11443
mp 11397 11444 1403
mp 11433 11439 11445
mp 9400 11429 11446
mp 11402 1403 11447
intro 11448
* 7991 112
s 11450
* 11404 11451
= 11334 11452
imp 11453 89
all 11454
imp 11455 89
subst 1408 1 127 1403 1457
* 846 747
s 11458
* 11459 1
= 11460 5
imp 11461 89
all 11462
imp 11463 89
* 11364 9064
= 1 11398
* 9370 1
* 1 9370
= 11467 11468
spec 66 9064 1403
spec 11469 11364 11470
refl 11365
law 11472
subst 11466 11365 11465 11471 11473
* 6929 1
= 11475 11320
imp 11476 89
all 11477
imp 11478 89
= 11460 11451
imp 11480 89
all 11481
imp 11482 89
* 11451 5
= 11460 11484
imp 11485 89
all 11486
imp 11487 89
imp 11483 11488
* 1698 780
s 11490
* 11491 1
= 11492 17
imp 11493 89
all 11494
imp 11495 89
= 11492 69
imp 11497 89
all 11498
imp 11499 89
imp 11496 11500
all 11501
spec 322 6900 1403
spec 11502 11364 11503
spec 11489 9064 11504
* 6900 17
= 11506 11364
spec 11477 17 1403
mp 11507 11508 1403
intro 11509
mp 11479 11505 11510
subst 11464 11465 11365 11474 11511
subst 11456 127 1 11457 11512
mp 11402 1403 11513
intro 11514
mp 11397 11449 11515
intro 11516
dne 11517
subst 11363 11365 11369 11395 11518
intro 11519
gen 11520
mp 11355 11358 11521
intro 11522
mp 11345 1403 11523
intro 11524
gen 11525
mp 11246 1403 11526
intro 11527
dne 11528
mp 11329 1403 11529
intro 11530
gen 11531
mp 11249 11314 11532
intro 11533
dne 11534
mp 11242 1403 11535
intro 11536
gen 11537
mp 11161 11227 11538
intro 11539
dne 11540
intro 11541
intro 11542
gen 11543
mp 11176 11223 11544
mp 11164 11168 11545
intro 11546
intro 11547
gen 11548
gen 11549
mp 500 11157 11550
intro 11551
* 17 5437
+ 11553 5
* 112 11554
s 11555
= 11556 1
* 17 17
* 5 11558
* 1 11559
+ 1308 2204
+ 11560 11561
+ 51 11562
s 406
* 11564 5437
= 1 11565
= 11565 1
+ 51 2204
+ 51 1308
* 11568 11569
+ 51 10255
* 11571 5472
= 11572 1
+ 11560 2204
+ 11569 11574
* 5 10258
+ 11576 10255
+ 5472 11577
= 11578 1
+ 1308 11574
+ 51 11580
+ 5471 11577
+ 51 11582
= 11583 289
+ 11576 1
+ 5471 11585
+ 5471 1
+ 11576 11587
= 11586 11588
+ 5476 8
+ 5 5477
= 11590 11591
all 11592
spec 34 1308 1403
spec 11593 11560 11594
spec 11589 2204 11595
refl 11581
law 11597
subst 11584 11580 11562 11596 11598
+ 5472 1
+ 51 11587
= 11600 11601
+ 2748 1
= 11603 11067
all 11604
spec 23 51 1403
spec 11605 1308 11606
spec 11602 11574 11607
subst 11579 11581 11563 11599 11608
* 51 11569
* 2204 11569
+ 11610 11611
* 51 5472
* 10255 5472
+ 11613 11614
= 11615 1
+ 11569 11611
+ 5472 11614
= 11618 11600
= 11614 1
+ 2204 11560
+ 10255 1
+ 1 10255
= 11622 11623
spec 15 2204 1403
spec 11624 11560 11625
* 2204 1308
+ 10561 11627
* 10255 51
* 10255 5471
+ 11629 11630
= 11631 1
+ 2204 11627
+ 10255 11630
= 11634 11622
= 11630 1
* 1 11558
* 5 11637
* 5 10257
* 17 11639
= 11640 1
* 64 11558
spec 10570 11558 10571
* 59 11558
* 69 10257
* 1 10257
= 11645 11646
= 70 1308
spec 66 5 1403
spec 11648 1 11649
refl 11644
law 11651
subst 11647 59 64 11650 11652
= 1 11645
* 148 1
* 112 59
= 11655 11656
all 11657
spec 86 5 1403
spec 11658 1 11659
spec 84 11558 11660
subst 11654 11644 11638 11661 11652
subst 11641 11644 11642 11653 11662
subst 11641 11642 11560 11643 11663
* 17 1308
* 5 11665
* 112 5471
* 17 11667
= 11668 70
= 11667 1
* 1308 17
* 5471 1
* 5 311
= 11672 11673
spec 85 17 4172
spec 11674 17 11675
* 70 17
* 148 112
= 11678 1032
= 311 1032
spec 66 17 1403
spec 11680 1 11681
refl 11677
law 11683
subst 11679 70 1308 11682 11684
= 1 11678
spec 10500 1 10501
spec 11657 17 11687
subst 11686 11677 11665 11688 11684
subst 11670 11677 11671 11685 11689
subst 11670 11671 11637 11676 11690
refl 11666
law 11692
subst 11669 11665 11637 11691 11693
* 17 311
= 10588 11695
spec 11658 17 11659
spec 11696 1308 11697
subst 11636 11666 11638 11694 11698
subst 11636 11638 11560 11664 11699
refl 11633
law 11701
subst 11635 11627 11560 11700 11702
+ 1 11630
= 11631 11704
spec 53 2204 1403
refl 11628
law 11707
subst 11705 10561 2204 11706 11708
subst 11632 11633 11621 11703 11709
* 10255 289
+ 11629 10588
= 11711 11712
* 10278 8
* 10278 5
+ 11715 10497
= 11714 11716
all 11717
spec 74 2204 1403
spec 11718 51 11719
spec 11713 1308 11720
subst 11620 11628 11621 11710 11721
subst 11620 11621 11574 11626 11722
refl 11617
law 11724
subst 11619 11611 11574 11723 11725
+ 1 11614
= 11615 11727
= 11613 1
* 51 51
* 51 1308
+ 11730 11731
* 51 5471
+ 11730 11733
= 11734 1
+ 51 11731
+ 51 11733
= 11737 289
spec 56 1308 1403
refl 11736
law 11740
subst 11738 11731 1308 11739 11741
+ 1 11733
= 11734 11743
spec 56 51 1403
refl 11732
law 11746
subst 11744 11730 51 11745 11747
subst 11735 11736 11569 11742 11748
* 51 289
+ 11730 55
= 11750 11751
spec 11036 51 11037
spec 11752 1308 11753
subst 11729 11732 11569 11749 11754
refl 11612
law 11756
subst 11728 11610 11569 11755 11757
subst 11616 11617 11575 11726 11758
* 11571 1
+ 55 10588
= 11760 11761
spec 5645 2204 5646
spec 11762 11569 11763
subst 11573 11612 11575 11759 11764
subst 11573 11575 11563 11609 11765
* 11568 459
* 11571 5437
= 11768 11760
= 5437 1
+ 1308 51
+ 1 5471
= 11587 11772
spec 15 1308 1403
spec 11773 51 11774
s 1308
= 1 5475
= 5475 1
+ 1308 0
s 11779
= 5495 193
add0 1308
law 11782
refl 11780
law 11784
subst 11781 11779 1308 11783 11785
addS 1308 0
law 11787
subst 11778 11780 11776 11786 11788
refl 11771
law 11790
subst 11777 11771 11776 11789 11791
= 5437 193
refl 459
law 11794
subst 11793 70 1308 11682 11795
subst 11770 11776 11771 11792 11796
subst 11770 11771 11569 11775 11797
refl 11767
law 11799
subst 11769 459 11569 11798 11800
* 1 5437
= 11565 11802
= 11564 1
+ 2204 51
spec 11624 51 11625
s 2204
+ 10255 51
= 1 11808
= 11808 1
+ 2204 0
s 11811
+ 10255 0
s 11813
= 11814 193
add0 2204
law 11816
refl 11812
law 11818
subst 11815 11811 2204 11817 11819
addS 2204 0
law 11821
subst 11810 11812 11807 11820 11822
refl 11805
law 11824
subst 11809 11805 11807 11823 11825
= 11564 193
spec 11680 5 11681
refl 464
law 11829
subst 11827 69 2204 11828 11830
subst 11804 11807 11805 11826 11831
subst 11804 11805 11568 11806 11832
refl 465
law 11834
subst 11803 464 11568 11833 11835
subst 11567 11767 11570 11801 11836
subst 11567 11570 11563 11766 11837
subst 11566 465 11563 11838 11835
+ 11562 51
+ 5471 10255
+ 11576 11841
+ 11842 51
= 11843 1
+ 51 11561
+ 11560 11845
+ 11576 289
+ 51 11585
= 11847 11848
* 17 10281
+ 11850 8
+ 11850 1
+ 5 11852
= 11851 11853
all 11854
spec 34 11560 1403
spec 11855 51 11856
spec 11849 11561 11857
+ 11561 51
+ 11560 11859
+ 11841 51
+ 11576 11861
= 11862 11585
= 11861 1
+ 1308 11568
+ 5471 289
= 11866 11601
spec 11593 51 11594
spec 11867 2204 11868
+ 1308 11805
+ 5471 11808
= 11871 11587
refl 11870
law 11873
subst 11872 11805 11568 11806 11874
+ 11841 1
+ 5471 11622
= 11876 11877
+ 5476 5
+ 11879 1
= 11880 11590
all 11881
spec 23 1308 1403
spec 11882 2204 11883
spec 11878 51 11884
subst 11864 11870 11865 11875 11885
subst 11864 11865 11845 11869 11886
refl 11860
law 11888
subst 11863 11859 11845 11887 11889
+ 11842 1
+ 11576 11876
= 11891 11892
+ 11850 5
+ 11894 1
= 11895 11851
all 11896
spec 23 11560 1403
spec 11897 11561 11898
spec 11893 51 11899
subst 11844 11860 11846 11890 11900
subst 11844 11846 11563 11858 11901
s 11562
= 1 11843
+ 11562 0
s 11905
+ 11842 0
s 11907
= 11908 193
add0 11562
law 11910
refl 11906
law 11912
subst 11909 11905 11562 11911 11913
addS 11562 0
law 11915
subst 11844 11906 11903 11914 11916
refl 11840
law 11918
subst 11904 11840 11903 11917 11919
= 11556 193
= 11555 1
* 1 2204
+ 11923 5
+ 1 11924
* 17 11925
* 5 10255
+ 11927 17
+ 5 11928
* 112 11929
= 11930 1
* 17 11924
+ 70 11932
* 112 11928
+ 148 11934
= 11935 1
+ 1308 11932
+ 5471 11934
= 11938 11587
= 11934 1
* 17 11923
+ 11941 69
* 112 11927
+ 11943 406
= 11944 1
+ 11560 69
+ 11576 406
= 11947 11585
refl 11946
law 11949
subst 11948 69 2204 11828 11950
+ 1 406
= 11944 11952
= 11943 1
* 17 2204
* 1 11955
* 5 10933
= 11957 59
= 10933 1
* 2204 17
spec 11696 17 11697
* 69 17
= 10939 1032
refl 11962
law 11964
subst 11963 69 2204 11828 11965
= 1 10939
* 406 1
* 112 70
= 11968 11969
spec 10500 5 10501
spec 11970 17 11971
subst 11967 11962 11955 11972 11965
subst 11959 11962 11960 11966 11973
subst 11959 11960 11559 11961 11974
refl 11956
law 11976
subst 11958 11955 11559 11975 11977
* 1308 2204
spec 11674 2204 11675
* 70 2204
* 148 10255
= 11982 10256
refl 11981
law 11984
subst 11983 70 1308 11682 11985
= 1 11982
spec 11657 2204 11687
subst 11987 11981 11941 11988 11985
subst 11954 11981 11979 11986 11989
subst 11954 11979 11956 11980 11990
subst 11954 11956 11560 11978 11991
refl 11942
law 11993
subst 11953 11941 11560 11992 11994
subst 11945 11946 11574 11951 11995
+ 11927 1
* 112 11997
+ 11943 311
= 11998 11999
spec 10470 11923 10471
spec 12000 5 12001
subst 11940 11942 11574 11996 12002
refl 11937
law 12004
subst 11939 11932 11574 12003 12005
+ 1 11934
= 11935 12007
refl 11933
law 12009
subst 12008 70 1308 11682 12010
subst 11936 11937 11580 12006 12011
spec 10470 1 10471
spec 9665 11924 12013
subst 11931 11933 11580 12012 12014
subst 11931 11580 11562 11596 12015
= 11555 311
= 11554 1
+ 11924 1
+ 11928 5
= 12020 1
+ 11923 13
+ 11927 8
+ 5 11997
= 12023 12024
* 17 10278
+ 12026 8
+ 12026 1
+ 5 12028
= 12027 12029
all 12030
spec 34 11923 1403
spec 12031 1 12032
spec 12025 5 12033
+ 11923 8
+ 11927 18
= 12036 11997
refl 12035
law 12038
subst 12037 8 13 9847 12039
+ 11928 1
+ 11927 25
= 12041 12042
+ 12026 5
+ 12044 1
= 12045 12027
all 12046
spec 23 11923 1403
spec 12047 5 12048
spec 12043 1 12049
subst 12021 12035 12022 12040 12050
subst 12021 12022 11925 12034 12051
= 11554 13
= 11553 1
* 5 11569
* 17 5472
= 12056 1
+ 5 11923
spec 2752 11923 2753
* 5 1308
+ 9649 12060
* 17 5471
+ 9652 12062
= 12063 1
+ 5 12060
+ 17 12062
= 12066 25
= 12062 1
* 64 17
spec 10570 17 10571
* 59 17
* 69 112
= 12072 1032
refl 12071
law 12074
subst 12073 59 64 11650 12075
= 1 12072
spec 84 17 11660
subst 12077 12071 12060 12078 12075
subst 12068 12071 12069 12076 12079
subst 12068 12069 11923 12070 12080
refl 12065
law 12082
subst 12067 12060 11923 12081 12083
+ 1 12062
= 12063 12085
refl 12061
law 12087
subst 12086 9649 5 3954 12088
subst 12064 12065 12058 12084 12089
spec 9681 1308 9682
subst 12057 12061 12058 12090 12091
subst 12057 12058 11924 12059 12092
= 11553 70
refl 460
law 12095
subst 12094 459 11569 11798 12096
subst 12054 12055 11924 12093 12097
refl 461
law 12099
subst 12053 460 11924 12098 12100
subst 12018 12019 11925 12052 12101
refl 462
law 12103
subst 12017 461 11925 12102 12104
subst 11922 11926 11562 12016 12105
refl 463
law 12107
subst 11921 462 11562 12106 12108
subst 11557 11903 11840 11920 12109
subst 11557 11840 11563 11902 12110
subst 11557 11563 465 11839 12111
gen 12112
gen 12113
gen 12114
mp 469 11552 12115
intro 12116
* 6276 5
* 6900 1
s 12119
= 12118 12120
imp 12121 89
all 12122
imp 12123 89
imp 12124 89
all 12125
imp 12126 89
= 58 252
imp 12128 89
all 12129
spec 7688 193 1403
spec 293 1 1403
mp 293 12131 12132
= 113 127
imp 12134 89
all 12135
imp 12136 89
imp 692 186
imp 7544 12138
spec 11209 17 11210
spec 12139 112 12140
+ 193 5
= 12142 17
spec 478 5 1403
+ 6 17
= 12145 1
+ 51 13
+ 168 5
= 1 12148
= 12148 1
+ 4242 5
= 12151 1
+ 51 18
= 12153 289
refl 11067
law 12155
subst 12154 8 13 9847 12156
+ 4242 1
+ 51 25
= 12158 12159
spec 11605 5 11606
spec 12160 1 12161
subst 12152 11067 12147 12157 12162
= 12148 13
refl 7
law 12165
subst 12164 6 2748 2782 12166
subst 12150 11603 12147 12163 12167
subst 12149 7 12147 12168 12166
+ 289 5
spec 11605 1 11606
spec 11604 5 12171
= 12145 42
= 6 1
spec 15 1 1403
spec 14 51 12175
= 1 2751
= 2751 1
+ 1 0
s 12179
= 2759 193
add0 1
law 12182
refl 12180
law 12184
subst 12181 12179 1 12183 12185
addS 1 0
law 12187
subst 12178 12180 193 12186 12188
refl 5482
law 12190
subst 12177 5482 193 12189 12191
subst 12174 5482 289 12176 12192
refl 12142
law 12194
subst 12173 193 289 12193 12195
subst 12146 12170 12147 12172 12196
subst 12146 12147 7 12169 12197
subst 12146 7 17 1403 12198
mp 12143 12144 12199
intro 12200
mp 480 12141 12201
mp 12137 12202 1403
mp 1407 12133 12203
* 7838 5
s 11475
= 12205 12206
imp 12207 89
all 12208
imp 12209 89
imp 12210 89
all 12211
imp 12212 89
* 6276 1
* 6275 6275
* 6275 12215
s 12216
= 12214 12217
imp 12218 89
all 12219
= 289 6275
imp 12221 89
all 12222
imp 12223 89
spec 404 437 1403
= 289 625
imp 12226 89
all 12227
imp 12228 89
imp 302 12229
imp 9174 12230
spec 309 168 1403
spec 12231 252 12232
mp 9170 12233 9205
mp 2942 12234 1403
mp 12224 12225 12235
* 620 747
s 12237
* 12238 5
s 11460
= 12239 12240
imp 12241 89
all 12242
imp 12243 89
imp 12244 89
all 12245
imp 12246 89
* 618 7837
* 5400 12248
+ 12249 5
* 7838 12250
= 12251 12206
imp 12252 89
all 12253
imp 12254 89
* 356 6275
* 3479 12256
+ 12257 1
spec 12245 12258 1403
* 6276 12258
* 6900 12257
s 12261
= 12260 12262
spec 12253 12257 1403
= 12251 1
* 6276 12257
+ 12266 12214
* 7838 12249
+ 12268 12205
= 12269 1
+ 12266 12217
* 7837 7837
* 7837 12272
s 12273
+ 12268 12274
= 12275 1
* 570 12257
s 12277
+ 12266 12278
* 6838 12249
s 12280
+ 12268 12281
= 12282 1
+ 6276 570
* 12284 12257
s 12285
+ 7838 6838
* 12287 12249
s 12288
* 1 12249
s 12290
= 12289 12291
= 1 6929
= 6929 1
+ 356 168
* 12295 569
s 12296
+ 618 356
* 12298 576
s 12299
= 12300 1
+ 6275 570
s 12302
= 1 12287
+ 7838 1
+ 7837 1
s 12306
= 12305 12307
spec 11 6275 1403
spec 12308 570 12309
refl 12284
law 12311
subst 12304 12284 12303 12310 12312
= 12300 193
* 12298 1
+ 628 361
= 12315 12316
+ 620 5
* 12318 1
+ 8438 59
= 12319 12320
all 12321
spec 80 356 1403
spec 12322 168 12323
spec 12317 569 12324
refl 12297
law 12326
subst 12314 12296 12302 12325 12327
subst 12301 12303 12284 12313 12328
s 4065
= 6929 12330
+ 356 17
s 12332
= 1 12298
addS 356 17
law 12335
refl 12295
law 12337
subst 12334 12295 12333 12336 12338
= 620 193
+ 618 112
= 1 12341
refl 12332
law 12343
subst 12342 12332 127 1403 12344
refl 618
law 12346
subst 12340 127 12332 12345 12347
subst 9818 12333 12295 12339 12348
refl 6900
law 12350
subst 12331 618 12295 12349 12351
subst 12294 12297 12284 12329 12352
subst 12293 6900 12284 12353 12351
refl 12286
law 12355
subst 12292 12284 6900 12354 12356
+ 12266 12277
s 12358
+ 12268 12280
s 12360
= 12361 193
= 1 12288
* 12287 1
* 7838 1
* 6838 1
+ 12365 12366
= 12364 12367
+ 12238 5
* 12369 1
* 12238 1
+ 12371 59
= 12370 12372
all 12373
spec 80 6276 1403
spec 12374 570 12375
spec 12368 12257 12376
refl 12285
law 12378
subst 12363 12285 12358 12377 12379
refl 12359
law 12381
subst 12362 12358 12285 12380 12382
addS 12266 12277
law 12384
subst 12283 12359 12286 12383 12385
subst 12283 12286 12262 12357 12386
+ 12268 193
= 12275 12388
= 1 12280
= 12280 1
* 168 3479
* 569 12256
* 12392 12393
* 576 12248
* 1 12395
= 12396 12273
* 356 5400
= 1 12398
= 12398 1
* 168 5
* 356 12401
* 356 17
* 618 12403
= 12404 628
refl 12402
law 12406
subst 12405 12401 569 1403 12407
+ 11927 5471
+ 2204 12409
+ 5 12410
= 1 12404
= 12404 1
+ 5 2204
* 4244 12414
* 4298 10260
= 12416 1
+ 12414 12409
+ 10260 1
+ 17 11622
= 12419 12420
spec 9555 2204 9556
spec 12421 12409 12422
* 51 12414
* 112 12414
+ 12424 12425
* 51 10260
* 127 10260
+ 12427 12428
= 12429 1
+ 12414 12425
+ 10260 12428
= 12432 12419
= 12428 1
+ 5471 11927
spec 5479 11927 5480
* 112 2204
+ 148 12437
* 127 10255
+ 146 12439
= 12440 1
+ 5471 12437
+ 5476 12439
= 12443 5477
= 12439 1
* 5 406
* 17 3861
= 12447 70
refl 12446
law 12449
subst 12448 406 10255 10640 12450
* 5471 17
* 5476 1
* 17 1360
= 12453 12454
spec 11658 112 11659
spec 12455 17 12456
* 148 17
* 146 112
= 12459 1032
refl 12458
law 12461
subst 12460 148 5471 5484 12462
= 1 12459
* 146 1
* 127 70
= 12465 12466
spec 4191 5 4192
spec 12467 17 12468
subst 12464 12458 12437 12469 12462
subst 12445 12458 12452 12463 12470
subst 12445 12452 12446 12457 12471
subst 12445 12446 11927 12451 12472
refl 12442
law 12474
subst 12444 12437 11927 12473 12475
+ 1 12439
= 12440 12477
refl 12438
law 12479
subst 12478 148 5471 5484 12480
subst 12441 12442 12435 12476 12481
* 127 25
+ 146 1360
= 12483 12484
* 252 8
+ 4187 1317
= 12486 12487
all 12488
spec 74 112 1403
spec 12489 5 12490
spec 12485 2204 12491
subst 12434 12438 12435 12482 12492
subst 12434 12435 12409 12436 12493
refl 12431
law 12495
subst 12433 12425 12409 12494 12496
+ 1 12428
= 12429 12498
= 12427 1
* 51 2204
+ 218 12501
+ 2717 11012
= 12503 1
+ 5 12501
+ 17 11012
= 12506 25
spec 56 2204 1403
refl 12505
law 12509
subst 12507 12501 2204 12508 12510
+ 1 11012
= 12503 12512
refl 12502
law 12514
subst 12513 218 5 2775 12515
subst 12504 12505 12414 12511 12516
spec 11032 2204 11038
subst 12500 12502 12414 12517 12518
refl 12426
law 12520
subst 12499 12424 12414 12519 12521
subst 12430 12431 12418 12497 12522
spec 5641 12414 5647
subst 12417 12426 12418 12523 12524
subst 12417 12418 12411 12423 12525
* 4244 12401
* 4298 12403
= 12528 5639
= 12403 1
* 4242 5
* 4244 17
= 12532 1
+ 218 69
+ 2717 406
= 12535 1
+ 5 69
+ 17 406
= 12538 25
refl 12537
law 12540
subst 12539 69 2204 11828 12541
= 12535 11952
refl 12534
law 12544
subst 12543 218 5 2775 12545
subst 12536 12537 12414 12542 12546
= 11112 11115
spec 5645 17 5646
spec 12548 5 12549
subst 12533 12534 12414 12547 12550
= 12403 1308
refl 12401
law 12553
subst 12552 168 4242 4288 12554
subst 12530 12531 12414 12551 12555
refl 12527
law 12557
subst 12529 12401 12414 12556 12558
* 1 12403
= 12404 12560
subst 12561 356 4244 5672 12407
subst 12413 12527 12415 12559 12562
subst 12413 12415 12411 12526 12563
subst 12412 12402 12411 12564 12407
* 4242 5618
+ 17 5476
* 4244 12567
= 12568 1
+ 2204 11927
+ 5618 12570
+ 10255 12026
+ 12567 12572
= 12573 1
+ 5471 12570
+ 5 12575
+ 5476 12572
+ 17 12577
= 12578 25
= 12577 1
+ 2204 12435
+ 5476 12026
+ 10255 12582
= 12583 11622
refl 12581
law 12585
subst 12584 12435 12409 12436 12586
+ 5476 11622
+ 10255 5477
= 12588 12589
+ 854 8
+ 854 1
+ 5 12592
= 12591 12593
all 12594
spec 34 5471 1403
spec 12595 2204 12596
spec 12590 11927 12597
subst 12580 12581 12410 12587 12598
refl 12576
law 12600
subst 12579 12575 12410 12599 12601
+ 12567 1
+ 17 5477
= 12603 12604
spec 9555 5471 9556
spec 12605 12570 12606
subst 12574 12576 12411 12602 12607
* 51 5618
* 17 5618
+ 12609 12610
* 51 12567
* 112 12567
+ 12612 12613
= 12614 1
+ 5618 12610
+ 12567 12613
= 12617 12603
= 12613 1
+ 69 12062
* 112 5476
+ 406 12621
= 12622 1
+ 2204 12062
+ 10255 12621
= 12625 11622
= 12621 1
* 2204 112
spec 11696 112 11697
* 406 127
= 12630 4176
refl 12072
law 12632
subst 12631 69 2204 11828 12633
= 1 12630
spec 11970 112 11971
subst 12635 12072 12062 12636 12633
subst 12627 12072 12628 12634 12637
subst 12627 12628 11927 12629 12638
refl 12624
law 12640
subst 12626 12062 11927 12639 12641
+ 1 12621
= 12622 12643
refl 12620
law 12645
subst 12644 69 2204 11828 12646
subst 12623 12624 12570 12642 12647
* 112 25
+ 406 311
= 12649 12650
spec 10470 5 10471
spec 12651 5471 12652
subst 12619 12620 12570 12648 12653
refl 12616
law 12655
subst 12618 12610 12570 12654 12656
+ 1 12613
= 12614 12658
= 12612 1
+ 218 11733
* 51 5476
+ 2717 12662
= 12663 1
+ 5 11733
+ 17 12662
= 12666 25
spec 56 5471 1403
refl 12665
law 12669
subst 12667 11733 5471 12668 12670
+ 1 12662
= 12663 12672
refl 12661
law 12674
subst 12673 218 5 2775 12675
subst 12664 12665 5618 12671 12676
spec 11032 5471 11038
subst 12660 12661 5618 12677 12678
refl 12611
law 12680
subst 12659 12609 5618 12679 12681
subst 12615 12616 12571 12657 12682
spec 12548 5618 12549
subst 12569 12611 12571 12683 12684
subst 12569 12571 12411 12608 12685
* 4242 3479
* 4244 5400
= 12688 11112
refl 12687
law 12690
subst 12689 3479 5618 5676 12691
* 1 5400
= 12398 12693
refl 12392
law 12695
subst 12694 168 4242 4288 12696
subst 12400 12687 12566 12692 12697
subst 12400 12566 12411 12686 12698
subst 12400 12411 12402 12565 12699
subst 12400 12402 6275 12408 12700
subst 12399 12392 6275 12701 12696
* 7837 1
= 12703 12273
= 1 12395
= 12395 1
* 569 356
* 12707 6275
* 576 618
* 12709 7837
* 1 7837
= 12710 12711
= 1828 4065
spec 66 569 1403
spec 12713 356 12714
refl 12708
law 12716
subst 12712 12707 6275 12715 12717
= 1 12710
* 12709 1
* 576 628
= 12720 12721
* 747 5
* 12723 1
* 747 59
= 12724 12725
all 12726
spec 86 569 1403
spec 12727 356 12728
spec 12722 6275 12729
subst 12719 12708 12393 12730 12717
subst 12706 12708 12215 12718 12731
refl 12393
law 12733
subst 12705 12393 12215 12732 12734
refl 12216
law 12736
subst 12704 12215 12393 12735 12737
subst 12397 6275 12392 12702 12738
* 5400 1
* 6838 12740
* 12398 1828
= 12741 12742
* 6884 59
* 625 1899
= 12744 12745
all 12746
* 4956 59
* 1005 70
= 12748 12749
all 12750
all 12751
spec 412 168 1403
spec 12752 569 12753
spec 12747 3479 12754
spec 12743 12256 12755
subst 12391 12394 12216 12739 12756
refl 12277
law 12758
subst 12390 12277 12216 12757 12759
refl 12271
law 12761
subst 12389 12216 12277 12760 12762
subst 12276 12279 12262 12387 12763
+ 12268 1
= 12269 12765
refl 12267
law 12767
subst 12766 12214 12217 1403 12768
subst 12270 12271 12262 12764 12769
+ 12249 1
* 7838 12771
+ 12268 12365
= 12772 12773
* 12238 8
+ 12239 12371
= 12775 12776
all 12777
spec 74 6276 1403
spec 12778 12257 12779
spec 12774 1 12780
subst 12265 12267 12262 12770 12781
mp 12263 12264 12782
intro 12783
mp 12255 12259 12784
intro 12785
mp 12247 1403 12786
intro 12787
gen 12788
mp 12220 12236 12789
intro 12790
dne 12791
mp 12213 1403 12792
intro 12793
gen 12794
mp 12130 12204 12795
intro 12796
dne 12797
mp 12127 1403 12798
intro 12799
gen 12800
mp 435 1403 12801
intro 12802
dne 12803
intro 12804
intro 12805
intro 12806
intro 12807
gen 12808
gen 12809
gen 12810
gen 12811
mp 458 12117 12812
intro 12813
* 3861 69
= 12815 1
* 112 83
* 112 69
* 127 12818
= 12819 1
* 112 10569
* 146 148
= 1 12822
spec 12467 70 12468
refl 408
law 12825
subst 12823 408 12821 12824 12826
= 12819 1360
= 12818 1
* 17 148
= 1 12830
= 12830 1
= 12830 70
refl 10569
law 12834
subst 12833 70 1308 11682 12835
subst 12832 12060 11923 12081 12836
subst 12831 10569 11923 12837 12835
* 17 64
= 12437 1
* 1 69
= 12446 59
refl 12841
law 12843
subst 12842 69 2204 11828 12844
* 1308 5
spec 11674 5 11675
* 70 5
= 12458 1308
refl 12848
law 12850
subst 12849 70 1308 11682 12851
= 1 12458
spec 11657 5 11687
subst 12853 12848 12839 12854 12851
subst 12840 12848 12846 12852 12855
subst 12840 12846 12841 12847 12856
subst 12840 12841 11923 12845 12857
= 12818 311
refl 83
law 12860
subst 12859 59 64 11650 12861
subst 12829 12839 11923 12858 12862
subst 12829 11923 10569 12838 12863
refl 12817
law 12865
subst 12828 83 10569 12864 12866
subst 12820 12821 408 12827 12867
spec 10948 59 10949
subst 12816 12817 408 12868 12869
gen 12870
gen 12871
gen 12872
gen 12873
mp 413 12814 12874
intro 12875
spec 395 1 1403
mp 302 12877 1403
* 168 1
* 17 11558
s 12880
= 12879 12881
imp 12882 89
all 12883
imp 12884 89
s 59
* 6 12886
= 12887 399
spec 12883 12886 1403
s 64
* 193 12890
* 1 1
* 1 12892
s 12893
= 12891 12894
subst 1395 5 193 1403 2124
* 6 5
s 12897
* 6517 12898
= 12899 1
+ 12892 12893
+ 12892 12901
+ 12892 12902
+ 1 12903
+ 1 12904
+ 1 12905
+ 51 12906
+ 51 12907
* 193 193
* 193 12909
s 12910
* 6 6
* 6 12912
s 12913
= 1 12914
= 12914 1
+ 12907 51
+ 397 398
+ 397 12918
+ 397 12919
+ 5 12920
+ 5 12921
+ 5 12922
+ 51 12923
+ 12924 51
= 12925 1
+ 12906 51
+ 51 12927
+ 12923 51
+ 51 12929
= 12930 289
= 12929 1
+ 51 12905
+ 1 12933
spec 11068 12905 11070
+ 12905 51
+ 1 12936
+ 12922 51
+ 5 12938
= 12939 8
= 12938 1
+ 51 12904
+ 1 12942
spec 11068 12904 11070
+ 12904 51
+ 1 12945
+ 12921 51
+ 5 12947
= 12948 8
= 12947 1
+ 51 12903
+ 1 12951
spec 11068 12903 11070
+ 12903 51
+ 1 12954
+ 12920 51
+ 5 12956
= 12957 8
= 12956 1
+ 51 12902
+ 12892 12960
+ 397 289
+ 397 1
+ 51 12963
= 12962 12964
+ 11558 8
+ 11558 1
+ 5 12967
= 12966 12968
all 12969
spec 34 12892 1403
spec 12970 51 12971
spec 12965 12902 12972
+ 12902 51
+ 12892 12974
+ 12919 51
+ 397 12976
= 12977 12963
= 12976 1
+ 51 12901
+ 12892 12980
spec 12965 12901 12972
+ 12901 51
+ 12892 12983
+ 12918 51
+ 397 12985
= 12986 12963
= 12985 1
+ 51 12893
+ 12892 12989
spec 12965 12893 12972
+ 12893 51
+ 12892 12992
+ 398 51
+ 397 12994
= 12995 12963
+ 398 1
+ 1 398
= 12997 12998
spec 15 12893 1403
spec 12999 51 13000
refl 12993
law 13002
subst 12996 12992 12989 13001 13003
+ 12918 1
+ 397 12997
= 13005 13006
+ 11558 5
+ 13008 1
= 13009 12966
all 13010
spec 23 12892 1403
spec 13011 12893 13012
spec 13007 51 13013
subst 12988 12993 12990 13004 13014
subst 12988 12990 12980 12991 13015
refl 12984
law 13017
subst 12987 12983 12980 13016 13018
+ 12919 1
+ 397 13005
= 13020 13021
spec 13011 12901 13012
spec 13022 51 13023
subst 12979 12984 12981 13019 13024
subst 12979 12981 12960 12982 13025
refl 12975
law 13027
subst 12978 12974 12960 13026 13028
+ 12920 1
+ 397 13020
= 13030 13031
spec 13011 12902 13012
spec 13032 51 13033
subst 12959 12975 12961 13029 13034
subst 12959 12961 12951 12973 13035
refl 12955
law 13037
subst 12958 12954 12951 13036 13038
+ 12921 1
+ 5 13030
= 13040 13041
spec 22 12903 9598
spec 13042 51 13043
subst 12950 12955 12952 13039 13044
subst 12950 12952 12942 12953 13045
refl 12946
law 13047
subst 12949 12945 12942 13046 13048
+ 12922 1
+ 5 13040
= 13050 13051
spec 22 12904 9598
spec 13052 51 13053
subst 12941 12946 12943 13049 13054
subst 12941 12943 12933 12944 13055
refl 12937
law 13057
subst 12940 12936 12933 13056 13058
+ 12923 1
+ 5 13050
= 13060 13061
spec 22 12905 9598
spec 13062 51 13063
subst 12932 12937 12934 13059 13064
subst 12932 12934 12907 12935 13065
refl 12928
law 13067
subst 12931 12927 12907 13066 13068
+ 12924 1
+ 51 13060
= 13070 13071
spec 11605 12906 11606
spec 13072 51 13073
subst 12926 12928 12908 13069 13074
s 12907
= 1 12925
+ 12907 0
s 13078
+ 12924 0
s 13080
= 13081 193
add0 12907
law 13083
refl 13079
law 13085
subst 13082 13078 12907 13084 13086
addS 12907 0
law 13088
subst 12926 13079 13076 13087 13089
refl 12917
law 13091
subst 13077 12917 13076 13090 13092
= 12914 193
= 12913 1
+ 1 12892
+ 1 13096
+ 51 13097
* 289 13098
+ 5 397
+ 5 13100
+ 51 13101
* 2748 13102
= 13103 1
+ 1 12902
+ 13098 13105
+ 5 12919
+ 13102 13107
= 13108 1
+ 13097 13105
+ 51 13110
+ 13101 13107
+ 51 13112
= 13113 289
= 13112 1
+ 13096 13105
+ 1 13116
+ 13100 13107
+ 5 13118
= 13119 8
= 13118 1
+ 12892 13105
+ 1 13122
+ 397 13107
+ 5 13124
= 13125 8
+ 397 8
+ 5 12963
= 13127 13128
spec 12970 1 12971
spec 13129 12902 13130
refl 13123
law 13132
subst 13126 13122 12904 13131 13133
+ 13100 1
= 13135 13128
spec 22 12892 9598
spec 13136 13105 13137
subst 13121 13123 12905 13134 13138
refl 13117
law 13140
subst 13120 13116 12905 13139 13141
+ 13101 1
+ 5 13135
= 13143 13144
spec 22 13096 9598
spec 13145 13105 13146
subst 13115 13117 12906 13142 13147
refl 13111
law 13149
subst 13114 13110 12906 13148 13150
+ 13102 1
+ 51 13143
= 13152 13153
spec 11605 13097 11606
spec 13154 13105 13155
subst 13109 13111 12907 13151 13156
* 51 13098
* 1 13098
+ 13158 13159
* 51 13102
* 5 13102
+ 13161 13162
= 13163 1
+ 13098 13159
+ 13102 13162
= 13166 13152
= 13162 1
* 1 13097
+ 52 13169
* 5 13101
+ 9649 13171
= 13172 1
+ 1 13169
+ 5 13171
= 13175 8
= 13171 1
* 1 13096
+ 12892 13178
* 5 13100
+ 397 13180
= 13181 12963
* 5 8
+ 397 59
= 13183 13184
spec 73 1 9702
spec 13185 12892 13186
refl 13179
law 13188
subst 13182 13178 12901 13187 13189
spec 13185 13096 13186
subst 13177 13179 12902 13190 13191
refl 13174
law 13193
subst 13176 13169 12902 13192 13194
+ 1 13171
= 13172 13196
refl 13170
law 13198
subst 13197 52 1 9710 13199
subst 13173 13174 13105 13195 13200
spec 9717 13097 9718
subst 13168 13170 13105 13201 13202
refl 13165
law 13204
subst 13167 13159 13105 13203 13205
+ 1 13162
= 13163 13207
= 13161 1
* 51 13097
+ 11730 13210
* 51 13101
+ 11730 13212
= 13213 1
+ 51 13210
+ 51 13212
= 13216 289
= 13212 1
* 51 13096
+ 55 13219
* 51 13100
+ 218 13221
= 13222 1
+ 1 13219
+ 5 13221
= 13225 8
= 13221 1
* 51 12892
+ 55 13228
* 51 397
+ 218 13230
= 13231 1
+ 1 13228
+ 5 13230
= 13234 8
spec 56 12892 1403
refl 13233
law 13237
subst 13235 13228 12892 13236 13238
+ 1 13230
= 13231 13240
refl 13229
law 13242
subst 13241 55 1 10185 13243
subst 13232 13233 13096 13239 13244
spec 11036 1 11037
spec 11035 12892 13246
subst 13227 13229 13096 13245 13247
refl 13224
law 13249
subst 13226 13219 13096 13248 13250
+ 1 13221
= 13222 13252
refl 13220
law 13254
subst 13253 55 1 10185 13255
subst 13223 13224 13097 13251 13256
spec 11035 13096 13246
subst 13218 13220 13097 13257 13258
refl 13215
law 13260
subst 13217 13210 13097 13259 13261
+ 1 13212
= 13213 13263
refl 13211
law 13265
subst 13264 11730 51 11745 13266
subst 13214 13215 13098 13262 13267
spec 11752 13097 11753
subst 13209 13211 13098 13268 13269
refl 13160
law 13271
subst 13208 13158 13098 13270 13272
subst 13164 13165 13106 13206 13273
spec 5645 1 5646
spec 5644 13098 13275
subst 13104 13160 13106 13274 13276
subst 13104 13106 12907 13157 13277
* 289 12909
* 2748 12912
= 13280 5642
= 12912 1
* 289 289
* 2748 2748
= 13284 1
+ 289 13096
spec 11604 13096 12171
* 1 289
+ 11750 13288
* 51 2748
* 5 2748
+ 13290 13291
= 13292 1
+ 289 13288
+ 2748 13291
= 13295 11603
= 13291 1
+ 52 12892
+ 9649 397
+ 1 397
= 13299 13300
refl 13298
law 13302
subst 13301 52 1 9710 13303
spec 9717 1 9718
subst 13297 13298 13096 13304 13305
refl 13294
law 13307
subst 13296 13288 13096 13306 13308
+ 1 13291
= 13292 13310
= 13290 1
+ 11730 218
= 13313 1
+ 51 55
+ 51 218
= 13316 289
refl 13315
law 13318
subst 13317 55 1 10185 13319
+ 1 218
= 13313 13321
refl 11751
law 13323
subst 13322 11730 51 11745 13324
subst 13314 13315 289 13320 13325
spec 11752 1 11753
subst 13312 11751 289 13326 13327
refl 13289
law 13329
subst 13311 11750 289 13328 13330
subst 13293 13294 13286 13309 13331
spec 5644 289 13275
subst 13285 13289 13286 13332 13333
subst 13285 13286 13098 13287 13334
* 289 193
* 2748 6
= 13337 5642
refl 13336
law 13339
subst 13338 193 289 12193 13340
* 1 6
= 12912 13342
refl 12909
law 13344
subst 13343 193 289 12193 13345
subst 13282 13336 13283 13341 13346
subst 13282 13283 13098 13335 13347
refl 13279
law 13349
subst 13281 12909 13098 13348 13350
* 1 12912
= 12913 13352
refl 12910
law 13354
subst 13353 193 289 12193 13355
subst 13095 13279 13099 13351 13356
subst 13095 13099 12907 13278 13357
refl 12911
law 13359
subst 13094 12910 12907 13358 13360
subst 12916 13076 12917 13093 13361
subst 12916 12917 12908 13075 13362
subst 12915 12911 12908 13363 13360
+ 51 289
+ 51 13096
* 13365 13366
+ 51 2748
+ 51 13100
* 13368 13369
= 13370 1
+ 1 13105
+ 51 13372
+ 13366 13373
+ 5 13107
+ 51 13375
+ 13369 13376
= 13377 1
+ 13096 13373
+ 51 13379
+ 13100 13376
+ 51 13381
= 13382 289
= 13381 1
+ 12892 13373
+ 1 13385
+ 397 13376
+ 5 13387
= 13388 8
= 13387 1
+ 12892 13372
+ 51 13391
+ 397 13375
+ 51 13393
= 13394 289
= 13393 1
spec 13129 13105 13130
subst 13396 13123 12905 13134 13397
refl 13392
law 13399
subst 13395 13391 12905 13398 13400
spec 12965 13372 12972
subst 13390 13392 12933 13401 13402
refl 13386
law 13404
subst 13389 13385 12933 13403 13405
spec 13136 13373 13137
subst 13384 13386 12934 13406 13407
subst 13384 12934 12907 12935 13408
refl 13380
law 13410
subst 13383 13379 12907 13409 13411
+ 13369 1
+ 51 13135
= 13413 13414
spec 11605 13096 11606
spec 13415 13373 13416
subst 13378 13380 12908 13412 13417
* 51 13366
* 289 13366
+ 13419 13420
* 51 13369
* 2748 13369
+ 13422 13423
= 13424 1
+ 13366 13420
+ 13369 13423
= 13427 13413
= 13423 1
+ 1 12901
+ 13366 13430
+ 5 12918
+ 13369 13432
= 13433 1
+ 13096 13430
+ 51 13435
+ 13100 13432
+ 51 13437
= 13438 289
= 13437 1
+ 12892 13430
+ 1 13441
+ 397 13432
+ 5 13443
= 13444 8
spec 13129 12901 13130
refl 13442
law 13447
subst 13445 13441 13105 13446 13448
spec 13136 13430 13137
subst 13440 13442 13372 13449 13450
refl 13436
law 13452
subst 13439 13435 13372 13451 13453
spec 13415 13430 13416
subst 13434 13436 13373 13454 13455
* 1 13366
+ 13419 13457
* 5 13369
+ 13422 13459
= 13460 1
+ 13366 13457
+ 13369 13459
= 13463 13413
= 13459 1
+ 52 13178
+ 9649 13180
= 13467 1
+ 1 13178
+ 5 13180
= 13470 8
refl 13469
law 13472
subst 13471 13178 12901 13187 13473
+ 1 13180
= 13467 13475
refl 13466
law 13477
subst 13476 52 1 9710 13478
subst 13468 13469 13430 13474 13479
spec 9717 13096 9718
subst 13465 13466 13430 13480 13481
refl 13462
law 13483
subst 13464 13457 13430 13482 13484
+ 1 13459
= 13460 13486
= 13422 1
+ 11730 13219
+ 11730 13221
= 13490 1
+ 51 13219
+ 51 13221
= 13493 289
refl 13492
law 13495
subst 13494 13219 13096 13248 13496
= 13490 13252
refl 13489
law 13499
subst 13498 11730 51 11745 13500
subst 13491 13492 13366 13497 13501
spec 11752 13096 11753
subst 13488 13489 13366 13502 13503
refl 13458
law 13505
subst 13487 13419 13366 13504 13506
subst 13461 13462 13431 13485 13507
spec 5644 13366 13275
subst 13429 13458 13431 13508 13509
subst 13429 13431 13373 13456 13510
refl 13426
law 13512
subst 13428 13420 13373 13511 13513
+ 1 13423
= 13424 13515
refl 13421
law 13517
subst 13516 13419 13366 13504 13518
subst 13425 13426 13374 13514 13519
* 13368 1
+ 55 5642
= 13521 13522
spec 5645 289 5646
spec 13523 13366 13524
subst 13371 13421 13374 13520 13525
subst 13371 13374 12908 13418 13526
* 193 1
s 13528
* 13365 13529
* 13368 12898
= 13531 13521
= 12898 1
+ 13096 51
+ 13100 51
= 13535 1
+ 51 12892
+ 1 13537
spec 11068 12892 11070
+ 12892 51
+ 1 13540
+ 397 51
+ 5 13542
= 13543 8
= 12963 13300
spec 15 12892 1403
spec 13545 51 13546
refl 13541
law 13548
subst 13544 13540 13537 13547 13549
spec 13136 51 13137
subst 13536 13541 13538 13550 13551
subst 13536 13538 13366 13539 13552
s 13096
= 1 13535
+ 13096 0
s 13556
+ 13100 0
s 13558
= 13559 193
add0 13096
law 13561
refl 13557
law 13563
subst 13560 13556 13096 13562 13564
addS 13096 0
law 13566
subst 13536 13557 13554 13565 13567
refl 13534
law 13569
subst 13555 13534 13554 13568 13570
= 12898 193
= 12897 1
* 289 1
* 2748 5
= 13575 1
+ 55 12892
+ 218 397
= 13578 13300
refl 13577
law 13580
subst 13579 55 1 10185 13581
spec 5644 1 13275
subst 13576 13577 13096 13582 13583
= 12897 64
refl 13528
law 13586
subst 13585 193 289 12193 13587
subst 13573 13574 13096 13584 13588
refl 13529
law 13590
subst 13572 13528 13096 13589 13591
subst 13533 13554 13534 13571 13592
subst 13533 13534 13366 13553 13593
refl 13530
law 13595
subst 13532 13529 13366 13594 13596
* 1 12898
= 12899 13598
s 193
= 6517 1
+ 289 51
+ 2748 51
= 13603 1
+ 51 5482
+ 51 2751
= 13606 289
refl 13605
law 13608
subst 13607 5482 289 12176 13609
spec 11604 51 12171
subst 13604 13605 13365 13610 13611
s 289
= 1 13603
+ 289 0
s 13615
+ 2748 0
s 13617
= 13618 193
add0 289
law 13620
refl 13616
law 13622
subst 13619 13615 289 13621 13623
addS 289 0
law 13625
subst 13604 13616 13613 13624 13626
refl 13602
law 13628
subst 13614 13602 13613 13627 13629
= 6517 193
refl 13600
law 13632
subst 13631 193 289 12193 13633
subst 13601 13613 13602 13630 13634
subst 13601 13602 13365 13612 13635
* 13600 13529
refl 13637
law 13638
subst 13599 13600 13365 13636 13639
subst 12900 13530 13367 13597 13640
subst 12900 13367 12908 13527 13641
subst 12900 12908 12911 13364 13642
subst 12895 193 5 12896 13643
mp 12888 12889 13644
intro 13645
mp 12885 1403 13646
intro 13647
gen 13648
mp 196 12878 13649
intro 13650
dne 13651
intro 13652
gen 13653
mp 405 12876 13654
intro 13655
spec 198 1 1403
mp 302 3288 1403
mp 1465 13658 3295
intro 13659
mp 192 13657 13660
intro 13661
gen 13662
mp 396 13656 13663
intro 13664
imp 383 89
all 13666
= 8231 17
imp 13668 89
all 13669
imp 13670 89
imp 13671 89
imp 673 13672
imp 13673 89
imp 13674 89
all 13675
imp 13676 89
* 193 5
spec 373 13678 1403
spec 13677 17 13679
imp 681 89
all 13681
imp 13682 89
spec 13681 1 1403
imp 8238 681
* 438 1
+ 13686 5
= 13687 569
imp 13688 89
all 13689
imp 13690 89
imp 13691 89
imp 6011 13692
imp 13693 89
imp 13694 6020
all 13695
= 376 576
imp 13697 89
all 13698
imp 13699 89
imp 13700 89
imp 242 13701
imp 13702 89
= 576 244
imp 13704 89
all 13705
imp 13706 89
imp 13707 89
imp 242 13708
imp 13709 89
imp 13703 13710
all 13711
all 13712
spec 387 112 1403
spec 13713 17 13714
spec 13696 5 13715
spec 13685 1 13716
mp 383 13717 1403
mp 251 13684 13718
intro 13719
mp 13683 1403 13720
intro 13721
gen 13722
mp 13667 13680 13723
intro 13724
dne 13725
gen 13726
gen 13727
gen 13728
mp 394 13665 13729
intro 13730
mp 382 1403 8377
intro 13732
dne 13733
mp 242 1403 13734
mp 380 1403 1403
intro 13736
intro 13737
mp 382 1403 13738
intro 13739
dne 13740
spec 521 1 1403
= 252 1
= 1 8390
subst 13744 376 127 1403 8401
subst 13743 376 244 8402 13745
mp 245 13742 13746
intro 13747
mp 523 1403 13748
intro 13749
gen 13750
mp 379 13741 13751
intro 13752
dne 13753
mp 248 13735 13754
intro 13755
intro 13756
gen 13757
gen 13758
gen 13759
gen 13760
mp 388 13731 13761
intro 13762
= 362 168
imp 13764 89
all 13765
imp 13766 89
imp 13767 89
imp 360 13768
imp 13769 89
imp 13770 89
all 13771
imp 13772 89
imp 372 13773
all 13774
= 7 168
imp 13776 89
all 13777
imp 13778 89
+ 12879 5
= 13780 0
imp 13781 89
all 13782
imp 13783 89
imp 13784 89
imp 13779 13785
imp 13786 89
imp 13787 89
all 13788
imp 13789 89
ind 372
+ 58 0
= 13792 0
imp 13793 89
all 13794
imp 13795 89
imp 13796 89
imp 293 13797
imp 13798 89
spec 13788 0 1403
mp 293 1403 12132
* 193 0
+ 13802 0
= 13803 0
spec 13794 0 1403
* 6 0
+ 13806 0
= 13807 1
mul0 193
law 13809
add0 13802
law 13811
subst 13808 13802 0 13810 13812
mp 13804 13805 13813
intro 13814
mp 13796 13801 13815
intro 13816
mp 13799 13800 13817
intro 13818
mp 13790 13791 13819
+ 628 5
= 13821 356
imp 13822 89
all 13823
imp 13824 89
imp 13825 89
imp 11231 13826
imp 13827 89
imp 13828 89
all 13829
imp 13830 89
mp 366 1403 1403
intro 13832
intro 13833
mp 368 1403 13834
intro 13835
dne 13836
+ 8438 5
= 13838 618
imp 13839 89
all 13840
imp 13841 89
imp 13842 89
imp 11318 13843
imp 13844 89
imp 13845 89
all 13846
imp 13847 89
= 6 356
imp 13849 89
= 2375 618
imp 13851 89
all 13852
imp 13853 89
+ 628 168
= 13855 356
imp 13856 89
all 13857
imp 13858 89
imp 13859 89
imp 13854 13860
imp 13861 89
spec 13846 6 1403
imp 2744 89
= 2419 5
imp 13865 89
all 13866
imp 13867 89
imp 13864 13868
imp 1601 13869
spec 210 6 1403
spec 13870 356 13871
mp 7560 13872 1403
mp 13850 13873 1403
mp 13854 1403 13874
+ 361 6
= 13876 168
spec 13857 1 1403
+ 625 168
= 13879 1
s 362
s 8423
= 13882 193
refl 13881
law 13884
subst 13883 362 17 1403 13885
addS 361 5
law 13887
subst 13880 13881 168 13886 13888
mp 13877 13878 13889
intro 13890
mp 13859 13875 13891
intro 13892
mp 13862 13863 13893
intro 13894
mp 13848 1403 13895
intro 13896
+ 628 0
= 13898 356
imp 13899 89
all 13900
imp 13901 89
imp 13902 89
imp 9174 13903
imp 13904 89
spec 13846 0 1403
spec 293 112 1403
mp 9174 1403 13907
* 356 193
+ 13909 0
= 13910 168
spec 13900 193 1403
+ 8859 0
= 13913 1
+ 361 356
= 8705 1
+ 64 1
+ 64 168
= 13917 13918
= 1 618
= 1 168
refl 6
law 13922
subst 13921 6 356 1403 13923
refl 356
law 13925
subst 13920 356 6 13924 13926
+ 58 6
refl 13928
law 13929
subst 13919 6 356 13927 13930
subst 13916 13876 168 13889 13931
mulS 356 1
law 13933
add0 13909
law 13935
subst 13914 13909 13915 13934 13936
subst 13914 13915 168 13932 13937
mp 13911 13912 13938
intro 13939
mp 13902 13908 13940
intro 13941
mp 13905 13906 13942
intro 13943
mp 13848 1403 13944
intro 13945
mp 13850 13897 13946
intro 13947
dne 13948
mp 13848 1403 13949
intro 13950
gen 13951
mp 365 13837 13952
intro 13953
dne 13954
intro 13955
mp 368 1403 8596
intro 13957
dne 13958
mp 360 13956 13959
mp 13831 1403 13960
intro 13961
gen 13962
mp 371 1403 13963
intro 13964
dne 13965
intro 13966
gen 13967
mp 13775 13820 13968
gen 13969
mp 374 13763 13970
intro 13971
= 8 356
imp 13973 89
all 13974
imp 13975 89
imp 13976 341
imp 302 13977
all 13978
imp 13979 345
imp 13980 89
imp 13981 89
imp 302 13982
imp 13983 89
imp 13984 89
all 13985
imp 13986 89
imp 353 13987
all 13988
= 8 0
imp 13990 89
all 13991
imp 13992 89
imp 13993 341
imp 302 13994
all 13995
imp 13996 200
imp 13997 89
imp 13998 89
imp 302 13999
imp 14000 89
imp 14001 89
all 14002
imp 14003 89
ind 353
= 59 168
imp 14006 89
all 14007
imp 14008 89
imp 13993 14009
imp 302 14010
all 14011
imp 102 89
imp 14012 14013
imp 14014 89
imp 14015 89
imp 293 14016
imp 14017 89
spec 14002 193 1403
= 289 0
imp 14020 89
all 14021
imp 14022 89
spec 181 0 1403
spec 2884 1 2885
spec 2883 0 14025
mp 302 14026 1403
mp 13993 14027 1403
mp 14023 14024 14028
intro 14029
dne 14030
intro 14031
intro 14032
gen 14033
mp 14012 1403 14034
mp 102 14035 8213
intro 14036
mp 14015 13801 14037
intro 14038
mp 14018 14019 14039
intro 14040
mp 14004 14005 14041
= 8 618
imp 14043 89
all 14044
imp 14045 89
imp 14046 341
imp 302 14047
all 14048
imp 692 89
imp 14049 14050
imp 14051 89
imp 14052 89
imp 302 14053
imp 14054 89
imp 14055 89
all 14056
imp 14057 89
* 5 168
= 289 14059
imp 14060 89
all 14061
imp 14062 89
* 17 356
= 59 14064
imp 14065 89
all 14066
imp 14067 89
imp 13976 14068
imp 302 14069
all 14070
= 113 14059
imp 14072 89
all 14073
imp 14074 89
imp 14075 89
imp 14071 14076
imp 14077 89
imp 14078 89
imp 14063 14079
imp 14080 89
spec 14056 13342 1403
= 289 168
imp 14083 89
all 14084
imp 14085 89
spec 308 6 4919
mp 302 14087 1403
spec 293 5 1403
mp 14086 14088 14089
mp 14063 1403 14090
imp 13921 89
= 70 112
imp 14093 89
all 14094
imp 14095 89
= 70 148
imp 14097 89
all 14098
imp 14099 89
imp 14096 14100
spec 322 1 1403
spec 321 5 14102
spec 14101 168 14103
imp 421 473
imp 302 14105
spec 14106 1 1403
mp 302 14107 1403
spec 324 17 11441
spec 209 168 8954
mp 13976 14110 1403
mp 14092 14111 1403
mp 360 14109 14112
mp 337 14108 14113
mp 341 14104 14114
mp 14068 1403 14115
intro 14116
= 64 14059
spec 14066 5 1403
= 1308 14064
subst 1408 1 168 1403 1457
* 1 356
= 361 14122
spec 66 168 1403
spec 14123 5 14124
subst 14120 168 1 14121 14125
mp 14118 14119 14126
intro 14127
mp 14068 1403 14128
intro 14129
mp 14092 14117 14130
intro 14131
dne 14132
intro 14133
intro 14134
gen 14135
mp 14071 1403 14136
= 8 14059
imp 14138 89
all 14139
imp 14140 89
spec 4838 1 4839
spec 9115 13342 14142
mp 121 14143 1403
spec 332 1 1403
spec 331 6 14145
mp 14086 14146 14089
mp 14141 14144 14147
mp 14075 14137 14148
intro 14149
mp 14078 14091 14150
intro 14151
mp 14081 14082 14152
intro 14153
intro 14154
mp 121 1403 1403
intro 14156
intro 14157
mp 346 1403 14158
intro 14159
dne 14160
mp 121 14155 14161
intro 14162
mp 344 1403 1403
intro 14164
intro 14165
mp 346 1403 14166
intro 14167
dne 14168
mp 344 14163 14169
intro 14170
mp 347 1403 1403
intro 14172
intro 14173
mp 349 1403 14174
intro 14175
dne 14176
mp 347 14171 14177
intro 14178
mp 349 1403 7522
intro 14180
dne 14181
mp 302 14179 14182
intro 14183
mp 350 14184 1403
mp 14058 1403 14185
intro 14186
gen 14187
mp 352 1403 14188
intro 14189
dne 14190
intro 14191
gen 14192
mp 13989 14042 14193
gen 14194
mp 355 13972 14195
intro 14196
+ 9652 1
= 14198 69
imp 14199 89
all 14200
imp 14201 89
= 25 9652
imp 14203 89
all 14204
imp 14205 89
= 113 10457
imp 14207 89
all 14208
imp 14209 89
+ 10457 1
= 14211 5
imp 14212 89
all 14213
imp 14214 89
imp 14215 121
imp 14210 14216
spec 9116 9649 9117
spec 14217 59 14218
= 5 9649
spec 8961 9649 8962
= 1 9652
refl 9649
law 14223
subst 14222 9649 5 3954 14224
mp 14220 14221 14225
mp 14206 14219 14226
= 14211 148
imp 14228 89
all 14229
imp 14230 89
imp 302 14231
imp 11253 14232
= 147 2822
imp 14234 89
all 14235
imp 14236 89
imp 108 14237
imp 9166 14238
all 14239
= 1255 112
imp 14241 89
all 14242
imp 14243 89
= 2787 148
imp 14245 89
all 14246
imp 14247 89
imp 108 14248
imp 14244 14249
all 14250
all 14251
spec 157 5 1403
spec 14252 5 14253
spec 14240 51 14254
spec 14233 1 14255
mp 2829 14256 2896
mp 302 14257 1403
mp 14202 14227 14258
intro 14259
gen 14260
gen 14261
mp 333 14197 14262
intro 14263
+ 2755 1
= 14265 2751
imp 14266 89
all 14267
imp 14268 89
= 4323 18
imp 14270 89
all 14271
imp 14272 89
imp 14273 9113
all 14274
spec 166 5 1403
spec 14275 1 14276
spec 164 51 14277
= 169 2751
imp 14279 89
all 14280
imp 14281 89
= 14265 168
imp 14283 89
all 14284
imp 14285 89
+ 4274 1
= 14287 356
imp 14288 89
all 14289
imp 14290 89
= 14287 5
imp 14292 89
all 14293
imp 14294 89
imp 1601 14295
imp 14291 14296
+ 4310 1
= 14298 17
imp 14299 89
all 14300
imp 14301 89
= 14298 5
imp 14303 89
all 14304
imp 14305 89
imp 108 14306
imp 14302 14307
all 14308
spec 125 2751 1403
spec 14309 6 14310
spec 14297 5482 14311
= 2751 6
imp 2757 14295
spec 110 2751 1403
spec 14314 6 14315
subst 13921 6 2748 2782 13923
subst 2757 2748 6 14317 2754
mp 14313 14316 14318
mp 14286 14312 14319
= 7 2751
imp 14321 89
all 14322
imp 14323 89
= 722 168
imp 14325 89
all 14326
imp 14327 89
imp 186 1601
imp 14328 14329
spec 2712 193 2714
spec 14330 5482 14331
mp 173 14332 1403
= 193 5482
imp 12174 186
spec 110 193 1403
spec 14335 5482 14336
subst 12177 5482 289 12176 12191
subst 12174 289 5482 14338 12193
mp 14334 14337 14339
mp 14324 14333 14340
mp 14282 14320 14341
mp 14269 14278 14342
intro 14343
gen 14344
gen 14345
mp 326 14264 14346
intro 14347
= 1360 406
imp 14349 89
all 14350
imp 14351 89
* 112 64
= 14353 69
spec 14350 64 1403
* 127 2204
= 14356 1
* 311 5
* 2822 17
= 14359 1308
refl 14358
law 14361
subst 14360 311 17 1403 14362
= 1 14359
spec 4186 5 4193
subst 14364 14358 14353 14365 14362
subst 14357 14358 69 14363 14366
mp 14354 14355 14367
intro 14368
mp 14352 1403 14369
intro 14370
gen 14371
mp 314 1403 14372
intro 14373
dne 14374
intro 14375
gen 14376
gen 14377
gen 14378
mp 323 14348 14379
intro 14380
+ 11730 1
= 14382 69
imp 14383 89
all 14384
imp 14385 89
= 289 11730
imp 14387 89
all 14388
imp 14389 89
= 14382 5
imp 14391 89
all 14392
imp 14393 89
imp 14394 302
imp 14390 14395
spec 2884 11730 2885
spec 14396 59 14397
= 51 11730
= 51 1
imp 14400 302
spec 110 51 1403
spec 14401 11730 14402
= 1 11730
refl 11730
law 14405
subst 14404 11730 51 11745 14406
mp 14399 14403 14407
mp 14390 14398 14408
= 14382 148
imp 14410 89
all 14411
imp 14412 89
imp 302 14413
imp 550 14414
= 9185 2822
imp 14416 89
all 14417
imp 14418 89
imp 108 14419
imp 417 14420
all 14421
spec 9200 5 9201
spec 14422 51 14423
spec 14415 1 14424
mp 298 14425 1403
mp 302 14426 1403
mp 14386 14409 14427
intro 14428
intro 14429
gen 14430
gen 14431
mp 310 14381 14432
intro 14433
imp 97 293
spec 175 0 1403
spec 14435 1 14436
mp 97 14437 4850
gen 14438
mp 294 14434 14439
intro 14440
= 51 225
imp 14442 89
all 14443
imp 14444 89
imp 14445 89
imp 223 14446
imp 14447 89
= 51 244
imp 14449 89
all 14450
imp 14451 89
imp 14452 89
imp 242 14453
imp 14454 89
s 2713
+ 14456 1
= 14457 258
imp 14458 89
all 14459
imp 14460 89
+ 263 2713
= 51 14462
imp 14463 89
all 14464
imp 14465 89
imp 14466 89
imp 14461 14467
imp 14468 89
imp 14455 14469
imp 236 14470
all 14471
all 14472
imp 14448 89
imp 14473 14474
imp 14475 89
imp 14476 89
imp 14448 14477
imp 14478 89
imp 14479 89
all 14480
imp 14481 89
spec 285 51 1403
s 11730
= 217 14484
imp 14485 89
all 14486
imp 14487 89
* 1 14484
+ 14489 51
= 51 14490
imp 14491 89
all 14492
imp 14493 89
imp 14494 89
imp 14488 14495
imp 14496 89
* 168 51
s 14498
= 7 14499
imp 14500 89
all 14501
imp 14502 89
* 1 14499
+ 14504 5
= 51 14505
imp 14506 89
all 14507
imp 14508 89
imp 14509 89
imp 14503 14510
imp 14511 89
+ 5490 1
* 256 51
s 14514
= 14513 14515
imp 14516 89
all 14517
imp 14518 89
* 1 14515
+ 14520 5471
= 51 14521
imp 14522 89
all 14523
imp 14524 89
imp 14525 89
imp 14519 14526
imp 14527 89
imp 14512 14528
imp 236 14529
all 14530
all 14531
imp 14497 89
imp 14532 14533
imp 14534 89
imp 14535 89
imp 14497 14536
imp 14537 89
spec 14480 51 1403
+ 216 0
= 14540 14484
spec 14486 0 1403
= 14540 1
+ 51 51
= 1 14484
= 14484 1
= 1 14544
= 14544 1
+ 51 0
s 14549
= 14550 193
add0 51
law 14552
refl 14550
law 14554
subst 14551 14549 51 14553 14555
addS 51 0
law 14557
subst 14548 14550 216 14556 14558
refl 14544
law 14560
subst 14547 14544 216 14559 14561
= 14484 193
refl 14484
law 14564
subst 14563 11730 51 11745 14565
subst 14546 216 14544 14562 14566
subst 14545 14484 14544 14567 14565
+ 14544 0
add0 14544
law 14570
= 14540 12179
refl 14540
law 14573
subst 14572 216 14544 14562 14574
subst 14543 14569 14544 14571 14575
subst 14543 14544 14484 14568 14576
mp 14541 14542 14577
intro 14578
mp 14488 1403 14579
* 0 14484
+ 14581 51
= 51 14582
spec 14492 0 1403
= 1 14582
= 14582 1
+ 0 51
spec 3 51 1403
= 14582 5482
= 14581 1
* 0 14544
spec 49 14544 1403
= 14581 48
refl 14581
law 14594
subst 14593 14484 14544 14567 14595
subst 14590 14591 0 14592 14596
refl 14582
law 14598
subst 14589 14581 0 14597 14599
subst 14586 14587 51 14588 14600
subst 14585 14582 51 14601 14599
mp 14583 14584 14602
intro 14603
mp 14494 14580 14604
intro 14605
mp 14497 1403 14606
mp 14532 1403 7616
mp 14497 14608 14606
intro 14609
mp 14535 14607 14610
intro 14611
mp 14538 14539 14612
intro 14613
mp 14482 14483 14614
intro 14615
gen 14616
mp 288 14441 14617
intro 14618
spec 2712 1 2714
spec 11208 5 14620
spec 6498 1 6499
mp 108 14622 1403
mp 187 14623 1403
mp 186 14621 14624
mp 204 14625 1403
mp 7597 7598 14626
intro 14627
dne 14628
intro 14629
intro 14630
gen 14631
gen 14632
mp 215 14619 14633
intro 14634
mp 192 13657 1403
spec 942 1 1403
+ 618 5
= 14638 1
= 1 133
refl 135
law 14641
subst 14640 135 17 1403 14642
subst 4717 17 135 14643 4725
= 14638 128
+ 51 4270
+ 112 193
+ 127 6
= 1 14648
= 14648 1
+ 127 2748
= 14651 1
+ 51 4322
= 14653 289
spec 5653 1 5654
refl 4301
law 14656
subst 14654 113 4270 14655 14657
+ 127 289
+ 51 128
= 14659 14660
spec 10045 51 10046
spec 14661 1 14662
subst 14652 4301 14646 14658 14663
= 14648 128
refl 14647
law 14666
subst 14665 193 289 12193 14667
subst 14650 4300 14646 14664 14668
subst 14649 14647 14646 14669 14667
+ 4244 1
+ 4298 5
= 14672 1
+ 4298 1
= 14674 14660
spec 11605 112 11606
spec 14675 1 14676
subst 14673 4301 14646 14658 14677
= 14638 13
refl 722
law 14680
subst 14679 356 4244 5672 14681
subst 14639 14671 14646 14678 14682
subst 14639 14646 14647 14670 14683
subst 14645 193 5 12896 14684
subst 14639 135 17 14644 14685
mp 11203 14637 14686
intro 14687
mp 944 1403 14688
intro 14689
gen 14690
mp 196 14636 14691
intro 14692
dne 14693
mp 11206 1403 14694
intro 14695
= 112 113
subst 14697 0 1 3295 3992
subst 5757 25 5 1403 14698
mp 37 1403 14699
intro 14700
dne 14701
mp 11206 1403 14702
intro 14703
mp 192 14696 14704
intro 14705
dne 14706
mp 11206 1403 14707
intro 14708
gen 14709
mp 107 1403 14710
intro 14711
dne 14712
intro 14713
intro 14714
gen 14715
gen 14716
mp 211 14635 14717
intro 14718
imp 186 89
= 8 168
imp 14721 89
all 14722
imp 14723 89
imp 14720 14724
all 14725
imp 206 14726
all 14727
imp 97 89
imp 14729 13993
all 14730
ind 206
mp 97 1403 4850
intro 14733
dne 14734
intro 14735
gen 14736
mp 14731 14732 14737
= 25 356
imp 14739 89
all 14740
imp 14741 89
spec 175 1 1403
spec 174 17 14743
imp 14050 421
spec 14745 1 1403
= 619 6
imp 14747 89
all 14748
imp 14749 89
imp 692 14750
spec 175 17 1403
spec 14751 1 14752
mp 121 14753 1403
subst 1609 193 5 12896 14754
mp 11206 1403 14755
intro 14756
mp 345 14746 14757
mp 337 14744 14758
subst 14046 193 5 12896 14759
mp 14742 1403 14760
intro 14761
gen 14762
mp 196 14636 14763
intro 14764
dne 14765
mp 14724 1403 14766
intro 14767
spec 97 6 1403
subst 13976 0 1 3295 14769
mp 14724 1403 14770
intro 14771
mp 192 14768 14772
intro 14773
dne 14774
intro 14775
gen 14776
intro 14777
gen 14778
mp 14728 14738 14779
mp 207 14719 14780
intro 14781
= 193 0
imp 14783 89
= 6 193
imp 14785 89
all 14786
imp 14787 89
imp 14784 14788
imp 198 14789
all 14790
= 0 0
imp 14792 89
= 0 193
imp 14794 89
all 14795
imp 14796 89
imp 14793 14797
ind 198
mp 14792 1403 1474
intro 14800
dne 14801
intro 14802
mp 14798 14799 14803
= 193 193
spec 14786 1 1403
refl 193
law 14807
mp 14805 14806 14808
intro 14809
intro 14810
intro 14811
gen 14812
mp 14791 14804 14813
mp 199 14782 14814
intro 14815
mp 186 14621 1403
spec 110 1 1403
spec 109 5 14818
subst 1395 5 1 1403 2124
mp 1408 14819 14820
mp 204 14817 14821
mp 7597 7598 14822
intro 14823
intro 14824
gen 14825
gen 14826
mp 190 14816 14827
intro 14828
nz 1
law 14830
+ 5 193
= 14832 2758
+ 1 6
= 14834 12179
= 6 0
imp 14835 14836
+ 1 168
= 14838 13
= 168 5
imp 14839 14840
all 14841
spec 46 193 1403
spec 14842 0 14843
spec 14837 5 14844
+ 17 6
= 14846 1
= 1 2760
refl 2758
law 14849
subst 14848 2758 5 2764 14850
subst 12150 5 2758 14851 1403
+ 17 2748
= 14853 1
+ 17 289
= 14855 12159
spec 9889 51 9890
spec 14856 1 14857
subst 14854 11067 12147 12157 14858
= 14846 25
refl 14832
law 14861
subst 14860 193 289 12193 14862
subst 14847 11066 12147 14859 14863
subst 14847 12147 7 12169 14864
subst 14847 7 2758 14852 14865
mp 14833 14845 14866
mp 14783 14831 14867
mp 89 1403 14868
intro 14869
gen 14870
mp 179 1403 14871
intro 14872
dne 14873
intro 14874
gen 14875
mp 182 14829 14876
intro 14877
spec 14326 1 1403
+ 356 5
= 14880 193
= 1 135
refl 25
law 14883
subst 14882 25 5 1403 14884
subst 1395 5 25 14885 2124
= 14880 1
+ 51 42
s 25
s 135
= 1 14890
= 14890 1
+ 42 51
+ 5 112
+ 14894 51
= 14895 1
+ 1 4242
spec 11068 17 11070
+ 1 2755
+ 5 4274
= 14900 8
refl 14899
law 14902
subst 14901 2755 4242 4273 14903
+ 14894 1
= 14905 9887
spec 22 17 9598
spec 14906 51 14907
subst 14896 14899 14897 14904 14908
subst 14896 14897 14888 14898 14909
s 42
= 1 14895
+ 42 0
s 14913
+ 14894 0
s 14915
= 14916 193
add0 42
law 14918
refl 14914
law 14920
subst 14917 14913 42 14919 14921
addS 42 0
law 14923
subst 14896 14914 14911 14922 14924
refl 14893
law 14926
subst 14912 14893 14911 14925 14927
= 14890 193
spec 4271 1 4272
refl 14889
law 14931
subst 14929 25 42 14930 14932
subst 14892 14911 14893 14928 14933
subst 14892 14893 14888 14910 14934
subst 14891 14889 14888 14935 14932
+ 4244 5
= 14937 1
+ 51 135
= 14939 289
refl 12159
law 14941
subst 14940 25 42 14930 14942
= 14671 4301
spec 11605 17 11606
spec 14944 1 14945
subst 14938 12159 14888 14943 14946
= 14880 13
refl 169
law 14949
subst 14948 168 4242 4288 14950
subst 14887 12158 14888 14947 14951
subst 14887 14888 14889 14936 14952
subst 14881 25 5 14886 14953
mp 170 14879 14954
intro 14955
mp 14328 1403 14956
intro 14957
gen 14958
mp 107 1403 14959
intro 14960
dne 14961
intro 14962
gen 14963
gen 14964
mp 176 14878 14965
intro 14966
spec 130 1 1403
+ 113 5
= 14969 18
= 4323 113
= 4322 112
imp 14971 14972
= 7050 8
= 7049 5
imp 14974 14975
all 14976
spec 40 113 1403
spec 14977 17 14978
spec 14973 5 14979
+ 4322 17
= 14981 1
+ 1 14894
+ 133 5
= 1 14984
= 14984 1
+ 4237 5
= 14987 1
+ 5 4270
spec 32 112 9905
+ 17 4322
= 14991 25
refl 9887
law 14993
subst 14992 113 4270 14655 14994
+ 4237 1
+ 17 128
= 14996 14997
spec 9555 112 9556
spec 14998 1 14999
subst 14988 9887 14989 14995 15000
subst 14988 14989 14983 14990 15001
= 14984 13
spec 5653 5 5654
refl 159
law 15005
subst 15003 135 14894 15004 15006
subst 14986 14905 14983 15002 15007
subst 14985 159 14983 15008 15006
+ 4270 5
+ 5 127
+ 15011 17
= 15012 1
+ 1 135
+ 5 133
= 15015 8
refl 15014
law 15017
subst 15016 135 14894 15004 15018
+ 15011 1
= 15020 4304
spec 22 112 9598
spec 15021 5 15022
subst 15013 15014 14983 15019 15023
= 14981 42
refl 14969
law 15026
subst 15025 113 4270 14655 15027
subst 14982 15010 14983 15024 15028
subst 14982 14983 159 15009 15029
subst 14982 159 18 1403 15030
mp 14970 14980 15031
mp 114 14968 15032
intro 15033
mp 132 1403 15034
intro 15035
gen 15036
mp 162 1403 15037
intro 15038
dne 15039
intro 15040
gen 15041
gen 15042
gen 15043
mp 167 14967 15044
intro 15045
= 5562 146
imp 15047 89
all 15048
imp 15049 89
= 5574 1125
imp 15051 89
all 15052
imp 15053 89
+ 5471 1360
+ 1125 15055
= 15056 146
spec 15052 15055 1403
+ 5476 64
+ 4087 15059
= 15060 1032
= 1 9442
refl 532
law 15063
subst 15062 532 127 1403 15064
subst 8392 127 532 15065 8394
* 9442 5
+ 5476 15067
+ 4087 15068
* 9442 1
= 15069 15070
= 1 4322
refl 113
law 15073
subst 15072 113 17 1403 15074
subst 4717 17 113 15075 4725
= 15069 1
+ 5471 854
+ 2904 15078
+ 64 15079
* 532 113
* 9442 4322
= 1 15082
= 15082 1
+ 5 252
* 15085 4270
+ 17 569
* 15087 15011
= 15088 1
+ 64 5471
+ 2904 854
+ 15090 15091
+ 2204 5476
+ 894 5954
+ 15093 15094
= 15095 1
+ 5471 15091
+ 64 15097
+ 5476 15094
+ 2204 15099
= 15100 10294
+ 5476 9525
+ 894 5477
= 15102 15103
spec 12595 2904 12596
spec 15104 854 15105
refl 15098
law 15107
subst 15101 15097 15079 15106 15108
+ 15093 1
+ 2204 5477
= 15110 15111
spec 10404 5471 10405
spec 15112 15091 15113
subst 15096 15098 15080 15109 15114
* 5 4270
* 252 4270
+ 15116 15117
* 17 15011
* 569 15011
+ 15119 15120
= 15121 1
+ 15090 15117
+ 15093 15120
= 15124 15110
= 15120 1
+ 1317 1125
+ 2830 4087
= 15128 1
+ 2904 1125
+ 894 4087
= 15131 9525
spec 10115 112 10116
refl 15130
law 15134
subst 15132 1125 854 15133 15135
+ 1 4087
= 15128 15137
refl 15127
law 15139
subst 15138 1317 2904 10117 15140
subst 15129 15130 15091 15136 15141
* 569 8
+ 2830 1737
= 15143 15144
* 576 8
+ 2838 1828
= 15146 15147
all 15148
spec 74 252 1403
spec 15149 1 15150
spec 15145 112 15151
subst 15126 15127 15091 15142 15152
refl 15123
law 15154
subst 15125 15117 15091 15153 15155
+ 1 15120
= 15121 15157
= 15119 1
+ 59 5471
+ 69 5476
= 15161 5478
refl 15160
law 15163
subst 15162 59 64 11650 15164
spec 9666 1 9667
spec 72 112 15166
subst 15159 15160 15090 15165 15167
refl 15118
law 15169
subst 15158 15116 15090 15168 15170
subst 15122 15123 15092 15156 15171
* 15087 1
+ 70 1737
= 15173 15174
* 135 1
+ 311 59
= 15176 15177
all 15178
spec 80 5 1403
spec 15179 252 15180
spec 15175 4270 15181
subst 15089 15118 15092 15172 15182
subst 15089 15092 15080 15115 15183
* 15085 113
* 15087 4322
= 15186 15173
refl 15185
law 15188
subst 15187 113 4270 14655 15189
* 1 4322
= 15082 15191
spec 9758 5 9759
refl 15081
law 15194
subst 15192 532 15085 15193 15195
subst 15084 15185 15086 15190 15196
subst 15084 15086 15080 15184 15197
subst 15083 15081 15080 15198 15195
+ 2904 5471
+ 64 15200
+ 854 15201
+ 894 5476
+ 2204 15203
+ 5954 15204
= 15205 1
+ 854 15200
+ 64 15207
+ 5954 15203
+ 2204 15209
= 15210 10294
= 15209 1
+ 854 5471
+ 2904 15213
+ 5954 5476
+ 894 15215
= 15216 9525
+ 5954 1
+ 1 5954
= 15218 15219
spec 15 854 1403
spec 15220 5471 15221
refl 15214
law 15223
subst 15217 15213 15078 15222 15224
+ 5954 9525
+ 894 15218
= 15226 15227
+ 5981 8
+ 5981 1
+ 5 15230
= 15229 15231
all 15232
spec 34 854 1403
spec 15233 2904 15234
spec 15228 5471 15235
subst 15212 15214 15079 15225 15236
refl 15208
law 15238
subst 15211 15207 15079 15237 15239
+ 5954 10294
+ 2204 15218
= 15241 15242
spec 15233 64 15234
spec 15243 15200 15244
subst 15206 15208 15080 15240 15245
* 532 1
+ 5471 15247
+ 854 15248
+ 5954 15068
= 15250 15218
= 15068 1
+ 64 2904
+ 5471 15253
+ 2204 894
+ 5476 15255
= 15256 1
+ 5471 2904
+ 64 15258
+ 5476 894
+ 2204 15260
= 15261 10294
spec 5479 2904 5480
refl 15259
law 15264
subst 15262 15258 15200 15263 15265
+ 5476 10294
= 15267 15111
spec 12595 64 12596
spec 15268 2904 15269
subst 15257 15259 15201 15266 15270
= 15068 5477
= 15067 1
* 15085 1
* 15087 5
= 15275 1
+ 59 1317
+ 69 2830
= 15278 1
+ 64 1317
+ 2204 2830
= 15281 10294
refl 15280
law 15283
subst 15282 1317 2904 10117 15284
= 15278 10121
refl 15277
law 15287
subst 15286 59 64 11650 15288
subst 15279 15280 15253 15285 15289
spec 15175 1 15181
subst 15276 15277 15253 15290 15291
= 15067 64
refl 15247
law 15294
subst 15293 532 15085 15193 15295
subst 15273 15274 15253 15292 15296
refl 15248
law 15298
subst 15272 15247 15253 15297 15299
subst 15252 15254 15201 15271 15300
refl 15249
law 15302
subst 15251 15248 15201 15301 15303
+ 1 15068
= 15069 15305
+ 1125 15248
refl 15307
law 15308
subst 15306 1125 854 15133 15309
subst 15077 15249 15202 15304 15310
subst 15077 15202 15080 15246 15311
subst 15077 15080 15081 15199 15312
subst 15071 113 17 15076 15313
subst 15061 532 127 15066 15314
mp 15057 15058 15315
intro 15316
mp 15054 1403 15317
intro 15318
gen 15319
mp 116 1403 15320
intro 15321
dne 15322
mp 15050 1403 15323
intro 15324
gen 15325
mp 131 1403 15326
intro 15327
dne 15328
intro 15329
intro 15330
gen 15331
gen 15332
gen 15333
gen 15334
mp 158 15046 15335
intro 15336
+ 4234 1
= 15338 133
imp 15339 89
all 15340
imp 15341 89
+ 1128 1
= 15343 4234
imp 15344 89
all 15345
imp 15346 89
+ 4234 8
= 15348 133
spec 15345 8 1403
+ 1128 18
= 15351 4270
+ 9442 1
= 15351 15353
= 15351 1
+ 5 4295
+ 1 15356
+ 532 113
+ 9442 4322
= 1 15359
= 15359 1
+ 15085 4270
+ 15087 15011
= 15363 1
+ 1 4295
+ 5 15365
spec 32 4295 9905
+ 252 4270
+ 5 15368
+ 569 15011
+ 17 15370
= 15371 25
= 15370 1
+ 1 4234
+ 5 1128
= 15375 8
spec 9758 112 9759
refl 15374
law 15378
subst 15376 4234 4295 15377 15379
+ 576 8
+ 5 1756
= 15381 15382
all 15383
spec 34 252 1403
spec 15384 1 15385
spec 4262 112 15386
subst 15373 15374 15365 15380 15387
refl 15369
law 15389
subst 15372 15368 15365 15388 15390
+ 15087 1
+ 17 1663
= 15392 15393
spec 9555 252 9556
spec 15394 4270 15395
subst 15364 15369 15366 15391 15396
subst 15364 15366 15357 15367 15397
+ 15085 113
+ 15087 4322
= 15400 15392
refl 15399
law 15402
subst 15401 113 4270 14655 15403
+ 1 4322
= 15359 15405
refl 15358
law 15407
subst 15406 532 15085 15193 15408
subst 15361 15399 15362 15404 15409
subst 15361 15362 15357 15398 15410
subst 15360 15358 15357 15411 15408
+ 4295 13
+ 127 569
+ 15414 9607
= 15415 1
+ 1 15085
+ 112 15417
+ 5 15087
+ 127 15419
= 15420 1
+ 112 15085
+ 1 15422
+ 127 15087
+ 5 15424
= 15425 8
+ 127 25
= 15427 14997
spec 10045 5 10046
spec 15428 252 15429
refl 15423
law 15431
subst 15426 15422 15356 15430 15432
spec 4305 15085 10053
subst 15421 15423 15357 15433 15434
+ 252 13
+ 112 15436
+ 569 9607
+ 127 15438
= 15439 128
= 15438 1
+ 1 532
+ 5 9442
= 15443 8
refl 15442
law 15445
subst 15444 532 15085 15193 15446
spec 4262 5 15386
subst 15441 15442 15417 15447 15448
refl 15437
law 15450
subst 15440 15436 15417 15449 15451
+ 15414 1
+ 127 1663
= 15453 15454
+ 532 1
= 15456 10042
all 15457
spec 23 112 1403
spec 15458 252 15459
spec 15455 13 15460
subst 15416 15437 15418 15452 15461
subst 15416 15418 15357 15435 15462
+ 4295 8
+ 15414 18
= 15465 15453
refl 15464
law 15467
subst 15466 8 13 9847 15468
+ 1 18
= 15351 15470
refl 15348
law 15472
subst 15471 4234 4295 15377 15473
subst 15355 15464 15413 15469 15474
subst 15355 15413 15357 15463 15475
subst 15355 15357 15358 15412 15476
subst 15354 113 17 15076 15477
subst 15352 532 127 15066 15478
mp 15349 15350 15479
intro 15480
mp 15347 1403 15481
intro 15482
gen 15483
mp 116 1403 15484
intro 15485
dne 15486
mp 15342 1403 15487
intro 15488
gen 15489
mp 131 1403 15490
intro 15491
dne 15492
intro 15493
intro 15494
gen 15495
gen 15496
gen 15497
gen 15498
mp 145 15337 15499
intro 15500
= 4303 17
spec 14242 8 1403
+ 252 18
= 15504 1
= 15504 13
= 1 7049
subst 15507 4322 112 1403 7179
refl 112
law 15509
subst 11396 112 4322 15508 15510
+ 1 15011
+ 7049 5
= 1 15513
= 15513 1
+ 7358 5
= 15516 1
+ 5 5652
spec 32 127 9905
+ 17 532
= 15520 25
spec 4251 1 4252
refl 4304
law 15523
subst 15521 128 5652 15522 15524
+ 7358 1
+ 17 1255
= 15526 15527
spec 9555 127 9556
spec 15528 1 15529
subst 15517 4304 15518 15525 15530
subst 15517 15518 15512 15519 15531
= 15513 13
spec 4251 5 4252
refl 4323
law 15535
subst 15533 4322 15011 15534 15536
subst 15515 15020 15512 15532 15537
subst 15514 4323 15512 15538 15536
+ 127 13
+ 252 9607
= 15541 1
+ 5 7049
= 15543 8
refl 15405
law 15545
subst 15544 4322 15011 15534 15546
spec 4263 1 4264
spec 10044 5 15548
subst 15542 15405 15512 15547 15549
= 15504 1255
refl 4303
law 15552
subst 15551 8 13 9847 15553
subst 15505 15540 15512 15550 15554
subst 15505 15512 4323 15539 15555
subst 15506 4322 112 15511 15556
subst 15505 113 17 15076 15557
mp 15502 15503 15558
intro 15559
mp 14244 1403 15560
intro 15561
gen 15562
mp 116 1403 15563
intro 15564
dne 15565
mp 9113 1403 15566
intro 15567
gen 15568
mp 116 1403 15569
intro 15570
dne 15571
intro 15572
intro 15573
gen 15574
gen 15575
gen 15576
mp 126 15501 15577
intro 15578
= 2758 1
spec 106 0 1403
= 2760 1
subst 15582 5 1 1403 2764
mp 15580 15581 15583
intro 15584
intro 15585
gen 15586
gen 15587
mp 111 15579 15588
intro 15589
= 5482 193
spec 100 51 1403
= 1 6
subst 15593 193 289 12193 14808
subst 12178 289 193 15594 12176
mp 15591 15592 15595
intro 15596
gen 15597
mp 103 15590 15598
intro 15599
spec 95 1 1403
spec 3 1 1403
mp 3 15601 15602
intro 15603
gen 15604
mp 98 15600 15605
intro 15606
= 12179 1
spec 90 0 1403
mp 15608 15609 12183
intro 15610
gen 15611
mp 93 15607 15612
intro 15613
* 69 193
* 5 193
* 17 15616
= 15615 15617
imp 84 15618
all 15619
* 59 0
* 1 0
* 5 15622
= 15621 15623
ind 84
* 69 0
= 15626 1
* 5 0
= 4865 70
= 1 15628
mul0 1
law 15631
refl 15622
law 15633
subst 15630 15622 0 15632 15634
refl 15628
law 15636
subst 15629 0 15622 15635 15637
= 1 4865
mul0 5
law 15640
subst 15639 15628 0 15641 15637
subst 1465 15628 15623 15638 15642
mul0 59
law 15644
subst 15627 0 15623 15643 15645
mp 15624 15625 15646
* 406 6
= 15648 1
+ 82 69
* 406 5
+ 15651 406
= 15652 1
+ 83 69
+ 12818 406
= 15655 1
+ 59 5
* 17 15657
+ 69 17
* 112 15659
= 15660 311
* 17 6
= 1 15662
mulS 5 1
law 15664
refl 15616
law 15666
subst 15663 15616 15657 15665 15667
refl 15658
law 15669
subst 15661 15657 15616 15668 15670
= 1 15660
+ 69 1
* 112 15673
+ 12818 311
= 15674 15675
spec 10470 59 10471
spec 15676 5 15677
subst 15672 15658 15654 15678 15670
subst 15656 15658 15617 15671 15679
= 15652 11952
refl 15650
law 15682
subst 15681 82 83 1403 15683
subst 15653 15654 15617 15680 15684
mulS 69 1
law 15686
subst 15649 15650 15617 15685 15687
intro 15688
gen 15689
mp 15620 15647 15690
gen 15691
gen 15692
mp 87 15614 15693
intro 15694
+ 112 17
* 15696 5
= 15697 1
* 1 18
* 5 15696
= 15700 1
+ 1308 64
+ 5471 2204
= 15703 1
+ 70 64
+ 148 2204
= 15706 4809
spec 66 1 1403
spec 65 5 15708
refl 15705
law 15710
subst 15707 64 59 15709 15711
+ 1 2204
= 15703 15713
spec 65 17 15708
refl 15702
law 15716
subst 15714 1308 70 15715 15717
subst 15704 15705 77 15712 15718
* 5 113
+ 5471 59
= 15720 15721
spec 73 17 9702
spec 15722 5 15723
subst 15701 15702 77 15719 15724
* 15696 1
* 1 15696
= 15726 15727
spec 66 18 1403
spec 15728 1 15729
subst 15698 15699 77 15725 15730
gen 15731
gen 15732
gen 15733
mp 81 15695 15734
intro 15735
* 17 14832
* 17 193
+ 69 15738
= 15737 15739
imp 72 15740
all 15741
* 5 12179
+ 59 15628
= 15743 15744
ind 72
* 17 2758
= 15747 1
= 69 1
+ 59 0
+ 69 0
= 15751 15673
refl 15750
law 15753
subst 15752 0 15628 15642 15754
= 1 15751
add0 59
law 15757
subst 15756 15750 59 15758 15754
subst 15749 15750 15744 15755 15759
= 15747 70
refl 15743
law 15762
subst 15761 12179 1 12183 15763
subst 15748 59 15744 15760 15764
mp 15745 15746 15765
* 112 14846
= 15767 1
* 17 9
s 18
* 112 15770
= 15771 1
+ 68 17
* 112 18
+ 15774 112
= 15775 1
+ 71 17
+ 406 148
+ 15778 112
= 15779 1
+ 70 17
+ 69 15781
+ 148 112
+ 406 15783
+ 406 1
= 15784 15785
* 112 6
= 1 15787
mulS 17 1
law 15789
refl 15738
law 15791
subst 15788 15738 15781 15790 15792
refl 15782
law 15794
subst 15786 15781 15738 15793 15795
+ 15778 1
+ 406 4809
= 15797 15798
+ 3861 5
+ 15800 1
+ 3861 8
= 15801 15802
all 15803
spec 23 69 1403
spec 15804 70 15805
spec 15799 17 15806
subst 15780 15782 15739 15796 15807
= 15775 4270
refl 15773
law 15810
subst 15809 68 71 1403 15811
subst 15776 15777 15739 15808 15812
mulS 17 8
law 15814
subst 15772 15773 15739 15813 15815
= 15767 311
addS 5 1
law 15818
refl 15737
law 15820
subst 15817 14832 9 15819 15821
subst 15768 15769 15739 15816 15822
intro 15823
gen 15824
mp 15742 15766 15825
gen 15826
gen 15827
mp 75 15736 15828
intro 15829
= 15616 13678
imp 65 15831
all 15832
= 15622 48
ind 65
= 15628 1
* 0 5
= 1 15837
spec 49 1 1403
refl 48
law 15840
subst 15838 48 0 15839 15841
subst 15836 0 48 15842 15632
mp 15834 15835 15843
= 15662 1
= 15659 1
+ 64 5
* 6 17
= 1 15848
spec 62 1 1403
spec 61 5 15850
refl 13678
law 15852
subst 15849 13678 15847 15851 15853
= 15659 42
refl 15657
law 15856
subst 15855 59 64 1403 15857
subst 15846 15847 13678 15854 15858
subst 15845 15657 13678 15859 15665
intro 15860
gen 15861
mp 15833 15844 15862
gen 15863
mp 67 15830 15864
intro 15865
* 6 193
+ 15616 193
= 15867 15868
imp 61 15869
all 15870
+ 15622 0
= 13802 15872
ind 61
= 13806 1
+ 15628 0
= 1 15876
add0 15622
law 15878
refl 15872
law 15880
subst 15877 15872 15622 15879 15881
subst 1465 15622 15872 15882 15635
subst 15875 0 15872 15883 13810
mp 15873 15874 15884
* 168 6
= 15886 1
+ 12401 168
= 15888 1
+ 60 6
+ 69 5
+ 15891 168
= 15892 1
+ 60 5
s 15894
+ 15891 17
s 15896
= 15897 1
+ 15657 1
s 15899
+ 15659 5
s 15901
= 15902 1
+ 15657 193
+ 15659 6
= 15905 14834
refl 15904
law 15907
subst 15906 15657 15616 15668 15908
= 1 15905
addS 15657 1
law 15911
subst 15910 15904 15900 15912 15908
subst 15903 15904 15868 15909 15913
= 15897 193
+ 15891 1
+ 15673 5
= 15916 15917
+ 502 1
+ 15785 5
= 15919 15920
all 15921
spec 29 59 1403
spec 15922 1 15923
spec 15918 5 15924
refl 15895
law 15926
subst 15915 15894 15899 15925 15927
subst 15898 15900 15868 15914 15928
addS 60 5
law 15930
subst 15893 15895 15868 15929 15931
= 15888 14838
subst 15933 58 60 1403 13930
subst 15889 15890 15868 15932 15934
mulS 6 1
law 15936
subst 15887 13928 15868 15935 15937
intro 15938
gen 15939
mp 15871 15885 15940
gen 15941
mp 63 15866 15942
intro 15943
* 51 193
= 15945 193
imp 56 15946
all 15947
* 51 0
= 15949 0
ind 56
mul0 51
law 15952
mp 15950 15951 15953
* 51 6
= 15955 1
+ 55 51
+ 218 51
= 15958 1
+ 55 0
s 15960
+ 218 0
s 15962
= 15963 1
s 55
= 219 193
refl 15965
law 15967
subst 15966 55 1 1403 15968
= 15963 193
add0 55
law 15971
refl 15961
law 15973
subst 15970 15960 55 15972 15974
subst 15964 15965 193 15969 15975
addS 55 0
law 15977
subst 15959 15961 193 15976 15978
mulS 51 1
law 15980
subst 15956 15957 193 15979 15981
intro 15982
gen 15983
mp 15948 15954 15984
mp 57 15944 15985
intro 15986
= 9649 1
+ 15622 1
+ 15628 5
= 15990 1
= 15990 13
refl 15989
law 15993
subst 15992 15622 0 15632 15994
subst 15991 2 1 15602 15995
mulS 1 0
law 15997
subst 15988 15989 1 15996 15998
gen 15999
mp 54 15987 16000
intro 16001
* 0 193
= 16003 0
imp 49 16004
all 16005
* 0 0
= 16007 0
ind 49
mul0 0
law 16010
mp 16008 16009 16011
* 0 6
= 16013 1
+ 48 0
+ 15837 0
= 16016 1
add0 48
law 16018
subst 16017 48 0 1403 16019
mulS 0 1
law 16021
subst 16014 16015 0 16020 16022
intro 16023
gen 16024
mp 16006 16012 16025
mp 50 16002 16026
intro 16027
= 113 25
imp 16029 4713
= 128 8
= 127 5
imp 16031 16032
all 16033
spec 40 17 1403
spec 16034 5 16035
spec 16030 1 16036
= 135 1
= 14894 1
spec 14 5 12175
subst 16039 13 8 16040 1403
subst 16038 42 8 16041 14930
mp 36 16037 16042
intro 16043
gen 16044
gen 16045
gen 16046
mp 47 16028 16047
intro 16048
+ 17 193
= 16050 14832
imp 16051 37
imp 38 16052
all 16053
= 2758 12179
imp 16055 104
ind 38
subst 15582 12179 1 12183 1403
subst 4612 2758 1 16058 14851
intro 16059
mp 16056 16057 16060
= 14889 9
inj 25 8
law 16063
+ 112 6
= 16065 1
subst 16066 14832 9 15819 1403
= 1 16065
addS 17 1
law 16069
refl 16050
law 16071
subst 16068 16050 14889 16070 16072
subst 14892 16050 9 16067 16073
mp 16062 16064 16074
mp 36 1403 16075
intro 16076
intro 16077
gen 16078
mp 16054 16061 16079
gen 16080
gen 16081
mp 41 16049 16082
intro 16083
+ 112 18
= 16085 1
+ 15696 5
= 16087 1
+ 9607 1
+ 17 112
+ 16090 1
= 16091 10321
spec 9555 17 9556
spec 16092 1 16093
= 16087 13
spec 4271 5 4272
refl 19
law 16097
subst 16095 18 9607 16096 16098
subst 16088 16089 31 16094 16099
= 1 16087
+ 15696 1
= 16102 10320
spec 4325 5 4326
spec 16103 1 16104
subst 16101 19 20 16105 16098
subst 16086 19 31 16100 16106
gen 16107
gen 16108
gen 16109
mp 35 16084 16110
intro 16111
+ 17 13
+ 135 17
= 1 16114
spec 4325 1 4326
spec 9554 5 16116
refl 26
law 16118
subst 16115 26 16113 16117 16119
= 16085 113
refl 20
law 16122
subst 16121 8 13 9847 16123
subst 16086 16113 26 16120 16124
subst 16088 20 26 16125 16105
gen 16126
gen 16127
gen 16128
mp 30 16112 16129
intro 16130
+ 18 193
+ 17 14832
= 16132 16133
imp 21 16134
all 16135
+ 8 0
+ 5 12179
= 16137 16138
ind 21
+ 18 0
= 16141 1
= 18 25
= 1 2758
refl 12179
law 16145
subst 16144 12179 1 12183 16146
refl 8
law 16148
subst 16143 1 12179 16147 16149
add0 8
law 16151
subst 16142 8 16138 16150 16152
mp 16139 16140 16153
+ 15696 6
= 16155 1
s 19
s 16087
= 16158 1
s 20
s 16085
= 16161 1
+ 17 9
+ 112 15770
= 16164 113
= 1 14846
subst 16166 14832 9 15819 14862
refl 16163
law 16168
subst 16165 9 14832 16167 16169
= 1 16164
addS 17 8
law 16172
subst 16171 16163 16160 16173 16169
subst 16162 16163 16133 16170 16174
= 16158 193
refl 16157
law 16177
subst 16176 19 20 1403 16178
subst 16159 16160 16133 16175 16179
addS 18 1
law 16181
subst 16156 16157 16133 16180 16182
intro 16183
gen 16184
mp 16136 16154 16185
gen 16186
gen 16187
mp 24 16131 16188
intro 16189
= 14832 12142
imp 14 16191
all 16192
= 12179 2
ind 14
+ 0 5
= 1 16196
refl 2
law 16198
subst 16197 2 1 15602 16199
subst 15580 1 2 16200 12183
mp 16194 16195 16201
= 15770 1
s 13
= 1 12145
spec 11 1 1403
spec 10 5 16206
subst 16205 12142 16204 16207 12195
= 15770 193
refl 9
law 16210
subst 16209 8 13 1403 16211
subst 16203 16204 12142 16208 16212
subst 14847 9 12142 16213 15819
intro 16214
gen 16215
mp 16193 16202 16216
gen 16217
mp 16 16190 16218
intro 16219
+ 6 193
s 14832
= 16221 16222
imp 10 16223
all 16224
+ 193 0
= 16226 12180
ind 10
+ 6 0
= 16229 1
subst 14785 1 12179 16147 14808
add0 193
law 16232
subst 16230 193 12180 16231 16233
mp 16227 16228 16234
+ 168 6
= 16236 1
s 7
s 12148
= 16239 1
s 9
s 15770
= 16242 193
refl 16241
law 16244
subst 16243 9 14832 16167 16245
= 16239 193
refl 16238
law 16248
subst 16247 7 9 1403 16249
subst 16240 16241 16222 16246 16250
addS 6 1
law 16252
subst 16237 16238 16222 16251 16253
intro 16254
gen 16255
mp 16225 16235 16256
gen 16257
mp 12 16220 16258
intro 16259
+ 0 193
= 16261 193
imp 3 16262
all 16263
+ 0 0
= 16265 0
ind 3
add0 0
law 16268
mp 16266 16267 16269
+ 0 6
= 16271 1
s 2
s 16196
= 16274 193
refl 16273
law 16276
subst 16275 2 1 1403 16277
addS 0 1
law 16279
subst 16272 16273 193 16278 16280
intro 16281
gen 16282
mp 16264 16270 16283
mp 4 16260 16284"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 8
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part10.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 8 result9
    (link Peanis.Theory.pa target part9.rest 1 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n0 = 0) → False) → (∀ n2 : Nat, ((((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1)))) → False)) → False) → ((∀ n3 : Nat, ((((((∀ n4 : Nat, (((n1 + n4) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n0 = 0) → (n2 = 0)) → (((((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n4 * n3) = n0) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → (((n0 = 0) → False) → (((∀ n4 : Nat, (((n1 * n4) = n3) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1)))) → False)) → False) → False) → (n2 = 0)) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n0 = 0) → False) → (∀ n2 : Nat, (((((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1))))) → (∃ n3 : Nat, (((∃ n4 : Nat, ((n1 + n4) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n0 = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) ∧ ((n4 * n3) = n0))) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) → (((n0 = 0) → False) → ((∃ n4 : Nat, ((n1 * n4) = n3)) → False)))))))) ∧ ((((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1))))) → False) → (n2 = 0))) → (∃ n3 : Nat, (((Nat.succ n2) + n3) = n0))))))) :=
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
