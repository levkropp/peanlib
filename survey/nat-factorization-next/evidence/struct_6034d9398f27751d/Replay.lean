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
imp 25 7
v n3
= 4 27
imp 28 7
all 29
imp 30 7
v n4
= 11 32
imp 33 7
all 34
imp 35 7
= 3 27
imp 18 37
imp 36 38
all 39
imp 40 7
imp 31 41
imp 42 7
+ 32 3
= 44 1
imp 45 7
all 46
imp 47 7
= 12 0
imp 48 49
= 32 0
imp 51 49
* 1 5
s 53
= 4 54
imp 55 7
all 56
imp 57 7
* 3 54
+ 59 1
= 12 60
imp 61 7
all 62
imp 63 7
imp 64 7
imp 58 65
imp 66 7
s 12
+ 68 3
v n8
= 69 70
imp 71 7
all 72
imp 73 7
s 5
+ 75 3
* 68 27
s 77
= 76 78
imp 79 7
all 80
imp 81 7
* 3 78
+ 83 5
= 32 84
imp 85 7
all 86
imp 87 7
imp 88 7
imp 82 89
imp 90 7
v n9
* 5 92
s 93
+ 94 3
s 68
* 96 27
s 97
= 95 98
imp 99 7
all 100
imp 101 7
* 3 98
+ 103 93
= 32 104
imp 105 7
all 106
imp 107 7
imp 108 7
imp 102 109
imp 110 7
imp 91 111
imp 74 112
all 113
all 114
s 27
+ 116 3
v n6
s 118
* 119 5
s 120
= 117 121
imp 122 7
all 123
imp 124 7
* 3 121
+ 126 27
= 12 127
imp 128 7
all 129
imp 130 7
imp 131 7
imp 125 132
imp 133 7
imp 134 7
imp 115 135
imp 136 7
imp 137 7
imp 67 138
imp 139 7
imp 140 7
all 141
imp 142 7
imp 143 7
all 144
imp 145 7
* 3 5
v n5
= 147 148
imp 149 7
imp 146 150
imp 151 7
imp 152 7
all 153
imp 154 7
= 4 32
imp 156 7
all 157
imp 158 7
imp 51 7
* 32 3
= 161 5
imp 162 7
all 163
imp 164 7
imp 165 7
imp 160 166
imp 159 167
imp 168 7
imp 155 169
imp 170 7
imp 171 7
imp 52 172
imp 173 7
imp 174 7
imp 50 175
imp 176 7
imp 177 7
all 178
imp 179 7
imp 43 180
imp 43 7
= 5 0
imp 182 183
imp 184 7
imp 181 185
imp 186 7
= 69 118
imp 188 7
all 189
imp 190 7
v n7
* 5 192
s 193
+ 194 3
= 195 98
imp 196 7
all 197
imp 198 7
+ 103 193
= 32 200
imp 201 7
all 202
imp 203 7
imp 204 7
imp 199 205
imp 206 7
imp 91 207
imp 191 208
all 209
all 210
s 32
* 212 5
s 213
= 117 214
imp 215 7
all 216
imp 217 7
* 3 214
+ 219 27
= 12 220
imp 221 7
all 222
imp 223 7
imp 224 7
imp 218 225
imp 226 7
imp 227 7
imp 211 228
imp 229 7
imp 230 7
imp 67 231
imp 232 7
imp 233 7
all 234
imp 235 7
imp 236 7
all 237
imp 238 7
imp 239 17
imp 187 240
all 241
all 242
imp 26 243
all 244
all 245"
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
= 5 1
= 25 5
imp 100 89
all 101
imp 102 89
imp 99 103
all 104
all 105
v n3
+ 107 1
= 108 17
imp 109 89
all 110
imp 111 89
= 108 5
imp 113 89
all 114
imp 115 89
imp 103 116
imp 112 117
all 118
all 119
all 120
v n4
+ 122 1
= 123 107
imp 124 89
all 125
imp 126 89
+ 122 17
+ 128 1
+ 107 5
= 129 130
imp 131 89
all 132
imp 133 89
imp 103 134
imp 127 135
all 136
all 137
all 138
all 139
* 122 17
+ 141 1
* 107 5
= 142 143
imp 144 89
all 145
imp 146 89
imp 103 147
imp 127 148
all 149
all 150
all 151
all 152
s 17
+ 154 1
= 155 6
imp 156 89
all 157
imp 158 89
imp 103 159
all 160
all 161
= 7 5
imp 163 89
all 164
imp 165 89
imp 166 89
all 167
= 1 0
imp 169 89
s 1
= 5 171
imp 172 89
all 173
imp 174 89
imp 170 175
all 176
imp 103 89
= 8 17
imp 179 89
all 180
imp 181 89
imp 178 182
all 183
all 184
imp 99 89
= 155 5
imp 187 89
all 188
imp 189 89
imp 186 190
imp 103 191
all 192
all 193
imp 182 99
imp 103 195
all 196
all 197
= 7 17
imp 199 89
all 200
imp 201 89
imp 178 202
all 203
all 204
s 122
+ 206 1
v n5
s 208
= 207 209
imp 210 89
all 211
imp 212 89
* 206 5
+ 214 107
= 215 208
* 206 1
+ 217 17
= 218 208
imp 219 182
imp 216 220
imp 213 221
all 222
all 223
all 224
all 225
all 226
all 227
s 107
= 155 229
imp 230 89
all 231
imp 232 89
* 229 1
+ 234 17
= 235 122
imp 236 89
all 237
imp 238 89
imp 239 89
imp 233 240
imp 241 89
= 7 229
imp 243 89
all 244
imp 245 89
+ 234 5
= 247 122
imp 248 89
all 249
imp 250 89
imp 251 89
imp 246 252
imp 253 89
imp 254 99
imp 242 255
all 256
all 257
all 258
all 259
* 154 107
s 261
= 7 262
imp 263 89
all 264
imp 265 89
* 1 262
+ 267 5
= 122 268
imp 269 89
all 270
imp 271 89
imp 272 89
imp 266 273
imp 274 89
* 262 1
+ 276 5
= 277 122
imp 278 89
all 279
imp 280 89
imp 281 89
imp 266 282
imp 283 89
imp 275 284
all 285
all 286
all 287
all 288
* 229 122
s 290
= 155 291
imp 292 89
all 293
imp 294 89
* 1 291
+ 296 17
= 208 297
imp 298 89
all 299
imp 300 89
imp 301 89
imp 295 302
imp 303 89
= 7 291
imp 305 89
all 306
imp 307 89
+ 296 5
= 208 309
imp 310 89
all 311
imp 312 89
imp 313 89
imp 308 314
imp 315 89
imp 316 99
imp 304 317
all 318
all 319
all 320
all 321
all 322
s 51
+ 324 1
* 51 5
s 326
= 325 327
imp 328 89
all 329
imp 330 89
* 1 327
+ 332 51
= 17 333
imp 334 89
all 335
imp 336 89
imp 337 89
imp 331 338
imp 339 89
= 155 0
imp 341 89
all 342
imp 343 89
v n6
* 5 345
s 346
+ 347 1
s 154
* 349 107
s 350
= 348 351
imp 352 89
all 353
imp 354 89
* 1 351
+ 356 346
= 122 357
imp 358 89
all 359
imp 360 89
imp 361 89
imp 355 362
imp 363 89
imp 275 364
imp 344 365
all 366
all 367
+ 229 1
= 369 327
imp 370 89
all 371
imp 372 89
+ 332 107
= 17 374
imp 375 89
all 376
imp 377 89
imp 378 89
imp 373 379
imp 380 89
imp 381 89
imp 368 382
imp 383 89
imp 384 89
imp 340 385
imp 386 89
imp 387 89
all 388
imp 389 89
imp 390 89
all 391
imp 392 89
= 1 51
imp 393 394
all 395
all 396
v n7
* 5 398
s 399
+ 400 1
= 401 351
imp 402 89
all 403
imp 404 89
+ 356 399
= 122 406
imp 407 89
all 408
imp 409 89
imp 410 89
imp 405 411
imp 412 89
imp 275 413
imp 344 414
all 415
all 416
imp 417 382
imp 418 89
imp 419 89
imp 340 420
imp 421 89
imp 422 89
all 423
imp 424 89
imp 425 89
all 426
imp 427 89
v n8
* 5 429
s 430
+ 431 1
= 432 351
imp 433 89
all 434
imp 435 89
+ 356 430
= 122 437
imp 438 89
all 439
imp 440 89
imp 441 89
imp 436 442
imp 443 89
imp 275 444
imp 344 445
all 446
all 447
imp 448 382
imp 449 89
imp 450 89
imp 340 451
imp 452 89
imp 453 89
all 454
imp 455 89
imp 456 89
all 457
imp 458 89
imp 459 394
hyp
spec 396 17 461
spec 460 1 462
= 155 208
imp 464 89
all 465
imp 466 89
imp 467 445
all 468
all 469
* 229 5
s 471
= 207 472
imp 473 89
all 474
imp 475 89
* 1 472
+ 477 122
= 17 478
imp 479 89
all 480
imp 481 89
imp 482 89
imp 476 483
imp 484 89
imp 485 89
imp 470 486
imp 487 89
imp 488 89
imp 340 489
imp 490 89
imp 491 89
all 492
imp 493 89
imp 494 89
all 495
imp 496 89
= 325 107
imp 498 89
all 499
imp 500 89
= 59 122
imp 502 89
all 503
imp 504 89
imp 394 89
= 1 107
imp 506 507
imp 505 508
all 509
imp 510 89
imp 501 511
imp 512 89
imp 513 89
= 123 51
imp 515 89
all 516
imp 517 89
= 17 0
imp 518 519
= 122 0
imp 521 519
= 155 429
imp 523 89
all 524
imp 525 89
v n9
* 5 527
s 528
+ 529 1
= 530 351
imp 531 89
all 532
imp 533 89
+ 356 528
= 122 535
imp 536 89
all 537
imp 538 89
imp 539 89
imp 534 540
imp 541 89
imp 275 542
imp 526 543
all 544
all 545
s 345
* 547 5
s 548
= 369 549
imp 550 89
all 551
imp 552 89
* 1 549
+ 554 107
= 17 555
imp 556 89
all 557
imp 558 89
imp 559 89
imp 553 560
imp 561 89
imp 562 89
imp 546 563
imp 564 89
imp 565 89
imp 340 566
imp 567 89
imp 568 89
all 569
imp 570 89
imp 571 89
all 572
imp 573 89
= 64 208
imp 575 89
imp 574 576
imp 577 89
imp 578 89
all 579
imp 580 89
= 325 122
imp 582 89
all 583
imp 584 89
imp 521 89
* 122 1
= 587 5
imp 588 89
all 589
imp 590 89
imp 591 89
imp 586 592
imp 585 593
imp 594 89
imp 581 595
imp 596 89
imp 597 89
imp 522 598
imp 599 89
imp 600 89
imp 520 601
imp 602 89
imp 603 89
all 604
imp 605 89
imp 513 606
= 5 0
imp 514 608
imp 609 89
imp 607 610
mp 609 461 461
intro 612
intro 613
mp 611 461 614
intro 615
dne 616
mp 514 617 461
subst 497 5 0 618 461
mp 428 463 619
intro 620
intro 621
gen 622
gen 623
intro 624
gen 625
gen 626
intro 627
= 5 51
= 17 51
* 51 17
s 631
= 207 632
imp 633 89
all 634
imp 635 89
* 1 632
+ 637 122
= 107 638
imp 639 89
all 640
imp 641 89
imp 642 89
imp 636 643
imp 644 89
= 7 632
imp 646 89
all 647
imp 648 89
+ 637 5
= 107 650
imp 651 89
all 652
imp 653 89
imp 654 89
imp 649 655
imp 656 89
= 107 1
imp 657 658
imp 645 659
* 51 107
s 661
= 155 662
imp 663 89
all 664
imp 665 89
* 1 662
+ 667 17
= 122 668
imp 669 89
all 670
imp 671 89
imp 672 89
imp 666 673
imp 674 89
= 7 662
imp 676 89
all 677
imp 678 89
+ 667 5
= 122 680
imp 681 89
all 682
imp 683 89
imp 684 89
imp 679 685
imp 686 89
imp 687 99
imp 675 688
all 689
= 345 297
imp 691 89
all 692
imp 693 89
imp 694 89
imp 295 695
imp 696 89
= 345 309
imp 698 89
all 699
imp 700 89
imp 701 89
imp 308 702
imp 703 89
imp 704 99
imp 697 705
all 706
all 707
all 708
spec 322 5 461
spec 709 1 710
spec 320 0 711
spec 690 17 712
spec 660 51 713
mp 381 714 461
mp 340 715 461
intro 716
mp 381 461 461
intro 718
intro 719
mp 383 461 720
intro 721
dne 722
mp 381 717 723
intro 724
mp 368 461 461
intro 726
intro 727
mp 383 461 728
intro 729
dne 730
mp 368 725 731
intro 732
mp 384 461 461
intro 734
intro 735
mp 386 461 736
intro 737
dne 738
mp 384 733 739
intro 740
mp 340 461 461
intro 742
intro 743
mp 386 461 744
intro 745
dne 746
mp 340 741 747
intro 748
mp 387 749 461
mp 630 461 750
intro 751
gen 752
mp 389 461 753
intro 754
dne 755
mp 629 461 756
intro 757
gen 758
mp 392 461 759
intro 760
dne 761
intro 762
gen 763
gen 764
mp 397 628 765
intro 766
* 291 1
+ 768 5
= 769 208
imp 770 89
all 771
imp 772 89
imp 773 89
imp 308 774
imp 775 89
+ 768 17
= 777 208
imp 778 89
all 779
imp 780 89
imp 781 89
imp 295 782
imp 783 89
* 206 208
s 785
= 369 786
imp 787 89
all 788
imp 789 89
* 786 1
+ 791 107
= 792 345
imp 793 89
all 794
imp 795 89
imp 796 89
imp 790 797
imp 798 89
= 7 786
imp 800 89
all 801
imp 802 89
+ 791 5
= 804 345
imp 805 89
all 806
imp 807 89
imp 808 89
imp 803 809
imp 810 89
= 17 1
imp 811 812
imp 799 813
* 209 345
s 815
= 155 816
imp 817 89
all 818
imp 819 89
* 816 1
+ 821 17
= 822 398
imp 823 89
all 824
imp 825 89
imp 826 89
imp 820 827
imp 828 89
= 7 816
imp 830 89
all 831
imp 832 89
+ 821 5
= 834 398
imp 835 89
all 836
imp 837 89
imp 838 89
imp 833 839
imp 840 89
imp 841 99
imp 829 842
all 843
= 235 429
imp 845 89
all 846
imp 847 89
imp 848 89
imp 233 849
imp 850 89
= 247 429
imp 852 89
all 853
imp 854 89
imp 855 89
imp 246 856
imp 857 89
imp 858 99
imp 851 859
all 860
all 861
spec 259 122 461
spec 862 261 863
spec 844 5 864
spec 814 1 865
* 1 786
+ 867 5
= 345 868
imp 869 89
all 870
imp 871 89
imp 872 89
imp 803 873
imp 874 89
imp 875 811
* 154 345
s 877
= 7 878
imp 879 89
all 880
imp 881 89
* 1 878
+ 883 5
= 398 884
imp 885 89
all 886
imp 887 89
imp 888 89
imp 882 889
imp 890 89
* 878 1
+ 892 5
= 893 398
imp 894 89
all 895
imp 896 89
imp 897 89
imp 882 898
imp 899 89
imp 891 900
all 901
= 429 268
imp 903 89
all 904
imp 905 89
imp 906 89
imp 266 907
imp 908 89
= 277 429
imp 910 89
all 911
imp 912 89
imp 913 89
imp 266 914
imp 915 89
imp 909 916
all 917
all 918
spec 288 122 461
spec 919 107 920
spec 902 17 921
spec 876 5 922
mp 304 923 461
mp 784 866 924
spec 876 1 922
mp 316 926 461
mp 776 925 927
intro 928
intro 929
gen 930
gen 931
gen 932
gen 933
gen 934
mp 323 767 935
intro 936
mp 266 461 461
intro 938
intro 939
mp 274 461 940
intro 941
dne 942
mp 266 461 943
mp 272 461 461
intro 945
intro 946
mp 274 461 947
intro 948
dne 949
spec 779 1 461
* 291 5
+ 952 17
= 953 1
= 1 208
refl 122
law 956
subst 955 122 268 461 957
= 953 42
= 768 296
spec 66 262 461
spec 960 1 961
refl 277
law 963
subst 959 276 267 962 964
subst 954 268 122 958 965
mp 278 951 966
intro 967
mp 781 461 968
intro 969
gen 970
mp 271 950 971
intro 972
dne 973
mp 281 944 974
intro 975
intro 976
gen 977
gen 978
gen 979
gen 980
mp 289 937 981
intro 982
imp 219 89
all 984
= 107 17
+ 214 17
= 215 987
+ 1 122
+ 1 107
= 989 990
= 122 107
imp 991 992
+ 1 208
= 994 13
= 208 5
imp 995 996
all 997
spec 46 107 461
spec 998 17 999
spec 993 214 1000
* 209 17
+ 1002 122
= 1003 1
= 345 1
* 209 1
+ 1006 107
+ 1002 107
= 1007 1008
= 1 5
= 1 17
= 8 107
imp 1012 89
all 1013
imp 1014 89
imp 1015 812
imp 116 1016
spec 197 5 461
spec 1017 1 1018
= 369 209
imp 1020 89
all 1021
imp 1022 89
= 207 547
imp 1024 89
all 1025
imp 1026 89
* 209 5
+ 1028 107
= 1029 345
+ 1006 122
= 1031 345
imp 1032 182
imp 1030 1033
imp 1027 1034
+ 209 1
s 398
= 1036 1037
imp 1038 89
all 1039
imp 1040 89
+ 548 122
= 1042 398
* 547 1
+ 1044 208
= 1045 398
imp 1046 182
imp 1043 1047
imp 1041 1048
all 1049
+ 547 1
s 429
= 1051 1052
imp 1053 89
all 1054
imp 1055 89
* 1037 5
+ 1057 208
= 1058 429
* 1037 1
+ 1060 17
= 1061 429
imp 1062 182
imp 1059 1063
imp 1056 1064
all 1065
all 1066
s 527
= 207 1068
imp 1069 89
all 1070
imp 1071 89
* 1052 5
+ 1073 107
= 1074 527
* 1052 1
+ 1076 17
= 1077 527
imp 1078 182
imp 1075 1079
imp 1072 1080
all 1081
all 1082
all 1083
v n10
= 215 1085
= 218 1085
imp 1087 182
imp 1086 1088
imp 213 1089
all 1090
all 1091
all 1092
all 1093
spec 227 208 461
spec 1094 122 1095
spec 1084 17 1096
spec 1067 107 1097
spec 1050 1 1098
spec 1035 5 1099
mp 1023 1100 461
mp 219 1101 461
mp 216 1102 461
mp 103 1019 1103
= 1036 547
imp 1105 89
all 1106
imp 1107 89
= 1003 345
= 1007 345
imp 1110 1015
imp 1109 1111
imp 1108 1112
= 1051 1037
imp 1114 89
all 1115
imp 1116 89
+ 548 208
= 1118 398
+ 1044 122
= 1120 398
imp 1121 182
imp 1119 1122
imp 1117 1123
all 1124
+ 1037 1
= 1126 1052
imp 1127 89
all 1128
imp 1129 89
+ 1057 345
= 1131 429
imp 1132 1063
imp 1130 1133
all 1134
all 1135
spec 1084 107 1096
spec 1136 17 1137
spec 1125 5 1138
spec 1113 1 1139
mp 213 1140 461
mp 216 1141 461
mp 219 1142 461
mp 182 1104 1143
refl 5
law 1145
subst 1011 5 1 1144 1146
refl 1
law 1148
subst 1010 1 5 1147 1149
refl 987
law 1151
subst 1009 5 1 1150 1152
= 1 1029
refl 218
law 1155
subst 1154 218 208 461 1156
subst 1005 218 987 1153 1157
subst 1004 208 987 1158 461
mp 988 1001 1159
mp 986 461 1160
intro 1161
gen 1162
mp 985 461 1163
intro 1164
dne 1165
mp 37 461 1166
intro 1167
gen 1168
mp 238 461 1169
intro 1170
dne 1171
intro 1172
mp 251 461 461
intro 1174
intro 1175
mp 253 461 1176
intro 1177
dne 1178
mp 251 1173 1179
intro 1180
mp 246 461 461
intro 1182
intro 1183
mp 253 461 1184
intro 1185
dne 1186
mp 246 1181 1187
intro 1188
mp 254 1189 461
intro 1190
mp 239 461 461
intro 1192
intro 1193
mp 241 461 1194
intro 1195
dne 1196
mp 239 1191 1197
intro 1198
mp 233 461 461
intro 1200
intro 1201
mp 241 461 1202
intro 1203
dne 1204
mp 233 1199 1205
intro 1206
mp 242 1207 461
intro 1208
intro 1209
gen 1210
gen 1211
gen 1212
gen 1213
mp 260 983 1214
intro 1215
s 1003
+ 1217 1
= 1218 1003
imp 1219 89
all 1220
imp 1221 89
spec 167 215 461
+ 1029 1
= 1224 1003
imp 1225 89
all 1226
imp 1227 89
= 1218 1029
imp 1229 89
all 1230
imp 1231 89
* 547 107
+ 1233 208
s 1234
+ 1235 1
* 547 17
+ 1237 122
= 1236 1238
imp 1239 89
all 1240
imp 1241 89
+ 1238 1
= 1243 5
imp 1244 89
all 1245
imp 1246 89
= 1236 5
imp 1248 89
all 1249
imp 1250 89
imp 1247 1251
imp 1242 1252
* 1037 122
+ 1254 345
s 1255
+ 1256 1
= 1257 17
imp 1258 89
all 1259
imp 1260 89
= 1257 5
imp 1262 89
all 1263
imp 1264 89
imp 103 1265
imp 1261 1266
all 1267
s 215
spec 120 1269 461
spec 1268 218 1270
spec 1253 215 1271
+ 1002 209
+ 1273 1
= 1274 1029
imp 1275 89
all 1276
imp 1277 89
= 1218 1273
imp 1279 89
all 1280
imp 1281 89
+ 1233 547
= 1236 1283
imp 1284 89
all 1285
imp 1286 89
+ 1283 1
= 1288 5
imp 1289 89
all 1290
imp 1291 89
imp 1292 1251
imp 1287 1293
+ 214 206
spec 1268 1295 1270
spec 1294 218 1296
+ 1002 206
+ 1298 1
= 1299 1273
imp 1300 89
all 1301
imp 1302 89
= 1218 1298
imp 1304 89
all 1305
imp 1306 89
+ 1233 209
= 1236 1308
imp 1309 89
all 1310
imp 1311 89
+ 1308 1
= 1313 5
imp 1314 89
all 1315
imp 1316 89
imp 1317 1251
imp 1312 1318
+ 214 229
spec 1268 1320 1270
spec 1319 1295 1321
= 1269 1320
= 1217 1
imp 1324 1251
spec 105 1269 461
spec 1325 1320 1326
= 1 1298
addS 214 107
law 1329
refl 1320
law 1331
subst 1328 1320 1269 1330 1332
mp 1323 1327 1333
mp 1307 1322 1334
+ 1002 1
= 1336 1002
imp 1337 89
all 1338
imp 1339 89
+ 1233 1
= 1341 1233
imp 1342 89
all 1343
imp 1344 89
= 1036 5
imp 1346 89
all 1347
imp 1348 89
+ 1233 5
= 1313 1350
imp 1351 89
all 1352
imp 1353 89
imp 1349 1354
imp 1345 1355
+ 1254 1
= 1357 1254
imp 1358 89
all 1359
imp 1360 89
+ 1254 17
+ 1362 1
+ 1254 5
= 1363 1364
imp 1365 89
all 1366
imp 1367 89
imp 103 1368
imp 1361 1369
all 1370
* 1052 208
+ 1372 1
= 1373 107
imp 1374 89
all 1375
imp 1376 89
+ 1372 17
+ 1378 1
= 1379 130
imp 1380 89
all 1381
imp 1382 89
imp 103 1383
imp 1377 1384
all 1385
all 1386
spec 139 214 461
spec 1387 214 1388
spec 1371 229 1389
spec 1356 206 1390
spec 92 214 461
mp 1340 1391 1392
mp 213 1393 461
mp 1303 1335 1394
mp 1282 1297 1395
+ 1028 1
= 1397 1029
imp 1398 89
all 1399
imp 1400 89
= 1274 1028
imp 1402 89
all 1403
imp 1404 89
= 1288 1237
imp 1406 89
all 1407
imp 1408 89
+ 1237 1
= 1410 5
imp 1411 89
all 1412
imp 1413 89
imp 1414 1292
imp 1409 1415
+ 1254 1037
+ 1417 1
= 1418 17
imp 1419 89
all 1420
imp 1421 89
= 1418 5
imp 1423 89
all 1424
imp 1425 89
imp 103 1426
imp 1422 1427
all 1428
spec 120 1295 461
spec 1429 217 1430
spec 1416 218 1431
* 209 154
+ 1433 1
= 1434 1028
imp 1435 89
all 1436
imp 1437 89
= 1274 1433
imp 1439 89
all 1440
imp 1441 89
* 547 229
= 1288 1443
imp 1444 89
all 1445
imp 1446 89
+ 1443 1
= 1448 5
imp 1449 89
all 1450
imp 1451 89
imp 1452 1292
imp 1447 1453
* 206 6
spec 1429 1455 1430
spec 1454 217 1456
= 1295 1455
= 1273 1
imp 1459 1292
spec 105 1295 461
spec 1460 1455 1461
= 1 1433
mulS 206 5
law 1464
refl 1455
law 1466
subst 1463 1455 1295 1465 1467
mp 1458 1462 1468
mp 1442 1457 1469
= 1036 209
imp 1471 89
all 1472
imp 1473 89
= 1051 547
imp 1475 89
all 1476
imp 1477 89
= 369 5
imp 1479 89
all 1480
imp 1481 89
= 1448 548
imp 1483 89
all 1484
imp 1485 89
imp 1482 1486
imp 1478 1487
= 1126 1037
imp 1489 89
all 1490
imp 1491 89
* 1037 17
+ 1493 1
= 1494 1057
imp 1495 89
all 1496
imp 1497 89
imp 103 1498
imp 1492 1499
all 1500
+ 1052 1
= 1502 107
imp 1503 89
all 1504
imp 1505 89
* 1052 17
+ 1507 1
= 1508 143
imp 1509 89
all 1510
imp 1511 89
imp 103 1512
imp 1506 1513
all 1514
all 1515
spec 152 206 461
spec 1516 206 1517
spec 1501 6 1518
spec 1488 1 1519
spec 92 206 461
mp 1474 1520 1521
mp 190 1522 461
mp 1438 1470 1523
mp 1405 1432 1524
= 218 218
spec 1399 17 461
mp 1526 1527 1156
intro 1528
mp 1401 1525 1529
mp 1278 1396 1530
mp 1232 1272 1531
= 218 215
= 1029 1
imp 1534 1247
spec 105 218 461
spec 1535 215 1536
= 1 1003
refl 215
law 1539
subst 1538 215 208 461 1540
subst 1534 208 215 1541 461
mp 1533 1537 1542
mp 1228 1532 1543
mp 1222 1223 1544
intro 1545
imp 182 89
spec 204 1 461
spec 203 5 1548
mp 1547 1549 461
mp 190 1546 1550
intro 1551
dne 1552
intro 1553
intro 1554
intro 1555
gen 1556
gen 1557
gen 1558
gen 1559
gen 1560
gen 1561
mp 228 1216 1562
intro 1563
imp 1010 89
spec 193 1 461
spec 192 5 1566
imp 116 89
imp 1568 1015
spec 184 5 461
spec 1569 1 1570
mp 178 1571 461
mp 182 1567 1572
imp 812 116
spec 105 5 461
spec 1574 1 1575
subst 1010 1 5 461 1149
mp 99 1576 1577
mp 103 461 1578
intro 1579
mp 1565 1573 1580
intro 1581
gen 1582
gen 1583
mp 205 1564 1584
intro 1585
= 155 17
imp 1587 89
all 1588
imp 1589 89
spec 167 5 461
= 369 17
imp 1592 89
all 1593
imp 1594 89
imp 103 1482
imp 1595 1596
= 207 17
imp 1598 89
all 1599
imp 1600 89
= 207 5
imp 1602 89
all 1603
imp 1604 89
imp 103 1605
imp 1601 1606
all 1607
spec 120 6 461
spec 1608 1 1609
spec 1597 5 1610
imp 812 89
imp 1612 1482
imp 116 1613
spec 193 5 461
spec 1614 1 1615
mp 103 1616 461
mp 186 1617 461
mp 190 1611 1618
mp 182 1619 461
mp 1590 1591 1620
intro 1621
dne 1622
intro 1623
intro 1624
gen 1625
gen 1626
mp 198 1586 1627
intro 1628
spec 176 1 461
mp 170 1630 461
= 207 107
imp 1632 89
all 1633
imp 1634 89
spec 1633 1 461
+ 206 5
= 1637 1
= 1 128
refl 130
law 1640
subst 1639 130 17 461 1641
refl 17
law 1643
subst 507 17 130 1642 1644
= 1637 123
subst 1011 5 171 461 1146
+ 51 990
+ 107 171
+ 122 6
= 1 1650
= 1650 1
+ 51 1
+ 107 1653
+ 51 5
+ 122 1655
= 1656 1
+ 51 108
+ 122 5
+ 51 1659
= 1660 1653
= 123 989
spec 15 107 461
spec 1662 1 1663
refl 1658
law 1665
subst 1661 108 990 1664 1666
+ 122 1653
+ 51 123
= 1668 1669
+ 208 8
+ 208 1
+ 5 1672
= 1671 1673
all 1674
spec 34 107 461
spec 1675 51 1676
spec 1670 1 1677
subst 1657 1658 1648 1667 1678
= 1650 123
= 6 1
+ 1 51
spec 15 1 461
spec 14 51 1683
+ 5 51
= 1 1685
= 1685 1
+ 1 0
s 1688
+ 5 0
s 1690
= 1691 171
add0 1
law 1693
refl 1689
law 1695
subst 1692 1688 1 1694 1696
addS 1 0
law 1698
subst 1687 1689 171 1697 1699
refl 1682
law 1701
subst 1686 1682 171 1700 1702
subst 1681 1682 1653 1684 1703
refl 1649
law 1705
subst 1680 171 1653 1704 1706
subst 1652 1654 1648 1679 1707
subst 1651 1649 1648 1708 1706
+ 51 107
+ 1710 1
+ 51 122
+ 1712 5
= 1713 1
+ 1712 1
= 1715 1669
+ 1655 1
+ 51 8
= 1717 1718
all 1719
spec 23 51 461
spec 1720 107 1721
spec 1716 1 1722
subst 1714 1658 1648 1667 1723
= 1637 13
= 206 1
+ 107 51
spec 1662 51 1663
+ 122 51
= 1 1729
= 1729 1
+ 107 0
s 1732
+ 122 0
s 1734
= 1735 171
add0 107
law 1737
refl 1733
law 1739
subst 1736 1732 107 1738 1740
addS 107 0
law 1742
subst 1731 1733 229 1741 1743
refl 1727
law 1745
subst 1730 1727 229 1744 1746
subst 1726 1727 1710 1728 1747
refl 369
law 1749
subst 1725 229 1710 1748 1750
subst 1638 1711 1648 1724 1751
subst 1638 1648 1649 1709 1752
subst 1646 171 5 1647 1753
subst 1638 130 17 1645 1754
mp 1592 1636 1755
intro 1756
mp 1635 461 1757
intro 1758
gen 1759
mp 174 1631 1760
intro 1761
dne 1762
mp 1595 461 1763
intro 1764
= 107 108
subst 1010 1 0 461 1149
= 1 1732
+ 17 0
add0 17
law 1770
refl 1769
law 1772
subst 1768 1769 17 1771 1773
subst 1766 0 1 1767 1774
subst 658 25 5 461 1775
mp 37 461 1776
intro 1777
dne 1778
mp 1595 461 1779
intro 1780
mp 170 1765 1781
intro 1782
dne 1783
mp 1595 461 1784
intro 1785
gen 1786
mp 102 461 1787
intro 1788
dne 1789
intro 1790
intro 1791
gen 1792
gen 1793
mp 194 1629 1794
intro 1795
imp 190 89
= 8 154
imp 1798 89
all 1799
imp 1800 89
imp 1797 1801
all 1802
imp 184 1803
all 1804
imp 97 89
= 8 0
imp 1807 89
all 1808
imp 1809 89
imp 1806 1810
all 1811
ind 184
spec 97 1 461
mp 97 461 1814
intro 1815
dne 1816
intro 1817
gen 1818
mp 1812 1813 1819
= 25 229
imp 1821 89
all 1822
imp 1823 89
= 8 206
imp 1825 89
all 1826
imp 1827 89
spec 161 1 461
spec 160 17 1829
= 123 5
imp 1831 89
all 1832
imp 1833 89
imp 1834 89
= 8 122
imp 1836 89
all 1837
imp 1838 89
imp 1835 1839
spec 1840 1 461
= 207 6
imp 1842 89
all 1843
imp 1844 89
imp 1834 1845
spec 161 17 461
spec 1846 1 1847
mp 116 1848 461
subst 1605 171 5 1647 1849
mp 1595 461 1850
intro 1851
mp 1568 1841 1852
mp 1015 1830 1853
subst 1828 171 5 1647 1854
mp 1824 461 1855
intro 1856
gen 1857
mp 174 1631 1858
intro 1859
dne 1860
mp 1801 461 1861
intro 1862
= 8 229
imp 1864 89
all 1865
imp 1866 89
spec 97 6 461
subst 1867 0 1 1767 1868
mp 1801 461 1869
intro 1870
mp 170 1863 1871
intro 1872
dne 1873
intro 1874
gen 1875
intro 1876
gen 1877
mp 1805 1820 1878
mp 185 1796 1879
intro 1880
= 171 0
imp 1882 89
= 6 171
imp 1884 89
all 1885
imp 1886 89
imp 1883 1887
imp 176 1888
all 1889
= 0 0
imp 1891 89
= 0 171
imp 1893 89
all 1894
imp 1895 89
imp 1892 1896
ind 176
refl 0
law 1899
mp 1891 461 1900
intro 1901
dne 1902
intro 1903
mp 1897 1898 1904
= 171 171
spec 1885 1 461
refl 171
law 1908
mp 1906 1907 1909
intro 1910
intro 1911
intro 1912
gen 1913
mp 1890 1905 1914
mp 177 1881 1915
intro 1916
nz 1
law 1918
+ 5 171
= 1920 1690
+ 1 6
= 1922 1688
= 6 0
imp 1923 1924
+ 1 154
= 1926 13
= 154 5
imp 1927 1928
all 1929
spec 46 171 461
spec 1930 0 1931
spec 1925 5 1932
+ 17 6
= 1934 1
+ 154 5
= 1936 1
= 1 1769
add0 5
law 1939
refl 1690
law 1941
subst 1938 1690 5 1940 1942
subst 1937 5 1690 1943 461
+ 51 13
= 1 1936
+ 51 17
+ 1947 5
= 1948 1
+ 51 18
= 1950 1653
= 25 42
spec 15 5 461
spec 1952 1 1953
refl 1718
law 1955
subst 1951 8 13 1954 1956
+ 1947 1
+ 51 25
= 1958 1959
spec 1720 5 1721
spec 1960 1 1961
subst 1949 1718 1945 1957 1962
= 1936 13
= 154 1
spec 1952 51 1953
+ 17 51
= 1 1967
= 1967 1
s 1769
= 1970 171
refl 1691
law 1972
subst 1971 1690 5 1940 1973
addS 5 0
law 1975
subst 1969 1691 6 1974 1976
refl 1685
law 1978
subst 1968 1685 6 1977 1979
subst 1965 1685 1655 1966 1980
refl 7
law 1982
subst 1964 6 1655 1981 1983
subst 1937 1717 1945 1963 1984
subst 1946 7 1945 1985 1983
+ 5 1653
+ 17 1655
= 1988 1
+ 17 1653
= 1990 1959
+ 107 8
+ 5 108
= 1992 1993
all 1994
spec 34 5 461
spec 1995 51 1996
spec 1991 1 1997
subst 1989 1718 1945 1957 1998
= 1934 25
refl 1920
law 2001
subst 2000 171 1653 1704 2002
subst 1935 1987 1945 1999 2003
subst 1935 1945 7 1986 2004
subst 1935 7 1690 1944 2005
mp 1921 1933 2006
mp 1882 1919 2007
mp 89 461 2008
intro 2009
gen 2010
mp 165 461 2011
intro 2012
dne 2013
intro 2014
gen 2015
mp 168 1917 2016
intro 2017
= 369 154
imp 2019 89
all 2020
imp 2021 89
spec 2020 1 461
+ 229 5
= 2024 171
= 1 130
refl 25
law 2027
subst 2026 25 5 461 2028
subst 1011 5 25 2029 1146
= 2024 1
+ 51 42
s 25
s 130
= 1 2034
= 2034 1
+ 42 51
+ 5 107
+ 2038 51
= 2039 1
+ 1 1947
= 1987 1718
spec 34 1 461
spec 33 51 2043
spec 2042 17 2044
+ 1 1967
+ 5 1727
= 2047 8
= 108 990
spec 15 17 461
spec 2049 51 2050
refl 2046
law 2052
subst 2048 1967 1947 2051 2053
+ 2038 1
= 2055 1993
spec 23 1 461
spec 22 17 2057
spec 2056 51 2058
subst 2040 2046 2041 2054 2059
subst 2040 2041 2032 2045 2060
s 42
= 1 2039
+ 42 0
s 2064
+ 2038 0
s 2066
= 2067 171
add0 42
law 2069
refl 2065
law 2071
subst 2068 2064 42 2070 2072
addS 42 0
law 2074
subst 2040 2065 2062 2073 2075
refl 2037
law 2077
subst 2063 2037 2062 2076 2078
= 2034 171
spec 2049 1 2050
refl 2033
law 2082
subst 2080 25 42 2081 2083
subst 2036 2062 2037 2079 2084
subst 2036 2037 2032 2061 2085
subst 2035 2033 2032 2086 2083
+ 1710 5
= 2088 1
+ 51 130
= 2090 1653
refl 1959
law 2092
subst 2091 25 42 2081 2093
= 1711 1658
spec 1720 17 1721
spec 2095 1 2096
subst 2089 1959 2032 2094 2097
= 2024 13
= 229 1
= 1 1727
= 1727 1
= 1733 171
refl 1970
law 2104
subst 2103 1769 17 1771 2105
addS 17 0
law 2107
subst 2102 1970 154 2106 2108
refl 1967
law 2110
subst 2101 1967 154 2109 2111
subst 2100 1967 1947 2051 2112
refl 155
law 2114
subst 2099 154 1947 2113 2115
subst 2031 1958 2032 2098 2116
subst 2031 2032 2033 2087 2117
subst 2025 25 5 2030 2118
mp 156 2023 2119
intro 2120
mp 2022 461 2121
intro 2122
gen 2123
mp 102 461 2124
intro 2125
dne 2126
intro 2127
gen 2128
gen 2129
mp 162 2018 2130
intro 2131
* 208 107
+ 2133 1
= 2134 141
imp 2135 89
all 2136
imp 2137 89
* 345 122
+ 2139 1
= 2140 2133
imp 2141 89
all 2142
imp 2143 89
* 5 107
+ 2145 587
+ 2133 2146
= 2147 141
spec 2142 2146 461
* 17 122
+ 2150 64
+ 2139 2151
* 1 107
= 2152 2153
+ 208 5
+ 345 17
= 1 2156
refl 2155
law 2158
subst 2157 2155 122 461 2159
subst 955 122 2155 2160 957
* 2156 5
+ 2150 2162
+ 2139 2163
* 2156 1
= 2164 2165
= 1 1659
refl 108
law 2168
subst 2167 108 17 461 2169
subst 507 17 108 2170 1644
= 2164 1
* 1 208
* 107 208
+ 2145 2174
+ 2173 2175
+ 64 2176
* 2155 108
* 2156 1659
= 1 2179
= 2179 1
+ 5 208
* 2182 990
+ 17 345
+ 5 122
* 2184 2185
= 2186 1
+ 64 2145
+ 2173 2174
+ 2188 2189
* 5 17
+ 2191 2150
* 122 345
+ 346 2193
+ 2192 2194
= 2195 1
+ 2145 2189
+ 64 2197
+ 2150 2194
+ 2191 2199
+ 2191 1
= 2200 2201
+ 346 1
+ 2150 2203
+ 2150 1
+ 346 2205
= 2204 2206
+ 2174 8
+ 2174 1
+ 5 2209
= 2208 2210
all 2211
spec 34 2145 461
spec 2212 2173 2213
spec 2207 2174 2214
refl 2198
law 2216
subst 2202 2197 2176 2215 2217
+ 2192 1
+ 2191 2205
= 2219 2220
* 17 107
+ 2222 5
+ 2223 1
+ 2222 8
= 2224 2225
all 2226
spec 23 64 461
spec 2227 2145 2228
spec 2221 2189 2229
subst 2196 2198 2177 2218 2230
* 5 990
* 208 990
+ 2232 2233
* 17 2185
* 345 2185
+ 2235 2236
= 2237 1
+ 2188 2233
+ 2192 2236
= 2240 2219
= 2236 1
* 208 1
+ 2243 2133
* 345 5
+ 2245 2139
= 2246 1
+ 2173 2133
+ 346 2139
= 2249 2203
* 345 1
* 1 345
= 2251 2252
spec 66 208 461
spec 2253 107 2254
refl 2248
law 2256
subst 2250 2133 2174 2255 2257
+ 1 2139
= 2246 2259
spec 2253 1 2254
refl 2244
law 2262
subst 2260 2243 2173 2261 2263
subst 2247 2248 2189 2258 2264
* 345 8
+ 2245 2251
= 2266 2267
* 398 8
* 398 5
* 398 1
+ 2270 2271
= 2269 2272
all 2273
spec 74 208 461
spec 2274 1 2275
spec 2268 107 2276
subst 2242 2244 2189 2265 2277
refl 2239
law 2279
subst 2241 2233 2189 2278 2280
+ 1 2236
= 2237 2282
= 2235 1
+ 59 2145
+ 69 2150
+ 1 2150
= 2286 2287
* 1 17
= 70 2289
spec 66 5 461
spec 2290 1 2291
refl 2285
law 2293
subst 2288 59 64 2292 2294
* 107 8
* 107 1
+ 143 2297
= 2296 2298
all 2299
spec 74 5 461
spec 2300 1 2301
spec 72 107 2302
subst 2284 2285 2188 2295 2303
refl 2234
law 2305
subst 2283 2232 2188 2304 2306
subst 2238 2239 2190 2281 2307
* 2184 1
+ 70 2251
= 2309 2310
* 130 1
+ 2297 59
= 2312 2313
all 2314
spec 80 5 461
spec 2315 208 2316
spec 2311 990 2317
subst 2187 2234 2190 2308 2318
subst 2187 2190 2177 2231 2319
* 2182 108
* 2184 1659
= 2322 2309
refl 2321
law 2324
subst 2323 108 990 1664 2325
* 1 1659
= 2179 2327
+ 345 1
+ 1 345
= 2329 2330
spec 15 208 461
spec 2331 5 2332
refl 2178
law 2334
subst 2328 2155 2182 2333 2335
subst 2181 2321 2183 2326 2336
subst 2181 2183 2177 2320 2337
subst 2180 2178 2177 2338 2335
+ 2173 2145
+ 64 2340
+ 2174 2341
+ 346 2150
+ 2191 2343
+ 2193 2344
= 2345 1
+ 2174 2340
+ 64 2347
+ 2193 2343
+ 2191 2349
= 2350 2201
= 2349 1
+ 2174 2145
+ 2173 2353
+ 2193 2150
+ 346 2355
= 2356 2203
+ 2193 1
+ 1 2193
= 2358 2359
spec 15 2174 461
spec 2360 2145 2361
refl 2354
law 2363
subst 2357 2353 2175 2362 2364
+ 2193 2203
+ 346 2358
= 2366 2367
* 208 398
+ 2369 8
+ 2369 1
+ 5 2371
= 2370 2372
all 2373
spec 34 2174 461
spec 2374 2173 2375
spec 2368 2145 2376
subst 2352 2354 2176 2365 2377
refl 2348
law 2379
subst 2351 2347 2176 2378 2380
+ 2193 2201
+ 2191 2358
= 2382 2383
spec 2374 64 2375
spec 2384 2340 2385
subst 2346 2348 2177 2381 2386
* 2155 1
+ 2145 2388
+ 2174 2389
+ 2193 2163
= 2391 2358
= 2163 1
+ 64 2173
+ 2145 2394
+ 2191 346
+ 2150 2396
= 2397 1
+ 2145 2173
+ 64 2399
+ 2150 346
+ 2191 2401
= 2402 2201
= 2205 2287
spec 15 2145 461
spec 2404 2173 2405
refl 2400
law 2407
subst 2403 2399 2340 2406 2408
+ 2150 2201
= 2410 2220
spec 2212 64 2213
spec 2411 2173 2412
subst 2398 2400 2341 2409 2413
= 2163 2205
= 2162 1
* 2182 1
* 2184 5
= 2418 1
+ 59 2243
+ 69 2245
= 2421 1
+ 64 2243
+ 2191 2245
= 2424 2201
refl 2423
law 2426
subst 2425 2243 2173 2261 2427
+ 1 2245
= 2421 2429
refl 2420
law 2431
subst 2430 59 64 2292 2432
subst 2422 2423 2394 2428 2433
spec 2311 1 2317
subst 2419 2420 2394 2434 2435
= 2162 64
refl 2388
law 2438
subst 2437 2155 2182 2333 2439
subst 2416 2417 2394 2436 2440
refl 2389
law 2442
subst 2415 2388 2394 2441 2443
subst 2393 2395 2341 2414 2444
refl 2390
law 2446
subst 2392 2389 2341 2445 2447
+ 1 2163
= 2164 2449
+ 2133 2389
refl 2451
law 2452
subst 2450 2133 2174 2255 2453
subst 2172 2390 2342 2448 2454
subst 2172 2342 2177 2387 2455
subst 2172 2177 2178 2339 2456
subst 2166 108 17 2171 2457
subst 2154 2155 122 2161 2458
mp 2148 2149 2459
intro 2460
mp 2144 461 2461
intro 2462
gen 2463
mp 111 461 2464
intro 2465
dne 2466
mp 2138 461 2467
intro 2468
gen 2469
mp 126 461 2470
intro 2471
dne 2472
intro 2473
intro 2474
gen 2475
gen 2476
gen 2477
gen 2478
mp 153 2132 2479
intro 2480
+ 208 107
+ 2482 1
= 2483 128
imp 2484 89
all 2485
imp 2486 89
+ 345 122
+ 2488 1
= 2489 2482
imp 2490 89
all 2491
imp 2492 89
+ 2482 8
= 2494 128
spec 2491 8 461
+ 2488 18
= 2497 990
+ 2156 1
= 2497 2499
= 2497 1
+ 107 208
+ 5 2502
+ 1 2503
+ 2155 108
+ 2156 1659
= 1 2506
= 2506 1
+ 2182 990
+ 2184 2185
= 2510 1
+ 1 2502
+ 5 2512
spec 1995 1 1996
spec 32 2502 2514
+ 208 990
+ 5 2516
+ 345 2185
+ 17 2518
= 2519 25
= 2518 1
+ 1 2482
+ 5 2488
= 2523 8
spec 2331 107 2332
refl 2522
law 2526
subst 2524 2482 2502 2525 2527
+ 345 8
+ 5 2329
= 2529 2530
+ 398 8
+ 398 1
+ 5 2533
= 2532 2534
all 2535
spec 34 208 461
spec 2536 1 2537
spec 2531 107 2538
subst 2521 2522 2512 2528 2539
refl 2517
law 2541
subst 2520 2516 2512 2540 2542
+ 2184 1
+ 17 2329
= 2544 2545
+ 130 1
= 2547 1992
all 2548
spec 23 5 461
spec 2549 208 2550
spec 2546 990 2551
subst 2511 2517 2513 2543 2552
subst 2511 2513 2504 2515 2553
+ 2182 108
+ 2184 1659
= 2556 2544
refl 2555
law 2558
subst 2557 108 990 1664 2559
+ 1 1659
= 2506 2561
refl 2505
law 2563
subst 2562 2155 2182 2333 2564
subst 2508 2555 2509 2560 2565
subst 2508 2509 2504 2554 2566
subst 2507 2505 2504 2567 2564
+ 2502 13
+ 122 345
+ 5 17
+ 2570 2571
= 2572 1
+ 1 2182
+ 107 2574
+ 5 2184
+ 122 2576
= 2577 1
+ 107 2182
+ 1 2579
+ 122 2184
+ 5 2581
= 2582 8
+ 122 25
+ 17 123
= 2584 2585
spec 1675 5 1676
spec 2586 208 2587
refl 2580
law 2589
subst 2583 2579 2503 2588 2590
+ 122 8
+ 5 123
= 2592 2593
spec 1675 1 1676
spec 2594 2182 2595
subst 2578 2580 2504 2591 2596
+ 208 13
+ 107 2598
+ 345 2571
+ 122 2600
= 2601 123
= 2600 1
+ 1 2155
+ 5 2156
= 2605 8
refl 2604
law 2607
subst 2606 2155 2182 2333 2608
spec 2531 5 2538
subst 2603 2604 2574 2609 2610
refl 2599
law 2612
subst 2602 2598 2574 2611 2613
+ 2570 1
+ 122 2329
= 2615 2616
+ 2155 1
= 2618 1671
all 2619
spec 23 107 461
spec 2620 208 2621
spec 2617 13 2622
subst 2573 2599 2575 2614 2623
subst 2573 2575 2504 2597 2624
+ 2502 8
+ 2570 18
= 2627 2615
refl 2626
law 2629
subst 2628 8 13 1954 2630
+ 1 18
= 2497 2632
refl 2494
law 2634
subst 2633 2482 2502 2525 2635
subst 2501 2626 2569 2631 2636
subst 2501 2569 2504 2625 2637
subst 2501 2504 2505 2568 2638
subst 2500 108 17 2171 2639
subst 2498 2155 122 2161 2640
mp 2495 2496 2641
intro 2642
mp 2493 461 2643
intro 2644
gen 2645
mp 111 461 2646
intro 2647
dne 2648
mp 2487 461 2649
intro 2650
gen 2651
mp 126 461 2652
intro 2653
dne 2654
intro 2655
intro 2656
gen 2657
gen 2658
gen 2659
gen 2660
mp 140 2481 2661
intro 2662
= 123 17
imp 2664 89
all 2665
imp 2666 89
= 1672 107
imp 2668 89
all 2669
imp 2670 89
= 2592 17
spec 2669 8 461
+ 208 18
= 2674 1
= 2674 13
= 1 122
+ 208 17
= 1 2678
refl 1659
law 2680
subst 2679 1659 107 461 2681
refl 107
law 2683
subst 2677 107 1659 2682 2684
+ 1 2185
+ 1659 1
+ 2678 5
= 1 2688
= 2688 1
+ 2185 1
+ 17 208
+ 2692 5
= 2693 1
+ 5 989
spec 32 122 2514
+ 17 2155
= 2697 25
= 1672 994
spec 15 122 461
spec 2699 1 2700
refl 2593
law 2702
subst 2698 123 989 2701 2703
+ 2692 1
+ 17 1672
= 2705 2706
spec 2549 122 2550
spec 2707 1 2708
subst 2694 2593 2695 2704 2709
subst 2694 2695 2686 2696 2710
= 2688 13
spec 2699 5 2700
refl 2687
law 2714
subst 2712 1659 2185 2713 2715
subst 2690 2691 2686 2711 2716
subst 2689 2687 2686 2717 2715
+ 122 13
+ 208 2571
= 2720 1
+ 5 2678
= 2722 8
refl 2561
law 2724
subst 2723 1659 2185 2713 2725
all 2531
spec 34 122 461
spec 2727 1 2728
spec 1674 5 2729
subst 2721 2561 2686 2726 2730
= 2674 1672
refl 2592
law 2733
subst 2732 8 13 1954 2734
subst 2675 2719 2686 2731 2735
subst 2675 2686 2687 2718 2736
subst 2676 1659 107 2685 2737
subst 2675 108 17 2171 2738
mp 2672 2673 2739
intro 2740
mp 2671 461 2741
intro 2742
gen 2743
mp 111 461 2744
intro 2745
dne 2746
mp 2667 461 2747
intro 2748
gen 2749
mp 111 461 2750
intro 2751
dne 2752
intro 2753
intro 2754
gen 2755
gen 2756
gen 2757
mp 121 2663 2758
intro 2759
= 1690 1
spec 101 0 461
= 1769 1
subst 2763 5 1 461 1940
mp 2761 2762 2764
intro 2765
intro 2766
gen 2767
gen 2768
mp 106 2760 2769
intro 2770
spec 95 1 461
spec 3 1 461
mp 3 2772 2773
intro 2774
gen 2775
mp 98 2771 2776
intro 2777
= 1688 1
spec 90 0 461
mp 2779 2780 1694
intro 2781
gen 2782
mp 93 2778 2783
intro 2784
* 69 171
* 5 171
* 17 2787
= 2786 2788
imp 84 2789
all 2790
* 59 0
* 1 0
* 5 2793
= 2792 2794
ind 84
* 69 0
= 2797 1
= 0 1
* 5 0
* 17 0
= 2801 70
= 1 2800
mul0 1
law 2804
refl 2793
law 2806
subst 2803 2793 0 2805 2807
refl 2800
law 2809
subst 2802 0 2793 2808 2810
= 1 2801
mul0 5
law 2813
subst 2812 2800 0 2814 2810
subst 2799 2800 2794 2811 2815
mul0 59
law 2817
subst 2798 0 2794 2816 2818
mp 2795 2796 2819
* 107 17
* 2821 6
= 2822 1
+ 82 69
* 2821 5
+ 2825 2821
= 2826 1
+ 83 69
* 107 69
+ 2829 2821
= 2830 1
+ 59 5
* 17 2832
+ 69 17
* 107 2834
= 2835 2297
* 17 6
= 1 2837
mulS 5 1
law 2839
refl 2787
law 2841
subst 2838 2787 2832 2840 2842
refl 2833
law 2844
subst 2836 2832 2787 2843 2845
= 1 2835
+ 69 1
* 107 2848
+ 2829 2297
= 2849 2850
* 122 8
* 122 5
+ 2853 587
= 2852 2854
all 2855
spec 74 17 461
spec 2856 59 2857
spec 2851 5 2858
subst 2847 2833 2828 2859 2845
subst 2831 2833 2788 2846 2860
+ 1 2821
= 2826 2862
refl 2824
law 2864
subst 2863 82 83 461 2865
subst 2827 2828 2788 2861 2866
mulS 69 1
law 2868
subst 2823 2824 2788 2867 2869
intro 2870
gen 2871
mp 2791 2820 2872
gen 2873
gen 2874
mp 87 2785 2875
intro 2876
+ 107 17
* 2878 5
= 2879 1
* 1 18
* 5 2878
= 2882 1
+ 2289 64
+ 2145 2191
= 2885 1
+ 70 64
+ 143 2191
+ 143 1
= 2888 2889
spec 66 1 461
spec 65 5 2891
refl 2887
law 2893
subst 2890 64 59 2892 2894
+ 1 2191
= 2885 2896
spec 65 17 2891
refl 2884
law 2899
subst 2897 2289 70 2898 2900
subst 2886 2887 77 2895 2901
* 5 108
+ 2145 59
= 2903 2904
spec 74 1 461
spec 73 17 2906
spec 2905 5 2907
subst 2883 2884 77 2902 2908
* 2878 1
* 1 2878
= 2910 2911
spec 66 18 461
spec 2912 1 2913
subst 2880 2881 77 2909 2914
gen 2915
gen 2916
gen 2917
mp 81 2877 2918
intro 2919
* 17 1920
* 17 171
+ 69 2922
= 2921 2923
imp 72 2924
all 2925
* 5 1688
+ 59 2800
= 2927 2928
ind 72
* 17 1690
= 2931 1
= 69 1
+ 59 0
+ 69 0
= 2935 2848
refl 2934
law 2937
subst 2936 0 2800 2815 2938
= 1 2935
add0 59
law 2941
subst 2940 2934 59 2942 2938
subst 2933 2934 2928 2939 2943
= 2931 70
refl 2927
law 2946
subst 2945 1688 1 1694 2947
subst 2932 59 2928 2944 2948
mp 2929 2930 2949
* 107 1934
= 2951 1
* 17 9
s 18
* 107 2954
= 2955 1
+ 68 17
* 107 18
+ 2958 107
= 2959 1
+ 71 17
+ 2821 143
+ 2962 107
= 2963 1
+ 70 17
+ 69 2965
+ 143 107
+ 2821 2967
+ 2821 1
= 2968 2969
* 107 6
= 1 2971
mulS 17 1
law 2973
refl 2922
law 2975
subst 2972 2922 2965 2974 2976
refl 2966
law 2978
subst 2970 2965 2922 2977 2979
+ 2962 1
+ 2821 2889
= 2981 2982
* 122 107
+ 2984 5
+ 2985 1
+ 2984 8
= 2986 2987
all 2988
spec 23 69 461
spec 2989 70 2990
spec 2983 17 2991
subst 2964 2966 2923 2980 2992
= 2959 990
refl 2957
law 2995
subst 2994 68 71 461 2996
subst 2960 2961 2923 2993 2997
mulS 17 8
law 2999
subst 2956 2957 2923 2998 3000
= 2951 2297
addS 5 1
law 3003
refl 2921
law 3005
subst 3002 1920 9 3004 3006
subst 2952 2953 2923 3001 3007
intro 3008
gen 3009
mp 2926 2950 3010
gen 3011
gen 3012
mp 75 2920 3013
intro 3014
* 171 5
= 2787 3016
imp 65 3017
all 3018
= 2793 48
ind 65
= 2800 1
* 0 5
= 1 3023
spec 49 1 461
refl 48
law 3026
subst 3024 48 0 3025 3027
subst 3022 0 48 3028 2805
mp 3020 3021 3029
= 2837 1
= 2834 1
+ 64 5
* 6 17
= 1 3034
spec 62 1 461
spec 61 5 3036
refl 3016
law 3038
subst 3035 3016 3033 3037 3039
= 2834 42
refl 2832
law 3042
subst 3041 59 64 461 3043
subst 3032 3033 3016 3040 3044
subst 3031 2832 3016 3045 2840
intro 3046
gen 3047
mp 3019 3030 3048
gen 3049
mp 67 3015 3050
intro 3051
* 6 171
+ 2787 171
= 3053 3054
imp 61 3055
all 3056
* 171 0
+ 2793 0
= 3058 3059
ind 61
* 6 0
= 3062 1
+ 2800 0
= 1 3064
add0 2793
law 3066
refl 3059
law 3068
subst 3065 3059 2793 3067 3069
subst 2799 2793 3059 3070 2808
mul0 171
law 3072
subst 3063 0 3059 3071 3073
mp 3060 3061 3074
* 154 6
= 3076 1
+ 58 6
* 154 5
+ 3079 154
= 3080 1
+ 60 6
+ 69 5
+ 3083 154
= 3084 1
+ 60 5
s 3086
+ 3083 17
s 3088
= 3089 1
+ 2832 1
s 3091
+ 2834 5
s 3093
= 3094 1
+ 2832 171
+ 2834 6
= 3097 1922
refl 3096
law 3099
subst 3098 2832 2787 2843 3100
= 1 3097
addS 2832 1
law 3103
subst 3102 3096 3092 3104 3100
subst 3095 3096 3054 3101 3105
= 3089 171
+ 3083 1
+ 2848 5
= 3108 3109
+ 2821 5
+ 3111 1
+ 2969 5
= 3112 3113
all 3114
spec 29 59 461
spec 3115 1 3116
spec 3110 5 3117
refl 3087
law 3119
subst 3107 3086 3091 3118 3120
subst 3090 3092 3054 3106 3121
addS 60 5
law 3123
subst 3085 3087 3054 3122 3124
= 3080 1926
refl 3078
law 3127
subst 3126 58 60 461 3128
subst 3081 3082 3054 3125 3129
mulS 6 1
law 3131
subst 3077 3078 3054 3130 3132
intro 3133
gen 3134
mp 3057 3075 3135
gen 3136
mp 63 3052 3137
intro 3138
* 51 171
= 3140 171
imp 56 3141
all 3142
* 51 0
= 3144 0
ind 56
mul0 51
law 3147
mp 3145 3146 3148
* 51 6
= 3150 1
+ 55 51
+ 326 51
= 3153 1
+ 55 0
s 3155
+ 326 0
s 3157
= 3158 1
s 55
= 327 171
refl 3160
law 3162
subst 3161 55 1 461 3163
= 3158 171
add0 55
law 3166
refl 3156
law 3168
subst 3165 3155 55 3167 3169
subst 3159 3160 171 3164 3170
addS 55 0
law 3172
subst 3154 3156 171 3171 3173
mulS 51 1
law 3175
subst 3151 3152 171 3174 3176
intro 3177
gen 3178
mp 3143 3149 3179
mp 57 3139 3180
intro 3181
* 5 51
= 3183 1
+ 2793 1
+ 2800 5
= 3186 1
= 3186 13
refl 3185
law 3189
subst 3188 2793 0 2805 3190
subst 3187 2 1 2773 3191
mulS 1 0
law 3193
subst 3184 3185 1 3192 3194
gen 3195
mp 54 3182 3196
intro 3197
* 0 171
= 3199 0
imp 49 3200
all 3201
* 0 0
= 3203 0
ind 49
mul0 0
law 3206
mp 3204 3205 3207
* 0 6
= 3209 1
+ 48 0
+ 3023 0
= 3212 1
add0 48
law 3214
subst 3213 48 0 461 3215
mulS 0 1
law 3217
subst 3210 3211 0 3216 3218
intro 3219
gen 3220
mp 3202 3208 3221
mp 50 3198 3222
intro 3223
= 108 25
imp 3225 986
= 123 8
= 122 5
imp 3227 3228
all 3229
spec 40 17 461
spec 3230 5 3231
spec 3226 1 3232
= 130 1
= 2038 1
spec 14 5 1683
subst 3235 13 8 3236 461
subst 3234 42 8 3237 2081
mp 36 3233 3238
intro 3239
gen 3240
gen 3241
gen 3242
mp 47 3224 3243
intro 3244
+ 17 171
= 3246 1920
imp 3247 37
imp 38 3248
all 3249
= 1690 1688
imp 3251 99
ind 38
subst 2763 1688 1 1694 461
subst 812 1690 1 3254 1943
intro 3255
mp 3252 3253 3256
= 2033 9
inj 25 8
law 3259
+ 107 6
= 3261 1
subst 3262 1920 9 3004 461
= 1 3261
addS 17 1
law 3265
refl 3246
law 3267
subst 3264 3246 2033 3266 3268
subst 2036 3246 9 3263 3269
mp 3258 3260 3270
mp 36 461 3271
intro 3272
intro 3273
gen 3274
mp 3250 3257 3275
gen 3276
gen 3277
mp 41 3245 3278
intro 3279
+ 107 18
= 3281 1
+ 2878 5
= 3283 1
+ 2571 1
+ 17 107
+ 3286 1
+ 17 108
= 3287 3288
spec 2549 17 2550
spec 3289 1 3290
= 3283 13
spec 2049 5 2050
refl 19
law 3294
subst 3292 18 2571 3293 3295
subst 3284 3285 31 3291 3296
= 1 3283
+ 2878 1
+ 107 25
= 3299 3300
= 2687 2592
all 3302
spec 23 17 461
spec 3303 5 3304
spec 3301 1 3305
subst 3298 19 20 3306 3295
subst 3282 19 31 3297 3307
gen 3308
gen 3309
gen 3310
mp 35 3280 3311
intro 3312
+ 17 13
+ 130 17
= 1 3315
spec 3303 1 3304
spec 2548 5 3317
refl 26
law 3319
subst 3316 26 3314 3318 3320
= 3281 108
refl 20
law 3323
subst 3322 8 13 1954 3324
subst 3282 3314 26 3321 3325
subst 3284 20 26 3326 3306
gen 3327
gen 3328
gen 3329
mp 30 3313 3330
intro 3331
+ 18 171
+ 17 1920
= 3333 3334
imp 21 3335
all 3336
+ 8 0
+ 5 1688
= 3338 3339
ind 21
+ 18 0
= 3342 1
= 18 25
= 1 1690
refl 1688
law 3346
subst 3345 1688 1 1694 3347
refl 8
law 3349
subst 3344 1 1688 3348 3350
add0 8
law 3352
subst 3343 8 3339 3351 3353
mp 3340 3341 3354
+ 2878 6
= 3356 1
s 19
s 3283
= 3359 1
s 20
s 3281
= 3362 1
+ 17 9
+ 107 2954
= 3365 108
= 1 1934
subst 3367 1920 9 3004 2002
refl 3364
law 3369
subst 3366 9 1920 3368 3370
= 1 3365
addS 17 8
law 3373
subst 3372 3364 3361 3374 3370
subst 3363 3364 3334 3371 3375
= 3359 171
refl 3358
law 3378
subst 3377 19 20 461 3379
subst 3360 3361 3334 3376 3380
addS 18 1
law 3382
subst 3357 3358 3334 3381 3383
intro 3384
gen 3385
mp 3337 3355 3386
gen 3387
gen 3388
mp 24 3332 3389
intro 3390
+ 171 5
= 1920 3392
imp 14 3393
all 3394
= 1688 2
ind 14
+ 0 5
= 1 3398
refl 2
law 3400
subst 3399 2 1 2773 3401
subst 2761 1 2 3402 1694
mp 3396 3397 3403
= 2954 1
s 13
+ 6 17
= 1 3407
spec 11 1 461
spec 10 5 3409
refl 3392
law 3411
subst 3408 3392 3406 3410 3412
= 2954 171
refl 9
law 3415
subst 3414 8 13 461 3416
subst 3405 3406 3392 3413 3417
subst 1935 9 3392 3418 3004
intro 3419
gen 3420
mp 3395 3404 3421
gen 3422
mp 16 3391 3423
intro 3424
+ 6 171
s 1920
= 3426 3427
imp 10 3428
all 3429
+ 171 0
= 3431 1689
ind 10
+ 6 0
= 3434 1
subst 1884 1 1688 3348 1909
add0 171
law 3437
subst 3435 171 1689 3436 3438
mp 3432 3433 3439
+ 154 6
= 3441 1
s 7
s 1936
= 3444 1
s 9
s 2954
= 3447 171
refl 3446
law 3449
subst 3448 9 1920 3368 3450
= 3444 171
refl 3443
law 3453
subst 3452 7 9 461 3454
subst 3445 3446 3427 3451 3455
addS 6 1
law 3457
subst 3442 3443 3427 3456 3458
intro 3459
gen 3460
mp 3430 3440 3461
gen 3462
mp 12 3425 3463
intro 3464
+ 0 171
= 3466 171
imp 3 3467
all 3468
+ 0 0
= 3470 0
ind 3
add0 0
law 3473
mp 3471 3472 3474
+ 0 6
= 3476 1
s 2
s 3398
= 3479 171
refl 3478
law 3481
subst 3480 2 1 461 3482
addS 0 1
law 3484
subst 3477 3478 171 3483 3485
intro 3486
gen 3487
mp 3469 3475 3488
mp 4 3465 3489"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 12 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False) → False) → (∀ n2 : Nat, (∀ n3 : Nat, ((((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1)))) → False)) → False) → ((∀ n4 : Nat, ((((((∀ n5 : Nat, (((n1 + n5) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n0 = 0) → (n2 = 0)) → (((((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n5 * n4) = n0) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n1) → False)) → False) → (((n0 = 0) → False) → (((∀ n5 : Nat, (((n1 * n5) = n4) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1)))) → False)) → False) → False) → (n2 = 0)) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n3 = (Nat.succ 0))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1))))) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (((((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n1)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1))))) → (∃ n4 : Nat, (((∃ n5 : Nat, ((n1 + n5) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n0 = 0) → (n2 = 0)) ∧ ((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)))))))) ∧ ((n5 * n4) = n0))) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n1)) → (((n0 = 0) → False) → ((∃ n5 : Nat, ((n1 * n5) = n4)) → False)))))))) ∧ ((((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n1)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1))))) → False) → (n2 = 0))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) → (n3 = (Nat.succ 0))))))))) :=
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
