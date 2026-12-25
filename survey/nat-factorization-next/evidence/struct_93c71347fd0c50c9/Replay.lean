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
v n4
= 4 27
imp 28 7
all 29
imp 30 7
v n5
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
v n3
= 49 0
imp 48 50
= 32 0
imp 52 50
* 1 5
s 54
= 4 55
imp 56 7
all 57
imp 58 7
* 3 55
+ 60 1
= 12 61
imp 62 7
all 63
imp 64 7
imp 65 7
imp 59 66
imp 67 7
s 12
+ 69 3
v n9
= 70 71
imp 72 7
all 73
imp 74 7
s 5
+ 76 3
* 69 49
s 78
= 77 79
imp 80 7
all 81
imp 82 7
* 3 79
+ 84 5
= 27 85
imp 86 7
all 87
imp 88 7
imp 89 7
imp 83 90
imp 91 7
v n10
* 5 93
s 94
+ 95 3
s 69
* 97 49
s 98
= 96 99
imp 100 7
all 101
imp 102 7
* 3 99
+ 104 94
= 27 105
imp 106 7
all 107
imp 108 7
imp 109 7
imp 103 110
imp 111 7
imp 92 112
imp 75 113
all 114
all 115
s 49
+ 117 3
v n7
s 119
* 120 5
s 121
= 118 122
imp 123 7
all 124
imp 125 7
* 3 122
+ 127 49
= 12 128
imp 129 7
all 130
imp 131 7
imp 132 7
imp 126 133
imp 134 7
imp 135 7
imp 116 136
imp 137 7
imp 138 7
imp 68 139
imp 140 7
imp 141 7
all 142
imp 143 7
imp 144 7
all 145
imp 146 7
* 3 5
v n6
= 148 149
imp 150 7
imp 147 151
imp 152 7
imp 153 7
all 154
imp 155 7
= 4 32
imp 157 7
all 158
imp 159 7
imp 52 7
* 32 3
= 162 5
imp 163 7
all 164
imp 165 7
imp 166 7
imp 161 167
imp 160 168
imp 169 7
imp 156 170
imp 171 7
imp 172 7
imp 53 173
imp 174 7
imp 175 7
imp 51 176
imp 177 7
imp 178 7
all 179
imp 180 7
imp 43 181
imp 43 7
= 12 0
imp 183 184
imp 185 7
imp 182 186
imp 187 7
= 70 119
imp 189 7
all 190
imp 191 7
v n8
* 5 193
s 194
+ 195 3
= 196 99
imp 197 7
all 198
imp 199 7
+ 104 194
= 27 201
imp 202 7
all 203
imp 204 7
imp 205 7
imp 200 206
imp 207 7
imp 92 208
imp 192 209
all 210
all 211
s 27
+ 213 3
s 32
* 215 5
s 216
= 214 217
imp 218 7
all 219
imp 220 7
* 3 217
+ 222 27
= 12 223
imp 224 7
all 225
imp 226 7
imp 227 7
imp 221 228
imp 229 7
imp 230 7
imp 212 231
imp 232 7
imp 233 7
imp 68 234
imp 235 7
imp 236 7
all 237
imp 238 7
imp 239 7
all 240
imp 241 7
= 5 0
= 3 0
imp 243 244
+ 1 3
= 246 12
imp 247 7
all 248
imp 249 7
= 77 49
imp 251 7
all 252
imp 253 7
* 12 5
+ 255 3
= 256 32
imp 257 7
imp 254 258
imp 259 7
imp 260 7
all 261
imp 262 7
imp 250 263
imp 264 7
imp 245 265
imp 266 7
imp 267 37
imp 242 268
imp 188 269
all 270
all 271
all 272
imp 26 273
all 274
all 275"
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
* 51 1
= 52 1
all 53
* 6 1
* 5 1
+ 56 1
= 55 57
all 58
all 59
* 1 5
= 56 61
all 62
all 63
* 17 8
* 17 5
* 17 1
+ 66 67
= 65 68
all 69
all 70
all 71
* 18 1
+ 67 56
= 73 74
all 75
all 76
all 77
= 52 5
bot
imp 79 80
all 81
imp 82 80
all 83
= 8 5
imp 85 80
all 86
imp 87 80
all 88
= 2 5
imp 90 80
all 91
imp 92 80
all 93
= 8 6
imp 95 80
all 96
imp 97 80
all 98
= 5 1
= 25 5
imp 101 80
all 102
imp 103 80
imp 100 104
all 105
all 106
v n3
+ 108 1
= 109 17
imp 110 80
all 111
imp 112 80
= 109 5
imp 114 80
all 115
imp 116 80
imp 104 117
imp 113 118
all 119
all 120
all 121
v n4
+ 123 1
= 124 108
imp 125 80
all 126
imp 127 80
+ 123 17
+ 129 1
+ 108 5
= 130 131
imp 132 80
all 133
imp 134 80
imp 104 135
imp 128 136
all 137
all 138
all 139
all 140
* 123 17
+ 142 1
* 108 5
= 143 144
imp 145 80
all 146
imp 147 80
imp 104 148
imp 128 149
all 150
all 151
all 152
all 153
s 17
+ 155 1
= 156 6
imp 157 80
all 158
imp 159 80
imp 104 160
all 161
all 162
= 7 5
imp 164 80
all 165
imp 166 80
imp 167 80
all 168
= 156 5
imp 170 80
all 171
imp 172 80
imp 100 80
imp 173 174
all 175
all 176
= 1 0
imp 178 80
s 1
= 5 180
imp 181 80
all 182
imp 183 80
imp 179 184
all 185
imp 104 80
= 8 17
imp 188 80
all 189
imp 190 80
imp 187 191
all 192
all 193
imp 174 173
imp 104 195
all 196
all 197
imp 191 100
imp 104 199
all 200
all 201
= 7 17
imp 203 80
all 204
imp 205 80
imp 187 206
all 207
all 208
s 123
+ 210 1
v n5
s 212
= 211 213
imp 214 80
all 215
imp 216 80
* 210 5
+ 218 108
= 219 212
* 210 1
+ 221 17
= 222 212
imp 223 191
imp 220 224
imp 217 225
all 226
all 227
all 228
all 229
all 230
all 231
s 108
= 156 233
imp 234 80
all 235
imp 236 80
* 233 1
+ 238 17
= 239 123
imp 240 80
all 241
imp 242 80
imp 243 80
imp 237 244
imp 245 80
= 7 233
imp 247 80
all 248
imp 249 80
+ 238 5
= 251 123
imp 252 80
all 253
imp 254 80
imp 255 80
imp 250 256
imp 257 80
imp 258 100
imp 246 259
all 260
all 261
all 262
all 263
* 155 108
s 265
= 7 266
imp 267 80
all 268
imp 269 80
* 1 266
+ 271 5
= 123 272
imp 273 80
all 274
imp 275 80
imp 276 80
imp 270 277
imp 278 80
* 266 1
+ 280 5
= 281 123
imp 282 80
all 283
imp 284 80
imp 285 80
imp 270 286
imp 287 80
imp 279 288
all 289
all 290
all 291
all 292
* 233 123
s 294
= 156 295
imp 296 80
all 297
imp 298 80
* 1 295
+ 300 17
= 212 301
imp 302 80
all 303
imp 304 80
imp 305 80
imp 299 306
imp 307 80
= 7 295
imp 309 80
all 310
imp 311 80
+ 300 5
= 212 313
imp 314 80
all 315
imp 316 80
imp 317 80
imp 312 318
imp 319 80
imp 320 100
imp 308 321
all 322
all 323
all 324
all 325
all 326
s 51
+ 328 1
* 51 5
s 330
= 329 331
imp 332 80
all 333
imp 334 80
* 1 331
+ 336 51
= 17 337
imp 338 80
all 339
imp 340 80
imp 341 80
imp 335 342
imp 343 80
= 156 0
imp 345 80
all 346
imp 347 80
v n6
* 5 349
s 350
+ 351 1
s 155
* 353 108
s 354
= 352 355
imp 356 80
all 357
imp 358 80
* 1 355
+ 360 350
= 123 361
imp 362 80
all 363
imp 364 80
imp 365 80
imp 359 366
imp 367 80
imp 279 368
imp 348 369
all 370
all 371
+ 233 1
= 373 331
imp 374 80
all 375
imp 376 80
+ 336 108
= 17 378
imp 379 80
all 380
imp 381 80
imp 382 80
imp 377 383
imp 384 80
imp 385 80
imp 372 386
imp 387 80
imp 388 80
imp 344 389
imp 390 80
imp 391 80
all 392
imp 393 80
imp 394 80
all 395
imp 396 80
= 1 51
imp 397 398
all 399
all 400
+ 51 1
= 402 6
imp 403 80
all 404
imp 405 80
all 406
= 251 17
imp 408 80
all 409
imp 410 80
imp 411 80
imp 250 412
imp 413 80
imp 414 80
all 415
imp 416 80
all 417
all 418
imp 288 279
all 420
all 421
all 422
all 423
imp 279 80
all 425
imp 426 80
all 427
all 428
all 429
s 349
= 156 431
imp 432 80
all 433
imp 434 80
v n7
* 5 436
s 437
+ 438 1
= 439 355
imp 440 80
all 441
imp 442 80
+ 360 437
= 123 444
imp 445 80
all 446
imp 447 80
imp 448 80
imp 443 449
imp 450 80
imp 279 451
imp 435 452
all 453
all 454
s 210
* 456 5
s 457
= 373 458
imp 459 80
all 460
imp 461 80
* 1 458
+ 463 108
= 17 464
imp 465 80
all 466
imp 467 80
imp 468 80
imp 462 469
imp 470 80
imp 471 80
imp 455 472
imp 473 80
imp 474 80
imp 344 475
imp 476 80
imp 477 80
all 478
imp 479 80
imp 480 80
all 481
imp 482 80
= 156 436
imp 484 80
all 485
imp 486 80
v n8
* 5 488
s 489
+ 490 1
= 491 355
imp 492 80
all 493
imp 494 80
+ 360 489
= 123 496
imp 497 80
all 498
imp 499 80
imp 500 80
imp 495 501
imp 502 80
imp 279 503
imp 487 504
all 505
all 506
* 213 5
s 508
= 373 509
imp 510 80
all 511
imp 512 80
* 1 509
+ 514 108
= 17 515
imp 516 80
all 517
imp 518 80
imp 519 80
imp 513 520
imp 521 80
imp 522 80
imp 507 523
imp 524 80
imp 525 80
imp 344 526
imp 527 80
imp 528 80
all 529
imp 530 80
imp 531 80
all 532
imp 533 80
* 1 108
= 5 535
imp 536 80
imp 534 537
imp 538 80
imp 539 80
all 540
imp 541 80
imp 483 542
all 543
all 544
all 545
= 211 509
imp 547 80
all 548
imp 549 80
+ 514 123
= 17 551
imp 552 80
all 553
imp 554 80
imp 555 80
imp 550 556
imp 557 80
imp 558 80
imp 507 559
imp 560 80
imp 561 80
imp 344 562
imp 563 80
imp 564 80
all 565
imp 566 80
imp 567 80
all 568
imp 569 80
imp 534 100
imp 570 571
all 572
all 573
all 574
all 575
+ 212 1
= 577 51
imp 578 80
all 579
imp 580 80
= 17 0
imp 581 582
= 108 0
imp 584 582
= 156 488
imp 586 80
all 587
imp 588 80
v n10
* 5 590
s 591
+ 592 1
= 593 355
imp 594 80
all 595
imp 596 80
+ 360 591
= 123 598
imp 599 80
all 600
imp 601 80
imp 602 80
imp 597 603
imp 604 80
imp 279 605
imp 589 606
all 607
all 608
* 431 5
s 610
= 373 611
imp 612 80
all 613
imp 614 80
* 1 611
+ 616 108
= 17 617
imp 618 80
all 619
imp 620 80
imp 621 80
imp 615 622
imp 623 80
imp 624 80
imp 609 625
imp 626 80
imp 627 80
imp 344 628
imp 629 80
imp 630 80
all 631
imp 632 80
imp 633 80
all 634
imp 635 80
* 1 17
= 637 123
imp 638 80
imp 636 639
imp 640 80
imp 641 80
all 642
imp 643 80
= 329 212
imp 645 80
all 646
imp 647 80
imp 584 80
* 212 1
= 650 17
imp 651 80
all 652
imp 653 80
imp 654 80
imp 649 655
imp 648 656
imp 657 80
imp 644 658
imp 659 80
imp 660 80
imp 585 661
imp 662 80
imp 663 80
imp 583 664
imp 665 80
v n9
* 5 667
s 668
+ 669 1
= 670 355
imp 671 80
all 672
imp 673 80
+ 360 668
= 123 675
imp 676 80
all 677
imp 678 80
imp 679 80
imp 674 680
imp 681 80
imp 279 682
imp 487 683
all 684
all 685
imp 686 523
imp 687 80
imp 688 80
imp 344 689
imp 690 80
imp 691 80
all 692
imp 693 80
imp 694 80
all 695
imp 696 80
= 61 108
imp 697 698
imp 666 699
all 700
all 701
all 702
all 703
all 704
= 329 108
imp 706 80
all 707
imp 708 80
= 56 123
imp 710 80
all 711
imp 712 80
imp 398 80
= 1 108
imp 714 715
imp 713 716
all 717
imp 718 80
imp 709 719
imp 720 80
= 124 51
imp 722 80
all 723
imp 724 80
imp 725 582
= 123 0
imp 727 582
imp 589 683
all 729
all 730
imp 731 625
imp 732 80
imp 733 80
imp 344 734
imp 735 80
imp 736 80
all 737
imp 738 80
imp 739 80
all 740
imp 741 80
= 61 212
imp 743 80
imp 742 744
imp 745 80
imp 746 80
all 747
imp 748 80
= 329 123
imp 750 80
all 751
imp 752 80
imp 727 80
* 123 1
= 755 5
imp 756 80
all 757
imp 758 80
imp 759 80
imp 754 760
imp 753 761
imp 762 80
imp 749 763
imp 764 80
imp 765 80
imp 728 766
imp 767 80
imp 768 80
imp 726 769
imp 770 80
imp 771 80
all 772
imp 773 80
imp 721 774
imp 721 80
= 5 0
imp 776 777
imp 778 80
imp 775 779
imp 780 80
= 156 349
imp 782 80
all 783
imp 784 80
imp 785 452
all 786
all 787
s 218
= 373 789
imp 790 80
all 791
imp 792 80
* 1 789
+ 794 108
= 17 795
imp 796 80
all 797
imp 798 80
imp 799 80
imp 793 800
imp 801 80
imp 802 80
imp 788 803
imp 804 80
imp 805 80
imp 344 806
imp 807 80
imp 808 80
all 809
imp 810 80
imp 811 80
all 812
imp 813 80
imp 814 713
imp 781 815
all 816
all 817
all 818
all 819
= 402 5
imp 821 80
all 822
imp 823 80
imp 824 184
all 825
= 373 212
imp 827 80
all 828
imp 829 80
* 123 108
+ 831 17
= 832 212
imp 833 80
imp 830 834
imp 835 80
= 7 212
imp 837 80
all 838
imp 839 80
* 123 5
+ 841 1
= 842 212
imp 843 80
imp 840 844
imp 845 80
= 108 5
= 17 1
imp 848 80
imp 847 849
imp 850 80
imp 846 851
imp 836 852
all 853
all 854
all 855
all 856
all 857
all 858
imp 582 777
= 402 108
imp 861 80
all 862
imp 863 80
= 7 123
imp 865 80
all 866
imp 867 80
* 108 17
+ 869 1
= 870 123
imp 871 80
imp 868 872
imp 873 80
imp 874 80
all 875
imp 876 80
imp 864 877
imp 878 80
imp 860 879
imp 880 80
imp 582 178
+ 144 1
= 883 123
imp 884 80
imp 868 885
imp 886 80
imp 887 80
all 888
imp 889 80
imp 864 890
imp 891 80
imp 882 892
imp 893 80
imp 894 100
imp 881 895
all 896
all 897
all 898
all 899
= 7 108
imp 901 80
all 902
imp 903 80
+ 66 1
= 905 108
imp 906 80
imp 904 907
imp 908 80
imp 909 881
all 910
all 911
all 912
all 913
= 402 17
imp 915 80
all 916
imp 917 80
= 402 66
imp 919 80
all 920
imp 921 80
imp 824 922
imp 918 923
all 924
all 925
imp 814 824
all 927
all 928
imp 824 929
all 930
imp 781 927
all 932
all 933
all 934
all 935
= 56 212
imp 937 80
all 938
imp 939 80
= 1 123
imp 714 941
imp 940 942
all 943
imp 944 80
imp 753 945
imp 946 80
imp 581 584
= 212 0
imp 949 584
= 156 667
imp 951 80
all 952
imp 953 80
imp 954 606
all 955
all 956
s 436
* 958 5
s 959
= 373 960
imp 961 80
all 962
imp 963 80
* 1 960
+ 965 108
= 17 966
imp 967 80
all 968
imp 969 80
imp 970 80
imp 964 971
imp 972 80
imp 973 80
imp 957 974
imp 975 80
imp 976 80
imp 344 977
imp 978 80
imp 979 80
all 980
imp 981 80
imp 982 80
all 983
imp 984 80
= 61 349
imp 986 80
imp 985 987
imp 988 80
imp 989 80
all 990
imp 991 80
imp 949 80
= 650 5
imp 994 80
all 995
imp 996 80
imp 997 80
imp 993 998
imp 648 999
imp 1000 80
imp 992 1001
imp 1002 80
imp 1003 80
imp 950 1004
imp 1005 80
imp 1006 80
imp 948 1007
imp 1008 80
imp 1009 80
all 1010
imp 1011 80
imp 947 1012
imp 947 80
imp 1014 582
imp 1015 80
imp 1013 1016
imp 1017 80
imp 777 178
= 905 212
imp 1020 80
imp 904 1021
imp 1022 80
imp 1023 80
all 1024
imp 1025 80
imp 918 1026
imp 1027 80
imp 1019 1028
imp 1029 80
imp 1030 710
imp 570 1031
imp 1018 1032
all 1033
all 1034
all 1035
all 1036
all 1037
= 330 1
= 56 349
imp 1040 80
all 1041
imp 1042 80
= 1 212
imp 714 1044
imp 1043 1045
all 1046
imp 1047 80
imp 648 1048
imp 1049 80
+ 349 1
= 1051 51
imp 1052 80
all 1053
imp 1054 80
imp 1055 727
= 349 0
imp 1057 727
= 156 590
imp 1059 80
all 1060
imp 1061 80
v n11
* 5 1063
s 1064
+ 1065 1
= 1066 355
imp 1067 80
all 1068
imp 1069 80
+ 360 1064
= 123 1071
imp 1072 80
all 1073
imp 1074 80
imp 1075 80
imp 1070 1076
imp 1077 80
imp 279 1078
imp 1062 1079
all 1080
all 1081
s 488
* 1083 5
s 1084
= 373 1085
imp 1086 80
all 1087
imp 1088 80
* 1 1085
+ 1090 108
= 17 1091
imp 1092 80
all 1093
imp 1094 80
imp 1095 80
imp 1089 1096
imp 1097 80
imp 1098 80
imp 1082 1099
imp 1100 80
imp 1101 80
imp 344 1102
imp 1103 80
imp 1104 80
all 1105
imp 1106 80
imp 1107 80
all 1108
imp 1109 80
= 61 436
imp 1111 80
imp 1110 1112
imp 1113 80
imp 1114 80
all 1115
imp 1116 80
= 329 349
imp 1118 80
all 1119
imp 1120 80
imp 1057 80
* 349 1
= 1123 5
imp 1124 80
all 1125
imp 1126 80
imp 1127 80
imp 1122 1128
imp 1121 1129
imp 1130 80
imp 1117 1131
imp 1132 80
imp 1133 80
imp 1058 1134
imp 1135 80
imp 1136 80
imp 1056 1137
imp 1138 80
imp 1139 80
all 1140
imp 1141 80
imp 1050 1142
imp 1050 80
imp 1144 584
imp 1145 80
imp 1143 1146
imp 1147 80
+ 213 1
= 1149 611
imp 1150 80
all 1151
imp 1152 80
+ 616 212
= 17 1154
imp 1155 80
all 1156
imp 1157 80
imp 1158 80
imp 1153 1159
imp 1160 80
imp 1161 80
imp 731 1162
imp 1163 80
imp 1164 80
imp 344 1165
imp 1166 80
imp 1167 80
all 1168
imp 1169 80
imp 1170 80
all 1171
imp 1172 80
= 883 349
imp 1174 80
imp 868 1175
imp 1176 80
imp 1177 80
all 1178
imp 1179 80
imp 864 1180
imp 1181 80
imp 882 1182
imp 1183 80
= 67 212
imp 1184 1185
imp 1173 1186
imp 1148 1187
= 56 436
imp 1189 80
all 1190
imp 1191 80
= 1 349
imp 714 1193
imp 1192 1194
all 1195
imp 1196 80
imp 1121 1197
imp 1198 80
+ 436 1
= 1200 51
imp 1201 80
all 1202
imp 1203 80
imp 1204 949
= 436 0
imp 1206 949
= 156 1063
imp 1208 80
all 1209
imp 1210 80
v n12
* 5 1212
s 1213
+ 1214 1
= 1215 355
imp 1216 80
all 1217
imp 1218 80
+ 360 1213
= 123 1220
imp 1221 80
all 1222
imp 1223 80
imp 1224 80
imp 1219 1225
imp 1226 80
imp 279 1227
imp 1211 1228
all 1229
all 1230
s 667
* 1232 5
s 1233
= 373 1234
imp 1235 80
all 1236
imp 1237 80
* 1 1234
+ 1239 108
= 17 1240
imp 1241 80
all 1242
imp 1243 80
imp 1244 80
imp 1238 1245
imp 1246 80
imp 1247 80
imp 1231 1248
imp 1249 80
imp 1250 80
imp 344 1251
imp 1252 80
imp 1253 80
all 1254
imp 1255 80
imp 1256 80
all 1257
imp 1258 80
= 61 488
imp 1260 80
imp 1259 1261
imp 1262 80
imp 1263 80
all 1264
imp 1265 80
= 329 436
imp 1267 80
all 1268
imp 1269 80
imp 1206 80
* 436 1
= 1272 5
imp 1273 80
all 1274
imp 1275 80
imp 1276 80
imp 1271 1277
imp 1270 1278
imp 1279 80
imp 1266 1280
imp 1281 80
imp 1282 80
imp 1207 1283
imp 1284 80
imp 1285 80
imp 1205 1286
imp 1287 80
imp 1288 80
all 1289
imp 1290 80
imp 1199 1291
imp 1199 80
imp 1293 727
imp 1294 80
imp 1292 1295
imp 1296 80
= 211 960
imp 1298 80
all 1299
imp 1300 80
+ 965 123
= 17 1302
imp 1303 80
all 1304
imp 1305 80
imp 1306 80
imp 1301 1307
imp 1308 80
imp 1309 80
imp 957 1310
imp 1311 80
imp 1312 80
imp 344 1313
imp 1314 80
imp 1315 80
all 1316
imp 1317 80
imp 1318 80
all 1319
imp 1320 80
= 905 436
imp 1322 80
imp 904 1323
imp 1324 80
imp 1325 80
all 1326
imp 1327 80
imp 918 1328
imp 1329 80
imp 1019 1330
imp 1331 80
imp 1332 1040
imp 1321 1333
imp 1297 1334
all 1335
= 56 488
imp 1337 80
all 1338
imp 1339 80
= 1 436
imp 714 1341
imp 1340 1342
all 1343
imp 1344 80
imp 1270 1345
imp 1346 80
+ 488 1
= 1348 51
imp 1349 80
all 1350
imp 1351 80
imp 1352 584
= 488 0
imp 1354 584
v n13
* 5 1356
s 1357
+ 1358 1
= 1359 355
imp 1360 80
all 1361
imp 1362 80
+ 360 1357
= 123 1364
imp 1365 80
all 1366
imp 1367 80
imp 1368 80
imp 1363 1369
imp 1370 80
imp 279 1371
imp 954 1372
all 1373
all 1374
imp 1375 974
imp 1376 80
imp 1377 80
imp 344 1378
imp 1379 80
imp 1380 80
all 1381
imp 1382 80
imp 1383 80
all 1384
imp 1385 80
= 61 667
imp 1387 80
imp 1386 1388
imp 1389 80
imp 1390 80
all 1391
imp 1392 80
= 329 488
imp 1394 80
all 1395
imp 1396 80
imp 1354 80
* 488 1
= 1399 5
imp 1400 80
all 1401
imp 1402 80
imp 1403 80
imp 1398 1404
imp 1397 1405
imp 1406 80
imp 1393 1407
imp 1408 80
imp 1409 80
imp 1355 1410
imp 1411 80
imp 1412 80
imp 1353 1413
imp 1414 80
imp 1415 80
all 1416
imp 1417 80
imp 1347 1418
imp 1347 80
imp 1420 582
imp 1421 80
imp 1419 1422
imp 1423 80
imp 487 1079
all 1425
all 1426
imp 1427 559
imp 1428 80
imp 1429 80
imp 344 1430
imp 1431 80
imp 1432 80
all 1433
imp 1434 80
imp 1435 80
all 1436
imp 1437 80
= 905 488
imp 1439 80
imp 904 1440
imp 1441 80
imp 1442 80
all 1443
imp 1444 80
imp 918 1445
imp 1446 80
imp 1019 1447
imp 1448 80
imp 1449 1189
imp 1438 1450
imp 1424 1451
all 1452
all 1453
= 667 0
imp 1455 584
= 61 590
imp 1457 80
imp 985 1458
imp 1459 80
imp 1460 80
all 1461
imp 1462 80
imp 1455 80
imp 1464 998
imp 648 1465
imp 1466 80
imp 1463 1467
imp 1468 80
imp 1469 80
imp 1456 1470
imp 1471 80
imp 1472 80
imp 948 1473
imp 1474 80
imp 1475 80
all 1476
imp 1477 80
imp 947 1478
imp 1479 1016
imp 1480 80
= 905 667
imp 1482 80
imp 904 1483
imp 1484 80
imp 1485 80
all 1486
imp 1487 80
imp 918 1488
imp 1489 80
imp 1019 1490
imp 1491 80
imp 1492 1337
imp 570 1493
imp 1481 1494
all 1495
all 1496
all 1497
hyp
spec 1037 123 1499
spec 1498 108 1500
spec 1454 17 1501
spec 1336 5 1502
spec 1188 1 1503
mp 1018 1504 1499
mp 570 1505 1499
mp 1030 1506 1499
= 330 61
= 1 17
imp 348 504
all 1510
all 1511
= 211 331
imp 1513 80
all 1514
imp 1515 80
+ 336 123
= 17 1517
imp 1518 80
all 1519
imp 1520 80
imp 1521 80
imp 1516 1522
imp 1523 80
imp 1524 80
imp 1512 1525
imp 1526 80
imp 1527 80
imp 344 1528
imp 1529 80
imp 1530 80
all 1531
imp 1532 80
imp 1533 80
all 1534
imp 1535 80
imp 348 683
all 1537
all 1538
imp 1539 386
imp 1540 80
imp 1541 80
imp 344 1542
imp 1543 80
imp 1544 80
all 1545
imp 1546 80
imp 1547 80
all 1548
imp 1549 80
imp 1550 398
spec 400 108 1499
spec 1551 5 1552
= 156 212
imp 1554 80
all 1555
imp 1556 80
imp 1557 683
all 1558
all 1559
* 233 5
s 1561
= 1149 1562
imp 1563 80
all 1564
imp 1565 80
* 1 1562
+ 1567 212
= 17 1568
imp 1569 80
all 1570
imp 1571 80
imp 1572 80
imp 1566 1573
imp 1574 80
imp 1575 80
imp 1560 1576
imp 1577 80
imp 1578 80
imp 344 1579
imp 1580 80
imp 1581 80
all 1582
imp 1583 80
imp 1584 80
all 1585
imp 1586 80
mp 1015 1499 1499
intro 1588
intro 1589
mp 1017 1499 1590
intro 1591
dne 1592
mp 1014 1593 1499
subst 1587 17 0 1594 1499
mp 1536 1553 1595
refl 5
law 1597
subst 1509 5 51 1596 1598
refl 52
law 1600
subst 1508 51 5 1599 1601
subst 1039 56 123 1507 1602
= 1 330
spec 53 1 1499
subst 1604 52 1 1605 1601
subst 100 52 123 1603 1606
intro 1607
intro 1608
intro 1609
gen 1610
gen 1611
gen 1612
intro 1613
gen 1614
gen 1615
intro 1616
imp 1185 80
all 1618
imp 742 1043
imp 1148 1620
imp 1204 582
imp 1206 582
imp 589 1228
all 1624
all 1625
imp 1626 625
imp 1627 80
imp 1628 80
imp 344 1629
imp 1630 80
imp 1631 80
all 1632
imp 1633 80
imp 1634 80
all 1635
imp 1636 80
imp 1637 1261
imp 1638 80
imp 1639 80
all 1640
imp 1641 80
imp 1642 1280
imp 1643 80
imp 1644 80
imp 1623 1645
imp 1646 80
imp 1647 80
imp 1622 1648
imp 1649 80
imp 1650 80
all 1651
imp 1652 80
imp 1199 1653
imp 1293 777
imp 1655 80
imp 1654 1656
imp 1657 80
imp 785 606
all 1659
all 1660
imp 1661 803
imp 1662 80
imp 1663 80
imp 344 1664
imp 1665 80
imp 1666 80
all 1667
imp 1668 80
imp 1669 80
all 1670
imp 1671 80
imp 1672 1192
imp 1658 1673
all 1674
imp 1354 582
imp 742 1388
imp 1677 80
imp 1678 80
all 1679
imp 1680 80
imp 1398 760
imp 753 1682
imp 1683 80
imp 1681 1684
imp 1685 80
imp 1686 80
imp 1676 1687
imp 1688 80
imp 1689 80
imp 726 1690
imp 1691 80
imp 1692 80
all 1693
imp 1694 80
imp 721 1695
imp 1696 779
imp 1697 80
imp 814 1340
imp 1698 1699
all 1700
all 1701
spec 819 123 1499
spec 1702 108 1703
spec 1675 17 1704
spec 1621 5 1705
mp 1018 1706 1499
mp 570 1707 1499
= 66 212
* 108 1
= 1710 349
= 870 349
imp 1712 80
imp 868 1713
imp 1714 80
imp 1715 80
all 1716
imp 1717 80
imp 864 1718
imp 1719 80
imp 860 1720
imp 1721 80
= 402 123
imp 1723 80
all 1724
imp 1725 80
+ 831 1
= 1727 436
imp 1728 80
imp 840 1729
imp 1730 80
imp 1731 80
all 1732
imp 1733 80
imp 1726 1734
imp 1735 80
imp 585 1736
imp 1737 80
imp 584 178
= 842 436
imp 1740 80
imp 840 1741
imp 1742 80
imp 1743 80
all 1744
imp 1745 80
imp 1726 1746
imp 1747 80
imp 1739 1748
imp 1749 80
imp 1750 848
imp 1738 1751
imp 727 777
= 402 212
imp 1754 80
all 1755
imp 1756 80
= 7 349
imp 1758 80
all 1759
imp 1760 80
* 212 17
+ 1762 1
= 1763 488
imp 1764 80
imp 1761 1765
imp 1766 80
imp 1767 80
all 1768
imp 1769 80
imp 1757 1770
imp 1771 80
imp 1753 1772
imp 1773 80
imp 727 178
* 212 5
+ 1776 1
= 1777 488
imp 1778 80
imp 1761 1779
imp 1780 80
imp 1781 80
all 1782
imp 1783 80
imp 1757 1784
imp 1785 80
imp 1775 1786
imp 1787 80
imp 1788 100
imp 1774 1789
all 1790
= 870 667
imp 1792 80
imp 868 1793
imp 1794 80
imp 1795 80
all 1796
imp 1797 80
imp 864 1798
imp 1799 80
imp 860 1800
imp 1801 80
= 883 667
imp 1803 80
imp 868 1804
imp 1805 80
imp 1806 80
all 1807
imp 1808 80
imp 864 1809
imp 1810 80
imp 882 1811
imp 1812 80
imp 1813 100
imp 1802 1814
all 1815
all 1816
spec 899 212 1499
spec 1817 17 1818
spec 1791 5 1819
spec 1752 1 1820
mp 1722 1821 1499
+ 67 0
= 1823 212
imp 1824 80
imp 864 1825
imp 1826 80
imp 584 777
= 143 436
imp 1829 80
imp 840 1830
imp 1831 80
imp 1832 80
all 1833
imp 1834 80
imp 1726 1835
imp 1836 80
imp 1828 1837
imp 1838 80
imp 1177 1839
imp 1743 1774
all 1841
imp 1442 1802
all 1843
all 1844
spec 913 212 1499
spec 1845 17 1846
spec 1842 1 1847
spec 1840 0 1848
imp 985 824
imp 1297 1850
imp 1352 582
imp 589 1372
all 1853
all 1854
imp 1855 625
imp 1856 80
imp 1857 80
imp 344 1858
imp 1859 80
imp 1860 80
all 1861
imp 1862 80
imp 1863 80
all 1864
imp 1865 80
imp 1866 1388
imp 1867 80
imp 1868 80
all 1869
imp 1870 80
imp 1871 1407
imp 1872 80
imp 1873 80
imp 1676 1874
imp 1875 80
imp 1876 80
imp 1852 1877
imp 1878 80
imp 1879 80
all 1880
imp 1881 80
imp 1347 1882
imp 1420 777
imp 1884 80
imp 1883 1885
imp 1886 80
imp 785 1079
all 1888
all 1889
imp 1890 803
imp 1891 80
imp 1892 80
imp 344 1893
imp 1894 80
imp 1895 80
all 1896
imp 1897 80
imp 1898 80
all 1899
imp 1900 80
imp 1901 824
imp 1887 1902
all 1903
imp 1455 582
imp 742 1458
imp 1906 80
imp 1907 80
all 1908
imp 1909 80
imp 1464 760
imp 753 1911
imp 1912 80
imp 1910 1913
imp 1914 80
imp 1915 80
imp 1905 1916
imp 1917 80
imp 1918 80
imp 726 1919
imp 1920 80
imp 1921 80
all 1922
imp 1923 80
imp 721 1924
imp 1925 779
imp 1926 80
imp 1927 927
all 1928
all 1929
spec 935 212 1499
spec 1930 123 1931
spec 1904 108 1932
spec 1851 17 1933
mp 1148 1934 1499
mp 1173 1935 1499
mp 864 1499 1936
+ 144 0
= 1938 1
= 1 144
= 1710 535
spec 63 17 1499
spec 1941 1 1942
refl 67
law 1944
subst 1940 67 637 1943 1945
+ 637 0
add0 637
law 1948
+ 1 0
= 1938 1950
refl 1823
law 1952
subst 1951 67 637 1943 1953
subst 1939 1947 637 1949 1954
subst 1939 637 67 1946 1955
subst 1939 67 212 1499 1956
mp 1824 1937 1957
intro 1958
mp 1827 1849 1959
mp 1184 1822 1960
subst 1509 5 1 1961 1598
subst 1711 1 5 1962 1499
mp 1709 1499 1963
intro 1964
gen 1965
mp 1619 1708 1966
intro 1967
dne 1968
intro 1969
intro 1970
intro 1971
gen 1972
gen 1973
gen 1974
gen 1975
gen 1976
mp 1038 1617 1977
intro 1978
= 1 5
imp 348 452
all 1981
all 1982
imp 1983 386
imp 1984 80
imp 1985 80
imp 344 1986
imp 1987 80
imp 1988 80
all 1989
imp 1990 80
imp 1991 80
all 1992
imp 1993 80
imp 1512 386
imp 1995 80
imp 1996 80
imp 344 1997
imp 1998 80
imp 1999 80
all 2000
imp 2001 80
imp 2002 80
all 2003
imp 2004 80
imp 2005 398
spec 400 17 1499
spec 2006 1 2007
imp 1557 504
all 2009
all 2010
= 211 1562
imp 2012 80
all 2013
imp 2014 80
+ 1567 123
= 17 2016
imp 2017 80
all 2018
imp 2019 80
imp 2020 80
imp 2015 2021
imp 2022 80
imp 2023 80
imp 2011 2024
imp 2025 80
imp 2026 80
imp 344 2027
imp 2028 80
imp 2029 80
all 2030
imp 2031 80
imp 2032 80
all 2033
imp 2034 80
mp 778 1499 1499
intro 2036
intro 2037
mp 780 1499 2038
intro 2039
dne 2040
mp 776 2041 1499
subst 2035 5 0 2042 1499
mp 1994 2008 2043
refl 1
law 2045
subst 1980 1 51 2044 2046
spec 406 0 1499
subst 824 51 1 2047 2048
mp 824 1499 2049
intro 2050
imp 534 824
imp 785 683
all 2053
all 2054
imp 2055 803
imp 2056 80
imp 2057 80
imp 344 2058
imp 2059 80
imp 2060 80
all 2061
imp 2062 80
imp 2063 80
all 2064
imp 2065 80
imp 2066 824
all 2067
spec 930 17 1499
= 402 328
imp 2070 80
all 2071
imp 2072 80
= 329 5
imp 2074 80
all 2075
imp 2076 80
imp 2077 824
imp 2073 2078
imp 104 824
imp 918 2080
all 2081
spec 121 51 1499
spec 2082 328 2083
spec 2079 17 2084
spec 98 51 1499
mp 2073 2085 2086
mp 709 1499 1499
intro 2088
intro 2089
mp 720 1499 2090
intro 2091
dne 2092
mp 709 2087 2093
mp 864 2069 2094
spec 2068 5 2095
spec 2052 1 2096
mp 814 2097 1499
mp 824 1499 2098
intro 2099
mp 776 2051 2100
intro 2101
dne 2102
intro 2103
intro 2104
gen 2105
gen 2106
gen 2107
gen 2108
mp 936 1979 2109
intro 2110
imp 483 824
all 2112
imp 928 2113
all 2114
imp 397 824
all 2116
ind 928
imp 1994 398
spec 400 5 1499
spec 2119 1 2120
mp 397 2121 1499
subst 1980 1 51 2122 2046
spec 88 51 1499
subst 824 51 1 2123 2124
intro 2125
gen 2126
mp 2117 2118 2127
= 156 958
imp 2129 80
all 2130
imp 2131 80
imp 2132 504
all 2133
all 2134
s 213
* 2136 5
s 2137
= 373 2138
imp 2139 80
all 2140
imp 2141 80
* 1 2138
+ 2143 108
= 17 2144
imp 2145 80
all 2146
imp 2147 80
imp 2148 80
imp 2142 2149
imp 2150 80
imp 2151 80
imp 2135 2152
imp 2153 80
imp 2154 80
imp 344 2155
imp 2156 80
imp 2157 80
all 2158
imp 2159 80
imp 2160 80
all 2161
imp 2162 80
* 1 123
= 5 2164
imp 2165 80
imp 742 2166
imp 2167 80
imp 2168 80
all 2169
imp 2170 80
imp 2163 2171
imp 435 683
all 2173
all 2174
imp 2175 472
imp 2176 80
imp 2177 80
imp 344 2178
imp 2179 80
imp 2180 80
all 2181
imp 2182 80
imp 2183 80
all 2184
imp 2185 80
imp 487 606
all 2187
all 2188
imp 2189 523
imp 2190 80
imp 2191 80
imp 344 2192
imp 2193 80
imp 2194 80
all 2195
imp 2196 80
imp 2197 80
all 2198
imp 2199 80
* 1 212
= 5 2201
imp 2202 80
imp 2200 2203
imp 2204 80
imp 2205 80
all 2206
imp 2207 80
imp 2186 2208
all 2209
spec 545 17 1499
spec 2210 5 2211
spec 2172 1 2212
mp 483 2213 1499
mp 536 1499 1499
intro 2215
intro 2216
mp 538 1499 2217
intro 2218
dne 2219
subst 1509 5 535 2220 1598
spec 925 1 1499
spec 924 108 2222
imp 742 824
spec 2224 1 1499
mp 534 1499 1499
intro 2226
intro 2227
mp 538 1499 2228
intro 2229
dne 2230
mp 534 2225 2231
mp 824 2223 2232
mp 1726 2233 1499
subst 824 535 5 2221 2234
mp 918 1499 2235
intro 2236
gen 2237
mp 541 2214 2238
intro 2239
dne 2240
intro 2241
gen 2242
intro 2243
gen 2244
mp 2115 2128 2245
intro 2246
gen 2247
mp 931 2111 2248
intro 2249
* 51 51
+ 2251 1
= 2252 66
imp 2253 80
all 2254
imp 2255 80
= 402 2251
imp 2257 80
all 2258
imp 2259 80
= 2252 5
imp 2261 80
all 2262
imp 2263 80
imp 2264 824
imp 2260 2265
spec 2082 2251 2083
spec 2266 56 2267
= 51 2251
= 51 1
imp 2270 824
spec 106 51 1499
spec 2271 2251 2272
= 1 2251
spec 53 51 1499
refl 2251
law 2276
subst 2274 2251 51 2275 2277
mp 2269 2273 2278
mp 2260 2268 2279
= 2252 144
imp 2281 80
all 2282
imp 2283 80
imp 824 2284
imp 864 2285
* 51 17
+ 2287 1
= 2288 841
imp 2289 80
all 2290
imp 2291 80
imp 104 2292
imp 1726 2293
all 2294
= 2288 144
imp 2296 80
all 2297
imp 2298 80
imp 104 2299
imp 864 2300
all 2301
all 2302
spec 153 51 1499
spec 2303 5 2304
spec 2295 51 2305
spec 2286 1 2306
mp 918 2307 1499
mp 824 2308 1499
mp 2256 2280 2309
intro 2310
intro 2311
gen 2312
gen 2313
mp 926 2250 2314
intro 2315
= 0 17
= 0 1
imp 2318 80
imp 824 2319
spec 176 0 1499
spec 2320 17 2321
= 402 155
imp 2323 80
all 2324
imp 2325 80
imp 173 824
imp 2326 2327
spec 2082 180 2083
spec 2328 17 2329
imp 93 406
spec 162 0 1499
spec 2331 1 2332
spec 93 1 1499
mp 93 2333 2334
mp 406 2330 2335
mp 904 1499 1499
intro 2337
intro 2338
mp 908 1499 2339
intro 2340
dne 2341
mp 904 2336 2342
mp 864 2322 2343
refl 17
law 2345
subst 715 17 0 1499 2346
mp 2317 2344 2347
intro 2348
dne 2349
intro 2350
mp 860 1499 2351
spec 875 1 1499
mp 909 2353 1499
intro 2354
intro 2355
mp 878 2352 2356
intro 2357
intro 2358
gen 2359
gen 2360
gen 2361
gen 2362
mp 914 2316 2363
intro 2364
imp 582 80
mp 878 1499 1499
intro 2367
intro 2368
mp 880 1499 2369
intro 2370
dne 2371
imp 2317 80
= 2 108
imp 2374 80
all 2375
imp 2376 80
imp 2319 824
imp 93 2378
spec 197 0 1499
spec 2379 17 2380
spec 93 17 1499
mp 2377 2381 2382
refl 0
law 2384
subst 178 0 17 1499 2385
mp 582 1499 2386
intro 2387
mp 2373 2383 2388
mp 864 2372 2389
= 143 212
imp 2391 80
imp 840 2392
imp 2393 80
imp 2394 80
all 2395
imp 2396 80
imp 1726 2397
imp 2398 80
imp 1828 2399
mp 2398 1499 1499
intro 2401
intro 2402
mp 2400 1499 2403
intro 2404
dne 2405
= 0 108
imp 2407 80
= 2 123
imp 2409 80
all 2410
imp 2411 80
spec 2379 108 2380
spec 93 108 1499
mp 2412 2413 2414
subst 178 0 108 1499 2385
mp 584 1499 2416
intro 2417
mp 2408 2415 2418
mp 1726 2406 2419
= 108 17
imp 2421 174
+ 831 5
= 2423 212
imp 2424 80
imp 1557 2425
imp 2426 80
= 373 349
imp 2428 80
all 2429
imp 2430 80
* 212 123
+ 2432 17
= 2433 349
imp 2434 80
imp 2431 2435
imp 2436 80
* 212 108
+ 2438 1
= 2439 349
imp 2440 80
imp 1761 2441
imp 2442 80
= 123 108
imp 2444 849
imp 2445 80
imp 2443 2446
imp 2437 2447
= 211 436
imp 2449 80
all 2450
imp 2451 80
* 349 212
+ 2453 108
= 2454 436
imp 2455 80
imp 2452 2456
imp 2457 80
= 7 436
imp 2459 80
all 2460
imp 2461 80
* 349 5
+ 2463 1
= 2464 436
imp 2465 80
imp 2462 2466
imp 2467 80
= 212 5
= 108 1
imp 2470 80
imp 2469 2471
imp 2472 80
imp 2468 2473
imp 2458 2474
all 2475
= 373 488
imp 2477 80
all 2478
imp 2479 80
* 436 349
+ 2481 17
= 2482 488
imp 2483 80
imp 2480 2484
imp 2485 80
= 7 488
imp 2487 80
all 2488
imp 2489 80
* 436 5
+ 2491 1
= 2492 488
imp 2493 80
imp 2490 2494
imp 2495 80
= 349 5
imp 2497 849
imp 2498 80
imp 2496 2499
imp 2486 2500
all 2501
all 2502
= 373 667
imp 2504 80
all 2505
imp 2506 80
* 488 108
+ 2508 17
= 2509 667
imp 2510 80
imp 2507 2511
imp 2512 80
= 7 667
imp 2514 80
all 2515
imp 2516 80
* 488 5
+ 2518 1
= 2519 667
imp 2520 80
imp 2517 2521
imp 2522 80
imp 2523 851
imp 2513 2524
all 2525
all 2526
all 2527
= 832 590
imp 2529 80
imp 830 2530
imp 2531 80
= 842 590
imp 2533 80
imp 840 2534
imp 2535 80
imp 2536 851
imp 2532 2537
all 2538
all 2539
all 2540
all 2541
spec 858 212 1499
spec 2542 123 2543
spec 2528 108 2544
spec 2503 5 2545
spec 2476 17 2546
spec 2448 1 2547
mp 2427 2548 1499
mp 2394 2549 1499
mp 2421 1499 1499
intro 2551
intro 2552
mp 2422 2550 2553
intro 2554
dne 2555
intro 2556
mp 2391 1499 1499
intro 2558
intro 2559
mp 2393 1499 2560
intro 2561
dne 2562
mp 2391 2557 2563
intro 2564
mp 840 1499 1499
intro 2566
intro 2567
mp 2393 1499 2568
intro 2569
dne 2570
mp 840 2565 2571
intro 2572
mp 2394 2573 1499
mp 2421 1499 2574
intro 2575
gen 2576
mp 2396 2420 2577
intro 2578
dne 2579
intro 2580
mp 871 1499 1499
intro 2582
intro 2583
mp 873 1499 2584
intro 2585
dne 2586
mp 871 2581 2587
intro 2588
mp 868 1499 1499
intro 2590
intro 2591
mp 873 1499 2592
intro 2593
dne 2594
mp 868 2589 2595
intro 2596
mp 874 2597 1499
mp 37 1499 2598
intro 2599
gen 2600
mp 876 2390 2601
intro 2602
dne 2603
mp 100 1499 2604
intro 2605
mp 882 1499 1499
intro 2607
intro 2608
mp 893 1499 2609
intro 2610
dne 2611
mp 582 2612 1499
subst 1980 1 0 2613 2046
mp 860 1499 1499
intro 2615
intro 2616
mp 880 1499 2617
intro 2618
dne 2619
mp 582 2620 1499
subst 848 0 1 2614 2621
mp 100 1499 2622
intro 2623
mp 2366 2606 2624
intro 2625
dne 2626
intro 2627
intro 2628
gen 2629
gen 2630
gen 2631
gen 2632
mp 900 2365 2633
intro 2634
= 212 180
imp 2636 80
all 2637
spec 825 123 1499
= 402 233
imp 2640 80
all 2641
imp 2642 80
= 402 210
imp 2644 80
all 2645
imp 2646 80
= 211 5
imp 2648 80
all 2649
imp 2650 80
imp 2651 824
imp 2647 2652
spec 2082 155 2083
spec 2653 123 2654
spec 2331 17 2332
mp 2377 2656 2382
mp 2643 2655 2657
mp 830 1499 1499
intro 2659
intro 2660
mp 835 1499 2661
intro 2662
dne 2663
mp 830 2658 2664
mp 1757 2639 2665
= 123 17
imp 847 80
imp 2667 2668
imp 2669 80
= 211 6
imp 2671 80
all 2672
imp 2673 80
* 180 123
+ 2675 108
= 2676 349
imp 2677 80
imp 2674 2678
imp 2679 80
* 180 17
+ 2681 5
= 2682 349
imp 2683 80
imp 160 2684
imp 2685 80
= 109 212
imp 2687 80
all 2688
imp 2689 80
= 577 108
imp 2691 80
all 2692
imp 2693 80
= 1051 5
imp 2695 80
all 2696
imp 2697 80
= 8 349
imp 2699 80
all 2700
imp 2701 80
= 212 1
imp 2702 2703
imp 2698 2704
spec 201 123 1499
spec 2705 17 2706
= 373 155
imp 2708 80
all 2709
imp 2710 80
* 6 108
+ 2712 17
= 2713 436
+ 55 123
= 2715 436
= 8 123
imp 2717 80
all 2718
imp 2719 80
imp 2716 2720
imp 2714 2721
imp 2711 2722
= 211 233
imp 2724 80
all 2725
imp 2726 80
* 155 5
+ 2728 108
= 2729 488
* 155 1
+ 2731 212
= 2732 488
imp 2733 191
imp 2730 2734
imp 2727 2735
all 2736
= 1149 210
imp 2738 80
all 2739
imp 2740 80
+ 1561 123
= 2742 667
= 239 667
imp 2744 191
imp 2743 2745
imp 2741 2746
all 2747
all 2748
= 219 590
= 222 590
imp 2751 191
imp 2750 2752
imp 217 2753
all 2754
all 2755
all 2756
= 219 1063
= 222 1063
imp 2759 191
imp 2758 2760
imp 217 2761
all 2762
all 2763
all 2764
all 2765
spec 231 349 1499
spec 2766 1 2767
spec 2757 5 2768
spec 2749 108 2769
spec 2737 17 2770
spec 2723 123 2771
mp 160 2772 1499
mp 2683 2773 1499
mp 2677 2774 1499
mp 2694 2707 2775
= 1149 155
imp 2777 80
all 2778
imp 2779 80
* 6 212
+ 2781 123
= 2782 436
+ 55 17
= 2784 436
imp 2785 2702
imp 2783 2786
imp 2780 2787
+ 431 1
= 2789 233
imp 2790 80
all 2791
imp 2792 80
+ 2728 212
= 2794 488
+ 2731 108
= 2796 488
imp 2797 191
imp 2795 2798
imp 2793 2799
all 2800
+ 958 1
= 2802 210
imp 2803 80
all 2804
imp 2805 80
+ 1561 349
= 2807 667
imp 2808 2745
imp 2806 2809
all 2810
all 2811
spec 2757 108 2768
spec 2812 5 2813
spec 2801 123 2814
spec 2788 17 2815
mp 2674 2816 1499
mp 2677 2817 1499
mp 2683 2818 1499
mp 2690 2776 2819
mp 2667 1499 2820
+ 2675 5
= 2676 2822
+ 1 123
= 2824 42
imp 2825 2667
+ 1 212
= 2827 13
imp 2828 2469
all 2829
spec 46 108 1499
spec 2830 5 2831
spec 2826 2675 2832
= 2782 1
= 436 1
= 2713 2784
refl 123
law 2837
subst 1044 123 17 2820 2838
refl 2682
law 2840
subst 2836 17 123 2839 2841
= 1 2713
subst 2843 2682 349 1499 2841
subst 2835 2682 2822 2842 2844
subst 2834 349 2822 2845 1499
mp 2823 2833 2846
mp 847 2821 2847
intro 2848
intro 2849
mp 2683 1499 1499
intro 2851
intro 2852
mp 2685 1499 2853
intro 2854
dne 2855
mp 2683 2850 2856
intro 2857
mp 160 1499 1499
intro 2859
intro 2860
mp 2685 1499 2861
intro 2862
dne 2863
mp 160 2858 2864
intro 2865
= 373 5
imp 2867 80
all 2868
imp 2869 80
+ 535 17
= 2871 436
imp 2872 80
imp 2870 2873
imp 2874 80
subst 2875 212 180 1499 1499
mp 2686 2866 2876
intro 2877
mp 2677 1499 1499
intro 2879
intro 2880
mp 2679 1499 2881
intro 2882
dne 2883
mp 2677 2878 2884
intro 2885
mp 2674 1499 1499
intro 2887
intro 2888
mp 2679 1499 2889
intro 2890
dne 2891
mp 2674 2886 2892
intro 2893
= 1149 5
imp 2895 80
all 2896
imp 2897 80
+ 2201 123
= 2899 436
imp 2900 80
imp 2898 2901
imp 2902 80
subst 2903 212 180 1499 1499
mp 2680 2894 2904
mp 2670 1499 2905
intro 2906
gen 2907
mp 2638 2666 2908
intro 2909
dne 2910
intro 2911
intro 2912
gen 2913
gen 2914
gen 2915
gen 2916
gen 2917
gen 2918
mp 859 2635 2919
intro 2920
spec 185 1 1499
spec 2320 1 2321
mp 824 2923 1499
subst 1980 1 0 1499 2046
mp 2318 2924 2925
intro 2926
mp 179 2922 2927
intro 2928
gen 2929
mp 826 2921 2930
intro 2931
spec 83 108 1499
subst 940 51 1 2047 2933
mp 713 1499 2934
intro 2935
mp 775 1499 1499
intro 2937
intro 2938
mp 780 1499 2939
intro 2940
dne 2941
mp 721 2942 1499
imp 1619 80
spec 1618 1 1499
= 637 349
imp 2946 80
imp 985 2947
imp 2948 80
imp 2949 80
all 2950
imp 2951 80
imp 993 655
imp 648 2953
imp 2954 80
imp 2952 2955
imp 2956 80
imp 2957 80
imp 950 2958
imp 2959 80
imp 2960 80
imp 948 2961
imp 2962 80
imp 742 743
imp 2963 2964
= 637 436
imp 2966 80
imp 1110 2967
imp 2968 80
imp 2969 80
all 2970
imp 2971 80
= 1123 17
imp 2973 80
all 2974
imp 2975 80
imp 2976 80
imp 1122 2977
imp 1121 2978
imp 2979 80
imp 2972 2980
imp 2981 80
imp 2982 80
imp 1058 2983
imp 2984 80
imp 2985 80
imp 1056 2986
imp 2987 80
imp 985 986
imp 2988 2989
all 2990
= 637 488
imp 2992 80
imp 1637 2993
imp 2994 80
imp 2995 80
all 2996
imp 2997 80
= 1272 17
imp 2999 80
all 3000
imp 3001 80
imp 3002 80
imp 1271 3003
imp 1270 3004
imp 3005 80
imp 2998 3006
imp 3007 80
imp 3008 80
imp 1623 3009
imp 3010 80
imp 3011 80
imp 1622 3012
imp 3013 80
imp 1427 523
imp 3015 80
imp 3016 80
imp 344 3017
imp 3018 80
imp 3019 80
all 3020
imp 3021 80
imp 3022 80
all 3023
imp 3024 80
imp 3025 1111
imp 3014 3026
all 3027
all 3028
imp 1866 639
imp 3030 80
imp 3031 80
all 3032
imp 3033 80
= 1399 17
imp 3035 80
all 3036
imp 3037 80
imp 3038 80
imp 649 3039
imp 1397 3040
imp 3041 80
imp 3034 3042
imp 3043 80
imp 3044 80
imp 585 3045
imp 3046 80
imp 3047 80
imp 1852 3048
imp 3049 80
imp 487 1228
all 3051
all 3052
imp 3053 523
imp 3054 80
imp 3055 80
imp 344 3056
imp 3057 80
imp 3058 80
all 3059
imp 3060 80
imp 3061 80
all 3062
imp 3063 80
imp 3064 698
imp 3050 3065
all 3066
all 3067
all 3068
spec 704 108 1499
spec 3069 123 3070
spec 3029 17 3071
spec 2991 1 3072
spec 2965 5 3073
mp 771 3074 1499
mp 570 3075 1499
mp 710 2945 3076
intro 3077
mp 2944 1499 3078
intro 3079
gen 3080
mp 773 2943 3081
intro 3082
dne 3083
mp 713 1499 3084
intro 3085
mp 776 2936 3086
intro 3087
dne 3088
intro 3089
intro 3090
gen 3091
gen 3092
gen 3093
gen 3094
mp 820 2932 3095
intro 3096
* 5 17
= 3098 123
= 535 212
= 211 611
imp 3101 80
all 3102
imp 3103 80
+ 616 123
= 17 3105
imp 3106 80
all 3107
imp 3108 80
imp 3109 80
imp 3104 3110
imp 3111 80
imp 3112 80
imp 609 3113
imp 3114 80
imp 3115 80
imp 344 3116
imp 3117 80
imp 3118 80
all 3119
imp 3120 80
imp 3121 80
all 3122
imp 3123 80
imp 954 1079
all 3125
all 3126
imp 3127 1310
imp 3128 80
imp 3129 80
imp 344 3130
imp 3131 80
imp 3132 80
all 3133
imp 3134 80
imp 3135 80
all 3136
imp 3137 80
imp 3127 974
imp 3139 80
imp 3140 80
imp 344 3141
imp 3142 80
imp 3143 80
all 3144
imp 3145 80
imp 3146 80
all 3147
imp 3148 80
imp 3149 100
imp 3138 3150
imp 1062 1228
all 3152
all 3153
= 211 1085
imp 3155 80
all 3156
imp 3157 80
+ 1090 123
= 17 3159
imp 3160 80
all 3161
imp 3162 80
imp 3163 80
imp 3158 3164
imp 3165 80
imp 3166 80
imp 3154 3167
imp 3168 80
imp 3169 80
imp 344 3170
imp 3171 80
imp 3172 80
all 3173
imp 3174 80
imp 3175 80
all 3176
imp 3177 80
imp 3154 1099
imp 3179 80
imp 3180 80
imp 344 3181
imp 3182 80
imp 3183 80
all 3184
imp 3185 80
imp 3186 80
all 3187
imp 3188 80
imp 3189 100
imp 3178 3190
all 3191
imp 487 1372
all 3193
all 3194
imp 3195 559
imp 3196 80
imp 3197 80
imp 344 3198
imp 3199 80
imp 3200 80
all 3201
imp 3202 80
imp 3203 80
all 3204
imp 3205 80
imp 3195 523
imp 3207 80
imp 3208 80
imp 344 3209
imp 3210 80
imp 3211 80
all 3212
imp 3213 80
imp 3214 80
all 3215
imp 3216 80
imp 3217 100
imp 3206 3218
all 3219
all 3220
spec 575 212 1499
spec 3221 108 3222
spec 3192 1 3223
spec 3151 5 3224
mp 636 3225 1499
mp 3124 3226 1499
subst 3100 1 5 3227 1499
intro 3228
mp 638 1499 1499
intro 3230
intro 3231
mp 640 1499 3232
intro 3233
dne 3234
mp 638 3229 3235
intro 3236
mp 636 1499 1499
intro 3238
intro 3239
mp 640 1499 3240
intro 3241
dne 3242
mp 636 3237 3243
intro 3244
mp 641 3245 1499
mp 3099 1499 3246
intro 3247
gen 3248
mp 643 1499 3249
intro 3250
dne 3251
intro 3252
mp 657 1499 1499
intro 3254
intro 3255
mp 659 1499 3256
intro 3257
dne 3258
mp 657 3253 3259
intro 3260
mp 644 1499 1499
intro 3262
intro 3263
mp 659 1499 3264
intro 3265
dne 3266
mp 644 3261 3267
intro 3268
mp 660 1499 1499
intro 3270
intro 3271
mp 662 1499 3272
intro 3273
dne 3274
mp 660 3269 3275
intro 3276
mp 585 1499 1499
intro 3278
intro 3279
mp 662 1499 3280
intro 3281
dne 3282
mp 585 3277 3283
intro 3284
mp 663 1499 1499
intro 3286
intro 3287
mp 665 1499 3288
intro 3289
dne 3290
mp 663 3285 3291
intro 3292
mp 583 1499 1499
intro 3294
intro 3295
mp 665 1499 3296
intro 3297
dne 3298
mp 583 3293 3299
intro 3300
mp 666 3301 1499
intro 3302
intro 3303
gen 3304
gen 3305
gen 3306
gen 3307
gen 3308
mp 705 3097 3309
intro 3310
= 211 2138
imp 3312 80
all 3313
imp 3314 80
+ 2143 123
= 17 3316
imp 3317 80
all 3318
imp 3319 80
imp 3320 80
imp 3315 3321
imp 3322 80
imp 3323 80
imp 2135 3324
imp 3325 80
imp 3326 80
imp 344 3327
imp 3328 80
imp 3329 80
all 3330
imp 3331 80
imp 3332 80
all 3333
imp 3334 80
imp 2163 100
imp 3335 3336
all 3337
all 3338
imp 574 3339
all 3340
imp 1983 1525
imp 3342 80
imp 3343 80
imp 344 3344
imp 3345 80
imp 3346 80
all 3347
imp 3348 80
imp 3349 80
all 3350
imp 3351 80
imp 1994 100
imp 3352 3353
all 3354
all 3355
ind 574
mp 1994 2008 1499
subst 1980 1 51 3358 2046
spec 2006 5 2007
mp 3352 3360 1499
subst 848 51 1 3359 3361
intro 3362
intro 3363
gen 3364
gen 3365
mp 3356 3357 3366
= 17 2164
imp 3368 80
imp 742 3369
imp 3370 80
imp 3371 80
all 3372
= 156 1083
imp 3374 80
all 3375
imp 3376 80
imp 3377 683
all 3378
all 3379
s 431
* 3381 5
s 3382
= 373 3383
imp 3384 80
all 3385
imp 3386 80
* 1 3383
+ 3388 108
= 17 3389
imp 3390 80
all 3391
imp 3392 80
imp 3393 80
imp 3387 3394
imp 3395 80
imp 3396 80
imp 3380 3397
imp 3398 80
imp 3399 80
imp 344 3400
imp 3401 80
imp 3402 80
all 3403
imp 3404 80
imp 3405 80
all 3406
imp 3407 80
imp 985 2203
imp 3409 80
imp 3410 80
all 3411
imp 3412 80
imp 3408 3413
imp 435 606
all 3415
all 3416
imp 3417 472
imp 3418 80
imp 3419 80
imp 344 3420
imp 3421 80
imp 3422 80
all 3423
imp 3424 80
imp 3425 80
all 3426
imp 3427 80
* 1 349
= 5 3429
imp 3430 80
imp 3025 3431
imp 3432 80
imp 3433 80
all 3434
imp 3435 80
imp 3428 3436
all 3437
spec 545 108 1499
spec 3438 17 3439
spec 3414 5 3440
mp 3335 3441 1499
= 17 2201
imp 3443 80
imp 985 3444
imp 3445 80
imp 3446 80
all 3447
= 211 3383
imp 3449 80
all 3450
imp 3451 80
+ 3388 123
= 17 3453
imp 3454 80
all 3455
imp 3456 80
imp 3457 80
imp 3452 3458
imp 3459 80
imp 3460 80
imp 3380 3461
imp 3462 80
imp 3463 80
imp 344 3464
imp 3465 80
imp 3466 80
all 3467
imp 3468 80
imp 3469 80
all 3470
imp 3471 80
= 156 1232
imp 3473 80
all 3474
imp 3475 80
imp 3476 606
all 3477
all 3478
s 958
* 3480 5
s 3481
= 373 3482
imp 3483 80
all 3484
imp 3485 80
* 1 3482
+ 3487 108
= 17 3488
imp 3489 80
all 3490
imp 3491 80
imp 3492 80
imp 3486 3493
imp 3494 80
imp 3495 80
imp 3479 3496
imp 3497 80
imp 3498 80
imp 344 3499
imp 3500 80
imp 3501 80
all 3502
imp 3503 80
imp 3504 80
all 3505
imp 3506 80
imp 1110 3431
imp 3508 80
imp 3509 80
all 3510
imp 3511 80
imp 3507 3512
imp 435 1079
all 3514
all 3515
imp 3516 472
imp 3517 80
imp 3518 80
imp 344 3519
imp 3520 80
imp 3521 80
all 3522
imp 3523 80
imp 3524 80
all 3525
imp 3526 80
* 1 436
= 5 3528
imp 3529 80
imp 3064 3530
imp 3531 80
imp 3532 80
all 3533
imp 3534 80
imp 3527 3535
all 3536
spec 545 123 1499
spec 3537 108 3538
spec 3513 5 3539
mp 3472 3540 1499
= 123 1
* 5 212
* 17 349
= 3544 1
mp 3443 1499 1499
intro 3546
intro 3547
mp 3445 1499 3548
intro 3549
dne 3550
subst 715 17 2201 3551 2346
= 3544 3429
= 1149 1085
imp 3554 80
all 3555
imp 3556 80
+ 1090 212
= 17 3558
imp 3559 80
all 3560
imp 3561 80
imp 3562 80
imp 3557 3563
imp 3564 80
imp 3565 80
imp 1082 3566
imp 3567 80
imp 3568 80
imp 344 3569
imp 3570 80
imp 3571 80
all 3572
imp 3573 80
imp 3574 80
all 3575
imp 3576 80
imp 1110 848
imp 3577 3578
= 211 1234
imp 3580 80
all 3581
imp 3582 80
+ 1239 123
= 17 3584
imp 3585 80
all 3586
imp 3587 80
imp 3588 80
imp 3583 3589
imp 3590 80
imp 3591 80
imp 1231 3592
imp 3593 80
imp 3594 80
imp 344 3595
imp 3596 80
imp 3597 80
all 3598
imp 3599 80
imp 3600 80
all 3601
imp 3602 80
imp 1259 100
imp 3603 3604
all 3605
spec 3606 5 1499
spec 3579 1 3607
= 108 3543
imp 3609 80
imp 1321 3610
mp 1321 1499 1499
intro 3612
intro 3613
mp 3611 1499 3614
intro 3615
dne 3616
mp 1321 3608 3617
mp 985 1499 1499
intro 3619
intro 3620
mp 3445 1499 3621
intro 3622
dne 3623
mp 985 3618 3624
refl 3543
law 3626
subst 3553 5 1 3625 3627
subst 3545 2201 17 3552 3628
mp 3609 1499 1499
intro 3630
intro 3631
mp 3611 1499 3632
intro 3633
dne 3634
subst 3542 3543 17 3629 3635
mp 2421 1499 3636
intro 3637
gen 3638
mp 3448 3541 3639
intro 3640
dne 3641
mp 37 1499 3642
intro 3643
gen 3644
mp 3373 3442 3645
intro 3646
dne 3647
intro 3648
intro 3649
gen 3650
gen 3651
intro 3652
gen 3653
mp 3341 3367 3654
gen 3655
mp 576 3311 3656
intro 3657
imp 3373 80
= 108 2201
imp 3660 80
imp 985 3661
imp 3662 80
imp 3663 80
all 3664
imp 3665 80
* 213 17
s 3667
= 7 3668
imp 3669 80
all 3670
imp 3671 80
* 1 3668
+ 3673 5
= 108 3674
imp 3675 80
all 3676
imp 3677 80
imp 3678 80
imp 3672 3679
imp 3680 80
imp 3681 80
all 3682
= 212 272
imp 3684 80
all 3685
imp 3686 80
imp 3687 80
imp 270 3688
imp 3689 80
imp 3690 80
all 3691
imp 3692 80
all 3693
spec 429 5 1499
spec 3694 1 3695
spec 427 108 3696
= 123 3429
imp 3698 80
imp 1110 3699
imp 3700 80
imp 3701 80
all 3702
imp 3703 80
spec 3702 1 1499
= 123 337
imp 3706 80
all 3707
imp 3708 80
imp 3709 80
imp 335 3710
imp 3711 80
= 349 272
imp 3713 80
all 3714
imp 3715 80
imp 3716 80
imp 270 3717
imp 3718 80
= 349 675
imp 3720 80
all 3721
imp 3722 80
imp 3723 80
imp 674 3724
imp 3725 80
imp 3719 3726
imp 589 3727
all 3728
all 3729
= 156 611
imp 3731 80
all 3732
imp 3733 80
+ 616 17
= 123 3735
imp 3736 80
all 3737
imp 3738 80
imp 3739 80
imp 3734 3740
imp 3741 80
imp 3742 80
imp 3730 3743
imp 3744 80
imp 3745 80
imp 3712 3746
imp 3747 80
imp 3748 80
all 3749
imp 3750 80
spec 983 17 1499
s 2287
= 329 3753
imp 3754 80
all 3755
imp 3756 80
* 1 3753
+ 3758 51
= 108 3759
imp 3760 80
all 3761
imp 3762 80
imp 3763 80
imp 3757 3764
imp 3765 80
* 155 123
s 3767
= 7 3768
imp 3769 80
all 3770
imp 3771 80
* 1 3768
+ 3773 5
= 212 3774
imp 3775 80
all 3776
imp 3777 80
imp 3778 80
imp 3772 3779
imp 3780 80
* 353 123
s 3782
= 491 3783
imp 3784 80
all 3785
imp 3786 80
* 1 3783
+ 3788 489
= 212 3789
imp 3790 80
all 3791
imp 3792 80
imp 3793 80
imp 3787 3794
imp 3795 80
imp 3781 3796
imp 487 3797
all 3798
all 3799
imp 3800 3682
imp 3801 80
imp 3802 80
imp 3766 3803
imp 3804 80
spec 3749 5 1499
mp 3766 1499 1499
= 373 1083
imp 3808 80
all 3809
imp 3810 80
* 233 212
s 3812
= 7 3813
imp 3814 80
all 3815
imp 3816 80
* 1 3813
+ 3818 5
= 349 3819
imp 3820 80
all 3821
imp 3822 80
imp 3823 80
imp 3817 3824
imp 3825 80
s 233
* 3827 212
s 3828
= 670 3829
imp 3830 80
all 3831
imp 3832 80
* 1 3829
+ 3834 668
= 349 3835
imp 3836 80
all 3837
imp 3838 80
imp 3839 80
imp 3833 3840
imp 3841 80
imp 3826 3842
imp 3811 3843
* 155 349
s 3845
= 7 3846
imp 3847 80
all 3848
imp 3849 80
* 1 3846
+ 3851 5
= 436 3852
imp 3853 80
all 3854
imp 3855 80
imp 3856 80
imp 3850 3857
imp 3858 80
* 353 349
s 3860
= 593 3861
imp 3862 80
all 3863
imp 3864 80
* 1 3861
+ 3866 591
= 436 3867
imp 3868 80
all 3869
imp 3870 80
imp 3871 80
imp 3865 3872
imp 3873 80
imp 3859 3874
imp 3476 3875
all 3876
spec 3877 5 1499
spec 3844 1 3878
= 1200 958
imp 3880 80
all 3881
imp 3882 80
= 1348 5
imp 3884 80
all 3885
imp 3886 80
imp 3887 2870
imp 2480 3888
= 211 17
imp 3890 80
all 3891
imp 3892 80
imp 104 2651
imp 3893 3894
all 3895
spec 121 6 1499
spec 3896 349 3897
spec 3889 431 3898
mp 487 3899 1499
spec 98 349 1499
mp 3883 3900 3901
mp 2132 3879 3902
mp 3781 3903 1499
intro 3904
intro 3905
gen 3906
gen 3907
mp 3800 1499 3908
mp 3681 3909 1499
intro 3910
mp 3802 3807 3911
intro 3912
mp 3805 3806 3913
intro 3914
mp 3751 3752 3915
intro 3916
mp 985 1499 3917
* 2136 17
s 3919
= 352 3920
imp 3921 80
all 3922
imp 3923 80
* 1 3920
+ 3925 350
= 108 3926
imp 3927 80
all 3928
imp 3929 80
imp 3930 80
imp 3924 3931
imp 3932 80
= 211 3920
imp 3934 80
all 3935
imp 3936 80
+ 3925 123
= 108 3938
imp 3939 80
all 3940
imp 3941 80
imp 3942 80
imp 3937 3943
imp 3944 80
* 3381 108
s 3946
= 1149 3947
imp 3948 80
all 3949
imp 3950 80
* 1 3947
+ 3952 212
= 123 3953
imp 3954 80
all 3955
imp 3956 80
imp 3957 80
imp 3951 3958
imp 3959 80
= 7 3947
imp 3961 80
all 3962
imp 3963 80
+ 3952 5
= 123 3965
imp 3966 80
all 3967
imp 3968 80
imp 3969 80
imp 3964 3970
imp 3971 80
imp 3972 3542
imp 3960 3973
* 3480 123
s 3975
= 156 3976
imp 3977 80
all 3978
imp 3979 80
* 1 3976
+ 3981 17
= 212 3982
imp 3983 80
all 3984
imp 3985 80
imp 3986 80
imp 3980 3987
imp 3988 80
= 7 3976
imp 3990 80
all 3991
imp 3992 80
+ 3981 5
= 212 3994
imp 3995 80
all 3996
imp 3997 80
imp 3998 80
imp 3993 3999
imp 4000 80
imp 4001 100
imp 3989 4002
all 4003
= 156 3813
imp 4005 80
all 4006
imp 4007 80
+ 3818 17
= 349 4009
imp 4010 80
all 4011
imp 4012 80
imp 4013 80
imp 4008 4014
imp 4015 80
imp 3826 100
imp 4016 4017
all 4018
all 4019
= 436 301
imp 4021 80
all 4022
imp 4023 80
imp 4024 80
imp 299 4025
imp 4026 80
= 436 313
imp 4028 80
all 4029
imp 4030 80
imp 4031 80
imp 312 4032
imp 4033 80
imp 4034 100
imp 4027 4035
all 4036
all 4037
all 4038
spec 326 17 1499
spec 4039 5 4040
spec 4020 210 4041
spec 4004 108 4042
spec 3974 2201 4043
mp 3945 4044 1499
= 1149 213
imp 4046 80
all 4047
imp 4048 80
= 2789 431
imp 4050 80
all 4051
imp 4052 80
* 431 108
s 4054
= 7 4055
imp 4056 80
all 4057
imp 4058 80
* 1 4055
+ 4060 5
= 123 4061
imp 4062 80
all 4063
imp 4064 80
imp 4065 80
imp 4059 4066
imp 4067 80
= 439 3947
imp 4069 80
all 4070
imp 4071 80
+ 3952 437
= 123 4073
imp 4074 80
all 4075
imp 4076 80
imp 4077 80
imp 4072 4078
imp 4079 80
imp 4068 4080
imp 4053 4081
imp 2132 3797
all 4083
spec 4084 123 1499
spec 4082 1 4085
spec 88 210 1499
mp 4049 4086 4087
mp 3681 4088 1499
mp 3933 4045 4089
mp 3660 3918 4090
intro 4091
mp 3663 3705 4092
intro 4093
mp 3704 1499 4094
intro 4095
gen 4096
mp 3683 3697 4097
intro 4098
dne 4099
intro 4100
mp 471 1499 1499
intro 4102
intro 4103
mp 473 1499 4104
intro 4105
dne 4106
mp 471 4101 4107
intro 4108
mp 455 1499 1499
intro 4110
intro 4111
mp 473 1499 4112
intro 4113
dne 4114
mp 455 4109 4115
intro 4116
mp 474 1499 1499
intro 4118
intro 4119
mp 476 1499 4120
intro 4121
dne 4122
mp 474 4117 4123
intro 4124
mp 344 1499 1499
intro 4126
intro 4127
mp 476 1499 4128
intro 4129
dne 4130
mp 344 4125 4131
intro 4132
mp 477 4133 1499
mp 3666 1499 4134
intro 4135
gen 4136
mp 479 1499 4137
intro 4138
dne 4139
mp 3659 1499 4140
intro 4141
gen 4142
mp 482 1499 4143
intro 4144
dne 4145
intro 4146
gen 4147
gen 4148
gen 4149
mp 546 3658 4150
intro 4151
imp 288 80
all 4153
* 295 1
+ 4155 5
= 4156 17
imp 4157 80
all 4158
imp 4159 80
imp 4160 80
imp 312 4161
imp 4162 80
imp 4163 80
all 4164
imp 4165 80
* 180 5
spec 418 4167 1499
spec 4166 17 4168
imp 320 80
all 4170
imp 4171 80
spec 4170 1 1499
= 4156 212
imp 4174 80
all 4175
imp 4176 80
imp 4177 80
imp 312 4178
imp 4179 80
imp 4180 320
* 155 212
s 4182
= 7 4183
imp 4184 80
all 4185
imp 4186 80
* 4183 1
+ 4188 5
= 4189 349
imp 4190 80
all 4191
imp 4192 80
imp 4193 80
imp 4187 4194
imp 4195 80
* 1 4183
+ 4197 5
= 349 4198
imp 4199 80
all 4200
imp 4201 80
imp 4202 80
imp 4187 4203
imp 4204 80
imp 4196 4205
all 4206
= 281 436
imp 4208 80
all 4209
imp 4210 80
imp 4211 80
imp 270 4212
imp 4213 80
= 436 272
imp 4215 80
all 4216
imp 4217 80
imp 4218 80
imp 270 4219
imp 4220 80
imp 4214 4221
all 4222
all 4223
spec 423 108 1499
spec 4224 17 4225
spec 4207 5 4226
spec 4181 1 4227
mp 288 4228 1499
mp 279 4173 4229
intro 4230
mp 4172 1499 4231
intro 4232
gen 4233
mp 4154 4169 4234
intro 4235
dne 4236
gen 4237
gen 4238
gen 4239
mp 430 4152 4240
intro 4241
mp 270 1499 1499
intro 4243
intro 4244
mp 287 1499 4245
intro 4246
dne 4247
mp 270 1499 4248
mp 285 1499 1499
intro 4250
intro 4251
mp 287 1499 4252
intro 4253
dne 4254
spec 303 1 1499
* 295 5
+ 4257 17
= 4258 42
= 4155 300
spec 63 266 1499
spec 4260 1 4261
refl 281
law 4263
subst 4259 280 271 4262 4264
= 1 4258
subst 4266 281 123 1499 4264
subst 2703 281 272 4265 4267
mp 273 4256 4268
intro 4269
mp 305 1499 4270
intro 4271
gen 4272
mp 284 4255 4273
intro 4274
dne 4275
mp 276 4249 4276
intro 4277
intro 4278
gen 4279
gen 4280
gen 4281
gen 4282
mp 424 4242 4283
intro 4284
= 251 155
imp 4286 80
all 4287
imp 4288 80
imp 4289 80
imp 250 4290
imp 4291 80
imp 4292 80
all 4293
imp 4294 80
imp 417 4295
all 4296
= 7 155
imp 4298 80
all 4299
imp 4300 80
+ 2731 5
= 4302 0
imp 4303 80
all 4304
imp 4305 80
imp 4306 80
imp 4301 4307
imp 4308 80
imp 4309 80
all 4310
imp 4311 80
ind 417
+ 55 0
= 4314 0
imp 4315 80
all 4316
imp 4317 80
imp 4318 80
imp 406 4319
imp 4320 80
spec 4310 0 1499
spec 406 1 1499
mp 406 1499 4323
* 180 0
+ 4325 0
= 4326 0
spec 4316 0 1499
* 6 0
+ 4329 0
= 4330 1
mul0 180
law 4332
add0 4325
law 4334
subst 4331 4325 0 4333 4335
mp 4327 4328 4336
intro 4337
mp 4318 4324 4338
intro 4339
mp 4321 4322 4340
intro 4341
mp 4312 4313 4342
= 7 210
imp 4344 80
all 4345
imp 4346 80
+ 221 5
= 4348 233
imp 4349 80
all 4350
imp 4351 80
imp 4352 80
imp 4347 4353
imp 4354 80
imp 4355 80
all 4356
imp 4357 80
mp 411 1499 1499
intro 4359
intro 4360
mp 413 1499 4361
intro 4362
dne 4363
= 7 213
imp 4365 80
all 4366
imp 4367 80
* 213 1
+ 4369 5
= 4370 210
imp 4371 80
all 4372
imp 4373 80
imp 4374 80
imp 4368 4375
imp 4376 80
imp 4377 80
all 4378
imp 4379 80
= 6 233
imp 4381 80
+ 353 1
= 4383 210
imp 4384 80
all 4385
imp 4386 80
+ 221 155
= 4388 233
imp 4389 80
all 4390
imp 4391 80
imp 4392 80
imp 4387 4393
imp 4394 80
spec 4378 6 1499
= 156 210
imp 4397 80
all 4398
imp 4399 80
= 155 1
imp 4401 80
+ 3827 1
= 4403 5
imp 4404 80
all 4405
imp 4406 80
imp 4402 4407
imp 2870 4408
spec 197 6 1499
spec 4409 233 4410
mp 4400 4411 1499
mp 4382 4412 1499
mp 4387 1499 4413
+ 238 6
= 4415 155
spec 4390 1 1499
+ 218 155
= 4418 1
s 251
+ 218 17
s 4421
= 4422 180
refl 4420
law 4424
subst 4423 251 17 1499 4425
addS 238 5
law 4427
subst 4419 4420 155 4426 4428
mp 4416 4417 4429
intro 4430
mp 4392 4414 4431
intro 4432
mp 4395 4396 4433
intro 4434
mp 4380 1499 4435
intro 4436
+ 221 0
= 4438 233
imp 4439 80
all 4440
imp 4441 80
imp 4442 80
imp 2647 4443
imp 4444 80
spec 4378 0 1499
spec 406 108 1499
mp 2647 1499 4447
* 233 180
+ 4449 0
= 4450 155
spec 4440 180 1499
* 210 6
+ 4453 0
= 4454 1
+ 238 233
+ 218 210
= 4457 1
+ 61 1
+ 61 155
= 4459 4460
= 1 210
= 1 155
refl 6
law 4464
subst 4463 6 233 1499 4465
refl 233
law 4467
subst 4462 233 6 4466 4468
+ 55 6
refl 4470
law 4471
subst 4461 6 233 4469 4472
subst 4458 4415 155 4429 4473
mulS 233 1
law 4475
add0 4449
law 4477
subst 4455 4449 4456 4476 4478
subst 4455 4456 155 4474 4479
mp 4451 4452 4480
intro 4481
mp 4442 4448 4482
intro 4483
mp 4445 4446 4484
intro 4485
mp 4380 1499 4486
intro 4487
mp 4382 4437 4488
intro 4489
dne 4490
mp 4380 1499 4491
intro 4492
gen 4493
mp 410 4364 4494
intro 4495
dne 4496
intro 4497
mp 250 1499 1499
intro 4499
intro 4500
mp 413 1499 4501
intro 4502
dne 4503
mp 250 4498 4504
mp 4358 1499 4505
intro 4506
gen 4507
mp 416 1499 4508
intro 4509
dne 4510
intro 4511
gen 4512
mp 4297 4343 4513
gen 4514
mp 419 4285 4515
intro 4516
gen 2335
mp 407 4517 4518
intro 4519
= 5 51
= 17 51
= 211 3753
imp 4523 80
all 4524
imp 4525 80
+ 3758 123
= 108 4527
imp 4528 80
all 4529
imp 4530 80
imp 4531 80
imp 4526 4532
imp 4533 80
= 7 3753
imp 4535 80
all 4536
imp 4537 80
+ 3758 5
= 108 4539
imp 4540 80
all 4541
imp 4542 80
imp 4543 80
imp 4538 4544
imp 4545 80
imp 4546 2470
imp 4534 4547
* 51 108
s 4549
= 156 4550
imp 4551 80
all 4552
imp 4553 80
* 1 4550
+ 4555 17
= 123 4556
imp 4557 80
all 4558
imp 4559 80
imp 4560 80
imp 4554 4561
imp 4562 80
= 7 4550
imp 4564 80
all 4565
imp 4566 80
+ 4555 5
= 123 4568
imp 4569 80
all 4570
imp 4571 80
imp 4572 80
imp 4567 4573
imp 4574 80
imp 4575 100
imp 4563 4576
all 4577
= 349 301
imp 4579 80
all 4580
imp 4581 80
imp 4582 80
imp 299 4583
imp 4584 80
= 349 313
imp 4586 80
all 4587
imp 4588 80
imp 4589 80
imp 312 4590
imp 4591 80
imp 4592 100
imp 4585 4593
all 4594
all 4595
all 4596
spec 326 5 1499
spec 4597 1 4598
spec 324 0 4599
spec 4578 17 4600
spec 4548 51 4601
mp 385 4602 1499
mp 344 4603 1499
intro 4604
mp 385 1499 1499
intro 4606
intro 4607
mp 387 1499 4608
intro 4609
dne 4610
mp 385 4605 4611
intro 4612
mp 372 1499 1499
intro 4614
intro 4615
mp 387 1499 4616
intro 4617
dne 4618
mp 372 4613 4619
intro 4620
mp 388 1499 1499
intro 4622
intro 4623
mp 390 1499 4624
intro 4625
dne 4626
mp 388 4621 4627
intro 4628
mp 390 1499 4128
intro 4630
dne 4631
mp 344 4629 4632
intro 4633
mp 391 4634 1499
mp 4522 1499 4635
intro 4636
gen 4637
mp 393 1499 4638
intro 4639
dne 4640
mp 4521 1499 4641
intro 4642
gen 4643
mp 396 1499 4644
intro 4645
dne 4646
intro 4647
gen 4648
gen 4649
mp 401 4520 4650
intro 4651
+ 4155 17
= 4653 212
imp 4654 80
all 4655
imp 4656 80
imp 4657 80
imp 299 4658
imp 4659 80
* 210 212
s 4661
= 373 4662
imp 4663 80
all 4664
imp 4665 80
* 4662 1
+ 4667 108
= 4668 349
imp 4669 80
all 4670
imp 4671 80
imp 4672 80
imp 4666 4673
imp 4674 80
= 7 4662
imp 4676 80
all 4677
imp 4678 80
+ 4667 5
= 4680 349
imp 4681 80
all 4682
imp 4683 80
imp 4684 80
imp 4679 4685
imp 4686 80
imp 4687 848
imp 4675 4688
* 213 349
s 4690
= 156 4691
imp 4692 80
all 4693
imp 4694 80
* 4691 1
+ 4696 17
= 4697 436
imp 4698 80
all 4699
imp 4700 80
imp 4701 80
imp 4695 4702
imp 4703 80
= 7 4691
imp 4705 80
all 4706
imp 4707 80
+ 4696 5
= 4709 436
imp 4710 80
all 4711
imp 4712 80
imp 4713 80
imp 4708 4714
imp 4715 80
imp 4716 100
imp 4704 4717
all 4718
= 239 488
imp 4720 80
all 4721
imp 4722 80
imp 4723 80
imp 237 4724
imp 4725 80
= 251 488
imp 4727 80
all 4728
imp 4729 80
imp 4730 80
imp 250 4731
imp 4732 80
imp 4733 100
imp 4726 4734
all 4735
all 4736
spec 263 123 1499
spec 4737 265 4738
spec 4719 5 4739
spec 4689 1 4740
* 1 4662
+ 4742 5
= 349 4743
imp 4744 80
all 4745
imp 4746 80
imp 4747 80
imp 4679 4748
imp 4749 80
imp 4750 4687
* 3846 1
+ 4752 5
= 4753 436
imp 4754 80
all 4755
imp 4756 80
imp 4757 80
imp 3850 4758
imp 4759 80
imp 3859 4760
all 4761
= 488 272
imp 4763 80
all 4764
imp 4765 80
imp 4766 80
imp 270 4767
imp 4768 80
= 281 488
imp 4770 80
all 4771
imp 4772 80
imp 4773 80
imp 270 4774
imp 4775 80
imp 4769 4776
all 4777
all 4778
spec 292 123 1499
spec 4779 108 4780
spec 4762 17 4781
spec 4751 5 4782
mp 308 4783 1499
mp 4660 4741 4784
spec 4751 1 4782
mp 320 4786 1499
mp 4180 4785 4787
intro 4788
intro 4789
gen 4790
gen 4791
gen 4792
gen 4793
gen 4794
mp 327 4652 4795
intro 4796
mp 278 1499 4245
intro 4798
dne 4799
mp 270 1499 4800
mp 276 1499 1499
intro 4802
intro 4803
mp 278 1499 4804
intro 4805
dne 4806
spec 4655 1 1499
= 4258 1
subst 1044 123 272 1499 2838
subst 4809 272 123 4810 4265
mp 282 4808 4811
intro 4812
mp 4657 1499 4813
intro 4814
gen 4815
mp 275 4807 4816
intro 4817
dne 4818
mp 285 4801 4819
intro 4820
intro 4821
gen 4822
gen 4823
gen 4824
gen 4825
mp 293 4797 4826
intro 4827
imp 223 80
all 4829
= 219 4421
+ 1 108
= 2824 4832
imp 4833 2444
spec 2830 17 2831
spec 4834 218 4835
+ 3667 123
= 4837 1
= 349 1
+ 4369 108
+ 3667 108
= 4840 4841
= 8 108
imp 4843 80
all 4844
imp 4845 80
imp 4846 848
imp 117 4847
spec 201 5 1499
spec 4848 1 4849
= 373 213
imp 4851 80
all 4852
imp 4853 80
= 211 431
imp 4855 80
all 4856
imp 4857 80
+ 508 108
= 4859 349
+ 4369 123
= 4861 349
imp 4862 191
imp 4860 4863
imp 4858 4864
= 1149 958
imp 4866 80
all 4867
imp 4868 80
+ 610 123
= 4870 436
* 431 1
+ 4872 212
= 4873 436
imp 4874 191
imp 4871 4875
imp 4869 4876
all 4877
= 2789 1083
imp 4879 80
all 4880
imp 4881 80
+ 959 212
= 4883 488
* 958 1
+ 4885 17
= 4886 488
imp 4887 191
imp 4884 4888
imp 4882 4889
all 4890
all 4891
= 211 1232
imp 4893 80
all 4894
imp 4895 80
+ 1084 108
= 4897 667
* 1083 1
+ 4899 17
= 4900 667
imp 4901 191
imp 4898 4902
imp 4896 4903
all 4904
all 4905
all 4906
all 2757
spec 231 212 1499
spec 4908 123 4909
spec 4907 17 4910
spec 4892 108 4911
spec 4878 1 4912
spec 4865 5 4913
mp 4854 4914 1499
mp 223 4915 1499
mp 220 4916 1499
mp 104 4850 4917
= 1149 431
imp 4919 80
all 4920
imp 4921 80
= 4837 349
= 4840 349
imp 4924 4846
imp 4923 4925
imp 4922 4926
= 2789 958
imp 4928 80
all 4929
imp 4930 80
+ 610 212
= 4932 436
+ 4872 123
= 4934 436
imp 4935 191
imp 4933 4936
imp 4931 4937
all 4938
= 2802 1083
imp 4940 80
all 4941
imp 4942 80
+ 959 349
= 4944 488
imp 4945 4888
imp 4943 4946
all 4947
all 4948
spec 4907 108 4910
spec 4949 17 4950
spec 4939 5 4951
spec 4927 1 4952
mp 217 4953 1499
mp 220 4954 1499
mp 223 4955 1499
mp 191 4918 4956
subst 1509 5 1 4957 1598
subst 1980 1 5 4958 2046
refl 4421
law 4960
subst 4842 5 1 4959 4961
= 1 4859
refl 222
law 4964
subst 4963 222 212 1499 4965
subst 4839 222 4421 4962 4966
subst 4838 212 4421 4967 1499
mp 4831 4836 4968
mp 2421 1499 4969
intro 4970
gen 4971
mp 4830 1499 4972
intro 4973
dne 4974
mp 37 1499 4975
intro 4976
gen 4977
mp 242 1499 4978
intro 4979
dne 4980
intro 4981
mp 255 1499 1499
intro 4983
intro 4984
mp 257 1499 4985
intro 4986
dne 4987
mp 255 4982 4988
intro 4989
mp 257 1499 4501
intro 4991
dne 4992
mp 250 4990 4993
intro 4994
mp 258 4995 1499
intro 4996
mp 243 1499 1499
intro 4998
intro 4999
mp 245 1499 5000
intro 5001
dne 5002
mp 243 4997 5003
intro 5004
mp 237 1499 1499
intro 5006
intro 5007
mp 245 1499 5008
intro 5009
dne 5010
mp 237 5005 5011
intro 5012
mp 246 5013 1499
intro 5014
intro 5015
gen 5016
gen 5017
gen 5018
gen 5019
mp 264 4828 5020
intro 5021
s 4837
+ 5023 1
= 5024 4837
imp 5025 80
all 5026
imp 5027 80
spec 168 219 1499
+ 4859 1
= 5030 4837
imp 5031 80
all 5032
imp 5033 80
= 5024 4859
imp 5035 80
all 5036
imp 5037 80
+ 4054 212
s 5039
+ 5040 1
* 431 17
+ 5042 123
= 5041 5043
imp 5044 80
all 5045
imp 5046 80
+ 5043 1
= 5048 5
imp 5049 80
all 5050
imp 5051 80
= 5041 5
imp 5053 80
all 5054
imp 5055 80
imp 5052 5056
imp 5047 5057
* 958 123
+ 5059 349
s 5060
+ 5061 1
= 5062 17
imp 5063 80
all 5064
imp 5065 80
= 5062 5
imp 5067 80
all 5068
imp 5069 80
imp 104 5070
imp 5066 5071
all 5072
s 219
spec 121 5074 1499
spec 5073 222 5075
spec 5058 219 5076
+ 3667 213
+ 5078 1
= 5079 4859
imp 5080 80
all 5081
imp 5082 80
= 5024 5078
imp 5084 80
all 5085
imp 5086 80
+ 4054 431
= 5041 5088
imp 5089 80
all 5090
imp 5091 80
+ 5088 1
= 5093 5
imp 5094 80
all 5095
imp 5096 80
imp 5097 5056
imp 5092 5098
spec 5073 4457 5075
spec 5099 222 5100
+ 3667 210
+ 5102 1
= 5103 5078
imp 5104 80
all 5105
imp 5106 80
= 5024 5102
imp 5108 80
all 5109
imp 5110 80
+ 4054 213
= 5041 5112
imp 5113 80
all 5114
imp 5115 80
+ 5112 1
= 5117 5
imp 5118 80
all 5119
imp 5120 80
imp 5121 5056
imp 5116 5122
+ 218 233
spec 5073 5124 5075
spec 5123 4457 5125
= 5074 5124
= 5023 1
imp 5128 5056
spec 106 5074 1499
spec 5129 5124 5130
= 1 5102
addS 218 108
law 5133
refl 5124
law 5135
subst 5132 5124 5074 5134 5136
mp 5127 5131 5137
mp 5111 5126 5138
+ 3667 1
= 5140 3667
imp 5141 80
all 5142
imp 5143 80
+ 4054 1
= 5145 4054
imp 5146 80
all 5147
imp 5148 80
+ 4054 5
= 5117 5150
imp 5151 80
all 5152
imp 5153 80
imp 2898 5154
imp 5149 5155
+ 5059 1
= 5157 5059
imp 5158 80
all 5159
imp 5160 80
+ 5059 17
+ 5162 1
+ 5059 5
= 5163 5164
imp 5165 80
all 5166
imp 5167 80
imp 104 5168
imp 5161 5169
all 5170
* 1083 212
+ 5172 1
= 5173 108
imp 5174 80
all 5175
imp 5176 80
+ 5172 17
+ 5178 1
= 5179 131
imp 5180 80
all 5181
imp 5182 80
imp 104 5183
imp 5177 5184
all 5185
all 5186
spec 140 218 1499
spec 5187 218 5188
spec 5171 233 5189
spec 5156 210 5190
spec 88 218 1499
mp 5144 5191 5192
mp 217 5193 1499
mp 5107 5139 5194
mp 5087 5101 5195
+ 508 1
= 5197 4859
imp 5198 80
all 5199
imp 5200 80
= 5079 508
imp 5202 80
all 5203
imp 5204 80
= 5093 5042
imp 5206 80
all 5207
imp 5208 80
+ 5042 1
= 5210 5
imp 5211 80
all 5212
imp 5213 80
imp 5214 5097
imp 5209 5215
+ 5059 958
+ 5217 1
= 5218 17
imp 5219 80
all 5220
imp 5221 80
= 5218 5
imp 5223 80
all 5224
imp 5225 80
imp 104 5226
imp 5222 5227
all 5228
spec 121 4457 1499
spec 5229 221 5230
spec 5216 222 5231
* 213 155
+ 5233 1
= 5234 508
imp 5235 80
all 5236
imp 5237 80
= 5079 5233
imp 5239 80
all 5240
imp 5241 80
* 431 233
= 5093 5243
imp 5244 80
all 5245
imp 5246 80
+ 5243 1
= 5248 5
imp 5249 80
all 5250
imp 5251 80
imp 5252 5097
imp 5247 5253
spec 5229 4453 5230
spec 5254 221 5255
= 4457 4453
= 5078 1
imp 5258 5097
spec 106 4457 1499
spec 5259 4453 5260
= 1 5233
mulS 210 5
law 5263
refl 4453
law 5265
subst 5262 4453 4457 5264 5266
mp 5257 5261 5267
mp 5242 5256 5268
= 5248 610
imp 5270 80
all 5271
imp 5272 80
imp 2870 5273
imp 4053 5274
= 2802 958
imp 5276 80
all 5277
imp 5278 80
* 958 17
+ 5280 1
= 5281 959
imp 5282 80
all 5283
imp 5284 80
imp 104 5285
imp 5279 5286
all 5287
+ 1083 1
= 5289 108
imp 5290 80
all 5291
imp 5292 80
* 1083 17
+ 5294 1
= 5295 144
imp 5296 80
all 5297
imp 5298 80
imp 104 5299
imp 5293 5300
all 5301
all 5302
spec 153 210 1499
spec 5303 210 5304
spec 5288 6 5305
spec 5275 1 5306
mp 4049 5307 4087
mp 173 5308 1499
mp 5238 5269 5309
mp 5205 5232 5310
= 222 222
spec 5199 17 1499
mp 5312 5313 4965
intro 5314
mp 5201 5311 5315
mp 5083 5196 5316
mp 5038 5077 5317
= 222 219
= 4859 1
imp 5320 5052
spec 106 222 1499
spec 5321 219 5322
= 1 4837
refl 219
law 5325
subst 5324 219 212 1499 5326
subst 5320 212 219 5327 1499
mp 5319 5323 5328
mp 5034 5318 5329
mp 5028 5029 5330
intro 5331
imp 191 80
spec 208 1 1499
spec 207 5 5334
mp 5333 5335 1499
mp 173 5332 5336
intro 5337
dne 5338
intro 5339
intro 5340
intro 5341
gen 5342
gen 5343
gen 5344
gen 5345
gen 5346
gen 5347
mp 232 5022 5348
intro 5349
imp 1980 80
spec 197 1 1499
spec 196 5 5352
imp 117 80
imp 5354 4846
spec 193 5 1499
spec 5355 1 5356
mp 187 5357 1499
mp 191 5353 5358
imp 848 117
spec 106 5 1499
spec 5360 1 5361
subst 1980 1 5 1499 2046
mp 100 5362 5363
mp 104 1499 5364
intro 5365
mp 5351 5359 5366
intro 5367
gen 5368
gen 5369
mp 209 5350 5370
intro 5371
= 156 17
imp 5373 80
all 5374
imp 5375 80
spec 168 5 1499
= 373 17
imp 5378 80
all 5379
imp 5380 80
imp 104 2870
imp 5381 5382
spec 3896 1 3897
spec 5383 5 5384
imp 849 2870
imp 117 5386
spec 197 5 1499
spec 5387 1 5388
mp 104 5389 1499
mp 174 5390 1499
mp 173 5385 5391
mp 191 5392 1499
mp 5376 5377 5393
intro 5394
dne 5395
intro 5396
intro 5397
gen 5398
gen 5399
mp 202 5372 5400
intro 5401
mp 179 2922 1499
= 211 108
imp 5404 80
all 5405
imp 5406 80
spec 5405 1 1499
+ 210 5
= 5409 1
= 1 129
refl 131
law 5412
subst 5411 131 17 1499 5413
subst 715 17 131 5414 2346
= 5409 124
subst 1509 5 180 1499 1598
+ 51 4832
+ 108 180
+ 123 6
= 1 5420
= 5420 1
+ 108 402
+ 51 5
+ 123 5424
= 5425 1
+ 51 109
+ 123 5
+ 51 5428
= 5429 402
= 124 2824
spec 15 108 1499
spec 5431 1 5432
refl 5427
law 5434
subst 5430 109 4832 5433 5435
+ 123 402
+ 51 124
= 5437 5438
+ 212 8
+ 5 577
= 5440 5441
all 5442
spec 34 108 1499
spec 5443 51 5444
spec 5439 1 5445
subst 5426 5427 5418 5436 5446
= 5420 124
= 6 1
+ 1 51
spec 15 1 1499
spec 14 51 5451
+ 5 51
= 1 5453
= 5453 1
s 1950
+ 5 0
s 5457
= 5458 180
add0 1
law 5460
refl 5456
law 5462
subst 5459 1950 1 5461 5463
addS 1 0
law 5465
subst 5455 5456 180 5464 5466
refl 5450
law 5468
subst 5454 5450 180 5467 5469
subst 5449 5450 402 5452 5470
refl 5419
law 5472
subst 5448 180 402 5471 5473
subst 5422 5423 5418 5447 5474
subst 5421 5419 5418 5475 5473
+ 51 108
+ 5477 1
+ 51 123
+ 5479 5
= 5480 1
+ 5479 1
= 5482 5438
+ 5424 1
+ 51 8
= 5484 5485
all 5486
spec 23 51 1499
spec 5487 108 5488
spec 5483 1 5489
subst 5481 5427 5418 5436 5490
= 5409 13
= 210 1
+ 108 51
spec 5431 51 5432
+ 123 51
= 1 5496
= 5496 1
+ 108 0
s 5499
+ 123 0
s 5501
= 5502 180
add0 108
law 5504
refl 5500
law 5506
subst 5503 5499 108 5505 5507
addS 108 0
law 5509
subst 5498 5500 233 5508 5510
refl 5494
law 5512
subst 5497 5494 233 5511 5513
subst 5493 5494 5477 5495 5514
refl 373
law 5516
subst 5492 233 5477 5515 5517
subst 5410 5478 5418 5491 5518
subst 5410 5418 5419 5476 5519
subst 5416 180 5 5417 5520
subst 5410 131 17 5415 5521
mp 5378 5408 5522
intro 5523
mp 5407 1499 5524
intro 5525
gen 5526
mp 183 5403 5527
intro 5528
dne 5529
mp 5381 1499 5530
intro 5531
= 108 109
= 1 5499
+ 17 0
add0 17
law 5536
refl 5535
law 5538
subst 5534 5535 17 5537 5539
subst 5533 0 1 2925 5540
subst 2470 25 5 1499 5541
mp 37 1499 5542
intro 5543
dne 5544
mp 5381 1499 5545
intro 5546
mp 179 5532 5547
intro 5548
dne 5549
mp 5381 1499 5550
intro 5551
gen 5552
mp 103 1499 5553
intro 5554
dne 5555
intro 5556
intro 5557
gen 5558
gen 5559
mp 198 5402 5560
intro 5561
imp 173 80
= 8 155
imp 5564 80
all 5565
imp 5566 80
imp 5563 5567
all 5568
imp 193 5569
all 5570
imp 93 80
= 8 0
imp 5573 80
all 5574
imp 5575 80
imp 5572 5576
all 5577
ind 193
mp 93 1499 2334
intro 5580
dne 5581
intro 5582
gen 5583
mp 5578 5579 5584
= 25 233
imp 5586 80
all 5587
imp 5588 80
= 8 210
imp 5590 80
all 5591
imp 5592 80
spec 162 1 1499
spec 161 17 5594
= 124 5
imp 5596 80
all 5597
imp 5598 80
imp 5599 80
imp 5600 2720
spec 5601 1 1499
imp 5599 2674
spec 162 17 1499
spec 5603 1 5604
mp 117 5605 1499
subst 2651 180 5 5417 5606
mp 5381 1499 5607
intro 5608
mp 5354 5602 5609
mp 4846 5595 5610
subst 5593 180 5 5417 5611
mp 5589 1499 5612
intro 5613
gen 5614
mp 183 5403 5615
intro 5616
dne 5617
mp 5567 1499 5618
intro 5619
= 8 233
imp 5621 80
all 5622
imp 5623 80
spec 93 6 1499
subst 5624 0 1 2925 5625
mp 5567 1499 5626
intro 5627
mp 179 5620 5628
intro 5629
dne 5630
intro 5631
gen 5632
intro 5633
gen 5634
mp 5571 5585 5635
mp 194 5562 5636
intro 5637
= 180 0
imp 5639 80
= 6 180
imp 5641 80
all 5642
imp 5643 80
imp 5640 5644
imp 185 5645
all 5646
= 0 0
imp 5648 80
= 0 180
imp 5650 80
all 5651
imp 5652 80
imp 5649 5653
ind 185
mp 5648 1499 2385
intro 5656
dne 5657
intro 5658
mp 5654 5655 5659
= 180 180
spec 5642 1 1499
refl 180
law 5663
mp 5661 5662 5664
intro 5665
intro 5666
intro 5667
gen 5668
mp 5647 5660 5669
mp 186 5638 5670
intro 5671
mp 173 5385 1499
spec 106 1 1499
spec 105 5 5674
subst 1509 5 1 1499 1598
mp 1980 5675 5676
mp 191 5673 5677
mp 5376 5377 5678
intro 5679
intro 5680
gen 5681
gen 5682
mp 177 5672 5683
intro 5684
nz 1
law 5686
+ 5 180
= 5688 5457
+ 1 6
= 5690 1950
= 6 0
imp 5691 5692
+ 1 155
= 5694 13
= 155 5
imp 5695 5696
all 5697
spec 46 180 1499
spec 5698 0 5699
spec 5693 5 5700
+ 17 6
= 5702 1
+ 155 5
= 5704 1
= 1 5535
add0 5
law 5707
refl 5457
law 5709
subst 5706 5457 5 5708 5710
subst 5705 5 5457 5711 1499
+ 51 13
= 1 5704
+ 51 17
+ 5715 5
= 5716 1
+ 51 18
= 5718 402
= 25 42
spec 15 5 1499
spec 5720 1 5721
refl 5485
law 5723
subst 5719 8 13 5722 5724
+ 5715 1
+ 51 25
= 5726 5727
spec 5487 5 5488
spec 5728 1 5729
subst 5717 5485 5713 5725 5730
= 5704 13
spec 5720 51 5721
+ 17 51
= 1 5734
= 5734 1
s 5535
= 5737 180
refl 5458
law 5739
subst 5738 5457 5 5708 5740
addS 5 0
law 5742
subst 5736 5458 6 5741 5743
refl 5453
law 5745
subst 5735 5453 6 5744 5746
subst 4401 5453 5424 5733 5747
refl 7
law 5749
subst 5732 6 5424 5748 5750
subst 5705 5484 5713 5731 5751
subst 5714 7 5713 5752 5750
+ 5 402
+ 17 5424
= 5755 1
+ 17 402
= 5757 5727
+ 108 8
+ 5 109
= 5759 5760
all 5761
spec 34 5 1499
spec 5762 51 5763
spec 5758 1 5764
subst 5756 5485 5713 5725 5765
= 5702 25
refl 5688
law 5768
subst 5767 180 402 5471 5769
subst 5703 5754 5713 5766 5770
subst 5703 5713 7 5753 5771
subst 5703 7 5457 5712 5772
mp 5689 5701 5773
mp 5639 5687 5774
mp 80 1499 5775
intro 5776
gen 5777
mp 166 1499 5778
intro 5779
dne 5780
intro 5781
gen 5782
mp 169 5685 5783
intro 5784
spec 2709 1 1499
+ 233 5
= 5787 180
= 1 131
refl 25
law 5790
subst 5789 25 5 1499 5791
subst 1509 5 25 5792 1598
= 5787 1
+ 51 42
s 25
s 131
= 1 5797
= 5797 1
+ 42 51
+ 5 108
+ 5801 51
= 5802 1
+ 1 5715
= 5754 5485
spec 34 1 1499
spec 33 51 5806
spec 5805 17 5807
+ 1 5734
+ 5 5494
= 5810 8
= 109 4832
spec 15 17 1499
spec 5812 51 5813
refl 5809
law 5815
subst 5811 5734 5715 5814 5816
+ 5801 1
= 5818 5760
spec 23 1 1499
spec 22 17 5820
spec 5819 51 5821
subst 5803 5809 5804 5817 5822
subst 5803 5804 5795 5808 5823
s 42
= 1 5802
+ 42 0
s 5827
+ 5801 0
s 5829
= 5830 180
add0 42
law 5832
refl 5828
law 5834
subst 5831 5827 42 5833 5835
addS 42 0
law 5837
subst 5803 5828 5825 5836 5838
refl 5800
law 5840
subst 5826 5800 5825 5839 5841
= 5797 180
spec 5812 1 5813
refl 5796
law 5845
subst 5843 25 42 5844 5846
subst 5799 5825 5800 5842 5847
subst 5799 5800 5795 5824 5848
subst 5798 5796 5795 5849 5846
+ 5477 5
= 5851 1
+ 51 131
= 5853 402
refl 5727
law 5855
subst 5854 25 42 5844 5856
= 5478 5427
spec 5487 17 5488
spec 5858 1 5859
subst 5852 5727 5795 5857 5860
= 5787 13
= 233 1
= 1 5494
= 5494 1
= 5500 180
refl 5737
law 5867
subst 5866 5535 17 5537 5868
addS 17 0
law 5870
subst 5865 5737 155 5869 5871
refl 5734
law 5873
subst 5864 5734 155 5872 5874
subst 5863 5734 5715 5814 5875
refl 156
law 5877
subst 5862 155 5715 5876 5878
subst 5794 5726 5795 5861 5879
subst 5794 5795 5796 5850 5880
subst 5788 25 5 5793 5881
mp 157 5786 5882
intro 5883
mp 2711 1499 5884
intro 5885
gen 5886
mp 103 1499 5887
intro 5888
dne 5889
intro 5890
gen 5891
gen 5892
mp 163 5785 5893
intro 5894
= 2439 142
imp 5896 80
all 5897
imp 5898 80
* 349 123
+ 5900 1
= 5901 2438
imp 5902 80
all 5903
imp 5904 80
* 5 108
+ 5906 755
+ 2438 5907
= 5908 142
spec 5903 5907 1499
* 17 123
+ 5911 61
+ 5900 5912
= 5913 535
+ 212 5
+ 349 17
= 1 5916
refl 5915
law 5918
subst 5917 5915 123 1499 5919
subst 1044 123 5915 5920 2838
* 5916 5
+ 5911 5922
+ 5900 5923
* 5916 1
= 5924 5925
= 1 5428
refl 109
law 5928
subst 5927 109 17 1499 5929
subst 715 17 109 5930 2346
= 5924 1
* 108 212
+ 5906 5933
+ 2201 5934
+ 61 5935
* 5915 109
* 5916 5428
= 1 5938
= 5938 1
+ 5 212
* 5941 4832
+ 17 349
+ 5 123
* 5943 5944
= 5945 1
+ 61 5906
+ 2201 5933
+ 5947 5948
+ 3098 5911
* 123 349
+ 350 5951
+ 5950 5952
= 5953 1
+ 5906 5948
+ 61 5955
+ 5911 5952
+ 3098 5957
+ 3098 1
= 5958 5959
+ 350 1
+ 5911 5961
+ 5911 1
+ 350 5963
= 5962 5964
+ 5933 8
+ 5933 1
+ 5 5967
= 5966 5968
all 5969
spec 34 5906 1499
spec 5970 2201 5971
spec 5965 5933 5972
refl 5956
law 5974
subst 5960 5955 5935 5973 5975
+ 5950 1
+ 3098 5963
= 5977 5978
* 17 108
+ 5980 5
+ 5981 1
+ 5980 8
= 5982 5983
all 5984
spec 23 61 1499
spec 5985 5906 5986
spec 5979 5948 5987
subst 5954 5956 5936 5976 5988
* 5 4832
* 212 4832
+ 5990 5991
* 17 5944
* 349 5944
+ 5993 5994
= 5995 1
+ 5947 5991
+ 5950 5994
= 5998 5977
= 5994 1
+ 650 2438
+ 2463 5900
= 6002 1
+ 2201 2438
+ 350 5900
= 6005 5961
= 1123 3429
spec 63 212 1499
spec 6007 108 6008
refl 6004
law 6010
subst 6006 2438 5933 6009 6011
+ 1 5900
= 6002 6013
spec 6007 1 6008
refl 6001
law 6016
subst 6014 650 2201 6015 6017
subst 6003 6004 5948 6012 6018
* 349 8
+ 2463 1123
= 6020 6021
* 436 8
+ 2491 1272
= 6023 6024
all 6025
spec 71 212 1499
spec 6026 1 6027
spec 6022 108 6028
subst 6000 6001 5948 6019 6029
refl 5997
law 6031
subst 5999 5991 5948 6030 6032
+ 1 5994
= 5995 6034
= 5993 1
+ 56 5906
+ 66 5911
+ 1 5911
= 6038 6039
= 67 637
spec 63 5 1499
spec 6041 1 6042
refl 6037
law 6044
subst 6040 56 61 6043 6045
* 108 8
+ 144 1710
= 6047 6048
all 6049
spec 71 5 1499
spec 6050 1 6051
spec 69 108 6052
subst 6036 6037 5947 6046 6053
refl 5992
law 6055
subst 6035 5990 5947 6054 6056
subst 5996 5997 5949 6033 6057
* 5943 1
+ 67 1123
= 6059 6060
* 131 1
+ 1710 56
= 6062 6063
all 6064
spec 77 5 1499
spec 6065 212 6066
spec 6061 4832 6067
subst 5946 5992 5949 6058 6068
subst 5946 5949 5936 5989 6069
* 5941 109
* 5943 5428
= 6072 6059
refl 6071
law 6074
subst 6073 109 4832 5433 6075
* 1 5428
= 5938 6077
+ 1 349
= 1051 6079
spec 15 212 1499
spec 6080 5 6081
refl 5937
law 6083
subst 6078 5915 5941 6082 6084
subst 5940 6071 5942 6076 6085
subst 5940 5942 5936 6070 6086
subst 5939 5937 5936 6087 6084
+ 2201 5906
+ 61 6089
+ 5933 6090
+ 350 5911
+ 3098 6092
+ 5951 6093
= 6094 1
+ 5933 6089
+ 61 6096
+ 5951 6092
+ 3098 6098
= 6099 5959
= 6098 1
+ 5933 5906
+ 2201 6102
+ 5951 5911
+ 350 6104
= 6105 5961
+ 5951 1
+ 1 5951
= 6107 6108
spec 15 5933 1499
spec 6109 5906 6110
refl 6103
law 6112
subst 6106 6102 5934 6111 6113
+ 5951 5961
+ 350 6107
= 6115 6116
* 212 436
+ 6118 8
+ 6118 1
+ 5 6120
= 6119 6121
all 6122
spec 34 5933 1499
spec 6123 2201 6124
spec 6117 5906 6125
subst 6101 6103 5935 6114 6126
refl 6097
law 6128
subst 6100 6096 5935 6127 6129
+ 5951 5959
+ 3098 6107
= 6131 6132
spec 6123 61 6124
spec 6133 6089 6134
subst 6095 6097 5936 6130 6135
* 5915 1
+ 5906 6137
+ 5933 6138
+ 5951 5923
= 6140 6107
= 5923 1
+ 61 2201
+ 5906 6143
+ 3098 350
+ 5911 6145
= 6146 1
+ 5906 2201
+ 61 6148
+ 5911 350
+ 3098 6150
= 6151 5959
= 5963 6039
spec 15 5906 1499
spec 6153 2201 6154
refl 6149
law 6156
subst 6152 6148 6089 6155 6157
+ 5911 5959
= 6159 5978
spec 5970 61 5971
spec 6160 2201 6161
subst 6147 6149 6090 6158 6162
= 5923 5963
= 5922 1
* 5941 1
* 5943 5
= 6167 1
+ 56 650
+ 66 2463
= 6170 1
+ 61 650
+ 3098 2463
= 6173 5959
refl 6172
law 6175
subst 6174 650 2201 6015 6176
+ 1 2463
= 6170 6178
refl 6169
law 6180
subst 6179 56 61 6043 6181
subst 6171 6172 6143 6177 6182
spec 6061 1 6067
subst 6168 6169 6143 6183 6184
= 5922 61
refl 6137
law 6187
subst 6186 5915 5941 6082 6188
subst 6165 6166 6143 6185 6189
refl 6138
law 6191
subst 6164 6137 6143 6190 6192
subst 6142 6144 6090 6163 6193
refl 6139
law 6195
subst 6141 6138 6090 6194 6196
+ 1 5923
= 5924 6198
+ 2438 6138
refl 6200
law 6201
subst 6199 2438 5933 6009 6202
subst 5932 6139 6091 6197 6203
subst 5932 6091 5936 6136 6204
subst 5932 5936 5937 6088 6205
subst 5926 109 17 5931 6206
subst 5914 5915 123 5921 6207
mp 5909 5910 6208
intro 6209
mp 5905 1499 6210
intro 6211
gen 6212
mp 112 1499 6213
intro 6214
dne 6215
mp 5899 1499 6216
intro 6217
gen 6218
mp 127 1499 6219
intro 6220
dne 6221
intro 6222
intro 6223
gen 6224
gen 6225
gen 6226
gen 6227
mp 154 5895 6228
intro 6229
+ 212 108
+ 6231 1
= 6232 129
imp 6233 80
all 6234
imp 6235 80
+ 349 123
+ 6237 1
= 6238 6231
imp 6239 80
all 6240
imp 6241 80
+ 6231 8
= 6243 129
spec 6240 8 1499
+ 6237 18
= 6246 4832
+ 5916 1
= 6246 6248
= 6246 1
+ 108 212
+ 5 6251
+ 1 6252
+ 5915 109
+ 5916 5428
= 1 6255
= 6255 1
+ 5941 4832
+ 5943 5944
= 6259 1
+ 1 6251
+ 5 6261
spec 5762 1 5763
spec 32 6251 6263
+ 212 4832
+ 5 6265
+ 349 5944
+ 17 6267
= 6268 25
= 6267 1
+ 1 6231
+ 5 6237
= 6272 8
spec 6080 108 6081
refl 6271
law 6275
subst 6273 6231 6251 6274 6276
+ 349 8
+ 5 1051
= 6278 6279
+ 436 8
+ 5 1200
= 6281 6282
all 6283
spec 34 212 1499
spec 6284 1 6285
spec 6280 108 6286
subst 6270 6271 6261 6277 6287
refl 6266
law 6289
subst 6269 6265 6261 6288 6290
+ 5943 1
+ 17 1051
= 6292 6293
+ 131 1
= 6295 5759
all 6296
spec 23 5 1499
spec 6297 212 6298
spec 6294 4832 6299
subst 6260 6266 6262 6291 6300
subst 6260 6262 6253 6264 6301
+ 5941 109
+ 5943 5428
= 6304 6292
refl 6303
law 6306
subst 6305 109 4832 5433 6307
+ 1 5428
= 6255 6309
refl 6254
law 6311
subst 6310 5915 5941 6082 6312
subst 6257 6303 6258 6308 6313
subst 6257 6258 6253 6302 6314
subst 6256 6254 6253 6315 6312
+ 6251 13
+ 123 349
+ 5 17
+ 6318 6319
= 6320 1
+ 1 5941
+ 108 6322
+ 5 5943
+ 123 6324
= 6325 1
+ 108 5941
+ 1 6327
+ 123 5943
+ 5 6329
= 6330 8
+ 123 25
+ 17 124
= 6332 6333
spec 5443 5 5444
spec 6334 212 6335
refl 6328
law 6337
subst 6331 6327 6252 6336 6338
+ 123 8
+ 5 124
= 6340 6341
spec 5443 1 5444
spec 6342 5941 6343
subst 6326 6328 6253 6339 6344
+ 212 13
+ 108 6346
+ 349 6319
+ 123 6348
= 6349 124
= 6348 1
+ 1 5915
+ 5 5916
= 6353 8
refl 6352
law 6355
subst 6354 5915 5941 6082 6356
spec 6280 5 6286
subst 6351 6352 6322 6357 6358
refl 6347
law 6360
subst 6350 6346 6322 6359 6361
+ 6318 1
+ 123 1051
= 6363 6364
+ 5915 1
= 6366 5440
all 6367
spec 23 108 1499
spec 6368 212 6369
spec 6365 13 6370
subst 6321 6347 6323 6362 6371
subst 6321 6323 6253 6345 6372
+ 6251 8
+ 6318 18
= 6375 6363
refl 6374
law 6377
subst 6376 8 13 5722 6378
+ 1 18
= 6246 6380
refl 6243
law 6382
subst 6381 6231 6251 6274 6383
subst 6250 6374 6317 6379 6384
subst 6250 6317 6253 6373 6385
subst 6250 6253 6254 6316 6386
subst 6249 109 17 5931 6387
subst 6247 5915 123 5921 6388
mp 6244 6245 6389
intro 6390
mp 6242 1499 6391
intro 6392
gen 6393
mp 112 1499 6394
intro 6395
dne 6396
mp 6236 1499 6397
intro 6398
gen 6399
mp 127 1499 6400
intro 6401
dne 6402
intro 6403
intro 6404
gen 6405
gen 6406
gen 6407
gen 6408
mp 141 6230 6409
intro 6410
= 124 17
imp 6412 80
all 6413
imp 6414 80
= 6340 17
spec 2692 8 1499
+ 212 18
= 6418 1
= 6418 13
+ 212 17
= 1 6421
refl 5428
law 6423
subst 6422 5428 108 1499 6424
refl 108
law 6426
subst 941 108 5428 6425 6427
+ 1 5944
+ 5428 1
+ 6421 5
= 1 6431
= 6431 1
+ 5944 1
+ 17 212
+ 6435 5
= 6436 1
+ 5 2824
spec 32 123 6263
+ 17 5915
= 6440 25
= 577 2827
spec 15 123 1499
spec 6442 1 6443
refl 6341
law 6445
subst 6441 124 2824 6444 6446
+ 6435 1
+ 17 577
= 6448 6449
spec 6297 123 6298
spec 6450 1 6451
subst 6437 6341 6438 6447 6452
subst 6437 6438 6429 6439 6453
= 6431 13
spec 6442 5 6443
refl 6430
law 6457
subst 6455 5428 5944 6456 6458
subst 6433 6434 6429 6454 6459
subst 6432 6430 6429 6460 6458
+ 123 13
+ 212 6319
= 6463 1
+ 5 6421
= 6465 8
refl 6309
law 6467
subst 6466 5428 5944 6456 6468
all 6280
spec 34 123 1499
spec 6470 1 6471
spec 5442 5 6472
subst 6464 6309 6429 6469 6473
= 6418 577
refl 6340
law 6476
subst 6475 8 13 5722 6477
subst 6419 6462 6429 6474 6478
subst 6419 6429 6430 6461 6479
subst 6420 5428 108 6428 6480
subst 6419 109 17 5931 6481
mp 6416 6417 6482
intro 6483
mp 2694 1499 6484
intro 6485
gen 6486
mp 112 1499 6487
intro 6488
dne 6489
mp 6415 1499 6490
intro 6491
gen 6492
mp 112 1499 6493
intro 6494
dne 6495
intro 6496
intro 6497
gen 6498
gen 6499
gen 6500
mp 122 6411 6501
intro 6502
= 5457 1
spec 102 0 1499
= 5535 1
subst 6506 5 1 1499 5708
mp 6504 6505 6507
intro 6508
intro 6509
gen 6510
gen 6511
mp 107 6503 6512
intro 6513
= 5450 180
spec 96 51 1499
= 1 6
subst 6517 180 402 5471 5664
subst 5455 402 180 6518 5452
mp 6515 6516 6519
intro 6520
gen 6521
mp 99 6514 6522
intro 6523
spec 91 1 1499
spec 3 1 1499
mp 3 6525 6526
intro 6527
gen 6528
mp 94 6524 6529
intro 6530
= 1950 1
spec 86 0 1499
mp 6532 6533 5461
intro 6534
gen 6535
mp 89 6531 6536
intro 6537
spec 81 1 1499
mp 53 6539 1605
intro 6540
gen 6541
mp 84 6538 6542
intro 6543
+ 108 17
* 6545 5
= 6546 1
* 1 18
* 5 6545
= 6549 1
+ 637 61
+ 5906 3098
= 6552 1
+ 67 61
+ 144 3098
= 6555 883
spec 63 1 1499
spec 62 5 6557
refl 6554
law 6559
subst 6556 61 56 6558 6560
+ 1 3098
= 6552 6562
spec 62 17 6557
refl 6551
law 6565
subst 6563 637 67 6564 6566
subst 6553 6554 74 6561 6567
* 5 109
+ 5906 56
= 6569 6570
spec 71 1 1499
spec 70 17 6572
spec 6571 5 6573
subst 6550 6551 74 6568 6574
* 6545 1
* 1 6545
= 6576 6577
spec 63 18 1499
spec 6578 1 6579
subst 6547 6548 74 6575 6580
gen 6581
gen 6582
gen 6583
mp 78 6544 6584
intro 6585
* 17 5688
* 17 180
+ 66 6588
= 6587 6589
imp 69 6590
all 6591
* 5 1950
* 5 0
+ 56 6594
= 6593 6595
ind 69
* 17 5457
= 6598 1
= 66 1
+ 56 0
+ 66 0
= 6602 905
* 17 0
= 1 6604
mul0 5
law 6606
refl 6594
law 6608
subst 6605 6594 0 6607 6609
refl 6601
law 6611
subst 6603 0 6594 6610 6612
= 1 6602
add0 56
law 6615
subst 6614 6601 56 6616 6612
subst 6600 6601 6595 6613 6617
= 6598 67
refl 6593
law 6620
subst 6619 1950 1 5461 6621
subst 6599 56 6595 6618 6622
mp 6596 6597 6623
* 108 5702
= 6625 1
* 17 9
s 18
* 108 6628
= 6629 1
+ 65 17
* 108 18
+ 6632 108
= 6633 1
+ 68 17
+ 869 144
+ 6636 108
= 6637 1
+ 67 17
+ 66 6639
+ 144 108
+ 869 6641
= 6642 870
* 108 6
= 1 6644
mulS 17 1
law 6646
refl 6588
law 6648
subst 6645 6588 6639 6647 6649
refl 6640
law 6651
subst 6643 6639 6588 6650 6652
+ 6636 1
+ 869 883
= 6654 6655
+ 2423 1
+ 831 8
= 6657 6658
all 6659
spec 23 66 1499
spec 6660 67 6661
spec 6656 17 6662
subst 6638 6640 6589 6653 6663
= 6633 4832
refl 6631
law 6666
subst 6665 65 68 1499 6667
subst 6634 6635 6589 6664 6668
mulS 17 8
law 6670
subst 6630 6631 6589 6669 6671
= 6625 1710
addS 5 1
law 6674
refl 6587
law 6676
subst 6673 5688 9 6675 6677
subst 6626 6627 6589 6672 6678
intro 6679
gen 6680
mp 6592 6624 6681
gen 6682
gen 6683
mp 72 6586 6684
intro 6685
* 5 180
= 6687 4167
imp 62 6688
all 6689
* 1 0
= 6691 48
ind 62
= 6594 1
* 0 5
= 1 6695
spec 49 1 1499
refl 48
law 6698
subst 6696 48 0 6697 6699
mul0 1
law 6701
subst 6694 0 48 6700 6702
mp 6692 6693 6703
* 17 6
= 6705 1
+ 56 5
+ 66 17
= 6708 1
+ 61 5
* 6 17
= 1 6711
spec 59 1 1499
spec 58 5 6713
refl 4167
law 6715
subst 6712 4167 6710 6714 6716
= 6708 42
refl 6707
law 6719
subst 6718 56 61 1499 6720
subst 6709 6710 4167 6717 6721
mulS 5 1
law 6723
subst 6706 6707 4167 6722 6724
intro 6725
gen 6726
mp 6690 6704 6727
gen 6728
mp 64 6686 6729
intro 6730
* 6 180
+ 6687 180
= 6732 6733
imp 58 6734
all 6735
+ 6691 0
= 4325 6737
ind 58
= 4329 1
+ 6594 0
= 1 6741
add0 6691
law 6743
refl 6737
law 6745
subst 6742 6737 6691 6744 6746
= 1 6594
refl 6691
law 6749
subst 6748 6691 0 6702 6750
subst 2318 6691 6737 6747 6751
subst 6740 0 6737 6752 4333
mp 6738 6739 6753
* 155 6
= 6755 1
+ 2728 155
= 6757 1
+ 57 6
+ 66 5
+ 6760 155
= 6761 1
+ 57 5
s 6763
+ 6760 17
s 6765
= 6766 1
+ 6707 1
s 6768
+ 6708 5
s 6770
= 6771 1
+ 6707 180
+ 6708 6
= 6774 5690
= 1 6705
refl 6687
law 6777
subst 6776 6687 6707 6724 6778
refl 6773
law 6780
subst 6775 6707 6687 6779 6781
= 1 6774
addS 6707 1
law 6784
subst 6783 6773 6769 6785 6781
subst 6772 6773 6733 6782 6786
= 6766 180
+ 6760 1
+ 905 5
= 6789 6790
+ 869 5
+ 6792 1
+ 870 5
= 6793 6794
all 6795
spec 29 56 1499
spec 6796 1 6797
spec 6791 5 6798
refl 6764
law 6800
subst 6788 6763 6768 6799 6801
subst 6767 6769 6733 6787 6802
addS 57 5
law 6804
subst 6762 6764 6733 6803 6805
= 6757 5694
subst 6807 55 57 1499 4472
subst 6758 6759 6733 6806 6808
mulS 6 1
law 6810
subst 6756 4470 6733 6809 6811
intro 6812
gen 6813
mp 6736 6754 6814
gen 6815
mp 60 6731 6816
intro 6817
* 51 180
= 6819 180
imp 53 6820
all 6821
* 51 0
= 6823 0
ind 53
mul0 51
law 6826
mp 6824 6825 6827
* 51 6
= 6829 1
+ 52 51
+ 330 51
= 6832 1
+ 52 0
s 6834
+ 330 0
s 6836
= 6837 1
s 52
= 331 180
refl 6839
law 6841
subst 6840 52 1 1499 6842
= 6837 180
add0 52
law 6845
refl 6835
law 6847
subst 6844 6834 52 6846 6848
subst 6838 6839 180 6843 6849
addS 52 0
law 6851
subst 6833 6835 180 6850 6852
mulS 51 1
law 6854
subst 6830 6831 180 6853 6855
intro 6856
gen 6857
mp 6822 6828 6858
mp 54 6818 6859
intro 6860
* 0 180
= 6862 0
imp 49 6863
all 6864
* 0 0
= 6866 0
ind 49
mul0 0
law 6869
mp 6867 6868 6870
* 0 6
= 6872 1
+ 48 0
+ 6695 0
= 6875 1
add0 48
law 6877
subst 6876 48 0 1499 6878
mulS 0 1
law 6880
subst 6873 6874 0 6879 6881
intro 6882
gen 6883
mp 6865 6871 6884
mp 50 6861 6885
intro 6886
= 109 25
imp 6888 2421
= 124 8
= 123 5
imp 6890 6891
all 6892
spec 40 17 1499
spec 6893 5 6894
spec 6889 1 6895
= 131 1
= 5801 1
spec 14 5 5451
subst 6898 13 8 6899 1499
subst 6897 42 8 6900 5844
mp 36 6896 6901
intro 6902
gen 6903
gen 6904
gen 6905
mp 47 6887 6906
intro 6907
+ 17 180
= 6909 5688
imp 6910 37
imp 38 6911
all 6912
= 5457 1950
imp 6914 100
ind 38
subst 6506 1950 1 5461 1499
subst 848 5457 1 6917 5711
intro 6918
mp 6915 6916 6919
= 5796 9
inj 25 8
law 6922
+ 108 6
= 6924 1
subst 6925 5688 9 6675 1499
= 1 6924
addS 17 1
law 6928
refl 6909
law 6930
subst 6927 6909 5796 6929 6931
subst 5799 6909 9 6926 6932
mp 6921 6923 6933
mp 36 1499 6934
intro 6935
intro 6936
gen 6937
mp 6913 6920 6938
gen 6939
gen 6940
mp 41 6908 6941
intro 6942
+ 108 18
= 6944 1
+ 6545 5
= 6946 1
+ 6319 1
+ 17 108
+ 6949 1
+ 17 109
= 6950 6951
spec 6297 17 6298
spec 6952 1 6953
= 6946 13
spec 5812 5 5813
refl 19
law 6957
subst 6955 18 6319 6956 6958
subst 6947 6948 31 6954 6959
= 1 6946
+ 6545 1
+ 108 25
= 6962 6963
= 6430 6340
all 6965
spec 23 17 1499
spec 6966 5 6967
spec 6964 1 6968
subst 6961 19 20 6969 6958
subst 6945 19 31 6960 6970
gen 6971
gen 6972
gen 6973
mp 35 6943 6974
intro 6975
+ 17 13
+ 131 17
= 1 6978
spec 6966 1 6967
spec 6296 5 6980
refl 26
law 6982
subst 6979 26 6977 6981 6983
= 6944 109
refl 20
law 6986
subst 6985 8 13 5722 6987
subst 6945 6977 26 6984 6988
subst 6947 20 26 6989 6969
gen 6990
gen 6991
gen 6992
mp 30 6976 6993
intro 6994
+ 18 180
+ 17 5688
= 6996 6997
imp 21 6998
all 6999
+ 8 0
+ 5 1950
= 7001 7002
ind 21
+ 18 0
= 7005 1
= 18 25
= 1 5457
refl 1950
law 7009
subst 7008 1950 1 5461 7010
refl 8
law 7012
subst 7007 1 1950 7011 7013
add0 8
law 7015
subst 7006 8 7002 7014 7016
mp 7003 7004 7017
+ 6545 6
= 7019 1
s 19
s 6946
= 7022 1
s 20
s 6944
= 7025 1
+ 17 9
+ 108 6628
= 7028 109
= 1 5702
subst 7030 5688 9 6675 5769
refl 7027
law 7032
subst 7029 9 5688 7031 7033
= 1 7028
addS 17 8
law 7036
subst 7035 7027 7024 7037 7033
subst 7026 7027 6997 7034 7038
= 7022 180
refl 7021
law 7041
subst 7040 19 20 1499 7042
subst 7023 7024 6997 7039 7043
addS 18 1
law 7045
subst 7020 7021 6997 7044 7046
intro 7047
gen 7048
mp 7000 7018 7049
gen 7050
gen 7051
mp 24 6995 7052
intro 7053
+ 180 5
= 5688 7055
imp 14 7056
all 7057
= 1950 2
ind 14
+ 0 5
= 1 7061
refl 2
law 7063
subst 7062 2 1 6526 7064
subst 6504 1 2 7065 5461
mp 7059 7060 7066
= 6628 1
s 13
+ 6 17
= 1 7070
spec 11 1 1499
spec 10 5 7072
refl 7055
law 7074
subst 7071 7055 7069 7073 7075
= 6628 180
refl 9
law 7078
subst 7077 8 13 1499 7079
subst 7068 7069 7055 7076 7080
subst 5703 9 7055 7081 6675
intro 7082
gen 7083
mp 7058 7067 7084
gen 7085
mp 16 7054 7086
intro 7087
+ 6 180
s 5688
= 7089 7090
imp 10 7091
all 7092
+ 180 0
= 7094 5456
ind 10
+ 6 0
= 7097 1
subst 5641 1 1950 7011 5664
add0 180
law 7100
subst 7098 180 5456 7099 7101
mp 7095 7096 7102
+ 155 6
= 7104 1
s 7
s 5704
= 7107 1
s 9
s 6628
= 7110 180
refl 7109
law 7112
subst 7111 9 5688 7031 7113
= 7107 180
refl 7106
law 7116
subst 7115 7 9 1499 7117
subst 7108 7109 7090 7114 7118
addS 6 1
law 7120
subst 7105 7106 7090 7119 7121
intro 7122
gen 7123
mp 7093 7103 7124
gen 7125
mp 12 7088 7126
intro 7127
+ 0 180
= 7129 180
imp 3 7130
all 7131
+ 0 0
= 7133 0
ind 3
add0 0
law 7136
mp 7134 7135 7137
+ 0 6
= 7139 1
s 2
s 7061
= 7142 180
refl 7141
law 7144
subst 7143 2 1 1499 7145
addS 0 1
law 7147
subst 7140 7141 180 7146 7148
intro 7149
gen 7150
mp 7132 7138 7151
mp 4 7128 7152"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 8
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 7
theorem result3 : part3.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part3.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 8 result2
    (link Peanis.Theory.pa target part2.rest 7 result3 bodyOk))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n1)))) → False)) → False) → ((∀ n5 : Nat, ((((((∀ n6 : Nat, (((n1 + n6) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n0 = 0) → (n2 = 0)) → (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n2) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n6 * n5) = n0) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n1) → False)) → False) → (((n0 = 0) → False) → (((∀ n6 : Nat, (((n1 * n6) = n5) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n1)))) → False)) → False) → False) → (n2 = 0)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n3 = 0) → (n4 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n3) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n3) → False)) → False) → ((((n3 * n4) + n5) = n0) → False)) → False) → False)) → False)) → False)) → False) → (n4 = n0)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1))))) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n1)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n1)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n1))))) → (∃ n5 : Nat, (((∃ n6 : Nat, ((n1 + n6) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n0 = 0) → (n2 = 0)) ∧ ((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n2)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n6)))))))) ∧ ((n6 * n5) = n0))) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n1)) → (((n0 = 0) → False) → ((∃ n6 : Nat, ((n1 * n6) = n5)) → False)))))))) ∧ ((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n1)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n1)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n1))))) → False) → (n2 = 0))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)))))))) → ((((n3 = 0) → (n4 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n3)) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n3)) ∧ (((n3 * n4) + n5) = n0))))) → (n4 = n0)))))))))) :=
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
