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
= 15 1
imp 37 35
* 5 0
s 39
= 8 40
imp 41 3
all 42
imp 43 3
* 7 40
+ 45 5
= 34 46
imp 47 3
all 48
imp 49 3
imp 50 3
imp 44 51
imp 52 3
s 34
+ 54 7
v n8
= 55 56
imp 57 3
all 58
imp 59 3
s 0
+ 61 7
* 54 9
s 63
= 62 64
imp 65 3
all 66
imp 67 3
* 7 64
+ 69 0
= 15 70
imp 71 3
all 72
imp 73 3
imp 74 3
imp 68 75
imp 76 3
v n9
* 0 78
s 79
+ 80 7
s 54
* 82 9
s 83
= 81 84
imp 85 3
all 86
imp 87 3
* 7 84
+ 89 79
= 15 90
imp 91 3
all 92
imp 93 3
imp 94 3
imp 88 95
imp 96 3
imp 77 97
imp 60 98
all 99
all 100
s 9
+ 102 7
v n6
s 104
* 105 0
s 106
= 103 107
imp 108 3
all 109
imp 110 3
* 7 107
+ 112 9
= 34 113
imp 114 3
all 115
imp 116 3
imp 117 3
imp 111 118
imp 119 3
imp 120 3
imp 101 121
imp 122 3
imp 123 3
imp 53 124
imp 125 3
imp 126 3
all 127
imp 128 3
imp 129 3
all 130
imp 131 3
* 7 0
v n5
= 133 134
imp 135 3
imp 132 136
imp 137 3
imp 138 3
all 139
imp 140 3
= 8 15
imp 142 3
all 143
imp 144 3
imp 37 3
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
imp 38 158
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
= 55 104
imp 173 3
all 174
imp 175 3
v n7
* 0 177
s 178
+ 179 7
= 180 84
imp 181 3
all 182
imp 183 3
+ 89 178
= 15 185
imp 186 3
all 187
imp 188 3
imp 189 3
imp 184 190
imp 191 3
imp 77 192
imp 176 193
all 194
all 195
s 15
* 197 0
s 198
= 103 199
imp 200 3
all 201
imp 202 3
* 7 199
+ 204 9
= 34 205
imp 206 3
all 207
imp 208 3
imp 209 3
imp 203 210
imp 211 3
imp 212 3
imp 196 213
imp 214 3
imp 215 3
imp 53 216
imp 217 3
imp 218 3
all 219
imp 220 3
imp 221 3
all 222
imp 223 3
+ 0 7
= 225 15
imp 226 3
all 227
imp 228 3
imp 224 229
imp 172 230
all 231
all 232
imp 4 233
all 234
all 235"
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
s 17
+ 164 1
= 165 6
imp 166 89
all 167
imp 168 89
imp 113 169
all 170
all 171
= 7 5
imp 173 89
all 174
imp 175 89
imp 176 89
all 177
= 1 0
imp 179 89
s 1
= 5 181
imp 182 89
all 183
imp 184 89
imp 180 185
all 186
imp 113 89
= 8 17
imp 189 89
all 190
imp 191 89
imp 188 192
all 193
all 194
imp 109 89
= 165 5
imp 197 89
all 198
imp 199 89
imp 196 200
imp 113 201
all 202
all 203
imp 192 109
imp 113 205
all 206
all 207
+ 51 1
= 209 5
imp 210 89
all 211
imp 212 89
= 25 69
imp 214 89
all 215
imp 216 89
imp 213 217
all 218
all 219
= 70 5
imp 221 89
all 222
imp 223 89
imp 180 113
imp 224 225
all 226
all 227
= 7 17
imp 229 89
all 230
imp 231 89
imp 188 232
all 233
all 234
s 132
+ 236 1
v n5
s 238
= 237 239
imp 240 89
all 241
imp 242 89
* 236 5
+ 244 117
= 245 238
* 236 1
+ 247 17
= 248 238
imp 249 192
imp 246 250
imp 243 251
all 252
all 253
all 254
all 255
all 256
all 257
s 117
= 165 259
imp 260 89
all 261
imp 262 89
* 259 1
+ 264 17
= 265 132
imp 266 89
all 267
imp 268 89
imp 269 89
imp 263 270
imp 271 89
= 7 259
imp 273 89
all 274
imp 275 89
+ 264 5
= 277 132
imp 278 89
all 279
imp 280 89
imp 281 89
imp 276 282
imp 283 89
imp 284 109
imp 272 285
all 286
all 287
all 288
all 289
* 164 117
s 291
= 7 292
imp 293 89
all 294
imp 295 89
* 1 292
+ 297 5
= 132 298
imp 299 89
all 300
imp 301 89
imp 302 89
imp 296 303
imp 304 89
* 292 1
+ 306 5
= 307 132
imp 308 89
all 309
imp 310 89
imp 311 89
imp 296 312
imp 313 89
imp 305 314
all 315
all 316
all 317
all 318
* 259 132
s 320
= 165 321
imp 322 89
all 323
imp 324 89
* 1 321
+ 326 17
= 238 327
imp 328 89
all 329
imp 330 89
imp 331 89
imp 325 332
imp 333 89
= 7 321
imp 335 89
all 336
imp 337 89
+ 326 5
= 238 339
imp 340 89
all 341
imp 342 89
imp 343 89
imp 338 344
imp 345 89
imp 346 109
imp 334 347
all 348
all 349
all 350
all 351
all 352
s 51
+ 354 1
* 51 5
s 356
= 355 357
imp 358 89
all 359
imp 360 89
* 1 357
+ 362 51
= 17 363
imp 364 89
all 365
imp 366 89
imp 367 89
imp 361 368
imp 369 89
= 165 0
imp 371 89
all 372
imp 373 89
v n6
* 5 375
s 376
+ 377 1
s 164
* 379 117
s 380
= 378 381
imp 382 89
all 383
imp 384 89
* 1 381
+ 386 376
= 132 387
imp 388 89
all 389
imp 390 89
imp 391 89
imp 385 392
imp 393 89
imp 305 394
imp 374 395
all 396
all 397
+ 259 1
= 399 357
imp 400 89
all 401
imp 402 89
+ 362 117
= 17 404
imp 405 89
all 406
imp 407 89
imp 408 89
imp 403 409
imp 410 89
imp 411 89
imp 398 412
imp 413 89
imp 414 89
imp 370 415
imp 416 89
imp 417 89
all 418
imp 419 89
imp 420 89
all 421
imp 422 89
= 1 51
imp 423 424
all 425
all 426
= 209 6
imp 428 89
all 429
imp 430 89
all 431
= 277 17
imp 433 89
all 434
imp 435 89
imp 436 89
imp 276 437
imp 438 89
imp 439 89
all 440
imp 441 89
all 442
all 443
imp 314 305
all 445
all 446
all 447
all 448
imp 305 89
all 450
imp 451 89
all 452
all 453
all 454
s 375
= 165 456
imp 457 89
all 458
imp 459 89
v n7
* 5 461
s 462
+ 463 1
= 464 381
imp 465 89
all 466
imp 467 89
+ 386 462
= 132 469
imp 470 89
all 471
imp 472 89
imp 473 89
imp 468 474
imp 475 89
imp 305 476
imp 460 477
all 478
all 479
s 236
* 481 5
s 482
= 399 483
imp 484 89
all 485
imp 486 89
* 1 483
+ 488 117
= 17 489
imp 490 89
all 491
imp 492 89
imp 493 89
imp 487 494
imp 495 89
imp 496 89
imp 480 497
imp 498 89
imp 499 89
imp 370 500
imp 501 89
imp 502 89
all 503
imp 504 89
imp 505 89
all 506
imp 507 89
= 165 461
imp 509 89
all 510
imp 511 89
v n8
* 5 513
s 514
+ 515 1
= 516 381
imp 517 89
all 518
imp 519 89
+ 386 514
= 132 521
imp 522 89
all 523
imp 524 89
imp 525 89
imp 520 526
imp 527 89
imp 305 528
imp 512 529
all 530
all 531
* 239 5
s 533
= 399 534
imp 535 89
all 536
imp 537 89
* 1 534
+ 539 117
= 17 540
imp 541 89
all 542
imp 543 89
imp 544 89
imp 538 545
imp 546 89
imp 547 89
imp 532 548
imp 549 89
imp 550 89
imp 370 551
imp 552 89
imp 553 89
all 554
imp 555 89
imp 556 89
all 557
imp 558 89
* 1 117
= 5 560
imp 561 89
imp 559 562
imp 563 89
imp 564 89
all 565
imp 566 89
imp 508 567
all 568
all 569
all 570
= 237 534
imp 572 89
all 573
imp 574 89
+ 539 132
= 17 576
imp 577 89
all 578
imp 579 89
imp 580 89
imp 575 581
imp 582 89
imp 583 89
imp 532 584
imp 585 89
imp 586 89
imp 370 587
imp 588 89
imp 589 89
all 590
imp 591 89
imp 592 89
all 593
imp 594 89
imp 559 109
imp 595 596
all 597
all 598
all 599
all 600
+ 238 1
= 602 51
imp 603 89
all 604
imp 605 89
= 17 0
imp 606 607
= 117 0
imp 609 607
= 165 513
imp 611 89
all 612
imp 613 89
v n10
* 5 615
s 616
+ 617 1
= 618 381
imp 619 89
all 620
imp 621 89
+ 386 616
= 132 623
imp 624 89
all 625
imp 626 89
imp 627 89
imp 622 628
imp 629 89
imp 305 630
imp 614 631
all 632
all 633
* 456 5
s 635
= 399 636
imp 637 89
all 638
imp 639 89
* 1 636
+ 641 117
= 17 642
imp 643 89
all 644
imp 645 89
imp 646 89
imp 640 647
imp 648 89
imp 649 89
imp 634 650
imp 651 89
imp 652 89
imp 370 653
imp 654 89
imp 655 89
all 656
imp 657 89
imp 658 89
all 659
imp 660 89
* 1 17
= 662 132
imp 663 89
imp 661 664
imp 665 89
imp 666 89
all 667
imp 668 89
= 355 238
imp 670 89
all 671
imp 672 89
imp 609 89
* 238 1
= 675 17
imp 676 89
all 677
imp 678 89
imp 679 89
imp 674 680
imp 673 681
imp 682 89
imp 669 683
imp 684 89
imp 685 89
imp 610 686
imp 687 89
imp 688 89
imp 608 689
imp 690 89
v n9
* 5 692
s 693
+ 694 1
= 695 381
imp 696 89
all 697
imp 698 89
+ 386 693
= 132 700
imp 701 89
all 702
imp 703 89
imp 704 89
imp 699 705
imp 706 89
imp 305 707
imp 512 708
all 709
all 710
imp 711 548
imp 712 89
imp 713 89
imp 370 714
imp 715 89
imp 716 89
all 717
imp 718 89
imp 719 89
all 720
imp 721 89
= 64 117
imp 722 723
imp 691 724
all 725
all 726
all 727
all 728
all 729
= 355 117
imp 731 89
all 732
imp 733 89
= 59 132
imp 735 89
all 736
imp 737 89
imp 424 89
= 1 117
imp 739 740
imp 738 741
all 742
imp 743 89
imp 734 744
imp 745 89
= 133 51
imp 747 89
all 748
imp 749 89
imp 750 607
= 132 0
imp 752 607
imp 614 708
all 754
all 755
imp 756 650
imp 757 89
imp 758 89
imp 370 759
imp 760 89
imp 761 89
all 762
imp 763 89
imp 764 89
all 765
imp 766 89
= 64 238
imp 768 89
imp 767 769
imp 770 89
imp 771 89
all 772
imp 773 89
= 355 132
imp 775 89
all 776
imp 777 89
imp 752 89
* 132 1
= 780 5
imp 781 89
all 782
imp 783 89
imp 784 89
imp 779 785
imp 778 786
imp 787 89
imp 774 788
imp 789 89
imp 790 89
imp 753 791
imp 792 89
imp 793 89
imp 751 794
imp 795 89
imp 796 89
all 797
imp 798 89
imp 746 799
imp 746 89
= 5 0
imp 801 802
imp 803 89
imp 800 804
imp 805 89
= 165 375
imp 807 89
all 808
imp 809 89
imp 810 477
all 811
all 812
s 244
= 399 814
imp 815 89
all 816
imp 817 89
* 1 814
+ 819 117
= 17 820
imp 821 89
all 822
imp 823 89
imp 824 89
imp 818 825
imp 826 89
imp 827 89
imp 813 828
imp 829 89
imp 830 89
imp 370 831
imp 832 89
imp 833 89
all 834
imp 835 89
imp 836 89
all 837
imp 838 89
imp 839 738
imp 806 840
all 841
all 842
all 843
all 844
hyp
spec 227 1 846
spec 226 117 847
= 59 238
imp 849 89
all 850
imp 851 89
= 1 132
imp 739 853
imp 852 854
all 855
imp 856 89
imp 778 857
imp 858 89
imp 606 609
= 238 0
imp 861 609
= 165 692
imp 863 89
all 864
imp 865 89
imp 866 631
all 867
all 868
s 461
* 870 5
s 871
= 399 872
imp 873 89
all 874
imp 875 89
* 1 872
+ 877 117
= 17 878
imp 879 89
all 880
imp 881 89
imp 882 89
imp 876 883
imp 884 89
imp 885 89
imp 869 886
imp 887 89
imp 888 89
imp 370 889
imp 890 89
imp 891 89
all 892
imp 893 89
imp 894 89
all 895
imp 896 89
= 64 375
imp 898 89
imp 897 899
imp 900 89
imp 901 89
all 902
imp 903 89
imp 861 89
= 675 5
imp 906 89
all 907
imp 908 89
imp 909 89
imp 905 910
imp 673 911
imp 912 89
imp 904 913
imp 914 89
imp 915 89
imp 862 916
imp 917 89
imp 918 89
imp 860 919
imp 920 89
imp 921 89
all 922
imp 923 89
imp 859 924
imp 859 89
imp 926 607
imp 927 89
imp 925 928
imp 929 89
imp 559 852
imp 930 931
= 59 375
imp 933 89
all 934
imp 935 89
= 1 238
imp 739 937
imp 936 938
all 939
imp 940 89
imp 673 941
imp 942 89
+ 375 1
= 944 51
imp 945 89
all 946
imp 947 89
imp 948 607
= 375 0
imp 950 607
v n11
* 5 952
s 953
+ 954 1
= 955 381
imp 956 89
all 957
imp 958 89
+ 386 953
= 132 960
imp 961 89
all 962
imp 963 89
imp 964 89
imp 959 965
imp 966 89
imp 305 967
imp 614 968
all 969
all 970
imp 971 650
imp 972 89
imp 973 89
imp 370 974
imp 975 89
imp 976 89
all 977
imp 978 89
imp 979 89
all 980
imp 981 89
= 64 461
imp 983 89
imp 982 984
imp 985 89
imp 986 89
all 987
imp 988 89
= 355 375
imp 990 89
all 991
imp 992 89
imp 950 89
* 375 1
= 995 5
imp 996 89
all 997
imp 998 89
imp 999 89
imp 994 1000
imp 993 1001
imp 1002 89
imp 989 1003
imp 1004 89
imp 1005 89
imp 951 1006
imp 1007 89
imp 1008 89
imp 949 1009
imp 1010 89
imp 1011 89
all 1012
imp 1013 89
imp 943 1014
imp 943 89
imp 1016 802
imp 1017 89
imp 1015 1018
imp 1019 89
imp 810 708
all 1021
all 1022
imp 1023 828
imp 1024 89
imp 1025 89
imp 370 1026
imp 1027 89
imp 1028 89
all 1029
imp 1030 89
imp 1031 89
all 1032
imp 1033 89
imp 1034 936
imp 1020 1035
all 1036
= 461 0
imp 1038 607
= 64 513
imp 1040 89
imp 767 1041
imp 1042 89
imp 1043 89
all 1044
imp 1045 89
imp 1038 89
imp 1047 785
imp 778 1048
imp 1049 89
imp 1046 1050
imp 1051 89
imp 1052 89
imp 1039 1053
imp 1054 89
imp 1055 89
imp 751 1056
imp 1057 89
imp 1058 89
all 1059
imp 1060 89
imp 746 1061
imp 1062 804
imp 1063 89
= 59 461
imp 1065 89
all 1066
imp 1067 89
imp 839 1068
imp 1064 1069
all 1070
all 1071
spec 844 117 846
spec 1072 17 1073
spec 1037 5 1074
spec 932 1 1075
mp 806 1076 846
mp 839 1077 846
mp 738 848 1078
mp 674 1079 846
intro 1080
intro 1081
gen 1082
gen 1083
intro 1084
gen 1085
gen 1086
intro 1087
= 1 5
imp 374 477
all 1090
all 1091
imp 1092 412
imp 1093 89
imp 1094 89
imp 370 1095
imp 1096 89
imp 1097 89
all 1098
imp 1099 89
imp 1100 89
all 1101
imp 1102 89
imp 374 529
all 1104
all 1105
imp 1106 412
imp 1107 89
imp 1108 89
imp 370 1109
imp 1110 89
imp 1111 89
all 1112
imp 1113 89
imp 1114 89
all 1115
imp 1116 89
imp 1117 424
spec 426 17 846
spec 1118 1 1119
= 165 238
imp 1121 89
all 1122
imp 1123 89
imp 1124 529
all 1125
all 1126
* 259 5
s 1128
= 237 1129
imp 1130 89
all 1131
imp 1132 89
* 1 1129
+ 1134 132
= 17 1135
imp 1136 89
all 1137
imp 1138 89
imp 1139 89
imp 1133 1140
imp 1141 89
imp 1142 89
imp 1127 1143
imp 1144 89
imp 1145 89
imp 370 1146
imp 1147 89
imp 1148 89
all 1149
imp 1150 89
imp 1151 89
all 1152
imp 1153 89
mp 803 846 846
intro 1155
intro 1156
mp 805 846 1157
intro 1158
dne 1159
mp 801 1160 846
subst 1154 5 0 1161 846
mp 1103 1120 1162
refl 1
law 1164
subst 1089 1 51 1163 1165
spec 92 117 846
subst 852 51 1 1166 1167
mp 738 846 1168
intro 1169
mp 800 846 846
intro 1171
intro 1172
mp 805 846 1173
intro 1174
dne 1175
mp 746 1176 846
= 70 238
imp 1178 89
all 1179
imp 1180 89
spec 1179 1 846
= 662 375
imp 1183 89
imp 897 1184
imp 1185 89
imp 1186 89
all 1187
imp 1188 89
imp 905 680
imp 673 1190
imp 1191 89
imp 1189 1192
imp 1193 89
imp 1194 89
imp 862 1195
imp 1196 89
imp 1197 89
imp 860 1198
imp 1199 89
imp 767 768
imp 1200 1201
imp 948 752
imp 950 752
= 165 615
imp 1205 89
all 1206
imp 1207 89
imp 1208 968
all 1209
all 1210
s 513
* 1212 5
s 1213
= 399 1214
imp 1215 89
all 1216
imp 1217 89
* 1 1214
+ 1219 117
= 17 1220
imp 1221 89
all 1222
imp 1223 89
imp 1224 89
imp 1218 1225
imp 1226 89
imp 1227 89
imp 1211 1228
imp 1229 89
imp 1230 89
imp 370 1231
imp 1232 89
imp 1233 89
all 1234
imp 1235 89
imp 1236 89
all 1237
imp 1238 89
= 662 461
imp 1240 89
imp 1239 1241
imp 1242 89
imp 1243 89
all 1244
imp 1245 89
= 995 17
imp 1247 89
all 1248
imp 1249 89
imp 1250 89
imp 994 1251
imp 993 1252
imp 1253 89
imp 1246 1254
imp 1255 89
imp 1256 89
imp 1204 1257
imp 1258 89
imp 1259 89
imp 1203 1260
imp 1261 89
imp 897 898
imp 1262 1263
all 1264
+ 461 1
= 1266 51
imp 1267 89
all 1268
imp 1269 89
imp 1270 607
v n12
* 5 1272
s 1273
+ 1274 1
= 1275 381
imp 1276 89
all 1277
imp 1278 89
+ 386 1273
= 132 1280
imp 1281 89
all 1282
imp 1283 89
imp 1284 89
imp 1279 1285
imp 1286 89
imp 305 1287
imp 614 1288
all 1289
all 1290
imp 1291 650
imp 1292 89
imp 1293 89
imp 370 1294
imp 1295 89
imp 1296 89
all 1297
imp 1298 89
imp 1299 89
all 1300
imp 1301 89
= 662 513
imp 1303 89
imp 1302 1304
imp 1305 89
imp 1306 89
all 1307
imp 1308 89
= 355 461
imp 1310 89
all 1311
imp 1312 89
* 461 1
= 1314 17
imp 1315 89
all 1316
imp 1317 89
imp 1318 89
imp 1047 1319
imp 1313 1320
imp 1321 89
imp 1309 1322
imp 1323 89
imp 1324 89
imp 1039 1325
imp 1326 89
imp 1327 89
imp 1271 1328
imp 1329 89
imp 512 968
all 1331
all 1332
imp 1333 548
imp 1334 89
imp 1335 89
imp 370 1336
imp 1337 89
imp 1338 89
all 1339
imp 1340 89
imp 1341 89
all 1342
imp 1343 89
imp 1344 983
imp 1330 1345
all 1346
all 1347
+ 513 1
= 1349 51
imp 1350 89
all 1351
imp 1352 89
imp 1353 607
v n13
* 5 1355
s 1356
+ 1357 1
= 1358 381
imp 1359 89
all 1360
imp 1361 89
+ 386 1356
= 132 1363
imp 1364 89
all 1365
imp 1366 89
imp 1367 89
imp 1362 1368
imp 1369 89
imp 305 1370
imp 614 1371
all 1372
all 1373
imp 1374 650
imp 1375 89
imp 1376 89
imp 370 1377
imp 1378 89
imp 1379 89
all 1380
imp 1381 89
imp 1382 89
all 1383
imp 1384 89
imp 1385 664
imp 1386 89
imp 1387 89
all 1388
imp 1389 89
= 355 513
imp 1391 89
all 1392
imp 1393 89
* 513 1
= 1395 17
imp 1396 89
all 1397
imp 1398 89
imp 1399 89
imp 674 1400
imp 1394 1401
imp 1402 89
imp 1390 1403
imp 1404 89
imp 1405 89
imp 610 1406
imp 1407 89
imp 1408 89
imp 1354 1409
imp 1410 89
imp 512 1288
all 1412
all 1413
imp 1414 548
imp 1415 89
imp 1416 89
imp 370 1417
imp 1418 89
imp 1419 89
all 1420
imp 1421 89
imp 1422 89
all 1423
imp 1424 89
imp 1425 723
imp 1411 1426
all 1427
all 1428
all 1429
spec 729 117 846
spec 1430 132 1431
spec 1348 17 1432
spec 1265 1 1433
spec 1202 5 1434
mp 796 1435 846
mp 595 1436 846
mp 735 1182 1437
intro 1438
mp 1181 846 1439
intro 1440
gen 1441
mp 798 1177 1442
intro 1443
dne 1444
mp 738 846 1445
intro 1446
mp 801 1170 1447
intro 1448
dne 1449
intro 1450
intro 1451
gen 1452
gen 1453
gen 1454
gen 1455
mp 845 1088 1456
intro 1457
* 5 17
= 1459 132
= 560 238
= 237 636
imp 1462 89
all 1463
imp 1464 89
+ 641 132
= 17 1466
imp 1467 89
all 1468
imp 1469 89
imp 1470 89
imp 1465 1471
imp 1472 89
imp 1473 89
imp 634 1474
imp 1475 89
imp 1476 89
imp 370 1477
imp 1478 89
imp 1479 89
all 1480
imp 1481 89
imp 1482 89
all 1483
imp 1484 89
imp 866 968
all 1486
all 1487
= 237 872
imp 1489 89
all 1490
imp 1491 89
+ 877 132
= 17 1493
imp 1494 89
all 1495
imp 1496 89
imp 1497 89
imp 1492 1498
imp 1499 89
imp 1500 89
imp 1488 1501
imp 1502 89
imp 1503 89
imp 370 1504
imp 1505 89
imp 1506 89
all 1507
imp 1508 89
imp 1509 89
all 1510
imp 1511 89
imp 1488 886
imp 1513 89
imp 1514 89
imp 370 1515
imp 1516 89
imp 1517 89
all 1518
imp 1519 89
imp 1520 89
all 1521
imp 1522 89
imp 1523 109
imp 1512 1524
imp 1208 1288
all 1526
all 1527
= 237 1214
imp 1529 89
all 1530
imp 1531 89
+ 1219 132
= 17 1533
imp 1534 89
all 1535
imp 1536 89
imp 1537 89
imp 1532 1538
imp 1539 89
imp 1540 89
imp 1528 1541
imp 1542 89
imp 1543 89
imp 370 1544
imp 1545 89
imp 1546 89
all 1547
imp 1548 89
imp 1549 89
all 1550
imp 1551 89
imp 1528 1228
imp 1553 89
imp 1554 89
imp 370 1555
imp 1556 89
imp 1557 89
all 1558
imp 1559 89
imp 1560 89
all 1561
imp 1562 89
imp 1563 109
imp 1552 1564
all 1565
imp 512 1371
all 1567
all 1568
imp 1569 584
imp 1570 89
imp 1571 89
imp 370 1572
imp 1573 89
imp 1574 89
all 1575
imp 1576 89
imp 1577 89
all 1578
imp 1579 89
imp 1569 548
imp 1581 89
imp 1582 89
imp 370 1583
imp 1584 89
imp 1585 89
all 1586
imp 1587 89
imp 1588 89
all 1589
imp 1590 89
imp 1591 109
imp 1580 1592
all 1593
all 1594
spec 600 238 846
spec 1595 117 1596
spec 1566 1 1597
spec 1525 5 1598
mp 661 1599 846
mp 1485 1600 846
subst 1461 1 5 1601 846
intro 1602
mp 663 846 846
intro 1604
intro 1605
mp 665 846 1606
intro 1607
dne 1608
mp 663 1603 1609
intro 1610
mp 661 846 846
intro 1612
intro 1613
mp 665 846 1614
intro 1615
dne 1616
mp 661 1611 1617
intro 1618
mp 666 1619 846
mp 1460 846 1620
intro 1621
gen 1622
mp 668 846 1623
intro 1624
dne 1625
intro 1626
mp 682 846 846
intro 1628
intro 1629
mp 684 846 1630
intro 1631
dne 1632
mp 682 1627 1633
intro 1634
mp 669 846 846
intro 1636
intro 1637
mp 684 846 1638
intro 1639
dne 1640
mp 669 1635 1641
intro 1642
mp 685 846 846
intro 1644
intro 1645
mp 687 846 1646
intro 1647
dne 1648
mp 685 1643 1649
intro 1650
mp 610 846 846
intro 1652
intro 1653
mp 687 846 1654
intro 1655
dne 1656
mp 610 1651 1657
intro 1658
mp 688 846 846
intro 1660
intro 1661
mp 690 846 1662
intro 1663
dne 1664
mp 688 1659 1665
intro 1666
mp 608 846 846
intro 1668
intro 1669
mp 690 846 1670
intro 1671
dne 1672
mp 608 1667 1673
intro 1674
mp 691 1675 846
intro 1676
intro 1677
gen 1678
gen 1679
gen 1680
gen 1681
gen 1682
mp 730 1458 1683
intro 1684
= 165 870
imp 1686 89
all 1687
imp 1688 89
imp 1689 529
all 1690
all 1691
s 239
* 1693 5
s 1694
= 237 1695
imp 1696 89
all 1697
imp 1698 89
* 1 1695
+ 1700 132
= 17 1701
imp 1702 89
all 1703
imp 1704 89
imp 1705 89
imp 1699 1706
imp 1707 89
imp 1708 89
imp 1692 1709
imp 1710 89
imp 1711 89
imp 370 1712
imp 1713 89
imp 1714 89
all 1715
imp 1716 89
imp 1717 89
all 1718
imp 1719 89
= 399 1695
imp 1721 89
all 1722
imp 1723 89
+ 1700 117
= 17 1725
imp 1726 89
all 1727
imp 1728 89
imp 1729 89
imp 1724 1730
imp 1731 89
imp 1732 89
imp 1692 1733
imp 1734 89
imp 1735 89
imp 370 1736
imp 1737 89
imp 1738 89
all 1739
imp 1740 89
imp 1741 89
all 1742
imp 1743 89
imp 1744 109
imp 1720 1745
all 1746
all 1747
imp 599 1748
all 1749
= 237 357
imp 1751 89
all 1752
imp 1753 89
+ 362 132
= 17 1755
imp 1756 89
all 1757
imp 1758 89
imp 1759 89
imp 1754 1760
imp 1761 89
imp 1762 89
imp 1092 1763
imp 1764 89
imp 1765 89
imp 370 1766
imp 1767 89
imp 1768 89
all 1769
imp 1770 89
imp 1771 89
all 1772
imp 1773 89
imp 1103 109
imp 1774 1775
all 1776
all 1777
ind 599
= 17 1
mp 1103 1120 846
subst 1089 1 51 1781 1165
spec 1118 5 1119
mp 1774 1783 846
subst 1780 51 1 1782 1784
intro 1785
intro 1786
gen 1787
gen 1788
mp 1778 1779 1789
* 1 132
= 17 1791
imp 1792 89
imp 767 1793
imp 1794 89
imp 1795 89
all 1796
= 165 1212
imp 1798 89
all 1799
imp 1800 89
imp 1801 708
all 1802
all 1803
s 456
* 1805 5
s 1806
= 399 1807
imp 1808 89
all 1809
imp 1810 89
* 1 1807
+ 1812 117
= 17 1813
imp 1814 89
all 1815
imp 1816 89
imp 1817 89
imp 1811 1818
imp 1819 89
imp 1820 89
imp 1804 1821
imp 1822 89
imp 1823 89
imp 370 1824
imp 1825 89
imp 1826 89
all 1827
imp 1828 89
imp 1829 89
all 1830
imp 1831 89
* 1 238
= 5 1833
imp 1834 89
imp 897 1835
imp 1836 89
imp 1837 89
all 1838
imp 1839 89
imp 1832 1840
imp 460 631
all 1842
all 1843
imp 1844 497
imp 1845 89
imp 1846 89
imp 370 1847
imp 1848 89
imp 1849 89
all 1850
imp 1851 89
imp 1852 89
all 1853
imp 1854 89
* 1 375
= 5 1856
imp 1857 89
imp 1344 1858
imp 1859 89
imp 1860 89
all 1861
imp 1862 89
imp 1855 1863
all 1864
spec 570 117 846
spec 1865 17 1866
spec 1841 5 1867
mp 1720 1868 846
= 17 1833
imp 1870 89
imp 897 1871
imp 1872 89
imp 1873 89
all 1874
= 237 1807
imp 1876 89
all 1877
imp 1878 89
+ 1812 132
= 17 1880
imp 1881 89
all 1882
imp 1883 89
imp 1884 89
imp 1879 1885
imp 1886 89
imp 1887 89
imp 1804 1888
imp 1889 89
imp 1890 89
imp 370 1891
imp 1892 89
imp 1893 89
all 1894
imp 1895 89
imp 1896 89
all 1897
imp 1898 89
s 692
= 165 1900
imp 1901 89
all 1902
imp 1903 89
imp 1904 631
all 1905
all 1906
s 870
* 1908 5
s 1909
= 399 1910
imp 1911 89
all 1912
imp 1913 89
* 1 1910
+ 1915 117
= 17 1916
imp 1917 89
all 1918
imp 1919 89
imp 1920 89
imp 1914 1921
imp 1922 89
imp 1923 89
imp 1907 1924
imp 1925 89
imp 1926 89
imp 370 1927
imp 1928 89
imp 1929 89
all 1930
imp 1931 89
imp 1932 89
all 1933
imp 1934 89
imp 1239 1858
imp 1936 89
imp 1937 89
all 1938
imp 1939 89
imp 1935 1940
imp 460 968
all 1942
all 1943
imp 1944 497
imp 1945 89
imp 1946 89
imp 370 1947
imp 1948 89
imp 1949 89
all 1950
imp 1951 89
imp 1952 89
all 1953
imp 1954 89
* 1 461
= 5 1956
imp 1957 89
imp 1425 1958
imp 1959 89
imp 1960 89
all 1961
imp 1962 89
imp 1955 1963
all 1964
spec 570 132 846
spec 1965 117 1966
spec 1941 5 1967
mp 1899 1968 846
= 117 17
= 132 1
* 5 238
* 17 375
= 1973 1
mp 1870 846 846
intro 1975
intro 1976
mp 1872 846 1977
intro 1978
dne 1979
refl 17
law 1981
subst 740 17 1833 1980 1982
= 1973 1856
imp 869 1501
imp 1985 89
imp 1986 89
imp 370 1987
imp 1988 89
imp 1989 89
all 1990
imp 1991 89
imp 1992 89
all 1993
imp 1994 89
+ 239 1
= 1996 1214
imp 1997 89
all 1998
imp 1999 89
+ 1219 238
= 17 2001
imp 2002 89
all 2003
imp 2004 89
imp 2005 89
imp 2000 2006
imp 2007 89
imp 2008 89
imp 1211 2009
imp 2010 89
imp 2011 89
imp 370 2012
imp 2013 89
imp 2014 89
all 2015
imp 2016 89
imp 2017 89
all 2018
imp 2019 89
imp 1239 1780
imp 2020 2021
= 165 952
imp 2023 89
all 2024
imp 2025 89
imp 2026 1288
all 2027
all 2028
* 1900 5
s 2030
= 237 2031
imp 2032 89
all 2033
imp 2034 89
* 1 2031
+ 2036 132
= 17 2037
imp 2038 89
all 2039
imp 2040 89
imp 2041 89
imp 2035 2042
imp 2043 89
imp 2044 89
imp 2029 2045
imp 2046 89
imp 2047 89
imp 370 2048
imp 2049 89
imp 2050 89
all 2051
imp 2052 89
imp 2053 89
all 2054
imp 2055 89
= 399 2031
imp 2057 89
all 2058
imp 2059 89
+ 2036 117
= 17 2061
imp 2062 89
all 2063
imp 2064 89
imp 2065 89
imp 2060 2066
imp 2067 89
imp 2068 89
imp 2029 2069
imp 2070 89
imp 2071 89
imp 370 2072
imp 2073 89
imp 2074 89
all 2075
imp 2076 89
imp 2077 89
all 2078
imp 2079 89
imp 2080 109
imp 2056 2081
all 2082
spec 2083 5 846
spec 2022 1 2084
= 117 1972
imp 2086 89
imp 1995 2087
mp 1995 846 846
intro 2089
intro 2090
mp 2088 846 2091
intro 2092
dne 2093
mp 1995 2085 2094
mp 897 846 846
intro 2096
intro 2097
mp 1872 846 2098
intro 2099
dne 2100
mp 897 2095 2101
refl 1972
law 2103
subst 1984 5 1 2102 2104
subst 1974 1833 17 1983 2105
mp 2086 846 846
intro 2107
intro 2108
mp 2088 846 2109
intro 2110
dne 2111
subst 1971 1972 17 2106 2112
mp 1970 846 2113
intro 2114
gen 2115
mp 1875 1969 2116
intro 2117
dne 2118
mp 37 846 2119
intro 2120
gen 2121
mp 1797 1869 2122
intro 2123
dne 2124
intro 2125
intro 2126
gen 2127
gen 2128
intro 2129
gen 2130
mp 1750 1790 2131
gen 2132
mp 601 1685 2133
intro 2134
imp 1797 89
= 117 1833
imp 2137 89
imp 897 2138
imp 2139 89
imp 2140 89
all 2141
imp 2142 89
* 239 17
s 2144
= 7 2145
imp 2146 89
all 2147
imp 2148 89
* 1 2145
+ 2150 5
= 117 2151
imp 2152 89
all 2153
imp 2154 89
imp 2155 89
imp 2149 2156
imp 2157 89
imp 2158 89
all 2159
= 238 298
imp 2161 89
all 2162
imp 2163 89
imp 2164 89
imp 296 2165
imp 2166 89
imp 2167 89
all 2168
imp 2169 89
all 2170
spec 454 5 846
spec 2171 1 2172
spec 452 117 2173
= 132 1856
imp 2175 89
imp 1239 2176
imp 2177 89
imp 2178 89
all 2179
imp 2180 89
spec 2179 1 846
= 132 363
imp 2183 89
all 2184
imp 2185 89
imp 2186 89
imp 361 2187
imp 2188 89
= 375 298
imp 2190 89
all 2191
imp 2192 89
imp 2193 89
imp 296 2194
imp 2195 89
= 375 700
imp 2197 89
all 2198
imp 2199 89
imp 2200 89
imp 699 2201
imp 2202 89
imp 2196 2203
imp 614 2204
all 2205
all 2206
= 165 636
imp 2208 89
all 2209
imp 2210 89
+ 641 17
= 132 2212
imp 2213 89
all 2214
imp 2215 89
imp 2216 89
imp 2211 2217
imp 2218 89
imp 2219 89
imp 2207 2220
imp 2221 89
imp 2222 89
imp 2189 2223
imp 2224 89
imp 2225 89
all 2226
imp 2227 89
spec 895 17 846
* 51 17
s 2230
= 355 2231
imp 2232 89
all 2233
imp 2234 89
* 1 2231
+ 2236 51
= 117 2237
imp 2238 89
all 2239
imp 2240 89
imp 2241 89
imp 2235 2242
imp 2243 89
* 164 132
s 2245
= 7 2246
imp 2247 89
all 2248
imp 2249 89
* 1 2246
+ 2251 5
= 238 2252
imp 2253 89
all 2254
imp 2255 89
imp 2256 89
imp 2250 2257
imp 2258 89
* 379 132
s 2260
= 516 2261
imp 2262 89
all 2263
imp 2264 89
* 1 2261
+ 2266 514
= 238 2267
imp 2268 89
all 2269
imp 2270 89
imp 2271 89
imp 2265 2272
imp 2273 89
imp 2259 2274
imp 512 2275
all 2276
all 2277
imp 2278 2159
imp 2279 89
imp 2280 89
imp 2244 2281
imp 2282 89
spec 2226 5 846
mp 2244 846 846
= 399 1212
imp 2286 89
all 2287
imp 2288 89
* 259 238
s 2290
= 7 2291
imp 2292 89
all 2293
imp 2294 89
* 1 2291
+ 2296 5
= 375 2297
imp 2298 89
all 2299
imp 2300 89
imp 2301 89
imp 2295 2302
imp 2303 89
s 259
* 2305 238
s 2306
= 695 2307
imp 2308 89
all 2309
imp 2310 89
* 1 2307
+ 2312 693
= 375 2313
imp 2314 89
all 2315
imp 2316 89
imp 2317 89
imp 2311 2318
imp 2319 89
imp 2304 2320
imp 2289 2321
* 164 375
s 2323
= 7 2324
imp 2325 89
all 2326
imp 2327 89
* 1 2324
+ 2329 5
= 461 2330
imp 2331 89
all 2332
imp 2333 89
imp 2334 89
imp 2328 2335
imp 2336 89
* 379 375
s 2338
= 618 2339
imp 2340 89
all 2341
imp 2342 89
* 1 2339
+ 2344 616
= 461 2345
imp 2346 89
all 2347
imp 2348 89
imp 2349 89
imp 2343 2350
imp 2351 89
imp 2337 2352
imp 1904 2353
all 2354
spec 2355 5 846
spec 2322 1 2356
= 1266 870
imp 2358 89
all 2359
imp 2360 89
= 399 513
imp 2362 89
all 2363
imp 2364 89
= 1349 5
imp 2366 89
all 2367
imp 2368 89
= 399 5
imp 2370 89
all 2371
imp 2372 89
imp 2369 2373
imp 2365 2374
= 237 17
imp 2376 89
all 2377
imp 2378 89
= 237 5
imp 2380 89
all 2381
imp 2382 89
imp 113 2383
imp 2379 2384
all 2385
spec 130 6 846
spec 2386 375 2387
spec 2375 456 2388
mp 512 2389 846
spec 107 375 846
mp 2361 2390 2391
mp 1689 2357 2392
mp 2259 2393 846
intro 2394
intro 2395
gen 2396
gen 2397
mp 2278 846 2398
mp 2158 2399 846
intro 2400
mp 2280 2285 2401
intro 2402
mp 2283 2284 2403
intro 2404
mp 2228 2229 2405
intro 2406
mp 897 846 2407
* 1693 17
s 2409
= 378 2410
imp 2411 89
all 2412
imp 2413 89
* 1 2410
+ 2415 376
= 117 2416
imp 2417 89
all 2418
imp 2419 89
imp 2420 89
imp 2414 2421
imp 2422 89
= 237 2410
imp 2424 89
all 2425
imp 2426 89
+ 2415 132
= 117 2428
imp 2429 89
all 2430
imp 2431 89
imp 2432 89
imp 2427 2433
imp 2434 89
* 1805 117
s 2436
= 1996 2437
imp 2438 89
all 2439
imp 2440 89
* 1 2437
+ 2442 238
= 132 2443
imp 2444 89
all 2445
imp 2446 89
imp 2447 89
imp 2441 2448
imp 2449 89
= 7 2437
imp 2451 89
all 2452
imp 2453 89
+ 2442 5
= 132 2455
imp 2456 89
all 2457
imp 2458 89
imp 2459 89
imp 2454 2460
imp 2461 89
imp 2462 1971
imp 2450 2463
* 1908 132
s 2465
= 165 2466
imp 2467 89
all 2468
imp 2469 89
* 1 2466
+ 2471 17
= 238 2472
imp 2473 89
all 2474
imp 2475 89
imp 2476 89
imp 2470 2477
imp 2478 89
= 7 2466
imp 2480 89
all 2481
imp 2482 89
+ 2471 5
= 238 2484
imp 2485 89
all 2486
imp 2487 89
imp 2488 89
imp 2483 2489
imp 2490 89
imp 2491 109
imp 2479 2492
all 2493
= 165 2291
imp 2495 89
all 2496
imp 2497 89
+ 2296 17
= 375 2499
imp 2500 89
all 2501
imp 2502 89
imp 2503 89
imp 2498 2504
imp 2505 89
imp 2304 109
imp 2506 2507
all 2508
all 2509
= 461 327
imp 2511 89
all 2512
imp 2513 89
imp 2514 89
imp 325 2515
imp 2516 89
= 461 339
imp 2518 89
all 2519
imp 2520 89
imp 2521 89
imp 338 2522
imp 2523 89
imp 2524 109
imp 2517 2525
all 2526
all 2527
all 2528
spec 352 17 846
spec 2529 5 2530
spec 2510 236 2531
spec 2494 117 2532
spec 2464 1833 2533
mp 2435 2534 846
= 1996 239
imp 2536 89
all 2537
imp 2538 89
+ 456 1
= 2540 456
imp 2541 89
all 2542
imp 2543 89
* 456 117
s 2545
= 7 2546
imp 2547 89
all 2548
imp 2549 89
* 1 2546
+ 2551 5
= 132 2552
imp 2553 89
all 2554
imp 2555 89
imp 2556 89
imp 2550 2557
imp 2558 89
= 464 2437
imp 2560 89
all 2561
imp 2562 89
+ 2442 462
= 132 2564
imp 2565 89
all 2566
imp 2567 89
imp 2568 89
imp 2563 2569
imp 2570 89
imp 2559 2571
imp 2544 2572
imp 1689 2275
all 2574
spec 2575 132 846
spec 2573 1 2576
spec 97 236 846
mp 2539 2577 2578
mp 2158 2579 846
mp 2423 2535 2580
mp 2137 2408 2581
intro 2582
mp 2140 2182 2583
intro 2584
mp 2181 846 2585
intro 2586
gen 2587
mp 2160 2174 2588
intro 2589
dne 2590
intro 2591
mp 496 846 846
intro 2593
intro 2594
mp 498 846 2595
intro 2596
dne 2597
mp 496 2592 2598
intro 2599
mp 480 846 846
intro 2601
intro 2602
mp 498 846 2603
intro 2604
dne 2605
mp 480 2600 2606
intro 2607
mp 499 846 846
intro 2609
intro 2610
mp 501 846 2611
intro 2612
dne 2613
mp 499 2608 2614
intro 2615
mp 370 846 846
intro 2617
intro 2618
mp 501 846 2619
intro 2620
dne 2621
mp 370 2616 2622
intro 2623
mp 502 2624 846
mp 2143 846 2625
intro 2626
gen 2627
mp 504 846 2628
intro 2629
dne 2630
mp 2136 846 2631
intro 2632
gen 2633
mp 507 846 2634
intro 2635
dne 2636
intro 2637
gen 2638
gen 2639
gen 2640
mp 571 2135 2641
intro 2642
imp 314 89
all 2644
* 321 1
+ 2646 5
= 2647 17
imp 2648 89
all 2649
imp 2650 89
imp 2651 89
imp 338 2652
imp 2653 89
imp 2654 89
all 2655
imp 2656 89
* 181 5
spec 443 2658 846
spec 2657 17 2659
imp 346 89
all 2661
imp 2662 89
spec 2661 1 846
= 2647 238
imp 2665 89
all 2666
imp 2667 89
imp 2668 89
imp 338 2669
imp 2670 89
imp 2671 346
* 164 238
s 2673
= 7 2674
imp 2675 89
all 2676
imp 2677 89
* 2674 1
+ 2679 5
= 2680 375
imp 2681 89
all 2682
imp 2683 89
imp 2684 89
imp 2678 2685
imp 2686 89
* 1 2674
+ 2688 5
= 375 2689
imp 2690 89
all 2691
imp 2692 89
imp 2693 89
imp 2678 2694
imp 2695 89
imp 2687 2696
all 2697
= 307 461
imp 2699 89
all 2700
imp 2701 89
imp 2702 89
imp 296 2703
imp 2704 89
= 461 298
imp 2706 89
all 2707
imp 2708 89
imp 2709 89
imp 296 2710
imp 2711 89
imp 2705 2712
all 2713
all 2714
spec 448 117 846
spec 2715 17 2716
spec 2698 5 2717
spec 2672 1 2718
mp 314 2719 846
mp 305 2664 2720
intro 2721
mp 2663 846 2722
intro 2723
gen 2724
mp 2645 2660 2725
intro 2726
dne 2727
gen 2728
gen 2729
gen 2730
mp 455 2643 2731
intro 2732
mp 296 846 846
intro 2734
intro 2735
mp 313 846 2736
intro 2737
dne 2738
mp 296 846 2739
mp 311 846 846
intro 2741
intro 2742
mp 313 846 2743
intro 2744
dne 2745
spec 329 1 846
= 238 1
* 321 5
+ 2749 17
= 2750 42
= 2646 326
spec 66 292 846
spec 2752 1 2753
refl 307
law 2755
subst 2751 306 297 2754 2756
= 1 2750
subst 2758 307 132 846 2756
subst 2748 307 298 2757 2759
mp 299 2747 2760
intro 2761
mp 331 846 2762
intro 2763
gen 2764
mp 310 2746 2765
intro 2766
dne 2767
mp 302 2740 2768
intro 2769
intro 2770
gen 2771
gen 2772
gen 2773
gen 2774
mp 449 2733 2775
intro 2776
= 277 164
imp 2778 89
all 2779
imp 2780 89
imp 2781 89
imp 276 2782
imp 2783 89
imp 2784 89
all 2785
imp 2786 89
imp 442 2787
all 2788
= 7 164
imp 2790 89
all 2791
imp 2792 89
* 164 1
+ 2794 5
= 2795 0
imp 2796 89
all 2797
imp 2798 89
imp 2799 89
imp 2793 2800
imp 2801 89
imp 2802 89
all 2803
imp 2804 89
ind 442
+ 58 0
= 2807 0
imp 2808 89
all 2809
imp 2810 89
imp 2811 89
imp 431 2812
imp 2813 89
spec 2803 0 846
spec 431 1 846
mp 431 846 2816
* 181 0
+ 2818 0
= 2819 0
spec 2809 0 846
* 6 0
+ 2822 0
= 2823 1
mul0 181
law 2825
add0 2818
law 2827
subst 2824 2818 0 2826 2828
mp 2820 2821 2829
intro 2830
mp 2811 2817 2831
intro 2832
mp 2814 2815 2833
intro 2834
mp 2805 2806 2835
= 7 236
imp 2837 89
all 2838
imp 2839 89
+ 247 5
= 2841 259
imp 2842 89
all 2843
imp 2844 89
imp 2845 89
imp 2840 2846
imp 2847 89
imp 2848 89
all 2849
imp 2850 89
mp 436 846 846
intro 2852
intro 2853
mp 438 846 2854
intro 2855
dne 2856
= 7 239
imp 2858 89
all 2859
imp 2860 89
* 239 1
+ 2862 5
= 2863 236
imp 2864 89
all 2865
imp 2866 89
imp 2867 89
imp 2861 2868
imp 2869 89
imp 2870 89
all 2871
imp 2872 89
= 6 259
imp 2874 89
+ 379 1
= 2876 236
imp 2877 89
all 2878
imp 2879 89
+ 247 164
= 2881 259
imp 2882 89
all 2883
imp 2884 89
imp 2885 89
imp 2880 2886
imp 2887 89
spec 2871 6 846
= 165 236
imp 2890 89
all 2891
imp 2892 89
= 164 1
imp 2894 89
+ 2305 1
= 2896 5
imp 2897 89
all 2898
imp 2899 89
imp 2895 2900
imp 2373 2901
spec 203 6 846
spec 2902 259 2903
mp 2893 2904 846
mp 2875 2905 846
mp 2880 846 2906
+ 264 6
= 2908 164
spec 2883 1 846
+ 244 164
= 2911 1
s 277
+ 244 17
s 2914
= 2915 181
refl 2913
law 2917
subst 2916 277 17 846 2918
addS 264 5
law 2920
subst 2912 2913 164 2919 2921
mp 2909 2910 2922
intro 2923
mp 2885 2907 2924
intro 2925
mp 2888 2889 2926
intro 2927
mp 2873 846 2928
intro 2929
= 209 236
imp 2931 89
all 2932
imp 2933 89
+ 247 0
= 2935 259
imp 2936 89
all 2937
imp 2938 89
imp 2939 89
imp 2934 2940
imp 2941 89
spec 2871 0 846
spec 431 117 846
mp 2934 846 2944
* 259 181
+ 2946 0
= 2947 164
spec 2937 181 846
* 236 6
+ 2950 0
= 2951 1
+ 264 259
+ 244 236
= 2954 1
+ 64 1
+ 64 164
= 2956 2957
= 1 236
= 1 164
refl 6
law 2961
subst 2960 6 259 846 2962
refl 259
law 2964
subst 2959 259 6 2963 2965
+ 58 6
refl 2967
law 2968
subst 2958 6 259 2966 2969
subst 2955 2908 164 2922 2970
mulS 259 1
law 2972
add0 2946
law 2974
subst 2952 2946 2953 2973 2975
subst 2952 2953 164 2971 2976
mp 2948 2949 2977
intro 2978
mp 2939 2945 2979
intro 2980
mp 2942 2943 2981
intro 2982
mp 2873 846 2983
intro 2984
mp 2875 2930 2985
intro 2986
dne 2987
mp 2873 846 2988
intro 2989
gen 2990
mp 435 2857 2991
intro 2992
dne 2993
intro 2994
mp 276 846 846
intro 2996
intro 2997
mp 438 846 2998
intro 2999
dne 3000
mp 276 2995 3001
mp 2851 846 3002
intro 3003
gen 3004
mp 441 846 3005
intro 3006
dne 3007
intro 3008
gen 3009
mp 2789 2836 3010
gen 3011
mp 444 2777 3012
intro 3013
imp 102 431
spec 171 0 846
spec 3015 1 3016
spec 102 1 846
mp 102 3017 3018
gen 3019
mp 432 3014 3020
intro 3021
= 5 51
= 17 51
= 237 2231
imp 3025 89
all 3026
imp 3027 89
+ 2236 132
= 117 3029
imp 3030 89
all 3031
imp 3032 89
imp 3033 89
imp 3028 3034
imp 3035 89
= 7 2231
imp 3037 89
all 3038
imp 3039 89
+ 2236 5
= 117 3041
imp 3042 89
all 3043
imp 3044 89
imp 3045 89
imp 3040 3046
imp 3047 89
= 117 1
imp 3048 3049
imp 3036 3050
* 51 117
s 3052
= 165 3053
imp 3054 89
all 3055
imp 3056 89
* 1 3053
+ 3058 17
= 132 3059
imp 3060 89
all 3061
imp 3062 89
imp 3063 89
imp 3057 3064
imp 3065 89
= 7 3053
imp 3067 89
all 3068
imp 3069 89
+ 3058 5
= 132 3071
imp 3072 89
all 3073
imp 3074 89
imp 3075 89
imp 3070 3076
imp 3077 89
imp 3078 109
imp 3066 3079
all 3080
= 375 327
imp 3082 89
all 3083
imp 3084 89
imp 3085 89
imp 325 3086
imp 3087 89
= 375 339
imp 3089 89
all 3090
imp 3091 89
imp 3092 89
imp 338 3093
imp 3094 89
imp 3095 109
imp 3088 3096
all 3097
all 3098
all 3099
spec 352 5 846
spec 3100 1 3101
spec 350 0 3102
spec 3081 17 3103
spec 3051 51 3104
mp 411 3105 846
mp 370 3106 846
intro 3107
mp 411 846 846
intro 3109
intro 3110
mp 413 846 3111
intro 3112
dne 3113
mp 411 3108 3114
intro 3115
mp 398 846 846
intro 3117
intro 3118
mp 413 846 3119
intro 3120
dne 3121
mp 398 3116 3122
intro 3123
mp 414 846 846
intro 3125
intro 3126
mp 416 846 3127
intro 3128
dne 3129
mp 414 3124 3130
intro 3131
mp 416 846 2619
intro 3133
dne 3134
mp 370 3132 3135
intro 3136
mp 417 3137 846
mp 3024 846 3138
intro 3139
gen 3140
mp 419 846 3141
intro 3142
dne 3143
mp 3023 846 3144
intro 3145
gen 3146
mp 422 846 3147
intro 3148
dne 3149
intro 3150
gen 3151
gen 3152
mp 427 3022 3153
intro 3154
+ 2646 17
= 3156 238
imp 3157 89
all 3158
imp 3159 89
imp 3160 89
imp 325 3161
imp 3162 89
* 236 238
s 3164
= 399 3165
imp 3166 89
all 3167
imp 3168 89
* 3165 1
+ 3170 117
= 3171 375
imp 3172 89
all 3173
imp 3174 89
imp 3175 89
imp 3169 3176
imp 3177 89
= 7 3165
imp 3179 89
all 3180
imp 3181 89
+ 3170 5
= 3183 375
imp 3184 89
all 3185
imp 3186 89
imp 3187 89
imp 3182 3188
imp 3189 89
imp 3190 1780
imp 3178 3191
* 239 375
s 3193
= 165 3194
imp 3195 89
all 3196
imp 3197 89
* 3194 1
+ 3199 17
= 3200 461
imp 3201 89
all 3202
imp 3203 89
imp 3204 89
imp 3198 3205
imp 3206 89
= 7 3194
imp 3208 89
all 3209
imp 3210 89
+ 3199 5
= 3212 461
imp 3213 89
all 3214
imp 3215 89
imp 3216 89
imp 3211 3217
imp 3218 89
imp 3219 109
imp 3207 3220
all 3221
= 265 513
imp 3223 89
all 3224
imp 3225 89
imp 3226 89
imp 263 3227
imp 3228 89
= 277 513
imp 3230 89
all 3231
imp 3232 89
imp 3233 89
imp 276 3234
imp 3235 89
imp 3236 109
imp 3229 3237
all 3238
all 3239
spec 289 132 846
spec 3240 291 3241
spec 3222 5 3242
spec 3192 1 3243
* 1 3165
+ 3245 5
= 375 3246
imp 3247 89
all 3248
imp 3249 89
imp 3250 89
imp 3182 3251
imp 3252 89
imp 3253 3190
* 2324 1
+ 3255 5
= 3256 461
imp 3257 89
all 3258
imp 3259 89
imp 3260 89
imp 2328 3261
imp 3262 89
imp 2337 3263
all 3264
= 513 298
imp 3266 89
all 3267
imp 3268 89
imp 3269 89
imp 296 3270
imp 3271 89
= 307 513
imp 3273 89
all 3274
imp 3275 89
imp 3276 89
imp 296 3277
imp 3278 89
imp 3272 3279
all 3280
all 3281
spec 318 132 846
spec 3282 117 3283
spec 3265 17 3284
spec 3254 5 3285
mp 334 3286 846
mp 3163 3244 3287
spec 3254 1 3285
mp 346 3289 846
mp 2671 3288 3290
intro 3291
intro 3292
gen 3293
gen 3294
gen 3295
gen 3296
gen 3297
mp 353 3155 3298
intro 3299
mp 304 846 2736
intro 3301
dne 3302
mp 296 846 3303
mp 302 846 846
intro 3305
intro 3306
mp 304 846 3307
intro 3308
dne 3309
spec 3158 1 846
= 2750 1
refl 132
law 3313
subst 937 132 298 846 3314
subst 3312 298 132 3315 2757
mp 308 3311 3316
intro 3317
mp 3160 846 3318
intro 3319
gen 3320
mp 301 3310 3321
intro 3322
dne 3323
mp 311 3304 3324
intro 3325
intro 3326
gen 3327
gen 3328
gen 3329
gen 3330
mp 319 3300 3331
intro 3332
imp 249 89
all 3334
= 245 2914
+ 1 132
+ 1 117
= 3337 3338
= 132 117
imp 3339 3340
+ 1 238
= 3342 13
= 238 5
imp 3343 3344
all 3345
spec 46 117 846
spec 3346 17 3347
spec 3341 244 3348
+ 2144 132
= 3350 1
= 375 1
+ 2862 117
+ 2144 117
= 3353 3354
= 1 17
= 8 117
imp 3357 89
all 3358
imp 3359 89
imp 3360 1780
imp 126 3361
spec 207 5 846
spec 3362 1 3363
= 399 239
imp 3365 89
all 3366
imp 3367 89
= 237 456
imp 3369 89
all 3370
imp 3371 89
+ 533 117
= 3373 375
+ 2862 132
= 3375 375
imp 3376 192
imp 3374 3377
imp 3372 3378
= 1996 870
imp 3380 89
all 3381
imp 3382 89
+ 635 132
= 3384 461
* 456 1
+ 3386 238
= 3387 461
imp 3388 192
imp 3385 3389
imp 3383 3390
all 3391
= 2540 1212
imp 3393 89
all 3394
imp 3395 89
+ 871 238
= 3397 513
* 870 1
+ 3399 17
= 3400 513
imp 3401 192
imp 3398 3402
imp 3396 3403
all 3404
all 3405
= 237 1900
imp 3407 89
all 3408
imp 3409 89
+ 1213 117
= 3411 692
* 1212 1
+ 3413 17
= 3414 692
imp 3415 192
imp 3412 3416
imp 3410 3417
all 3418
all 3419
all 3420
= 245 615
= 248 615
imp 3423 192
imp 3422 3424
imp 243 3425
all 3426
all 3427
all 3428
all 3429
spec 257 238 846
spec 3430 132 3431
spec 3421 17 3432
spec 3406 117 3433
spec 3392 1 3434
spec 3379 5 3435
mp 3368 3436 846
mp 249 3437 846
mp 246 3438 846
mp 113 3364 3439
= 1996 456
imp 3441 89
all 3442
imp 3443 89
= 3350 375
= 3353 375
imp 3446 3360
imp 3445 3447
imp 3444 3448
= 2540 870
imp 3450 89
all 3451
imp 3452 89
+ 635 238
= 3454 461
+ 3386 132
= 3456 461
imp 3457 192
imp 3455 3458
imp 3453 3459
all 3460
+ 870 1
= 3462 1212
imp 3463 89
all 3464
imp 3465 89
+ 871 375
= 3467 513
imp 3468 3402
imp 3466 3469
all 3470
all 3471
spec 3421 117 3432
spec 3472 17 3473
spec 3461 5 3474
spec 3449 1 3475
mp 243 3476 846
mp 246 3477 846
mp 249 3478 846
mp 192 3440 3479
refl 5
law 3481
subst 3356 5 1 3480 3482
subst 1089 1 5 3483 1165
refl 2914
law 3485
subst 3355 5 1 3484 3486
= 1 3373
refl 248
law 3489
subst 3488 248 238 846 3490
subst 3352 248 2914 3487 3491
subst 3351 238 2914 3492 846
mp 3336 3349 3493
mp 1970 846 3494
intro 3495
gen 3496
mp 3335 846 3497
intro 3498
dne 3499
mp 37 846 3500
intro 3501
gen 3502
mp 268 846 3503
intro 3504
dne 3505
intro 3506
mp 281 846 846
intro 3508
intro 3509
mp 283 846 3510
intro 3511
dne 3512
mp 281 3507 3513
intro 3514
mp 283 846 2998
intro 3516
dne 3517
mp 276 3515 3518
intro 3519
mp 284 3520 846
intro 3521
mp 269 846 846
intro 3523
intro 3524
mp 271 846 3525
intro 3526
dne 3527
mp 269 3522 3528
intro 3529
mp 263 846 846
intro 3531
intro 3532
mp 271 846 3533
intro 3534
dne 3535
mp 263 3530 3536
intro 3537
mp 272 3538 846
intro 3539
intro 3540
gen 3541
gen 3542
gen 3543
gen 3544
mp 290 3333 3545
intro 3546
s 3350
+ 3548 1
= 3549 3350
imp 3550 89
all 3551
imp 3552 89
spec 177 245 846
+ 3373 1
= 3555 3350
imp 3556 89
all 3557
imp 3558 89
= 3549 3373
imp 3560 89
all 3561
imp 3562 89
+ 2545 238
s 3564
+ 3565 1
* 456 17
+ 3567 132
= 3566 3568
imp 3569 89
all 3570
imp 3571 89
+ 3568 1
= 3573 5
imp 3574 89
all 3575
imp 3576 89
= 3566 5
imp 3578 89
all 3579
imp 3580 89
imp 3577 3581
imp 3572 3582
* 870 132
+ 3584 375
s 3585
+ 3586 1
= 3587 17
imp 3588 89
all 3589
imp 3590 89
= 3587 5
imp 3592 89
all 3593
imp 3594 89
imp 113 3595
imp 3591 3596
all 3597
s 245
spec 130 3599 846
spec 3598 248 3600
spec 3583 245 3601
+ 2144 239
+ 3603 1
= 3604 3373
imp 3605 89
all 3606
imp 3607 89
= 3549 3603
imp 3609 89
all 3610
imp 3611 89
+ 2545 456
= 3566 3613
imp 3614 89
all 3615
imp 3616 89
+ 3613 1
= 3618 5
imp 3619 89
all 3620
imp 3621 89
imp 3622 3581
imp 3617 3623
spec 3598 2954 3600
spec 3624 248 3625
+ 2144 236
+ 3627 1
= 3628 3603
imp 3629 89
all 3630
imp 3631 89
= 3549 3627
imp 3633 89
all 3634
imp 3635 89
+ 2545 239
= 3566 3637
imp 3638 89
all 3639
imp 3640 89
+ 3637 1
= 3642 5
imp 3643 89
all 3644
imp 3645 89
imp 3646 3581
imp 3641 3647
+ 244 259
spec 3598 3649 3600
spec 3648 2954 3650
= 3599 3649
= 3548 1
imp 3653 3581
spec 115 3599 846
spec 3654 3649 3655
= 1 3627
addS 244 117
law 3658
refl 3649
law 3660
subst 3657 3649 3599 3659 3661
mp 3652 3656 3662
mp 3636 3651 3663
+ 2144 1
= 3665 2144
imp 3666 89
all 3667
imp 3668 89
+ 2545 1
= 3670 2545
imp 3671 89
all 3672
imp 3673 89
= 1996 5
imp 3675 89
all 3676
imp 3677 89
+ 2545 5
= 3642 3679
imp 3680 89
all 3681
imp 3682 89
imp 3678 3683
imp 3674 3684
+ 3584 1
= 3686 3584
imp 3687 89
all 3688
imp 3689 89
+ 3584 17
+ 3691 1
+ 3584 5
= 3692 3693
imp 3694 89
all 3695
imp 3696 89
imp 113 3697
imp 3690 3698
all 3699
* 1212 238
+ 3701 1
= 3702 117
imp 3703 89
all 3704
imp 3705 89
+ 3701 17
+ 3707 1
= 3708 140
imp 3709 89
all 3710
imp 3711 89
imp 113 3712
imp 3706 3713
all 3714
all 3715
spec 149 244 846
spec 3716 244 3717
spec 3700 259 3718
spec 3685 236 3719
spec 97 244 846
mp 3669 3720 3721
mp 243 3722 846
mp 3632 3664 3723
mp 3612 3626 3724
+ 533 1
= 3726 3373
imp 3727 89
all 3728
imp 3729 89
= 3604 533
imp 3731 89
all 3732
imp 3733 89
= 3618 3567
imp 3735 89
all 3736
imp 3737 89
+ 3567 1
= 3739 5
imp 3740 89
all 3741
imp 3742 89
imp 3743 3622
imp 3738 3744
+ 3584 870
+ 3746 1
= 3747 17
imp 3748 89
all 3749
imp 3750 89
= 3747 5
imp 3752 89
all 3753
imp 3754 89
imp 113 3755
imp 3751 3756
all 3757
spec 130 2954 846
spec 3758 247 3759
spec 3745 248 3760
* 239 164
+ 3762 1
= 3763 533
imp 3764 89
all 3765
imp 3766 89
= 3604 3762
imp 3768 89
all 3769
imp 3770 89
* 456 259
= 3618 3772
imp 3773 89
all 3774
imp 3775 89
+ 3772 1
= 3777 5
imp 3778 89
all 3779
imp 3780 89
imp 3781 3622
imp 3776 3782
spec 3758 2950 3759
spec 3783 247 3784
= 2954 2950
= 3603 1
imp 3787 3622
spec 115 2954 846
spec 3788 2950 3789
= 1 3762
mulS 236 5
law 3792
refl 2950
law 3794
subst 3791 2950 2954 3793 3795
mp 3786 3790 3796
mp 3771 3785 3797
= 3777 635
imp 3799 89
all 3800
imp 3801 89
imp 2373 3802
imp 2544 3803
= 3462 870
imp 3805 89
all 3806
imp 3807 89
* 870 17
+ 3809 1
= 3810 871
imp 3811 89
all 3812
imp 3813 89
imp 113 3814
imp 3808 3815
all 3816
+ 1212 1
= 3818 117
imp 3819 89
all 3820
imp 3821 89
* 1212 17
+ 3823 1
= 3824 153
imp 3825 89
all 3826
imp 3827 89
imp 113 3828
imp 3822 3829
all 3830
all 3831
spec 162 236 846
spec 3832 236 3833
spec 3817 6 3834
spec 3804 1 3835
mp 2539 3836 2578
mp 200 3837 846
mp 3767 3798 3838
mp 3734 3761 3839
= 248 248
spec 3728 17 846
mp 3841 3842 3490
intro 3843
mp 3730 3840 3844
mp 3608 3725 3845
mp 3563 3602 3846
= 248 245
= 3373 1
imp 3849 3577
spec 115 248 846
spec 3850 245 3851
= 1 3350
refl 245
law 3854
subst 3853 245 238 846 3855
subst 3849 238 245 3856 846
mp 3848 3852 3857
mp 3559 3847 3858
mp 3553 3554 3859
intro 3860
imp 192 89
spec 234 1 846
spec 233 5 3863
mp 3862 3864 846
mp 200 3861 3865
intro 3866
dne 3867
intro 3868
intro 3869
intro 3870
gen 3871
gen 3872
gen 3873
gen 3874
gen 3875
gen 3876
mp 258 3547 3877
intro 3878
imp 1089 89
spec 203 1 846
spec 202 5 3881
imp 126 89
imp 3883 3360
spec 194 5 846
spec 3884 1 3885
mp 188 3886 846
mp 192 3882 3887
imp 1780 126
spec 115 5 846
spec 3889 1 3890
subst 1089 1 5 846 1165
mp 109 3891 3892
mp 113 846 3893
intro 3894
mp 3880 3888 3895
intro 3896
gen 3897
gen 3898
mp 235 3879 3899
intro 3900
+ 153 1
= 3902 17
imp 3903 89
all 3904
imp 3905 89
= 118 153
imp 3907 89
all 3908
imp 3909 89
= 133 151
imp 3911 89
all 3912
imp 3913 89
= 152 5
imp 3915 89
all 3916
imp 3917 89
= 133 5
imp 3919 89
all 3920
imp 3921 89
imp 3918 3922
imp 3914 3923
= 602 17
imp 3925 89
all 3926
imp 3927 89
= 602 5
imp 3929 89
all 3930
imp 3931 89
imp 113 3932
imp 3928 3933
all 3934
spec 130 17 846
spec 3935 70 3936
spec 3924 5 3937
* 132 5
= 133 3939
imp 3940 89
all 3941
imp 3942 89
imp 213 3943
spec 219 17 846
spec 3944 1 3945
= 0 1
imp 3947 89
imp 3948 213
imp 102 3949
spec 203 0 846
spec 3950 1 3951
mp 102 3952 3018
refl 0
law 3954
subst 179 0 1 846 3955
mp 179 846 3956
intro 3957
mp 3948 3953 3958
mp 213 3946 3959
mp 3910 3938 3960
= 153 1
imp 3962 3918
spec 115 70 846
spec 3963 5 3964
mp 221 3965 846
mp 3906 3961 3966
intro 3967
* 17 0
mul0 17
law 3970
* 117 1
= 153 3972
refl 70
law 3974
subst 3973 1 0 846 3975
subst 3962 3969 0 3971 3976
= 1 153
subst 3978 70 5 846 3975
subst 1780 70 0 3977 3979
mp 802 846 3980
intro 3981
mp 180 3968 3982
mp 122 846 3983
intro 3984
gen 3985
mp 223 846 3986
intro 3987
dne 3988
intro 3989
intro 3990
gen 3991
gen 3992
mp 228 3901 3993
intro 3994
* 17 51
+ 3996 1
= 3997 69
imp 3998 89
all 3999
imp 4000 89
= 25 3996
imp 4002 89
all 4003
imp 4004 89
* 117 51
= 118 4006
imp 4007 89
all 4008
imp 4009 89
+ 4006 1
= 4011 5
imp 4012 89
all 4013
imp 4014 89
imp 4015 126
imp 4010 4016
= 133 17
imp 4018 89
all 4019
imp 4020 89
imp 113 3922
imp 4021 4022
all 4023
* 5 51
spec 130 5 846
spec 4024 4025 4026
spec 4017 59 4027
= 5 4025
spec 3889 4025 3890
= 1 3996
spec 53 5 846
refl 4025
law 4033
subst 4031 4025 5 4032 4034
mp 4029 4030 4035
mp 4005 4028 4036
= 25 17
imp 4038 89
all 4039
imp 4040 89
= 118 117
imp 4042 89
all 4043
imp 4044 89
= 4011 153
imp 4046 89
all 4047
imp 4048 89
imp 213 4049
imp 4045 4050
= 133 132
imp 4052 89
all 4053
imp 4054 89
= 152 3939
imp 4056 89
all 4057
imp 4058 89
imp 113 4059
imp 4055 4060
all 4061
= 602 117
imp 4063 89
all 4064
imp 4065 89
* 238 17
+ 4067 1
= 4068 153
imp 4069 89
all 4070
imp 4071 89
imp 113 4072
imp 4066 4073
all 4074
all 4075
spec 162 5 846
spec 4076 5 4077
spec 4062 51 4078
spec 4051 1 4079
spec 97 5 846
mp 4041 4080 4081
mp 213 4082 846
mp 4001 4037 4083
intro 4084
gen 4085
gen 4086
mp 220 3995 4087
intro 4088
= 165 17
imp 4090 89
all 4091
imp 4092 89
spec 177 5 846
= 399 17
imp 4095 89
all 4096
imp 4097 89
imp 113 2373
imp 4098 4099
spec 2386 1 2387
spec 4100 5 4101
imp 1780 89
imp 4103 2373
imp 126 4104
spec 203 5 846
spec 4105 1 4106
mp 113 4107 846
mp 196 4108 846
mp 200 4102 4109
mp 192 4110 846
mp 4093 4094 4111
intro 4112
dne 4113
intro 4114
intro 4115
gen 4116
gen 4117
mp 208 4089 4118
intro 4119
spec 186 1 846
mp 180 4121 846
= 237 117
imp 4123 89
all 4124
imp 4125 89
spec 4124 1 846
+ 236 5
= 4128 1
= 1 138
refl 140
law 4131
subst 4130 140 17 846 4132
subst 740 17 140 4133 1982
= 4128 133
subst 3356 5 181 846 3482
+ 51 3338
+ 117 181
+ 132 6
= 1 4139
= 4139 1
+ 117 209
+ 51 5
+ 132 4143
= 4144 1
+ 51 118
+ 132 5
+ 51 4147
= 4148 209
= 133 3337
spec 15 117 846
spec 4150 1 4151
refl 4146
law 4153
subst 4149 118 3338 4152 4154
+ 132 209
+ 51 133
= 4156 4157
+ 238 8
+ 5 602
= 4159 4160
all 4161
spec 34 117 846
spec 4162 51 4163
spec 4158 1 4164
subst 4145 4146 4137 4155 4165
= 4139 133
= 6 1
+ 1 51
spec 15 1 846
spec 14 51 4170
+ 5 51
= 1 4172
= 4172 1
+ 1 0
s 4175
+ 5 0
s 4177
= 4178 181
add0 1
law 4180
refl 4176
law 4182
subst 4179 4175 1 4181 4183
addS 1 0
law 4185
subst 4174 4176 181 4184 4186
refl 4169
law 4188
subst 4173 4169 181 4187 4189
subst 4168 4169 209 4171 4190
refl 4138
law 4192
subst 4167 181 209 4191 4193
subst 4141 4142 4137 4166 4194
subst 4140 4138 4137 4195 4193
+ 51 117
+ 4197 1
+ 51 132
+ 4199 5
= 4200 1
+ 4199 1
= 4202 4157
+ 4143 1
+ 51 8
= 4204 4205
all 4206
spec 23 51 846
spec 4207 117 4208
spec 4203 1 4209
subst 4201 4146 4137 4155 4210
= 4128 13
= 236 1
+ 117 51
spec 4150 51 4151
+ 132 51
= 1 4216
= 4216 1
+ 117 0
s 4219
+ 132 0
s 4221
= 4222 181
add0 117
law 4224
refl 4220
law 4226
subst 4223 4219 117 4225 4227
addS 117 0
law 4229
subst 4218 4220 259 4228 4230
refl 4214
law 4232
subst 4217 4214 259 4231 4233
subst 4213 4214 4197 4215 4234
refl 399
law 4236
subst 4212 259 4197 4235 4237
subst 4129 4198 4137 4211 4238
subst 4129 4137 4138 4196 4239
subst 4135 181 5 4136 4240
subst 4129 140 17 4134 4241
mp 4095 4127 4242
intro 4243
mp 4126 846 4244
intro 4245
gen 4246
mp 184 4122 4247
intro 4248
dne 4249
mp 4098 846 4250
intro 4251
= 117 118
subst 1089 1 0 846 1165
= 1 4219
+ 17 0
add0 17
law 4257
refl 4256
law 4259
subst 4255 4256 17 4258 4260
subst 4253 0 1 4254 4261
subst 3049 25 5 846 4262
mp 37 846 4263
intro 4264
dne 4265
mp 4098 846 4266
intro 4267
mp 180 4252 4268
intro 4269
dne 4270
mp 4098 846 4271
intro 4272
gen 4273
mp 112 846 4274
intro 4275
dne 4276
intro 4277
intro 4278
gen 4279
gen 4280
mp 204 4120 4281
intro 4282
imp 200 89
= 8 164
imp 4285 89
all 4286
imp 4287 89
imp 4284 4288
all 4289
imp 194 4290
all 4291
imp 102 89
= 8 0
imp 4294 89
all 4295
imp 4296 89
imp 4293 4297
all 4298
ind 194
mp 102 846 3018
intro 4301
dne 4302
intro 4303
gen 4304
mp 4299 4300 4305
= 25 259
imp 4307 89
all 4308
imp 4309 89
= 8 236
imp 4311 89
all 4312
imp 4313 89
spec 171 1 846
spec 170 17 4315
imp 3922 89
= 8 132
imp 4318 89
all 4319
imp 4320 89
imp 4317 4321
spec 4322 1 846
= 237 6
imp 4324 89
all 4325
imp 4326 89
imp 3922 4327
spec 171 17 846
spec 4328 1 4329
mp 126 4330 846
subst 2383 181 5 4136 4331
mp 4098 846 4332
intro 4333
mp 3883 4323 4334
mp 3360 4316 4335
subst 4314 181 5 4136 4336
mp 4310 846 4337
intro 4338
gen 4339
mp 184 4122 4340
intro 4341
dne 4342
mp 4288 846 4343
intro 4344
= 8 259
imp 4346 89
all 4347
imp 4348 89
spec 102 6 846
subst 4349 0 1 4254 4350
mp 4288 846 4351
intro 4352
mp 180 4345 4353
intro 4354
dne 4355
intro 4356
gen 4357
intro 4358
gen 4359
mp 4292 4306 4360
mp 195 4283 4361
intro 4362
= 181 0
imp 4364 89
= 6 181
imp 4366 89
all 4367
imp 4368 89
imp 4365 4369
imp 186 4370
all 4371
= 0 0
imp 4373 89
= 0 181
imp 4375 89
all 4376
imp 4377 89
imp 4374 4378
ind 186
mp 4373 846 3955
intro 4381
dne 4382
intro 4383
mp 4379 4380 4384
= 181 181
spec 4367 1 846
refl 181
law 4388
mp 4386 4387 4389
intro 4390
intro 4391
intro 4392
gen 4393
mp 4372 4385 4394
mp 187 4363 4395
intro 4396
nz 1
law 4398
+ 5 181
= 4400 4177
+ 1 6
= 4402 4175
= 6 0
imp 4403 4404
+ 1 164
= 4406 13
= 164 5
imp 4407 4408
all 4409
spec 46 181 846
spec 4410 0 4411
spec 4405 5 4412
+ 17 6
= 4414 1
+ 164 5
= 4416 1
= 1 4256
add0 5
law 4419
refl 4177
law 4421
subst 4418 4177 5 4420 4422
subst 4417 5 4177 4423 846
+ 51 13
= 1 4416
+ 51 17
+ 4427 5
= 4428 1
+ 51 18
= 4430 209
= 25 42
spec 15 5 846
spec 4432 1 4433
refl 4205
law 4435
subst 4431 8 13 4434 4436
+ 4427 1
+ 51 25
= 4438 4439
spec 4207 5 4208
spec 4440 1 4441
subst 4429 4205 4425 4437 4442
= 4416 13
spec 4432 51 4433
+ 17 51
= 1 4446
= 4446 1
s 4256
= 4449 181
refl 4178
law 4451
subst 4450 4177 5 4420 4452
addS 5 0
law 4454
subst 4448 4178 6 4453 4455
refl 4172
law 4457
subst 4447 4172 6 4456 4458
subst 2894 4172 4143 4445 4459
refl 7
law 4461
subst 4444 6 4143 4460 4462
subst 4417 4204 4425 4443 4463
subst 4426 7 4425 4464 4462
+ 5 209
+ 17 4143
= 4467 1
+ 17 209
= 4469 4439
+ 117 8
+ 5 118
= 4471 4472
all 4473
spec 34 5 846
spec 4474 51 4475
spec 4470 1 4476
subst 4468 4205 4425 4437 4477
= 4414 25
refl 4400
law 4480
subst 4479 181 209 4191 4481
subst 4415 4466 4425 4478 4482
subst 4415 4425 7 4465 4483
subst 4415 7 4177 4424 4484
mp 4401 4413 4485
mp 4364 4399 4486
mp 89 846 4487
intro 4488
gen 4489
mp 175 846 4490
intro 4491
dne 4492
intro 4493
gen 4494
mp 178 4397 4495
intro 4496
= 399 164
imp 4498 89
all 4499
imp 4500 89
spec 4499 1 846
+ 259 5
= 4503 181
= 1 140
refl 25
law 4506
subst 4505 25 5 846 4507
subst 3356 5 25 4508 3482
= 4503 1
+ 51 42
s 25
s 140
= 1 4513
= 4513 1
+ 42 51
+ 5 117
+ 4517 51
= 4518 1
+ 1 4427
= 4466 4205
spec 34 1 846
spec 33 51 4522
spec 4521 17 4523
+ 1 4446
+ 5 4214
= 4526 8
= 118 3338
spec 15 17 846
spec 4528 51 4529
refl 4525
law 4531
subst 4527 4446 4427 4530 4532
+ 4517 1
= 4534 4472
spec 23 1 846
spec 22 17 4536
spec 4535 51 4537
subst 4519 4525 4520 4533 4538
subst 4519 4520 4511 4524 4539
s 42
= 1 4518
+ 42 0
s 4543
+ 4517 0
s 4545
= 4546 181
add0 42
law 4548
refl 4544
law 4550
subst 4547 4543 42 4549 4551
addS 42 0
law 4553
subst 4519 4544 4541 4552 4554
refl 4516
law 4556
subst 4542 4516 4541 4555 4557
= 4513 181
spec 4528 1 4529
refl 4512
law 4561
subst 4559 25 42 4560 4562
subst 4515 4541 4516 4558 4563
subst 4515 4516 4511 4540 4564
subst 4514 4512 4511 4565 4562
+ 4197 5
= 4567 1
+ 51 140
= 4569 209
refl 4439
law 4571
subst 4570 25 42 4560 4572
= 4198 4146
spec 4207 17 4208
spec 4574 1 4575
subst 4568 4439 4511 4573 4576
= 4503 13
= 259 1
= 1 4214
= 4214 1
= 4220 181
refl 4449
law 4583
subst 4582 4256 17 4258 4584
addS 17 0
law 4586
subst 4581 4449 164 4585 4587
refl 4446
law 4589
subst 4580 4446 164 4588 4590
subst 4579 4446 4427 4530 4591
refl 165
law 4593
subst 4578 164 4427 4592 4594
subst 4510 4438 4511 4577 4595
subst 4510 4511 4512 4566 4596
subst 4504 25 5 4509 4597
mp 166 4502 4598
intro 4599
mp 4501 846 4600
intro 4601
gen 4602
mp 112 846 4603
intro 4604
dne 4605
intro 4606
gen 4607
gen 4608
mp 172 4497 4609
intro 4610
* 238 117
+ 4612 1
= 4613 151
imp 4614 89
all 4615
imp 4616 89
* 375 132
+ 4618 1
= 4619 4612
imp 4620 89
all 4621
imp 4622 89
* 5 117
+ 4624 780
+ 4612 4625
= 4626 151
spec 4621 4625 846
* 17 132
+ 4629 64
+ 4618 4630
= 4631 560
+ 238 5
+ 375 17
= 1 4634
refl 4633
law 4636
subst 4635 4633 132 846 4637
subst 937 132 4633 4638 3314
* 4634 5
+ 4629 4640
+ 4618 4641
* 4634 1
= 4642 4643
= 1 4147
refl 118
law 4646
subst 4645 118 17 846 4647
subst 740 17 118 4648 1982
= 4642 1
* 117 238
+ 4624 4651
+ 1833 4652
+ 64 4653
* 4633 118
* 4634 4147
= 1 4656
= 4656 1
+ 5 238
* 4659 3338
+ 17 375
+ 5 132
* 4661 4662
= 4663 1
+ 64 4624
+ 1833 4651
+ 4665 4666
+ 1459 4629
* 132 375
+ 376 4669
+ 4668 4670
= 4671 1
+ 4624 4666
+ 64 4673
+ 4629 4670
+ 1459 4675
+ 1459 1
= 4676 4677
+ 376 1
+ 4629 4679
+ 4629 1
+ 376 4681
= 4680 4682
+ 4651 8
+ 4651 1
+ 5 4685
= 4684 4686
all 4687
spec 34 4624 846
spec 4688 1833 4689
spec 4683 4651 4690
refl 4674
law 4692
subst 4678 4673 4653 4691 4693
+ 4668 1
+ 1459 4681
= 4695 4696
* 17 117
+ 4698 5
+ 4699 1
+ 4698 8
= 4700 4701
all 4702
spec 23 64 846
spec 4703 4624 4704
spec 4697 4666 4705
subst 4672 4674 4654 4694 4706
* 5 3338
* 238 3338
+ 4708 4709
* 17 4662
* 375 4662
+ 4711 4712
= 4713 1
+ 4665 4709
+ 4668 4712
= 4716 4695
= 4712 1
+ 675 4612
* 375 5
+ 4720 4618
= 4721 1
+ 1833 4612
+ 376 4618
= 4724 4679
= 995 1856
spec 66 238 846
spec 4726 117 4727
refl 4723
law 4729
subst 4725 4612 4651 4728 4730
+ 1 4618
= 4721 4732
spec 4726 1 4727
refl 4719
law 4735
subst 4733 675 1833 4734 4736
subst 4722 4723 4666 4731 4737
* 375 8
+ 4720 995
= 4739 4740
* 461 8
* 461 5
+ 4743 1314
= 4742 4744
all 4745
spec 74 238 846
spec 4746 1 4747
spec 4741 117 4748
subst 4718 4719 4666 4738 4749
refl 4715
law 4751
subst 4717 4709 4666 4750 4752
+ 1 4712
= 4713 4754
= 4711 1
+ 59 4624
+ 69 4629
+ 1 4629
= 4758 4759
= 70 662
spec 66 5 846
spec 4761 1 4762
refl 4757
law 4764
subst 4760 59 64 4763 4765
* 117 8
+ 153 3972
= 4767 4768
all 4769
spec 74 5 846
spec 4770 1 4771
spec 72 117 4772
subst 4756 4757 4665 4766 4773
refl 4710
law 4775
subst 4755 4708 4665 4774 4776
subst 4714 4715 4667 4753 4777
* 4661 1
+ 70 995
= 4779 4780
* 140 1
+ 3972 59
= 4782 4783
all 4784
spec 80 5 846
spec 4785 238 4786
spec 4781 3338 4787
subst 4664 4710 4667 4778 4788
subst 4664 4667 4654 4707 4789
* 4659 118
* 4661 4147
= 4792 4779
refl 4791
law 4794
subst 4793 118 3338 4152 4795
* 1 4147
= 4656 4797
+ 1 375
= 944 4799
spec 15 238 846
spec 4800 5 4801
refl 4655
law 4803
subst 4798 4633 4659 4802 4804
subst 4658 4791 4660 4796 4805
subst 4658 4660 4654 4790 4806
subst 4657 4655 4654 4807 4804
+ 1833 4624
+ 64 4809
+ 4651 4810
+ 376 4629
+ 1459 4812
+ 4669 4813
= 4814 1
+ 4651 4809
+ 64 4816
+ 4669 4812
+ 1459 4818
= 4819 4677
= 4818 1
+ 4651 4624
+ 1833 4822
+ 4669 4629
+ 376 4824
= 4825 4679
+ 4669 1
+ 1 4669
= 4827 4828
spec 15 4651 846
spec 4829 4624 4830
refl 4823
law 4832
subst 4826 4822 4652 4831 4833
+ 4669 4679
+ 376 4827
= 4835 4836
* 238 461
+ 4838 8
+ 4838 1
+ 5 4840
= 4839 4841
all 4842
spec 34 4651 846
spec 4843 1833 4844
spec 4837 4624 4845
subst 4821 4823 4653 4834 4846
refl 4817
law 4848
subst 4820 4816 4653 4847 4849
+ 4669 4677
+ 1459 4827
= 4851 4852
spec 4843 64 4844
spec 4853 4809 4854
subst 4815 4817 4654 4850 4855
* 4633 1
+ 4624 4857
+ 4651 4858
+ 4669 4641
= 4860 4827
= 4641 1
+ 64 1833
+ 4624 4863
+ 1459 376
+ 4629 4865
= 4866 1
+ 4624 1833
+ 64 4868
+ 4629 376
+ 1459 4870
= 4871 4677
= 4681 4759
spec 15 4624 846
spec 4873 1833 4874
refl 4869
law 4876
subst 4872 4868 4809 4875 4877
+ 4629 4677
= 4879 4696
spec 4688 64 4689
spec 4880 1833 4881
subst 4867 4869 4810 4878 4882
= 4641 4681
= 4640 1
* 4659 1
* 4661 5
= 4887 1
+ 59 675
+ 69 4720
= 4890 1
+ 64 675
+ 1459 4720
= 4893 4677
refl 4892
law 4895
subst 4894 675 1833 4734 4896
+ 1 4720
= 4890 4898
refl 4889
law 4900
subst 4899 59 64 4763 4901
subst 4891 4892 4863 4897 4902
spec 4781 1 4787
subst 4888 4889 4863 4903 4904
= 4640 64
refl 4857
law 4907
subst 4906 4633 4659 4802 4908
subst 4885 4886 4863 4905 4909
refl 4858
law 4911
subst 4884 4857 4863 4910 4912
subst 4862 4864 4810 4883 4913
refl 4859
law 4915
subst 4861 4858 4810 4914 4916
+ 1 4641
= 4642 4918
+ 4612 4858
refl 4920
law 4921
subst 4919 4612 4651 4728 4922
subst 4650 4859 4811 4917 4923
subst 4650 4811 4654 4856 4924
subst 4650 4654 4655 4808 4925
subst 4644 118 17 4649 4926
subst 4632 4633 132 4639 4927
mp 4627 4628 4928
intro 4929
mp 4623 846 4930
intro 4931
gen 4932
mp 121 846 4933
intro 4934
dne 4935
mp 4617 846 4936
intro 4937
gen 4938
mp 136 846 4939
intro 4940
dne 4941
intro 4942
intro 4943
gen 4944
gen 4945
gen 4946
gen 4947
mp 163 4611 4948
intro 4949
+ 238 117
+ 4951 1
= 4952 138
imp 4953 89
all 4954
imp 4955 89
+ 375 132
+ 4957 1
= 4958 4951
imp 4959 89
all 4960
imp 4961 89
+ 4951 8
= 4963 138
spec 4960 8 846
+ 4957 18
= 4966 3338
+ 4634 1
= 4966 4968
= 4966 1
+ 117 238
+ 5 4971
+ 1 4972
+ 4633 118
+ 4634 4147
= 1 4975
= 4975 1
+ 4659 3338
+ 4661 4662
= 4979 1
+ 1 4971
+ 5 4981
spec 4474 1 4475
spec 32 4971 4983
+ 238 3338
+ 5 4985
+ 375 4662
+ 17 4987
= 4988 25
= 4987 1
+ 1 4951
+ 5 4957
= 4992 8
spec 4800 117 4801
refl 4991
law 4995
subst 4993 4951 4971 4994 4996
+ 375 8
+ 5 944
= 4998 4999
+ 461 8
+ 5 1266
= 5001 5002
all 5003
spec 34 238 846
spec 5004 1 5005
spec 5000 117 5006
subst 4990 4991 4981 4997 5007
refl 4986
law 5009
subst 4989 4985 4981 5008 5010
+ 4661 1
+ 17 944
= 5012 5013
+ 140 1
= 5015 4471
all 5016
spec 23 5 846
spec 5017 238 5018
spec 5014 3338 5019
subst 4980 4986 4982 5011 5020
subst 4980 4982 4973 4984 5021
+ 4659 118
+ 4661 4147
= 5024 5012
refl 5023
law 5026
subst 5025 118 3338 4152 5027
+ 1 4147
= 4975 5029
refl 4974
law 5031
subst 5030 4633 4659 4802 5032
subst 4977 5023 4978 5028 5033
subst 4977 4978 4973 5022 5034
subst 4976 4974 4973 5035 5032
+ 4971 13
+ 132 375
+ 5 17
+ 5038 5039
= 5040 1
+ 1 4659
+ 117 5042
+ 5 4661
+ 132 5044
= 5045 1
+ 117 4659
+ 1 5047
+ 132 4661
+ 5 5049
= 5050 8
+ 132 25
+ 17 133
= 5052 5053
spec 4162 5 4163
spec 5054 238 5055
refl 5048
law 5057
subst 5051 5047 4972 5056 5058
+ 132 8
+ 5 133
= 5060 5061
spec 4162 1 4163
spec 5062 4659 5063
subst 5046 5048 4973 5059 5064
+ 238 13
+ 117 5066
+ 375 5039
+ 132 5068
= 5069 133
= 5068 1
+ 1 4633
+ 5 4634
= 5073 8
refl 5072
law 5075
subst 5074 4633 4659 4802 5076
spec 5000 5 5006
subst 5071 5072 5042 5077 5078
refl 5067
law 5080
subst 5070 5066 5042 5079 5081
+ 5038 1
+ 132 944
= 5083 5084
+ 4633 1
= 5086 4159
all 5087
spec 23 117 846
spec 5088 238 5089
spec 5085 13 5090
subst 5041 5067 5043 5082 5091
subst 5041 5043 4973 5065 5092
+ 4971 8
+ 5038 18
= 5095 5083
refl 5094
law 5097
subst 5096 8 13 4434 5098
+ 1 18
= 4966 5100
refl 4963
law 5102
subst 5101 4951 4971 4994 5103
subst 4970 5094 5037 5099 5104
subst 4970 5037 4973 5093 5105
subst 4970 4973 4974 5036 5106
subst 4969 118 17 4649 5107
subst 4967 4633 132 4639 5108
mp 4964 4965 5109
intro 5110
mp 4962 846 5111
intro 5112
gen 5113
mp 121 846 5114
intro 5115
dne 5116
mp 4956 846 5117
intro 5118
gen 5119
mp 136 846 5120
intro 5121
dne 5122
intro 5123
intro 5124
gen 5125
gen 5126
gen 5127
gen 5128
mp 150 4950 5129
intro 5130
= 5060 17
spec 4064 8 846
+ 238 18
= 5134 1
= 5134 13
+ 238 17
= 1 5137
refl 4147
law 5139
subst 5138 4147 117 846 5140
refl 117
law 5142
subst 853 117 4147 5141 5143
+ 1 4662
+ 4147 1
+ 5137 5
= 1 5147
= 5147 1
+ 4662 1
+ 17 238
+ 5151 5
= 5152 1
+ 5 3337
spec 32 132 4983
+ 17 4633
= 5156 25
= 602 3342
spec 15 132 846
spec 5158 1 5159
refl 5061
law 5161
subst 5157 133 3337 5160 5162
+ 5151 1
+ 17 602
= 5164 5165
spec 5017 132 5018
spec 5166 1 5167
subst 5153 5061 5154 5163 5168
subst 5153 5154 5145 5155 5169
= 5147 13
spec 5158 5 5159
refl 5146
law 5173
subst 5171 4147 4662 5172 5174
subst 5149 5150 5145 5170 5175
subst 5148 5146 5145 5176 5174
+ 132 13
+ 238 5039
= 5179 1
+ 5 5137
= 5181 8
refl 5029
law 5183
subst 5182 4147 4662 5172 5184
all 5000
spec 34 132 846
spec 5186 1 5187
spec 4161 5 5188
subst 5180 5029 5145 5185 5189
= 5134 602
refl 5060
law 5192
subst 5191 8 13 4434 5193
subst 5135 5178 5145 5190 5194
subst 5135 5145 5146 5177 5195
subst 5136 4147 117 5144 5196
subst 5135 118 17 4649 5197
mp 5132 5133 5198
intro 5199
mp 4066 846 5200
intro 5201
gen 5202
mp 121 846 5203
intro 5204
dne 5205
mp 4021 846 5206
intro 5207
gen 5208
mp 121 846 5209
intro 5210
dne 5211
intro 5212
intro 5213
gen 5214
gen 5215
gen 5216
mp 131 5131 5217
intro 5218
= 4177 1
spec 111 0 846
= 4256 1
subst 5222 5 1 846 4420
mp 5220 5221 5223
intro 5224
intro 5225
gen 5226
gen 5227
mp 116 5219 5228
intro 5229
= 4169 181
spec 105 51 846
= 1 6
subst 5233 181 209 4191 4389
subst 4174 209 181 5234 4171
mp 5231 5232 5235
intro 5236
gen 5237
mp 108 5230 5238
intro 5239
spec 100 1 846
spec 3 1 846
mp 3 5241 5242
intro 5243
gen 5244
mp 103 5240 5245
intro 5246
= 4175 1
spec 95 0 846
mp 5248 5249 4181
intro 5250
gen 5251
mp 98 5247 5252
intro 5253
spec 90 1 846
spec 56 1 846
mp 56 5255 5256
intro 5257
gen 5258
mp 93 5254 5259
intro 5260
* 69 181
* 5 181
* 17 5263
= 5262 5264
imp 84 5265
all 5266
* 59 0
* 1 0
* 5 5269
= 5268 5270
ind 84
* 69 0
= 5273 1
* 5 0
= 3969 70
= 1 5275
mul0 1
law 5278
refl 5269
law 5280
subst 5277 5269 0 5279 5281
refl 5275
law 5283
subst 5276 0 5269 5282 5284
= 1 3969
mul0 5
law 5287
subst 5286 5275 0 5288 5284
subst 3947 5275 5270 5285 5289
mul0 59
law 5291
subst 5274 0 5270 5290 5292
mp 5271 5272 5293
* 117 17
* 5295 6
= 5296 1
+ 82 69
* 5295 5
+ 5299 5295
= 5300 1
+ 83 69
* 117 69
+ 5303 5295
= 5304 1
+ 59 5
* 17 5306
+ 69 17
* 117 5308
= 5309 3972
* 17 6
= 1 5311
mulS 5 1
law 5313
refl 5263
law 5315
subst 5312 5263 5306 5314 5316
refl 5307
law 5318
subst 5310 5306 5263 5317 5319
= 1 5309
+ 69 1
* 117 5322
+ 5303 3972
= 5323 5324
* 132 8
+ 3939 780
= 5326 5327
all 5328
spec 74 17 846
spec 5329 59 5330
spec 5325 5 5331
subst 5321 5307 5302 5332 5319
subst 5305 5307 5264 5320 5333
+ 1 5295
= 5300 5335
refl 5298
law 5337
subst 5336 82 83 846 5338
subst 5301 5302 5264 5334 5339
mulS 69 1
law 5341
subst 5297 5298 5264 5340 5342
intro 5343
gen 5344
mp 5267 5294 5345
gen 5346
gen 5347
mp 87 5261 5348
intro 5349
+ 117 17
* 5351 5
= 5352 1
* 1 18
* 5 5351
= 5355 1
+ 662 64
+ 4624 1459
= 5358 1
+ 70 64
+ 153 1459
= 5361 3902
spec 66 1 846
spec 65 5 5363
refl 5360
law 5365
subst 5362 64 59 5364 5366
+ 1 1459
= 5358 5368
spec 65 17 5363
refl 5357
law 5371
subst 5369 662 70 5370 5372
subst 5359 5360 77 5367 5373
* 5 118
+ 4624 59
= 5375 5376
spec 74 1 846
spec 73 17 5378
spec 5377 5 5379
subst 5356 5357 77 5374 5380
* 5351 1
* 1 5351
= 5382 5383
spec 66 18 846
spec 5384 1 5385
subst 5353 5354 77 5381 5386
gen 5387
gen 5388
gen 5389
mp 81 5350 5390
intro 5391
* 17 4400
* 17 181
+ 69 5394
= 5393 5395
imp 72 5396
all 5397
* 5 4175
+ 59 5275
= 5399 5400
ind 72
* 17 4177
= 5403 1
= 69 1
+ 59 0
+ 69 0
= 5407 5322
refl 5406
law 5409
subst 5408 0 5275 5289 5410
= 1 5407
add0 59
law 5413
subst 5412 5406 59 5414 5410
subst 5405 5406 5400 5411 5415
= 5403 70
refl 5399
law 5418
subst 5417 4175 1 4181 5419
subst 5404 59 5400 5416 5420
mp 5401 5402 5421
* 117 4414
= 5423 1
* 17 9
s 18
* 117 5426
= 5427 1
+ 68 17
* 117 18
+ 5430 117
= 5431 1
+ 71 17
+ 5295 153
+ 5434 117
= 5435 1
+ 70 17
+ 69 5437
+ 153 117
+ 5295 5439
+ 5295 1
= 5440 5441
* 117 6
= 1 5443
mulS 17 1
law 5445
refl 5394
law 5447
subst 5444 5394 5437 5446 5448
refl 5438
law 5450
subst 5442 5437 5394 5449 5451
+ 5434 1
+ 5295 3902
= 5453 5454
* 132 117
+ 5456 5
+ 5457 1
+ 5456 8
= 5458 5459
all 5460
spec 23 69 846
spec 5461 70 5462
spec 5455 17 5463
subst 5436 5438 5395 5452 5464
= 5431 3338
refl 5429
law 5467
subst 5466 68 71 846 5468
subst 5432 5433 5395 5465 5469
mulS 17 8
law 5471
subst 5428 5429 5395 5470 5472
= 5423 3972
addS 5 1
law 5475
refl 5393
law 5477
subst 5474 4400 9 5476 5478
subst 5424 5425 5395 5473 5479
intro 5480
gen 5481
mp 5398 5422 5482
gen 5483
gen 5484
mp 75 5392 5485
intro 5486
= 5263 2658
imp 65 5488
all 5489
= 5269 48
ind 65
= 5275 1
* 0 5
= 1 5494
spec 49 1 846
refl 48
law 5497
subst 5495 48 0 5496 5498
subst 5493 0 48 5499 5279
mp 5491 5492 5500
= 5311 1
= 5308 1
+ 64 5
* 6 17
= 1 5505
spec 62 1 846
spec 61 5 5507
refl 2658
law 5509
subst 5506 2658 5504 5508 5510
= 5308 42
refl 5306
law 5513
subst 5512 59 64 846 5514
subst 5503 5504 2658 5511 5515
subst 5502 5306 2658 5516 5314
intro 5517
gen 5518
mp 5490 5501 5519
gen 5520
mp 67 5487 5521
intro 5522
* 6 181
+ 5263 181
= 5524 5525
imp 61 5526
all 5527
+ 5269 0
= 2818 5529
ind 61
= 2822 1
+ 5275 0
= 1 5533
add0 5269
law 5535
refl 5529
law 5537
subst 5534 5529 5269 5536 5538
subst 3947 5269 5529 5539 5282
subst 5532 0 5529 5540 2826
mp 5530 5531 5541
* 164 6
= 5543 1
* 164 5
+ 5545 164
= 5546 1
+ 60 6
+ 69 5
+ 5549 164
= 5550 1
+ 60 5
s 5552
+ 5549 17
s 5554
= 5555 1
+ 5306 1
s 5557
+ 5308 5
s 5559
= 5560 1
+ 5306 181
+ 5308 6
= 5563 4402
refl 5562
law 5565
subst 5564 5306 5263 5317 5566
= 1 5563
addS 5306 1
law 5569
subst 5568 5562 5558 5570 5566
subst 5561 5562 5525 5567 5571
= 5555 181
+ 5549 1
+ 5322 5
= 5574 5575
+ 5295 5
+ 5577 1
+ 5441 5
= 5578 5579
all 5580
spec 29 59 846
spec 5581 1 5582
spec 5576 5 5583
refl 5553
law 5585
subst 5573 5552 5557 5584 5586
subst 5556 5558 5525 5572 5587
addS 60 5
law 5589
subst 5551 5553 5525 5588 5590
= 5546 4406
subst 5592 58 60 846 2969
subst 5547 5548 5525 5591 5593
mulS 6 1
law 5595
subst 5544 2967 5525 5594 5596
intro 5597
gen 5598
mp 5528 5542 5599
gen 5600
mp 63 5523 5601
intro 5602
* 51 181
= 5604 181
imp 56 5605
all 5606
* 51 0
= 5608 0
ind 56
mul0 51
law 5611
mp 5609 5610 5612
* 51 6
= 5614 1
+ 55 51
+ 356 51
= 5617 1
+ 55 0
s 5619
+ 356 0
s 5621
= 5622 1
s 55
= 357 181
refl 5624
law 5626
subst 5625 55 1 846 5627
= 5622 181
add0 55
law 5630
refl 5620
law 5632
subst 5629 5619 55 5631 5633
subst 5623 5624 181 5628 5634
addS 55 0
law 5636
subst 5618 5620 181 5635 5637
mulS 51 1
law 5639
subst 5615 5616 181 5638 5640
intro 5641
gen 5642
mp 5607 5613 5643
mp 57 5603 5644
intro 5645
= 4025 1
+ 5269 1
+ 5275 5
= 5649 1
= 5649 13
refl 5648
law 5652
subst 5651 5269 0 5279 5653
subst 5650 2 1 5242 5654
mulS 1 0
law 5656
subst 5647 5648 1 5655 5657
gen 5658
mp 54 5646 5659
intro 5660
* 0 181
= 5662 0
imp 49 5663
all 5664
* 0 0
= 5666 0
ind 49
mul0 0
law 5669
mp 5667 5668 5670
* 0 6
= 5672 1
+ 48 0
+ 5494 0
= 5675 1
add0 48
law 5677
subst 5676 48 0 846 5678
mulS 0 1
law 5680
subst 5673 5674 0 5679 5681
intro 5682
gen 5683
mp 5665 5671 5684
mp 50 5661 5685
intro 5686
= 118 25
imp 5688 1970
= 133 8
= 132 5
imp 5690 5691
all 5692
spec 40 17 846
spec 5693 5 5694
spec 5689 1 5695
= 140 1
= 4517 1
spec 14 5 4170
subst 5698 13 8 5699 846
subst 5697 42 8 5700 4560
mp 36 5696 5701
intro 5702
gen 5703
gen 5704
gen 5705
mp 47 5687 5706
intro 5707
+ 17 181
= 5709 4400
imp 5710 37
imp 38 5711
all 5712
= 4177 4175
imp 5714 109
ind 38
subst 5222 4175 1 4181 846
subst 1780 4177 1 5717 4423
intro 5718
mp 5715 5716 5719
= 4512 9
inj 25 8
law 5722
+ 117 6
= 5724 1
subst 5725 4400 9 5476 846
= 1 5724
addS 17 1
law 5728
refl 5709
law 5730
subst 5727 5709 4512 5729 5731
subst 4515 5709 9 5726 5732
mp 5721 5723 5733
mp 36 846 5734
intro 5735
intro 5736
gen 5737
mp 5713 5720 5738
gen 5739
gen 5740
mp 41 5708 5741
intro 5742
+ 117 18
= 5744 1
+ 5351 5
= 5746 1
+ 5039 1
+ 17 117
+ 5749 1
+ 17 118
= 5750 5751
spec 5017 17 5018
spec 5752 1 5753
= 5746 13
spec 4528 5 4529
refl 19
law 5757
subst 5755 18 5039 5756 5758
subst 5747 5748 31 5754 5759
= 1 5746
+ 5351 1
+ 117 25
= 5762 5763
= 5146 5060
all 5765
spec 23 17 846
spec 5766 5 5767
spec 5764 1 5768
subst 5761 19 20 5769 5758
subst 5745 19 31 5760 5770
gen 5771
gen 5772
gen 5773
mp 35 5743 5774
intro 5775
+ 17 13
+ 140 17
= 1 5778
spec 5766 1 5767
spec 5016 5 5780
refl 26
law 5782
subst 5779 26 5777 5781 5783
= 5744 118
refl 20
law 5786
subst 5785 8 13 4434 5787
subst 5745 5777 26 5784 5788
subst 5747 20 26 5789 5769
gen 5790
gen 5791
gen 5792
mp 30 5776 5793
intro 5794
+ 18 181
+ 17 4400
= 5796 5797
imp 21 5798
all 5799
+ 8 0
+ 5 4175
= 5801 5802
ind 21
+ 18 0
= 5805 1
= 18 25
= 1 4177
refl 4175
law 5809
subst 5808 4175 1 4181 5810
refl 8
law 5812
subst 5807 1 4175 5811 5813
add0 8
law 5815
subst 5806 8 5802 5814 5816
mp 5803 5804 5817
+ 5351 6
= 5819 1
s 19
s 5746
= 5822 1
s 20
s 5744
= 5825 1
+ 17 9
+ 117 5426
= 5828 118
= 1 4414
subst 5830 4400 9 5476 4481
refl 5827
law 5832
subst 5829 9 4400 5831 5833
= 1 5828
addS 17 8
law 5836
subst 5835 5827 5824 5837 5833
subst 5826 5827 5797 5834 5838
= 5822 181
refl 5821
law 5841
subst 5840 19 20 846 5842
subst 5823 5824 5797 5839 5843
addS 18 1
law 5845
subst 5820 5821 5797 5844 5846
intro 5847
gen 5848
mp 5800 5818 5849
gen 5850
gen 5851
mp 24 5795 5852
intro 5853
+ 181 5
= 4400 5855
imp 14 5856
all 5857
= 4175 2
ind 14
+ 0 5
= 1 5861
refl 2
law 5863
subst 5862 2 1 5242 5864
subst 5220 1 2 5865 4181
mp 5859 5860 5866
= 5426 1
s 13
+ 6 17
= 1 5870
spec 11 1 846
spec 10 5 5872
refl 5855
law 5874
subst 5871 5855 5869 5873 5875
= 5426 181
refl 9
law 5878
subst 5877 8 13 846 5879
subst 5868 5869 5855 5876 5880
subst 4415 9 5855 5881 5476
intro 5882
gen 5883
mp 5858 5867 5884
gen 5885
mp 16 5854 5886
intro 5887
+ 6 181
s 4400
= 5889 5890
imp 10 5891
all 5892
+ 181 0
= 5894 4176
ind 10
+ 6 0
= 5897 1
subst 4366 1 4175 5811 4389
add0 181
law 5900
subst 5898 181 4176 5899 5901
mp 5895 5896 5902
+ 164 6
= 5904 1
s 7
s 4416
= 5907 1
s 9
s 5426
= 5910 181
refl 5909
law 5912
subst 5911 9 4400 5831 5913
= 5907 181
refl 5906
law 5916
subst 5915 7 9 846 5917
subst 5908 5909 5890 5914 5918
addS 6 1
law 5920
subst 5905 5906 5890 5919 5921
intro 5922
gen 5923
mp 5893 5903 5924
gen 5925
mp 12 5888 5926
intro 5927
+ 0 181
= 5929 181
imp 3 5930
all 5931
+ 0 0
= 5933 0
ind 3
add0 0
law 5936
mp 5934 5935 5937
+ 0 6
= 5939 1
s 2
s 5861
= 5942 181
refl 5941
law 5944
subst 5943 2 1 846 5945
addS 0 1
law 5947
subst 5940 5941 181 5946 5948
intro 5949
gen 5950
mp 5932 5938 5951
mp 4 5928 5952"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 9
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 9 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n0 = 0) → False) → (∀ n2 : Nat, (∀ n3 : Nat, ((((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1)))) → False)) → False) → ((∀ n4 : Nat, ((((((∀ n5 : Nat, (((n1 + n5) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n0 = 0) → (n2 = 0)) → (((((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n5 * n4) = n0) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n1) → False)) → False) → (((n0 = 0) → False) → (((∀ n5 : Nat, (((n1 * n5) = n4) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1)))) → False)) → False) → False) → (n2 = 0)) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n3 + n4) = n0) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n0 = 0) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (((((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n1)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1))))) → (∃ n4 : Nat, (((∃ n5 : Nat, ((n1 + n5) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n0 = 0) → (n2 = 0)) ∧ ((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)))))))) ∧ ((n5 * n4) = n0))) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n1)) → (((n0 = 0) → False) → ((∃ n5 : Nat, ((n1 * n5) = n4)) → False)))))))) ∧ ((((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n1)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1))))) → False) → (n2 = 0))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) → (∃ n4 : Nat, ((n3 + n4) = n0))))))))) :=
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
