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
v n4
= 8 9
imp 10 3
all 11
imp 12 3
* 0 7
v n5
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
v n3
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
v n2
* 7 40
+ 46 5
= 45 47
imp 48 3
all 49
imp 50 3
imp 51 3
imp 44 52
imp 53 3
s 45
+ 55 7
v n9
= 56 57
imp 58 3
all 59
imp 60 3
s 0
+ 62 7
* 55 34
s 64
= 63 65
imp 66 3
all 67
imp 68 3
* 7 65
+ 70 0
= 9 71
imp 72 3
all 73
imp 74 3
imp 75 3
imp 69 76
imp 77 3
v n10
* 0 79
s 80
+ 81 7
s 55
* 83 34
s 84
= 82 85
imp 86 3
all 87
imp 88 3
* 7 85
+ 90 80
= 9 91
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
s 34
+ 103 7
v n7
s 105
* 106 0
s 107
= 104 108
imp 109 3
all 110
imp 111 3
* 7 108
+ 113 34
= 45 114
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
v n6
= 134 135
imp 136 3
imp 133 137
imp 138 3
imp 139 3
all 140
imp 141 3
= 8 15
imp 143 3
all 144
imp 145 3
imp 37 3
* 15 7
= 148 0
imp 149 3
all 150
imp 151 3
imp 152 3
imp 147 153
imp 146 154
imp 155 3
imp 142 156
imp 157 3
imp 158 3
imp 38 159
imp 160 3
imp 161 3
imp 36 162
imp 163 3
imp 164 3
all 165
imp 166 3
imp 28 167
imp 28 3
= 45 1
imp 169 170
imp 171 3
imp 168 172
imp 173 3
= 56 105
imp 175 3
all 176
imp 177 3
v n8
* 0 179
s 180
+ 181 7
= 182 85
imp 183 3
all 184
imp 185 3
+ 90 180
= 9 187
imp 188 3
all 189
imp 190 3
imp 191 3
imp 186 192
imp 193 3
imp 78 194
imp 178 195
all 196
all 197
s 9
+ 199 7
s 15
* 201 0
s 202
= 200 203
imp 204 3
all 205
imp 206 3
* 7 203
+ 208 9
= 45 209
imp 210 3
all 211
imp 212 3
imp 213 3
imp 207 214
imp 215 3
imp 216 3
imp 198 217
imp 218 3
imp 219 3
imp 54 220
imp 221 3
imp 222 3
all 223
imp 224 3
imp 225 3
all 226
imp 227 3
= 7 1
imp 2 229
+ 5 7
= 231 45
imp 232 3
all 233
imp 234 3
= 63 34
imp 236 3
all 237
imp 238 3
* 45 0
+ 240 7
= 241 15
imp 242 3
imp 239 243
imp 244 3
imp 245 3
all 246
imp 247 3
imp 235 248
imp 249 3
imp 230 250
imp 251 3
= 231 0
imp 253 3
all 254
imp 255 3
imp 252 256
imp 228 257
imp 174 258
all 259
all 260
all 261
imp 4 262
all 263
all 264"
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
= 0 1
imp 1039 80
imp 1040 824
imp 93 1041
hyp
spec 197 0 1043
spec 1042 1 1044
spec 93 1 1043
mp 93 1045 1046
= 212 1
= 67 0
= 1 5
refl 1
law 1051
subst 1050 1 0 1043 1052
mul0 5
law 1054
subst 1049 0 1 1053 1055
= 1 66
= 56 349
imp 1058 80
all 1059
imp 1060 80
= 1 212
imp 714 1062
imp 1061 1063
all 1064
imp 1065 80
imp 648 1066
imp 1067 80
+ 349 1
= 1069 51
imp 1070 80
all 1071
imp 1072 80
imp 1073 727
= 349 0
imp 1075 727
= 156 590
imp 1077 80
all 1078
imp 1079 80
v n11
* 5 1081
s 1082
+ 1083 1
= 1084 355
imp 1085 80
all 1086
imp 1087 80
+ 360 1082
= 123 1089
imp 1090 80
all 1091
imp 1092 80
imp 1093 80
imp 1088 1094
imp 1095 80
imp 279 1096
imp 1080 1097
all 1098
all 1099
s 488
* 1101 5
s 1102
= 373 1103
imp 1104 80
all 1105
imp 1106 80
* 1 1103
+ 1108 108
= 17 1109
imp 1110 80
all 1111
imp 1112 80
imp 1113 80
imp 1107 1114
imp 1115 80
imp 1116 80
imp 1100 1117
imp 1118 80
imp 1119 80
imp 344 1120
imp 1121 80
imp 1122 80
all 1123
imp 1124 80
imp 1125 80
all 1126
imp 1127 80
= 61 436
imp 1129 80
imp 1128 1130
imp 1131 80
imp 1132 80
all 1133
imp 1134 80
= 329 349
imp 1136 80
all 1137
imp 1138 80
imp 1075 80
* 349 1
= 1141 5
imp 1142 80
all 1143
imp 1144 80
imp 1145 80
imp 1140 1146
imp 1139 1147
imp 1148 80
imp 1135 1149
imp 1150 80
imp 1151 80
imp 1076 1152
imp 1153 80
imp 1154 80
imp 1074 1155
imp 1156 80
imp 1157 80
all 1158
imp 1159 80
imp 1068 1160
imp 1068 80
imp 1162 584
imp 1163 80
imp 1161 1164
imp 1165 80
+ 213 1
= 1167 611
imp 1168 80
all 1169
imp 1170 80
+ 616 212
= 17 1172
imp 1173 80
all 1174
imp 1175 80
imp 1176 80
imp 1171 1177
imp 1178 80
imp 1179 80
imp 731 1180
imp 1181 80
imp 1182 80
imp 344 1183
imp 1184 80
imp 1185 80
all 1186
imp 1187 80
imp 1188 80
all 1189
imp 1190 80
= 883 349
imp 1192 80
imp 868 1193
imp 1194 80
imp 1195 80
all 1196
imp 1197 80
imp 864 1198
imp 1199 80
imp 882 1200
imp 1201 80
= 67 212
imp 1202 1203
imp 1191 1204
imp 1166 1205
= 56 436
imp 1207 80
all 1208
imp 1209 80
= 1 349
imp 714 1211
imp 1210 1212
all 1213
imp 1214 80
imp 1139 1215
imp 1216 80
+ 436 1
= 1218 51
imp 1219 80
all 1220
imp 1221 80
imp 1222 949
= 436 0
imp 1224 949
= 156 1081
imp 1226 80
all 1227
imp 1228 80
v n12
* 5 1230
s 1231
+ 1232 1
= 1233 355
imp 1234 80
all 1235
imp 1236 80
+ 360 1231
= 123 1238
imp 1239 80
all 1240
imp 1241 80
imp 1242 80
imp 1237 1243
imp 1244 80
imp 279 1245
imp 1229 1246
all 1247
all 1248
s 667
* 1250 5
s 1251
= 373 1252
imp 1253 80
all 1254
imp 1255 80
* 1 1252
+ 1257 108
= 17 1258
imp 1259 80
all 1260
imp 1261 80
imp 1262 80
imp 1256 1263
imp 1264 80
imp 1265 80
imp 1249 1266
imp 1267 80
imp 1268 80
imp 344 1269
imp 1270 80
imp 1271 80
all 1272
imp 1273 80
imp 1274 80
all 1275
imp 1276 80
= 61 488
imp 1278 80
imp 1277 1279
imp 1280 80
imp 1281 80
all 1282
imp 1283 80
= 329 436
imp 1285 80
all 1286
imp 1287 80
imp 1224 80
* 436 1
= 1290 5
imp 1291 80
all 1292
imp 1293 80
imp 1294 80
imp 1289 1295
imp 1288 1296
imp 1297 80
imp 1284 1298
imp 1299 80
imp 1300 80
imp 1225 1301
imp 1302 80
imp 1303 80
imp 1223 1304
imp 1305 80
imp 1306 80
all 1307
imp 1308 80
imp 1217 1309
imp 1217 80
imp 1311 727
imp 1312 80
imp 1310 1313
imp 1314 80
= 211 960
imp 1316 80
all 1317
imp 1318 80
+ 965 123
= 17 1320
imp 1321 80
all 1322
imp 1323 80
imp 1324 80
imp 1319 1325
imp 1326 80
imp 1327 80
imp 957 1328
imp 1329 80
imp 1330 80
imp 344 1331
imp 1332 80
imp 1333 80
all 1334
imp 1335 80
imp 1336 80
all 1337
imp 1338 80
= 905 436
imp 1340 80
imp 904 1341
imp 1342 80
imp 1343 80
all 1344
imp 1345 80
imp 918 1346
imp 1347 80
imp 1019 1348
imp 1349 80
imp 1350 1058
imp 1339 1351
imp 1315 1352
all 1353
= 56 488
imp 1355 80
all 1356
imp 1357 80
= 1 436
imp 714 1359
imp 1358 1360
all 1361
imp 1362 80
imp 1288 1363
imp 1364 80
+ 488 1
= 1366 51
imp 1367 80
all 1368
imp 1369 80
imp 1370 584
= 488 0
imp 1372 584
v n13
* 5 1374
s 1375
+ 1376 1
= 1377 355
imp 1378 80
all 1379
imp 1380 80
+ 360 1375
= 123 1382
imp 1383 80
all 1384
imp 1385 80
imp 1386 80
imp 1381 1387
imp 1388 80
imp 279 1389
imp 954 1390
all 1391
all 1392
imp 1393 974
imp 1394 80
imp 1395 80
imp 344 1396
imp 1397 80
imp 1398 80
all 1399
imp 1400 80
imp 1401 80
all 1402
imp 1403 80
= 61 667
imp 1405 80
imp 1404 1406
imp 1407 80
imp 1408 80
all 1409
imp 1410 80
= 329 488
imp 1412 80
all 1413
imp 1414 80
imp 1372 80
* 488 1
= 1417 5
imp 1418 80
all 1419
imp 1420 80
imp 1421 80
imp 1416 1422
imp 1415 1423
imp 1424 80
imp 1411 1425
imp 1426 80
imp 1427 80
imp 1373 1428
imp 1429 80
imp 1430 80
imp 1371 1431
imp 1432 80
imp 1433 80
all 1434
imp 1435 80
imp 1365 1436
imp 1365 80
imp 1438 582
imp 1439 80
imp 1437 1440
imp 1441 80
imp 487 1097
all 1443
all 1444
imp 1445 559
imp 1446 80
imp 1447 80
imp 344 1448
imp 1449 80
imp 1450 80
all 1451
imp 1452 80
imp 1453 80
all 1454
imp 1455 80
= 905 488
imp 1457 80
imp 904 1458
imp 1459 80
imp 1460 80
all 1461
imp 1462 80
imp 918 1463
imp 1464 80
imp 1019 1465
imp 1466 80
imp 1467 1207
imp 1456 1468
imp 1442 1469
all 1470
all 1471
= 667 0
imp 1473 584
= 61 590
imp 1475 80
imp 985 1476
imp 1477 80
imp 1478 80
all 1479
imp 1480 80
imp 1473 80
imp 1482 998
imp 648 1483
imp 1484 80
imp 1481 1485
imp 1486 80
imp 1487 80
imp 1474 1488
imp 1489 80
imp 1490 80
imp 948 1491
imp 1492 80
imp 1493 80
all 1494
imp 1495 80
imp 947 1496
imp 1497 1016
imp 1498 80
= 905 667
imp 1500 80
imp 904 1501
imp 1502 80
imp 1503 80
all 1504
imp 1505 80
imp 918 1506
imp 1507 80
imp 1019 1508
imp 1509 80
imp 1510 1355
imp 570 1511
imp 1499 1512
all 1513
all 1514
all 1515
spec 1037 123 1043
spec 1516 108 1517
spec 1472 17 1518
spec 1354 5 1519
spec 1206 1 1520
mp 1018 1521 1043
mp 570 1522 1043
mp 1030 1523 1043
refl 56
law 1525
subst 1057 56 123 1524 1526
subst 1048 56 0 1056 1527
mp 727 1043 1528
intro 1529
refl 0
law 1531
subst 178 0 1 1043 1532
mp 178 1530 1533
intro 1534
mp 1040 1047 1535
intro 1536
intro 1537
intro 1538
gen 1539
gen 1540
gen 1541
intro 1542
gen 1543
gen 1544
intro 1545
imp 1203 80
all 1547
imp 742 1061
imp 1166 1549
imp 1222 582
imp 1224 582
imp 589 1246
all 1553
all 1554
imp 1555 625
imp 1556 80
imp 1557 80
imp 344 1558
imp 1559 80
imp 1560 80
all 1561
imp 1562 80
imp 1563 80
all 1564
imp 1565 80
imp 1566 1279
imp 1567 80
imp 1568 80
all 1569
imp 1570 80
imp 1571 1298
imp 1572 80
imp 1573 80
imp 1552 1574
imp 1575 80
imp 1576 80
imp 1551 1577
imp 1578 80
imp 1579 80
all 1580
imp 1581 80
imp 1217 1582
imp 1311 777
imp 1584 80
imp 1583 1585
imp 1586 80
imp 785 606
all 1588
all 1589
imp 1590 803
imp 1591 80
imp 1592 80
imp 344 1593
imp 1594 80
imp 1595 80
all 1596
imp 1597 80
imp 1598 80
all 1599
imp 1600 80
imp 1601 1210
imp 1587 1602
all 1603
imp 1372 582
imp 742 1406
imp 1606 80
imp 1607 80
all 1608
imp 1609 80
imp 1416 760
imp 753 1611
imp 1612 80
imp 1610 1613
imp 1614 80
imp 1615 80
imp 1605 1616
imp 1617 80
imp 1618 80
imp 726 1619
imp 1620 80
imp 1621 80
all 1622
imp 1623 80
imp 721 1624
imp 1625 779
imp 1626 80
imp 814 1358
imp 1627 1628
all 1629
all 1630
spec 819 123 1043
spec 1631 108 1632
spec 1604 17 1633
spec 1550 5 1634
mp 1018 1635 1043
mp 570 1636 1043
= 66 212
* 108 1
= 1639 349
= 1 17
= 870 349
imp 1642 80
imp 868 1643
imp 1644 80
imp 1645 80
all 1646
imp 1647 80
imp 864 1648
imp 1649 80
imp 860 1650
imp 1651 80
= 402 123
imp 1653 80
all 1654
imp 1655 80
+ 831 1
= 1657 436
imp 1658 80
imp 840 1659
imp 1660 80
imp 1661 80
all 1662
imp 1663 80
imp 1656 1664
imp 1665 80
imp 585 1666
imp 1667 80
imp 584 178
= 842 436
imp 1670 80
imp 840 1671
imp 1672 80
imp 1673 80
all 1674
imp 1675 80
imp 1656 1676
imp 1677 80
imp 1669 1678
imp 1679 80
imp 1680 848
imp 1668 1681
imp 727 777
= 402 212
imp 1684 80
all 1685
imp 1686 80
= 7 349
imp 1688 80
all 1689
imp 1690 80
* 212 17
+ 1692 1
= 1693 488
imp 1694 80
imp 1691 1695
imp 1696 80
imp 1697 80
all 1698
imp 1699 80
imp 1687 1700
imp 1701 80
imp 1683 1702
imp 1703 80
imp 727 178
* 212 5
+ 1706 1
= 1707 488
imp 1708 80
imp 1691 1709
imp 1710 80
imp 1711 80
all 1712
imp 1713 80
imp 1687 1714
imp 1715 80
imp 1705 1716
imp 1717 80
imp 1718 100
imp 1704 1719
all 1720
= 870 667
imp 1722 80
imp 868 1723
imp 1724 80
imp 1725 80
all 1726
imp 1727 80
imp 864 1728
imp 1729 80
imp 860 1730
imp 1731 80
= 883 667
imp 1733 80
imp 868 1734
imp 1735 80
imp 1736 80
all 1737
imp 1738 80
imp 864 1739
imp 1740 80
imp 882 1741
imp 1742 80
imp 1743 100
imp 1732 1744
all 1745
all 1746
spec 899 212 1043
spec 1747 17 1748
spec 1721 5 1749
spec 1682 1 1750
mp 1652 1751 1043
+ 67 0
= 1753 212
imp 1754 80
imp 864 1755
imp 1756 80
imp 584 777
= 143 436
imp 1759 80
imp 840 1760
imp 1761 80
imp 1762 80
all 1763
imp 1764 80
imp 1656 1765
imp 1766 80
imp 1758 1767
imp 1768 80
imp 1195 1769
imp 1673 1704
all 1771
imp 1460 1732
all 1773
all 1774
spec 913 212 1043
spec 1775 17 1776
spec 1772 1 1777
spec 1770 0 1778
imp 985 824
imp 1315 1780
imp 1370 582
imp 589 1390
all 1783
all 1784
imp 1785 625
imp 1786 80
imp 1787 80
imp 344 1788
imp 1789 80
imp 1790 80
all 1791
imp 1792 80
imp 1793 80
all 1794
imp 1795 80
imp 1796 1406
imp 1797 80
imp 1798 80
all 1799
imp 1800 80
imp 1801 1425
imp 1802 80
imp 1803 80
imp 1605 1804
imp 1805 80
imp 1806 80
imp 1782 1807
imp 1808 80
imp 1809 80
all 1810
imp 1811 80
imp 1365 1812
imp 1438 777
imp 1814 80
imp 1813 1815
imp 1816 80
imp 785 1097
all 1818
all 1819
imp 1820 803
imp 1821 80
imp 1822 80
imp 344 1823
imp 1824 80
imp 1825 80
all 1826
imp 1827 80
imp 1828 80
all 1829
imp 1830 80
imp 1831 824
imp 1817 1832
all 1833
imp 1473 582
imp 742 1476
imp 1836 80
imp 1837 80
all 1838
imp 1839 80
imp 1482 760
imp 753 1841
imp 1842 80
imp 1840 1843
imp 1844 80
imp 1845 80
imp 1835 1846
imp 1847 80
imp 1848 80
imp 726 1849
imp 1850 80
imp 1851 80
all 1852
imp 1853 80
imp 721 1854
imp 1855 779
imp 1856 80
imp 1857 927
all 1858
all 1859
spec 935 212 1043
spec 1860 123 1861
spec 1834 108 1862
spec 1781 17 1863
mp 1166 1864 1043
mp 1191 1865 1043
mp 864 1043 1866
+ 144 0
= 1868 1
= 1 144
= 1639 535
spec 63 17 1043
spec 1871 1 1872
refl 67
law 1874
subst 1870 67 637 1873 1875
+ 637 0
add0 637
law 1878
+ 1 0
= 1868 1880
refl 1753
law 1882
subst 1881 67 637 1873 1883
subst 1869 1877 637 1879 1884
subst 1869 637 67 1876 1885
subst 1869 67 212 1043 1886
mp 1754 1867 1887
intro 1888
mp 1757 1779 1889
mp 1202 1752 1890
refl 5
law 1892
subst 1641 5 1 1891 1893
subst 1640 1 5 1894 1043
mp 1638 1043 1895
intro 1896
gen 1897
mp 1548 1637 1898
intro 1899
dne 1900
intro 1901
intro 1902
intro 1903
gen 1904
gen 1905
gen 1906
gen 1907
gen 1908
mp 1038 1546 1909
intro 1910
imp 348 452
all 1912
all 1913
imp 1914 386
imp 1915 80
imp 1916 80
imp 344 1917
imp 1918 80
imp 1919 80
all 1920
imp 1921 80
imp 1922 80
all 1923
imp 1924 80
imp 348 504
all 1926
all 1927
imp 1928 386
imp 1929 80
imp 1930 80
imp 344 1931
imp 1932 80
imp 1933 80
all 1934
imp 1935 80
imp 1936 80
all 1937
imp 1938 80
imp 1939 398
spec 400 17 1043
spec 1940 1 1941
= 156 212
imp 1943 80
all 1944
imp 1945 80
imp 1946 504
all 1947
all 1948
* 233 5
s 1950
= 211 1951
imp 1952 80
all 1953
imp 1954 80
* 1 1951
+ 1956 123
= 17 1957
imp 1958 80
all 1959
imp 1960 80
imp 1961 80
imp 1955 1962
imp 1963 80
imp 1964 80
imp 1949 1965
imp 1966 80
imp 1967 80
imp 344 1968
imp 1969 80
imp 1970 80
all 1971
imp 1972 80
imp 1973 80
all 1974
imp 1975 80
mp 778 1043 1043
intro 1977
intro 1978
mp 780 1043 1979
intro 1980
dne 1981
mp 776 1982 1043
subst 1976 5 0 1983 1043
mp 1925 1942 1984
subst 1050 1 51 1985 1052
spec 406 0 1043
subst 824 51 1 1986 1987
mp 824 1043 1988
intro 1989
imp 534 824
imp 785 683
all 1992
all 1993
imp 1994 803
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
imp 2005 824
all 2006
spec 930 17 1043
= 402 328
imp 2009 80
all 2010
imp 2011 80
= 329 5
imp 2013 80
all 2014
imp 2015 80
imp 2016 824
imp 2012 2017
imp 104 824
imp 918 2019
all 2020
spec 121 51 1043
spec 2021 328 2022
spec 2018 17 2023
spec 98 51 1043
mp 2012 2024 2025
mp 709 1043 1043
intro 2027
intro 2028
mp 720 1043 2029
intro 2030
dne 2031
mp 709 2026 2032
mp 864 2008 2033
spec 2007 5 2034
spec 1991 1 2035
mp 814 2036 1043
mp 824 1043 2037
intro 2038
mp 776 1990 2039
intro 2040
dne 2041
intro 2042
intro 2043
gen 2044
gen 2045
gen 2046
gen 2047
mp 936 1911 2048
intro 2049
imp 483 824
all 2051
imp 928 2052
all 2053
imp 397 824
all 2055
ind 928
imp 1925 398
spec 400 5 1043
spec 2058 1 2059
mp 397 2060 1043
subst 1050 1 51 2061 1052
spec 88 51 1043
subst 824 51 1 2062 2063
intro 2064
gen 2065
mp 2056 2057 2066
= 156 958
imp 2068 80
all 2069
imp 2070 80
imp 2071 504
all 2072
all 2073
s 213
* 2075 5
s 2076
= 373 2077
imp 2078 80
all 2079
imp 2080 80
* 1 2077
+ 2082 108
= 17 2083
imp 2084 80
all 2085
imp 2086 80
imp 2087 80
imp 2081 2088
imp 2089 80
imp 2090 80
imp 2074 2091
imp 2092 80
imp 2093 80
imp 344 2094
imp 2095 80
imp 2096 80
all 2097
imp 2098 80
imp 2099 80
all 2100
imp 2101 80
* 1 123
= 5 2103
imp 2104 80
imp 742 2105
imp 2106 80
imp 2107 80
all 2108
imp 2109 80
imp 2102 2110
imp 435 683
all 2112
all 2113
imp 2114 472
imp 2115 80
imp 2116 80
imp 344 2117
imp 2118 80
imp 2119 80
all 2120
imp 2121 80
imp 2122 80
all 2123
imp 2124 80
imp 487 606
all 2126
all 2127
imp 2128 523
imp 2129 80
imp 2130 80
imp 344 2131
imp 2132 80
imp 2133 80
all 2134
imp 2135 80
imp 2136 80
all 2137
imp 2138 80
* 1 212
= 5 2140
imp 2141 80
imp 2139 2142
imp 2143 80
imp 2144 80
all 2145
imp 2146 80
imp 2125 2147
all 2148
spec 545 17 1043
spec 2149 5 2150
spec 2111 1 2151
mp 483 2152 1043
mp 536 1043 1043
intro 2154
intro 2155
mp 538 1043 2156
intro 2157
dne 2158
subst 1641 5 535 2159 1893
spec 925 1 1043
spec 924 108 2161
imp 742 824
spec 2163 1 1043
mp 534 1043 1043
intro 2165
intro 2166
mp 538 1043 2167
intro 2168
dne 2169
mp 534 2164 2170
mp 824 2162 2171
mp 1656 2172 1043
subst 824 535 5 2160 2173
mp 918 1043 2174
intro 2175
gen 2176
mp 541 2153 2177
intro 2178
dne 2179
intro 2180
gen 2181
intro 2182
gen 2183
mp 2054 2067 2184
intro 2185
gen 2186
mp 931 2050 2187
intro 2188
* 51 51
+ 2190 1
= 2191 66
imp 2192 80
all 2193
imp 2194 80
= 402 2190
imp 2196 80
all 2197
imp 2198 80
= 2191 5
imp 2200 80
all 2201
imp 2202 80
imp 2203 824
imp 2199 2204
spec 2021 2190 2022
spec 2205 56 2206
= 51 2190
= 51 1
imp 2209 824
spec 106 51 1043
spec 2210 2190 2211
= 1 2190
spec 53 51 1043
refl 2190
law 2215
subst 2213 2190 51 2214 2216
mp 2208 2212 2217
mp 2199 2207 2218
= 2191 144
imp 2220 80
all 2221
imp 2222 80
imp 824 2223
imp 864 2224
* 51 17
+ 2226 1
= 2227 841
imp 2228 80
all 2229
imp 2230 80
imp 104 2231
imp 1656 2232
all 2233
= 2227 144
imp 2235 80
all 2236
imp 2237 80
imp 104 2238
imp 864 2239
all 2240
all 2241
spec 153 51 1043
spec 2242 5 2243
spec 2234 51 2244
spec 2225 1 2245
mp 918 2246 1043
mp 824 2247 1043
mp 2195 2219 2248
intro 2249
intro 2250
gen 2251
gen 2252
mp 926 2189 2253
intro 2254
= 0 17
imp 824 1040
spec 176 0 1043
spec 2257 17 2258
= 402 155
imp 2260 80
all 2261
imp 2262 80
imp 173 824
imp 2263 2264
spec 2021 180 2022
spec 2265 17 2266
imp 93 406
spec 162 0 1043
spec 2268 1 2269
mp 93 2270 1046
mp 406 2267 2271
mp 904 1043 1043
intro 2273
intro 2274
mp 908 1043 2275
intro 2276
dne 2277
mp 904 2272 2278
mp 864 2259 2279
refl 17
law 2281
subst 715 17 0 1043 2282
mp 2256 2280 2283
intro 2284
dne 2285
intro 2286
mp 860 1043 2287
spec 875 1 1043
mp 909 2289 1043
intro 2290
intro 2291
mp 878 2288 2292
intro 2293
intro 2294
gen 2295
gen 2296
gen 2297
gen 2298
mp 914 2255 2299
intro 2300
imp 582 80
mp 878 1043 1043
intro 2303
intro 2304
mp 880 1043 2305
intro 2306
dne 2307
imp 2256 80
= 2 108
imp 2310 80
all 2311
imp 2312 80
spec 1042 17 1044
spec 93 17 1043
mp 2313 2314 2315
subst 178 0 17 1043 1532
mp 582 1043 2317
intro 2318
mp 2309 2316 2319
mp 864 2308 2320
= 143 212
imp 2322 80
imp 840 2323
imp 2324 80
imp 2325 80
all 2326
imp 2327 80
imp 1656 2328
imp 2329 80
imp 1758 2330
mp 2329 1043 1043
intro 2332
intro 2333
mp 2331 1043 2334
intro 2335
dne 2336
= 0 108
imp 2338 80
= 2 123
imp 2340 80
all 2341
imp 2342 80
spec 1042 108 1044
spec 93 108 1043
mp 2343 2344 2345
subst 178 0 108 1043 1532
mp 584 1043 2347
intro 2348
mp 2339 2346 2349
mp 1656 2337 2350
= 108 17
imp 2352 174
+ 831 5
= 2354 212
imp 2355 80
imp 1946 2356
imp 2357 80
= 373 349
imp 2359 80
all 2360
imp 2361 80
* 212 123
+ 2363 17
= 2364 349
imp 2365 80
imp 2362 2366
imp 2367 80
* 212 108
+ 2369 1
= 2370 349
imp 2371 80
imp 1691 2372
imp 2373 80
= 123 108
imp 2375 849
imp 2376 80
imp 2374 2377
imp 2368 2378
= 211 436
imp 2380 80
all 2381
imp 2382 80
* 349 212
+ 2384 108
= 2385 436
imp 2386 80
imp 2383 2387
imp 2388 80
= 7 436
imp 2390 80
all 2391
imp 2392 80
* 349 5
+ 2394 1
= 2395 436
imp 2396 80
imp 2393 2397
imp 2398 80
= 212 5
= 108 1
imp 2401 80
imp 2400 2402
imp 2403 80
imp 2399 2404
imp 2389 2405
all 2406
= 373 488
imp 2408 80
all 2409
imp 2410 80
* 436 349
+ 2412 17
= 2413 488
imp 2414 80
imp 2411 2415
imp 2416 80
= 7 488
imp 2418 80
all 2419
imp 2420 80
* 436 5
+ 2422 1
= 2423 488
imp 2424 80
imp 2421 2425
imp 2426 80
= 349 5
imp 2428 849
imp 2429 80
imp 2427 2430
imp 2417 2431
all 2432
all 2433
= 373 667
imp 2435 80
all 2436
imp 2437 80
* 488 108
+ 2439 17
= 2440 667
imp 2441 80
imp 2438 2442
imp 2443 80
= 7 667
imp 2445 80
all 2446
imp 2447 80
* 488 5
+ 2449 1
= 2450 667
imp 2451 80
imp 2448 2452
imp 2453 80
imp 2454 851
imp 2444 2455
all 2456
all 2457
all 2458
= 832 590
imp 2460 80
imp 830 2461
imp 2462 80
= 842 590
imp 2464 80
imp 840 2465
imp 2466 80
imp 2467 851
imp 2463 2468
all 2469
all 2470
all 2471
all 2472
spec 858 212 1043
spec 2473 123 2474
spec 2459 108 2475
spec 2434 5 2476
spec 2407 17 2477
spec 2379 1 2478
mp 2358 2479 1043
mp 2325 2480 1043
mp 2352 1043 1043
intro 2482
intro 2483
mp 2353 2481 2484
intro 2485
dne 2486
intro 2487
mp 2322 1043 1043
intro 2489
intro 2490
mp 2324 1043 2491
intro 2492
dne 2493
mp 2322 2488 2494
intro 2495
mp 840 1043 1043
intro 2497
intro 2498
mp 2324 1043 2499
intro 2500
dne 2501
mp 840 2496 2502
intro 2503
mp 2325 2504 1043
mp 2352 1043 2505
intro 2506
gen 2507
mp 2327 2351 2508
intro 2509
dne 2510
intro 2511
mp 871 1043 1043
intro 2513
intro 2514
mp 873 1043 2515
intro 2516
dne 2517
mp 871 2512 2518
intro 2519
mp 868 1043 1043
intro 2521
intro 2522
mp 873 1043 2523
intro 2524
dne 2525
mp 868 2520 2526
intro 2527
mp 874 2528 1043
mp 37 1043 2529
intro 2530
gen 2531
mp 876 2321 2532
intro 2533
dne 2534
mp 100 1043 2535
intro 2536
mp 882 1043 1043
intro 2538
intro 2539
mp 893 1043 2540
intro 2541
dne 2542
mp 582 2543 1043
subst 1050 1 0 2544 1052
mp 860 1043 1043
intro 2546
intro 2547
mp 880 1043 2548
intro 2549
dne 2550
mp 582 2551 1043
subst 848 0 1 2545 2552
mp 100 1043 2553
intro 2554
mp 2302 2537 2555
intro 2556
dne 2557
intro 2558
intro 2559
gen 2560
gen 2561
gen 2562
gen 2563
mp 900 2301 2564
intro 2565
= 212 180
imp 2567 80
all 2568
spec 825 123 1043
= 402 233
imp 2571 80
all 2572
imp 2573 80
= 402 210
imp 2575 80
all 2576
imp 2577 80
= 211 5
imp 2579 80
all 2580
imp 2581 80
imp 2582 824
imp 2578 2583
spec 2021 155 2022
spec 2584 123 2585
spec 2268 17 2269
mp 2313 2587 2315
mp 2574 2586 2588
mp 830 1043 1043
intro 2590
intro 2591
mp 835 1043 2592
intro 2593
dne 2594
mp 830 2589 2595
mp 1687 2570 2596
= 123 17
imp 847 80
imp 2598 2599
imp 2600 80
= 211 6
imp 2602 80
all 2603
imp 2604 80
* 180 123
+ 2606 108
= 2607 349
imp 2608 80
imp 2605 2609
imp 2610 80
* 180 17
+ 2612 5
= 2613 349
imp 2614 80
imp 160 2615
imp 2616 80
= 109 212
imp 2618 80
all 2619
imp 2620 80
= 577 108
imp 2622 80
all 2623
imp 2624 80
= 1069 5
imp 2626 80
all 2627
imp 2628 80
= 8 349
imp 2630 80
all 2631
imp 2632 80
imp 2633 1048
imp 2629 2634
spec 201 123 1043
spec 2635 17 2636
= 373 155
imp 2638 80
all 2639
imp 2640 80
* 6 108
+ 2642 17
= 2643 436
+ 55 123
= 2645 436
= 8 123
imp 2647 80
all 2648
imp 2649 80
imp 2646 2650
imp 2644 2651
imp 2641 2652
= 211 233
imp 2654 80
all 2655
imp 2656 80
* 155 5
+ 2658 108
= 2659 488
* 155 1
+ 2661 212
= 2662 488
imp 2663 191
imp 2660 2664
imp 2657 2665
all 2666
= 1167 210
imp 2668 80
all 2669
imp 2670 80
+ 1950 123
= 2672 667
= 239 667
imp 2674 191
imp 2673 2675
imp 2671 2676
all 2677
all 2678
= 219 590
= 222 590
imp 2681 191
imp 2680 2682
imp 217 2683
all 2684
all 2685
all 2686
= 219 1081
= 222 1081
imp 2689 191
imp 2688 2690
imp 217 2691
all 2692
all 2693
all 2694
all 2695
spec 231 349 1043
spec 2696 1 2697
spec 2687 5 2698
spec 2679 108 2699
spec 2667 17 2700
spec 2653 123 2701
mp 160 2702 1043
mp 2614 2703 1043
mp 2608 2704 1043
mp 2625 2637 2705
= 1167 155
imp 2707 80
all 2708
imp 2709 80
* 6 212
+ 2711 123
= 2712 436
+ 55 17
= 2714 436
imp 2715 2633
imp 2713 2716
imp 2710 2717
+ 431 1
= 2719 233
imp 2720 80
all 2721
imp 2722 80
+ 2658 212
= 2724 488
+ 2661 108
= 2726 488
imp 2727 191
imp 2725 2728
imp 2723 2729
all 2730
+ 958 1
= 2732 210
imp 2733 80
all 2734
imp 2735 80
+ 1950 349
= 2737 667
imp 2738 2675
imp 2736 2739
all 2740
all 2741
spec 2687 108 2698
spec 2742 5 2743
spec 2731 123 2744
spec 2718 17 2745
mp 2605 2746 1043
mp 2608 2747 1043
mp 2614 2748 1043
mp 2621 2706 2749
mp 2598 1043 2750
+ 2606 5
= 2607 2752
+ 1 123
= 2754 42
imp 2755 2598
+ 1 212
= 2757 13
imp 2758 2400
all 2759
spec 46 108 1043
spec 2760 5 2761
spec 2756 2606 2762
= 2712 1
= 436 1
= 2643 2714
refl 123
law 2767
subst 1062 123 17 2750 2768
refl 2613
law 2770
subst 2766 17 123 2769 2771
= 1 2643
subst 2773 2613 349 1043 2771
subst 2765 2613 2752 2772 2774
subst 2764 349 2752 2775 1043
mp 2753 2763 2776
mp 847 2751 2777
intro 2778
intro 2779
mp 2614 1043 1043
intro 2781
intro 2782
mp 2616 1043 2783
intro 2784
dne 2785
mp 2614 2780 2786
intro 2787
mp 160 1043 1043
intro 2789
intro 2790
mp 2616 1043 2791
intro 2792
dne 2793
mp 160 2788 2794
intro 2795
= 373 5
imp 2797 80
all 2798
imp 2799 80
+ 535 17
= 2801 436
imp 2802 80
imp 2800 2803
imp 2804 80
subst 2805 212 180 1043 1043
mp 2617 2796 2806
intro 2807
mp 2608 1043 1043
intro 2809
intro 2810
mp 2610 1043 2811
intro 2812
dne 2813
mp 2608 2808 2814
intro 2815
mp 2605 1043 1043
intro 2817
intro 2818
mp 2610 1043 2819
intro 2820
dne 2821
mp 2605 2816 2822
intro 2823
= 1167 5
imp 2825 80
all 2826
imp 2827 80
+ 2140 123
= 2829 436
imp 2830 80
imp 2828 2831
imp 2832 80
subst 2833 212 180 1043 1043
mp 2611 2824 2834
mp 2601 1043 2835
intro 2836
gen 2837
mp 2569 2597 2838
intro 2839
dne 2840
intro 2841
intro 2842
gen 2843
gen 2844
gen 2845
gen 2846
gen 2847
gen 2848
mp 859 2566 2849
intro 2850
spec 185 1 1043
spec 2257 1 2258
mp 824 2853 1043
mp 1039 2854 1053
intro 2855
mp 179 2852 2856
intro 2857
gen 2858
mp 826 2851 2859
intro 2860
spec 83 108 1043
subst 940 51 1 1986 2862
mp 713 1043 2863
intro 2864
mp 775 1043 1043
intro 2866
intro 2867
mp 780 1043 2868
intro 2869
dne 2870
mp 721 2871 1043
imp 1548 80
spec 1547 1 1043
= 637 349
imp 2875 80
imp 985 2876
imp 2877 80
imp 2878 80
all 2879
imp 2880 80
imp 993 655
imp 648 2882
imp 2883 80
imp 2881 2884
imp 2885 80
imp 2886 80
imp 950 2887
imp 2888 80
imp 2889 80
imp 948 2890
imp 2891 80
imp 742 743
imp 2892 2893
= 637 436
imp 2895 80
imp 1128 2896
imp 2897 80
imp 2898 80
all 2899
imp 2900 80
= 1141 17
imp 2902 80
all 2903
imp 2904 80
imp 2905 80
imp 1140 2906
imp 1139 2907
imp 2908 80
imp 2901 2909
imp 2910 80
imp 2911 80
imp 1076 2912
imp 2913 80
imp 2914 80
imp 1074 2915
imp 2916 80
imp 985 986
imp 2917 2918
all 2919
= 637 488
imp 2921 80
imp 1566 2922
imp 2923 80
imp 2924 80
all 2925
imp 2926 80
= 1290 17
imp 2928 80
all 2929
imp 2930 80
imp 2931 80
imp 1289 2932
imp 1288 2933
imp 2934 80
imp 2927 2935
imp 2936 80
imp 2937 80
imp 1552 2938
imp 2939 80
imp 2940 80
imp 1551 2941
imp 2942 80
imp 1445 523
imp 2944 80
imp 2945 80
imp 344 2946
imp 2947 80
imp 2948 80
all 2949
imp 2950 80
imp 2951 80
all 2952
imp 2953 80
imp 2954 1129
imp 2943 2955
all 2956
all 2957
imp 1796 639
imp 2959 80
imp 2960 80
all 2961
imp 2962 80
= 1417 17
imp 2964 80
all 2965
imp 2966 80
imp 2967 80
imp 649 2968
imp 1415 2969
imp 2970 80
imp 2963 2971
imp 2972 80
imp 2973 80
imp 585 2974
imp 2975 80
imp 2976 80
imp 1782 2977
imp 2978 80
imp 487 1246
all 2980
all 2981
imp 2982 523
imp 2983 80
imp 2984 80
imp 344 2985
imp 2986 80
imp 2987 80
all 2988
imp 2989 80
imp 2990 80
all 2991
imp 2992 80
imp 2993 698
imp 2979 2994
all 2995
all 2996
all 2997
spec 704 108 1043
spec 2998 123 2999
spec 2958 17 3000
spec 2920 1 3001
spec 2894 5 3002
mp 771 3003 1043
mp 570 3004 1043
mp 710 2874 3005
intro 3006
mp 2873 1043 3007
intro 3008
gen 3009
mp 773 2872 3010
intro 3011
dne 3012
mp 713 1043 3013
intro 3014
mp 776 2865 3015
intro 3016
dne 3017
intro 3018
intro 3019
gen 3020
gen 3021
gen 3022
gen 3023
mp 820 2861 3024
intro 3025
* 5 17
= 3027 123
= 535 212
= 211 611
imp 3030 80
all 3031
imp 3032 80
+ 616 123
= 17 3034
imp 3035 80
all 3036
imp 3037 80
imp 3038 80
imp 3033 3039
imp 3040 80
imp 3041 80
imp 609 3042
imp 3043 80
imp 3044 80
imp 344 3045
imp 3046 80
imp 3047 80
all 3048
imp 3049 80
imp 3050 80
all 3051
imp 3052 80
imp 954 1097
all 3054
all 3055
imp 3056 1328
imp 3057 80
imp 3058 80
imp 344 3059
imp 3060 80
imp 3061 80
all 3062
imp 3063 80
imp 3064 80
all 3065
imp 3066 80
imp 3056 974
imp 3068 80
imp 3069 80
imp 344 3070
imp 3071 80
imp 3072 80
all 3073
imp 3074 80
imp 3075 80
all 3076
imp 3077 80
imp 3078 100
imp 3067 3079
imp 1080 1246
all 3081
all 3082
= 211 1103
imp 3084 80
all 3085
imp 3086 80
+ 1108 123
= 17 3088
imp 3089 80
all 3090
imp 3091 80
imp 3092 80
imp 3087 3093
imp 3094 80
imp 3095 80
imp 3083 3096
imp 3097 80
imp 3098 80
imp 344 3099
imp 3100 80
imp 3101 80
all 3102
imp 3103 80
imp 3104 80
all 3105
imp 3106 80
imp 3083 1117
imp 3108 80
imp 3109 80
imp 344 3110
imp 3111 80
imp 3112 80
all 3113
imp 3114 80
imp 3115 80
all 3116
imp 3117 80
imp 3118 100
imp 3107 3119
all 3120
imp 487 1390
all 3122
all 3123
imp 3124 559
imp 3125 80
imp 3126 80
imp 344 3127
imp 3128 80
imp 3129 80
all 3130
imp 3131 80
imp 3132 80
all 3133
imp 3134 80
imp 3124 523
imp 3136 80
imp 3137 80
imp 344 3138
imp 3139 80
imp 3140 80
all 3141
imp 3142 80
imp 3143 80
all 3144
imp 3145 80
imp 3146 100
imp 3135 3147
all 3148
all 3149
spec 575 212 1043
spec 3150 108 3151
spec 3121 1 3152
spec 3080 5 3153
mp 636 3154 1043
mp 3053 3155 1043
subst 3029 1 5 3156 1043
intro 3157
mp 638 1043 1043
intro 3159
intro 3160
mp 640 1043 3161
intro 3162
dne 3163
mp 638 3158 3164
intro 3165
mp 636 1043 1043
intro 3167
intro 3168
mp 640 1043 3169
intro 3170
dne 3171
mp 636 3166 3172
intro 3173
mp 641 3174 1043
mp 3028 1043 3175
intro 3176
gen 3177
mp 643 1043 3178
intro 3179
dne 3180
intro 3181
mp 657 1043 1043
intro 3183
intro 3184
mp 659 1043 3185
intro 3186
dne 3187
mp 657 3182 3188
intro 3189
mp 644 1043 1043
intro 3191
intro 3192
mp 659 1043 3193
intro 3194
dne 3195
mp 644 3190 3196
intro 3197
mp 660 1043 1043
intro 3199
intro 3200
mp 662 1043 3201
intro 3202
dne 3203
mp 660 3198 3204
intro 3205
mp 585 1043 1043
intro 3207
intro 3208
mp 662 1043 3209
intro 3210
dne 3211
mp 585 3206 3212
intro 3213
mp 663 1043 1043
intro 3215
intro 3216
mp 665 1043 3217
intro 3218
dne 3219
mp 663 3214 3220
intro 3221
mp 583 1043 1043
intro 3223
intro 3224
mp 665 1043 3225
intro 3226
dne 3227
mp 583 3222 3228
intro 3229
mp 666 3230 1043
intro 3231
intro 3232
gen 3233
gen 3234
gen 3235
gen 3236
gen 3237
mp 705 3026 3238
intro 3239
= 211 2077
imp 3241 80
all 3242
imp 3243 80
+ 2082 123
= 17 3245
imp 3246 80
all 3247
imp 3248 80
imp 3249 80
imp 3244 3250
imp 3251 80
imp 3252 80
imp 2074 3253
imp 3254 80
imp 3255 80
imp 344 3256
imp 3257 80
imp 3258 80
all 3259
imp 3260 80
imp 3261 80
all 3262
imp 3263 80
imp 2102 100
imp 3264 3265
all 3266
all 3267
imp 574 3268
all 3269
= 211 331
imp 3271 80
all 3272
imp 3273 80
+ 336 123
= 17 3275
imp 3276 80
all 3277
imp 3278 80
imp 3279 80
imp 3274 3280
imp 3281 80
imp 3282 80
imp 1914 3283
imp 3284 80
imp 3285 80
imp 344 3286
imp 3287 80
imp 3288 80
all 3289
imp 3290 80
imp 3291 80
all 3292
imp 3293 80
imp 1925 100
imp 3294 3295
all 3296
all 3297
ind 574
mp 1925 1942 1043
subst 1050 1 51 3300 1052
spec 1940 5 1941
mp 3294 3302 1043
subst 848 51 1 3301 3303
intro 3304
intro 3305
gen 3306
gen 3307
mp 3298 3299 3308
= 17 2103
imp 3310 80
imp 742 3311
imp 3312 80
imp 3313 80
all 3314
= 156 1101
imp 3316 80
all 3317
imp 3318 80
imp 3319 683
all 3320
all 3321
s 431
* 3323 5
s 3324
= 373 3325
imp 3326 80
all 3327
imp 3328 80
* 1 3325
+ 3330 108
= 17 3331
imp 3332 80
all 3333
imp 3334 80
imp 3335 80
imp 3329 3336
imp 3337 80
imp 3338 80
imp 3322 3339
imp 3340 80
imp 3341 80
imp 344 3342
imp 3343 80
imp 3344 80
all 3345
imp 3346 80
imp 3347 80
all 3348
imp 3349 80
imp 985 2142
imp 3351 80
imp 3352 80
all 3353
imp 3354 80
imp 3350 3355
imp 435 606
all 3357
all 3358
imp 3359 472
imp 3360 80
imp 3361 80
imp 344 3362
imp 3363 80
imp 3364 80
all 3365
imp 3366 80
imp 3367 80
all 3368
imp 3369 80
* 1 349
= 5 3371
imp 3372 80
imp 2954 3373
imp 3374 80
imp 3375 80
all 3376
imp 3377 80
imp 3370 3378
all 3379
spec 545 108 1043
spec 3380 17 3381
spec 3356 5 3382
mp 3264 3383 1043
= 17 2140
imp 3385 80
imp 985 3386
imp 3387 80
imp 3388 80
all 3389
= 211 3325
imp 3391 80
all 3392
imp 3393 80
+ 3330 123
= 17 3395
imp 3396 80
all 3397
imp 3398 80
imp 3399 80
imp 3394 3400
imp 3401 80
imp 3402 80
imp 3322 3403
imp 3404 80
imp 3405 80
imp 344 3406
imp 3407 80
imp 3408 80
all 3409
imp 3410 80
imp 3411 80
all 3412
imp 3413 80
= 156 1250
imp 3415 80
all 3416
imp 3417 80
imp 3418 606
all 3419
all 3420
s 958
* 3422 5
s 3423
= 373 3424
imp 3425 80
all 3426
imp 3427 80
* 1 3424
+ 3429 108
= 17 3430
imp 3431 80
all 3432
imp 3433 80
imp 3434 80
imp 3428 3435
imp 3436 80
imp 3437 80
imp 3421 3438
imp 3439 80
imp 3440 80
imp 344 3441
imp 3442 80
imp 3443 80
all 3444
imp 3445 80
imp 3446 80
all 3447
imp 3448 80
imp 1128 3373
imp 3450 80
imp 3451 80
all 3452
imp 3453 80
imp 3449 3454
imp 435 1097
all 3456
all 3457
imp 3458 472
imp 3459 80
imp 3460 80
imp 344 3461
imp 3462 80
imp 3463 80
all 3464
imp 3465 80
imp 3466 80
all 3467
imp 3468 80
* 1 436
= 5 3470
imp 3471 80
imp 2993 3472
imp 3473 80
imp 3474 80
all 3475
imp 3476 80
imp 3469 3477
all 3478
spec 545 123 1043
spec 3479 108 3480
spec 3455 5 3481
mp 3414 3482 1043
= 123 1
* 5 212
* 17 349
= 3486 1
mp 3385 1043 1043
intro 3488
intro 3489
mp 3387 1043 3490
intro 3491
dne 3492
subst 715 17 2140 3493 2282
= 3486 3371
= 1167 1103
imp 3496 80
all 3497
imp 3498 80
+ 1108 212
= 17 3500
imp 3501 80
all 3502
imp 3503 80
imp 3504 80
imp 3499 3505
imp 3506 80
imp 3507 80
imp 1100 3508
imp 3509 80
imp 3510 80
imp 344 3511
imp 3512 80
imp 3513 80
all 3514
imp 3515 80
imp 3516 80
all 3517
imp 3518 80
imp 1128 848
imp 3519 3520
= 211 1252
imp 3522 80
all 3523
imp 3524 80
+ 1257 123
= 17 3526
imp 3527 80
all 3528
imp 3529 80
imp 3530 80
imp 3525 3531
imp 3532 80
imp 3533 80
imp 1249 3534
imp 3535 80
imp 3536 80
imp 344 3537
imp 3538 80
imp 3539 80
all 3540
imp 3541 80
imp 3542 80
all 3543
imp 3544 80
imp 1277 100
imp 3545 3546
all 3547
spec 3548 5 1043
spec 3521 1 3549
= 108 3485
imp 3551 80
imp 1339 3552
mp 1339 1043 1043
intro 3554
intro 3555
mp 3553 1043 3556
intro 3557
dne 3558
mp 1339 3550 3559
mp 985 1043 1043
intro 3561
intro 3562
mp 3387 1043 3563
intro 3564
dne 3565
mp 985 3560 3566
refl 3485
law 3568
subst 3495 5 1 3567 3569
subst 3487 2140 17 3494 3570
mp 3551 1043 1043
intro 3572
intro 3573
mp 3553 1043 3574
intro 3575
dne 3576
subst 3484 3485 17 3571 3577
mp 2352 1043 3578
intro 3579
gen 3580
mp 3390 3483 3581
intro 3582
dne 3583
mp 37 1043 3584
intro 3585
gen 3586
mp 3315 3384 3587
intro 3588
dne 3589
intro 3590
intro 3591
gen 3592
gen 3593
intro 3594
gen 3595
mp 3270 3309 3596
gen 3597
mp 576 3240 3598
intro 3599
imp 3315 80
= 108 2140
imp 3602 80
imp 985 3603
imp 3604 80
imp 3605 80
all 3606
imp 3607 80
* 213 17
s 3609
= 7 3610
imp 3611 80
all 3612
imp 3613 80
* 1 3610
+ 3615 5
= 108 3616
imp 3617 80
all 3618
imp 3619 80
imp 3620 80
imp 3614 3621
imp 3622 80
imp 3623 80
all 3624
= 212 272
imp 3626 80
all 3627
imp 3628 80
imp 3629 80
imp 270 3630
imp 3631 80
imp 3632 80
all 3633
imp 3634 80
all 3635
spec 429 5 1043
spec 3636 1 3637
spec 427 108 3638
= 123 3371
imp 3640 80
imp 1128 3641
imp 3642 80
imp 3643 80
all 3644
imp 3645 80
spec 3644 1 1043
= 123 337
imp 3648 80
all 3649
imp 3650 80
imp 3651 80
imp 335 3652
imp 3653 80
= 349 272
imp 3655 80
all 3656
imp 3657 80
imp 3658 80
imp 270 3659
imp 3660 80
= 349 675
imp 3662 80
all 3663
imp 3664 80
imp 3665 80
imp 674 3666
imp 3667 80
imp 3661 3668
imp 589 3669
all 3670
all 3671
= 156 611
imp 3673 80
all 3674
imp 3675 80
+ 616 17
= 123 3677
imp 3678 80
all 3679
imp 3680 80
imp 3681 80
imp 3676 3682
imp 3683 80
imp 3684 80
imp 3672 3685
imp 3686 80
imp 3687 80
imp 3654 3688
imp 3689 80
imp 3690 80
all 3691
imp 3692 80
spec 983 17 1043
s 2226
= 329 3695
imp 3696 80
all 3697
imp 3698 80
* 1 3695
+ 3700 51
= 108 3701
imp 3702 80
all 3703
imp 3704 80
imp 3705 80
imp 3699 3706
imp 3707 80
* 155 123
s 3709
= 7 3710
imp 3711 80
all 3712
imp 3713 80
* 1 3710
+ 3715 5
= 212 3716
imp 3717 80
all 3718
imp 3719 80
imp 3720 80
imp 3714 3721
imp 3722 80
* 353 123
s 3724
= 491 3725
imp 3726 80
all 3727
imp 3728 80
* 1 3725
+ 3730 489
= 212 3731
imp 3732 80
all 3733
imp 3734 80
imp 3735 80
imp 3729 3736
imp 3737 80
imp 3723 3738
imp 487 3739
all 3740
all 3741
imp 3742 3624
imp 3743 80
imp 3744 80
imp 3708 3745
imp 3746 80
spec 3691 5 1043
mp 3708 1043 1043
= 373 1101
imp 3750 80
all 3751
imp 3752 80
* 233 212
s 3754
= 7 3755
imp 3756 80
all 3757
imp 3758 80
* 1 3755
+ 3760 5
= 349 3761
imp 3762 80
all 3763
imp 3764 80
imp 3765 80
imp 3759 3766
imp 3767 80
s 233
* 3769 212
s 3770
= 670 3771
imp 3772 80
all 3773
imp 3774 80
* 1 3771
+ 3776 668
= 349 3777
imp 3778 80
all 3779
imp 3780 80
imp 3781 80
imp 3775 3782
imp 3783 80
imp 3768 3784
imp 3753 3785
* 155 349
s 3787
= 7 3788
imp 3789 80
all 3790
imp 3791 80
* 1 3788
+ 3793 5
= 436 3794
imp 3795 80
all 3796
imp 3797 80
imp 3798 80
imp 3792 3799
imp 3800 80
* 353 349
s 3802
= 593 3803
imp 3804 80
all 3805
imp 3806 80
* 1 3803
+ 3808 591
= 436 3809
imp 3810 80
all 3811
imp 3812 80
imp 3813 80
imp 3807 3814
imp 3815 80
imp 3801 3816
imp 3418 3817
all 3818
spec 3819 5 1043
spec 3786 1 3820
= 1218 958
imp 3822 80
all 3823
imp 3824 80
= 1366 5
imp 3826 80
all 3827
imp 3828 80
imp 3829 2800
imp 2411 3830
= 211 17
imp 3832 80
all 3833
imp 3834 80
imp 104 2582
imp 3835 3836
all 3837
spec 121 6 1043
spec 3838 349 3839
spec 3831 431 3840
mp 487 3841 1043
spec 98 349 1043
mp 3825 3842 3843
mp 2071 3821 3844
mp 3723 3845 1043
intro 3846
intro 3847
gen 3848
gen 3849
mp 3742 1043 3850
mp 3623 3851 1043
intro 3852
mp 3744 3749 3853
intro 3854
mp 3747 3748 3855
intro 3856
mp 3693 3694 3857
intro 3858
mp 985 1043 3859
* 2075 17
s 3861
= 352 3862
imp 3863 80
all 3864
imp 3865 80
* 1 3862
+ 3867 350
= 108 3868
imp 3869 80
all 3870
imp 3871 80
imp 3872 80
imp 3866 3873
imp 3874 80
= 211 3862
imp 3876 80
all 3877
imp 3878 80
+ 3867 123
= 108 3880
imp 3881 80
all 3882
imp 3883 80
imp 3884 80
imp 3879 3885
imp 3886 80
* 3323 108
s 3888
= 1167 3889
imp 3890 80
all 3891
imp 3892 80
* 1 3889
+ 3894 212
= 123 3895
imp 3896 80
all 3897
imp 3898 80
imp 3899 80
imp 3893 3900
imp 3901 80
= 7 3889
imp 3903 80
all 3904
imp 3905 80
+ 3894 5
= 123 3907
imp 3908 80
all 3909
imp 3910 80
imp 3911 80
imp 3906 3912
imp 3913 80
imp 3914 3484
imp 3902 3915
* 3422 123
s 3917
= 156 3918
imp 3919 80
all 3920
imp 3921 80
* 1 3918
+ 3923 17
= 212 3924
imp 3925 80
all 3926
imp 3927 80
imp 3928 80
imp 3922 3929
imp 3930 80
= 7 3918
imp 3932 80
all 3933
imp 3934 80
+ 3923 5
= 212 3936
imp 3937 80
all 3938
imp 3939 80
imp 3940 80
imp 3935 3941
imp 3942 80
imp 3943 100
imp 3931 3944
all 3945
= 156 3755
imp 3947 80
all 3948
imp 3949 80
+ 3760 17
= 349 3951
imp 3952 80
all 3953
imp 3954 80
imp 3955 80
imp 3950 3956
imp 3957 80
imp 3768 100
imp 3958 3959
all 3960
all 3961
= 436 301
imp 3963 80
all 3964
imp 3965 80
imp 3966 80
imp 299 3967
imp 3968 80
= 436 313
imp 3970 80
all 3971
imp 3972 80
imp 3973 80
imp 312 3974
imp 3975 80
imp 3976 100
imp 3969 3977
all 3978
all 3979
all 3980
spec 326 17 1043
spec 3981 5 3982
spec 3962 210 3983
spec 3946 108 3984
spec 3916 2140 3985
mp 3887 3986 1043
= 1167 213
imp 3988 80
all 3989
imp 3990 80
= 2719 431
imp 3992 80
all 3993
imp 3994 80
* 431 108
s 3996
= 7 3997
imp 3998 80
all 3999
imp 4000 80
* 1 3997
+ 4002 5
= 123 4003
imp 4004 80
all 4005
imp 4006 80
imp 4007 80
imp 4001 4008
imp 4009 80
= 439 3889
imp 4011 80
all 4012
imp 4013 80
+ 3894 437
= 123 4015
imp 4016 80
all 4017
imp 4018 80
imp 4019 80
imp 4014 4020
imp 4021 80
imp 4010 4022
imp 3995 4023
imp 2071 3739
all 4025
spec 4026 123 1043
spec 4024 1 4027
spec 88 210 1043
mp 3991 4028 4029
mp 3623 4030 1043
mp 3875 3987 4031
mp 3602 3860 4032
intro 4033
mp 3605 3647 4034
intro 4035
mp 3646 1043 4036
intro 4037
gen 4038
mp 3625 3639 4039
intro 4040
dne 4041
intro 4042
mp 471 1043 1043
intro 4044
intro 4045
mp 473 1043 4046
intro 4047
dne 4048
mp 471 4043 4049
intro 4050
mp 455 1043 1043
intro 4052
intro 4053
mp 473 1043 4054
intro 4055
dne 4056
mp 455 4051 4057
intro 4058
mp 474 1043 1043
intro 4060
intro 4061
mp 476 1043 4062
intro 4063
dne 4064
mp 474 4059 4065
intro 4066
mp 344 1043 1043
intro 4068
intro 4069
mp 476 1043 4070
intro 4071
dne 4072
mp 344 4067 4073
intro 4074
mp 477 4075 1043
mp 3608 1043 4076
intro 4077
gen 4078
mp 479 1043 4079
intro 4080
dne 4081
mp 3601 1043 4082
intro 4083
gen 4084
mp 482 1043 4085
intro 4086
dne 4087
intro 4088
gen 4089
gen 4090
gen 4091
mp 546 3600 4092
intro 4093
imp 288 80
all 4095
* 295 1
+ 4097 5
= 4098 17
imp 4099 80
all 4100
imp 4101 80
imp 4102 80
imp 312 4103
imp 4104 80
imp 4105 80
all 4106
imp 4107 80
* 180 5
spec 418 4109 1043
spec 4108 17 4110
imp 320 80
all 4112
imp 4113 80
spec 4112 1 1043
= 4098 212
imp 4116 80
all 4117
imp 4118 80
imp 4119 80
imp 312 4120
imp 4121 80
imp 4122 320
* 155 212
s 4124
= 7 4125
imp 4126 80
all 4127
imp 4128 80
* 4125 1
+ 4130 5
= 4131 349
imp 4132 80
all 4133
imp 4134 80
imp 4135 80
imp 4129 4136
imp 4137 80
* 1 4125
+ 4139 5
= 349 4140
imp 4141 80
all 4142
imp 4143 80
imp 4144 80
imp 4129 4145
imp 4146 80
imp 4138 4147
all 4148
= 281 436
imp 4150 80
all 4151
imp 4152 80
imp 4153 80
imp 270 4154
imp 4155 80
= 436 272
imp 4157 80
all 4158
imp 4159 80
imp 4160 80
imp 270 4161
imp 4162 80
imp 4156 4163
all 4164
all 4165
spec 423 108 1043
spec 4166 17 4167
spec 4149 5 4168
spec 4123 1 4169
mp 288 4170 1043
mp 279 4115 4171
intro 4172
mp 4114 1043 4173
intro 4174
gen 4175
mp 4096 4111 4176
intro 4177
dne 4178
gen 4179
gen 4180
gen 4181
mp 430 4094 4182
intro 4183
mp 270 1043 1043
intro 4185
intro 4186
mp 287 1043 4187
intro 4188
dne 4189
mp 270 1043 4190
mp 285 1043 1043
intro 4192
intro 4193
mp 287 1043 4194
intro 4195
dne 4196
spec 303 1 1043
* 295 5
+ 4199 17
= 4200 42
= 4097 300
spec 63 266 1043
spec 4202 1 4203
refl 281
law 4205
subst 4201 280 271 4204 4206
= 1 4200
subst 4208 281 123 1043 4206
subst 1048 281 272 4207 4209
mp 273 4198 4210
intro 4211
mp 305 1043 4212
intro 4213
gen 4214
mp 284 4197 4215
intro 4216
dne 4217
mp 276 4191 4218
intro 4219
intro 4220
gen 4221
gen 4222
gen 4223
gen 4224
mp 424 4184 4225
intro 4226
= 251 155
imp 4228 80
all 4229
imp 4230 80
imp 4231 80
imp 250 4232
imp 4233 80
imp 4234 80
all 4235
imp 4236 80
imp 417 4237
all 4238
= 7 155
imp 4240 80
all 4241
imp 4242 80
+ 2661 5
= 4244 0
imp 4245 80
all 4246
imp 4247 80
imp 4248 80
imp 4243 4249
imp 4250 80
imp 4251 80
all 4252
imp 4253 80
ind 417
+ 55 0
= 4256 0
imp 4257 80
all 4258
imp 4259 80
imp 4260 80
imp 406 4261
imp 4262 80
spec 4252 0 1043
spec 406 1 1043
mp 406 1043 4265
* 180 0
+ 4267 0
= 4268 0
spec 4258 0 1043
* 6 0
+ 4271 0
= 4272 1
mul0 180
law 4274
add0 4267
law 4276
subst 4273 4267 0 4275 4277
mp 4269 4270 4278
intro 4279
mp 4260 4266 4280
intro 4281
mp 4263 4264 4282
intro 4283
mp 4254 4255 4284
= 7 210
imp 4286 80
all 4287
imp 4288 80
+ 221 5
= 4290 233
imp 4291 80
all 4292
imp 4293 80
imp 4294 80
imp 4289 4295
imp 4296 80
imp 4297 80
all 4298
imp 4299 80
mp 411 1043 1043
intro 4301
intro 4302
mp 413 1043 4303
intro 4304
dne 4305
= 7 213
imp 4307 80
all 4308
imp 4309 80
* 213 1
+ 4311 5
= 4312 210
imp 4313 80
all 4314
imp 4315 80
imp 4316 80
imp 4310 4317
imp 4318 80
imp 4319 80
all 4320
imp 4321 80
= 6 233
imp 4323 80
+ 353 1
= 4325 210
imp 4326 80
all 4327
imp 4328 80
+ 221 155
= 4330 233
imp 4331 80
all 4332
imp 4333 80
imp 4334 80
imp 4329 4335
imp 4336 80
spec 4320 6 1043
= 156 210
imp 4339 80
all 4340
imp 4341 80
= 155 1
imp 4343 80
+ 3769 1
= 4345 5
imp 4346 80
all 4347
imp 4348 80
imp 4344 4349
imp 2800 4350
spec 197 6 1043
spec 4351 233 4352
mp 4342 4353 1043
mp 4324 4354 1043
mp 4329 1043 4355
+ 238 6
= 4357 155
spec 4332 1 1043
+ 218 155
= 4360 1
s 251
+ 218 17
s 4363
= 4364 180
refl 4362
law 4366
subst 4365 251 17 1043 4367
addS 238 5
law 4369
subst 4361 4362 155 4368 4370
mp 4358 4359 4371
intro 4372
mp 4334 4356 4373
intro 4374
mp 4337 4338 4375
intro 4376
mp 4322 1043 4377
intro 4378
+ 221 0
= 4380 233
imp 4381 80
all 4382
imp 4383 80
imp 4384 80
imp 2578 4385
imp 4386 80
spec 4320 0 1043
spec 406 108 1043
mp 2578 1043 4389
* 233 180
+ 4391 0
= 4392 155
spec 4382 180 1043
* 210 6
+ 4395 0
= 4396 1
+ 238 233
+ 218 210
= 4399 1
+ 61 1
+ 61 155
= 4401 4402
= 1 210
= 1 155
refl 6
law 4406
subst 4405 6 233 1043 4407
refl 233
law 4409
subst 4404 233 6 4408 4410
+ 55 6
refl 4412
law 4413
subst 4403 6 233 4411 4414
subst 4400 4357 155 4371 4415
mulS 233 1
law 4417
add0 4391
law 4419
subst 4397 4391 4398 4418 4420
subst 4397 4398 155 4416 4421
mp 4393 4394 4422
intro 4423
mp 4384 4390 4424
intro 4425
mp 4387 4388 4426
intro 4427
mp 4322 1043 4428
intro 4429
mp 4324 4379 4430
intro 4431
dne 4432
mp 4322 1043 4433
intro 4434
gen 4435
mp 410 4306 4436
intro 4437
dne 4438
intro 4439
mp 250 1043 1043
intro 4441
intro 4442
mp 413 1043 4443
intro 4444
dne 4445
mp 250 4440 4446
mp 4300 1043 4447
intro 4448
gen 4449
mp 416 1043 4450
intro 4451
dne 4452
intro 4453
gen 4454
mp 4239 4285 4455
gen 4456
mp 419 4227 4457
intro 4458
gen 2271
mp 407 4459 4460
intro 4461
= 5 51
= 17 51
= 211 3695
imp 4465 80
all 4466
imp 4467 80
+ 3700 123
= 108 4469
imp 4470 80
all 4471
imp 4472 80
imp 4473 80
imp 4468 4474
imp 4475 80
= 7 3695
imp 4477 80
all 4478
imp 4479 80
+ 3700 5
= 108 4481
imp 4482 80
all 4483
imp 4484 80
imp 4485 80
imp 4480 4486
imp 4487 80
imp 4488 2401
imp 4476 4489
* 51 108
s 4491
= 156 4492
imp 4493 80
all 4494
imp 4495 80
* 1 4492
+ 4497 17
= 123 4498
imp 4499 80
all 4500
imp 4501 80
imp 4502 80
imp 4496 4503
imp 4504 80
= 7 4492
imp 4506 80
all 4507
imp 4508 80
+ 4497 5
= 123 4510
imp 4511 80
all 4512
imp 4513 80
imp 4514 80
imp 4509 4515
imp 4516 80
imp 4517 100
imp 4505 4518
all 4519
= 349 301
imp 4521 80
all 4522
imp 4523 80
imp 4524 80
imp 299 4525
imp 4526 80
= 349 313
imp 4528 80
all 4529
imp 4530 80
imp 4531 80
imp 312 4532
imp 4533 80
imp 4534 100
imp 4527 4535
all 4536
all 4537
all 4538
spec 326 5 1043
spec 4539 1 4540
spec 324 0 4541
spec 4520 17 4542
spec 4490 51 4543
mp 385 4544 1043
mp 344 4545 1043
intro 4546
mp 385 1043 1043
intro 4548
intro 4549
mp 387 1043 4550
intro 4551
dne 4552
mp 385 4547 4553
intro 4554
mp 372 1043 1043
intro 4556
intro 4557
mp 387 1043 4558
intro 4559
dne 4560
mp 372 4555 4561
intro 4562
mp 388 1043 1043
intro 4564
intro 4565
mp 390 1043 4566
intro 4567
dne 4568
mp 388 4563 4569
intro 4570
mp 390 1043 4070
intro 4572
dne 4573
mp 344 4571 4574
intro 4575
mp 391 4576 1043
mp 4464 1043 4577
intro 4578
gen 4579
mp 393 1043 4580
intro 4581
dne 4582
mp 4463 1043 4583
intro 4584
gen 4585
mp 396 1043 4586
intro 4587
dne 4588
intro 4589
gen 4590
gen 4591
mp 401 4462 4592
intro 4593
+ 4097 17
= 4595 212
imp 4596 80
all 4597
imp 4598 80
imp 4599 80
imp 299 4600
imp 4601 80
* 210 212
s 4603
= 373 4604
imp 4605 80
all 4606
imp 4607 80
* 4604 1
+ 4609 108
= 4610 349
imp 4611 80
all 4612
imp 4613 80
imp 4614 80
imp 4608 4615
imp 4616 80
= 7 4604
imp 4618 80
all 4619
imp 4620 80
+ 4609 5
= 4622 349
imp 4623 80
all 4624
imp 4625 80
imp 4626 80
imp 4621 4627
imp 4628 80
imp 4629 848
imp 4617 4630
* 213 349
s 4632
= 156 4633
imp 4634 80
all 4635
imp 4636 80
* 4633 1
+ 4638 17
= 4639 436
imp 4640 80
all 4641
imp 4642 80
imp 4643 80
imp 4637 4644
imp 4645 80
= 7 4633
imp 4647 80
all 4648
imp 4649 80
+ 4638 5
= 4651 436
imp 4652 80
all 4653
imp 4654 80
imp 4655 80
imp 4650 4656
imp 4657 80
imp 4658 100
imp 4646 4659
all 4660
= 239 488
imp 4662 80
all 4663
imp 4664 80
imp 4665 80
imp 237 4666
imp 4667 80
= 251 488
imp 4669 80
all 4670
imp 4671 80
imp 4672 80
imp 250 4673
imp 4674 80
imp 4675 100
imp 4668 4676
all 4677
all 4678
spec 263 123 1043
spec 4679 265 4680
spec 4661 5 4681
spec 4631 1 4682
* 1 4604
+ 4684 5
= 349 4685
imp 4686 80
all 4687
imp 4688 80
imp 4689 80
imp 4621 4690
imp 4691 80
imp 4692 4629
* 3788 1
+ 4694 5
= 4695 436
imp 4696 80
all 4697
imp 4698 80
imp 4699 80
imp 3792 4700
imp 4701 80
imp 3801 4702
all 4703
= 488 272
imp 4705 80
all 4706
imp 4707 80
imp 4708 80
imp 270 4709
imp 4710 80
= 281 488
imp 4712 80
all 4713
imp 4714 80
imp 4715 80
imp 270 4716
imp 4717 80
imp 4711 4718
all 4719
all 4720
spec 292 123 1043
spec 4721 108 4722
spec 4704 17 4723
spec 4693 5 4724
mp 308 4725 1043
mp 4602 4683 4726
spec 4693 1 4724
mp 320 4728 1043
mp 4122 4727 4729
intro 4730
intro 4731
gen 4732
gen 4733
gen 4734
gen 4735
gen 4736
mp 327 4594 4737
intro 4738
mp 278 1043 4187
intro 4740
dne 4741
mp 270 1043 4742
mp 276 1043 1043
intro 4744
intro 4745
mp 278 1043 4746
intro 4747
dne 4748
spec 4597 1 1043
= 4200 1
subst 1062 123 272 1043 2768
subst 4751 272 123 4752 4207
mp 282 4750 4753
intro 4754
mp 4599 1043 4755
intro 4756
gen 4757
mp 275 4749 4758
intro 4759
dne 4760
mp 285 4743 4761
intro 4762
intro 4763
gen 4764
gen 4765
gen 4766
gen 4767
mp 293 4739 4768
intro 4769
imp 223 80
all 4771
= 219 4363
+ 1 108
= 2754 4774
imp 4775 2375
spec 2760 17 2761
spec 4776 218 4777
+ 3609 123
= 4779 1
= 349 1
+ 4311 108
+ 3609 108
= 4782 4783
= 8 108
imp 4785 80
all 4786
imp 4787 80
imp 4788 848
imp 117 4789
spec 201 5 1043
spec 4790 1 4791
= 373 213
imp 4793 80
all 4794
imp 4795 80
= 211 431
imp 4797 80
all 4798
imp 4799 80
+ 508 108
= 4801 349
+ 4311 123
= 4803 349
imp 4804 191
imp 4802 4805
imp 4800 4806
= 1167 958
imp 4808 80
all 4809
imp 4810 80
+ 610 123
= 4812 436
* 431 1
+ 4814 212
= 4815 436
imp 4816 191
imp 4813 4817
imp 4811 4818
all 4819
= 2719 1101
imp 4821 80
all 4822
imp 4823 80
+ 959 212
= 4825 488
* 958 1
+ 4827 17
= 4828 488
imp 4829 191
imp 4826 4830
imp 4824 4831
all 4832
all 4833
= 211 1250
imp 4835 80
all 4836
imp 4837 80
+ 1102 108
= 4839 667
* 1101 1
+ 4841 17
= 4842 667
imp 4843 191
imp 4840 4844
imp 4838 4845
all 4846
all 4847
all 4848
all 2687
spec 231 212 1043
spec 4850 123 4851
spec 4849 17 4852
spec 4834 108 4853
spec 4820 1 4854
spec 4807 5 4855
mp 4796 4856 1043
mp 223 4857 1043
mp 220 4858 1043
mp 104 4792 4859
= 1167 431
imp 4861 80
all 4862
imp 4863 80
= 4779 349
= 4782 349
imp 4866 4788
imp 4865 4867
imp 4864 4868
= 2719 958
imp 4870 80
all 4871
imp 4872 80
+ 610 212
= 4874 436
+ 4814 123
= 4876 436
imp 4877 191
imp 4875 4878
imp 4873 4879
all 4880
= 2732 1101
imp 4882 80
all 4883
imp 4884 80
+ 959 349
= 4886 488
imp 4887 4830
imp 4885 4888
all 4889
all 4890
spec 4849 108 4852
spec 4891 17 4892
spec 4881 5 4893
spec 4869 1 4894
mp 217 4895 1043
mp 220 4896 1043
mp 223 4897 1043
mp 191 4860 4898
subst 1641 5 1 4899 1893
subst 1050 1 5 4900 1052
refl 4363
law 4902
subst 4784 5 1 4901 4903
= 1 4801
refl 222
law 4906
subst 4905 222 212 1043 4907
subst 4781 222 4363 4904 4908
subst 4780 212 4363 4909 1043
mp 4773 4778 4910
mp 2352 1043 4911
intro 4912
gen 4913
mp 4772 1043 4914
intro 4915
dne 4916
mp 37 1043 4917
intro 4918
gen 4919
mp 242 1043 4920
intro 4921
dne 4922
intro 4923
mp 255 1043 1043
intro 4925
intro 4926
mp 257 1043 4927
intro 4928
dne 4929
mp 255 4924 4930
intro 4931
mp 257 1043 4443
intro 4933
dne 4934
mp 250 4932 4935
intro 4936
mp 258 4937 1043
intro 4938
mp 243 1043 1043
intro 4940
intro 4941
mp 245 1043 4942
intro 4943
dne 4944
mp 243 4939 4945
intro 4946
mp 237 1043 1043
intro 4948
intro 4949
mp 245 1043 4950
intro 4951
dne 4952
mp 237 4947 4953
intro 4954
mp 246 4955 1043
intro 4956
intro 4957
gen 4958
gen 4959
gen 4960
gen 4961
mp 264 4770 4962
intro 4963
s 4779
+ 4965 1
= 4966 4779
imp 4967 80
all 4968
imp 4969 80
spec 168 219 1043
+ 4801 1
= 4972 4779
imp 4973 80
all 4974
imp 4975 80
= 4966 4801
imp 4977 80
all 4978
imp 4979 80
+ 3996 212
s 4981
+ 4982 1
* 431 17
+ 4984 123
= 4983 4985
imp 4986 80
all 4987
imp 4988 80
+ 4985 1
= 4990 5
imp 4991 80
all 4992
imp 4993 80
= 4983 5
imp 4995 80
all 4996
imp 4997 80
imp 4994 4998
imp 4989 4999
* 958 123
+ 5001 349
s 5002
+ 5003 1
= 5004 17
imp 5005 80
all 5006
imp 5007 80
= 5004 5
imp 5009 80
all 5010
imp 5011 80
imp 104 5012
imp 5008 5013
all 5014
s 219
spec 121 5016 1043
spec 5015 222 5017
spec 5000 219 5018
+ 3609 213
+ 5020 1
= 5021 4801
imp 5022 80
all 5023
imp 5024 80
= 4966 5020
imp 5026 80
all 5027
imp 5028 80
+ 3996 431
= 4983 5030
imp 5031 80
all 5032
imp 5033 80
+ 5030 1
= 5035 5
imp 5036 80
all 5037
imp 5038 80
imp 5039 4998
imp 5034 5040
spec 5015 4399 5017
spec 5041 222 5042
+ 3609 210
+ 5044 1
= 5045 5020
imp 5046 80
all 5047
imp 5048 80
= 4966 5044
imp 5050 80
all 5051
imp 5052 80
+ 3996 213
= 4983 5054
imp 5055 80
all 5056
imp 5057 80
+ 5054 1
= 5059 5
imp 5060 80
all 5061
imp 5062 80
imp 5063 4998
imp 5058 5064
+ 218 233
spec 5015 5066 5017
spec 5065 4399 5067
= 5016 5066
= 4965 1
imp 5070 4998
spec 106 5016 1043
spec 5071 5066 5072
= 1 5044
addS 218 108
law 5075
refl 5066
law 5077
subst 5074 5066 5016 5076 5078
mp 5069 5073 5079
mp 5053 5068 5080
+ 3609 1
= 5082 3609
imp 5083 80
all 5084
imp 5085 80
+ 3996 1
= 5087 3996
imp 5088 80
all 5089
imp 5090 80
+ 3996 5
= 5059 5092
imp 5093 80
all 5094
imp 5095 80
imp 2828 5096
imp 5091 5097
+ 5001 1
= 5099 5001
imp 5100 80
all 5101
imp 5102 80
+ 5001 17
+ 5104 1
+ 5001 5
= 5105 5106
imp 5107 80
all 5108
imp 5109 80
imp 104 5110
imp 5103 5111
all 5112
* 1101 212
+ 5114 1
= 5115 108
imp 5116 80
all 5117
imp 5118 80
+ 5114 17
+ 5120 1
= 5121 131
imp 5122 80
all 5123
imp 5124 80
imp 104 5125
imp 5119 5126
all 5127
all 5128
spec 140 218 1043
spec 5129 218 5130
spec 5113 233 5131
spec 5098 210 5132
spec 88 218 1043
mp 5086 5133 5134
mp 217 5135 1043
mp 5049 5081 5136
mp 5029 5043 5137
+ 508 1
= 5139 4801
imp 5140 80
all 5141
imp 5142 80
= 5021 508
imp 5144 80
all 5145
imp 5146 80
= 5035 4984
imp 5148 80
all 5149
imp 5150 80
+ 4984 1
= 5152 5
imp 5153 80
all 5154
imp 5155 80
imp 5156 5039
imp 5151 5157
+ 5001 958
+ 5159 1
= 5160 17
imp 5161 80
all 5162
imp 5163 80
= 5160 5
imp 5165 80
all 5166
imp 5167 80
imp 104 5168
imp 5164 5169
all 5170
spec 121 4399 1043
spec 5171 221 5172
spec 5158 222 5173
* 213 155
+ 5175 1
= 5176 508
imp 5177 80
all 5178
imp 5179 80
= 5021 5175
imp 5181 80
all 5182
imp 5183 80
* 431 233
= 5035 5185
imp 5186 80
all 5187
imp 5188 80
+ 5185 1
= 5190 5
imp 5191 80
all 5192
imp 5193 80
imp 5194 5039
imp 5189 5195
spec 5171 4395 5172
spec 5196 221 5197
= 4399 4395
= 5020 1
imp 5200 5039
spec 106 4399 1043
spec 5201 4395 5202
= 1 5175
mulS 210 5
law 5205
refl 4395
law 5207
subst 5204 4395 4399 5206 5208
mp 5199 5203 5209
mp 5184 5198 5210
= 5190 610
imp 5212 80
all 5213
imp 5214 80
imp 2800 5215
imp 3995 5216
= 2732 958
imp 5218 80
all 5219
imp 5220 80
* 958 17
+ 5222 1
= 5223 959
imp 5224 80
all 5225
imp 5226 80
imp 104 5227
imp 5221 5228
all 5229
+ 1101 1
= 5231 108
imp 5232 80
all 5233
imp 5234 80
* 1101 17
+ 5236 1
= 5237 144
imp 5238 80
all 5239
imp 5240 80
imp 104 5241
imp 5235 5242
all 5243
all 5244
spec 153 210 1043
spec 5245 210 5246
spec 5230 6 5247
spec 5217 1 5248
mp 3991 5249 4029
mp 173 5250 1043
mp 5180 5211 5251
mp 5147 5174 5252
= 222 222
spec 5141 17 1043
mp 5254 5255 4907
intro 5256
mp 5143 5253 5257
mp 5025 5138 5258
mp 4980 5019 5259
= 222 219
= 4801 1
imp 5262 4994
spec 106 222 1043
spec 5263 219 5264
= 1 4779
refl 219
law 5267
subst 5266 219 212 1043 5268
subst 5262 212 219 5269 1043
mp 5261 5265 5270
mp 4976 5260 5271
mp 4970 4971 5272
intro 5273
imp 191 80
spec 208 1 1043
spec 207 5 5276
mp 5275 5277 1043
mp 173 5274 5278
intro 5279
dne 5280
intro 5281
intro 5282
intro 5283
gen 5284
gen 5285
gen 5286
gen 5287
gen 5288
gen 5289
mp 232 4964 5290
intro 5291
imp 1050 80
spec 197 1 1043
spec 196 5 5294
imp 117 80
imp 5296 4788
spec 193 5 1043
spec 5297 1 5298
mp 187 5299 1043
mp 191 5295 5300
imp 848 117
spec 106 5 1043
spec 5302 1 5303
subst 1050 1 5 1043 1052
mp 100 5304 5305
mp 104 1043 5306
intro 5307
mp 5293 5301 5308
intro 5309
gen 5310
gen 5311
mp 209 5292 5312
intro 5313
= 156 17
imp 5315 80
all 5316
imp 5317 80
spec 168 5 1043
= 373 17
imp 5320 80
all 5321
imp 5322 80
imp 104 2800
imp 5323 5324
spec 3838 1 3839
spec 5325 5 5326
imp 849 2800
imp 117 5328
spec 197 5 1043
spec 5329 1 5330
mp 104 5331 1043
mp 174 5332 1043
mp 173 5327 5333
mp 191 5334 1043
mp 5318 5319 5335
intro 5336
dne 5337
intro 5338
intro 5339
gen 5340
gen 5341
mp 202 5314 5342
intro 5343
mp 179 2852 1043
= 211 108
imp 5346 80
all 5347
imp 5348 80
spec 5347 1 1043
+ 210 5
= 5351 1
= 1 129
refl 131
law 5354
subst 5353 131 17 1043 5355
subst 715 17 131 5356 2282
= 5351 124
subst 1641 5 180 1043 1893
+ 51 4774
+ 108 180
+ 123 6
= 1 5362
= 5362 1
+ 108 402
+ 51 5
+ 123 5366
= 5367 1
+ 51 109
+ 123 5
+ 51 5370
= 5371 402
= 124 2754
spec 15 108 1043
spec 5373 1 5374
refl 5369
law 5376
subst 5372 109 4774 5375 5377
+ 123 402
+ 51 124
= 5379 5380
+ 212 8
+ 5 577
= 5382 5383
all 5384
spec 34 108 1043
spec 5385 51 5386
spec 5381 1 5387
subst 5368 5369 5360 5378 5388
= 5362 124
= 6 1
+ 1 51
spec 15 1 1043
spec 14 51 5393
+ 5 51
= 1 5395
= 5395 1
s 1880
+ 5 0
s 5399
= 5400 180
add0 1
law 5402
refl 5398
law 5404
subst 5401 1880 1 5403 5405
addS 1 0
law 5407
subst 5397 5398 180 5406 5408
refl 5392
law 5410
subst 5396 5392 180 5409 5411
subst 5391 5392 402 5394 5412
refl 5361
law 5414
subst 5390 180 402 5413 5415
subst 5364 5365 5360 5389 5416
subst 5363 5361 5360 5417 5415
+ 51 108
+ 5419 1
+ 51 123
+ 5421 5
= 5422 1
+ 5421 1
= 5424 5380
+ 5366 1
+ 51 8
= 5426 5427
all 5428
spec 23 51 1043
spec 5429 108 5430
spec 5425 1 5431
subst 5423 5369 5360 5378 5432
= 5351 13
= 210 1
+ 108 51
spec 5373 51 5374
+ 123 51
= 1 5438
= 5438 1
+ 108 0
s 5441
+ 123 0
s 5443
= 5444 180
add0 108
law 5446
refl 5442
law 5448
subst 5445 5441 108 5447 5449
addS 108 0
law 5451
subst 5440 5442 233 5450 5452
refl 5436
law 5454
subst 5439 5436 233 5453 5455
subst 5435 5436 5419 5437 5456
refl 373
law 5458
subst 5434 233 5419 5457 5459
subst 5352 5420 5360 5433 5460
subst 5352 5360 5361 5418 5461
subst 5358 180 5 5359 5462
subst 5352 131 17 5357 5463
mp 5320 5350 5464
intro 5465
mp 5349 1043 5466
intro 5467
gen 5468
mp 183 5345 5469
intro 5470
dne 5471
mp 5323 1043 5472
intro 5473
= 108 109
= 1 5441
+ 17 0
add0 17
law 5478
refl 5477
law 5480
subst 5476 5477 17 5479 5481
subst 5475 0 1 1053 5482
subst 2401 25 5 1043 5483
mp 37 1043 5484
intro 5485
dne 5486
mp 5323 1043 5487
intro 5488
mp 179 5474 5489
intro 5490
dne 5491
mp 5323 1043 5492
intro 5493
gen 5494
mp 103 1043 5495
intro 5496
dne 5497
intro 5498
intro 5499
gen 5500
gen 5501
mp 198 5344 5502
intro 5503
imp 173 80
= 8 155
imp 5506 80
all 5507
imp 5508 80
imp 5505 5509
all 5510
imp 193 5511
all 5512
imp 93 80
= 8 0
imp 5515 80
all 5516
imp 5517 80
imp 5514 5518
all 5519
ind 193
mp 93 1043 1046
intro 5522
dne 5523
intro 5524
gen 5525
mp 5520 5521 5526
= 25 233
imp 5528 80
all 5529
imp 5530 80
= 8 210
imp 5532 80
all 5533
imp 5534 80
spec 162 1 1043
spec 161 17 5536
= 124 5
imp 5538 80
all 5539
imp 5540 80
imp 5541 80
imp 5542 2650
spec 5543 1 1043
imp 5541 2605
spec 162 17 1043
spec 5545 1 5546
mp 117 5547 1043
subst 2582 180 5 5359 5548
mp 5323 1043 5549
intro 5550
mp 5296 5544 5551
mp 4788 5537 5552
subst 5535 180 5 5359 5553
mp 5531 1043 5554
intro 5555
gen 5556
mp 183 5345 5557
intro 5558
dne 5559
mp 5509 1043 5560
intro 5561
= 8 233
imp 5563 80
all 5564
imp 5565 80
spec 93 6 1043
subst 5566 0 1 1053 5567
mp 5509 1043 5568
intro 5569
mp 179 5562 5570
intro 5571
dne 5572
intro 5573
gen 5574
intro 5575
gen 5576
mp 5513 5527 5577
mp 194 5504 5578
intro 5579
= 180 0
imp 5581 80
= 6 180
imp 5583 80
all 5584
imp 5585 80
imp 5582 5586
imp 185 5587
all 5588
= 0 0
imp 5590 80
= 0 180
imp 5592 80
all 5593
imp 5594 80
imp 5591 5595
ind 185
mp 5590 1043 1532
intro 5598
dne 5599
intro 5600
mp 5596 5597 5601
= 180 180
spec 5584 1 1043
refl 180
law 5605
mp 5603 5604 5606
intro 5607
intro 5608
intro 5609
gen 5610
mp 5589 5602 5611
mp 186 5580 5612
intro 5613
mp 173 5327 1043
spec 106 1 1043
spec 105 5 5616
subst 1641 5 1 1043 1893
mp 1050 5617 5618
mp 191 5615 5619
mp 5318 5319 5620
intro 5621
intro 5622
gen 5623
gen 5624
mp 177 5614 5625
intro 5626
nz 1
law 5628
+ 5 180
= 5630 5399
+ 1 6
= 5632 1880
= 6 0
imp 5633 5634
+ 1 155
= 5636 13
= 155 5
imp 5637 5638
all 5639
spec 46 180 1043
spec 5640 0 5641
spec 5635 5 5642
+ 17 6
= 5644 1
+ 155 5
= 5646 1
= 1 5477
add0 5
law 5649
refl 5399
law 5651
subst 5648 5399 5 5650 5652
subst 5647 5 5399 5653 1043
+ 51 13
= 1 5646
+ 51 17
+ 5657 5
= 5658 1
+ 51 18
= 5660 402
= 25 42
spec 15 5 1043
spec 5662 1 5663
refl 5427
law 5665
subst 5661 8 13 5664 5666
+ 5657 1
+ 51 25
= 5668 5669
spec 5429 5 5430
spec 5670 1 5671
subst 5659 5427 5655 5667 5672
= 5646 13
spec 5662 51 5663
+ 17 51
= 1 5676
= 5676 1
s 5477
= 5679 180
refl 5400
law 5681
subst 5680 5399 5 5650 5682
addS 5 0
law 5684
subst 5678 5400 6 5683 5685
refl 5395
law 5687
subst 5677 5395 6 5686 5688
subst 4343 5395 5366 5675 5689
refl 7
law 5691
subst 5674 6 5366 5690 5692
subst 5647 5426 5655 5673 5693
subst 5656 7 5655 5694 5692
+ 5 402
+ 17 5366
= 5697 1
+ 17 402
= 5699 5669
+ 108 8
+ 5 109
= 5701 5702
all 5703
spec 34 5 1043
spec 5704 51 5705
spec 5700 1 5706
subst 5698 5427 5655 5667 5707
= 5644 25
refl 5630
law 5710
subst 5709 180 402 5413 5711
subst 5645 5696 5655 5708 5712
subst 5645 5655 7 5695 5713
subst 5645 7 5399 5654 5714
mp 5631 5643 5715
mp 5581 5629 5716
mp 80 1043 5717
intro 5718
gen 5719
mp 166 1043 5720
intro 5721
dne 5722
intro 5723
gen 5724
mp 169 5627 5725
intro 5726
spec 2639 1 1043
+ 233 5
= 5729 180
= 1 131
refl 25
law 5732
subst 5731 25 5 1043 5733
subst 1641 5 25 5734 1893
= 5729 1
+ 51 42
s 25
s 131
= 1 5739
= 5739 1
+ 42 51
+ 5 108
+ 5743 51
= 5744 1
+ 1 5657
= 5696 5427
spec 34 1 1043
spec 33 51 5748
spec 5747 17 5749
+ 1 5676
+ 5 5436
= 5752 8
= 109 4774
spec 15 17 1043
spec 5754 51 5755
refl 5751
law 5757
subst 5753 5676 5657 5756 5758
+ 5743 1
= 5760 5702
spec 23 1 1043
spec 22 17 5762
spec 5761 51 5763
subst 5745 5751 5746 5759 5764
subst 5745 5746 5737 5750 5765
s 42
= 1 5744
+ 42 0
s 5769
+ 5743 0
s 5771
= 5772 180
add0 42
law 5774
refl 5770
law 5776
subst 5773 5769 42 5775 5777
addS 42 0
law 5779
subst 5745 5770 5767 5778 5780
refl 5742
law 5782
subst 5768 5742 5767 5781 5783
= 5739 180
spec 5754 1 5755
refl 5738
law 5787
subst 5785 25 42 5786 5788
subst 5741 5767 5742 5784 5789
subst 5741 5742 5737 5766 5790
subst 5740 5738 5737 5791 5788
+ 5419 5
= 5793 1
+ 51 131
= 5795 402
refl 5669
law 5797
subst 5796 25 42 5786 5798
= 5420 5369
spec 5429 17 5430
spec 5800 1 5801
subst 5794 5669 5737 5799 5802
= 5729 13
= 233 1
= 1 5436
= 5436 1
= 5442 180
refl 5679
law 5809
subst 5808 5477 17 5479 5810
addS 17 0
law 5812
subst 5807 5679 155 5811 5813
refl 5676
law 5815
subst 5806 5676 155 5814 5816
subst 5805 5676 5657 5756 5817
refl 156
law 5819
subst 5804 155 5657 5818 5820
subst 5736 5668 5737 5803 5821
subst 5736 5737 5738 5792 5822
subst 5730 25 5 5735 5823
mp 157 5728 5824
intro 5825
mp 2641 1043 5826
intro 5827
gen 5828
mp 103 1043 5829
intro 5830
dne 5831
intro 5832
gen 5833
gen 5834
mp 163 5727 5835
intro 5836
= 2370 142
imp 5838 80
all 5839
imp 5840 80
* 349 123
+ 5842 1
= 5843 2369
imp 5844 80
all 5845
imp 5846 80
* 5 108
+ 5848 755
+ 2369 5849
= 5850 142
spec 5845 5849 1043
* 17 123
+ 5853 61
+ 5842 5854
= 5855 535
+ 212 5
+ 349 17
= 1 5858
refl 5857
law 5860
subst 5859 5857 123 1043 5861
subst 1062 123 5857 5862 2768
* 5858 5
+ 5853 5864
+ 5842 5865
* 5858 1
= 5866 5867
= 1 5370
refl 109
law 5870
subst 5869 109 17 1043 5871
subst 715 17 109 5872 2282
= 5866 1
* 108 212
+ 5848 5875
+ 2140 5876
+ 61 5877
* 5857 109
* 5858 5370
= 1 5880
= 5880 1
+ 5 212
* 5883 4774
+ 17 349
+ 5 123
* 5885 5886
= 5887 1
+ 61 5848
+ 2140 5875
+ 5889 5890
+ 3027 5853
* 123 349
+ 350 5893
+ 5892 5894
= 5895 1
+ 5848 5890
+ 61 5897
+ 5853 5894
+ 3027 5899
+ 3027 1
= 5900 5901
+ 350 1
+ 5853 5903
+ 5853 1
+ 350 5905
= 5904 5906
+ 5875 8
+ 5875 1
+ 5 5909
= 5908 5910
all 5911
spec 34 5848 1043
spec 5912 2140 5913
spec 5907 5875 5914
refl 5898
law 5916
subst 5902 5897 5877 5915 5917
+ 5892 1
+ 3027 5905
= 5919 5920
* 17 108
+ 5922 5
+ 5923 1
+ 5922 8
= 5924 5925
all 5926
spec 23 61 1043
spec 5927 5848 5928
spec 5921 5890 5929
subst 5896 5898 5878 5918 5930
* 5 4774
* 212 4774
+ 5932 5933
* 17 5886
* 349 5886
+ 5935 5936
= 5937 1
+ 5889 5933
+ 5892 5936
= 5940 5919
= 5936 1
+ 650 2369
+ 2394 5842
= 5944 1
+ 2140 2369
+ 350 5842
= 5947 5903
= 1141 3371
spec 63 212 1043
spec 5949 108 5950
refl 5946
law 5952
subst 5948 2369 5875 5951 5953
+ 1 5842
= 5944 5955
spec 5949 1 5950
refl 5943
law 5958
subst 5956 650 2140 5957 5959
subst 5945 5946 5890 5954 5960
* 349 8
+ 2394 1141
= 5962 5963
* 436 8
+ 2422 1290
= 5965 5966
all 5967
spec 71 212 1043
spec 5968 1 5969
spec 5964 108 5970
subst 5942 5943 5890 5961 5971
refl 5939
law 5973
subst 5941 5933 5890 5972 5974
+ 1 5936
= 5937 5976
= 5935 1
+ 56 5848
+ 66 5853
+ 1 5853
= 5980 5981
= 67 637
spec 63 5 1043
spec 5983 1 5984
refl 5979
law 5986
subst 5982 56 61 5985 5987
* 108 8
+ 144 1639
= 5989 5990
all 5991
spec 71 5 1043
spec 5992 1 5993
spec 69 108 5994
subst 5978 5979 5889 5988 5995
refl 5934
law 5997
subst 5977 5932 5889 5996 5998
subst 5938 5939 5891 5975 5999
* 5885 1
+ 67 1141
= 6001 6002
* 131 1
+ 1639 56
= 6004 6005
all 6006
spec 77 5 1043
spec 6007 212 6008
spec 6003 4774 6009
subst 5888 5934 5891 6000 6010
subst 5888 5891 5878 5931 6011
* 5883 109
* 5885 5370
= 6014 6001
refl 6013
law 6016
subst 6015 109 4774 5375 6017
* 1 5370
= 5880 6019
+ 1 349
= 1069 6021
spec 15 212 1043
spec 6022 5 6023
refl 5879
law 6025
subst 6020 5857 5883 6024 6026
subst 5882 6013 5884 6018 6027
subst 5882 5884 5878 6012 6028
subst 5881 5879 5878 6029 6026
+ 2140 5848
+ 61 6031
+ 5875 6032
+ 350 5853
+ 3027 6034
+ 5893 6035
= 6036 1
+ 5875 6031
+ 61 6038
+ 5893 6034
+ 3027 6040
= 6041 5901
= 6040 1
+ 5875 5848
+ 2140 6044
+ 5893 5853
+ 350 6046
= 6047 5903
+ 5893 1
+ 1 5893
= 6049 6050
spec 15 5875 1043
spec 6051 5848 6052
refl 6045
law 6054
subst 6048 6044 5876 6053 6055
+ 5893 5903
+ 350 6049
= 6057 6058
* 212 436
+ 6060 8
+ 6060 1
+ 5 6062
= 6061 6063
all 6064
spec 34 5875 1043
spec 6065 2140 6066
spec 6059 5848 6067
subst 6043 6045 5877 6056 6068
refl 6039
law 6070
subst 6042 6038 5877 6069 6071
+ 5893 5901
+ 3027 6049
= 6073 6074
spec 6065 61 6066
spec 6075 6031 6076
subst 6037 6039 5878 6072 6077
* 5857 1
+ 5848 6079
+ 5875 6080
+ 5893 5865
= 6082 6049
= 5865 1
+ 61 2140
+ 5848 6085
+ 3027 350
+ 5853 6087
= 6088 1
+ 5848 2140
+ 61 6090
+ 5853 350
+ 3027 6092
= 6093 5901
= 5905 5981
spec 15 5848 1043
spec 6095 2140 6096
refl 6091
law 6098
subst 6094 6090 6031 6097 6099
+ 5853 5901
= 6101 5920
spec 5912 61 5913
spec 6102 2140 6103
subst 6089 6091 6032 6100 6104
= 5865 5905
= 5864 1
* 5883 1
* 5885 5
= 6109 1
+ 56 650
+ 66 2394
= 6112 1
+ 61 650
+ 3027 2394
= 6115 5901
refl 6114
law 6117
subst 6116 650 2140 5957 6118
+ 1 2394
= 6112 6120
refl 6111
law 6122
subst 6121 56 61 5985 6123
subst 6113 6114 6085 6119 6124
spec 6003 1 6009
subst 6110 6111 6085 6125 6126
= 5864 61
refl 6079
law 6129
subst 6128 5857 5883 6024 6130
subst 6107 6108 6085 6127 6131
refl 6080
law 6133
subst 6106 6079 6085 6132 6134
subst 6084 6086 6032 6105 6135
refl 6081
law 6137
subst 6083 6080 6032 6136 6138
+ 1 5865
= 5866 6140
+ 2369 6080
refl 6142
law 6143
subst 6141 2369 5875 5951 6144
subst 5874 6081 6033 6139 6145
subst 5874 6033 5878 6078 6146
subst 5874 5878 5879 6030 6147
subst 5868 109 17 5873 6148
subst 5856 5857 123 5863 6149
mp 5851 5852 6150
intro 6151
mp 5847 1043 6152
intro 6153
gen 6154
mp 112 1043 6155
intro 6156
dne 6157
mp 5841 1043 6158
intro 6159
gen 6160
mp 127 1043 6161
intro 6162
dne 6163
intro 6164
intro 6165
gen 6166
gen 6167
gen 6168
gen 6169
mp 154 5837 6170
intro 6171
+ 212 108
+ 6173 1
= 6174 129
imp 6175 80
all 6176
imp 6177 80
+ 349 123
+ 6179 1
= 6180 6173
imp 6181 80
all 6182
imp 6183 80
+ 6173 8
= 6185 129
spec 6182 8 1043
+ 6179 18
= 6188 4774
+ 5858 1
= 6188 6190
= 6188 1
+ 108 212
+ 5 6193
+ 1 6194
+ 5857 109
+ 5858 5370
= 1 6197
= 6197 1
+ 5883 4774
+ 5885 5886
= 6201 1
+ 1 6193
+ 5 6203
spec 5704 1 5705
spec 32 6193 6205
+ 212 4774
+ 5 6207
+ 349 5886
+ 17 6209
= 6210 25
= 6209 1
+ 1 6173
+ 5 6179
= 6214 8
spec 6022 108 6023
refl 6213
law 6217
subst 6215 6173 6193 6216 6218
+ 349 8
+ 5 1069
= 6220 6221
+ 436 8
+ 5 1218
= 6223 6224
all 6225
spec 34 212 1043
spec 6226 1 6227
spec 6222 108 6228
subst 6212 6213 6203 6219 6229
refl 6208
law 6231
subst 6211 6207 6203 6230 6232
+ 5885 1
+ 17 1069
= 6234 6235
+ 131 1
= 6237 5701
all 6238
spec 23 5 1043
spec 6239 212 6240
spec 6236 4774 6241
subst 6202 6208 6204 6233 6242
subst 6202 6204 6195 6206 6243
+ 5883 109
+ 5885 5370
= 6246 6234
refl 6245
law 6248
subst 6247 109 4774 5375 6249
+ 1 5370
= 6197 6251
refl 6196
law 6253
subst 6252 5857 5883 6024 6254
subst 6199 6245 6200 6250 6255
subst 6199 6200 6195 6244 6256
subst 6198 6196 6195 6257 6254
+ 6193 13
+ 123 349
+ 5 17
+ 6260 6261
= 6262 1
+ 1 5883
+ 108 6264
+ 5 5885
+ 123 6266
= 6267 1
+ 108 5883
+ 1 6269
+ 123 5885
+ 5 6271
= 6272 8
+ 123 25
+ 17 124
= 6274 6275
spec 5385 5 5386
spec 6276 212 6277
refl 6270
law 6279
subst 6273 6269 6194 6278 6280
+ 123 8
+ 5 124
= 6282 6283
spec 5385 1 5386
spec 6284 5883 6285
subst 6268 6270 6195 6281 6286
+ 212 13
+ 108 6288
+ 349 6261
+ 123 6290
= 6291 124
= 6290 1
+ 1 5857
+ 5 5858
= 6295 8
refl 6294
law 6297
subst 6296 5857 5883 6024 6298
spec 6222 5 6228
subst 6293 6294 6264 6299 6300
refl 6289
law 6302
subst 6292 6288 6264 6301 6303
+ 6260 1
+ 123 1069
= 6305 6306
+ 5857 1
= 6308 5382
all 6309
spec 23 108 1043
spec 6310 212 6311
spec 6307 13 6312
subst 6263 6289 6265 6304 6313
subst 6263 6265 6195 6287 6314
+ 6193 8
+ 6260 18
= 6317 6305
refl 6316
law 6319
subst 6318 8 13 5664 6320
+ 1 18
= 6188 6322
refl 6185
law 6324
subst 6323 6173 6193 6216 6325
subst 6192 6316 6259 6321 6326
subst 6192 6259 6195 6315 6327
subst 6192 6195 6196 6258 6328
subst 6191 109 17 5873 6329
subst 6189 5857 123 5863 6330
mp 6186 6187 6331
intro 6332
mp 6184 1043 6333
intro 6334
gen 6335
mp 112 1043 6336
intro 6337
dne 6338
mp 6178 1043 6339
intro 6340
gen 6341
mp 127 1043 6342
intro 6343
dne 6344
intro 6345
intro 6346
gen 6347
gen 6348
gen 6349
gen 6350
mp 141 6172 6351
intro 6352
= 124 17
imp 6354 80
all 6355
imp 6356 80
= 6282 17
spec 2623 8 1043
+ 212 18
= 6360 1
= 6360 13
+ 212 17
= 1 6363
refl 5370
law 6365
subst 6364 5370 108 1043 6366
refl 108
law 6368
subst 941 108 5370 6367 6369
+ 1 5886
+ 5370 1
+ 6363 5
= 1 6373
= 6373 1
+ 5886 1
+ 17 212
+ 6377 5
= 6378 1
+ 5 2754
spec 32 123 6205
+ 17 5857
= 6382 25
= 577 2757
spec 15 123 1043
spec 6384 1 6385
refl 6283
law 6387
subst 6383 124 2754 6386 6388
+ 6377 1
+ 17 577
= 6390 6391
spec 6239 123 6240
spec 6392 1 6393
subst 6379 6283 6380 6389 6394
subst 6379 6380 6371 6381 6395
= 6373 13
spec 6384 5 6385
refl 6372
law 6399
subst 6397 5370 5886 6398 6400
subst 6375 6376 6371 6396 6401
subst 6374 6372 6371 6402 6400
+ 123 13
+ 212 6261
= 6405 1
+ 5 6363
= 6407 8
refl 6251
law 6409
subst 6408 5370 5886 6398 6410
all 6222
spec 34 123 1043
spec 6412 1 6413
spec 5384 5 6414
subst 6406 6251 6371 6411 6415
= 6360 577
refl 6282
law 6418
subst 6417 8 13 5664 6419
subst 6361 6404 6371 6416 6420
subst 6361 6371 6372 6403 6421
subst 6362 5370 108 6370 6422
subst 6361 109 17 5873 6423
mp 6358 6359 6424
intro 6425
mp 2625 1043 6426
intro 6427
gen 6428
mp 112 1043 6429
intro 6430
dne 6431
mp 6357 1043 6432
intro 6433
gen 6434
mp 112 1043 6435
intro 6436
dne 6437
intro 6438
intro 6439
gen 6440
gen 6441
gen 6442
mp 122 6353 6443
intro 6444
= 5399 1
spec 102 0 1043
= 5477 1
subst 6448 5 1 1043 5650
mp 6446 6447 6449
intro 6450
intro 6451
gen 6452
gen 6453
mp 107 6445 6454
intro 6455
= 5392 180
spec 96 51 1043
= 1 6
subst 6459 180 402 5413 5606
subst 5397 402 180 6460 5394
mp 6457 6458 6461
intro 6462
gen 6463
mp 99 6456 6464
intro 6465
spec 91 1 1043
spec 3 1 1043
mp 3 6467 6468
intro 6469
gen 6470
mp 94 6466 6471
intro 6472
= 1880 1
spec 86 0 1043
mp 6474 6475 5403
intro 6476
gen 6477
mp 89 6473 6478
intro 6479
spec 81 1 1043
spec 53 1 1043
mp 53 6481 6482
intro 6483
gen 6484
mp 84 6480 6485
intro 6486
+ 108 17
* 6488 5
= 6489 1
* 1 18
* 5 6488
= 6492 1
+ 637 61
+ 5848 3027
= 6495 1
+ 67 61
+ 144 3027
= 6498 883
spec 63 1 1043
spec 62 5 6500
refl 6497
law 6502
subst 6499 61 56 6501 6503
+ 1 3027
= 6495 6505
spec 62 17 6500
refl 6494
law 6508
subst 6506 637 67 6507 6509
subst 6496 6497 74 6504 6510
* 5 109
+ 5848 56
= 6512 6513
spec 71 1 1043
spec 70 17 6515
spec 6514 5 6516
subst 6493 6494 74 6511 6517
* 6488 1
* 1 6488
= 6519 6520
spec 63 18 1043
spec 6521 1 6522
subst 6490 6491 74 6518 6523
gen 6524
gen 6525
gen 6526
mp 78 6487 6527
intro 6528
* 17 5630
* 17 180
+ 66 6531
= 6530 6532
imp 69 6533
all 6534
* 5 1880
* 5 0
+ 56 6537
= 6536 6538
ind 69
* 17 5399
= 6541 1
= 66 1
+ 56 0
+ 66 0
= 6545 905
* 17 0
= 1 6547
refl 6537
law 6549
subst 6548 6537 0 1055 6550
refl 6544
law 6552
subst 6546 0 6537 6551 6553
= 1 6545
add0 56
law 6556
subst 6555 6544 56 6557 6553
subst 6543 6544 6538 6554 6558
= 6541 67
refl 6536
law 6561
subst 6560 1880 1 5403 6562
subst 6542 56 6538 6559 6563
mp 6539 6540 6564
* 108 5644
= 6566 1
* 17 9
s 18
* 108 6569
= 6570 1
+ 65 17
* 108 18
+ 6573 108
= 6574 1
+ 68 17
+ 869 144
+ 6577 108
= 6578 1
+ 67 17
+ 66 6580
+ 144 108
+ 869 6582
= 6583 870
* 108 6
= 1 6585
mulS 17 1
law 6587
refl 6531
law 6589
subst 6586 6531 6580 6588 6590
refl 6581
law 6592
subst 6584 6580 6531 6591 6593
+ 6577 1
+ 869 883
= 6595 6596
+ 2354 1
+ 831 8
= 6598 6599
all 6600
spec 23 66 1043
spec 6601 67 6602
spec 6597 17 6603
subst 6579 6581 6532 6594 6604
= 6574 4774
refl 6572
law 6607
subst 6606 65 68 1043 6608
subst 6575 6576 6532 6605 6609
mulS 17 8
law 6611
subst 6571 6572 6532 6610 6612
= 6566 1639
addS 5 1
law 6615
refl 6530
law 6617
subst 6614 5630 9 6616 6618
subst 6567 6568 6532 6613 6619
intro 6620
gen 6621
mp 6535 6565 6622
gen 6623
gen 6624
mp 72 6529 6625
intro 6626
* 5 180
= 6628 4109
imp 62 6629
all 6630
* 1 0
= 6632 48
ind 62
= 6537 1
* 0 5
= 1 6636
spec 49 1 1043
refl 48
law 6639
subst 6637 48 0 6638 6640
mul0 1
law 6642
subst 6635 0 48 6641 6643
mp 6633 6634 6644
* 17 6
= 6646 1
+ 56 5
+ 66 17
= 6649 1
+ 61 5
* 6 17
= 1 6652
spec 59 1 1043
spec 58 5 6654
refl 4109
law 6656
subst 6653 4109 6651 6655 6657
= 6649 42
refl 6648
law 6660
subst 6659 56 61 1043 6661
subst 6650 6651 4109 6658 6662
mulS 5 1
law 6664
subst 6647 6648 4109 6663 6665
intro 6666
gen 6667
mp 6631 6645 6668
gen 6669
mp 64 6627 6670
intro 6671
* 6 180
+ 6628 180
= 6673 6674
imp 58 6675
all 6676
+ 6632 0
= 4267 6678
ind 58
= 4271 1
+ 6537 0
= 1 6682
add0 6632
law 6684
refl 6678
law 6686
subst 6683 6678 6632 6685 6687
= 1 6537
refl 6632
law 6690
subst 6689 6632 0 6643 6691
subst 1039 6632 6678 6688 6692
subst 6681 0 6678 6693 4275
mp 6679 6680 6694
* 155 6
= 6696 1
+ 2658 155
= 6698 1
+ 57 6
+ 66 5
+ 6701 155
= 6702 1
+ 57 5
s 6704
+ 6701 17
s 6706
= 6707 1
+ 6648 1
s 6709
+ 6649 5
s 6711
= 6712 1
+ 6648 180
+ 6649 6
= 6715 5632
= 1 6646
refl 6628
law 6718
subst 6717 6628 6648 6665 6719
refl 6714
law 6721
subst 6716 6648 6628 6720 6722
= 1 6715
addS 6648 1
law 6725
subst 6724 6714 6710 6726 6722
subst 6713 6714 6674 6723 6727
= 6707 180
+ 6701 1
+ 905 5
= 6730 6731
+ 869 5
+ 6733 1
+ 870 5
= 6734 6735
all 6736
spec 29 56 1043
spec 6737 1 6738
spec 6732 5 6739
refl 6705
law 6741
subst 6729 6704 6709 6740 6742
subst 6708 6710 6674 6728 6743
addS 57 5
law 6745
subst 6703 6705 6674 6744 6746
= 6698 5636
subst 6748 55 57 1043 4414
subst 6699 6700 6674 6747 6749
mulS 6 1
law 6751
subst 6697 4412 6674 6750 6752
intro 6753
gen 6754
mp 6677 6695 6755
gen 6756
mp 60 6672 6757
intro 6758
* 51 180
= 6760 180
imp 53 6761
all 6762
* 51 0
= 6764 0
ind 53
mul0 51
law 6767
mp 6765 6766 6768
* 51 6
= 6770 1
+ 52 51
+ 330 51
= 6773 1
+ 52 0
s 6775
+ 330 0
s 6777
= 6778 1
s 52
= 331 180
refl 6780
law 6782
subst 6781 52 1 1043 6783
= 6778 180
add0 52
law 6786
refl 6776
law 6788
subst 6785 6775 52 6787 6789
subst 6779 6780 180 6784 6790
addS 52 0
law 6792
subst 6774 6776 180 6791 6793
mulS 51 1
law 6795
subst 6771 6772 180 6794 6796
intro 6797
gen 6798
mp 6763 6769 6799
mp 54 6759 6800
intro 6801
* 0 180
= 6803 0
imp 49 6804
all 6805
* 0 0
= 6807 0
ind 49
mul0 0
law 6810
mp 6808 6809 6811
* 0 6
= 6813 1
+ 48 0
+ 6636 0
= 6816 1
add0 48
law 6818
subst 6817 48 0 1043 6819
mulS 0 1
law 6821
subst 6814 6815 0 6820 6822
intro 6823
gen 6824
mp 6806 6812 6825
mp 50 6802 6826
intro 6827
= 109 25
imp 6829 2352
= 124 8
= 123 5
imp 6831 6832
all 6833
spec 40 17 1043
spec 6834 5 6835
spec 6830 1 6836
= 131 1
= 5743 1
spec 14 5 5393
subst 6839 13 8 6840 1043
subst 6838 42 8 6841 5786
mp 36 6837 6842
intro 6843
gen 6844
gen 6845
gen 6846
mp 47 6828 6847
intro 6848
+ 17 180
= 6850 5630
imp 6851 37
imp 38 6852
all 6853
= 5399 1880
imp 6855 100
ind 38
subst 6448 1880 1 5403 1043
subst 848 5399 1 6858 5653
intro 6859
mp 6856 6857 6860
= 5738 9
inj 25 8
law 6863
+ 108 6
= 6865 1
subst 6866 5630 9 6616 1043
= 1 6865
addS 17 1
law 6869
refl 6850
law 6871
subst 6868 6850 5738 6870 6872
subst 5741 6850 9 6867 6873
mp 6862 6864 6874
mp 36 1043 6875
intro 6876
intro 6877
gen 6878
mp 6854 6861 6879
gen 6880
gen 6881
mp 41 6849 6882
intro 6883
+ 108 18
= 6885 1
+ 6488 5
= 6887 1
+ 6261 1
+ 17 108
+ 6890 1
+ 17 109
= 6891 6892
spec 6239 17 6240
spec 6893 1 6894
= 6887 13
spec 5754 5 5755
refl 19
law 6898
subst 6896 18 6261 6897 6899
subst 6888 6889 31 6895 6900
= 1 6887
+ 6488 1
+ 108 25
= 6903 6904
= 6372 6282
all 6906
spec 23 17 1043
spec 6907 5 6908
spec 6905 1 6909
subst 6902 19 20 6910 6899
subst 6886 19 31 6901 6911
gen 6912
gen 6913
gen 6914
mp 35 6884 6915
intro 6916
+ 17 13
+ 131 17
= 1 6919
spec 6907 1 6908
spec 6238 5 6921
refl 26
law 6923
subst 6920 26 6918 6922 6924
= 6885 109
refl 20
law 6927
subst 6926 8 13 5664 6928
subst 6886 6918 26 6925 6929
subst 6888 20 26 6930 6910
gen 6931
gen 6932
gen 6933
mp 30 6917 6934
intro 6935
+ 18 180
+ 17 5630
= 6937 6938
imp 21 6939
all 6940
+ 8 0
+ 5 1880
= 6942 6943
ind 21
+ 18 0
= 6946 1
= 18 25
= 1 5399
refl 1880
law 6950
subst 6949 1880 1 5403 6951
refl 8
law 6953
subst 6948 1 1880 6952 6954
add0 8
law 6956
subst 6947 8 6943 6955 6957
mp 6944 6945 6958
+ 6488 6
= 6960 1
s 19
s 6887
= 6963 1
s 20
s 6885
= 6966 1
+ 17 9
+ 108 6569
= 6969 109
= 1 5644
subst 6971 5630 9 6616 5711
refl 6968
law 6973
subst 6970 9 5630 6972 6974
= 1 6969
addS 17 8
law 6977
subst 6976 6968 6965 6978 6974
subst 6967 6968 6938 6975 6979
= 6963 180
refl 6962
law 6982
subst 6981 19 20 1043 6983
subst 6964 6965 6938 6980 6984
addS 18 1
law 6986
subst 6961 6962 6938 6985 6987
intro 6988
gen 6989
mp 6941 6959 6990
gen 6991
gen 6992
mp 24 6936 6993
intro 6994
+ 180 5
= 5630 6996
imp 14 6997
all 6998
= 1880 2
ind 14
+ 0 5
= 1 7002
refl 2
law 7004
subst 7003 2 1 6468 7005
subst 6446 1 2 7006 5403
mp 7000 7001 7007
= 6569 1
s 13
+ 6 17
= 1 7011
spec 11 1 1043
spec 10 5 7013
refl 6996
law 7015
subst 7012 6996 7010 7014 7016
= 6569 180
refl 9
law 7019
subst 7018 8 13 1043 7020
subst 7009 7010 6996 7017 7021
subst 5645 9 6996 7022 6616
intro 7023
gen 7024
mp 6999 7008 7025
gen 7026
mp 16 6995 7027
intro 7028
+ 6 180
s 5630
= 7030 7031
imp 10 7032
all 7033
+ 180 0
= 7035 5398
ind 10
+ 6 0
= 7038 1
subst 5583 1 1880 6952 5606
add0 180
law 7041
subst 7039 180 5398 7040 7042
mp 7036 7037 7043
+ 155 6
= 7045 1
s 7
s 5646
= 7048 1
s 9
s 6569
= 7051 180
refl 7050
law 7053
subst 7052 9 5630 6972 7054
= 7048 180
refl 7047
law 7057
subst 7056 7 9 1043 7058
subst 7049 7050 7031 7055 7059
addS 6 1
law 7061
subst 7046 7047 7031 7060 7062
intro 7063
gen 7064
mp 7034 7044 7065
gen 7066
mp 12 7029 7067
intro 7068
+ 0 180
= 7070 180
imp 3 7071
all 7072
+ 0 0
= 7074 0
ind 3
add0 0
law 7077
mp 7075 7076 7078
+ 0 6
= 7080 1
s 2
s 7002
= 7083 180
refl 7082
law 7085
subst 7084 2 1 1043 7086
addS 0 1
law 7088
subst 7081 7082 180 7087 7089
intro 7090
gen 7091
mp 7073 7079 7092
mp 4 7069 7093"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (((n0 = 0) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n1)))) → False)) → False) → ((∀ n5 : Nat, ((((((∀ n6 : Nat, (((n1 + n6) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n0 = 0) → (n2 = 0)) → (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n2) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n6 * n5) = n0) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n1) → False)) → False) → (((n0 = 0) → False) → (((∀ n6 : Nat, (((n1 * n6) = n5) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n1)))) → False)) → False) → False) → (n2 = 0)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n3 = 0) → (n4 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n3) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n3) → False)) → False) → ((((n3 * n4) + n5) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n4) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n0 = 0) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n1)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n1)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n1))))) → (∃ n5 : Nat, (((∃ n6 : Nat, ((n1 + n6) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n0 = 0) → (n2 = 0)) ∧ ((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n2)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n6)))))))) ∧ ((n6 * n5) = n0))) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n1)) → (((n0 = 0) → False) → ((∃ n6 : Nat, ((n1 * n6) = n5)) → False)))))))) ∧ ((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n1)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n1)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n1))))) → False) → (n2 = 0))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)))))))) → ((((n3 = 0) → (n4 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n3)) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n3)) ∧ (((n3 * n4) + n5) = n0))))) → (∃ n5 : Nat, (((Nat.succ 0) + n5) = n4))))))))))) :=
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
