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
v n2
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n3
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
* 5 3
= 27 11
imp 28 7
all 29
imp 30 7
v n5
= 32 0
= 13 0
imp 33 34
+ 1 3
v n6
= 36 37
imp 38 7
all 39
imp 40 7
s 11
+ 42 3
v n7
= 43 44
imp 45 7
all 46
imp 47 7
v n4
* 37 49
+ 50 3
= 51 32
imp 52 7
imp 48 53
imp 54 7
imp 55 7
all 56
imp 57 7
imp 41 58
imp 59 7
imp 35 60
imp 61 7
+ 44 3
= 63 1
imp 64 7
all 65
imp 66 7
imp 67 34
= 49 0
imp 69 34
* 1 11
s 71
= 4 72
imp 73 7
all 74
imp 75 7
* 3 72
+ 77 1
= 5 78
imp 79 7
all 80
imp 81 7
imp 82 7
imp 76 83
imp 84 7
s 5
+ 86 3
v n9
= 87 88
imp 89 7
all 90
imp 91 7
* 86 13
s 93
= 43 94
imp 95 7
all 96
imp 97 7
* 3 94
+ 99 11
= 49 100
imp 101 7
all 102
imp 103 7
imp 104 7
imp 98 105
imp 106 7
v n12
* 11 108
s 109
+ 110 3
s 86
* 112 13
s 113
= 111 114
imp 115 7
all 116
imp 117 7
* 3 114
+ 119 109
= 49 120
imp 121 7
all 122
imp 123 7
imp 124 7
imp 118 125
imp 126 7
imp 107 127
imp 92 128
all 129
all 130
s 13
+ 132 3
s 44
* 134 11
s 135
= 133 136
imp 137 7
all 138
imp 139 7
* 3 136
+ 141 13
= 5 142
imp 143 7
all 144
imp 145 7
imp 146 7
imp 140 147
imp 148 7
imp 149 7
imp 131 150
imp 151 7
imp 152 7
imp 85 153
imp 154 7
imp 155 7
all 156
imp 157 7
imp 158 7
all 159
imp 160 7
* 3 11
= 162 32
imp 163 7
imp 161 164
imp 165 7
imp 166 7
all 167
imp 168 7
= 4 44
imp 170 7
all 171
imp 172 7
imp 69 7
* 44 3
= 175 11
imp 176 7
all 177
imp 178 7
imp 179 7
imp 174 180
imp 173 181
imp 182 7
imp 169 183
imp 184 7
imp 185 7
imp 70 186
imp 187 7
imp 188 7
imp 68 189
imp 190 7
imp 191 7
all 192
imp 193 7
= 5 0
imp 67 195
imp 33 195
v n8
= 87 198
imp 199 7
all 200
imp 201 7
imp 202 128
all 203
all 204
s 37
* 206 11
s 207
= 133 208
imp 209 7
all 210
imp 211 7
* 3 208
+ 213 13
= 5 214
imp 215 7
all 216
imp 217 7
imp 218 7
imp 212 219
imp 220 7
imp 221 7
imp 205 222
imp 223 7
imp 224 7
imp 85 225
imp 226 7
imp 227 7
all 228
imp 229 7
imp 230 7
all 231
imp 232 7
= 162 37
imp 234 7
imp 233 235
imp 236 7
imp 237 7
all 238
imp 239 7
imp 33 7
imp 241 180
imp 173 242
imp 243 7
imp 240 244
imp 245 7
imp 246 7
imp 197 247
imp 248 7
imp 249 7
imp 196 250
imp 251 7
imp 252 7
all 253
imp 254 7
= 36 5
imp 256 7
all 257
imp 258 7
= 36 11
imp 259 260
+ 5 3
= 262 1
imp 263 7
all 264
imp 265 7
= 3 0
imp 266 267
imp 268 7
imp 261 269
imp 270 7
= 5 3
imp 271 272
imp 255 273
imp 194 274
imp 62 275
all 276
all 277
all 278
all 279
imp 31 280
imp 26 281
all 282
all 283"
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
imp 188 123
all 246
all 247
s 51
+ 249 1
* 51 5
s 251
= 250 252
imp 253 89
all 254
imp 255 89
* 1 252
+ 257 51
= 17 258
imp 259 89
all 260
imp 261 89
imp 262 89
imp 256 263
imp 264 89
= 184 0
imp 266 89
all 267
imp 268 89
* 183 127
s 270
= 7 271
imp 272 89
all 273
imp 274 89
* 1 271
+ 276 5
= 142 277
imp 278 89
all 279
imp 280 89
imp 281 89
imp 275 282
imp 283 89
v n5
* 5 285
s 286
+ 287 1
s 183
* 289 127
s 290
= 288 291
imp 292 89
all 293
imp 294 89
* 1 291
+ 296 286
= 142 297
imp 298 89
all 299
imp 300 89
imp 301 89
imp 295 302
imp 303 89
imp 284 304
imp 269 305
all 306
all 307
imp 265 89
imp 308 309
imp 310 89
imp 311 89
imp 265 312
imp 313 89
imp 314 89
all 315
imp 316 89
imp 317 89
all 318
imp 319 89
all 320
s 142
+ 322 1
= 323 127
imp 324 89
all 325
imp 326 89
+ 51 1
= 328 17
imp 329 89
all 330
imp 331 89
s 161
+ 333 1
= 334 163
imp 335 89
all 336
imp 337 89
imp 123 338
imp 332 339
imp 327 340
all 341
all 342
all 343
all 344
= 7 17
imp 346 89
all 347
imp 348 89
imp 215 349
all 350
all 351
= 328 6
imp 353 89
all 354
imp 355 89
all 356
= 328 5
imp 358 89
all 359
imp 360 89
= 328 69
imp 362 89
all 363
imp 364 89
imp 361 365
imp 332 366
all 367
all 368
* 127 1
= 370 17
imp 371 89
all 372
imp 373 89
= 370 69
imp 375 89
all 376
imp 377 89
imp 374 378
all 379
all 380
all 381
= 25 69
imp 383 89
all 384
imp 385 89
imp 361 386
all 387
all 388
= 8 127
imp 390 89
all 391
imp 392 89
= 59 17
imp 394 89
all 395
imp 396 89
imp 393 397
imp 361 398
all 399
imp 136 89
imp 400 401
imp 402 89
imp 403 89
imp 361 404
imp 405 89
imp 406 89
all 407
imp 408 89
all 409
all 410
s 127
= 7 412
imp 413 89
all 414
imp 415 89
* 412 1
+ 417 5
= 418 17
imp 419 89
all 420
imp 421 89
imp 422 89
imp 416 423
imp 424 89
imp 425 89
all 426
imp 427 89
all 428
all 429
* 271 1
+ 431 5
= 432 142
imp 433 89
all 434
imp 435 89
imp 436 89
imp 275 437
imp 438 89
imp 439 284
all 440
all 441
all 442
all 443
imp 284 89
all 445
imp 446 89
all 447
all 448
all 449
imp 361 212
all 451
* 5 5
* 5 453
s 454
= 58 455
imp 456 89
all 457
imp 458 89
imp 361 459
all 460
* 127 17
* 462 59
* 163 70
= 463 464
all 465
all 466
all 467
all 468
= 328 142
imp 470 89
all 471
imp 472 89
= 8 142
imp 474 89
all 475
imp 476 89
= 59 285
imp 478 89
all 479
imp 480 89
imp 477 481
imp 361 482
all 483
= 25 127
imp 485 89
all 486
imp 487 89
* 183 285
s 489
* 490 5
* 412 285
s 492
* 493 1
s 494
= 491 495
imp 496 89
all 497
imp 498 89
imp 499 89
all 500
imp 501 89
imp 349 502
imp 488 503
imp 484 504
imp 473 505
all 506
all 507
all 508
all 509
s 70
* 5 511
+ 512 1
* 17 513
s 514
s 69
* 516 511
= 515 517
all 518
all 519
all 520
= 59 127
imp 522 89
all 523
imp 524 89
imp 219 525
imp 361 526
all 527
= 7 127
imp 529 89
all 530
imp 531 89
* 6 142
s 533
* 534 1
* 412 142
s 536
* 537 17
s 538
= 535 539
imp 540 89
all 541
imp 542 89
imp 532 543
all 544
imp 545 89
all 546
imp 547 89
imp 528 548
imp 332 549
all 550
all 551
s 417
+ 462 5
* 553 554
+ 17 555
* 1 554
+ 557 17
* 558 412
+ 559 5
= 556 560
all 561
all 562
all 563
all 564
= 184 537
imp 566 89
all 567
imp 568 89
* 1 537
+ 570 17
= 285 571
imp 572 89
all 573
imp 574 89
imp 575 89
imp 569 576
imp 577 89
* 537 1
= 579 5
imp 580 89
all 581
imp 582 89
+ 285 5
= 584 571
imp 585 89
all 586
imp 587 89
imp 588 89
imp 569 589
imp 590 89
imp 583 591
imp 578 592
all 593
all 594
all 595
all 596
all 597
= 328 127
imp 599 89
all 600
imp 601 89
= 59 142
imp 603 89
all 604
imp 605 89
imp 393 606
imp 361 607
all 608
= 5 571
imp 610 89
all 611
imp 612 89
imp 613 89
imp 569 614
imp 615 89
= 184 285
imp 617 89
all 618
imp 619 89
v n6
* 183 621
s 622
= 7 623
imp 624 89
all 625
imp 626 89
v n7
* 1 623
+ 629 5
= 628 630
imp 631 89
all 632
imp 633 89
imp 634 89
imp 627 635
imp 636 89
= 127 630
imp 638 89
all 639
imp 640 89
imp 641 89
imp 627 642
imp 643 89
imp 637 644
imp 620 645
all 646
all 647
imp 648 89
imp 616 649
imp 650 89
imp 651 89
all 652
imp 653 89
imp 393 654
imp 609 655
imp 602 656
all 657
all 658
all 659
all 660
imp 284 477
all 662
all 663
all 664
all 665
s 285
= 323 667
imp 668 89
all 669
imp 670 89
* 322 5
+ 672 127
= 673 285
* 322 1
+ 675 17
= 676 285
imp 677 219
imp 674 678
imp 671 679
all 680
all 681
all 682
all 683
all 684
all 685
= 184 412
imp 687 89
all 688
imp 689 89
+ 417 17
= 691 142
imp 692 89
all 693
imp 694 89
imp 695 89
imp 690 696
imp 697 89
= 418 142
imp 699 89
all 700
imp 701 89
imp 702 89
imp 416 703
imp 704 89
imp 705 119
imp 698 706
all 707
all 708
all 709
all 710
imp 284 439
all 712
all 713
all 714
all 715
= 7 537
imp 717 89
all 718
imp 719 89
+ 570 5
= 285 721
imp 722 89
all 723
imp 724 89
imp 725 89
imp 720 726
imp 727 89
imp 728 119
imp 578 729
all 730
all 731
all 732
all 733
all 734
= 143 5
imp 736 89
all 737
imp 738 89
* 183 142
s 740
= 7 741
imp 742 89
all 743
imp 744 89
* 1 741
+ 746 5
= 127 747
imp 748 89
all 749
imp 750 89
imp 751 89
imp 745 752
imp 753 89
imp 637 754
imp 620 755
all 756
all 757
imp 758 89
all 759
imp 760 89
imp 739 761
imp 400 762
imp 361 763
all 764
all 765
all 766
all 767
+ 412 1
s 672
= 769 770
imp 771 89
all 772
imp 773 89
* 1 770
+ 775 127
= 17 776
imp 777 89
all 778
imp 779 89
imp 780 89
imp 774 781
imp 782 89
= 184 621
imp 784 89
all 785
imp 786 89
* 183 628
s 788
= 7 789
imp 790 89
all 791
imp 792 89
v n8
* 1 789
+ 795 5
= 794 796
imp 797 89
all 798
imp 799 89
imp 800 89
imp 793 801
imp 802 89
imp 803 284
imp 787 804
all 805
all 806
imp 807 89
imp 783 808
imp 809 89
imp 810 89
all 811
imp 812 89
imp 813 89
all 814
imp 815 89
all 816
all 817
all 818
all 819
* 183 794
s 821
= 7 822
imp 823 89
all 824
imp 825 89
v n9
* 1 822
+ 828 5
= 827 829
imp 830 89
all 831
imp 832 89
imp 833 89
imp 826 834
imp 835 89
imp 836 637
imp 620 837
all 838
all 839
= 184 127
imp 841 89
all 842
imp 843 89
= 285 747
imp 845 89
all 846
imp 847 89
imp 848 89
imp 745 849
imp 850 89
imp 851 637
imp 844 852
imp 840 853
all 854
all 855
all 856
all 857
all 858
all 859
all 860
* 5 628
s 862
+ 863 1
= 864 291
imp 865 89
all 866
imp 867 89
+ 296 862
= 142 869
imp 870 89
all 871
imp 872 89
imp 873 89
imp 868 874
imp 875 89
imp 284 876
imp 787 877
all 878
all 879
imp 783 89
imp 880 881
imp 882 89
imp 883 89
imp 265 884
imp 885 89
imp 886 89
all 887
imp 888 89
imp 889 89
all 890
imp 891 89
s 621
= 184 893
imp 894 89
all 895
imp 896 89
imp 897 877
all 898
all 899
* 127 285
s 901
+ 902 1
s 322
* 904 5
s 905
= 903 906
imp 907 89
all 908
imp 909 89
* 1 906
+ 911 901
= 17 912
imp 913 89
all 914
imp 915 89
imp 916 89
imp 910 917
imp 918 89
imp 919 89
imp 900 920
imp 921 89
imp 922 89
imp 265 923
imp 924 89
imp 925 89
all 926
imp 927 89
imp 928 89
all 929
imp 930 89
imp 892 931
all 932
all 933
all 934
= 143 51
imp 936 89
all 937
imp 938 89
= 5 0
imp 939 940
= 17 0
imp 942 940
= 184 628
imp 944 89
all 945
imp 946 89
* 5 827
s 948
+ 949 1
= 950 291
imp 951 89
all 952
imp 953 89
+ 296 948
= 142 955
imp 956 89
all 957
imp 958 89
imp 959 89
imp 954 960
imp 961 89
imp 284 962
imp 947 963
all 964
all 965
* 667 5
s 967
= 769 968
imp 969 89
all 970
imp 971 89
* 1 968
+ 973 127
= 17 974
imp 975 89
all 976
imp 977 89
imp 978 89
imp 972 979
imp 980 89
imp 981 89
imp 966 982
imp 983 89
imp 984 89
imp 265 985
imp 986 89
imp 987 89
all 988
imp 989 89
imp 990 89
all 991
imp 992 89
= 64 127
imp 994 89
imp 993 995
imp 996 89
imp 997 89
all 998
imp 999 89
= 250 142
imp 1001 89
all 1002
imp 1003 89
imp 942 89
* 142 1
= 1006 5
imp 1007 89
all 1008
imp 1009 89
imp 1010 89
imp 1005 1011
imp 1004 1012
imp 1013 89
imp 1000 1014
imp 1015 89
imp 1016 89
imp 943 1017
imp 1018 89
imp 1019 89
imp 941 1020
imp 1021 89
imp 1022 89
all 1023
imp 1024 89
imp 1025 89
all 1026
imp 1027 89
all 1028
all 1029
+ 127 17
= 128 1031
imp 1032 89
all 1033
imp 1034 89
= 25 18
imp 1035 1036
+ 1031 1
= 1038 127
imp 1039 89
all 1040
imp 1041 89
imp 1042 206
imp 1043 89
imp 1037 1044
imp 1045 89
= 1 5
imp 1046 1047
all 1048
all 1049
all 1050
imp 892 89
all 1052
imp 1053 89
all 1054
all 1055
= 70 5
imp 1057 89
all 1058
imp 1059 89
= 370 5
imp 1061 89
all 1062
imp 1063 89
imp 1060 1064
imp 374 1065
all 1066
all 1067
all 1068
* 5 621
s 1070
+ 1071 1
= 1072 291
imp 1073 89
all 1074
imp 1075 89
+ 296 1070
= 142 1077
imp 1078 89
all 1079
imp 1080 89
imp 1081 89
imp 1076 1082
imp 1083 89
imp 284 1084
imp 269 1085
all 1086
all 1087
= 769 252
imp 1089 89
all 1090
imp 1091 89
+ 257 127
= 17 1093
imp 1094 89
all 1095
imp 1096 89
imp 1097 89
imp 1092 1098
imp 1099 89
imp 1100 89
imp 1088 1101
imp 1102 89
imp 1103 89
imp 265 1104
imp 1105 89
imp 1106 89
all 1107
imp 1108 89
imp 1109 89
all 1110
imp 1111 89
= 1 51
imp 1112 1113
all 1114
all 1115
= 769 906
imp 1117 89
all 1118
imp 1119 89
+ 911 127
= 17 1121
imp 1122 89
all 1123
imp 1124 89
imp 1125 89
imp 1120 1126
imp 1127 89
imp 1128 89
imp 900 1129
imp 1130 89
imp 1131 89
imp 265 1132
imp 1133 89
imp 1134 89
all 1135
imp 1136 89
imp 1137 89
all 1138
imp 1139 89
* 5 794
s 1141
+ 1142 1
= 1143 291
imp 1144 89
all 1145
imp 1146 89
+ 296 1141
= 142 1148
imp 1149 89
all 1150
imp 1151 89
imp 1152 89
imp 1147 1153
imp 1154 89
imp 284 1155
imp 947 1156
all 1157
all 1158
imp 1159 982
imp 1160 89
imp 1161 89
imp 265 1162
imp 1163 89
imp 1164 89
all 1165
imp 1166 89
imp 1167 89
all 1168
imp 1169 89
* 1 127
= 5 1171
imp 1172 89
imp 1170 1173
imp 1174 89
imp 1175 89
all 1176
imp 1177 89
imp 1140 1178
all 1179
all 1180
all 1181
= 323 968
imp 1183 89
all 1184
imp 1185 89
+ 973 142
= 17 1187
imp 1188 89
all 1189
imp 1190 89
imp 1191 89
imp 1186 1192
imp 1193 89
imp 1194 89
imp 1159 1195
imp 1196 89
imp 1197 89
imp 265 1198
imp 1199 89
imp 1200 89
all 1201
imp 1202 89
imp 1203 89
all 1204
imp 1205 89
imp 1170 119
imp 1206 1207
all 1208
all 1209
all 1210
all 1211
imp 787 963
all 1213
all 1214
imp 1215 881
imp 1216 89
imp 1217 89
imp 265 1218
imp 1219 89
imp 1220 89
all 1221
imp 1222 89
imp 1223 89
all 1224
imp 1225 89
+ 794 621
= 184 1227
imp 1228 89
all 1229
imp 1230 89
imp 1231 963
all 1232
all 1233
* 285 127
s 1235
+ 1236 1
+ 621 142
s 1238
* 1239 5
s 1240
= 1237 1241
imp 1242 89
all 1243
imp 1244 89
* 1 1241
+ 1246 1235
= 17 1247
imp 1248 89
all 1249
imp 1250 89
imp 1251 89
imp 1245 1252
imp 1253 89
imp 1254 89
imp 1234 1255
imp 1256 89
imp 1257 89
imp 265 1258
imp 1259 89
imp 1260 89
all 1261
imp 1262 89
imp 1263 89
all 1264
imp 1265 89
imp 1226 1266
all 1267
all 1268
imp 892 1269
all 1270
all 1271
all 1272
= 184 794
imp 1274 89
all 1275
imp 1276 89
imp 1277 963
all 1278
all 1279
* 893 5
s 1281
= 323 1282
imp 1283 89
all 1284
imp 1285 89
* 1 1282
+ 1287 142
= 17 1288
imp 1289 89
all 1290
imp 1291 89
imp 1292 89
imp 1286 1293
imp 1294 89
imp 1295 89
imp 1280 1296
imp 1297 89
imp 1298 89
imp 265 1299
imp 1300 89
imp 1301 89
all 1302
imp 1303 89
imp 1304 89
all 1305
imp 1306 89
imp 993 1060
imp 1307 1308
imp 147 1309
all 1310
all 1311
all 1312
all 1313
all 1314
* 462 1
= 1316 163
imp 1317 89
all 1318
imp 1319 89
imp 1320 1060
imp 1005 1321
all 1322
all 1323
all 1324
= 250 285
imp 1326 89
all 1327
imp 1328 89
v n10
* 5 1330
s 1331
+ 1332 1
= 1333 291
imp 1334 89
all 1335
imp 1336 89
+ 296 1331
= 142 1338
imp 1339 89
all 1340
imp 1341 89
imp 1342 89
imp 1337 1343
imp 1344 89
imp 284 1345
imp 947 1346
all 1347
all 1348
imp 1349 982
imp 1350 89
imp 1351 89
imp 265 1352
imp 1353 89
imp 1354 89
all 1355
imp 1356 89
imp 1357 89
all 1358
imp 1359 89
imp 1360 994
all 1361
* 285 1
= 1363 5
imp 1364 89
all 1365
imp 1366 89
imp 1367 89
= 184 827
imp 1369 89
all 1370
imp 1371 89
imp 1372 1346
all 1373
all 1374
s 628
* 1376 5
s 1377
= 769 1378
imp 1379 89
all 1380
imp 1381 89
* 1 1378
+ 1383 127
= 17 1384
imp 1385 89
all 1386
imp 1387 89
imp 1388 89
imp 1382 1389
imp 1390 89
imp 1391 89
imp 1375 1392
imp 1393 89
imp 1394 89
imp 265 1395
imp 1396 89
imp 1397 89
all 1398
imp 1399 89
imp 1400 89
all 1401
imp 1402 89
imp 1403 606
all 1404
= 143 17
imp 1406 89
all 1407
imp 1408 89
imp 1405 1409
imp 1409 1405
imp 1411 89
imp 1410 1412
imp 1413 89
imp 1368 1414
imp 1362 1415
imp 1005 1416
imp 1329 1417
all 1418
all 1419
all 1420
all 1421
all 1422
+ 285 1
= 1424 51
imp 1425 89
all 1426
imp 1427 89
imp 1428 942
= 127 0
imp 1430 942
imp 1277 1346
all 1432
all 1433
= 769 1282
imp 1435 89
all 1436
imp 1437 89
+ 1287 127
= 17 1439
imp 1440 89
all 1441
imp 1442 89
imp 1443 89
imp 1438 1444
imp 1445 89
imp 1446 89
imp 1434 1447
imp 1448 89
imp 1449 89
imp 265 1450
imp 1451 89
imp 1452 89
all 1453
imp 1454 89
imp 1455 89
all 1456
imp 1457 89
* 1 17
= 1459 142
imp 1460 89
imp 1458 1461
imp 1462 89
imp 1463 89
all 1464
imp 1465 89
imp 1430 89
= 1363 17
imp 1468 89
all 1469
imp 1470 89
imp 1471 89
imp 1467 1472
imp 1329 1473
imp 1474 89
imp 1466 1475
imp 1476 89
imp 1477 89
imp 1431 1478
imp 1479 89
imp 1480 89
imp 1429 1481
imp 1482 89
imp 993 994
imp 1483 1484
all 1485
all 1486
all 1487
all 1488
all 1489
all 1484
imp 1022 1491
all 1492
all 1493
all 1494
all 1495
imp 1022 1013
all 1497
all 1498
all 1499
all 1500
imp 993 606
all 1502
imp 1022 1503
all 1504
all 1505
all 1506
all 1507
= 128 51
imp 1509 89
all 1510
imp 1511 89
imp 1512 940
= 0 0
imp 1514 940
= 64 0
imp 1516 89
imp 1170 1517
imp 1518 89
imp 1519 89
all 1520
imp 1521 89
= 250 127
imp 1523 89
all 1524
imp 1525 89
imp 1514 89
imp 1064 89
imp 1527 1528
imp 1526 1529
imp 1530 89
imp 1522 1531
imp 1532 89
imp 1533 89
imp 1515 1534
imp 1535 89
imp 1536 89
imp 1513 1537
imp 1538 89
imp 1539 940
all 1540
all 1541
all 1542
imp 1022 941
all 1544
all 1545
all 1546
all 1547
+ 621 1
= 1549 51
imp 1550 89
all 1551
imp 1552 89
imp 1553 1430
= 142 0
imp 1555 1430
v n11
* 5 1557
s 1558
+ 1559 1
= 1560 291
imp 1561 89
all 1562
imp 1563 89
+ 296 1558
= 142 1565
imp 1566 89
all 1567
imp 1568 89
imp 1569 89
imp 1564 1570
imp 1571 89
imp 284 1572
imp 1372 1573
all 1574
all 1575
imp 1576 1392
imp 1577 89
imp 1578 89
imp 265 1579
imp 1580 89
imp 1581 89
all 1582
imp 1583 89
imp 1584 89
all 1585
imp 1586 89
= 1171 285
imp 1588 89
imp 1587 1589
imp 1590 89
imp 1591 89
all 1592
imp 1593 89
= 250 621
imp 1595 89
all 1596
imp 1597 89
imp 1555 89
* 621 1
= 1600 127
imp 1601 89
all 1602
imp 1603 89
imp 1604 89
imp 1599 1605
imp 1598 1606
imp 1607 89
imp 1594 1608
imp 1609 89
imp 1610 89
imp 1556 1611
imp 1612 89
imp 1613 89
imp 1554 1614
imp 1615 89
imp 1553 940
imp 1555 940
imp 947 1573
all 1619
all 1620
imp 1621 982
imp 1622 89
imp 1623 89
imp 265 1624
imp 1625 89
imp 1626 89
all 1627
imp 1628 89
imp 1629 89
all 1630
imp 1631 89
= 64 285
imp 1633 89
imp 1632 1634
imp 1635 89
imp 1636 89
all 1637
imp 1638 89
= 1600 5
imp 1640 89
all 1641
imp 1642 89
imp 1643 89
imp 1599 1644
imp 1598 1645
imp 1646 89
imp 1639 1647
imp 1648 89
imp 1649 89
imp 1618 1650
imp 1651 89
imp 1652 89
imp 1617 1653
imp 1654 89
= 127 5
imp 1655 1656
imp 1616 1657
all 1658
all 1659
all 1660
all 1661
all 1662
all 1663
imp 1655 89
all 1665
imp 1666 89
= 1 17
imp 1667 1668
all 1669
imp 1022 1670
all 1671
all 1672
all 1673
all 1674
imp 231 89
all 1676
imp 1677 89
imp 1678 206
all 1679
imp 397 397
imp 102 1681
all 1682
imp 1683 89
imp 92 1684
imp 1685 89
imp 1686 89
imp 102 1687
imp 1688 89
all 1689
+ 69 1
= 1691 127
imp 1692 89
imp 532 1693
imp 1694 89
imp 1695 89
all 1696
imp 1697 89
imp 1698 89
all 1699
imp 1700 89
imp 361 1701
all 1702
all 1703
= 1 127
imp 942 1705
+ 370 5
= 1707 142
imp 1708 89
all 1709
imp 1710 89
imp 1711 89
imp 532 1712
imp 1713 89
imp 602 1714
imp 1715 89
imp 1706 1716
imp 1717 89
imp 1695 1718
all 1719
all 1720
all 1721
all 1722
imp 940 1668
+ 70 5
= 1725 127
imp 1726 89
all 1727
imp 1728 89
imp 1729 89
imp 349 1730
imp 1731 89
imp 332 1732
imp 1733 89
imp 1724 1734
imp 1735 89
imp 1736 89
all 1737
imp 1738 89
all 1739
all 1740
imp 525 397
imp 606 1742
all 1743
imp 1744 89
imp 397 1745
imp 1746 89
imp 1747 89
imp 525 1748
imp 1749 89
imp 606 397
imp 525 1751
all 1752
imp 1753 89
imp 525 1754
imp 1755 89
imp 1756 89
imp 397 1757
imp 1758 89
imp 1750 1759
all 1760
all 1761
all 1762
= 370 18
imp 1764 89
all 1765
imp 1766 89
imp 1767 1064
imp 374 1768
all 1769
all 1770
all 1771
imp 1767 374
imp 1064 1773
all 1774
all 1775
all 1776
+ 17 163
+ 0 370
= 1778 1779
imp 1780 89
all 1781
imp 1782 89
imp 1783 89
all 1784
imp 1785 89
imp 1786 1060
all 1787
all 1788
* 285 5
+ 142 1790
+ 127 1363
= 1791 1792
imp 1793 89
all 1794
imp 1795 89
imp 1796 89
all 1797
imp 1798 89
+ 127 1790
+ 17 1363
= 1800 1801
imp 1802 89
all 1803
imp 1804 89
imp 1805 89
all 1806
imp 1807 89
= 1791 1801
imp 1809 89
all 1810
imp 1811 89
imp 1812 89
all 1813
imp 1814 89
imp 1808 1815
imp 1799 1816
all 1817
all 1818
all 1819
all 1820
* 142 5
+ 127 1822
+ 17 1006
= 1823 1824
imp 1825 89
all 1826
imp 1827 89
imp 1828 89
all 1829
imp 1830 89
+ 17 1822
+ 127 1006
= 1832 1833
imp 1834 89
all 1835
imp 1836 89
imp 1837 89
all 1838
imp 1839 89
imp 1831 1840
all 1841
all 1842
all 1843
= 1006 127
imp 1845 89
all 1846
imp 1847 89
imp 1831 1808
imp 1848 1849
all 1850
all 1851
all 1852
all 1853
imp 1060 1786
all 1855
all 1856
imp 481 397
imp 606 1858
all 1859
imp 1860 89
imp 606 1861
imp 1862 89
imp 1863 89
imp 525 1864
imp 1865 89
imp 525 1858
all 1867
imp 1868 89
imp 606 1869
imp 1870 89
imp 1871 89
imp 397 1872
imp 1873 89
imp 1866 1874
imp 1799 1875
all 1876
all 1877
all 1878
all 1879
= 7 142
imp 1881 89
all 1882
imp 1883 89
+ 462 1
= 1885 142
imp 1886 89
imp 1884 1887
imp 1888 89
imp 1889 89
all 1890
imp 1891 89
imp 602 1892
imp 1893 89
imp 943 1894
imp 1895 89
imp 1695 1896
all 1897
all 1898
all 1899
all 1900
imp 940 206
imp 332 1698
imp 1903 89
imp 1902 1904
imp 1905 89
imp 1906 89
all 1907
imp 1908 89
all 1909
all 1910
= 769 285
imp 1912 89
all 1913
imp 1914 89
* 142 127
+ 1916 17
= 1917 285
imp 1918 89
imp 1915 1919
imp 1920 89
= 7 285
imp 1922 89
all 1923
imp 1924 89
+ 1822 1
= 1926 285
imp 1927 89
imp 1925 1928
imp 1929 89
= 17 1
imp 1931 89
imp 1656 1932
imp 1933 89
imp 1930 1934
imp 1921 1935
all 1936
all 1937
all 1938
all 1939
all 1940
all 1941
imp 1718 1695
imp 1896 1943
imp 602 1944
all 1945
all 1946
all 1947
all 1948
imp 1718 1692
imp 1896 1950
all 1951
all 1952
all 1953
all 1954
+ 142 370
= 1778 1956
imp 1957 89
all 1958
imp 1959 89
imp 1960 89
all 1961
imp 1962 89
imp 1736 1963
all 1964
all 1965
all 1966
= 5 17
imp 1430 1968
= 184 142
imp 1970 89
all 1971
imp 1972 89
+ 1006 17
= 1974 127
imp 1975 89
all 1976
imp 1977 89
imp 1978 89
imp 1973 1979
imp 1980 89
imp 473 1981
imp 1982 89
imp 1969 1983
imp 1984 89
imp 481 1751
all 1986
imp 1987 89
imp 525 1988
imp 1989 89
imp 1990 89
imp 606 1991
imp 1992 89
imp 1874 1993
imp 1985 1994
all 1995
all 1996
all 1997
all 1998
imp 1750 89
all 2000
imp 2001 89
imp 488 2002
all 2003
all 2004
all 2005
all 2002
all 2007
imp 1060 1320
all 2009
all 2010
all 2011
= 370 285
imp 2013 89
all 2014
imp 2015 89
= 370 142
imp 2017 89
all 2018
imp 2019 89
= 59 621
imp 2021 89
all 2022
imp 2023 89
imp 481 606
imp 2024 2025
all 2026
imp 2027 89
imp 2020 2028
imp 2029 89
imp 2030 89
imp 2016 2031
imp 2032 89
* 17 285
= 59 2034
imp 2035 89
all 2036
imp 2037 89
* 17 142
= 59 2039
imp 2040 89
all 2041
imp 2042 89
* 17 127
= 59 2044
imp 2045 89
all 2046
imp 2047 89
imp 2043 2048
imp 2038 2049
imp 2033 2050
all 2051
all 2052
all 2053
all 2054
all 2055
imp 119 1060
all 2057
all 2058
imp 397 1113
imp 525 2060
all 2061
= 55 17
imp 2063 89
all 2064
imp 2065 89
= 59 51
imp 2067 89
all 2068
imp 2069 89
imp 397 2070
imp 525 2071
all 2072
imp 2073 89
imp 97 2074
imp 2075 89
imp 2076 89
imp 2066 2077
imp 2078 89
imp 2062 2079
all 2080
all 2081
imp 525 1113
imp 397 2083
all 2084
= 59 462
imp 2086 89
all 2087
imp 2088 89
imp 2089 525
imp 525 2089
imp 2091 89
imp 2090 2092
imp 2093 89
imp 2085 2094
all 2095
all 2096
all 2097
imp 606 1113
imp 397 2099
all 2100
imp 2089 397
imp 397 2089
imp 2103 89
imp 2102 2104
imp 2105 89
imp 2101 2106
all 2107
all 2108
all 2109
imp 1113 89
imp 2111 1705
imp 606 2112
all 2113
imp 2114 89
imp 1526 2115
imp 2116 89
imp 374 89
imp 378 89
imp 1528 2119
imp 2118 2120
imp 2117 2121
all 2122
all 2123
all 2124
= 250 628
imp 2126 89
all 2127
imp 2128 89
= 59 794
imp 2130 89
all 2131
imp 2132 89
= 1 628
imp 2111 2134
imp 2133 2135
all 2136
imp 2137 89
imp 2129 2138
imp 2139 89
= 285 0
imp 2141 89
+ 628 1
= 2143 51
imp 2144 89
all 2145
imp 2146 89
imp 2147 1430
imp 2141 1430
v n12
* 5 2150
s 2151
+ 2152 1
= 2153 291
imp 2154 89
all 2155
imp 2156 89
+ 296 2151
= 142 2158
imp 2159 89
all 2160
imp 2161 89
imp 2162 89
imp 2157 2163
imp 2164 89
imp 284 2165
imp 1372 2166
all 2167
all 2168
imp 2169 1392
imp 2170 89
imp 2171 89
imp 265 2172
imp 2173 89
imp 2174 89
all 2175
imp 2176 89
imp 2177 89
all 2178
imp 2179 89
= 1459 621
imp 2181 89
imp 2180 2182
imp 2183 89
imp 2184 89
all 2185
imp 2186 89
* 628 1
= 2188 17
imp 2189 89
all 2190
imp 2191 89
imp 2192 89
imp 2142 2193
imp 2129 2194
imp 2195 89
imp 2187 2196
imp 2197 89
imp 2198 89
imp 2149 2199
imp 2200 89
imp 2201 89
imp 2148 2202
imp 2203 89
imp 2147 942
imp 1555 942
imp 1277 2166
all 2207
all 2208
imp 2209 1447
imp 2210 89
imp 2211 89
imp 265 2212
imp 2213 89
imp 2214 89
all 2215
imp 2216 89
imp 2217 89
all 2218
imp 2219 89
imp 2220 1634
imp 2221 89
imp 2222 89
all 2223
imp 2224 89
= 2188 5
imp 2226 89
all 2227
imp 2228 89
imp 2229 89
imp 1599 2230
imp 2129 2231
imp 2232 89
imp 2225 2233
imp 2234 89
imp 2235 89
imp 2206 2236
imp 2237 89
imp 2238 89
imp 2205 2239
imp 2240 89
= 1031 0
imp 2147 2242
* 285 142
= 2244 0
imp 2245 2242
+ 827 794
= 184 2247
imp 2248 89
all 2249
imp 2250 89
imp 2251 2166
all 2252
all 2253
+ 628 621
s 2255
* 2256 5
s 2257
= 769 2258
imp 2259 89
all 2260
imp 2261 89
* 1 2258
+ 2263 127
= 17 2264
imp 2265 89
all 2266
imp 2267 89
imp 2268 89
imp 2262 2269
imp 2270 89
imp 2271 89
imp 2254 2272
imp 2273 89
imp 2274 89
imp 265 2275
imp 2276 89
imp 2277 89
all 2278
imp 2279 89
imp 2280 89
all 2281
imp 2282 89
* 1 69
* 621 285
= 2284 2285
imp 2286 89
imp 2283 2287
imp 2288 89
imp 2289 89
all 2290
imp 2291 89
imp 2245 89
= 2188 69
imp 2294 89
all 2295
imp 2296 89
imp 2297 89
imp 2293 2298
imp 2129 2299
imp 2300 89
imp 2292 2301
imp 2302 89
imp 2303 89
imp 2246 2304
imp 2305 89
imp 2306 89
imp 2243 2307
imp 2308 89
imp 2241 2309
imp 2204 2310
imp 1599 2311
imp 2142 2312
imp 2140 2313
all 2314
all 2315
all 2316
all 2317
all 2318
all 2319
all 2320
imp 940 89
imp 2245 1430
= 64 2285
imp 2324 89
imp 2180 2325
imp 2326 89
imp 2327 89
all 2328
imp 2329 89
imp 2293 2230
imp 2129 2331
imp 2332 89
imp 2330 2333
imp 2334 89
imp 2335 89
imp 2323 2336
imp 2337 89
imp 2338 89
imp 2148 2339
imp 2340 89
imp 2341 89
all 2342
imp 2343 89
imp 2141 942
= 64 621
imp 2346 89
imp 2220 2347
imp 2348 89
imp 2349 89
all 2350
imp 2351 89
imp 2142 2230
imp 2129 2353
imp 2354 89
imp 2352 2355
imp 2356 89
imp 2357 89
imp 2345 2358
imp 2359 89
imp 2360 89
imp 2205 2361
imp 2362 89
imp 2363 89
all 2364
imp 2365 89
imp 2147 940
imp 947 2166
all 2368
all 2369
imp 2370 982
imp 2371 89
imp 2372 89
imp 265 2373
imp 2374 89
imp 2375 89
all 2376
imp 2377 89
imp 2378 89
all 2379
imp 2380 89
imp 2381 1634
imp 2382 89
imp 2383 89
all 2384
imp 2385 89
imp 2386 2233
imp 2387 89
imp 2388 89
imp 1618 2389
imp 2390 89
imp 2391 89
imp 2367 2392
imp 2393 89
imp 2394 89
all 2395
imp 2396 89
= 17 8
imp 2397 2398
imp 2366 2399
imp 2344 2400
all 2401
all 2402
all 2403
imp 207 2404
imp 2322 2405
imp 2117 2406
all 2407
all 2408
all 2409
= 48 5
imp 2411 89
all 2412
imp 2413 89
imp 2414 206
all 2415
imp 942 206
+ 163 1
= 2418 142
imp 2419 89
imp 1884 2420
imp 2421 89
imp 2422 89
all 2423
imp 2424 89
imp 602 2425
imp 2426 89
imp 2417 2427
imp 2428 89
imp 2429 119
imp 1896 2430
all 2431
all 2432
all 2433
all 2434
imp 1539 89
all 2436
imp 2437 89
imp 2438 206
all 2439
all 2440
= 1691 0
imp 2442 89
imp 532 2443
imp 2444 89
imp 2445 89
all 2446
imp 2447 89
imp 332 2448
imp 2449 89
imp 1902 2450
imp 2451 89
imp 2452 206
all 2453
all 2454
imp 488 216
imp 132 206
imp 2457 89
imp 2456 2458
imp 2459 89
imp 2460 2457
all 2461
all 2462
all 2463
imp 2141 1555
= 328 621
imp 2466 89
all 2467
imp 2468 89
= 7 628
imp 2470 89
all 2471
imp 2472 89
+ 2285 1
= 2474 628
imp 2475 89
imp 2473 2476
imp 2477 89
imp 2478 89
all 2479
imp 2480 89
imp 2469 2481
imp 2482 89
imp 2465 2483
imp 2484 89
+ 827 1
= 2486 51
imp 2487 89
all 2488
imp 2489 89
imp 2490 1555
= 184 1330
imp 2492 89
all 2493
imp 2494 89
v n14
* 5 2496
s 2497
+ 2498 1
= 2499 291
imp 2500 89
all 2501
imp 2502 89
+ 296 2497
= 142 2504
imp 2505 89
all 2506
imp 2507 89
imp 2508 89
imp 2503 2509
imp 2510 89
imp 284 2511
imp 2495 2512
all 2513
all 2514
s 794
* 2516 5
s 2517
= 769 2518
imp 2519 89
all 2520
imp 2521 89
* 1 2518
+ 2523 127
= 17 2524
imp 2525 89
all 2526
imp 2527 89
imp 2528 89
imp 2522 2529
imp 2530 89
imp 2531 89
imp 2515 2532
imp 2533 89
imp 2534 89
imp 265 2535
imp 2536 89
imp 2537 89
all 2538
imp 2539 89
imp 2540 89
all 2541
imp 2542 89
imp 2543 2347
imp 2544 89
imp 2545 89
all 2546
imp 2547 89
= 250 827
imp 2549 89
all 2550
imp 2551 89
* 827 1
= 2553 5
imp 2554 89
all 2555
imp 2556 89
imp 2557 89
imp 2142 2558
imp 2552 2559
imp 2560 89
imp 2548 2561
imp 2562 89
imp 2563 89
imp 2465 2564
imp 2565 89
imp 2566 89
imp 2491 2567
imp 2568 89
imp 2569 89
all 2570
imp 2571 89
imp 2490 1430
= 628 0
imp 2574 1430
imp 1372 2512
all 2576
all 2577
imp 2578 1392
imp 2579 89
imp 2580 89
imp 265 2581
imp 2582 89
imp 2583 89
all 2584
imp 2585 89
imp 2586 89
all 2587
imp 2588 89
= 64 794
imp 2590 89
imp 2589 2591
imp 2592 89
imp 2593 89
all 2594
imp 2595 89
imp 2574 89
imp 2597 2558
imp 2552 2598
imp 2599 89
imp 2596 2600
imp 2601 89
imp 2602 89
imp 2575 2603
imp 2604 89
imp 2605 89
imp 2573 2606
imp 2607 89
imp 2608 89
all 2609
imp 2610 89
imp 2490 942
= 621 0
imp 2613 942
imp 1277 2512
all 2615
all 2616
imp 2617 1447
imp 2618 89
imp 2619 89
imp 265 2620
imp 2621 89
imp 2622 89
all 2623
imp 2624 89
imp 2625 89
all 2626
imp 2627 89
= 64 628
imp 2629 89
imp 2628 2630
imp 2631 89
imp 2632 89
all 2633
imp 2634 89
imp 2613 89
imp 2636 2558
imp 2552 2637
imp 2638 89
imp 2635 2639
imp 2640 89
imp 2641 89
imp 2614 2642
imp 2643 89
imp 2644 89
imp 2612 2645
imp 2646 89
imp 2647 89
all 2648
imp 2649 89
= 127 1
imp 2460 2651
imp 2650 2652
imp 2611 2653
imp 2572 2654
imp 2485 2655
all 2656
all 2657
all 2658
all 2659
all 2660
imp 397 2661
imp 2117 2662
all 2663
all 2664
all 2665
imp 892 361
all 2667
all 2668
imp 361 2669
all 2670
imp 207 123
imp 1060 2672
all 2673
all 2674
imp 397 119
imp 1060 2676
all 2677
all 2678
imp 2070 1113
all 2680
imp 206 940
= 52 5
imp 2683 89
imp 1170 2684
imp 2685 89
imp 2686 89
all 2687
imp 2688 89
= 370 51
imp 2690 89
all 2691
imp 2692 89
imp 2693 89
imp 207 2694
imp 1526 2695
imp 2696 89
imp 2689 2697
imp 2698 89
imp 2699 89
imp 2682 2700
imp 2701 89
imp 2702 89
imp 1513 2703
imp 2704 89
imp 892 2705
imp 1526 2706
all 2707
all 2708
all 2709
= 250 17
imp 2711 89
all 2712
imp 2713 89
imp 1428 940
imp 1360 995
imp 2716 89
imp 2717 89
all 2718
imp 2719 89
imp 1005 1368
imp 1329 2721
imp 2722 89
imp 2720 2723
imp 2724 89
imp 2725 89
imp 943 2726
imp 2727 89
imp 2728 89
imp 2715 2729
imp 2730 89
imp 2731 89
all 2732
imp 2733 89
imp 2734 1668
imp 1206 2735
all 2736
all 2737
imp 2714 2738
all 2739
all 2740
= 184 51
imp 2742 89
all 2743
imp 2744 89
imp 2745 305
all 2746
all 2747
* 249 5
s 2749
= 769 2750
imp 2751 89
all 2752
imp 2753 89
* 1 2750
+ 2755 127
= 17 2756
imp 2757 89
all 2758
imp 2759 89
imp 2760 89
imp 2754 2761
imp 2762 89
imp 2763 89
imp 2748 2764
imp 2765 89
imp 2766 89
imp 265 2767
imp 2768 89
imp 2769 89
all 2770
imp 2771 89
imp 2772 89
all 2773
imp 2774 89
all 2775
= 250 5
imp 2777 89
all 2778
imp 2779 89
imp 1170 995
imp 2781 89
imp 2782 89
all 2783
imp 2784 89
imp 1005 1528
imp 1526 2786
imp 2787 89
imp 2785 2788
imp 2789 89
imp 2790 89
imp 943 2791
imp 2792 89
imp 2793 89
imp 1513 2794
imp 2795 89
imp 2796 89
all 2797
imp 2798 89
imp 2799 1113
all 2800
imp 2780 2801
all 2802
+ 794 1
= 2804 51
imp 2805 89
all 2806
imp 2807 89
imp 2808 940
imp 2574 940
v n13
* 5 2811
s 2812
+ 2813 1
= 2814 291
imp 2815 89
all 2816
imp 2817 89
+ 296 2812
= 142 2819
imp 2820 89
all 2821
imp 2822 89
imp 2823 89
imp 2818 2824
imp 2825 89
imp 284 2826
imp 947 2827
all 2828
all 2829
imp 2830 982
imp 2831 89
imp 2832 89
imp 265 2833
imp 2834 89
imp 2835 89
all 2836
imp 2837 89
imp 2838 89
all 2839
imp 2840 89
imp 2841 2591
imp 2842 89
imp 2843 89
all 2844
imp 2845 89
= 250 794
imp 2847 89
all 2848
imp 2849 89
* 794 1
= 2851 5
imp 2852 89
all 2853
imp 2854 89
imp 2855 89
imp 2597 2856
imp 2850 2857
imp 2858 89
imp 2846 2859
imp 2860 89
imp 2861 89
imp 2810 2862
imp 2863 89
imp 2864 89
imp 2809 2865
imp 2866 89
imp 2867 89
all 2868
imp 2869 89
imp 2870 89
all 2871
imp 2490 940
imp 947 2512
all 2874
all 2875
imp 2876 982
imp 2877 89
imp 2878 89
imp 265 2879
imp 2880 89
imp 2881 89
all 2882
imp 2883 89
imp 2884 89
all 2885
imp 2886 89
imp 2887 995
imp 2888 89
imp 2889 89
all 2890
imp 2891 89
imp 1005 2558
imp 2552 2893
imp 2894 89
imp 2892 2895
imp 2896 89
imp 2897 89
imp 943 2898
imp 2899 89
imp 2900 89
imp 2873 2901
imp 2902 89
imp 2903 89
all 2904
imp 2905 89
imp 2906 89
all 2907
imp 2908 89
hyp
spec 1029 285 2910
spec 2909 285 2911
= 13 17
imp 393 2913
imp 136 940
imp 2915 89
imp 2914 2916
imp 2917 89
imp 2808 1430
imp 2613 1430
imp 1372 2827
all 2921
all 2922
imp 2923 1392
imp 2924 89
imp 2925 89
imp 265 2926
imp 2927 89
imp 2928 89
all 2929
imp 2930 89
imp 2931 89
all 2932
imp 2933 89
imp 2934 2630
imp 2935 89
imp 2936 89
all 2937
imp 2938 89
imp 2636 2856
imp 2850 2940
imp 2941 89
imp 2939 2942
imp 2943 89
imp 2944 89
imp 2920 2945
imp 2946 89
imp 2947 89
imp 2919 2948
imp 2949 89
imp 2950 89
all 2951
imp 2952 89
imp 2808 1555
imp 2495 2827
all 2955
all 2956
imp 2957 2532
imp 2958 89
imp 2959 89
imp 265 2960
imp 2961 89
imp 2962 89
all 2963
imp 2964 89
imp 2965 89
all 2966
imp 2967 89
imp 2968 2347
imp 2969 89
imp 2970 89
all 2971
imp 2972 89
imp 2142 2856
imp 2850 2974
imp 2975 89
imp 2973 2976
imp 2977 89
imp 2978 89
imp 2465 2979
imp 2980 89
imp 2981 89
imp 2954 2982
imp 2983 89
imp 2984 89
all 2985
imp 2986 89
imp 2613 1555
= 328 628
imp 2989 89
all 2990
imp 2991 89
= 7 794
imp 2993 89
all 2994
imp 2995 89
* 628 285
+ 2997 1
= 2998 621
imp 2999 89
imp 2996 3000
imp 3001 89
imp 3002 89
all 3003
imp 3004 89
imp 2992 3005
imp 3006 89
imp 2988 3007
imp 3008 89
imp 2574 2141
= 328 794
imp 3011 89
all 3012
imp 3013 89
= 7 827
imp 3015 89
all 3016
imp 3017 89
* 794 621
+ 3019 1
= 3020 628
imp 3021 89
imp 3018 3022
imp 3023 89
imp 3024 89
all 3025
imp 3026 89
imp 3014 3027
imp 3028 89
imp 3010 3029
imp 3030 89
imp 2490 2141
imp 2613 2141
= 184 1557
imp 3034 89
all 3035
imp 3036 89
imp 3037 2512
all 3038
all 3039
s 827
* 3041 5
s 3042
= 769 3043
imp 3044 89
all 3045
imp 3046 89
* 1 3043
+ 3048 127
= 17 3049
imp 3050 89
all 3051
imp 3052 89
imp 3053 89
imp 3047 3054
imp 3055 89
imp 3056 89
imp 3040 3057
imp 3058 89
imp 3059 89
imp 265 3060
imp 3061 89
imp 3062 89
all 3063
imp 3064 89
imp 3065 89
all 3066
imp 3067 89
imp 3068 2630
imp 3069 89
imp 3070 89
all 3071
imp 3072 89
imp 3073 2639
imp 3074 89
imp 3075 89
imp 3033 3076
imp 3077 89
imp 3078 89
imp 3032 3079
imp 3080 89
imp 3081 89
all 3082
imp 3083 89
imp 2574 1555
imp 2543 2591
imp 3086 89
imp 3087 89
all 3088
imp 3089 89
imp 3090 2600
imp 3091 89
imp 3092 89
imp 3085 3093
imp 3094 89
imp 3095 89
imp 2491 3096
imp 3097 89
imp 3098 89
all 3099
imp 3100 89
= 794 0
imp 3102 942
= 64 827
imp 3104 89
imp 2628 3105
imp 3106 89
imp 3107 89
all 3108
imp 3109 89
imp 3102 89
imp 3111 2558
imp 2552 3112
imp 3113 89
imp 3110 3114
imp 3115 89
imp 3116 89
imp 3103 3117
imp 3118 89
imp 3119 89
imp 2612 3120
imp 3121 89
imp 3122 89
all 3123
imp 3124 89
= 25 142
imp 3126 89
all 3127
imp 3128 89
imp 3129 390
imp 1409 206
imp 3131 89
imp 3130 3132
imp 3133 89
= 142 1
imp 3134 3135
imp 3125 3136
imp 3101 3137
imp 3084 3138
imp 3031 3139
imp 3102 2613
= 328 827
imp 3142 89
all 3143
imp 3144 89
= 7 1330
imp 3146 89
all 3147
imp 3148 89
* 827 628
+ 3150 1
= 3151 794
imp 3152 89
imp 3149 3153
imp 3154 89
imp 3155 89
all 3156
imp 3157 89
imp 3145 3158
imp 3159 89
imp 3141 3160
imp 3161 89
+ 1330 1
= 3163 51
imp 3164 89
all 3165
imp 3166 89
imp 3167 2613
imp 2574 2613
= 184 2150
imp 3170 89
all 3171
imp 3172 89
v n15
* 5 3174
s 3175
+ 3176 1
= 3177 291
imp 3178 89
all 3179
imp 3180 89
+ 296 3175
= 142 3182
imp 3183 89
all 3184
imp 3185 89
imp 3186 89
imp 3181 3187
imp 3188 89
imp 284 3189
imp 3173 3190
all 3191
all 3192
s 1330
* 3194 5
s 3195
= 769 3196
imp 3197 89
all 3198
imp 3199 89
* 1 3196
+ 3201 127
= 17 3202
imp 3203 89
all 3204
imp 3205 89
imp 3206 89
imp 3200 3207
imp 3208 89
imp 3209 89
imp 3193 3210
imp 3211 89
imp 3212 89
imp 265 3213
imp 3214 89
imp 3215 89
all 3216
imp 3217 89
imp 3218 89
all 3219
imp 3220 89
imp 3221 2591
imp 3222 89
imp 3223 89
all 3224
imp 3225 89
= 250 1330
imp 3227 89
all 3228
imp 3229 89
* 1330 1
= 3231 5
imp 3232 89
all 3233
imp 3234 89
imp 3235 89
imp 2597 3236
imp 3230 3237
imp 3238 89
imp 3226 3239
imp 3240 89
imp 3241 89
imp 3169 3242
imp 3243 89
imp 3244 89
imp 3168 3245
imp 3246 89
imp 3247 89
all 3248
imp 3249 89
imp 3167 2141
imp 3102 2141
imp 3037 3190
all 3253
all 3254
imp 3255 3057
imp 3256 89
imp 3257 89
imp 265 3258
imp 3259 89
imp 3260 89
all 3261
imp 3262 89
imp 3263 89
all 3264
imp 3265 89
imp 3266 3105
imp 3267 89
imp 3268 89
all 3269
imp 3270 89
imp 3111 3236
imp 3230 3272
imp 3273 89
imp 3271 3274
imp 3275 89
imp 3276 89
imp 3252 3277
imp 3278 89
imp 3279 89
imp 3251 3280
imp 3281 89
imp 3282 89
all 3283
imp 3284 89
imp 3167 942
= 827 0
imp 3287 942
imp 1277 3190
all 3289
all 3290
imp 3291 1447
imp 3292 89
imp 3293 89
imp 265 3294
imp 3295 89
imp 3296 89
all 3297
imp 3298 89
imp 3299 89
all 3300
imp 3301 89
= 64 1330
imp 3303 89
imp 3302 3304
imp 3305 89
imp 3306 89
all 3307
imp 3308 89
imp 3287 89
imp 3310 3236
imp 3230 3311
imp 3312 89
imp 3309 3313
imp 3314 89
imp 3315 89
imp 3288 3316
imp 3317 89
imp 3318 89
imp 3286 3319
imp 3320 89
imp 3321 89
all 3322
imp 3323 89
= 25 285
imp 3325 89
all 3326
imp 3327 89
imp 3328 474
= 1424 17
imp 3330 89
all 3331
imp 3332 89
imp 3333 206
imp 3334 89
imp 3329 3335
imp 3336 89
= 285 1
imp 3337 3338
imp 3324 3339
imp 3285 3340
imp 3250 3341
imp 3162 3342
all 3343
imp 3287 2574
= 328 1330
imp 3346 89
all 3347
imp 3348 89
= 7 1557
imp 3350 89
all 3351
imp 3352 89
* 1330 794
+ 3354 1
= 3355 827
imp 3356 89
imp 3353 3357
imp 3358 89
imp 3359 89
all 3360
imp 3361 89
imp 3349 3362
imp 3363 89
imp 3345 3364
imp 3365 89
+ 1557 1
= 3367 51
imp 3368 89
all 3369
imp 3370 89
imp 3371 2574
imp 3102 2574
= 184 2811
imp 3374 89
all 3375
imp 3376 89
v n16
* 5 3378
s 3379
+ 3380 1
= 3381 291
imp 3382 89
all 3383
imp 3384 89
+ 296 3379
= 142 3386
imp 3387 89
all 3388
imp 3389 89
imp 3390 89
imp 3385 3391
imp 3392 89
imp 284 3393
imp 3377 3394
all 3395
all 3396
s 1557
* 3398 5
s 3399
= 769 3400
imp 3401 89
all 3402
imp 3403 89
* 1 3400
+ 3405 127
= 17 3406
imp 3407 89
all 3408
imp 3409 89
imp 3410 89
imp 3404 3411
imp 3412 89
imp 3413 89
imp 3397 3414
imp 3415 89
imp 3416 89
imp 265 3417
imp 3418 89
imp 3419 89
all 3420
imp 3421 89
imp 3422 89
all 3423
imp 3424 89
imp 3425 3105
imp 3426 89
imp 3427 89
all 3428
imp 3429 89
= 250 1557
imp 3431 89
all 3432
imp 3433 89
* 1557 1
= 3435 5
imp 3436 89
all 3437
imp 3438 89
imp 3439 89
imp 3111 3440
imp 3434 3441
imp 3442 89
imp 3430 3443
imp 3444 89
imp 3445 89
imp 3373 3446
imp 3447 89
imp 3448 89
imp 3372 3449
imp 3450 89
imp 3451 89
all 3452
imp 3453 89
imp 3371 1430
imp 3287 1430
imp 1372 3394
all 3457
all 3458
imp 3459 1392
imp 3460 89
imp 3461 89
imp 265 3462
imp 3463 89
imp 3464 89
all 3465
imp 3466 89
imp 3467 89
all 3468
imp 3469 89
imp 3470 3304
imp 3471 89
imp 3472 89
all 3473
imp 3474 89
imp 3310 3440
imp 3434 3476
imp 3477 89
imp 3475 3478
imp 3479 89
imp 3480 89
imp 3456 3481
imp 3482 89
imp 3483 89
imp 3455 3484
imp 3485 89
imp 3486 89
all 3487
imp 3488 89
imp 3371 942
= 1330 0
imp 3491 942
imp 1277 3394
all 3493
all 3494
imp 3495 1447
imp 3496 89
imp 3497 89
imp 265 3498
imp 3499 89
imp 3500 89
all 3501
imp 3502 89
imp 3503 89
all 3504
imp 3505 89
= 64 1557
imp 3507 89
imp 3506 3508
imp 3509 89
imp 3510 89
all 3511
imp 3512 89
imp 3491 89
imp 3514 3440
imp 3434 3515
imp 3516 89
imp 3513 3517
imp 3518 89
imp 3519 89
imp 3492 3520
imp 3521 89
imp 3522 89
imp 3490 3523
imp 3524 89
imp 3525 89
all 3526
imp 3527 89
= 621 1
imp 2460 3529
imp 3528 3530
imp 3489 3531
imp 3454 3532
imp 3366 3533
all 3534
all 3535
imp 3491 3102
= 328 1557
imp 3538 89
all 3539
imp 3540 89
= 7 2150
imp 3542 89
all 3543
imp 3544 89
* 1557 827
+ 3546 1
= 3547 1330
imp 3548 89
imp 3545 3549
imp 3550 89
imp 3551 89
all 3552
imp 3553 89
imp 3541 3554
imp 3555 89
imp 3537 3556
imp 3557 89
+ 2150 1
= 3559 51
imp 3560 89
all 3561
imp 3562 89
imp 3563 1555
imp 3287 1555
v n17
* 5 3566
s 3567
+ 3568 1
= 3569 291
imp 3570 89
all 3571
imp 3572 89
+ 296 3567
= 142 3574
imp 3575 89
all 3576
imp 3577 89
imp 3578 89
imp 3573 3579
imp 3580 89
imp 284 3581
imp 2495 3582
all 3583
all 3584
imp 3585 2532
imp 3586 89
imp 3587 89
imp 265 3588
imp 3589 89
imp 3590 89
all 3591
imp 3592 89
imp 3593 89
all 3594
imp 3595 89
imp 3596 3304
imp 3597 89
imp 3598 89
all 3599
imp 3600 89
= 250 2150
imp 3602 89
all 3603
imp 3604 89
* 2150 1
= 3606 5
imp 3607 89
all 3608
imp 3609 89
imp 3610 89
imp 3310 3611
imp 3605 3612
imp 3613 89
imp 3601 3614
imp 3615 89
imp 3616 89
imp 3565 3617
imp 3618 89
imp 3619 89
imp 3564 3620
imp 3621 89
imp 3622 89
all 3623
imp 3624 89
imp 3563 1430
imp 3491 1430
imp 1372 3582
all 3628
all 3629
imp 3630 1392
imp 3631 89
imp 3632 89
imp 265 3633
imp 3634 89
imp 3635 89
all 3636
imp 3637 89
imp 3638 89
all 3639
imp 3640 89
imp 3641 3508
imp 3642 89
imp 3643 89
all 3644
imp 3645 89
imp 3514 3611
imp 3605 3647
imp 3648 89
imp 3646 3649
imp 3650 89
imp 3651 89
imp 3627 3652
imp 3653 89
imp 3654 89
imp 3626 3655
imp 3656 89
imp 3657 89
all 3658
imp 3659 89
imp 3563 942
= 1557 0
imp 3662 942
imp 1277 3582
all 3664
all 3665
imp 3666 1447
imp 3667 89
imp 3668 89
imp 265 3669
imp 3670 89
imp 3671 89
all 3672
imp 3673 89
imp 3674 89
all 3675
imp 3676 89
= 64 2150
imp 3678 89
imp 3677 3679
imp 3680 89
imp 3681 89
all 3682
imp 3683 89
imp 3662 89
imp 3685 3611
imp 3605 3686
imp 3687 89
imp 3684 3688
imp 3689 89
imp 3690 89
imp 3663 3691
imp 3692 89
imp 3693 89
imp 3661 3694
imp 3695 89
imp 3696 89
all 3697
imp 3698 89
imp 3699 2652
imp 3660 3700
imp 3625 3701
imp 3558 3702
all 3703
all 3704
all 3705
imp 3662 1555
= 328 2150
imp 3708 89
all 3709
imp 3710 89
= 7 2811
imp 3712 89
all 3713
imp 3714 89
* 2150 285
+ 3716 1
= 3717 1557
imp 3718 89
imp 3715 3719
imp 3720 89
imp 3721 89
all 3722
imp 3723 89
imp 3711 3724
imp 3725 89
imp 3707 3726
imp 3727 89
+ 2811 1
= 3729 51
imp 3730 89
all 3731
imp 3732 89
imp 3733 1555
v n18
* 5 3735
s 3736
+ 3737 1
= 3738 291
imp 3739 89
all 3740
imp 3741 89
+ 296 3736
= 142 3743
imp 3744 89
all 3745
imp 3746 89
imp 3747 89
imp 3742 3748
imp 3749 89
imp 284 3750
imp 2495 3751
all 3752
all 3753
imp 3754 2532
imp 3755 89
imp 3756 89
imp 265 3757
imp 3758 89
imp 3759 89
all 3760
imp 3761 89
imp 3762 89
all 3763
imp 3764 89
imp 3765 2347
imp 3766 89
imp 3767 89
all 3768
imp 3769 89
= 250 2811
imp 3771 89
all 3772
imp 3773 89
* 2811 1
= 3775 5
imp 3776 89
all 3777
imp 3778 89
imp 3779 89
imp 2142 3780
imp 3774 3781
imp 3782 89
imp 3770 3783
imp 3784 89
imp 3785 89
imp 2465 3786
imp 3787 89
imp 3788 89
imp 3734 3789
imp 3790 89
imp 3791 89
all 3792
imp 3793 89
imp 3733 1430
imp 3662 1430
imp 1372 3751
all 3797
all 3798
imp 3799 1392
imp 3800 89
imp 3801 89
imp 265 3802
imp 3803 89
imp 3804 89
all 3805
imp 3806 89
imp 3807 89
all 3808
imp 3809 89
imp 3810 3679
imp 3811 89
imp 3812 89
all 3813
imp 3814 89
imp 3685 3780
imp 3774 3816
imp 3817 89
imp 3815 3818
imp 3819 89
imp 3820 89
imp 3796 3821
imp 3822 89
imp 3823 89
imp 3795 3824
imp 3825 89
imp 3826 89
all 3827
imp 3828 89
imp 3733 942
= 2150 0
imp 3831 942
imp 1277 3751
all 3833
all 3834
imp 3835 1447
imp 3836 89
imp 3837 89
imp 265 3838
imp 3839 89
imp 3840 89
all 3841
imp 3842 89
imp 3843 89
all 3844
imp 3845 89
= 64 2811
imp 3847 89
imp 3846 3848
imp 3849 89
imp 3850 89
all 3851
imp 3852 89
imp 3831 89
imp 3854 3780
imp 3774 3855
imp 3856 89
imp 3853 3857
imp 3858 89
imp 3859 89
imp 3832 3860
imp 3861 89
imp 3862 89
imp 3830 3863
imp 3864 89
imp 3865 89
all 3866
imp 3867 89
imp 3868 2652
imp 3829 3869
imp 3794 3870
imp 3728 3871
all 3872
all 3873
all 3874
all 3875
= 2188 621
imp 3877 89
all 3878
imp 3879 89
= 59 827
imp 3881 89
all 3882
imp 3883 89
= 1 794
imp 2111 3885
imp 3884 3886
all 3887
imp 3888 89
imp 2850 3889
imp 3890 89
= 59 628
imp 3892 89
all 3893
imp 3894 89
= 2474 2150
imp 3896 89
imp 2473 3897
imp 3898 89
imp 3899 89
all 3900
imp 3901 89
imp 2469 3902
imp 3903 89
imp 2465 3904
imp 3905 89
+ 2496 1
= 3907 51
imp 3908 89
all 3909
imp 3910 89
imp 3911 1555
v n19
* 5 3913
s 3914
+ 3915 1
= 3916 291
imp 3917 89
all 3918
imp 3919 89
+ 296 3914
= 142 3921
imp 3922 89
all 3923
imp 3924 89
imp 3925 89
imp 3920 3926
imp 3927 89
imp 284 3928
imp 2495 3929
all 3930
all 3931
imp 3932 2532
imp 3933 89
imp 3934 89
imp 265 3935
imp 3936 89
imp 3937 89
all 3938
imp 3939 89
imp 3940 89
all 3941
imp 3942 89
imp 3943 2347
imp 3944 89
imp 3945 89
all 3946
imp 3947 89
= 250 2496
imp 3949 89
all 3950
imp 3951 89
* 2496 1
= 3953 5
imp 3954 89
all 3955
imp 3956 89
imp 3957 89
imp 2142 3958
imp 3952 3959
imp 3960 89
imp 3948 3961
imp 3962 89
imp 3963 89
imp 2465 3964
imp 3965 89
imp 3966 89
imp 3912 3967
imp 3968 89
imp 3969 89
all 3970
imp 3971 89
imp 3911 1430
imp 3831 1430
imp 1372 3929
all 3975
all 3976
imp 3977 1392
imp 3978 89
imp 3979 89
imp 265 3980
imp 3981 89
imp 3982 89
all 3983
imp 3984 89
imp 3985 89
all 3986
imp 3987 89
imp 3988 3848
imp 3989 89
imp 3990 89
all 3991
imp 3992 89
imp 3854 3958
imp 3952 3994
imp 3995 89
imp 3993 3996
imp 3997 89
imp 3998 89
imp 3974 3999
imp 4000 89
imp 4001 89
imp 3973 4002
imp 4003 89
imp 4004 89
all 4005
imp 4006 89
imp 3911 942
imp 1277 3929
all 4009
all 4010
imp 4011 1447
imp 4012 89
imp 4013 89
imp 265 4014
imp 4015 89
imp 4016 89
all 4017
imp 4018 89
imp 4019 89
all 4020
imp 4021 89
imp 4022 2630
imp 4023 89
imp 4024 89
all 4025
imp 4026 89
imp 2636 3958
imp 3952 4028
imp 4029 89
imp 4027 4030
imp 4031 89
imp 4032 89
imp 2614 4033
imp 4034 89
imp 4035 89
imp 4008 4036
imp 4037 89
imp 4038 89
all 4039
imp 4040 89
imp 4041 2652
imp 4007 4042
imp 3972 4043
imp 3906 4044
all 4045
all 4046
all 4047
all 4048
all 4049
imp 3895 4050
imp 3891 4051
= 59 1330
imp 4053 89
all 4054
imp 4055 89
= 1 827
imp 2111 4057
imp 4056 4058
all 4059
imp 4060 89
imp 2552 4061
imp 4062 89
+ 3174 1
= 4064 51
imp 4065 89
all 4066
imp 4067 89
imp 4068 1555
v n20
* 5 4070
s 4071
+ 4072 1
= 4073 291
imp 4074 89
all 4075
imp 4076 89
+ 296 4071
= 142 4078
imp 4079 89
all 4080
imp 4081 89
imp 4082 89
imp 4077 4083
imp 4084 89
imp 284 4085
imp 2495 4086
all 4087
all 4088
imp 4089 2532
imp 4090 89
imp 4091 89
imp 265 4092
imp 4093 89
imp 4094 89
all 4095
imp 4096 89
imp 4097 89
all 4098
imp 4099 89
imp 4100 2347
imp 4101 89
imp 4102 89
all 4103
imp 4104 89
= 250 3174
imp 4106 89
all 4107
imp 4108 89
* 3174 1
= 4110 5
imp 4111 89
all 4112
imp 4113 89
imp 4114 89
imp 2142 4115
imp 4109 4116
imp 4117 89
imp 4105 4118
imp 4119 89
imp 4120 89
imp 2465 4121
imp 4122 89
imp 4123 89
imp 4069 4124
imp 4125 89
imp 4126 89
all 4127
imp 4128 89
imp 4068 1430
imp 1372 4086
all 4131
all 4132
imp 4133 1392
imp 4134 89
imp 4135 89
imp 265 4136
imp 4137 89
imp 4138 89
all 4139
imp 4140 89
imp 4141 89
all 4142
imp 4143 89
imp 4144 2591
imp 4145 89
imp 4146 89
all 4147
imp 4148 89
imp 2597 4115
imp 4109 4150
imp 4151 89
imp 4149 4152
imp 4153 89
imp 4154 89
imp 2575 4155
imp 4156 89
imp 4157 89
imp 4130 4158
imp 4159 89
imp 4160 89
all 4161
imp 4162 89
imp 4068 942
imp 1277 4086
all 4165
all 4166
imp 4167 1447
imp 4168 89
imp 4169 89
imp 265 4170
imp 4171 89
imp 4172 89
all 4173
imp 4174 89
imp 4175 89
all 4176
imp 4177 89
imp 4178 2630
imp 4179 89
imp 4180 89
all 4181
imp 4182 89
imp 2636 4115
imp 4109 4184
imp 4185 89
imp 4183 4186
imp 4187 89
imp 4188 89
imp 2614 4189
imp 4190 89
imp 4191 89
imp 4164 4192
imp 4193 89
imp 4194 89
all 4195
imp 4196 89
imp 4197 2652
imp 4163 4198
imp 4129 4199
imp 2485 4200
all 4201
all 4202
all 4203
all 4204
all 4205
imp 397 4206
imp 4063 4207
all 4208
spec 2665 621 2910
spec 4209 285 4210
spec 4052 621 4211
mp 2140 4212 2910
mp 3880 4213 2910
spec 3876 142 4214
spec 3706 127 4215
spec 3536 17 4216
spec 3344 1 4217
spec 3140 5 4218
mp 3009 4219 2910
mp 2987 4220 2910
mp 2953 4221 2910
mp 2870 4222 2910
= 42 127
imp 477 4224
imp 739 942
imp 4226 89
imp 4225 4227
imp 4228 89
imp 3102 940
imp 2887 3105
imp 4231 89
imp 4232 89
all 4233
imp 4234 89
imp 4235 3114
imp 4236 89
imp 4237 89
imp 4230 4238
imp 4239 89
imp 4240 89
imp 2873 4241
imp 4242 89
imp 4243 89
all 4244
imp 4245 89
imp 4246 1113
spec 2802 621 2910
mp 2129 2910 2910
intro 4249
intro 4250
mp 2139 2910 4251
intro 4252
dne 4253
mp 2129 4248 4254
spec 4247 1 4255
mp 2870 4256 2910
refl 1
law 4258
subst 1047 1 51 4257 4259
subst 4229 51 1 4260 2910
mp 2918 4223 4261
mp 1656 2910 4262
intro 4263
gen 4264
mp 2872 2912 4265
intro 4266
dne 4267
intro 4268
intro 4269
intro 4270
intro 4271
gen 4272
gen 4273
gen 4274
gen 4275
intro 4276
intro 4277
gen 4278
gen 4279
intro 4280
imp 2745 1085
all 4282
all 4283
= 323 2750
imp 4285 89
all 4286
imp 4287 89
+ 2755 142
= 17 4289
imp 4290 89
all 4291
imp 4292 89
imp 4293 89
imp 4288 4294
imp 4295 89
imp 4296 89
imp 4284 4297
imp 4298 89
imp 4299 89
imp 265 4300
imp 4301 89
imp 4302 89
all 4303
imp 4304 89
imp 4305 89
all 4306
imp 4307 89
imp 2745 877
all 4309
all 4310
+ 667 1
= 4312 2750
imp 4313 89
all 4314
imp 4315 89
+ 2755 285
= 17 4317
imp 4318 89
all 4319
imp 4320 89
imp 4321 89
imp 4316 4322
imp 4323 89
imp 4324 89
imp 4311 4325
imp 4326 89
imp 4327 89
imp 265 4328
imp 4329 89
imp 4330 89
all 4331
imp 4332 89
imp 4333 89
all 4334
imp 4335 89
imp 1430 940
= 64 142
imp 4338 89
imp 993 4339
imp 4340 89
imp 4341 89
all 4342
imp 4343 89
imp 1467 1011
imp 1004 4345
imp 4346 89
imp 4344 4347
imp 4348 89
imp 4349 89
imp 4337 4350
imp 4351 89
imp 4352 89
imp 941 4353
imp 4354 89
imp 4355 89
all 4356
imp 4357 89
imp 4358 1113
imp 4336 4359
imp 2745 1156
all 4361
all 4362
imp 4363 4297
imp 4364 89
imp 4365 89
imp 265 4366
imp 4367 89
imp 4368 89
all 4369
imp 4370 89
imp 4371 89
all 4372
imp 4373 89
imp 2734 1113
imp 4374 4375
all 4376
imp 966 1195
imp 4378 89
imp 4379 89
imp 265 4380
imp 4381 89
imp 4382 89
all 4383
imp 4384 89
imp 4385 89
all 4386
imp 4387 89
imp 1632 995
imp 4389 89
imp 4390 89
all 4391
imp 4392 89
imp 1005 1644
imp 1598 4394
imp 4395 89
imp 4393 4396
imp 4397 89
imp 4398 89
imp 943 4399
imp 4400 89
imp 4401 89
imp 1617 4402
imp 4403 89
imp 4404 89
all 4405
imp 4406 89
imp 4407 1668
imp 4388 4408
all 4409
all 4410
imp 1526 4411
spec 2740 5 2910
spec 4412 51 4413
mp 2714 4414 2910
spec 4377 5 4415
spec 4360 1 4416
spec 2775 5 2910
mp 4308 4417 4418
mp 2799 4419 2910
intro 4420
gen 4421
intro 4422
gen 4423
mp 2803 4281 4424
intro 4425
imp 4284 2764
imp 4427 89
imp 4428 89
imp 265 4429
imp 4430 89
imp 4431 89
all 4432
imp 4433 89
imp 4434 89
all 4435
imp 4436 89
spec 56 1 2910
* 127 142
s 4439
+ 4440 1
= 4441 2750
imp 4442 89
all 4443
imp 4444 89
+ 2755 4439
= 17 4446
imp 4447 89
all 4448
imp 4449 89
imp 4450 89
imp 4445 4451
imp 4452 89
imp 4453 89
imp 4284 4454
imp 4455 89
imp 4456 89
imp 265 4457
imp 4458 89
imp 4459 89
all 4460
imp 4461 89
imp 4462 89
all 4463
imp 4464 89
imp 1112 4465
spec 934 1 2910
spec 933 0 4467
spec 4466 51 4468
spec 320 1 2910
mp 320 4469 4470
subst 4437 55 1 4438 4471
gen 4472
mp 2776 4426 4473
intro 4474
imp 1632 4339
imp 4476 89
imp 4477 89
all 4478
imp 4479 89
imp 1467 1644
imp 1598 4481
imp 4482 89
imp 4480 4483
imp 4484 89
imp 4485 89
imp 4337 4486
imp 4487 89
imp 4488 89
imp 1617 4489
imp 4490 89
imp 4491 89
all 4492
imp 4493 89
imp 4494 1705
imp 939 942
imp 940 942
imp 1280 1447
imp 4498 89
imp 4499 89
imp 265 4500
imp 4501 89
imp 4502 89
all 4503
imp 4504 89
imp 4505 89
all 4506
imp 4507 89
= 52 17
imp 4509 89
imp 4508 4510
imp 4511 89
imp 4512 89
all 4513
imp 4514 89
= 1006 51
imp 4516 89
all 4517
imp 4518 89
imp 4519 89
imp 2322 4520
imp 1004 4521
imp 4522 89
imp 4515 4523
imp 4524 89
imp 4525 89
imp 4497 4526
imp 4527 89
imp 4528 89
imp 4496 4529
imp 4530 89
imp 1428 1430
imp 942 1430
imp 1403 995
imp 4534 89
imp 4535 89
all 4536
imp 4537 89
imp 4538 2723
imp 4539 89
imp 4540 89
imp 4533 4541
imp 4542 89
imp 4543 89
imp 4532 4544
imp 4545 89
= 1 142
imp 2397 4547
all 4548
imp 4546 4549
imp 2141 940
imp 2841 2347
imp 4552 89
imp 4553 89
all 4554
imp 4555 89
imp 4556 2976
imp 4557 89
imp 4558 89
imp 4551 4559
imp 4560 89
imp 4561 89
imp 2809 4562
imp 4563 89
imp 4564 89
all 4565
imp 4566 89
imp 4567 1668
all 4568
imp 4491 4569
all 4570
imp 2381 995
imp 4572 89
imp 4573 89
all 4574
imp 4575 89
imp 1005 2230
imp 2129 4577
imp 4578 89
imp 4576 4579
imp 4580 89
imp 4581 89
imp 943 4582
imp 4583 89
imp 4584 89
imp 2367 4585
imp 4586 89
imp 2887 1634
imp 4588 89
imp 4589 89
all 4590
imp 4591 89
imp 1599 2558
imp 2552 4593
imp 4594 89
imp 4592 4595
imp 4596 89
imp 4597 89
imp 1618 4598
imp 4599 89
imp 4600 89
imp 2873 4601
imp 4602 89
imp 4603 89
all 4604
imp 4605 89
imp 4606 1668
all 4607
imp 4587 4608
all 4609
all 4610
spec 1674 127 2910
spec 4611 5 4612
spec 4571 17 4613
spec 4550 51 4614
imp 206 1430
imp 1403 2684
imp 4617 89
imp 4618 89
all 4619
imp 4620 89
= 1363 51
imp 4622 89
all 4623
imp 4624 89
imp 4625 89
imp 207 4626
imp 1329 4627
imp 4628 89
imp 4621 4629
imp 4630 89
imp 4631 89
imp 4616 4632
imp 4633 89
imp 4634 89
imp 4532 4635
imp 4636 89
imp 4508 4637
imp 1329 4638
imp 787 1346
all 4640
all 4641
imp 4642 881
imp 4643 89
imp 4644 89
imp 265 4645
imp 4646 89
imp 4647 89
all 4648
imp 4649 89
imp 4650 89
all 4651
imp 4652 89
imp 1632 2684
imp 4654 89
imp 4655 89
all 4656
imp 4657 89
= 1600 51
imp 4659 89
all 4660
imp 4661 89
imp 4662 89
imp 207 4663
imp 1598 4664
imp 4665 89
imp 4658 4666
imp 4667 89
imp 4668 89
imp 2682 4669
imp 4670 89
imp 4671 89
imp 1617 4672
imp 4673 89
imp 4653 4674
imp 1598 4675
all 4676
spec 2709 127 2910
spec 4677 17 4678
spec 4639 5 4679
mp 1004 4680 2910
mp 1206 4681 2910
mp 4531 4615 4682
spec 4495 1 4683
mp 2734 4684 2910
intro 4685
intro 4686
gen 4687
gen 4688
intro 4689
gen 4690
gen 4691
mp 2741 4475 4692
intro 4693
= 250 51
imp 4695 89
all 4696
imp 4697 89
spec 196 51 2910
imp 739 2780
imp 1004 4700
imp 123 2780
imp 2714 4702
all 4703
spec 140 249 2910
spec 4704 17 4705
spec 4701 51 4706
mp 1526 4707 2910
mp 1512 4708 2910
mp 4698 4699 4709
intro 4710
dne 4711
intro 4712
mp 1513 2910 4713
= 0 1
imp 4715 89
imp 361 4716
spec 204 0 2910
spec 4717 1 4718
imp 1170 361
imp 1226 361
all 4721
spec 2670 17 2910
= 328 249
imp 4724 89
all 4725
imp 4726 89
imp 2780 361
imp 4727 4728
imp 123 361
imp 332 4730
all 4731
spec 140 51 2910
spec 4732 249 4733
spec 4729 17 4734
spec 117 51 2910
mp 4727 4735 4736
mp 1526 4737 2910
mp 602 4723 4738
spec 4722 5 4739
spec 4720 1 4740
mp 892 4741 2910
mp 361 4719 4742
subst 1047 1 0 2910 4259
mp 4715 4743 4744
intro 4745
mp 206 4746 2910
intro 4747
dne 4748
intro 4749
mp 2682 2910 4750
imp 53 89
imp 892 4752
imp 4753 89
spec 2687 1 2910
mp 892 2910 2910
spec 53 1 2910
mp 53 4756 4757
intro 4758
mp 4754 4755 4759
intro 4760
mp 2689 2910 4761
= 17 51
= 51 17
= 51 1
imp 4765 89
imp 2780 4766
spec 204 51 2910
spec 4767 17 4768
mp 1526 4769 2910
refl 17
law 4771
subst 1705 17 51 2910 4772
mp 4764 4770 4773
intro 4774
spec 2680 17 2910
mp 2693 4776 2910
mp 4763 4775 4777
intro 4778
intro 4779
intro 4780
mp 2696 4762 4781
intro 4782
mp 2699 4751 4783
intro 4784
mp 2702 4714 4785
intro 4786
intro 4787
intro 4788
gen 4789
gen 4790
gen 4791
mp 2710 4694 4792
intro 4793
spec 2678 1 2910
spec 2677 51 4795
mp 2070 4796 2910
spec 97 1 2910
mp 97 4797 4798
intro 4799
gen 4800
mp 2681 4794 4801
intro 4802
imp 393 1931
imp 136 4804
spec 229 5 2910
spec 4805 1 4806
imp 207 136
imp 1064 4808
spec 2674 5 2910
spec 4809 1 4810
mp 1060 4811 2910
mp 207 4812 2910
mp 123 4807 4813
spec 2674 1 2910
spec 2673 5 4815
mp 397 4816 2910
mp 2322 4817 2910
mp 219 4814 4818
mp 119 2910 4819
intro 4820
refl 5
law 4822
subst 1668 5 0 2910 4823
subst 119 0 5 4824 2910
intro 4825
= 48 17
imp 4827 89
all 4828
imp 4829 89
spec 2415 5 2910
subst 525 1 0 2910 2910
mp 4830 4831 4832
mp 940 4826 4833
subst 1047 1 5 4834 4259
mp 119 2910 4835
intro 4836
mp 207 4821 4837
intro 4838
dne 4839
mp 119 2910 4840
intro 4841
subst 1931 0 1 4744 2910
intro 4843
spec 2415 1 2910
subst 397 5 0 2910 2910
mp 2414 4845 4846
mp 206 4844 4847
mp 119 2910 4848
intro 4849
mp 2322 4842 4850
intro 4851
dne 4852
intro 4853
intro 4854
gen 4855
gen 4856
mp 2679 4803 4857
intro 4858
= 2418 17
imp 4860 89
all 4861
imp 4862 89
= 128 163
imp 4864 89
all 4865
imp 4866 89
= 143 161
imp 4868 89
all 4869
imp 4870 89
= 162 5
imp 4872 89
all 4873
imp 4874 89
imp 4875 739
imp 4871 4876
= 1424 5
imp 4878 89
all 4879
imp 4880 89
imp 123 4881
imp 3333 4882
all 4883
spec 140 17 2910
spec 4884 70 4885
spec 4877 5 4886
= 143 1822
imp 4888 89
all 4889
imp 4890 89
imp 361 4891
spec 388 17 2910
spec 4892 1 4893
imp 4716 361
imp 112 4895
spec 225 0 2910
spec 4896 1 4897
spec 112 1 2910
mp 112 4898 4899
refl 0
law 4901
subst 206 0 1 2910 4902
mp 206 2910 4903
intro 4904
mp 4716 4900 4905
mp 361 4894 4906
mp 4867 4887 4907
= 163 1
imp 4909 4875
spec 125 70 2910
spec 4910 5 4911
mp 1057 4912 2910
mp 4863 4908 4913
intro 4914
* 17 0
mul0 17
law 4917
= 163 370
refl 70
law 4920
subst 4919 1 0 2910 4921
subst 4909 4916 0 4918 4922
= 1 163
subst 4924 70 5 2910 4921
subst 1931 70 0 4923 4925
mp 940 2910 4926
intro 4927
mp 207 4915 4928
mp 132 2910 4929
intro 4930
gen 4931
mp 1059 2910 4932
intro 4933
dne 4934
intro 4935
intro 4936
gen 4937
gen 4938
mp 2675 4859 4939
intro 4940
imp 1140 361
all 4942
imp 2668 4943
all 4944
imp 1112 361
all 4946
ind 2668
imp 269 877
all 4949
all 4950
imp 4951 1101
imp 4952 89
imp 4953 89
imp 265 4954
imp 4955 89
imp 4956 89
all 4957
imp 4958 89
imp 4959 89
all 4960
imp 4961 89
imp 4962 1113
spec 1115 5 2910
spec 4963 1 4964
mp 1112 4965 2910
subst 1047 1 51 4966 4259
spec 107 51 2910
subst 361 51 1 4967 4968
intro 4969
gen 4970
mp 4947 4948 4971
= 184 1376
imp 4973 89
all 4974
imp 4975 89
imp 4976 1156
all 4977
all 4978
s 667
* 4980 5
s 4981
= 769 4982
imp 4983 89
all 4984
imp 4985 89
* 1 4982
+ 4987 127
= 17 4988
imp 4989 89
all 4990
imp 4991 89
imp 4992 89
imp 4986 4993
imp 4994 89
imp 4995 89
imp 4979 4996
imp 4997 89
imp 4998 89
imp 265 4999
imp 5000 89
imp 5001 89
all 5002
imp 5003 89
imp 5004 89
all 5005
imp 5006 89
* 1 142
= 5 5008
imp 5009 89
imp 4508 5010
imp 5011 89
imp 5012 89
all 5013
imp 5014 89
imp 5007 5015
imp 897 963
all 5017
all 5018
imp 5019 1129
imp 5020 89
imp 5021 89
imp 265 5022
imp 5023 89
imp 5024 89
all 5025
imp 5026 89
imp 5027 89
all 5028
imp 5029 89
* 1 285
= 5 5031
imp 5032 89
imp 1360 5033
imp 5034 89
imp 5035 89
all 5036
imp 5037 89
imp 5030 5038
all 5039
spec 1181 17 2910
spec 5040 5 5041
spec 5016 1 5042
mp 1140 5043 2910
mp 1172 2910 2910
intro 5045
intro 5046
mp 1174 2910 5047
intro 5048
dne 5049
subst 1668 5 1171 5050 4823
spec 368 1 2910
spec 367 127 5052
imp 4508 361
spec 5054 1 2910
mp 1170 2910 2910
intro 5056
intro 5057
mp 1174 2910 5058
intro 5059
dne 5060
mp 1170 5055 5061
mp 361 5053 5062
mp 473 5063 2910
subst 361 1171 5 5051 5064
mp 332 2910 5065
intro 5066
gen 5067
mp 1177 5044 5068
intro 5069
dne 5070
intro 5071
gen 5072
intro 5073
gen 5074
mp 4945 4972 5075
intro 5076
gen 5077
mp 2671 4941 5078
intro 5079
= 1600 628
imp 5081 89
all 5082
= 142 5
+ 127 285
= 128 5085
imp 5086 89
all 5087
imp 5088 89
+ 17 142
= 18 5090
imp 5089 5091
+ 5085 1
= 5093 127
imp 5094 89
all 5095
imp 5096 89
imp 5097 940
imp 5098 89
imp 5092 5099
imp 5100 89
+ 142 621
= 143 5102
imp 5103 89
all 5104
imp 5105 89
imp 5106 5086
+ 5102 1
= 5108 142
imp 5109 89
all 5110
imp 5111 89
imp 5112 206
imp 5113 89
imp 5107 5114
imp 5115 89
= 1 285
imp 5116 5117
+ 285 17
= 1424 5119
imp 5120 89
all 5121
imp 5122 89
+ 142 5
= 143 5124
imp 5123 5125
+ 5119 1
= 5127 285
imp 5128 89
all 5129
imp 5130 89
imp 5131 206
imp 5132 89
imp 5126 5133
imp 5134 89
imp 5135 1047
all 5136
spec 1050 17 2910
spec 5137 142 5138
spec 5118 5 5139
= 1031 1
imp 739 5141
imp 477 942
imp 5143 89
imp 5142 5144
imp 5145 89
imp 3266 2630
imp 5147 89
imp 5148 89
all 5149
imp 5150 89
imp 2636 3236
imp 3230 5152
imp 5153 89
imp 5151 5154
imp 5155 89
imp 5156 89
imp 3033 5157
imp 5158 89
imp 5159 89
imp 3251 5160
imp 5161 89
imp 5162 89
all 5163
imp 5164 89
imp 3167 1430
imp 1372 3190
all 5167
all 5168
imp 5169 1392
imp 5170 89
imp 5171 89
imp 265 5172
imp 5173 89
imp 5174 89
all 5175
imp 5176 89
imp 5177 89
all 5178
imp 5179 89
imp 5180 2591
imp 5181 89
imp 5182 89
all 5183
imp 5184 89
imp 5185 3239
imp 5186 89
imp 5187 89
imp 2575 5188
imp 5189 89
imp 5190 89
imp 5166 5191
imp 5192 89
imp 5193 89
all 5194
imp 5195 89
imp 3167 1555
* 628 621
= 5198 0
imp 5199 1555
imp 2495 3190
all 5201
all 5202
imp 5203 2532
imp 5204 89
imp 5205 89
imp 265 5206
imp 5207 89
imp 5208 89
all 5209
imp 5210 89
imp 5211 89
all 5212
imp 5213 89
* 794 628
= 64 5215
imp 5216 89
imp 5214 5217
imp 5218 89
imp 5219 89
all 5220
imp 5221 89
imp 5199 89
imp 5223 3236
imp 3230 5224
imp 5225 89
imp 5222 5226
imp 5227 89
imp 5228 89
imp 5200 5229
imp 5230 89
imp 5231 89
imp 5197 5232
imp 5233 89
imp 5234 89
all 5235
imp 5236 89
imp 3371 2141
= 5215 0
imp 5239 2141
imp 3037 3394
all 5241
all 5242
imp 5243 3057
imp 5244 89
imp 5245 89
imp 265 5246
imp 5247 89
imp 5248 89
all 5249
imp 5250 89
imp 5251 89
all 5252
imp 5253 89
* 827 794
= 64 5255
imp 5256 89
imp 5254 5257
imp 5258 89
imp 5259 89
all 5260
imp 5261 89
imp 5239 89
imp 5263 3440
imp 3434 5264
imp 5265 89
imp 5262 5266
imp 5267 89
imp 5268 89
imp 5240 5269
imp 5270 89
imp 5271 89
imp 5238 5272
imp 5273 89
imp 5274 89
all 5275
imp 5276 89
imp 3371 1555
imp 3102 1555
imp 2495 3394
all 5280
all 5281
imp 5282 2532
imp 5283 89
imp 5284 89
imp 265 5285
imp 5286 89
imp 5287 89
all 5288
imp 5289 89
imp 5290 89
all 5291
imp 5292 89
imp 5293 3105
imp 5294 89
imp 5295 89
all 5296
imp 5297 89
imp 5298 3443
imp 5299 89
imp 5300 89
imp 5279 5301
imp 5302 89
imp 5303 89
imp 5278 5304
imp 5305 89
imp 5306 89
all 5307
imp 5308 89
imp 3371 940
imp 947 3394
all 5311
all 5312
imp 5313 982
imp 5314 89
imp 5315 89
imp 265 5316
imp 5317 89
imp 5318 89
all 5319
imp 5320 89
imp 5321 89
all 5322
imp 5323 89
imp 5324 2591
imp 5325 89
imp 5326 89
all 5327
imp 5328 89
imp 2597 3440
imp 3434 5330
imp 5331 89
imp 5329 5332
imp 5333 89
imp 5334 89
imp 2810 5335
imp 5336 89
imp 5337 89
imp 5310 5338
imp 5339 89
imp 5340 89
all 5341
imp 5342 89
= 142 128
imp 5343 5344
imp 5309 5345
imp 5277 5346
imp 3563 2613
= 5255 0
imp 5349 2613
imp 3173 3582
all 5351
all 5352
imp 5353 3210
imp 5354 89
imp 5355 89
imp 265 5356
imp 5357 89
imp 5358 89
all 5359
imp 5360 89
imp 5361 89
all 5362
imp 5363 89
* 1330 827
= 64 5365
imp 5366 89
imp 5364 5367
imp 5368 89
imp 5369 89
all 5370
imp 5371 89
imp 5349 89
imp 5373 3611
imp 3605 5374
imp 5375 89
imp 5372 5376
imp 5377 89
imp 5378 89
imp 5350 5379
imp 5380 89
imp 5381 89
imp 5348 5382
imp 5383 89
imp 5384 89
all 5385
imp 5386 89
imp 3677 3304
imp 5388 89
imp 5389 89
all 5390
imp 5391 89
imp 5392 3614
imp 5393 89
imp 5394 89
imp 3288 5395
imp 5396 89
imp 5397 89
imp 3661 5398
imp 5399 89
imp 5400 89
all 5401
imp 5402 89
imp 3563 940
imp 947 3582
all 5405
all 5406
imp 5407 982
imp 5408 89
imp 5409 89
imp 265 5410
imp 5411 89
imp 5412 89
all 5413
imp 5414 89
imp 5415 89
all 5416
imp 5417 89
imp 5418 3105
imp 5419 89
imp 5420 89
all 5421
imp 5422 89
imp 3111 3611
imp 3605 5424
imp 5425 89
imp 5423 5426
imp 5427 89
imp 5428 89
imp 4230 5429
imp 5430 89
imp 5431 89
imp 5404 5432
imp 5433 89
imp 5434 89
all 5435
imp 5436 89
= 285 8
imp 5437 5438
imp 5403 5439
imp 5387 5440
all 5441
= 5365 0
imp 5443 1430
* 1557 1330
= 64 5445
imp 5446 89
imp 3810 5447
imp 5448 89
imp 5449 89
all 5450
imp 5451 89
imp 5443 89
imp 5453 3780
imp 3774 5454
imp 5455 89
imp 5452 5456
imp 5457 89
imp 5458 89
imp 5444 5459
imp 5460 89
imp 5461 89
imp 3795 5462
imp 5463 89
imp 5464 89
all 5465
imp 5466 89
imp 3846 3508
imp 5468 89
imp 5469 89
all 5470
imp 5471 89
imp 3514 3780
imp 3774 5473
imp 5474 89
imp 5472 5475
imp 5476 89
imp 5477 89
imp 3492 5478
imp 5479 89
imp 5480 89
imp 3830 5481
imp 5482 89
imp 5483 89
all 5484
imp 5485 89
imp 3733 940
imp 3287 940
imp 947 3751
all 5489
all 5490
imp 5491 982
imp 5492 89
imp 5493 89
imp 265 5494
imp 5495 89
imp 5496 89
all 5497
imp 5498 89
imp 5499 89
all 5500
imp 5501 89
imp 5502 3304
imp 5503 89
imp 5504 89
all 5505
imp 5506 89
imp 3310 3780
imp 3774 5508
imp 5509 89
imp 5507 5510
imp 5511 89
imp 5512 89
imp 5488 5513
imp 5514 89
imp 5515 89
imp 5487 5516
imp 5517 89
imp 5518 89
all 5519
imp 5520 89
imp 5521 2398
imp 5486 5522
imp 5467 5523
all 5524
all 5525
= 59 1557
imp 5527 89
all 5528
imp 5529 89
= 1 1330
imp 2111 5531
imp 5530 5532
all 5533
imp 5534 89
imp 3230 5535
imp 5536 89
* 1557 142
= 5538 0
imp 5539 1430
= 64 3716
imp 5541 89
imp 3988 5542
imp 5543 89
imp 5544 89
all 5545
imp 5546 89
imp 5539 89
imp 5548 3958
imp 3952 5549
imp 5550 89
imp 5547 5551
imp 5552 89
imp 5553 89
imp 5540 5554
imp 5555 89
imp 5556 89
imp 3973 5557
imp 5558 89
imp 5559 89
all 5560
imp 5561 89
imp 4022 3679
imp 5563 89
imp 5564 89
all 5565
imp 5566 89
imp 3685 3958
imp 3952 5568
imp 5569 89
imp 5567 5570
imp 5571 89
imp 5572 89
imp 3663 5573
imp 5574 89
imp 5575 89
imp 4008 5576
imp 5577 89
imp 5578 89
all 5579
imp 5580 89
imp 3911 940
imp 947 3929
all 5583
all 5584
imp 5585 982
imp 5586 89
imp 5587 89
imp 265 5588
imp 5589 89
imp 5590 89
all 5591
imp 5592 89
imp 5593 89
all 5594
imp 5595 89
imp 5596 1634
imp 5597 89
imp 5598 89
all 5599
imp 5600 89
imp 1599 3958
imp 3952 5602
imp 5603 89
imp 5601 5604
imp 5605 89
imp 5606 89
imp 1618 5607
imp 5608 89
imp 5609 89
imp 5582 5610
imp 5611 89
imp 5612 89
all 5613
imp 5614 89
imp 5615 2398
imp 5581 5616
imp 5562 5617
all 5618
all 5619
all 5620
imp 207 5621
imp 2597 5622
imp 5537 5623
= 59 2150
imp 5625 89
all 5626
imp 5627 89
= 1 1557
imp 2111 5629
imp 5628 5630
all 5631
imp 5632 89
imp 3434 5633
imp 5634 89
imp 4144 2325
imp 5636 89
imp 5637 89
all 5638
imp 5639 89
imp 2293 4115
imp 4109 5641
imp 5642 89
imp 5640 5643
imp 5644 89
imp 5645 89
imp 2323 5646
imp 5647 89
imp 5648 89
imp 4130 5649
imp 5650 89
imp 5651 89
all 5652
imp 5653 89
imp 4178 2347
imp 5655 89
imp 5656 89
all 5657
imp 5658 89
imp 5659 4118
imp 5660 89
imp 5661 89
imp 2345 5662
imp 5663 89
imp 5664 89
imp 4164 5665
imp 5666 89
imp 5667 89
all 5668
imp 5669 89
imp 4068 940
imp 947 4086
all 5672
all 5673
imp 5674 982
imp 5675 89
imp 5676 89
imp 265 5677
imp 5678 89
imp 5679 89
all 5680
imp 5681 89
imp 5682 89
all 5683
imp 5684 89
imp 5685 1634
imp 5686 89
imp 5687 89
all 5688
imp 5689 89
imp 1599 4115
imp 4109 5691
imp 5692 89
imp 5690 5693
imp 5694 89
imp 5695 89
imp 1618 5696
imp 5697 89
imp 5698 89
imp 5671 5699
imp 5700 89
imp 5701 89
all 5702
imp 5703 89
imp 5704 2398
imp 5670 5705
imp 5654 5706
all 5707
all 5708
all 5709
imp 207 5710
imp 2322 5711
imp 5635 5712
all 5713
spec 2409 794 2910
spec 5714 621 5715
spec 5624 285 5716
mp 4063 5717 2910
= 48 794
imp 5719 89
all 5720
imp 5721 89
spec 2415 628 2910
subst 3884 621 0 2910 2910
mp 5722 5723 5724
mp 2574 2910 5725
intro 5726
mp 2636 5718 5727
= 794 1
= 5198 1
* 621 0
mul0 621
law 5732
= 5198 2188
refl 2285
law 5735
subst 5734 285 0 2910 5736
subst 5730 5731 0 5733 5737
= 1 5198
imp 2613 206
* 628 5
+ 5741 1
= 5742 794
imp 5743 89
imp 2996 5744
imp 5745 89
imp 5746 89
all 5747
imp 5748 89
imp 2992 5749
imp 5750 89
imp 5740 5751
imp 5752 89
+ 5198 1
= 5754 794
imp 5755 89
imp 2996 5756
imp 5757 89
imp 5758 89
all 5759
imp 5760 89
imp 2992 5761
imp 5762 89
imp 3033 5763
imp 5764 89
+ 5215 1
= 5766 827
imp 5767 89
imp 3018 5768
imp 5769 89
imp 5770 89
all 5771
imp 5772 89
imp 3014 5773
imp 5774 89
imp 3169 5775
imp 5776 89
imp 2574 206
* 794 5
+ 5779 1
= 5780 827
imp 5781 89
imp 3018 5782
imp 5783 89
imp 5784 89
all 5785
imp 5786 89
imp 3014 5787
imp 5788 89
imp 5778 5789
imp 5790 89
imp 5791 3529
imp 5777 5792
* 827 17
+ 5794 1
= 5795 1330
imp 5796 89
imp 3149 5797
imp 5798 89
imp 5799 89
all 5800
imp 5801 89
imp 3145 5802
imp 5803 89
imp 4230 5804
imp 5805 89
imp 3102 206
* 827 5
+ 5808 1
= 5809 1330
imp 5810 89
imp 3149 5811
imp 5812 89
imp 5813 89
all 5814
imp 5815 89
imp 3145 5816
imp 5817 89
imp 5807 5818
imp 5819 89
imp 5820 119
imp 5806 5821
all 5822
= 1885 1557
imp 5824 89
imp 1884 5825
imp 5826 89
imp 5827 89
all 5828
imp 5829 89
imp 602 5830
imp 5831 89
imp 943 5832
imp 5833 89
= 2418 1557
imp 5835 89
imp 1884 5836
imp 5837 89
imp 5838 89
all 5839
imp 5840 89
imp 602 5841
imp 5842 89
imp 2417 5843
imp 5844 89
imp 5845 119
imp 5834 5846
all 5847
all 5848
spec 2434 628 2910
spec 5849 621 5850
spec 5823 285 5851
spec 5793 1 5852
mp 5765 5853 2910
+ 1600 0
= 5855 628
imp 5856 89
imp 2992 5857
imp 5858 89
* 794 17
+ 5860 1
= 5861 827
imp 5862 89
imp 3018 5863
imp 5864 89
imp 5865 89
all 5866
imp 5867 89
imp 3014 5868
imp 5869 89
imp 2810 5870
imp 5871 89
imp 5746 5872
imp 5784 5806
all 5874
= 1691 1330
imp 5876 89
imp 532 5877
imp 5878 89
imp 5879 5834
all 5880
all 5881
spec 1900 628 2910
spec 5882 621 5883
spec 5875 1 5884
spec 5873 0 5885
= 0 621
imp 5887 89
= 2 628
imp 5889 89
all 5890
imp 5891 89
spec 4896 621 4897
spec 112 621 2910
mp 5892 5893 5894
subst 206 0 621 2910 4902
mp 2613 5727 5896
intro 5897
mp 5888 5895 5898
mp 2992 2910 5899
+ 5741 0
= 5901 1
* 1 621
= 1 5741
* 1 628
= 2188 5905
spec 66 621 2910
spec 5906 1 5907
refl 1600
law 5909
subst 5904 1600 5903 5908 5910
+ 5903 0
add0 5903
law 5913
+ 1 0
= 5901 5915
refl 5855
law 5917
subst 5916 1600 5903 5908 5918
subst 5902 5912 5903 5914 5919
subst 5902 5903 1600 5911 5920
subst 5902 1600 628 2910 5921
mp 5856 5900 5922
intro 5923
mp 5859 5886 5924
mp 5753 5854 5925
subst 5734 285 1 5926 5736
subst 5730 1600 628 2910 5927
subst 5739 2285 628 5928 5736
subst 5729 2285 0 5738 5929
mp 2574 2910 5930
intro 5931
mp 2142 5728 5932
spec 5526 127 5933
spec 5442 17 5934
spec 5347 142 5935
imp 940 2141
= 64 17
imp 5938 89
imp 5254 5939
imp 5940 89
imp 5941 89
all 5942
imp 5943 89
imp 2322 3440
imp 3434 5945
imp 5946 89
imp 5944 5947
imp 5948 89
imp 5949 89
imp 5937 5950
imp 5951 89
imp 5952 89
imp 5238 5953
imp 5954 89
imp 5955 89
all 5956
imp 5957 89
subst 5958 628 2285 5929 2910
mp 5237 5936 5959
mp 5196 5960 2910
mp 5165 5961 2910
subst 5146 127 5090 5962 2910
mp 5101 5140 5963
subst 1668 5 142 5964 4823
mp 5084 2910 5965
intro 5966
gen 5967
mp 5083 2910 5968
intro 5969
dne 5970
mp 2651 2910 5971
intro 5972
= 128 142
imp 5974 89
all 5975
imp 5976 89
imp 5977 485
imp 147 206
imp 5979 89
imp 5978 5980
imp 5981 89
imp 5982 5979
imp 3337 3334
all 5984
spec 2463 17 2910
spec 5985 5 5986
spec 5983 1 5987
mp 2460 5988 2910
imp 1514 1430
imp 2589 1517
imp 5991 89
imp 5992 89
all 5993
imp 5994 89
imp 1527 2558
imp 2552 5996
imp 5997 89
imp 5995 5998
imp 5999 89
imp 6000 89
imp 5990 6001
imp 6002 89
imp 6003 89
imp 2573 6004
imp 6005 89
imp 6006 89
all 6007
imp 6008 89
imp 3167 940
imp 947 3190
all 6011
all 6012
imp 6013 982
imp 6014 89
imp 6015 89
imp 265 6016
imp 6017 89
imp 6018 89
all 6019
imp 6020 89
imp 6021 89
all 6022
imp 6023 89
imp 6024 1517
imp 6025 89
imp 6026 89
all 6027
imp 6028 89
imp 1527 3236
imp 3230 6030
imp 6031 89
imp 6029 6032
imp 6033 89
imp 6034 89
imp 1515 6035
imp 6036 89
imp 6037 89
imp 6010 6038
imp 6039 89
imp 6040 89
all 6041
imp 6042 89
imp 6043 206
spec 2440 628 2910
spec 6044 17 6045
imp 940 1555
imp 5214 5939
imp 6048 89
imp 6049 89
all 6050
imp 6051 89
imp 2322 3236
imp 3230 6053
imp 6054 89
imp 6052 6055
imp 6056 89
imp 6057 89
imp 6047 6058
imp 6059 89
imp 6060 89
imp 5197 6061
imp 6062 89
imp 6063 89
all 6064
imp 6065 89
subst 6066 621 0 2910 2910
mp 6009 6046 6067
subst 1705 17 0 6068 4772
spec 112 5 2910
subst 393 0 17 6069 6070
mp 132 5989 6071
subst 1047 1 0 6072 4259
imp 1514 1555
imp 2543 1517
imp 6075 89
imp 6076 89
all 6077
imp 6078 89
imp 6079 5998
imp 6080 89
imp 6081 89
imp 6074 6082
imp 6083 89
imp 6084 89
imp 2491 6085
imp 6086 89
imp 6087 89
all 6088
imp 6089 89
spec 6044 127 6045
imp 3266 5939
imp 6092 89
imp 6093 89
all 6094
imp 6095 89
imp 6096 6055
imp 6097 89
imp 6098 89
imp 5937 6099
imp 6100 89
imp 6101 89
imp 3251 6102
imp 6103 89
imp 6104 89
all 6105
imp 6106 89
= 2474 0
imp 6108 89
imp 2473 6109
imp 6110 89
imp 6111 89
all 6112
imp 6113 89
imp 2469 6114
imp 6115 89
imp 2465 6116
imp 6117 89
= 5742 0
imp 6119 89
imp 2996 6120
imp 6121 89
imp 6122 89
all 6123
imp 6124 89
imp 2992 6125
imp 6126 89
imp 5740 6127
imp 6128 89
imp 6129 206
spec 2454 285 2910
spec 6130 142 6131
= 5754 5
imp 6133 89
imp 2996 6134
imp 6135 89
imp 6136 89
all 6137
imp 6138 89
imp 2992 6139
imp 6140 89
imp 3033 6141
imp 6142 89
subst 6143 621 0 2910 2910
mp 6118 6132 6144
subst 6107 142 0 6145 2910
mp 6090 6091 6146
subst 3135 0 1 6073 6147
mp 2651 2910 6148
intro 6149
mp 2636 5973 6150
intro 6151
dne 6152
intro 6153
intro 6154
intro 6155
intro 6156
intro 6157
gen 6158
gen 6159
gen 6160
gen 6161
gen 6162
intro 6163
intro 6164
gen 6165
gen 6166
gen 6167
mp 2666 5080 6168
intro 6169
mp 2457 2910 2910
intro 6171
intro 6172
mp 2459 2910 6173
intro 6174
dne 6175
mp 132 6176 2910
intro 6177
intro 6178
gen 6179
gen 6180
gen 6181
mp 2464 6170 6182
intro 6183
imp 940 1514
+ 4916 1
= 6186 0
imp 6187 89
imp 532 6188
imp 6189 89
imp 6190 89
all 6191
imp 6192 89
imp 332 6193
imp 6194 89
imp 6185 6195
imp 6196 89
= 1885 0
imp 6198 89
imp 1884 6199
imp 6200 89
imp 6201 89
all 6202
imp 6203 89
imp 602 6204
imp 6205 89
imp 943 6206
imp 6207 89
= 2418 0
imp 6209 89
imp 1884 6210
imp 6211 89
imp 6212 89
all 6213
imp 6214 89
imp 602 6215
imp 6216 89
imp 2417 6217
imp 6218 89
imp 6219 119
imp 6208 6220
= 162 0
imp 6222 89
imp 1925 6223
imp 6224 89
imp 6225 89
all 6226
imp 6227 89
imp 473 6228
imp 6229 89
imp 4337 6230
imp 6231 89
imp 1430 206
= 1926 0
imp 6234 89
imp 1925 6235
imp 6236 89
imp 6237 89
all 6238
imp 6239 89
imp 473 6240
imp 6241 89
imp 6233 6242
imp 6243 89
imp 6244 119
imp 6232 6245
all 6246
all 6221
all 6248
spec 2434 0 2910
spec 6249 5 6250
spec 6247 1 6251
spec 6221 0 6252
mp 2452 6253 2910
intro 4902
mp 6185 2910 6255
* 5 0
+ 6257 0
= 6258 0
imp 6259 89
imp 332 6260
imp 6261 89
spec 6191 0 2910
mp 332 2910 2910
+ 4916 0
= 6265 1
+ 0 0
add0 0
law 6268
= 6265 5915
mul0 5
law 6271
refl 6258
law 6273
subst 6270 6257 0 6272 6274
subst 6266 6267 0 6269 6275
mp 6259 6264 6276
intro 6277
mp 6262 6263 6278
intro 6279
intro 6280
mp 6194 6256 6281
intro 6282
mp 6197 6254 6283
intro 6284
gen 6285
gen 6286
mp 2455 6184 6287
intro 6288
imp 1514 942
imp 4508 1517
imp 6291 89
imp 6292 89
all 6293
imp 6294 89
imp 1527 1011
imp 1004 6296
imp 6297 89
imp 6295 6298
imp 6299 89
imp 6300 89
imp 6290 6301
imp 6302 89
imp 6303 89
imp 4496 6304
imp 6305 89
imp 6306 942
imp 1360 1517
imp 6308 89
imp 6309 89
all 6310
imp 6311 89
imp 1527 1368
imp 1329 6313
imp 6314 89
imp 6312 6315
imp 6316 89
imp 6317 89
imp 1515 6318
imp 6319 89
imp 6320 89
imp 2715 6321
imp 6322 89
imp 6323 940
all 6324
spec 1542 17 2910
spec 6325 5 6326
spec 6307 1 6327
mp 1539 6328 2910
mp 940 2910 6329
intro 6330
gen 6331
mp 2437 2910 6332
intro 6333
dne 6334
intro 6335
gen 6336
gen 6337
mp 2441 6289 6338
intro 6339
mp 1893 2910 2910
intro 6341
intro 6342
mp 1895 2910 6343
intro 6344
dne 6345
= 0 17
imp 6347 89
= 2 127
imp 6349 89
all 6350
imp 6351 89
spec 4896 17 4897
spec 112 17 2910
mp 6352 6353 6354
subst 206 0 17 2910 4902
mp 942 2910 6356
intro 6357
mp 6348 6355 6358
mp 602 6346 6359
= 162 285
imp 6361 89
imp 1925 6362
imp 6363 89
imp 6364 89
all 6365
imp 6366 89
imp 473 6367
imp 6368 89
imp 4337 6369
mp 6368 2910 2910
intro 6371
intro 6372
mp 6370 2910 6373
intro 6374
dne 6375
= 0 127
imp 6377 89
= 2 142
imp 6379 89
all 6380
imp 6381 89
spec 4896 127 4897
spec 112 127 2910
mp 6382 6383 6384
subst 206 0 127 2910 4902
mp 1430 2910 6386
intro 6387
mp 6378 6385 6388
mp 473 6376 6389
= 127 17
imp 6391 202
+ 1916 5
= 6393 285
imp 6394 89
imp 620 6395
imp 6396 89
= 769 621
imp 6398 89
all 6399
imp 6400 89
+ 2244 17
= 6402 621
imp 6403 89
imp 6401 6404
imp 6405 89
= 7 621
imp 6407 89
all 6408
imp 6409 89
+ 1235 1
= 6411 621
imp 6412 89
imp 6410 6413
imp 6414 89
= 142 127
imp 6416 1932
imp 6417 89
imp 6415 6418
imp 6406 6419
= 323 628
imp 6421 89
all 6422
imp 6423 89
+ 2285 127
= 6425 628
imp 6426 89
imp 6424 6427
imp 6428 89
* 621 5
+ 6430 1
= 6431 628
imp 6432 89
imp 2473 6433
imp 6434 89
= 285 5
imp 2651 89
imp 6436 6437
imp 6438 89
imp 6435 6439
imp 6429 6440
all 6441
= 769 794
imp 6443 89
all 6444
imp 6445 89
+ 5198 17
= 6447 794
imp 6448 89
imp 6446 6449
imp 6450 89
= 621 5
imp 6452 1932
imp 6453 89
imp 5746 6454
imp 6451 6455
all 6456
all 6457
= 769 827
imp 6459 89
all 6460
imp 6461 89
* 794 127
+ 6463 17
= 6464 827
imp 6465 89
imp 6462 6466
imp 6467 89
imp 5784 1934
imp 6468 6469
all 6470
all 6471
all 6472
= 1917 1330
imp 6474 89
imp 1915 6475
imp 6476 89
= 1926 1330
imp 6478 89
imp 1925 6479
imp 6480 89
imp 6481 1934
imp 6477 6482
all 6483
all 6484
all 6485
all 6486
spec 1941 285 2910
spec 6487 142 6488
spec 6473 127 6489
spec 6458 5 6490
spec 6442 17 6491
spec 6420 1 6492
mp 6397 6493 2910
mp 6364 6494 2910
mp 6391 2910 2910
intro 6496
intro 6497
mp 6392 6495 6498
intro 6499
dne 6500
intro 6501
mp 6361 2910 2910
intro 6503
intro 6504
mp 6363 2910 6505
intro 6506
dne 6507
mp 6361 6502 6508
intro 6509
mp 1925 2910 2910
intro 6511
intro 6512
mp 6363 2910 6513
intro 6514
dne 6515
mp 1925 6510 6516
intro 6517
mp 6364 6518 2910
mp 6391 2910 6519
intro 6520
gen 6521
mp 6366 6390 6522
intro 6523
dne 6524
intro 6525
mp 1886 2910 2910
intro 6527
intro 6528
mp 1888 2910 6529
intro 6530
dne 6531
mp 1886 6526 6532
intro 6533
mp 1884 2910 2910
intro 6535
intro 6536
mp 1888 2910 6537
intro 6538
dne 6539
mp 1884 6534 6540
intro 6541
mp 1889 6542 2910
mp 37 2910 6543
intro 6544
gen 6545
mp 1891 6360 6546
intro 6547
dne 6548
mp 119 2910 6549
intro 6550
mp 2417 2910 2910
intro 6552
intro 6553
mp 2428 2910 6554
intro 6555
dne 6556
mp 942 6557 2910
subst 1047 1 0 6558 4259
mp 943 2910 2910
intro 6560
intro 6561
mp 1895 2910 6562
intro 6563
dne 6564
mp 942 6565 2910
subst 1931 0 1 6559 6566
mp 119 2910 6567
intro 6568
mp 1005 6551 6569
intro 6570
dne 6571
intro 6572
intro 6573
gen 6574
gen 6575
gen 6576
gen 6577
mp 2435 6340 6578
intro 6579
spec 49 1 2910
* 0 5
= 1 6582
refl 48
law 6584
subst 6583 48 5 2910 6585
subst 1931 48 0 6581 6586
mp 940 2910 6587
intro 6588
gen 6589
mp 2413 2910 6590
intro 6591
dne 6592
intro 6593
gen 6594
mp 2416 6580 6595
intro 6596
= 127 18
imp 2808 942
imp 1277 2827
all 6600
all 6601
imp 6602 1447
imp 6603 89
imp 6604 89
imp 265 6605
imp 6606 89
imp 6607 89
all 6608
imp 6609 89
imp 6610 89
all 6611
imp 6612 89
imp 6613 2347
imp 6614 89
imp 6615 89
all 6616
imp 6617 89
imp 6618 2976
imp 6619 89
imp 6620 89
imp 2345 6621
imp 6622 89
imp 6623 89
imp 6599 6624
imp 6625 89
imp 6626 89
all 6627
= 142 1031
imp 5199 2141
imp 3068 5217
imp 6631 89
imp 6632 89
all 6633
imp 6634 89
imp 5223 2558
imp 2552 6636
imp 6637 89
imp 6635 6638
imp 6639 89
imp 6640 89
imp 6630 6641
imp 6642 89
imp 6643 89
imp 3032 6644
imp 6645 89
imp 6646 89
all 6647
imp 6648 89
imp 5239 940
imp 6024 5257
imp 6651 89
imp 6652 89
all 6653
imp 6654 89
imp 5263 3236
imp 3230 6656
imp 6657 89
imp 6655 6658
imp 6659 89
imp 6660 89
imp 6650 6661
imp 6662 89
imp 6663 89
imp 6010 6664
imp 6665 89
imp 6666 89
all 6667
imp 6668 89
+ 142 127
= 1 6670
imp 6669 6671
imp 2808 2242
= 2285 0
imp 6674 2242
imp 2251 2827
all 6676
all 6677
imp 6678 2272
imp 6679 89
imp 6680 89
imp 265 6681
imp 6682 89
imp 6683 89
all 6684
imp 6685 89
imp 6686 89
all 6687
imp 6688 89
= 2284 5198
imp 6690 89
imp 6689 6691
imp 6692 89
imp 6693 89
all 6694
imp 6695 89
imp 6674 89
= 2851 69
imp 6698 89
all 6699
imp 6700 89
imp 6701 89
imp 6697 6702
imp 2850 6703
imp 6704 89
imp 6696 6705
imp 6706 89
imp 6707 89
imp 6675 6708
imp 6709 89
imp 6710 89
imp 6673 6711
imp 6712 89
= 6670 0
imp 2490 6714
imp 5199 6714
+ 1330 827
= 184 6717
imp 6718 89
all 6719
imp 6720 89
imp 6721 2512
all 6722
all 6723
+ 794 628
s 6725
* 6726 5
s 6727
= 769 6728
imp 6729 89
all 6730
imp 6731 89
* 1 6728
+ 6733 127
= 17 6734
imp 6735 89
all 6736
imp 6737 89
imp 6738 89
imp 6732 6739
imp 6740 89
imp 6741 89
imp 6724 6742
imp 6743 89
imp 6744 89
imp 265 6745
imp 6746 89
imp 6747 89
all 6748
imp 6749 89
imp 6750 89
all 6751
imp 6752 89
imp 6753 5217
imp 6754 89
imp 6755 89
all 6756
imp 6757 89
imp 6758 6638
imp 6759 89
imp 6760 89
imp 6716 6761
imp 6762 89
imp 6763 89
imp 6715 6764
imp 6765 89
imp 5349 940
imp 5324 5367
imp 6768 89
imp 6769 89
all 6770
imp 6771 89
imp 5373 3440
imp 3434 6773
imp 6774 89
imp 6772 6775
imp 6776 89
imp 6777 89
imp 6767 6778
imp 6779 89
imp 6780 89
imp 5310 6781
imp 6782 89
imp 6783 89
all 6784
imp 6785 89
+ 285 142
= 1 6787
imp 6786 6788
all 6789
imp 6766 6790
imp 5443 940
imp 5418 5447
imp 6793 89
imp 6794 89
all 6795
imp 6796 89
imp 5453 3611
imp 3605 6798
imp 6799 89
imp 6797 6800
imp 6801 89
imp 6802 89
imp 6792 6803
imp 6804 89
imp 6805 89
imp 5404 6806
imp 6807 89
imp 6808 89
all 6809
imp 6810 89
imp 6811 1668
all 6812
imp 6666 6813
all 6814
imp 5324 995
imp 6816 89
imp 6817 89
all 6818
imp 6819 89
imp 1005 3440
imp 3434 6821
imp 6822 89
imp 6820 6823
imp 6824 89
imp 6825 89
imp 943 6826
imp 6827 89
imp 6828 89
imp 5310 6829
imp 6830 89
imp 5502 1634
imp 6832 89
imp 6833 89
all 6834
imp 6835 89
imp 1599 3780
imp 3774 6837
imp 6838 89
imp 6836 6839
imp 6840 89
imp 6841 89
imp 1618 6842
imp 6843 89
imp 6844 89
imp 5487 6845
imp 6846 89
imp 6847 89
all 6848
imp 6849 89
imp 6850 1668
all 6851
imp 6831 6852
all 6853
all 6854
spec 1674 628 2910
spec 6855 2285 6856
spec 6815 1031 6857
spec 6791 59 6858
= 1459 628
imp 6860 89
imp 2934 6861
imp 6862 89
imp 6863 89
all 6864
imp 6865 89
= 2851 17
imp 6867 89
all 6868
imp 6869 89
imp 6870 89
imp 2636 6871
imp 2850 6872
imp 6873 89
imp 6866 6874
imp 6875 89
imp 6876 89
imp 2920 6877
imp 6878 89
imp 6879 89
imp 2919 6880
imp 6881 89
= 1171 794
imp 6883 89
imp 2543 6884
imp 6885 89
imp 6886 89
all 6887
imp 6888 89
= 2553 127
imp 6890 89
all 6891
imp 6892 89
imp 6893 89
imp 2597 6894
imp 2552 6895
imp 6896 89
imp 6889 6897
imp 6898 89
imp 6899 89
imp 3085 6900
imp 6901 89
imp 6902 89
imp 2491 6903
imp 6904 89
imp 2589 2630
imp 6906 89
imp 6907 89
all 6908
imp 6909 89
imp 6910 2639
imp 6911 89
imp 6912 89
imp 2920 6913
imp 6914 89
imp 6915 89
imp 2573 6916
imp 6917 89
* 1 163
= 6919 5215
imp 6920 89
imp 6753 6921
imp 6922 89
imp 6923 89
all 6924
imp 6925 89
= 2553 163
imp 6927 89
all 6928
imp 6929 89
imp 6930 89
imp 5223 6931
imp 2552 6932
imp 6933 89
imp 6926 6934
imp 6935 89
imp 6936 89
imp 6716 6937
imp 6938 89
imp 6939 89
imp 6715 6940
imp 6941 89
imp 6918 6942
imp 6905 6943
imp 2636 6944
imp 2597 6945
imp 4063 6946
= 1459 827
imp 6948 89
imp 3266 6949
imp 6950 89
imp 6951 89
all 6952
imp 6953 89
= 3231 17
imp 6955 89
all 6956
imp 6957 89
imp 6958 89
imp 3111 6959
imp 3230 6960
imp 6961 89
imp 6954 6962
imp 6963 89
imp 6964 89
imp 3252 6965
imp 6966 89
imp 6967 89
imp 3251 6968
imp 6969 89
imp 5214 2591
imp 6971 89
imp 6972 89
all 6973
imp 6974 89
imp 6975 3239
imp 6976 89
imp 6977 89
imp 3085 6978
imp 6979 89
imp 6980 89
imp 5197 6981
imp 6982 89
= 6787 0
imp 3167 6984
imp 5239 6984
+ 1557 1330
= 184 6987
imp 6988 89
all 6989
imp 6990 89
imp 6991 3190
all 6992
all 6993
s 2247
* 6995 5
s 6996
= 769 6997
imp 6998 89
all 6999
imp 7000 89
* 1 6997
+ 7002 127
= 17 7003
imp 7004 89
all 7005
imp 7006 89
imp 7007 89
imp 7001 7008
imp 7009 89
imp 7010 89
imp 6994 7011
imp 7012 89
imp 7013 89
imp 265 7014
imp 7015 89
imp 7016 89
all 7017
imp 7018 89
imp 7019 89
all 7020
imp 7021 89
= 2284 5255
imp 7023 89
imp 7022 7024
imp 7025 89
imp 7026 89
all 7027
imp 7028 89
= 3231 69
imp 7030 89
all 7031
imp 7032 89
imp 7033 89
imp 5263 7034
imp 3230 7035
imp 7036 89
imp 7029 7037
imp 7038 89
imp 7039 89
imp 6986 7040
imp 7041 89
imp 7042 89
imp 6985 7043
imp 7044 89
imp 6983 7045
imp 6970 7046
imp 2597 7047
imp 3111 7048
imp 5537 7049
all 7050
imp 3371 2613
imp 3287 2613
imp 3173 3394
all 7054
all 7055
imp 7056 3210
imp 7057 89
imp 7058 89
imp 265 7059
imp 7060 89
imp 7061 89
all 7062
imp 7063 89
imp 7064 89
all 7065
imp 7066 89
= 1459 1330
imp 7068 89
imp 7067 7069
imp 7070 89
imp 7071 89
all 7072
imp 7073 89
= 3435 17
imp 7075 89
all 7076
imp 7077 89
imp 7078 89
imp 3310 7079
imp 3434 7080
imp 7081 89
imp 7074 7082
imp 7083 89
imp 7084 89
imp 7053 7085
imp 7086 89
imp 7087 89
imp 7052 7088
imp 7089 89
imp 3506 3105
imp 7091 89
imp 7092 89
all 7093
imp 7094 89
imp 7095 3443
imp 7096 89
imp 7097 89
imp 3103 7098
imp 7099 89
imp 7100 89
imp 3490 7101
imp 7102 89
+ 621 17
= 7104 0
imp 3371 7105
imp 5349 7105
+ 2150 794
= 184 7108
imp 7109 89
all 7110
imp 7111 89
imp 7112 3394
all 7113
all 7114
+ 1330 621
s 7116
* 7117 5
s 7118
= 769 7119
imp 7120 89
all 7121
imp 7122 89
* 1 7119
+ 7124 127
= 17 7125
imp 7126 89
all 7127
imp 7128 89
imp 7129 89
imp 7123 7130
imp 7131 89
imp 7132 89
imp 7115 7133
imp 7134 89
imp 7135 89
imp 265 7136
imp 7137 89
imp 7138 89
all 7139
imp 7140 89
imp 7141 89
all 7142
imp 7143 89
= 2284 5365
imp 7145 89
imp 7144 7146
imp 7147 89
imp 7148 89
all 7149
imp 7150 89
= 3435 69
imp 7152 89
all 7153
imp 7154 89
imp 7155 89
imp 5373 7156
imp 3434 7157
imp 7158 89
imp 7151 7159
imp 7160 89
imp 7161 89
imp 7107 7162
imp 7163 89
imp 7164 89
imp 7106 7165
imp 7166 89
imp 7103 7167
imp 7090 7168
imp 3111 7169
imp 3310 7170
imp 5635 7171
all 7172
all 7173
= 59 2811
imp 7175 89
all 7176
imp 7177 89
= 1 2150
imp 2111 7179
imp 7178 7180
all 7181
imp 7182 89
imp 3605 7183
imp 7184 89
= 1459 1557
imp 7186 89
imp 3641 7187
imp 7188 89
imp 7189 89
all 7190
imp 7191 89
= 3606 17
imp 7193 89
all 7194
imp 7195 89
imp 7196 89
imp 3514 7197
imp 3605 7198
imp 7199 89
imp 7192 7200
imp 7201 89
imp 7202 89
imp 3627 7203
imp 7204 89
imp 7205 89
imp 3626 7206
imp 7207 89
imp 3563 2242
imp 5443 2242
imp 2251 3582
all 7211
all 7212
imp 7213 2272
imp 7214 89
imp 7215 89
imp 265 7216
imp 7217 89
imp 7218 89
all 7219
imp 7220 89
imp 7221 89
all 7222
imp 7223 89
= 2284 5445
imp 7225 89
imp 7224 7226
imp 7227 89
imp 7228 89
all 7229
imp 7230 89
= 3606 69
imp 7232 89
all 7233
imp 7234 89
imp 7235 89
imp 5453 7236
imp 3605 7237
imp 7238 89
imp 7231 7239
imp 7240 89
imp 7241 89
imp 7210 7242
imp 7243 89
imp 7244 89
imp 7209 7245
imp 7246 89
imp 5400 7247
imp 7208 7248
imp 3310 7249
imp 3514 7250
imp 7185 7251
all 7252
all 7253
all 7254
= 59 2496
imp 7256 89
all 7257
imp 7258 89
= 1 2811
imp 2111 7260
imp 7259 7261
all 7262
imp 7263 89
imp 3774 7264
imp 7265 89
= 1459 2150
imp 7267 89
imp 3810 7268
imp 7269 89
imp 7270 89
all 7271
imp 7272 89
= 3775 17
imp 7274 89
all 7275
imp 7276 89
imp 7277 89
imp 3685 7278
imp 3774 7279
imp 7280 89
imp 7273 7281
imp 7282 89
imp 7283 89
imp 3796 7284
imp 7285 89
imp 7286 89
imp 3795 7287
imp 7288 89
imp 3846 1634
imp 7290 89
imp 7291 89
all 7292
imp 7293 89
imp 7294 6839
imp 7295 89
imp 7296 89
imp 2206 7297
imp 7298 89
imp 7299 89
imp 3830 7300
imp 7301 89
imp 3733 2242
imp 5539 2242
imp 2251 3751
all 7305
all 7306
imp 7307 2272
imp 7308 89
imp 7309 89
imp 265 7310
imp 7311 89
imp 7312 89
all 7313
imp 7314 89
imp 7315 89
all 7316
imp 7317 89
= 2284 3716
imp 7319 89
imp 7318 7320
imp 7321 89
imp 7322 89
all 7323
imp 7324 89
= 3775 69
imp 7326 89
all 7327
imp 7328 89
imp 7329 89
imp 5548 7330
imp 3774 7331
imp 7332 89
imp 7325 7333
imp 7334 89
imp 7335 89
imp 7304 7336
imp 7337 89
imp 7338 89
imp 7303 7339
imp 7340 89
imp 7302 7341
imp 7289 7342
imp 1599 7343
imp 3685 7344
imp 7266 7345
all 7346
all 7347
all 7348
all 7349
= 59 3174
imp 7351 89
all 7352
imp 7353 89
= 1 2496
imp 2111 7355
imp 7354 7356
all 7357
imp 7358 89
imp 3952 7359
imp 7360 89
imp 3988 2182
imp 7362 89
imp 7363 89
all 7364
imp 7365 89
= 3953 17
imp 7367 89
all 7368
imp 7369 89
imp 7370 89
imp 2142 7371
imp 3952 7372
imp 7373 89
imp 7366 7374
imp 7375 89
imp 7376 89
imp 2149 7377
imp 7378 89
imp 7379 89
imp 3973 7380
imp 7381 89
imp 4022 1634
imp 7383 89
imp 7384 89
all 7385
imp 7386 89
imp 7387 5604
imp 7388 89
imp 7389 89
imp 2206 7390
imp 7391 89
imp 7392 89
imp 4008 7393
imp 7394 89
imp 3911 2242
imp 2251 3929
all 7397
all 7398
imp 7399 2272
imp 7400 89
imp 7401 89
imp 265 7402
imp 7403 89
imp 7404 89
all 7405
imp 7406 89
imp 7407 89
all 7408
imp 7409 89
imp 7410 2287
imp 7411 89
imp 7412 89
all 7413
imp 7414 89
= 3953 69
imp 7416 89
all 7417
imp 7418 89
imp 7419 89
imp 2293 7420
imp 3952 7421
imp 7422 89
imp 7415 7423
imp 7424 89
imp 7425 89
imp 2246 7426
imp 7427 89
imp 7428 89
imp 7396 7429
imp 7430 89
imp 7395 7431
imp 7382 7432
imp 1599 7433
imp 2142 7434
imp 7361 7435
all 7436
all 7437
all 7438
all 7439
all 7440
spec 2320 628 2910
spec 7441 621 7442
spec 7350 285 7443
spec 7255 127 7444
spec 7174 17 7445
spec 7051 5 7446
spec 6947 1 7447
mp 3891 7448 2910
mp 2636 7449 2910
mp 2142 7450 2910
mp 6882 7451 2910
mp 6626 7452 2910
mp 6713 6859 7453
spec 6672 142 7454
mp 6649 7455 2910
mp 6629 2910 7456
intro 7457
gen 7458
mp 6628 2910 7459
intro 7460
dne 7461
mp 6598 2910 7462
intro 7463
gen 7464
mp 2365 2910 7465
intro 7466
dne 7467
intro 7468
intro 7469
intro 7470
gen 7471
gen 7472
gen 7473
intro 7474
intro 7475
intro 7476
gen 7477
gen 7478
gen 7479
mp 2410 6597 7480
intro 7481
imp 2808 6714
imp 6674 6714
imp 6721 2827
all 7485
all 7486
imp 7487 6742
imp 7488 89
imp 7489 89
imp 265 7490
imp 7491 89
imp 7492 89
all 7493
imp 7494 89
imp 7495 89
all 7496
imp 7497 89
* 1 462
= 7499 5198
imp 7500 89
imp 7498 7501
imp 7502 89
imp 7503 89
all 7504
imp 7505 89
= 2851 462
imp 7507 89
all 7508
imp 7509 89
imp 7510 89
imp 6697 7511
imp 2850 7512
imp 7513 89
imp 7506 7514
imp 7515 89
imp 7516 89
imp 7484 7517
imp 7518 89
imp 7519 89
imp 7483 7520
imp 7521 89
imp 2934 2182
imp 7523 89
imp 7524 89
all 7525
imp 7526 89
imp 2142 6871
imp 2850 7528
imp 7529 89
imp 7527 7530
imp 7531 89
imp 7532 89
imp 2149 7533
imp 7534 89
imp 7535 89
imp 2919 7536
imp 7537 89
imp 2490 6984
imp 5199 6984
imp 6991 2512
all 7541
all 7542
imp 7543 7011
imp 7544 89
imp 7545 89
imp 265 7546
imp 7547 89
imp 7548 89
all 7549
imp 7550 89
imp 7551 89
all 7552
imp 7553 89
* 1 1916
= 7555 5215
imp 7556 89
imp 7554 7557
imp 7558 89
imp 7559 89
all 7560
imp 7561 89
= 2553 1916
imp 7563 89
all 7564
imp 7565 89
imp 7566 89
imp 5223 7567
imp 2552 7568
imp 7569 89
imp 7562 7570
imp 7571 89
imp 7572 89
imp 7540 7573
imp 7574 89
imp 7575 89
imp 7539 7576
imp 7577 89
= 3163 5
imp 7579 89
all 7580
imp 7581 89
imp 7582 2780
imp 3230 7583
spec 4704 794 4705
spec 7584 51 7585
mp 2552 2910 2910
intro 7587
intro 7588
mp 4062 2910 7589
intro 7590
dne 7591
mp 2552 7586 7592
mp 2490 7593 2910
mp 4698 4699 7594
intro 7595
dne 7596
intro 7597
mp 7539 2910 7598
= 0 5198
= 328 5215
imp 7601 89
all 7602
imp 7603 89
spec 4717 5198 4718
= 328 5808
imp 7606 89
all 7607
imp 7608 89
imp 361 7609
imp 3145 7610
spec 368 628 2910
spec 7611 621 7612
= 0 628
imp 7614 89
= 2 794
imp 7616 89
all 7617
imp 7618 89
spec 4896 628 4897
spec 112 628 2910
mp 7619 7620 7621
subst 206 0 628 2910 4902
mp 2574 2910 7623
intro 7624
mp 7615 7622 7625
mp 3014 7613 7626
mp 2613 2910 5896
intro 7628
mp 5888 5895 7629
mp 2992 7627 7630
mp 7604 7605 7631
= 1 5215
refl 5198
law 7634
subst 7633 5198 0 2910 7635
mp 7600 7632 7636
intro 7637
mp 5199 7638 2910
intro 7639
dne 7640
intro 7641
mp 7540 2910 7642
s 1916
+ 7644 1
= 7645 6728
imp 7646 89
all 7647
imp 7648 89
+ 6733 1916
= 17 7650
imp 7651 89
all 7652
imp 7653 89
imp 7654 89
imp 7649 7655
imp 7656 89
imp 7657 89
imp 7487 7658
imp 7659 89
imp 7660 89
imp 265 7661
imp 7662 89
imp 7663 89
all 7664
imp 7665 89
imp 7666 89
all 7667
imp 7668 89
* 59 462
= 7670 5198
imp 7671 89
imp 7669 7672
imp 7673 89
spec 7560 59 2910
= 1237 6997
imp 7676 89
all 7677
imp 7678 89
+ 7002 1235
= 17 7680
imp 7681 89
all 7682
imp 7683 89
imp 7684 89
imp 7679 7685
imp 7686 89
imp 7687 89
imp 7543 7688
imp 7689 89
imp 7690 89
imp 265 7691
imp 7692 89
imp 7693 89
all 7694
imp 7695 89
imp 7696 89
all 7697
imp 7698 89
imp 2543 7699
imp 787 3190
all 7701
all 7702
imp 7703 881
imp 7704 89
imp 7705 89
imp 265 7706
imp 7707 89
imp 7708 89
all 7709
imp 7710 89
imp 7711 89
all 7712
imp 7713 89
+ 2150 621
= 184 7715
imp 7716 89
all 7717
imp 7718 89
imp 7719 3190
all 7720
all 7721
* 621 127
s 7723
+ 7724 1
+ 1330 142
s 7726
* 7727 5
s 7728
= 7725 7729
imp 7730 89
all 7731
imp 7732 89
* 1 7729
+ 7734 7723
= 17 7735
imp 7736 89
all 7737
imp 7738 89
imp 7739 89
imp 7733 7740
imp 7741 89
imp 7742 89
imp 7722 7743
imp 7744 89
imp 7745 89
imp 265 7746
imp 7747 89
imp 7748 89
all 7749
imp 7750 89
imp 7751 89
all 7752
imp 7753 89
imp 7714 7754
all 7755
= 323 2518
imp 7757 89
all 7758
imp 7759 89
+ 2523 142
= 17 7761
imp 7762 89
all 7763
imp 7764 89
imp 7765 89
imp 7760 7766
imp 7767 89
imp 7768 89
imp 2957 7769
imp 7770 89
imp 7771 89
imp 265 7772
imp 7773 89
imp 7774 89
all 7775
imp 7776 89
imp 7777 89
all 7778
imp 7779 89
imp 787 3394
all 7781
all 7782
imp 7783 881
imp 7784 89
imp 7785 89
imp 265 7786
imp 7787 89
imp 7788 89
all 7789
imp 7790 89
imp 7791 89
all 7792
imp 7793 89
+ 2811 621
= 184 7795
imp 7796 89
all 7797
imp 7798 89
imp 7799 3394
all 7800
all 7801
+ 1557 142
s 7803
* 7804 5
s 7805
= 1237 7806
imp 7807 89
all 7808
imp 7809 89
* 1 7806
+ 7811 1235
= 17 7812
imp 7813 89
all 7814
imp 7815 89
imp 7816 89
imp 7810 7817
imp 7818 89
imp 7819 89
imp 7802 7820
imp 7821 89
imp 7822 89
imp 265 7823
imp 7824 89
imp 7825 89
all 7826
imp 7827 89
imp 7828 89
all 7829
imp 7830 89
imp 7794 7831
all 7832
all 7833
imp 3068 7834
imp 787 3582
all 7836
all 7837
imp 7838 881
imp 7839 89
imp 7840 89
imp 265 7841
imp 7842 89
imp 7843 89
all 7844
imp 7845 89
imp 7846 89
all 7847
imp 7848 89
imp 1231 3582
all 7850
all 7851
imp 7852 1255
imp 7853 89
imp 7854 89
imp 265 7855
imp 7856 89
imp 7857 89
all 7858
imp 7859 89
imp 7860 89
all 7861
imp 7862 89
imp 7849 7863
all 7864
all 7865
imp 7714 7866
all 7867
spec 1272 794 2910
spec 7868 285 7869
spec 7835 5 7870
mp 7780 7871 2910
spec 7756 142 7872
spec 7700 1 7873
mp 2934 7874 2910
mp 7669 2910 7875
* 69 1916
= 7877 1
* 5 127
* 7879 1459
* 2039 7879
= 7881 1
* 628 1459
* 794 7879
= 7884 2851
refl 7883
law 7886
subst 7885 1459 621 2910 7887
* 1 7879
= 7881 7889
refl 7880
law 7891
subst 7890 7879 628 2910 7892
subst 7882 7883 5198 7888 7893
* 5 2044
* 1 7895
= 1 7881
* 1 2044
* 5 7898
* 5 4439
* 17 7900
= 7901 1
* 64 2044
* 5 17
* 7904 1
* 5 70
= 7905 7906
spec 86 1 2910
spec 85 5 7908
spec 7907 2044 7909
* 59 2044
* 69 4439
* 1 4439
= 7912 7913
= 70 1459
spec 66 5 2910
spec 7915 1 7916
refl 7911
law 7918
subst 7914 59 64 7917 7919
= 1 7912
* 163 1
* 127 59
= 7922 7923
all 7924
spec 86 5 2910
spec 7925 1 7926
spec 84 2044 7927
subst 7921 7911 7899 7928 7919
subst 7902 7911 7903 7920 7929
subst 7902 7903 7896 7910 7930
* 127 1459
* 5 7932
* 142 7879
* 17 7934
= 7935 70
= 7934 1
* 5 1916
= 7938 59
= 1006 5008
spec 66 127 2910
spec 7940 17 7941
refl 7499
law 7943
subst 7939 462 2044 7942 7944
* 1171 17
* 5 142
* 7947 1
* 5 1006
= 7948 7949
spec 85 127 7908
spec 7950 17 7951
* 370 17
* 1822 127
= 7954 1171
spec 7940 1 7941
refl 7953
law 7957
subst 7955 370 1171 7956 7958
= 1 7954
* 1822 1
* 142 59
= 7961 7962
* 1790 1
* 285 59
= 7964 7965
all 7966
spec 86 127 2910
spec 7967 1 7968
spec 7963 17 7969
subst 7960 7953 7932 7970 7958
subst 7937 7953 7946 7959 7971
subst 7937 7946 7499 7952 7972
subst 7937 7499 7898 7945 7973
refl 7933
law 7975
subst 7936 7932 7898 7974 7976
* 2039 1
* 17 1006
= 7978 7979
spec 7925 127 7926
spec 7980 1459 7981
subst 7882 7933 7899 7977 7982
subst 7882 7899 7896 7931 7983
subst 7897 7880 7896 7984 7892
* 64 462
* 7904 1916
= 7987 7905
refl 7986
law 7989
subst 7988 462 2044 7942 7990
= 7877 7555
refl 7670
law 7993
subst 7992 59 64 7917 7994
subst 7878 7986 7903 7991 7995
subst 7878 7903 7896 7910 7996
subst 7878 7896 7880 7985 7997
subst 7878 7880 5198 7894 7998
mp 7671 7876 7999
intro 8000
mp 7674 7675 8001
intro 8002
mp 7562 2910 8003
= 2553 142
imp 8005 89
all 8006
imp 8007 89
imp 8008 89
= 3231 285
imp 8010 89
all 8011
imp 8012 89
imp 8013 89
= 3231 1790
imp 8015 89
all 8016
imp 8017 89
imp 8018 89
imp 3236 8019
imp 8014 8020
imp 5537 8021
imp 3440 7156
imp 7079 8023
imp 5635 8024
all 8025
spec 2124 794 2910
spec 8026 127 8027
spec 8022 17 8028
mp 4063 8029 2910
= 5008 794
imp 8031 89
imp 3068 8032
imp 8033 89
imp 8034 89
all 8035
imp 8036 89
imp 2597 8009
imp 2552 8038
imp 8039 89
imp 8037 8040
imp 8041 89
imp 8042 89
imp 3010 8043
imp 8044 89
imp 8045 89
imp 3032 8046
imp 8047 89
imp 3221 3105
imp 8049 89
imp 8050 89
all 8051
imp 8052 89
imp 8053 3274
imp 8054 89
imp 8055 89
imp 3141 8056
imp 8057 89
imp 8058 89
imp 3168 8059
imp 8060 89
imp 8061 3273
imp 5324 3304
imp 8063 89
imp 8064 89
all 8065
imp 8066 89
imp 8067 3478
imp 8068 89
imp 8069 89
imp 5488 8070
imp 8071 89
imp 8072 89
imp 5310 8073
imp 8074 89
imp 8075 3477
all 8076
imp 5418 995
imp 8078 89
imp 8079 89
all 8080
imp 8081 89
imp 1005 3611
imp 3605 8083
imp 8084 89
imp 8082 8085
imp 8086 89
imp 8087 89
imp 943 8088
imp 8089 89
imp 8090 89
imp 5404 8091
imp 8092 89
imp 8093 8084
all 8094
all 8095
spec 1500 794 2910
spec 8096 628 8097
spec 8077 285 8098
spec 8062 127 8099
mp 8048 8100 2910
mp 2552 8101 7592
mp 2597 8102 2910
mp 8009 8030 8103
= 1171 628
imp 8105 89
imp 2543 8106
imp 8107 89
imp 8108 89
all 8109
imp 8110 89
imp 2636 6894
imp 2552 8112
imp 8113 89
imp 8111 8114
imp 8115 89
imp 8116 89
imp 2988 8117
imp 8118 89
imp 8119 89
imp 2491 8120
imp 8121 89
imp 3266 2591
imp 8123 89
imp 8124 89
all 8125
imp 8126 89
imp 8127 3239
imp 8128 89
imp 8129 89
imp 3010 8130
imp 8131 89
imp 8132 89
imp 3251 8133
imp 8134 89
imp 8135 3238
imp 5324 3105
imp 8137 89
imp 8138 89
all 8139
imp 8140 89
imp 8141 3443
imp 8142 89
imp 8143 89
imp 4230 8144
imp 8145 89
imp 8146 89
imp 5310 8147
imp 8148 89
imp 8149 3442
all 8150
spec 8096 621 8097
spec 8151 142 8152
spec 8136 17 8153
mp 8122 8154 2910
mp 2552 8155 7592
mp 2636 8156 2910
mp 6894 8104 8157
intro 8158
intro 8159
mp 7569 8004 8160
intro 8161
mp 7572 7643 8162
intro 8163
mp 7575 7599 8164
intro 8165
intro 8166
mp 2181 2910 2910
intro 8168
intro 8169
mp 7523 2910 8170
intro 8171
dne 8172
mp 2181 8167 8173
intro 8174
mp 2934 2910 2910
intro 8176
intro 8177
mp 7523 2910 8178
intro 8179
dne 8180
mp 2934 8175 8181
intro 8182
mp 7524 8183 2910
mp 7578 2910 8184
intro 8185
gen 8186
mp 7526 2910 8187
intro 8188
dne 8189
intro 8190
mp 7529 2910 2910
intro 8192
intro 8193
mp 7531 2910 8194
intro 8195
dne 8196
mp 7529 8191 8197
intro 8198
mp 7527 2910 2910
intro 8200
intro 8201
mp 7531 2910 8202
intro 8203
dne 8204
mp 7527 8199 8205
intro 8206
mp 7532 2910 2910
intro 8208
intro 8209
mp 7534 2910 8210
intro 8211
dne 8212
mp 7532 8207 8213
intro 8214
mp 2149 2910 2910
intro 8216
intro 8217
mp 7534 2910 8218
intro 8219
dne 8220
mp 2149 8215 8221
intro 8222
mp 7535 2910 2910
intro 8224
intro 8225
mp 7537 2910 8226
intro 8227
dne 8228
mp 7535 8223 8229
intro 8230
mp 2919 2910 2910
intro 8232
intro 8233
mp 7537 2910 8234
intro 8235
dne 8236
mp 2919 8231 8237
intro 8238
mp 7538 8239 2910
intro 8240
mp 2183 2910 8170
intro 8242
dne 8243
mp 2181 8241 8244
intro 8245
mp 2180 2910 2910
intro 8247
intro 8248
mp 2183 2910 8249
intro 8250
dne 8251
mp 2180 8246 8252
intro 8253
mp 2184 8254 2910
mp 7522 2910 8255
intro 8256
gen 8257
mp 2186 2910 8258
intro 8259
dne 8260
intro 8261
mp 2195 2910 2910
intro 8263
intro 8264
mp 2197 2910 8265
intro 8266
dne 8267
mp 2195 8262 8268
intro 8269
mp 2187 2910 2910
intro 8271
intro 8272
mp 2197 2910 8273
intro 8274
dne 8275
mp 2187 8270 8276
intro 8277
mp 2198 2910 2910
intro 8279
intro 8280
mp 2200 2910 8281
intro 8282
dne 8283
mp 2198 8278 8284
intro 8285
mp 2200 2910 8218
intro 8287
dne 8288
mp 2149 8286 8289
intro 8290
mp 2201 2910 2910
intro 8292
intro 8293
mp 2203 2910 8294
intro 8295
dne 8296
mp 2201 8291 8297
intro 8298
mp 2148 2910 2910
intro 8300
intro 8301
mp 2203 2910 8302
intro 8303
dne 8304
mp 2148 8299 8305
intro 8306
mp 2204 8307 2910
intro 8308
intro 8309
intro 8310
intro 8311
intro 8312
gen 8313
gen 8314
gen 8315
gen 8316
gen 8317
gen 8318
gen 8319
mp 2321 7482 8320
intro 8321
imp 378 1064
imp 1064 378
imp 8324 89
imp 8323 8325
imp 606 2083
all 8327
imp 481 1113
imp 397 8329
all 8330
= 59 161
imp 8332 89
all 8333
imp 8334 89
imp 8335 397
imp 397 8335
imp 8337 89
imp 8336 8338
imp 8339 89
imp 8331 8340
all 8341
spec 2109 5 2910
spec 8342 1 8343
spec 2107 17 8344
imp 2111 4547
imp 481 8346
all 8347
imp 8348 89
imp 1004 8349
mp 8348 2910 2910
intro 8351
intro 8352
mp 8350 2910 8353
intro 8354
dne 8355
spec 8347 1 8356
mp 606 8357 2910
mp 2111 8358 2910
subst 606 1 127 8359 2910
mp 1848 2910 8360
intro 8361
dne 8362
intro 8363
intro 8364
gen 8365
mp 8328 8345 8366
mp 8323 2910 2910
intro 8368
intro 8369
mp 8326 8367 8370
intro 8371
dne 8372
mp 378 8373 2910
mp 1064 2910 8374
intro 8375
intro 8376
intro 8377
intro 8378
gen 8379
gen 8380
gen 8381
mp 2125 8322 8382
intro 8383
imp 2048 397
imp 397 2048
imp 8386 89
imp 8385 8387
= 59 4439
imp 8389 89
all 8390
imp 8391 89
imp 8392 525
imp 525 8392
imp 8394 89
imp 8393 8395
imp 8396 89
imp 8331 8397
imp 8335 606
imp 606 8335
imp 8400 89
imp 8399 8401
imp 8402 89
imp 2085 8403
all 8404
spec 2097 5 2910
spec 8405 17 8406
spec 8398 1 8407
mp 2101 8408 2910
mp 8385 2910 2910
intro 8410
intro 8411
mp 8388 8409 8412
intro 8413
dne 8414
= 370 1171
spec 66 17 2910
spec 8416 5 8417
subst 1060 69 7904 8418 2910
mp 2048 8415 8419
intro 8420
mp 2102 2910 8421
= 1 462
refl 69
law 8424
subst 8423 69 7904 8418 8425
= 70 127
imp 8427 89
all 8428
imp 8429 89
= 70 163
imp 8431 89
all 8432
imp 8433 89
imp 8430 8434
spec 381 1 2910
spec 380 5 8436
spec 8435 17 8437
mp 397 8438 2910
subst 1060 7904 69 8426 8439
intro 8440
mp 2103 8422 8441
intro 8442
intro 8443
gen 8444
gen 8445
gen 8446
mp 2110 8384 8447
intro 8448
* 17 51
spec 53 17 2910
= 59 163
imp 8452 89
all 8453
imp 8454 89
imp 525 2070
imp 397 8456
all 8457
imp 8458 89
imp 2066 8459
imp 8460 89
imp 8461 89
imp 97 8462
imp 8463 89
= 55 127
imp 8465 89
all 8466
imp 8467 89
imp 606 2070
imp 525 8469
all 8470
imp 8471 89
imp 8468 8472
imp 8473 89
imp 8474 89
imp 2066 8475
imp 8476 89
= 59 1916
imp 8478 89
all 8479
imp 8480 89
* 142 51
= 59 8482
imp 8483 89
all 8484
imp 8485 89
imp 8481 8486
imp 8335 8487
imp 8477 8488
= 55 142
imp 8490 89
all 8491
imp 8492 89
imp 481 2070
imp 606 8494
all 8495
imp 8496 89
imp 8493 8497
imp 8498 89
imp 8499 89
imp 8468 8500
imp 8501 89
= 59 8450
imp 8503 89
all 8504
imp 8505 89
imp 2043 8506
imp 2048 8507
imp 8502 8508
all 8509
imp 2024 606
imp 481 8511
all 8512
imp 8513 89
imp 2016 8514
imp 8515 89
imp 8516 89
imp 2020 8517
imp 8518 89
imp 2038 2048
imp 2043 8520
imp 8519 8521
all 8522
all 8523
spec 2055 1 2910
spec 2054 5 8525
spec 8524 51 8526
spec 8510 17 8527
spec 8489 1 8528
spec 2081 1 2910
spec 2080 5 8530
mp 2085 8531 2910
mp 8464 8529 8532
= 1459 70
spec 8453 17 2910
spec 8416 1 8417
subst 4924 70 1459 8536 4921
mp 8534 8535 8537
intro 8538
mp 8455 8533 8539
mp 2089 8540 2910
subst 1060 8450 17 8451 8541
intro 8542
mp 2090 2910 8543
= 70 142
imp 8545 89
all 8546
imp 8547 89
= 70 1822
imp 8549 89
all 8550
imp 8551 89
imp 8548 8552
spec 380 17 8436
spec 8553 5 8554
mp 525 8555 2910
intro 8556
mp 2091 8544 8557
intro 8558
intro 8559
gen 8560
gen 8561
gen 8562
mp 2098 8449 8563
intro 8564
spec 97 5 2910
mp 2066 2910 8566
mp 97 2910 4798
spec 2058 1 2910
spec 2057 51 8569
spec 8327 1 2910
mp 525 8571 2910
mp 397 8572 2910
mp 1113 8570 8573
intro 8574
intro 8575
gen 8576
mp 2073 8568 8577
intro 8578
mp 2076 8567 8579
intro 8580
intro 8581
gen 8582
gen 8583
mp 2082 8565 8584
intro 8585
spec 92 5 2910
subst 1064 5 1 2910 8587
intro 8588
gen 8589
gen 8590
mp 2059 8586 8591
intro 8592
* 127 621
= 59 8594
imp 8595 89
all 8596
imp 8597 89
= 59 901
imp 8599 89
all 8600
imp 8601 89
* 142 628
= 59 8603
imp 8604 89
all 8605
imp 8606 89
* 142 621
= 59 8608
imp 8609 89
all 8610
imp 8611 89
imp 8612 397
imp 8607 8613
all 8614
imp 8615 89
imp 8602 8616
imp 8617 89
imp 8618 89
imp 8598 8619
imp 8620 89
imp 8621 89
all 8622
* 285 794
= 59 8624
imp 8625 89
all 8626
imp 8627 89
imp 8628 1742
all 8629
imp 8630 89
imp 397 8631
imp 8632 89
imp 8633 89
imp 8607 8634
imp 8635 89
imp 8636 89
all 8637
imp 8638 89
spec 2007 7947 2910
spec 8639 7879 8640
= 70 4439
imp 8642 89
all 8643
imp 8644 89
= 370 901
imp 8646 89
all 8647
imp 8648 89
= 370 8594
imp 8650 89
all 8651
imp 8652 89
mp 8618 2910 2910
intro 8654
intro 8655
mp 8620 2910 8656
intro 8657
dne 8658
mp 8615 2910 2910
intro 8660
intro 8661
mp 8617 8659 8662
intro 8663
dne 8664
spec 8614 17 8665
= 2034 2034
spec 8651 285 2910
refl 2034
law 8669
mp 8667 8668 8670
intro 8671
mp 8653 8666 8672
= 2039 2039
spec 8647 142 2910
refl 2039
law 8676
mp 8674 8675 8677
intro 8678
mp 8649 8673 8679
* 142 285
= 370 8681
imp 8682 89
all 8683
imp 8684 89
= 70 8681
imp 8686 89
all 8687
imp 8688 89
imp 1064 1010
imp 1848 8690
imp 1060 1367
imp 1471 8692
all 8693
spec 1068 17 2910
spec 8694 5 8695
spec 8691 4439 8696
= 370 8608
imp 8698 89
all 8699
imp 8700 89
= 370 8603
imp 8702 89
all 8703
imp 8704 89
* 285 628
= 59 8706
imp 8707 89
all 8708
imp 8709 89
imp 8710 525
imp 8628 8711
= 70 8608
imp 8713 89
all 8714
imp 8715 89
all 8712
imp 8717 89
imp 8716 8718
= 70 8603
imp 8720 89
all 8721
imp 8722 89
imp 8719 89
imp 8724 89
imp 8723 8725
mp 8724 2910 2910
intro 8727
intro 8728
mp 8726 2910 8729
intro 8730
dne 8731
mp 8717 2910 2910
intro 8733
intro 8734
mp 8719 8732 8735
intro 8736
dne 8737
spec 8712 17 8738
mp 8705 8739 2910
mp 8701 8740 2910
mp 374 8697 8741
* 285 621
= 59 8743
imp 8744 89
all 8745
imp 8746 89
* 285 17
* 8748 1
= 8749 1790
imp 8750 89
all 8751
imp 8752 89
imp 1060 8753
* 621 17
* 8755 1
= 8756 6430
imp 8757 89
all 8758
imp 8759 89
imp 1060 8760
all 8761
spec 2011 127 2910
spec 8762 1 8763
spec 8754 142 8764
imp 3895 2024
imp 2133 8766
= 1363 621
imp 8768 89
all 8769
imp 8770 89
all 8767
imp 8772 89
imp 8771 8773
= 1363 628
imp 8775 89
all 8776
imp 8777 89
imp 8774 89
imp 8779 89
imp 8778 8780
mp 8779 2910 2910
intro 8782
intro 8783
mp 8781 2910 8784
intro 8785
dne 8786
mp 8772 2910 2910
intro 8788
intro 8789
mp 8774 8787 8790
intro 8791
dne 8792
spec 8767 1 8793
= 7961 8603
imp 8795 89
all 8796
imp 8797 89
imp 8753 1060
imp 1599 8799
imp 8760 1060
imp 2142 8801
all 8802
spec 1324 127 2910
spec 8803 1 8804
spec 8800 621 8805
mp 1467 8806 2910
= 1 1822
refl 370
law 8809
subst 8808 370 5 2910 8810
mp 8723 2910 2910
intro 8812
intro 8813
mp 8726 2910 8814
intro 8815
dne 8816
subst 8628 5 370 8811 8817
mp 8798 8807 8818
mp 3895 8794 8819
= 7961 8608
imp 8821 89
all 8822
imp 8823 89
spec 8800 285 8805
mp 1467 8825 2910
mp 8716 2910 2910
intro 8827
intro 8828
mp 8719 8732 8829
intro 8830
dne 8831
subst 8710 5 370 8811 8832
mp 8824 8826 8833
mp 2024 8820 8834
mp 481 8765 8835
subst 8747 370 5 2910 8836
mp 8689 8742 8837
mp 8685 2910 8838
intro 8839
gen 8840
mp 1063 8680 8841
intro 8842
dne 8843
mp 8645 2910 8844
intro 8845
gen 8846
mp 8623 8641 8847
intro 8848
dne 8849
mp 2048 2910 8850
intro 8851
= 1 2044
= 1171 0
spec 49 17 2910
subst 8854 0 5 4824 8855
refl 7904
law 8857
subst 8853 7904 0 8856 8858
spec 102 1 2910
subst 1060 0 7904 8859 8860
mp 2048 2910 8861
intro 8862
mp 2322 8852 8863
intro 8864
dne 8865
intro 8866
intro 8867
intro 8868
gen 8869
gen 8870
gen 8871
gen 8872
gen 8873
mp 2056 8593 8874
intro 8875
* 1916 1
= 8877 161
imp 8878 89
all 8879
imp 8880 89
spec 8879 1 2910
* 1916 5
= 8883 1
* 127 70
* 142 163
= 8886 1006
refl 8885
law 8888
subst 8887 70 5 2910 8889
= 1 8886
= 8886 1
subst 8887 70 1459 8536 8889
subst 8892 7932 7898 7974 8893
subst 8891 8885 7898 8894 8889
* 2044 1
* 4439 5
= 8897 1
* 17 1171
* 127 7947
= 8900 1
* 1459 127
* 7879 1
* 5 370
= 8903 8904
spec 85 17 7908
spec 8905 127 8906
* 70 127
* 163 142
= 8909 5008
refl 8908
law 8911
subst 8910 70 1459 8536 8912
= 1 8909
all 7963
spec 86 17 2910
spec 8915 1 8916
spec 7924 127 8917
subst 8914 8908 8899 8918 8912
subst 8901 8908 8902 8913 8919
subst 8901 8902 7898 8907 8920
* 17 370
* 127 1822
= 8923 370
refl 8922
law 8925
subst 8924 370 1171 7956 8926
* 4439 1
* 127 1006
= 8928 8929
spec 8915 127 8916
spec 8930 1 8931
subst 8898 8922 8899 8927 8932
subst 8898 8899 7898 8921 8933
= 8883 64
refl 1316
law 8936
subst 8935 462 2044 7942 8937
subst 8884 8896 7898 8934 8938
subst 8884 7898 8885 8895 8939
subst 8884 8885 163 8890 8940
mp 1317 8882 8941
intro 8942
mp 8881 2910 8943
intro 8944
gen 8945
mp 1059 2910 8946
intro 8947
dne 8948
intro 8949
gen 8950
gen 8951
gen 8952
mp 2012 8876 8953
intro 8954
= 25 17
imp 8956 89
all 8957
imp 8958 89
= 128 127
imp 8960 89
all 8961
imp 8962 89
imp 481 1742
all 8964
imp 8965 89
imp 397 8966
imp 8967 89
imp 8968 89
imp 606 8969
imp 8970 89
imp 8971 89
all 8972
imp 8973 89
imp 8963 8974
imp 3129 2002
all 8976
spec 2005 5 2910
spec 8977 5 8978
spec 8975 1 8979
spec 107 5 2910
mp 8959 8980 8981
gen 8982
gen 8983
mp 2008 8955 8984
intro 8985
= 25 412
imp 8987 89
all 8988
imp 8989 89
imp 8990 2002
all 8991
all 8992
imp 2005 8993
all 8994
= 25 0
imp 8996 89
all 8997
imp 8998 89
imp 8999 2002
all 9000
all 9001
ind 2005
imp 525 1681
all 9004
imp 9005 89
imp 92 9006
imp 9007 89
imp 9008 89
imp 397 9009
imp 9010 89
spec 2000 1 2910
= 70 17
imp 9013 89
all 9014
imp 9015 89
imp 525 525
imp 397 9017
all 9018
imp 9019 89
imp 9016 9020
imp 9021 89
imp 9022 89
imp 1060 9023
imp 9024 89
spec 1679 5 2910
mp 8999 9026 2910
subst 1668 5 0 9027 4823
spec 1689 1 2910
subst 9025 0 5 9028 9029
mp 9011 9012 9030
intro 9031
intro 9032
gen 9033
gen 9034
mp 9002 9003 9035
imp 942 1047
= 1707 17
imp 9038 89
all 9039
imp 9040 89
imp 9041 89
imp 532 9042
imp 9043 89
imp 602 9044
imp 9045 89
imp 9037 9046
imp 9047 89
imp 9048 89
all 9049
spec 1740 1 2910
spec 1739 5 9051
imp 1993 89
all 9053
imp 9054 89
imp 1874 89
all 9056
imp 3328 2002
= 25 621
imp 9059 89
all 9060
imp 9061 89
imp 9062 2002
all 9063
spec 9064 1 2910
spec 9058 17 9065
= 7 322
imp 9067 89
all 9068
imp 9069 89
spec 247 1 2910
spec 246 127 9071
= 128 322
imp 9073 89
all 9074
imp 9075 89
imp 739 201
imp 1973 9077
= 769 17
imp 9079 89
all 9080
imp 9081 89
= 769 5
imp 9083 89
all 9084
imp 9085 89
imp 123 9086
imp 9082 9087
all 9088
spec 140 208 2910
spec 9089 17 9090
spec 9078 412 9091
mp 9045 2910 2910
intro 9093
intro 9094
mp 9047 2910 9095
intro 9096
dne 9097
mp 602 9098 6359
mp 532 2910 2910
intro 9100
intro 9101
mp 9043 9099 9102
intro 9103
dne 9104
mp 532 9092 9105
mp 9076 9106 2910
mp 9070 9072 9107
mp 477 9066 9108
imp 2024 1858
all 9110
imp 9111 89
imp 606 9112
imp 9113 89
imp 9114 89
imp 481 9115
imp 9116 89
imp 9117 89
all 9118
imp 9119 89
spec 9118 1 2910
= 17 127
imp 1555 9122
= 328 285
imp 9124 89
all 9125
imp 9126 89
+ 1363 127
= 9128 142
imp 9129 89
all 9130
imp 9131 89
imp 9132 89
imp 1915 9133
imp 9134 89
imp 9127 9135
imp 9136 89
imp 9123 9137
imp 9138 89
imp 2024 397
imp 606 9140
all 9141
imp 9142 89
imp 481 9143
imp 9144 89
imp 9145 89
imp 525 9146
imp 9147 89
imp 9148 9117
imp 9139 9149
= 5 142
imp 2141 9151
+ 1600 17
= 9153 285
imp 9154 89
all 9155
imp 9156 89
imp 9157 89
imp 787 9158
imp 9159 89
imp 2469 9160
imp 9161 89
imp 9152 9162
imp 9163 89
imp 3895 397
imp 525 9165
all 9166
imp 9167 89
imp 2024 9168
imp 9169 89
imp 9170 89
imp 397 9171
imp 9172 89
imp 3895 9140
all 9174
imp 9175 89
imp 481 9176
imp 9177 89
imp 9178 89
imp 2024 9179
imp 9180 89
imp 9173 9181
imp 9164 9182
all 9183
imp 2613 1968
+ 2188 17
= 9186 127
imp 9187 89
all 9188
imp 9189 89
imp 9190 89
imp 947 9191
imp 9192 89
imp 2992 9193
imp 9194 89
imp 9185 9195
imp 9196 89
imp 2133 397
imp 525 9198
all 9199
imp 9200 89
imp 3895 9201
imp 9202 89
imp 9203 89
imp 397 9204
imp 9205 89
imp 2133 1751
all 9207
imp 9208 89
imp 525 9209
imp 9210 89
imp 9211 89
imp 3895 9212
imp 9213 89
imp 9206 9214
imp 9197 9215
all 9216
all 9217
spec 1998 127 2910
spec 9218 17 9219
spec 9184 5 9220
spec 9150 1 9221
mp 1985 9222 2910
mp 1874 9223 2910
mp 1993 9121 9224
intro 9225
mp 9120 2910 9226
intro 9227
gen 9228
mp 9057 9109 9229
intro 9230
dne 9231
mp 9055 2910 9232
intro 9233
gen 9234
mp 9050 9052 9235
intro 9236
dne 9237
mp 2002 2910 9238
intro 9239
subst 9025 0 5 4824 9029
mp 9011 9012 9241
intro 9242
mp 2002 2910 9243
intro 9244
mp 2322 9240 9245
intro 9246
dne 9247
intro 9248
gen 9249
gen 9250
intro 9251
gen 9252
mp 8995 9036 9253
mp 2006 8986 9254
intro 9255
imp 481 9140
all 9257
imp 9258 89
imp 481 9259
imp 9260 89
imp 9261 89
imp 606 9262
imp 9263 89
imp 9264 9117
imp 2024 1742
all 9266
imp 9267 89
imp 397 9268
imp 9269 89
imp 9270 89
imp 481 9271
imp 9272 89
imp 525 9140
all 9274
imp 9275 89
imp 481 9276
imp 9277 89
imp 9278 89
imp 397 9279
imp 9280 89
imp 9273 9281
all 9282
spec 1762 17 2910
spec 9283 127 9284
spec 9265 1 9285
+ 142 1363
= 1800 9287
imp 9288 89
all 9289
imp 9290 89
imp 9291 89
all 9292
imp 9293 89
+ 142 6430
+ 285 1600
= 9295 9296
imp 9297 89
all 9298
imp 9299 89
imp 9300 89
all 9301
imp 9302 89
imp 9148 9264
imp 9303 9304
+ 285 5741
+ 127 2188
= 9306 9307
imp 9308 89
all 9309
imp 9310 89
imp 9311 89
all 9312
imp 9313 89
imp 481 9165
all 9315
imp 9316 89
imp 2024 9317
imp 9318 89
imp 9319 89
imp 606 9320
imp 9321 89
imp 9322 9173
imp 9314 9323
all 9324
+ 142 5779
+ 127 2851
= 9326 9327
imp 9328 89
all 9329
imp 9330 89
imp 9331 89
all 9332
imp 9333 89
imp 606 9198
all 9335
imp 9336 89
imp 3895 9337
imp 9338 89
imp 9339 89
imp 525 9340
imp 9341 89
imp 9342 9206
imp 9334 9343
all 9344
all 9345
spec 1879 127 2910
spec 9346 5 9347
spec 9325 17 9348
spec 9305 1 9349
imp 1555 1705
+ 1363 5
= 9352 142
imp 9353 89
all 9354
imp 9355 89
imp 9356 89
imp 1925 9357
imp 9358 89
imp 9127 9359
imp 9360 89
imp 9351 9361
imp 9362 89
+ 17 6430
= 9364 9296
imp 9365 89
all 9366
imp 9367 89
imp 9368 89
all 9369
imp 9370 89
imp 9363 9371
imp 940 4547
= 1725 285
imp 9374 89
all 9375
imp 9376 89
imp 9377 89
imp 349 9378
imp 9379 89
imp 332 9380
imp 9381 89
imp 9373 9382
imp 9383 89
+ 621 370
= 1778 9385
imp 9386 89
all 9387
imp 9388 89
imp 9389 89
all 9390
imp 9391 89
imp 9384 9392
all 9393
spec 1966 17 2910
spec 9394 127 9395
spec 9372 5 9396
mp 1985 9397 2910
mp 9294 9350 9398
mp 1874 9399 2910
mp 1866 9286 9400
intro 9401
intro 9402
gen 9403
gen 9404
gen 9405
gen 9406
mp 1999 9256 9407
intro 9408
imp 2429 89
all 9410
= 1691 285
imp 9412 89
imp 532 9413
imp 9414 89
imp 9415 89
all 9416
imp 9417 89
imp 332 9418
imp 9419 89
imp 1902 9420
imp 9421 89
imp 9422 89
all 9423
imp 9424 89
spec 1910 17 2910
spec 9425 5 9426
+ 285 1006
= 1823 9428
imp 9429 89
all 9430
imp 9431 89
imp 9432 89
all 9433
imp 9434 89
spec 9433 1 2910
+ 5 70
+ 127 4916
= 9437 9438
spec 1958 0 2910
= 1778 1
+ 163 17
= 9442 1
* 127 0
+ 142 9444
= 1 9445
= 9445 1
+ 127 0
add0 127
law 9449
= 9445 143
refl 9438
law 9452
subst 9451 4916 0 4918 9453
subst 9447 9448 127 9450 9454
subst 9446 9438 127 9455 9453
= 5 127
imp 942 9457
+ 370 17
= 9459 142
imp 9460 89
all 9461
imp 9462 89
imp 9463 89
imp 844 9464
imp 9465 89
imp 602 9466
imp 9467 89
imp 9458 9468
imp 9469 89
imp 6370 89
imp 1430 4547
+ 1006 5
= 9473 285
imp 9474 89
all 9475
imp 9476 89
imp 9477 89
imp 1884 9478
imp 9479 89
imp 473 9480
imp 9481 89
imp 9472 9482
imp 9483 89
imp 9484 2419
imp 9471 9485
+ 8748 1
= 9487 621
imp 9488 89
imp 6410 9489
imp 9490 89
imp 9491 89
all 9492
imp 9493 89
imp 9127 9494
imp 9495 89
imp 1618 9496
imp 9497 89
imp 1555 5117
= 9352 621
imp 9500 89
all 9501
imp 9502 89
imp 9503 89
imp 1925 9504
imp 9505 89
imp 9127 9506
imp 9507 89
imp 9499 9508
imp 9509 89
imp 9510 1927
imp 9498 9511
all 9512
= 1885 628
imp 9514 89
imp 1884 9515
imp 9516 89
imp 9517 89
all 9518
imp 9519 89
imp 602 9520
imp 9521 89
imp 943 9522
imp 9523 89
= 1 621
imp 942 9525
= 1707 628
imp 9527 89
all 9528
imp 9529 89
imp 9530 89
imp 532 9531
imp 9532 89
imp 602 9533
imp 9534 89
imp 9526 9535
imp 9536 89
= 1691 621
imp 9537 9538
imp 9524 9539
all 9540
all 9541
spec 1954 127 2910
spec 9542 17 9543
spec 9513 1 9544
spec 9486 5 9545
mp 2429 9546 2910
mp 9470 9547 2910
subst 9443 127 9438 9456 9548
+ 1459 5
= 1 9442
= 9442 42
refl 1725
law 9553
subst 9552 70 1459 8536 9554
subst 9551 1725 9550 9555 9554
+ 5 1459
= 25 42
spec 15 5 2910
spec 9558 1459 9559
= 1778 25
refl 9437
law 9562
subst 9561 70 1459 8536 9563
subst 9441 9557 9550 9560 9564
subst 9441 9550 1725 9556 9565
subst 9441 1725 9438 9549 9566
mp 9439 9440 9567
intro 9568
mp 1960 9436 9569
intro 9570
mp 9435 2910 9571
intro 9572
gen 9573
mp 9411 9427 9574
intro 9575
dne 9576
intro 9577
gen 9578
gen 9579
gen 9580
mp 1967 9409 9581
intro 9582
+ 1916 1
= 9584 285
imp 9585 89
imp 1925 9586
imp 9587 89
imp 9588 89
all 9589
imp 9590 89
imp 473 9591
imp 9592 89
imp 1431 9593
imp 9594 89
imp 9484 1889
imp 9595 9596
imp 473 9597
imp 9510 1930
imp 9498 9599
imp 9127 9600
all 9601
imp 9538 89
imp 532 9603
imp 9604 89
imp 9537 9605
imp 9524 9606
imp 602 9607
all 9608
all 9609
spec 1948 127 2910
spec 9610 17 9611
spec 9602 5 9612
spec 9598 1 9613
mp 602 9614 6359
mp 1896 9615 2910
mp 1718 9616 2910
mp 1692 2910 2910
intro 9618
intro 9619
mp 1694 9617 9620
intro 9621
dne 9622
mp 1692 2910 9623
intro 9624
= 554 1
mp 1706 2910 2910
intro 9627
intro 9628
mp 1717 2910 9629
intro 9630
dne 9631
mp 942 9632 2910
spec 3 1 2910
= 554 13
= 462 1
spec 49 5 2910
= 462 1459
subst 9638 17 0 2910 8425
subst 9636 6582 0 9637 9639
refl 1691
law 9641
subst 9635 69 0 9640 9642
subst 9626 2 1 9634 9643
subst 9626 1 127 9633 9644
mp 1692 2910 9645
intro 9646
mp 1005 9625 9647
intro 9648
dne 9649
intro 9650
intro 9651
gen 9652
gen 9653
gen 9654
gen 9655
mp 1955 9583 9656
intro 9657
mp 602 6346 2910
= 554 142
imp 9660 89
imp 1973 9661
imp 9662 89
= 1974 285
imp 9664 89
all 9665
imp 9666 89
imp 9667 89
imp 1973 9668
imp 9669 89
imp 1915 9665
imp 9671 89
+ 2244 1
= 9673 621
imp 9674 89
imp 6410 9675
imp 9676 89
imp 1968 89
imp 2651 9678
+ 1790 1
= 9680 621
imp 9681 89
imp 6410 9682
imp 9683 89
imp 5084 1932
imp 9685 89
imp 9684 9686
imp 6406 9687
spec 6442 1 6491
spec 9688 17 9689
mp 6397 9690 2910
mp 9672 9691 2910
mp 1968 2910 2910
intro 9693
intro 9694
mp 9679 9692 9695
intro 9696
dne 9697
subst 9677 5 17 9698 2910
intro 9699
mp 1915 2910 2910
mp 9664 9701 2910
intro 9702
mp 9672 9700 9703
mp 1921 2910 9704
intro 9705
gen 9706
mp 9666 2910 9707
intro 9708
dne 9709
intro 9710
mp 9667 2910 2910
intro 9712
intro 9713
mp 9669 2910 9714
intro 9715
dne 9716
mp 9667 9711 9717
intro 9718
mp 1973 2910 2910
intro 9720
intro 9721
mp 9669 2910 9722
intro 9723
dne 9724
mp 1973 9719 9725
intro 9726
imp 1430 9151
imp 473 9670
imp 9729 89
imp 9728 9730
mp 9729 2910 2910
intro 9732
intro 9733
mp 9731 2910 9734
intro 9735
dne 9736
mp 473 9737 2910
mp 9670 9727 9738
intro 9739
mp 1886 9740 6532
intro 9741
mp 1884 9742 6540
intro 9743
mp 1889 9744 2910
mp 9663 2910 9745
intro 9746
gen 9747
mp 1891 9659 9748
intro 9749
dne 9750
intro 9751
intro 9752
intro 9753
gen 9754
gen 9755
gen 9756
gen 9757
mp 1949 9658 9758
intro 9759
= 285 208
imp 9761 89
all 9762
spec 451 142 2910
= 328 412
imp 9765 89
all 9766
imp 9767 89
= 328 322
imp 9769 89
all 9770
imp 9771 89
= 323 5
imp 9773 89
all 9774
imp 9775 89
imp 9776 361
imp 9772 9777
spec 4732 183 4733
spec 9778 142 9779
imp 112 356
spec 190 0 2910
spec 9781 17 9782
mp 6352 9783 6354
mp 9768 9780 9784
intro 9701
intro 9786
mp 1920 2910 9787
intro 9788
dne 9789
mp 1915 9785 9790
mp 9127 9764 9791
= 142 17
imp 1656 89
imp 9793 9794
imp 9795 89
= 323 6
imp 9797 89
all 9798
imp 9799 89
* 208 142
+ 9801 127
= 9802 621
imp 9803 89
imp 9800 9804
imp 9805 89
* 208 17
+ 9807 5
= 9808 621
imp 9809 89
imp 188 9810
imp 9811 89
= 128 285
imp 9813 89
all 9814
imp 9815 89
= 1424 127
imp 9817 89
all 9818
imp 9819 89
= 1549 5
imp 9821 89
all 9822
imp 9823 89
= 8 621
imp 9825 89
all 9826
imp 9827 89
imp 9828 3338
imp 9824 9829
spec 229 142 2910
spec 9830 17 9831
= 769 183
imp 9833 89
all 9834
imp 9835 89
* 6 127
+ 9837 17
= 9838 628
+ 58 142
= 9840 628
imp 9841 477
imp 9839 9842
imp 9836 9843
= 323 412
imp 9845 89
all 9846
imp 9847 89
* 183 5
+ 9849 127
= 9850 794
* 183 1
+ 9852 285
= 9853 794
imp 9854 219
imp 9851 9855
imp 9848 9856
all 9857
= 4312 322
imp 9859 89
all 9860
imp 9861 89
* 412 5
+ 9863 142
= 9864 827
= 691 827
imp 9866 219
imp 9865 9867
imp 9862 9868
all 9869
all 9870
= 673 1330
= 676 1330
imp 9873 219
imp 9872 9874
imp 671 9875
all 9876
all 9877
all 9878
= 673 1557
= 676 1557
imp 9881 219
imp 9880 9882
imp 671 9883
all 9884
all 9885
all 9886
all 9887
spec 685 621 2910
spec 9888 1 9889
spec 9879 5 9890
spec 9871 127 9891
spec 9858 17 9892
spec 9844 142 9893
mp 188 9894 2910
mp 9809 9895 2910
mp 9803 9896 2910
mp 9820 9832 9897
= 4312 183
imp 9899 89
all 9900
imp 9901 89
* 6 285
+ 9903 142
= 9904 628
+ 58 17
= 9906 628
imp 9907 9828
imp 9905 9908
imp 9902 9909
+ 893 1
= 9911 412
imp 9912 89
all 9913
imp 9914 89
+ 9849 285
= 9916 794
+ 9852 127
= 9918 794
imp 9919 219
imp 9917 9920
imp 9915 9921
all 9922
+ 1376 1
= 9924 322
imp 9925 89
all 9926
imp 9927 89
+ 9863 621
= 9929 827
imp 9930 9867
imp 9928 9931
all 9932
all 9933
spec 9879 127 9890
spec 9934 5 9935
spec 9923 142 9936
spec 9910 17 9937
mp 9800 9938 2910
mp 9803 9939 2910
mp 9809 9940 2910
mp 9816 9898 9941
mp 9793 2910 9942
+ 9801 5
= 9802 9944
+ 1 142
= 9946 42
imp 9947 9793
+ 1 285
= 9949 13
imp 9950 6436
all 9951
spec 46 127 2910
spec 9952 5 9953
spec 9948 9801 9954
= 9904 1
= 628 1
= 9838 9906
refl 142
law 9959
subst 5117 142 17 9942 9960
refl 9808
law 9962
subst 9958 17 142 9961 9963
= 1 9838
subst 9965 9808 621 2910 9963
subst 9957 9808 9944 9964 9966
subst 9956 621 9944 9967 2910
mp 9945 9955 9968
mp 1656 9943 9969
intro 9970
intro 9971
mp 9809 2910 2910
intro 9973
intro 9974
mp 9811 2910 9975
intro 9976
dne 9977
mp 9809 9972 9978
intro 9979
mp 188 2910 2910
intro 9981
intro 9982
mp 9811 2910 9983
intro 9984
dne 9985
mp 188 9980 9986
intro 9987
+ 1171 17
= 9989 628
imp 9990 89
imp 9086 9991
imp 9992 89
subst 9993 285 208 2910 2910
mp 9812 9988 9994
intro 9995
mp 9803 2910 2910
intro 9997
intro 9998
mp 9805 2910 9999
intro 10000
dne 10001
mp 9803 9996 10002
intro 10003
mp 9800 2910 2910
intro 10005
intro 10006
mp 9805 2910 10007
intro 10008
dne 10009
mp 9800 10004 10010
intro 10011
= 4312 5
imp 10013 89
all 10014
imp 10015 89
+ 5031 142
= 10017 628
imp 10018 89
imp 10016 10019
imp 10020 89
subst 10021 285 208 2910 2910
mp 9806 10012 10022
mp 9796 2910 10023
intro 10024
gen 10025
mp 9763 9792 10026
intro 10027
dne 10028
intro 10029
intro 10030
gen 10031
gen 10032
gen 10033
gen 10034
gen 10035
gen 10036
mp 1942 9760 10037
intro 10038
= 1691 142
imp 10040 89
imp 532 10041
imp 10042 89
imp 10043 89
all 10044
imp 10045 89
imp 10046 89
all 10047
imp 10048 89
imp 361 10049
spec 1703 5 2910
spec 10050 1 10051
mp 361 10052 4906
imp 9411 89
imp 1930 89
all 10055
imp 10056 89
imp 473 10057
imp 10058 89
imp 6233 10059
imp 10060 89
imp 10061 89
all 10062
imp 10063 89
spec 10062 5 2910
imp 1889 9595
imp 1930 9498
all 10067
imp 9605 9524
all 10069
all 10070
spec 1900 127 2910
spec 10071 17 10072
spec 10068 5 10073
spec 10066 1 10074
mp 1695 10075 2910
mp 1896 10065 10076
intro 10077
mp 10064 2910 10078
intro 10079
gen 10080
mp 1697 2910 10081
intro 10082
dne 10083
mp 10054 2910 10084
intro 10085
gen 10086
mp 1700 10053 10087
intro 10088
dne 10089
mp 1909 2910 10090
intro 10091
imp 206 1514
+ 6257 1
= 10094 17
imp 10095 89
imp 349 10096
imp 10097 89
imp 10098 89
all 10099
imp 10100 89
imp 361 10101
imp 10102 89
imp 10093 10103
imp 10104 89
spec 1907 0 2910
mp 10093 2910 6255
mp 361 4719 2910
mp 4715 10108 4744
intro 10109
dne 10110
intro 10111
mp 10102 10107 10112
intro 10113
mp 10105 10106 10114
intro 10115
mp 1909 2910 10116
intro 10117
mp 207 10092 10118
intro 10119
dne 10120
gen 10121
gen 10122
mp 1911 10039 10123
intro 10124
spec 4717 17 4718
= 328 183
imp 10127 89
all 10128
imp 10129 89
imp 201 361
imp 10130 10131
spec 4732 208 4733
spec 10132 17 10133
spec 9781 1 9782
mp 112 10135 4899
mp 356 10134 10136
mp 1694 2910 9102
intro 10138
dne 10139
mp 532 10137 10140
mp 602 10126 10141
subst 1705 17 0 2910 4772
mp 6347 10142 10143
intro 10144
dne 10145
intro 10146
mp 943 2910 10147
spec 1890 1 2910
mp 1695 10149 2910
intro 10150
intro 10151
mp 1893 10148 10152
intro 10153
intro 10154
gen 10155
gen 10156
gen 10157
gen 10158
mp 1901 10125 10159
intro 10160
+ 127 69
+ 0 70
= 10162 10163
imp 10164 89
all 10165
imp 10166 89
imp 10167 89
all 10168
imp 10169 89
spec 1788 1 2910
spec 1787 5 10171
+ 142 69
= 10173 10163
imp 10174 89
all 10175
imp 10176 89
imp 10177 89
all 10178
imp 10179 89
+ 142 70
= 10162 10181
imp 10182 89
all 10183
imp 10184 89
imp 10185 89
all 10186
imp 10187 89
+ 142 163
+ 285 370
= 10189 10190
imp 10191 89
all 10192
imp 10193 89
imp 10194 89
all 10195
imp 10196 89
+ 285 163
+ 17 370
= 10198 10199
imp 10200 89
all 10201
imp 10202 89
imp 10203 89
all 10204
imp 10205 89
= 10189 10199
imp 10207 89
all 10208
imp 10209 89
imp 10210 89
all 10211
imp 10212 89
imp 10206 10213
imp 10197 10214
+ 285 1822
= 10216 1833
imp 10217 89
all 10218
imp 10219 89
imp 10220 89
all 10221
imp 10222 89
= 10216 1824
imp 10224 89
all 10225
imp 10226 89
imp 10227 89
all 10228
imp 10229 89
imp 1831 10230
imp 10223 10231
all 10232
spec 1820 1 2910
spec 1819 5 10234
spec 10233 17 10235
spec 10215 0 10236
+ 127 70
= 10173 10238
imp 10239 89
all 10240
imp 10241 89
imp 10242 89
all 10243
imp 10244 89
= 1778 10190
imp 10246 89
all 10247
imp 10248 89
imp 10249 89
all 10250
imp 10251 89
imp 10206 10252
spec 1843 1 2910
spec 1842 17 10254
spec 10253 5 10255
= 70 285
imp 10257 89
all 10258
imp 10259 89
+ 285 6430
+ 17 1600
= 10261 10262
imp 10263 89
all 10264
imp 10265 89
imp 10266 89
all 10267
imp 10268 89
imp 10269 10206
imp 10260 10270
= 370 621
imp 10272 89
all 10273
imp 10274 89
+ 127 5741
+ 17 2188
= 10276 10277
imp 10278 89
all 10279
imp 10280 89
imp 10281 89
all 10282
imp 10283 89
imp 10284 1831
imp 10275 10285
all 10286
spec 1853 1 2910
spec 1852 127 10288
spec 10287 17 10289
spec 10271 5 10290
mp 1863 2910 2910
intro 10292
intro 10293
mp 1865 2910 10294
intro 10295
dne 10296
mp 606 2910 2910
intro 10298
intro 10299
mp 1862 10297 10300
intro 10301
dne 10302
mp 606 10291 10303
mp 1799 10304 2910
mp 10245 10256 10305
mp 10188 10237 10306
spec 1856 1 2910
spec 1855 17 10308
mp 525 2910 2910
intro 10310
intro 10311
mp 1865 2910 10312
intro 10313
dne 10314
mp 525 10309 10315
mp 10180 10307 10316
mp 10170 10172 10317
mp 397 2910 10318
mp 606 2910 10303
imp 2024 525
imp 481 10321
all 10322
imp 10323 89
imp 10260 10324
imp 10325 89
imp 10326 89
imp 8548 10327
mp 10326 2910 2910
intro 10329
intro 10330
mp 10328 2910 10331
intro 10332
dne 10333
mp 10323 2910 2910
intro 10335
intro 10336
mp 10325 10334 10337
intro 10338
dne 10339
spec 10322 1 10340
+ 285 69
= 10342 10163
imp 10343 89
all 10344
imp 10345 89
imp 10346 89
all 10347
imp 10348 89
spec 1787 127 10171
= 10342 10181
imp 10351 89
all 10352
imp 10353 89
imp 10354 89
all 10355
imp 10356 89
+ 621 163
= 10358 10190
imp 10359 89
all 10360
imp 10361 89
imp 10362 89
all 10363
imp 10364 89
= 10358 10199
imp 10366 89
all 10367
imp 10368 89
imp 10369 89
all 10370
imp 10371 89
imp 10206 10372
imp 10365 10373
+ 628 1822
= 10375 1833
imp 10376 89
all 10377
imp 10378 89
imp 10379 89
all 10380
imp 10381 89
= 10375 1824
imp 10383 89
all 10384
imp 10385 89
imp 10386 89
all 10387
imp 10388 89
imp 1831 10389
imp 10382 10390
all 10391
spec 1819 127 10234
spec 10392 17 10393
spec 10374 0 10394
+ 285 70
= 10173 10396
imp 10397 89
all 10398
imp 10399 89
imp 10400 89
all 10401
imp 10402 89
spec 10253 127 10255
= 70 621
imp 10405 89
all 10406
imp 10407 89
= 9306 10277
imp 10409 89
all 10410
imp 10411 89
imp 10412 89
all 10413
imp 10414 89
imp 10415 10206
imp 10408 10416
= 370 628
imp 10418 89
all 10419
imp 10420 89
+ 127 5779
+ 17 2851
= 10422 10423
imp 10424 89
all 10425
imp 10426 89
imp 10427 89
all 10428
imp 10429 89
imp 10430 1831
imp 10421 10431
all 10432
spec 1852 142 10288
spec 10433 17 10434
spec 10417 127 10435
mp 481 10436 2910
+ 142 1600
= 10261 10438
imp 10439 89
all 10440
imp 10441 89
imp 10442 89
all 10443
imp 10444 89
+ 621 5741
= 10446 10277
imp 10447 89
all 10448
imp 10449 89
imp 10450 89
all 10451
imp 10452 89
+ 17 5741
+ 621 2188
= 10454 10455
imp 10456 89
all 10457
imp 10458 89
imp 10459 89
all 10460
imp 10461 89
imp 10453 10462
+ 17 5779
= 10464 9327
imp 10465 89
all 10466
imp 10467 89
imp 10468 89
all 10469
imp 10470 89
imp 10430 10471
all 10472
spec 1843 142 2910
spec 10473 127 10474
spec 10463 17 10475
mp 10445 10476 2910
mp 9303 10437 10477
mp 10403 10404 10478
mp 10357 10395 10479
mp 525 10309 2910
mp 10180 10480 10481
mp 10349 10350 10482
mp 606 10341 10483
mp 481 10484 2910
intro 10485
intro 10486
gen 10487
mp 1868 10320 10488
intro 10489
mp 1871 10319 10490
intro 10491
intro 10492
intro 10493
gen 10494
gen 10495
gen 10496
gen 10497
mp 1880 10161 10498
intro 10499
+ 0 1006
= 1823 10501
imp 10502 89
all 10503
imp 10504 89
imp 10505 89
all 10506
imp 10507 89
+ 17 9444
= 10509 1779
imp 10510 89
all 10511
imp 10512 89
spec 10506 0 2910
+ 5 4916
= 10515 10163
spec 10511 1 2910
= 10509 1
+ 0 163
= 1 10519
= 10519 1
+ 0 1459
spec 3 1459 2910
= 10519 2
refl 10163
law 10525
subst 10524 70 1459 8536 10526
subst 10521 10522 1459 10523 10527
subst 10520 10163 1459 10528 10526
subst 4909 1459 10163 10529 8536
subst 1931 70 10163 10530 4925
+ 5 0
add0 5
law 10533
= 10509 25
refl 10515
law 10536
subst 10535 4916 0 4918 10537
subst 10518 10532 5 10534 10538
subst 10518 5 10163 10531 10539
mp 10516 10517 10540
intro 10541
mp 10513 10514 10542
intro 10543
mp 10508 2910 10544
intro 10545
gen 10546
mp 1059 2910 10547
intro 10548
dne 10549
intro 10550
gen 10551
gen 10552
mp 1857 10500 10553
intro 10554
+ 127 1600
= 9295 10556
imp 10557 89
all 10558
imp 10559 89
imp 10560 89
all 10561
imp 10562 89
+ 142 2188
= 9306 10564
imp 10565 89
all 10566
imp 10567 89
imp 10568 89
all 10569
imp 10570 89
+ 621 5779
+ 285 2851
= 10572 10573
imp 10574 89
all 10575
imp 10576 89
imp 10577 89
all 10578
imp 10579 89
* 628 462
+ 285 10581
= 10582 10564
imp 10583 89
all 10584
imp 10585 89
spec 10578 69 2910
* 621 69
+ 142 10588
* 621 70
+ 127 10590
= 10589 10591
spec 10584 70 2910
= 10582 1
* 8755 5
+ 142 10595
* 628 127
* 10597 17
+ 285 10598
= 10599 1
+ 285 8755
= 10601 1
= 9295 1
+ 127 8756
* 10597 5
+ 142 10605
= 10606 1
* 17 621
* 1 10608
+ 10609 127
* 628 163
+ 142 10611
= 1 10612
= 10612 1
+ 127 10609
= 143 9946
spec 15 127 2910
spec 10616 10609 10617
= 10612 143
= 10611 1
* 621 1459
* 628 7879
= 10622 1
* 1 8755
* 5 10597
= 10625 59
spec 5906 17 5907
refl 10624
law 10628
subst 10626 8755 10608 10627 10629
* 5903 17
* 862 1
* 5 2188
= 10632 10633
spec 85 621 7908
spec 10634 17 10635
* 1600 17
* 5741 127
= 10638 1171
refl 10637
law 10640
subst 10639 1600 5903 5908 10641
= 1 10638
* 5741 1
* 628 59
= 10644 10645
* 5779 1
* 794 59
= 10647 10648
all 10649
spec 86 621 2910
spec 10650 1 10651
spec 10646 17 10652
subst 10643 10637 10621 10653 10641
subst 10623 10637 10631 10642 10654
subst 10623 10631 10624 10636 10655
subst 10623 10624 10609 10630 10656
= 10611 2188
refl 10590
law 10659
subst 10658 70 1459 8536 10660
subst 10620 10621 10609 10657 10661
refl 10591
law 10663
subst 10619 10590 10609 10662 10664
subst 10614 10615 10610 10618 10665
subst 10613 10591 10610 10666 10664
= 10606 143
= 10605 1
* 10608 1
* 127 628
* 10671 5
= 10672 1
* 17 5903
* 127 862
= 10675 1
* 1459 621
spec 8905 621 8906
* 70 621
* 163 628
= 10680 5905
refl 10679
law 10682
subst 10681 70 1459 8536 10683
= 1 10680
spec 7924 621 8917
subst 10685 10679 10674 10686 10683
subst 10676 10679 10677 10684 10687
subst 10676 10677 10609 10678 10688
* 17 1600
* 127 5741
= 10691 370
refl 10690
law 10693
subst 10692 1600 5903 5908 10694
* 10671 1
* 127 2188
= 10696 10697
spec 8915 621 8916
spec 10698 1 10699
subst 10673 10690 10674 10695 10700
subst 10673 10674 10609 10689 10701
= 10605 64
refl 8756
law 10704
subst 10703 8755 10608 10627 10705
subst 10669 10670 10609 10702 10706
refl 10604
law 10708
subst 10668 8756 10609 10707 10709
subst 10607 10615 10610 10618 10710
subst 10607 10610 10591 10667 10711
+ 142 64
= 9295 10713
= 1 10597
refl 8755
law 10716
subst 10715 8755 285 2910 10717
refl 1792
law 10719
subst 10714 285 8755 10718 10720
subst 10603 10604 10591 10712 10721
subst 10602 1792 10591 10722 2910
+ 285 1459
= 10599 10724
refl 10596
law 10726
subst 10725 8755 285 2910 10727
subst 10600 1791 10591 10723 10728
* 5 10608
+ 10730 142
= 1 10599
+ 142 10730
= 1424 9949
spec 15 142 2910
spec 10734 10730 10735
= 10599 1424
= 10598 1
* 10608 5
* 10671 17
= 10740 1
* 17 1070
* 17 628
* 127 10743
= 10744 1
* 7904 621
= 8896 8922
spec 7925 17 7926
spec 10747 621 10748
* 69 621
* 462 628
= 10751 5905
refl 10750
law 10753
subst 10752 69 7904 8418 10754
= 1 10751
= 1316 8885
spec 8915 5 8916
spec 10757 621 10758
subst 10756 10750 10742 10759 10754
subst 10745 10750 10746 10755 10760
subst 10745 10746 10730 10749 10761
* 17 6430
* 628 17
* 127 10764
= 10765 370
spec 5906 5 5907
refl 10763
law 10768
subst 10766 6430 1070 10767 10769
spec 10698 5 10699
subst 10741 10763 10742 10770 10771
subst 10741 10742 10730 10762 10772
= 10598 1459
refl 10595
law 10775
subst 10774 8755 10608 10627 10776
subst 10738 10739 10730 10773 10777
subst 10737 10595 10730 10778 10727
subst 10600 10733 10731 10736 10779
subst 10732 10596 10731 10780 10727
= 10582 1424
= 10581 1
* 621 7904
* 628 2044
= 10785 1
* 5 8755
* 17 10597
= 10788 70
refl 10787
law 10790
subst 10789 8755 10608 10627 10791
* 1070 17
* 10743 1
* 17 2188
= 10794 10795
spec 7925 621 7926
spec 10796 17 10797
* 6430 17
* 10764 127
= 10800 1171
refl 10799
law 10802
subst 10801 6430 1070 10767 10803
= 1 10800
* 10764 1
* 628 70
= 10806 10807
spec 10650 5 10651
spec 10808 17 10809
subst 10805 10799 10784 10810 10803
subst 10786 10799 10793 10804 10811
subst 10786 10793 10787 10798 10812
subst 10786 10787 10730 10792 10813
= 10581 2188
refl 10588
law 10816
subst 10815 69 7904 8418 10817
subst 10783 10784 10730 10814 10818
refl 10589
law 10820
subst 10782 10588 10730 10819 10821
subst 10594 10733 10731 10736 10822
subst 10594 10731 10596 10781 10823
subst 10594 10596 10591 10729 10824
mp 10592 10593 10825
intro 10826
mp 10586 10587 10827
intro 10828
mp 10580 2910 10829
intro 10830
gen 10831
mp 1795 2910 10832
intro 10833
dne 10834
mp 10571 2910 10835
intro 10836
gen 10837
mp 1798 2910 10838
intro 10839
dne 10840
mp 10563 2910 10841
intro 10842
gen 10843
mp 1847 2910 10844
intro 10845
dne 10846
intro 10847
intro 10848
gen 10849
gen 10850
gen 10851
gen 10852
mp 1854 10555 10853
intro 10854
spec 9301 1 2910
= 1824 1823
spec 9289 5 2910
+ 142 8748
= 1 10859
refl 1823
law 10861
subst 10860 1823 1824 2910 10862
mp 10857 10858 10863
intro 10864
mp 9291 10856 10865
intro 10866
mp 9303 2910 10867
intro 10868
gen 10869
mp 1827 2910 10870
intro 10871
dne 10872
mp 9294 2910 10873
intro 10874
gen 10875
mp 1830 2910 10876
intro 10877
dne 10878
intro 10879
gen 10880
gen 10881
gen 10882
mp 1844 10855 10883
intro 10884
= 10261 10556
imp 10886 89
all 10887
imp 10888 89
imp 10889 89
all 10890
imp 10891 89
= 10446 10564
imp 10893 89
all 10894
imp 10895 89
imp 10896 89
all 10897
imp 10898 89
+ 628 5779
= 10900 10573
imp 10901 89
all 10902
imp 10903 89
imp 10904 89
all 10905
imp 10906 89
+ 794 5808
+ 621 2553
= 10908 10909
imp 10910 89
all 10911
imp 10912 89
imp 10913 89
all 10914
imp 10915 89
* 794 148
+ 628 10917
= 10918 10573
imp 10919 89
all 10920
imp 10921 89
spec 10914 150 2910
* 628 150
+ 621 10924
* 628 25
+ 142 10926
= 10925 10927
spec 10920 25 2910
= 10918 1
+ 621 10597
+ 10931 5741
* 794 142
+ 628 10933
+ 10934 5860
= 10935 1
+ 285 10764
+ 10937 5741
+ 621 6463
+ 10939 5860
= 10940 1
+ 9306 10764
+ 621 5860
+ 10943 6463
= 10944 1
+ 10564 10764
+ 285 5779
+ 10947 6463
= 10948 1
+ 10743 142
+ 5905 10950
* 794 150
+ 285 10952
= 1 10953
= 10953 1
+ 5905 10743
+ 142 10956
* 127 794
+ 1141 10958
+ 285 10959
= 10960 1
+ 142 10743
+ 5905 10962
+ 285 10958
+ 1141 10964
+ 1141 1
= 10965 10966
spec 10734 10743 10735
refl 10963
law 10969
subst 10967 10962 10950 10968 10970
+ 285 10966
+ 1141 1424
= 10972 10973
+ 621 8
+ 5 1549
= 10975 10976
all 10977
spec 34 142 2910
spec 10978 5905 10979
spec 10974 10743 10980
subst 10961 10963 10951 10971 10981
= 10953 1424
= 10952 1
* 628 42
+ 5 127
* 794 10986
= 10987 1
+ 2188 10764
+ 5779 6463
= 10990 1
+ 5905 10764
+ 1141 6463
= 10993 10966
* 1 794
= 2851 10995
spec 66 628 2910
spec 10996 17 10997
refl 10992
law 10999
subst 10994 10764 10743 10998 11000
+ 1 6463
= 10990 11002
spec 10996 1 10997
refl 10989
law 11005
subst 11003 2188 5905 11004 11006
subst 10991 10992 10956 11001 11007
* 794 8
+ 5779 2851
= 11009 11010
* 827 8
+ 5808 2553
= 11012 11013
all 11014
spec 74 628 2910
spec 11015 1 11016
spec 11011 17 11017
subst 10988 10989 10956 11008 11018
= 10952 2851
+ 1 127
= 128 11021
spec 15 17 2910
spec 11022 1 11023
refl 10926
law 11025
subst 11020 25 42 11024 11026
subst 10984 10985 10956 11019 11027
refl 10927
law 11029
subst 10983 10926 10956 11028 11030
subst 10955 10957 10951 10982 11031
subst 10954 10927 10951 11032 11030
+ 5905 142
+ 11034 10743
+ 1141 285
+ 11036 10958
= 11037 1
+ 11036 1
= 11039 10973
* 17 827
+ 11041 5
+ 11042 1
+ 11041 8
= 11043 11044
all 11045
spec 23 5905 2910
spec 11046 142 11047
spec 11040 10743 11048
subst 11038 10963 10951 10971 11049
+ 11034 10764
+ 11036 6463
= 11052 11039
refl 11051
law 11054
subst 11053 10764 10743 10998 11055
= 10948 11002
= 10947 1
+ 142 5905
spec 10734 5905 10735
= 10947 1424
refl 10564
law 11062
subst 11061 2188 5905 11004 11063
subst 11058 11059 11034 11060 11064
refl 10946
law 11066
subst 11057 10564 11034 11065 11067
subst 10949 11051 11035 11056 11068
subst 10949 11035 10951 11050 11069
subst 10949 10951 10927 11033 11070
= 10944 11002
refl 10942
law 11073
subst 11072 9306 10564 2910 11074
subst 10945 10946 10927 11071 11075
+ 10743 285
+ 862 11077
= 1 10944
+ 862 285
+ 11080 10743
* 17 794
+ 11082 621
+ 11083 10958
= 11084 1
+ 285 10743
+ 862 11086
+ 621 10958
+ 11082 11088
+ 11082 1
= 11089 11090
+ 1 621
= 1549 11092
spec 15 285 2910
spec 11093 10743 11094
refl 11087
law 11096
subst 11091 11086 11077 11095 11097
+ 11083 1
+ 11082 1549
= 11099 11100
* 127 827
+ 11102 5
+ 11103 1
+ 11102 8
= 11104 11105
all 11106
spec 23 862 2910
spec 11107 285 11108
spec 11101 10743 11109
subst 11085 11087 11078 11098 11110
+ 11080 10764
+ 11083 6463
= 11113 11099
refl 11112
law 11115
subst 11114 10764 10743 10998 11116
= 10943 1
+ 285 862
spec 11093 862 11094
= 10943 1549
spec 10996 5 10997
refl 9306
law 11123
subst 11121 5741 862 11122 11124
subst 11118 11119 11080 11120 11125
subst 11072 9306 11080 11126 11074
subst 10945 11112 11081 11117 11127
subst 10945 11081 11078 11111 11128
subst 11079 10942 11078 11129 11074
+ 11077 862
+ 10958 621
+ 11132 11082
= 11133 1
+ 10743 11080
+ 10958 11090
+ 10958 1
+ 11082 11137
= 11136 11138
* 142 827
+ 11140 8
+ 11140 1
+ 5 11142
= 11141 11143
all 11144
spec 34 10743 2910
spec 11145 862 11146
spec 11139 285 11147
+ 10743 11119
+ 621 11082
+ 10958 11150
= 11151 11137
refl 11149
law 11153
subst 11152 11119 11080 11120 11154
+ 11132 1
+ 10958 1549
= 11156 11157
+ 11140 5
+ 11159 1
= 11160 11141
all 11161
spec 23 10743 2910
spec 11162 285 11163
spec 11158 862 11164
subst 11134 11149 11135 11155 11165
subst 11134 11135 11078 11148 11166
+ 11077 5741
+ 11132 5860
= 11169 11156
refl 11168
law 11171
subst 11170 5741 862 11122 11172
+ 1 5860
= 10940 11174
= 10939 1
= 10939 1549
refl 10937
law 11178
subst 11177 10764 10743 10998 11179
subst 11176 11086 11077 11095 11180
refl 10938
law 11182
subst 11175 10937 11077 11181 11183
subst 10941 11168 11131 11173 11184
subst 10941 11131 11078 11167 11185
subst 10941 11078 10942 11130 11186
subst 10941 10942 10927 11076 11187
= 10935 11174
refl 10932
law 11190
subst 11189 10931 10937 2910 11191
subst 10936 10938 10927 11188 11192
+ 10671 621
+ 862 11194
= 1 10935
+ 11194 862
* 142 794
+ 11198 628
+ 11199 11082
= 11200 1
+ 862 621
+ 10671 11202
+ 11198 11090
+ 11198 1
+ 11082 11205
= 11204 11206
* 285 827
+ 11208 8
+ 11208 1
+ 5 11210
= 11209 11211
all 11212
spec 34 10671 2910
spec 11213 862 11214
spec 11207 621 11215
+ 621 862
+ 10671 11217
+ 628 11082
+ 11198 11219
= 11220 11205
+ 1 628
= 2143 11222
spec 15 621 2910
spec 11223 862 11224
refl 11218
law 11226
subst 11221 11217 11202 11225 11227
+ 11199 1
+ 11198 2143
= 11229 11230
+ 11208 5
+ 11232 1
= 11233 11209
all 11234
spec 23 10671 2910
spec 11235 621 11236
spec 11231 862 11237
subst 11201 11218 11203 11228 11238
subst 11201 11203 11195 11216 11239
+ 11194 5741
+ 11199 5860
= 11242 11229
refl 11241
law 11244
subst 11243 5741 862 11122 11245
= 10934 1
+ 621 10671
spec 11223 10671 11224
= 10934 2143
spec 10996 127 10997
refl 10931
law 11252
subst 11250 10597 10671 11251 11253
subst 11247 11248 11194 11249 11254
subst 11189 10931 11194 11255 11191
subst 10936 11241 11197 11246 11256
subst 10936 11197 11195 11240 11257
subst 11196 10932 11195 11258 11191
+ 862 10671
+ 621 11260
+ 11082 11198
+ 628 11262
= 11263 1
+ 862 11248
+ 628 11198
+ 11082 11266
= 11267 11090
refl 11265
law 11269
subst 11268 11248 11194 11249 11270
+ 628 11090
+ 11082 2143
= 11272 11273
+ 794 8
+ 5 2804
= 11275 11276
all 11277
spec 34 621 2910
spec 11278 862 11279
spec 11274 10671 11280
subst 11264 11265 11195 11271 11281
= 10918 2143
= 10917 1
* 628 10986
* 794 5090
= 11286 1
+ 5741 10597
+ 5860 10933
= 11289 1
+ 862 10597
+ 11082 10933
= 11292 11090
refl 11291
law 11294
subst 11293 10597 10671 11251 11295
+ 1 10933
= 11289 11297
refl 11288
law 11299
subst 11298 5741 862 11122 11300
subst 11290 11291 11260 11296 11301
* 794 25
+ 5860 2851
= 11303 11304
spec 11015 5 11016
spec 11305 127 11306
subst 11287 11288 11260 11302 11307
= 10917 2851
spec 10616 5 10617
refl 10924
law 11311
subst 11309 150 10986 11310 11312
subst 11284 11285 11260 11308 11313
refl 10925
law 11315
subst 11283 10924 11260 11314 11316
subst 10930 11261 11195 11282 11317
subst 10930 11195 10932 11259 11318
subst 10930 10932 10927 11193 11319
mp 10928 10929 11320
intro 11321
mp 10922 10923 11322
intro 11323
mp 10916 2910 11324
intro 11325
gen 11326
mp 10567 2910 11327
intro 11328
dne 11329
mp 10907 2910 11330
intro 11331
gen 11332
mp 10570 2910 11333
intro 11334
dne 11335
mp 10899 2910 11336
intro 11337
gen 11338
mp 1795 2910 11339
intro 11340
dne 11341
mp 10892 2910 11342
intro 11343
gen 11344
mp 1798 2910 11345
intro 11346
dne 11347
intro 11348
intro 11349
gen 11350
gen 11351
gen 11352
gen 11353
mp 1821 10885 11354
intro 11355
+ 127 161
= 1006 11357
imp 11358 89
all 11359
imp 11360 89
= 1006 161
imp 11362 89
all 11363
imp 11364 89
= 1363 5124
imp 11366 89
all 11367
imp 11368 89
= 1363 142
imp 11370 89
all 11371
imp 11372 89
imp 11369 11373
imp 1367 11374
= 1600 18
imp 11376 89
all 11377
imp 11378 89
= 1600 17
imp 11380 89
all 11381
imp 11382 89
imp 11379 11383
imp 1643 11384
all 11385
spec 1776 127 2910
spec 11386 17 11387
spec 11375 163 11388
= 163 163
spec 11363 5 2910
refl 163
law 11392
mp 11390 11391 11393
intro 11394
mp 11365 11389 11395
= 370 1778
spec 11359 1 2910
= 1822 1
= 1 11357
refl 1778
law 11401
subst 11400 1778 1779 2910 11402
+ 0 1822
= 1 11404
= 11404 1
+ 0 1171
spec 3 1171 2910
= 11404 2
refl 1779
law 11410
subst 11409 370 1171 7956 11411
subst 11406 11407 1171 11408 11412
subst 11405 1779 1171 11413 11411
subst 11399 1171 1779 11414 7956
subst 11399 1779 1778 11403 11415
mp 11397 11398 11416
intro 11417
mp 11361 11396 11418
mp 1848 2910 11419
intro 11420
gen 11421
mp 1782 2910 11422
intro 11423
dne 11424
mp 374 2910 11425
intro 11426
gen 11427
mp 1785 2910 11428
intro 11429
dne 11430
intro 11431
gen 11432
gen 11433
mp 1789 11356 11434
intro 11435
+ 5 17
= 370 11437
imp 11438 89
all 11439
imp 11440 89
= 1006 17
imp 11442 89
all 11443
imp 11444 89
= 1006 18
imp 11446 89
all 11447
imp 11448 89
imp 11449 1010
imp 11445 11450
= 1363 18
imp 11452 89
all 11453
imp 11454 89
imp 11455 1367
imp 1471 11456
all 11457
spec 1771 17 2910
spec 11458 1 11459
spec 11451 5 11460
mp 1064 11461 2910
spec 9558 1 9559
subst 1010 8 13 11463 2910
mp 11441 11462 11464
intro 11465
intro 11466
gen 11467
gen 11468
gen 11469
mp 1777 11436 11470
intro 11471
= 1006 1031
imp 11473 89
all 11474
= 1363 127
imp 11476 89
all 11477
imp 11478 89
+ 6670 1
= 11480 142
imp 11481 89
all 11482
imp 11483 89
spec 102 142 2910
subst 1643 0 17 10143 11485
intro 11486
= 128 0
imp 11488 89
all 11489
imp 11490 89
spec 1679 17 2910
+ 127 142
+ 11493 1
+ 0 142
= 11494 11495
imp 11496 89
all 11497
imp 11498 89
+ 5124 1
+ 0 5
= 11500 11501
imp 11502 89
all 11503
imp 11504 89
= 143 0
imp 11506 89
all 11507
imp 11508 89
imp 11505 11509
+ 584 1
= 11511 18
imp 11512 89
all 11513
imp 11514 89
imp 11515 3333
all 11516
spec 181 17 2910
spec 11517 0 11518
spec 11510 127 11519
= 11480 11495
imp 11521 89
all 11522
imp 11523 89
= 11494 6670
imp 11525 89
all 11526
imp 11527 89
+ 142 285
+ 11529 1
= 11530 6787
imp 11531 89
all 11532
imp 11533 89
+ 6787 1
= 11535 5
imp 11536 89
all 11537
imp 11538 89
= 11530 5
imp 11540 89
all 11541
imp 11542 89
imp 11539 11543
imp 11534 11544
+ 0 127
+ 285 621
+ 11547 1
= 11548 17
imp 11549 89
all 11550
imp 11551 89
= 11548 5
imp 11553 89
all 11554
imp 11555 89
imp 123 11556
imp 11552 11557
all 11558
+ 17 127
spec 140 11560 2910
spec 11559 1031 11561
spec 11545 11546 11562
= 11560 1031
= 11493 1
imp 11565 11543
spec 125 11560 2910
spec 11566 1031 11567
spec 10616 17 10617
refl 1031
law 11570
subst 6671 1031 11560 11569 11571
mp 11564 11568 11572
mp 11528 11563 11573
= 143 11495
imp 11575 89
all 11576
imp 11577 89
= 11535 285
imp 11579 89
all 11580
imp 11581 89
imp 4881 11539
imp 11582 11583
+ 621 285
+ 11585 1
= 11586 17
imp 11587 89
all 11588
imp 11589 89
= 11586 5
imp 11591 89
all 11592
imp 11593 89
imp 123 11594
imp 11590 11595
all 11596
spec 140 1031 2910
spec 11597 127 11598
spec 11584 11546 11599
mp 11484 11600 2910
= 127 11546
imp 3135 4881
spec 125 127 2910
spec 11603 11546 11604
= 1 11495
spec 3 127 2910
refl 11546
law 11608
subst 11606 11546 127 11607 11609
mp 11602 11605 11610
mp 11578 11601 11611
mp 11524 11574 11612
mp 11499 11520 11613
mp 11491 11492 11614
mp 942 11487 11615
intro 11616
= 9680 142
imp 11618 89
all 11619
imp 11620 89
= 11480 1790
imp 11622 89
all 11623
imp 11624 89
= 11535 8755
imp 11626 89
all 11627
imp 11628 89
+ 8755 1
= 11630 5
imp 11631 89
all 11632
imp 11633 89
imp 11634 11539
imp 11629 11635
spec 11597 1006 11598
spec 11636 127 11637
= 1031 1006
= 6670 1
imp 11640 11539
spec 125 1031 2910
spec 11641 1006 11642
= 1 1790
refl 1006
law 11645
subst 11644 1006 1031 2910 11646
mp 11639 11643 11647
mp 11625 11638 11648
= 9487 142
imp 11650 89
all 11651
imp 11652 89
= 9680 8748
imp 11654 89
all 11655
imp 11656 89
= 11630 7723
imp 11658 89
all 11659
imp 11660 89
+ 7723 1
= 11662 5
imp 11663 89
all 11664
imp 11665 89
imp 11666 11634
imp 11661 11667
+ 10597 1
= 11669 17
imp 11670 89
all 11671
imp 11672 89
= 11669 5
imp 11674 89
all 11675
imp 11676 89
imp 123 11677
imp 11673 11678
all 11679
spec 140 1006 2910
spec 11680 1822 11681
spec 11668 127 11682
= 1424 285
imp 11684 89
all 11685
imp 11686 89
= 1549 621
imp 11688 89
all 11689
imp 11690 89
= 11630 6430
imp 11692 89
all 11693
imp 11694 89
imp 123 11695
imp 11691 11696
= 2143 628
imp 11698 89
all 11699
imp 11700 89
+ 10764 1
= 11702 5741
imp 11703 89
all 11704
imp 11705 89
imp 123 11706
imp 11701 11707
all 11708
= 2804 127
imp 11710 89
all 11711
imp 11712 89
= 5861 163
imp 11714 89
all 11715
imp 11716 89
imp 123 11717
imp 11713 11718
all 11719
all 11720
spec 172 142 2910
spec 11721 142 11722
spec 11709 1 11723
spec 11697 5 11724
spec 107 142 2910
mp 11687 11725 11726
imp 401 393
spec 221 5 2910
spec 11728 1 11729
mp 215 11730 2910
mp 219 11727 11731
mp 11657 11683 11732
= 1822 127
= 8748 1
imp 11735 11666
spec 125 1822 2910
spec 11736 127 11737
mp 11734 11738 2910
mp 11653 11733 11739
mp 11621 11649 11740
mp 11484 11617 11741
mp 11479 2910 11742
intro 11743
= 1600 142
imp 11745 89
all 11746
imp 11747 89
spec 11746 1 2910
= 9287 6670
+ 1 6430
= 11751 9946
= 6430 142
imp 11752 11753
+ 1 10764
= 11755 13
= 10764 5
imp 11756 11757
all 11758
spec 46 1363 2910
spec 11759 127 11760
spec 11754 142 11761
= 10261 1
+ 8748 1363
+ 7723 6430
= 11765 1
* 285 25
* 621 150
= 11768 1
= 11768 1600
refl 11767
law 11771
subst 11770 25 5 2910 11772
subst 11769 1790 6670 2910 11773
= 1 11768
* 621 128
+ 7723 1600
= 11776 11777
* 628 8
+ 5741 2188
= 11779 11780
all 11781
spec 74 285 2910
spec 11782 17 11783
spec 11778 1 11784
subst 11775 11767 11764 11785 11772
subst 11766 11767 6670 11774 11786
= 10261 11751
= 1 7723
refl 8748
law 11790
subst 11789 8748 142 2910 11791
refl 9287
law 11793
subst 11788 142 8748 11792 11794
subst 11763 11764 6670 11787 11795
mp 11750 11762 11796
mp 11476 11749 11797
intro 11798
mp 11748 2910 11799
intro 11800
gen 11801
mp 122 2910 11802
intro 11803
dne 11804
mp 11479 2910 11805
intro 11806
mp 215 11744 11807
intro 11808
dne 11809
mp 11479 2910 11810
intro 11811
gen 11812
mp 11475 2910 11813
intro 11814
dne 11815
mp 11445 2910 11816
intro 11817
gen 11818
mp 373 2910 11819
intro 11820
dne 11821
intro 11822
intro 11823
gen 11824
gen 11825
gen 11826
mp 1772 11472 11827
intro 11828
mp 1747 2910 2910
intro 11830
intro 11831
mp 1749 2910 11832
intro 11833
dne 11834
mp 397 2910 2910
intro 11836
intro 11837
mp 1746 11835 11838
intro 11839
dne 11840
mp 397 2910 11841
mp 1749 2910 10312
intro 11843
dne 11844
mp 525 2910 11845
imp 606 525
imp 481 11847
all 11848
imp 11849 89
imp 8430 11850
imp 11851 89
imp 11852 89
imp 8548 11853
mp 11852 2910 2910
intro 11855
intro 11856
mp 11854 2910 11857
intro 11858
dne 11859
mp 11849 2910 2910
intro 11861
intro 11862
mp 11851 11860 11863
intro 11864
dne 11865
spec 11848 1 11866
mp 606 11867 2910
mp 525 11868 2910
intro 11869
intro 11870
gen 11871
mp 1753 11846 11872
intro 11873
mp 1756 11842 11874
intro 11875
intro 11876
gen 11877
gen 11878
gen 11879
mp 1763 11829 11880
intro 11881
imp 1718 89
all 11883
imp 11884 89
imp 9484 89
all 11886
imp 11887 89
spec 11886 1 2910
imp 1889 9484
imp 1930 9510
all 11891
imp 9605 9537
all 11893
all 11894
spec 1722 127 2910
spec 11895 17 11896
spec 11892 5 11897
spec 11890 1 11898
mp 1695 11899 2910
mp 1718 11889 11900
intro 11901
mp 11888 2910 11902
intro 11903
gen 11904
mp 1697 2910 11905
intro 11906
dne 11907
mp 11885 2910 11908
intro 11909
gen 11910
mp 1700 10053 11911
intro 11912
dne 11913
mp 1739 2910 11914
intro 11915
= 5 5
imp 206 11917
+ 59 17
= 11919 17
imp 11920 89
all 11921
imp 11922 89
imp 11923 89
imp 201 11924
imp 11925 89
imp 361 11926
imp 11927 89
imp 11918 11928
imp 11929 89
spec 1737 5 2910
intro 4823
mp 11918 2910 11932
mp 11927 11933 10112
intro 11934
mp 11930 11931 11935
intro 11936
mp 1739 2910 11937
intro 11938
mp 207 11916 11939
intro 11940
dne 11941
gen 11942
gen 11943
mp 1741 11882 11944
intro 11945
mp 1706 2910 10147
mp 532 2910 10140
spec 1709 5 2910
mp 1694 2910 9620
intro 11950
dne 11951
mp 1692 11949 11952
intro 11953
mp 1711 11948 11954
intro 11955
intro 11956
mp 1715 11947 11957
intro 11958
intro 11959
gen 11960
gen 11961
gen 11962
gen 11963
mp 1723 11946 11964
intro 11965
spec 451 1 2910
mp 361 11967 2910
imp 2425 89
all 11969
imp 11970 89
imp 9418 89
all 11972
imp 11973 89
subst 1668 5 208 2910 4823
= 7 183
imp 11976 89
all 11977
imp 11978 89
+ 9852 5
= 11980 142
imp 11981 89
all 11982
imp 11983 89
imp 11984 89
imp 11979 11985
imp 11986 89
imp 11987 89
all 11988
spec 429 1 2910
spec 428 17 11990
+ 9863 1
= 11992 285
imp 11993 89
imp 9070 11994
imp 11995 89
imp 11996 89
all 11997
imp 11998 89
imp 11999 89
all 12000
imp 12001 89
= 7 667
imp 12003 89
all 12004
imp 12005 89
+ 672 1
= 12007 621
imp 12008 89
imp 12006 12009
imp 12010 89
imp 12011 89
all 12012
imp 12013 89
imp 12014 89
all 12015
imp 12016 89
spec 12015 1 2910
imp 690 11982
imp 12019 89
spec 11997 5 2910
mp 690 2910 2910
mp 11981 12022 2910
intro 12023
mp 12020 12021 12024
intro 12025
mp 11999 12018 12026
intro 12027
mp 12017 2910 12028
intro 12029
gen 12030
mp 11983 2910 12031
intro 12032
dne 12033
intro 12034
mp 11984 2910 2910
intro 12036
intro 12037
mp 11986 2910 12038
intro 12039
dne 12040
mp 11984 12035 12041
intro 12042
mp 11979 2910 2910
intro 12044
intro 12045
mp 11986 2910 12046
intro 12047
dne 12048
mp 11979 12043 12049
intro 12050
mp 11987 12051 2910
mp 12002 2910 12052
intro 12053
gen 12054
mp 11989 11991 12055
intro 12056
dne 12057
subst 11974 208 5 11975 12058
mp 11971 2910 12059
intro 12060
gen 12061
mp 211 11968 12062
intro 12063
dne 12064
intro 12065
gen 12066
gen 12067
mp 1704 11966 12068
intro 12069
mp 102 2910 8860
spec 92 1 2910
mp 92 2910 12072
intro 2910
intro 12074
gen 12075
mp 1683 12073 12076
intro 12077
mp 1686 12071 12078
intro 12079
gen 12080
mp 1690 12070 12081
intro 12082
spec 229 1 2910
spec 228 0 12084
mp 1678 12085 2910
mp 112 12086 4899
intro 12087
gen 12088
mp 1680 12083 12089
intro 12090
imp 2220 2182
imp 12092 89
imp 12093 89
all 12094
imp 12095 89
imp 12096 2196
imp 12097 89
imp 12098 89
imp 2345 12099
imp 12100 89
imp 12101 89
imp 2205 12102
imp 12103 89
imp 2147 1555
imp 2495 2166
all 12106
all 12107
imp 12108 2532
imp 12109 89
imp 12110 89
imp 265 12111
imp 12112 89
imp 12113 89
all 12114
imp 12115 89
imp 12116 89
all 12117
imp 12118 89
imp 12119 2347
imp 12120 89
imp 12121 89
all 12122
imp 12123 89
imp 12124 2355
imp 12125 89
imp 12126 89
imp 2465 12127
imp 12128 89
imp 12129 89
imp 12105 12130
imp 12131 89
= 17 142
imp 12132 12133
imp 12104 12134
imp 2934 8106
imp 12136 89
imp 12137 89
all 12138
imp 12139 89
= 2851 127
imp 12141 89
all 12142
imp 12143 89
imp 12144 89
imp 2636 12145
imp 2850 12146
imp 12147 89
imp 12140 12148
imp 12149 89
imp 12150 89
imp 2920 12151
imp 12152 89
imp 12153 89
imp 2919 12154
imp 12155 89
imp 2613 940
imp 2841 2630
imp 12158 89
imp 12159 89
all 12160
imp 12161 89
imp 12162 2942
imp 12163 89
imp 12164 89
imp 12157 12165
imp 12166 89
imp 12167 89
imp 2809 12168
imp 12169 89
imp 12170 1656
imp 12156 12171
all 12172
imp 2887 2591
imp 12174 89
imp 12175 89
all 12176
imp 12177 89
imp 12178 2600
imp 12179 89
imp 12180 89
imp 2810 12181
imp 12182 89
imp 12183 89
imp 2873 12184
imp 12185 89
imp 12186 5084
imp 6905 12187
all 12188
all 12189
imp 3102 1430
= 1171 827
imp 12192 89
imp 5180 12193
imp 12194 89
imp 12195 89
all 12196
imp 12197 89
= 3231 127
imp 12199 89
all 12200
imp 12201 89
imp 12202 89
imp 3111 12203
imp 3230 12204
imp 12205 89
imp 12198 12206
imp 12207 89
imp 12208 89
imp 12191 12209
imp 12210 89
imp 12211 89
imp 5166 12212
imp 12213 89
imp 6024 3105
imp 12215 89
imp 12216 89
all 12217
imp 12218 89
imp 12219 3274
imp 12220 89
imp 12221 89
imp 4230 12222
imp 12223 89
imp 12224 89
imp 6010 12225
imp 12226 89
imp 12227 1656
imp 12214 12228
all 12229
all 12230
all 12231
imp 3470 1589
imp 12233 89
imp 12234 89
all 12235
imp 12236 89
= 3435 127
imp 12238 89
all 12239
imp 12240 89
imp 12241 89
imp 1599 12242
imp 3434 12243
imp 12244 89
imp 12237 12245
imp 12246 89
imp 12247 89
imp 1556 12248
imp 12249 89
imp 12250 89
imp 3455 12251
imp 12252 89
imp 5324 1634
imp 12254 89
imp 12255 89
all 12256
imp 12257 89
imp 1599 3440
imp 3434 12259
imp 12260 89
imp 12258 12261
imp 12262 89
imp 12263 89
imp 1618 12264
imp 12265 89
imp 12266 89
imp 5310 12267
imp 12268 89
imp 12269 1656
imp 12253 12270
all 12271
all 12272
all 12273
all 12274
spec 1663 285 2910
spec 12275 142 12276
spec 12232 5 12277
spec 12190 1 12278
spec 12173 127 12279
spec 12135 17 12280
mp 1655 12281 2910
mp 1616 12282 2910
mp 9457 2910 12283
intro 12284
gen 12285
mp 1666 2910 12286
intro 12287
dne 12288
intro 12289
gen 12290
intro 12291
gen 12292
gen 12293
gen 12294
gen 12295
mp 1675 12091 12296
intro 12297
imp 1553 89
= 8 285
imp 12300 89
all 12301
imp 12302 89
imp 12303 3135
imp 4881 12304
spec 229 127 2910
spec 12305 5 12306
imp 1587 2024
all 12308
imp 12309 1409
imp 1409 12309
imp 12311 89
imp 12310 12312
imp 1632 1633
all 12314
imp 2220 2346
all 12316
imp 12119 3895
all 12318
imp 12319 9820
imp 9820 12319
imp 12321 89
imp 12320 12322
imp 12323 89
imp 2230 12324
imp 12317 12325
imp 2142 12326
imp 2129 12327
imp 2841 2629
all 12329
imp 3037 2827
all 12331
all 12332
imp 12333 3057
imp 12334 89
imp 12335 89
imp 265 12336
imp 12337 89
imp 12338 89
all 12339
imp 12340 89
imp 12341 89
all 12342
imp 12343 89
imp 12344 2133
all 12345
= 1549 17
imp 12347 89
all 12348
imp 12349 89
imp 12346 12350
imp 12350 12346
imp 12352 89
imp 12351 12353
imp 12354 89
imp 2856 12355
imp 12330 12356
imp 2636 12357
imp 2850 12358
all 12359
imp 2887 994
all 12361
imp 3173 2512
all 12363
all 12364
imp 12365 3210
imp 12366 89
imp 12367 89
imp 265 12368
imp 12369 89
imp 12370 89
all 12371
imp 12372 89
imp 12373 89
all 12374
imp 12375 89
imp 12376 606
all 12377
= 2143 17
imp 12379 89
all 12380
imp 12381 89
imp 12378 12382
imp 12382 12378
imp 12384 89
imp 12383 12385
imp 12386 89
imp 2558 12387
imp 12362 12388
imp 1005 12389
imp 2552 12390
all 12391
all 12392
imp 6024 994
all 12394
imp 5180 606
all 12396
imp 12397 1409
imp 1409 12397
imp 12399 89
imp 12398 12400
imp 12401 89
imp 3236 12402
imp 12395 12403
imp 1005 12404
imp 3230 12405
all 12406
all 12407
all 12408
spec 1422 285 2910
spec 12409 127 12410
spec 12393 142 12411
spec 12360 5 12412
spec 12328 1 12413
= 2143 5
imp 12415 89
all 12416
imp 12417 89
imp 12418 89
imp 12419 2473
spec 351 285 2910
spec 12420 51 12421
mp 12299 12422 2910
mp 1598 12414 12423
mp 1599 12424 2910
imp 2363 12317
imp 12170 12330
all 12427
imp 2903 12362
all 12429
all 12430
spec 1495 285 2910
spec 12431 142 12432
spec 12428 5 12433
spec 12426 1 12434
mp 1655 12435 2910
mp 12315 12425 12436
imp 2363 2354
imp 12170 2941
all 12439
imp 2903 2894
all 12441
all 12442
spec 1500 285 2910
spec 12443 142 12444
spec 12440 5 12445
spec 12438 1 12446
mp 1655 12447 2910
mp 1598 12448 12423
mp 1599 12449 2910
mp 1644 12437 12450
mp 12310 2910 2910
intro 12452
intro 12453
mp 12313 12451 12454
intro 12455
dne 12456
imp 12132 12319
imp 2841 2133
all 12459
imp 12170 12460
all 12461
imp 2887 606
all 12463
imp 2903 12464
all 12465
all 12466
spec 1507 285 2910
spec 12467 142 12468
spec 12462 127 12469
spec 12458 17 12470
mp 1616 12471 2910
mp 12309 12457 12472
mp 1409 12307 12473
imp 1632 2024
all 12475
imp 12476 3129
imp 3129 12476
imp 12478 89
imp 12477 12479
imp 1587 1588
all 12481
imp 12119 2346
all 12483
imp 2220 3895
all 12485
imp 12486 9816
imp 9816 12486
imp 12488 89
imp 12487 12489
imp 12490 89
imp 2230 12491
imp 12484 12492
imp 2142 12493
imp 2129 12494
imp 2934 2133
all 12496
imp 12497 1409
imp 1409 12497
imp 12499 89
imp 12498 12500
imp 12501 89
imp 2856 12502
imp 12330 12503
imp 2636 12504
imp 2850 12505
all 12506
imp 2543 606
all 12508
imp 12509 3333
imp 3333 12509
imp 12511 89
imp 12510 12512
imp 12513 89
imp 2558 12514
imp 12362 12515
imp 1005 12516
imp 2552 12517
all 12518
all 12519
spec 12409 5 12410
spec 12520 142 12521
spec 12507 127 12522
spec 12495 17 12523
mp 1598 12524 12423
mp 1599 12525 2910
imp 12132 12484
spec 12428 127 12433
spec 12527 17 12528
mp 1616 12529 2910
mp 12482 12526 12530
imp 12132 2354
spec 12440 127 12445
spec 12532 17 12533
mp 1616 12534 2910
mp 1598 12535 12423
mp 1599 12536 2910
mp 1605 12531 12537
mp 12477 2910 2910
intro 12539
intro 12540
mp 12480 12538 12541
intro 12542
dne 12543
imp 2363 12486
spec 12462 5 12469
spec 12545 1 12546
mp 1655 12547 2910
mp 12476 12544 12548
mp 3129 12474 12549
mp 1656 2910 12550
intro 12551
imp 1632 1517
imp 12553 89
imp 12554 89
all 12555
imp 12556 89
imp 1527 1644
imp 1598 12558
imp 12559 89
imp 12557 12560
imp 12561 89
imp 12562 89
imp 1515 12563
imp 12564 89
imp 12565 89
imp 1617 12566
imp 12567 89
imp 2220 1517
imp 12569 89
imp 12570 89
all 12571
imp 12572 89
imp 1527 2230
imp 2129 12574
imp 12575 89
imp 12573 12576
imp 12577 89
imp 12578 89
imp 6290 12579
imp 12580 89
imp 12581 89
imp 2205 12582
imp 12583 89
imp 12584 942
imp 2841 1517
imp 12586 89
imp 12587 89
all 12588
imp 12589 89
imp 1527 2856
imp 2850 12591
imp 12592 89
imp 12590 12593
imp 12594 89
imp 12595 89
imp 1515 12596
imp 12597 89
imp 12598 89
imp 2809 12599
imp 12600 89
imp 12601 940
all 12602
spec 1542 285 2910
spec 12603 5 12604
spec 12585 1 12605
imp 206 942
= 1459 5
imp 12608 89
imp 2220 12609
imp 12610 89
imp 12611 89
all 12612
imp 12613 89
imp 207 2193
imp 2129 12615
imp 12616 89
imp 12614 12617
imp 12618 89
imp 12619 89
imp 12607 12620
imp 12621 89
imp 12622 89
imp 2205 12623
imp 12624 89
subst 12625 142 0 2910 2910
mp 12568 12606 12626
subst 1668 5 0 12627 4823
imp 8854 89
imp 1587 12629
imp 12630 89
imp 12631 89
all 12632
imp 12633 89
imp 1527 1605
imp 1598 12635
imp 12636 89
imp 12634 12637
imp 12638 89
imp 12639 89
imp 5990 12640
imp 12641 89
imp 12642 89
imp 1554 12643
imp 12644 89
imp 12119 1517
imp 12646 89
imp 12647 89
all 12648
imp 12649 89
imp 12650 12576
imp 12651 89
imp 12652 89
imp 6074 12653
imp 12654 89
imp 12655 89
imp 12105 12656
imp 12657 89
imp 12658 1555
spec 12603 127 12604
spec 12659 17 12660
imp 206 1555
= 5008 5
imp 12663 89
imp 12119 12664
imp 12665 89
imp 12666 89
all 12667
imp 12668 89
= 2188 142
imp 12670 89
all 12671
imp 12672 89
imp 12673 89
imp 207 12674
imp 2129 12675
imp 12676 89
imp 12669 12677
imp 12678 89
imp 12679 89
imp 12662 12680
imp 12681 89
imp 12682 89
imp 12105 12683
imp 12684 89
subst 12685 142 0 2910 2910
mp 12645 12661 12686
subst 3135 0 5 12628 12687
mp 1656 2910 12688
intro 12689
mp 1599 12552 12690
intro 12691
dne 12692
mp 1656 2910 12693
intro 12694
imp 2363 2205
imp 12170 2809
all 12697
imp 2903 2873
all 12699
all 12700
spec 1547 285 2910
spec 12701 142 12702
spec 12698 5 12703
spec 12696 1 12704
mp 1655 12705 2910
mp 1553 12706 2910
subst 1668 5 0 12707 4823
imp 12132 12105
spec 12698 127 12703
spec 12709 17 12710
mp 1616 12711 2910
mp 1553 12712 2910
subst 3135 0 5 12708 12713
mp 1656 2910 12714
intro 12715
mp 12299 12695 12716
intro 12717
dne 12718
intro 12719
intro 12720
gen 12721
gen 12722
gen 12723
gen 12724
gen 12725
gen 12726
mp 1664 12298 12727
intro 12728
mp 939 2910 2910
intro 12730
mp 1013 2910 2910
intro 12732
intro 12733
mp 1015 2910 12734
intro 12735
dne 12736
mp 1013 12731 12737
intro 12738
mp 1000 2910 2910
intro 12740
intro 12741
mp 1015 2910 12742
intro 12743
dne 12744
mp 1000 12739 12745
intro 12746
mp 1016 2910 2910
intro 12748
intro 12749
mp 1018 2910 12750
intro 12751
dne 12752
mp 1016 12747 12753
intro 12754
mp 1018 2910 6562
intro 12756
dne 12757
mp 943 12755 12758
intro 12759
mp 1019 2910 2910
intro 12761
intro 12762
mp 1021 2910 12763
intro 12764
dne 12765
mp 1019 12760 12766
intro 12767
mp 941 2910 2910
intro 12769
intro 12770
mp 1021 2910 12771
intro 12772
dne 12773
mp 941 12768 12774
intro 12775
mp 1022 12776 2910
intro 12777
intro 12778
gen 12779
gen 12780
gen 12781
gen 12782
mp 1548 12729 12783
intro 12784
mp 1514 2910 4902
intro 12786
mp 1530 2910 2910
intro 12788
intro 12789
mp 1532 2910 12790
intro 12791
dne 12792
mp 1530 12787 12793
intro 12794
mp 1522 2910 2910
intro 12796
intro 12797
mp 1532 2910 12798
intro 12799
dne 12800
mp 1522 12795 12801
intro 12802
mp 1533 2910 2910
intro 12804
intro 12805
mp 1535 2910 12806
intro 12807
dne 12808
mp 1533 12803 12809
intro 12810
mp 1515 2910 2910
intro 12812
intro 12813
mp 1535 2910 12814
intro 12815
dne 12816
mp 1515 12811 12817
intro 12818
mp 1536 2910 2910
intro 12820
intro 12821
mp 1538 2910 12822
intro 12823
dne 12824
mp 1536 12819 12825
intro 12826
mp 1513 2910 2910
intro 12828
intro 12829
mp 1538 2910 12830
intro 12831
dne 12832
mp 1513 12827 12833
intro 12834
mp 1539 12835 2910
intro 12836
gen 12837
gen 12838
gen 12839
mp 1543 12785 12840
intro 12841
spec 604 5 2910
imp 1458 1460
imp 1616 12844
imp 12119 2182
imp 12846 89
imp 12847 89
all 12848
imp 12849 89
imp 12850 2196
imp 12851 89
imp 12852 89
imp 2465 12853
imp 12854 89
imp 12855 89
imp 12105 12856
imp 12857 89
imp 1587 1633
imp 12858 12859
all 12860
imp 6613 6861
imp 12862 89
imp 12863 89
all 12864
imp 12865 89
imp 12866 6874
imp 12867 89
imp 12868 89
imp 2614 12869
imp 12870 89
imp 12871 89
imp 6599 12872
imp 12873 89
imp 2381 2346
imp 12874 12875
all 12876
all 12877
imp 2628 1461
imp 12879 89
imp 12880 89
all 12881
imp 12882 89
= 2553 17
imp 12884 89
all 12885
imp 12886 89
imp 12887 89
imp 1467 12888
imp 2552 12889
imp 12890 89
imp 12883 12891
imp 12892 89
imp 12893 89
imp 1431 12894
imp 12895 89
imp 12896 89
imp 2612 12897
imp 12898 89
imp 2841 994
imp 12899 12900
all 12901
all 12902
all 12903
spec 1489 142 2910
spec 12904 127 12905
spec 12878 17 12906
spec 12861 5 12907
spec 12845 1 12908
mp 1483 12909 2910
mp 993 12910 2910
mp 994 12843 12911
intro 12912
intro 12913
gen 12914
intro 12915
gen 12916
gen 12917
gen 12918
gen 12919
mp 1508 12842 12920
intro 12921
mp 1004 2910 2910
mp 1005 12923 2910
intro 12924
mp 1013 12925 12737
intro 12926
mp 1000 12927 12745
intro 12928
mp 1016 12929 12753
intro 12930
mp 943 12931 12758
intro 12932
mp 1019 12933 12766
intro 12934
mp 941 12935 12774
intro 12936
mp 1022 12937 2910
intro 12938
intro 12939
intro 12940
gen 12941
gen 12942
gen 12943
gen 12944
mp 1501 12922 12945
intro 12946
intro 12911
gen 12948
intro 12949
gen 12950
gen 12951
gen 12952
gen 12953
mp 1496 12947 12954
intro 12955
= 7904 142
imp 1434 1296
imp 12958 89
imp 12959 89
imp 265 12960
imp 12961 89
imp 12962 89
all 12963
imp 12964 89
imp 12965 89
all 12966
imp 12967 89
= 323 1378
imp 12969 89
all 12970
imp 12971 89
+ 1383 142
= 17 12973
imp 12974 89
all 12975
imp 12976 89
imp 12977 89
imp 12972 12978
imp 12979 89
imp 12980 89
imp 1576 12981
imp 12982 89
imp 12983 89
imp 265 12984
imp 12985 89
imp 12986 89
all 12987
imp 12988 89
imp 12989 89
all 12990
imp 12991 89
imp 1587 119
imp 12992 12993
imp 12108 7769
imp 12995 89
imp 12996 89
imp 265 12997
imp 12998 89
imp 12999 89
all 13000
imp 13001 89
imp 13002 89
all 13003
imp 13004 89
imp 12119 119
imp 13005 13006
all 13007
imp 2830 1195
imp 13009 89
imp 13010 89
imp 265 13011
imp 13012 89
imp 13013 89
all 13014
imp 13015 89
imp 13016 89
all 13017
imp 13018 89
imp 2841 119
imp 13019 13020
all 13021
all 13022
spec 1211 285 2910
spec 13023 127 13024
spec 13008 1 13025
spec 12994 5 13026
mp 1458 13027 2910
mp 12968 13028 2910
subst 1588 1 5 13029 2910
intro 13030
mp 1460 2910 2910
intro 13032
intro 13033
mp 1462 2910 13034
intro 13035
dne 13036
mp 1460 13031 13037
intro 13038
mp 1458 2910 2910
intro 13040
intro 13041
mp 1462 2910 13042
intro 13043
dne 13044
mp 1458 13039 13045
intro 13046
mp 1463 13047 2910
mp 12957 2910 13048
intro 13049
gen 13050
mp 1465 2910 13051
intro 13052
dne 13053
intro 13054
mp 1474 2910 2910
intro 13056
intro 13057
mp 1476 2910 13058
intro 13059
dne 13060
mp 1474 13055 13061
intro 13062
mp 1466 2910 2910
intro 13064
intro 13065
mp 1476 2910 13066
intro 13067
dne 13068
mp 1466 13063 13069
intro 13070
mp 1477 2910 2910
intro 13072
intro 13073
mp 1479 2910 13074
intro 13075
dne 13076
mp 1477 13071 13077
intro 13078
mp 1431 2910 2910
intro 13080
intro 13081
mp 1479 2910 13082
intro 13083
dne 13084
mp 1431 13079 13085
intro 13086
mp 1480 2910 2910
intro 13088
intro 13089
mp 1482 2910 13090
intro 13091
dne 13092
mp 1480 13087 13093
intro 13094
mp 1429 2910 2910
intro 13096
intro 13097
mp 1482 2910 13098
intro 13099
dne 13100
mp 1429 13095 13101
intro 13102
mp 1483 13103 2910
intro 13104
intro 13105
gen 13106
gen 13107
gen 13108
gen 13109
gen 13110
mp 1490 12956 13111
intro 13112
imp 1360 89
all 13114
imp 787 1573
all 13116
all 13117
imp 13118 881
imp 13119 89
imp 13120 89
imp 265 13121
imp 13122 89
imp 13123 89
all 13124
imp 13125 89
imp 13126 89
all 13127
imp 13128 89
imp 13129 89
all 13130
imp 13131 89
spec 1055 142 2910
spec 13132 5 13133
imp 2495 1573
all 13135
all 13136
imp 13137 2532
imp 13138 89
imp 13139 89
imp 265 13140
imp 13141 89
imp 13142 89
all 13143
imp 13144 89
imp 13145 89
all 13146
imp 13147 89
imp 13148 89
all 13149
imp 787 2166
all 13151
all 13152
imp 13153 881
imp 13154 89
imp 13155 89
imp 265 13156
imp 13157 89
imp 13158 89
all 13159
imp 13160 89
imp 13161 89
all 13162
imp 13163 89
imp 13164 89
all 13165
imp 13166 89
spec 1055 285 2910
spec 13167 142 13168
= 10794 285
imp 13170 89
all 13171
imp 13172 89
= 2188 127
imp 13174 89
all 13175
imp 13176 89
= 10794 2044
imp 13178 89
all 13179
imp 13180 89
* 10958 1
= 13182 163
imp 13183 89
all 13184
imp 13185 89
imp 13186 2855
imp 1005 13187
* 161 1
= 13189 1822
imp 13190 89
all 13191
imp 13192 89
imp 13193 1060
imp 1467 13194
all 13195
spec 1324 5 2910
spec 13196 621 13197
spec 13188 17 13198
subst 8853 7904 142 2910 8858
subst 3338 7904 0 8856 13200
mp 1555 2910 13201
intro 13202
mp 2322 13199 13203
= 13182 5
imp 13205 89
all 13206
imp 13207 89
subst 13208 142 7904 13200 2910
mp 13181 13204 13209
mp 13177 2910 13210
intro 13211
= 10794 5
imp 13213 89
all 13214
imp 13215 89
= 13182 17
imp 13217 89
all 13218
imp 13219 89
imp 1060 13208
imp 13220 13221
* 11140 1
= 13223 17
imp 13224 89
all 13225
imp 13226 89
= 13223 5
imp 13228 89
all 13229
imp 13230 89
imp 1060 13231
imp 13227 13232
all 13233
spec 1068 1070 2910
spec 13234 1 13235
spec 13222 142 13236
= 184 2516
imp 13238 89
all 13239
imp 13240 89
imp 13241 1573
all 13242
all 13243
s 11140
+ 13245 1
s 893
* 13247 5
s 13248
= 13246 13249
imp 13250 89
all 13251
imp 13252 89
* 1 13249
+ 13254 11140
= 17 13255
imp 13256 89
all 13257
imp 13258 89
imp 13259 89
imp 13253 13260
imp 13261 89
imp 13262 89
imp 13244 13263
imp 13264 89
imp 13265 89
imp 265 13266
imp 13267 89
imp 13268 89
all 13269
imp 13270 89
imp 13271 89
all 13272
imp 13273 89
= 323 621
imp 13275 89
all 13276
imp 13277 89
= 4312 628
imp 13279 89
all 13280
imp 13281 89
= 184 3041
imp 13283 89
all 13284
imp 13285 89
imp 13286 2166
all 13287
all 13288
* 285 1330
s 13290
+ 13291 1
s 1376
* 13293 5
s 13294
= 13292 13295
imp 13296 89
all 13297
imp 13298 89
* 1 13295
+ 13300 13290
= 17 13301
imp 13302 89
all 13303
imp 13304 89
imp 13305 89
imp 13299 13306
imp 13307 89
imp 13308 89
imp 13289 13309
imp 13310 89
imp 13311 89
imp 265 13312
imp 13313 89
imp 13314 89
all 13315
imp 13316 89
imp 13317 89
all 13318
imp 13319 89
imp 3037 2166
all 13321
all 13322
imp 13323 3057
imp 13324 89
imp 13325 89
imp 265 13326
imp 13327 89
imp 13328 89
all 13329
imp 13330 89
imp 13331 89
all 13332
imp 13333 89
imp 13334 13208
imp 13320 13335
imp 13282 13336
= 9911 794
imp 13338 89
all 13339
imp 13340 89
= 184 3194
imp 13342 89
all 13343
imp 13344 89
imp 13345 2827
all 13346
all 13347
s 2516
* 13349 5
s 13350
= 323 13351
imp 13352 89
all 13353
imp 13354 89
* 1 13351
+ 13356 142
= 17 13357
imp 13358 89
all 13359
imp 13360 89
imp 13361 89
imp 13355 13362
imp 13363 89
imp 13364 89
imp 13348 13365
imp 13366 89
imp 13367 89
imp 265 13368
imp 13369 89
imp 13370 89
all 13371
imp 13372 89
imp 13373 89
all 13374
imp 13375 89
imp 3173 2827
all 13377
all 13378
imp 13379 3210
imp 13380 89
imp 13381 89
imp 265 13382
imp 13383 89
imp 13384 89
all 13385
imp 13386 89
imp 13387 89
all 13388
imp 13389 89
imp 13390 1060
imp 13376 13391
imp 13341 13392
all 13393
= 9924 127
imp 13395 89
all 13396
imp 13397 89
= 184 3398
imp 13399 89
all 13400
imp 13401 89
imp 13402 2512
all 13403
all 13404
s 3041
* 13406 5
s 13407
= 323 13408
imp 13409 89
all 13410
imp 13411 89
* 1 13408
+ 13413 142
= 17 13414
imp 13415 89
all 13416
imp 13417 89
imp 13418 89
imp 13412 13419
imp 13420 89
imp 13421 89
imp 13405 13422
imp 13423 89
imp 13424 89
imp 265 13425
imp 13426 89
imp 13427 89
all 13428
imp 13429 89
imp 13430 89
all 13431
imp 13432 89
imp 2887 1060
imp 13433 13434
imp 13398 13435
all 13436
all 13437
imp 3291 1296
imp 13439 89
imp 13440 89
imp 265 13441
imp 13442 89
imp 13443 89
all 13444
imp 13445 89
imp 13446 89
all 13447
imp 13448 89
imp 6024 1060
imp 13449 13450
imp 147 13451
all 13452
all 13453
all 13454
spec 1314 621 2910
spec 13455 412 13456
spec 13438 285 13457
spec 13394 1070 13458
spec 13337 1 13459
= 1549 142
imp 13461 89
all 13462
imp 13463 89
imp 13464 89
spec 12420 127 12421
mp 13465 13466 2910
mp 13278 13460 13467
imp 1277 1573
all 13469
all 13470
imp 13471 1296
imp 13472 89
imp 13473 89
imp 265 13474
imp 13475 89
imp 13476 89
all 13477
imp 13478 89
imp 13479 89
all 13480
imp 13481 89
* 127 1330
s 13483
+ 13484 1
= 13485 13295
imp 13486 89
all 13487
imp 13488 89
+ 13300 13483
= 17 13490
imp 13491 89
all 13492
imp 13493 89
imp 13494 89
imp 13489 13495
imp 13496 89
imp 13497 89
imp 13289 13498
imp 13499 89
imp 13500 89
imp 265 13501
imp 13502 89
imp 13503 89
all 13504
imp 13505 89
imp 13506 89
all 13507
imp 13508 89
imp 2180 13509
imp 787 2827
all 13511
all 13512
imp 13513 881
imp 13514 89
imp 13515 89
imp 265 13516
imp 13517 89
imp 13518 89
all 13519
imp 13520 89
imp 13521 89
all 13522
imp 13523 89
imp 897 2827
all 13525
all 13526
* 127 1557
s 13528
+ 13529 1
= 13530 906
imp 13531 89
all 13532
imp 13533 89
+ 911 13528
= 17 13535
imp 13536 89
all 13537
imp 13538 89
imp 13539 89
imp 13534 13540
imp 13541 89
imp 13542 89
imp 13527 13543
imp 13544 89
imp 13545 89
imp 265 13546
imp 13547 89
imp 13548 89
all 13549
imp 13550 89
imp 13551 89
all 13552
imp 13553 89
imp 13524 13554
all 13555
spec 934 621 2910
spec 13556 127 13557
spec 13510 5 13558
mp 13482 13559 2910
mp 13274 13468 13560
mp 13148 13561 2910
mp 13216 13237 13562
imp 13334 2024
spec 13564 1 2910
mp 13148 13565 2910
mp 481 13563 13566
mp 13173 13212 13567
intro 13568
imp 2180 1588
spec 13570 5 2910
mp 13482 13571 2910
mp 12957 13569 13572
mp 89 2910 13573
intro 13574
gen 13575
mp 13150 13169 13576
intro 13577
dne 13578
mp 89 2910 13579
intro 13580
gen 13581
mp 13115 13134 13582
intro 13583
dne 13584
intro 13585
dne 13586
intro 13587
mp 1410 2910 13588
imp 13471 1447
imp 13590 89
imp 13591 89
imp 265 13592
imp 13593 89
imp 13594 89
all 13595
imp 13596 89
imp 13597 89
all 13598
imp 13599 89
imp 13600 89
all 13601
spec 13167 17 13168
imp 1060 1010
imp 11445 13604
all 13605
spec 1068 5 2910
spec 13606 1 13607
spec 1066 142 13608
imp 13137 7769
imp 13610 89
imp 13611 89
imp 265 13612
imp 13613 89
imp 13614 89
all 13615
imp 13616 89
imp 13617 89
all 13618
imp 13619 89
= 2143 285
imp 13621 89
all 13622
imp 13623 89
= 4312 3043
imp 13625 89
all 13626
imp 13627 89
+ 3048 285
= 17 13629
imp 13630 89
all 13631
imp 13632 89
imp 13633 89
imp 13628 13634
imp 13635 89
imp 13636 89
imp 13323 13637
imp 13638 89
imp 13639 89
imp 265 13640
imp 13641 89
imp 13642 89
all 13643
imp 13644 89
imp 13645 89
all 13646
imp 13647 89
imp 2180 1064
imp 13648 13649
imp 13624 13650
= 2804 621
imp 13652 89
all 13653
imp 13654 89
= 323 3196
imp 13656 89
all 13657
imp 13658 89
+ 3201 142
= 17 13660
imp 13661 89
all 13662
imp 13663 89
imp 13664 89
imp 13659 13665
imp 13666 89
imp 13667 89
imp 13379 13668
imp 13669 89
imp 13670 89
imp 265 13671
imp 13672 89
imp 13673 89
all 13674
imp 13675 89
imp 13676 89
all 13677
imp 13678 89
imp 2968 1060
imp 13679 13680
imp 13655 13681
all 13682
= 2486 127
imp 13684 89
all 13685
imp 13686 89
imp 3377 2512
all 13688
all 13689
= 323 3400
imp 13691 89
all 13692
imp 13693 89
+ 3405 142
= 17 13695
imp 13696 89
all 13697
imp 13698 89
imp 13699 89
imp 13694 13700
imp 13701 89
imp 13702 89
imp 13690 13703
imp 13704 89
imp 13705 89
imp 265 13706
imp 13707 89
imp 13708 89
all 13709
imp 13710 89
imp 13711 89
all 13712
imp 13713 89
imp 13714 13434
imp 13687 13715
all 13716
all 13717
spec 13455 285 13456
spec 13718 127 13719
spec 13683 5 13720
spec 13651 1 13721
mp 13464 13722 2910
mp 13620 13723 2910
mp 13600 13724 2910
mp 1060 13609 13725
spec 479 17 2910
spec 13570 1 2910
mp 13600 13728 2910
mp 1460 13727 13729
intro 13730
mp 481 13726 13731
mp 10260 2910 13732
intro 13733
gen 13734
mp 13602 13603 13735
intro 13736
dne 13737
intro 13738
gen 13739
intro 13740
mp 1411 13589 13741
intro 13742
intro 13743
intro 13744
intro 13745
intro 13746
gen 13747
gen 13748
gen 13749
gen 13750
gen 13751
mp 1423 13113 13752
intro 13753
spec 372 1 2910
= 142 208
imp 13756 89
all 13757
spec 213 127 2910
mp 1467 13759 2910
= 163 17
* 163 208
= 13762 235
* 161 208
* 127 208
= 13764 13765
= 161 127
imp 13766 13767
* 1235 208
= 13769 236
= 1235 5
imp 13770 13771
all 13772
spec 244 163 2910
spec 13773 17 13774
spec 13768 1 13775
= 13189 370
* 161 285
= 13778 1
* 2244 17
= 13780 1
= 1363 5031
spec 66 142 2910
spec 13782 17 13783
subst 13781 161 2039 13784 2910
= 1 13780
* 8681 17
= 13787 1
* 142 2034
= 13789 1
* 7879 142
spec 7980 142 7981
= 13778 5031
spec 7940 5 7941
refl 8909
law 13795
subst 13793 163 7879 13794 13796
= 1 13778
* 142 70
= 13189 13799
spec 7967 5 7968
spec 13800 142 13801
subst 13798 8909 8900 13802 13796
subst 13790 8909 13791 13797 13803
subst 13790 13791 7900 13792 13804
* 142 8748
= 13806 1006
spec 13782 5 13783
refl 8923
law 13809
subst 13807 1822 7947 13808 13810
* 8681 1
* 142 1363
= 13812 13813
spec 7967 142 7968
spec 13814 5 13815
subst 13788 8923 8900 13811 13816
subst 13788 8900 7900 13805 13817
= 13780 1459
spec 13782 127 13783
refl 8883
law 13821
subst 13819 1916 4439 13820 13822
subst 13781 8897 7900 13818 13823
subst 13786 8883 7900 13824 13822
subst 13779 13791 7900 13792 13797
subst 13779 7900 8883 13825 13826
subst 13779 8883 2039 13785 13827
subst 13777 142 208 2910 13828
mp 13763 13776 13829
mp 13761 2910 13830
intro 13831
gen 13832
mp 13758 13760 13833
intro 13834
dne 13835
mp 1057 13755 13836
intro 13837
mp 374 2910 13838
intro 13839
gen 13840
mp 1319 2910 13841
intro 13842
dne 13843
intro 13844
intro 13845
gen 13846
gen 13847
gen 13848
mp 1325 13754 13849
intro 13850
spec 13167 1 13168
= 4312 1378
imp 13853 89
all 13854
imp 13855 89
+ 1383 285
= 17 13857
imp 13858 89
all 13859
imp 13860 89
imp 13861 89
imp 13856 13862
imp 13863 89
imp 13864 89
imp 1576 13865
imp 13866 89
imp 13867 89
imp 265 13868
imp 13869 89
imp 13870 89
all 13871
imp 13872 89
imp 13873 89
all 13874
imp 13875 89
= 7725 1378
imp 13877 89
all 13878
imp 13879 89
+ 1383 7723
= 17 13881
imp 13882 89
all 13883
imp 13884 89
imp 13885 89
imp 13880 13886
imp 13887 89
imp 13888 89
imp 1576 13889
imp 13890 89
imp 13891 89
imp 265 13892
imp 13893 89
imp 13894 89
all 13895
imp 13896 89
imp 13897 89
all 13898
imp 13899 89
* 628 142
s 13901
+ 13902 1
= 13903 2518
imp 13904 89
all 13905
imp 13906 89
+ 2523 13901
= 17 13908
imp 13909 89
all 13910
imp 13911 89
imp 13912 89
imp 13907 13913
imp 13914 89
imp 13915 89
imp 12108 13916
imp 13917 89
imp 13918 89
imp 265 13919
imp 13920 89
imp 13921 89
all 13922
imp 13923 89
imp 13924 89
all 13925
imp 13926 89
imp 12119 11399
imp 13927 13928
= 323 3043
imp 13930 89
all 13931
imp 13932 89
+ 3048 142
= 17 13934
imp 13935 89
all 13936
imp 13937 89
imp 13938 89
imp 13933 13939
imp 13940 89
imp 13941 89
imp 12333 13942
imp 13943 89
imp 13944 89
imp 265 13945
imp 13946 89
imp 13947 89
all 13948
imp 13949 89
imp 13950 89
all 13951
imp 13952 89
imp 12344 119
imp 13953 13954
all 13955
imp 2876 1195
imp 13957 89
imp 13958 89
imp 265 13959
imp 13960 89
imp 13961 89
all 13962
imp 13963 89
imp 13964 89
all 13965
imp 13966 89
imp 2887 119
imp 13967 13968
all 13969
all 13970
spec 1211 621 2910
spec 13971 142 13972
spec 13956 370 13973
spec 13929 17 13974
imp 620 2166
all 13976
all 13977
s 9863
= 13903 13979
imp 13980 89
all 13981
imp 13982 89
* 1 13979
+ 13984 13901
= 17 13985
imp 13986 89
all 13987
imp 13988 89
imp 13989 89
imp 13983 13990
imp 13991 89
imp 13992 89
imp 13978 13993
imp 13994 89
imp 13995 89
imp 265 13996
imp 13997 89
imp 13998 89
all 13999
imp 14000 89
imp 14001 89
all 14002
imp 14003 89
+ 1557 628
= 184 14005
imp 14006 89
all 14007
imp 14008 89
imp 14009 2166
all 14010
all 14011
s 10597
+ 14013 1
+ 827 285
s 14015
* 14016 5
s 14017
= 14014 14018
imp 14019 89
all 14020
imp 14021 89
* 1 14018
+ 14023 10597
= 17 14024
imp 14025 89
all 14026
imp 14027 89
imp 14028 89
imp 14022 14029
imp 14030 89
imp 14031 89
imp 14012 14032
imp 14033 89
imp 14034 89
imp 265 14035
imp 14036 89
imp 14037 89
all 14038
imp 14039 89
imp 14040 89
all 14041
imp 14042 89
imp 2381 14043
imp 7719 2827
all 14045
all 14046
s 6463
+ 14048 1
= 14049 7729
imp 14050 89
all 14051
imp 14052 89
+ 7734 6463
= 17 14054
imp 14055 89
all 14056
imp 14057 89
imp 14058 89
imp 14053 14059
imp 14060 89
imp 14061 89
imp 14047 14062
imp 14063 89
imp 14064 89
imp 265 14065
imp 14066 89
imp 14067 89
all 14068
imp 14069 89
imp 14070 89
all 14071
imp 14072 89
imp 13524 14073
all 14074
= 9911 2518
imp 14076 89
all 14077
imp 14078 89
+ 2523 621
= 17 14080
imp 14081 89
all 14082
imp 14083 89
imp 14084 89
imp 14079 14085
imp 14086 89
imp 14087 89
imp 13137 14088
imp 14089 89
imp 14090 89
imp 265 14091
imp 14092 89
imp 14093 89
all 14094
imp 14095 89
imp 14096 89
all 14097
imp 14098 89
imp 787 2512
all 14100
all 14101
imp 14102 881
imp 14103 89
imp 14104 89
imp 265 14105
imp 14106 89
imp 14107 89
all 14108
imp 14109 89
imp 14110 89
all 14111
imp 14112 89
imp 7799 2512
all 14114
all 14115
imp 14116 7820
imp 14117 89
imp 14118 89
imp 265 14119
imp 14120 89
imp 14121 89
all 14122
imp 14123 89
imp 14124 89
all 14125
imp 14126 89
imp 14113 14127
all 14128
all 14129
imp 13334 14130
imp 1231 3190
all 14132
all 14133
imp 14134 1255
imp 14135 89
imp 14136 89
imp 265 14137
imp 14138 89
imp 14139 89
all 14140
imp 14141 89
imp 14142 89
all 14143
imp 14144 89
imp 7714 14145
all 14146
all 14147
imp 13524 14148
all 14149
spec 1272 621 2910
spec 14150 285 14151
spec 14131 127 14152
mp 14099 14153 2910
spec 14075 5 14154
spec 14044 1 14155
mp 13129 14156 2910
subst 14004 584 142 2910 14157
mp 13900 13975 14158
mp 13876 14159 2910
= 370 370
= 1006 1822
imp 14162 89
spec 14163 1 2910
mp 14161 14164 8810
intro 14165
subst 1367 370 17 14160 14166
mp 1848 2910 14167
intro 14168
gen 14169
mp 13131 13852 14170
intro 14171
dne 14172
mp 374 2910 14173
intro 14174
gen 14175
mp 146 2910 14176
intro 14177
dne 14178
intro 14179
intro 14180
intro 14181
gen 14182
gen 14183
gen 14184
gen 14185
gen 14186
mp 1315 13851 14187
intro 14188
+ 794 893
= 184 14190
imp 14191 89
all 14192
imp 14193 89
imp 14194 963
all 14195
all 14196
+ 621 322
s 14198
* 14199 5
s 14200
= 1237 14201
imp 14202 89
all 14203
imp 14204 89
* 1 14201
+ 14206 1235
= 17 14207
imp 14208 89
all 14209
imp 14210 89
imp 14211 89
imp 14205 14212
imp 14213 89
imp 14214 89
imp 14197 14215
imp 14216 89
imp 14217 89
imp 265 14218
imp 14219 89
imp 14220 89
all 14221
imp 14222 89
imp 14223 89
all 14224
imp 14225 89
imp 5030 14226
all 14227
imp 1268 14228
all 14229
imp 269 1156
all 14231
all 14232
imp 14233 1101
imp 14234 89
imp 14235 89
imp 265 14236
imp 14237 89
imp 14238 89
all 14239
imp 14240 89
imp 14241 89
all 14242
imp 14243 89
+ 628 0
= 184 14245
imp 14246 89
all 14247
imp 14248 89
imp 14249 1156
all 14250
all 14251
+ 285 0
s 14253
* 14254 5
s 14255
= 7645 14256
imp 14257 89
all 14258
imp 14259 89
* 1 14256
+ 14261 1916
= 17 14262
imp 14263 89
all 14264
imp 14265 89
imp 14266 89
imp 14260 14267
imp 14268 89
imp 14269 89
imp 14252 14270
imp 14271 89
imp 14272 89
imp 265 14273
imp 14274 89
imp 14275 89
all 14276
imp 14277 89
imp 14278 89
all 14279
imp 14280 89
imp 14244 14281
all 14282
ind 1268
+ 794 0
= 184 14285
imp 14286 89
all 14287
imp 14288 89
imp 14289 963
all 14290
all 14291
+ 621 0
s 14293
* 14294 5
s 14295
= 769 14296
imp 14297 89
all 14298
imp 14299 89
* 1 14296
+ 14301 127
= 17 14302
imp 14303 89
all 14304
imp 14305 89
imp 14306 89
imp 14300 14307
imp 14308 89
imp 14309 89
imp 14292 14310
imp 14311 89
imp 14312 89
imp 265 14313
imp 14314 89
imp 14315 89
all 14316
imp 14317 89
imp 14318 89
all 14319
imp 14320 89
= 1 69
imp 269 963
all 14323
all 14324
imp 14325 1101
imp 14326 89
imp 14327 89
imp 265 14328
imp 14329 89
imp 14330 89
all 14331
imp 14332 89
imp 14333 89
all 14334
imp 14335 89
imp 14336 1113
spec 1115 127 2910
spec 14337 1 14338
mp 14244 14339 2910
subst 1047 1 51 14340 4259
spec 53 5 2910
subst 9013 51 1 14341 14342
refl 59
law 14344
subst 14322 59 5 14343 14345
imp 620 963
all 14347
all 14348
= 4312 13979
imp 14350 89
all 14351
imp 14352 89
+ 13984 285
= 17 14354
imp 14355 89
all 14356
imp 14357 89
imp 14358 89
imp 14353 14359
imp 14360 89
imp 14361 89
imp 14349 14362
imp 14363 89
imp 14364 89
imp 265 14365
imp 14366 89
imp 14367 89
all 14368
imp 14369 89
imp 14370 89
all 14371
imp 14372 89
+ 17 0
= 1 9448
add0 17
law 14376
refl 14374
law 14378
subst 14375 14374 17 14377 14379
subst 14373 17 14374 14380 2910
subst 14321 5 59 14346 14381
intro 14382
gen 14383
mp 14283 14284 14384
imp 4976 1346
all 14386
all 14387
imp 14388 4996
imp 14389 89
imp 14390 89
imp 265 14391
imp 14392 89
imp 14393 89
all 14394
imp 14395 89
imp 14396 89
all 14397
imp 14398 89
= 5 5903
imp 14400 89
imp 13600 14401
imp 14402 89
imp 14403 89
all 14404
imp 14405 89
imp 14399 14406
imp 897 1573
all 14408
all 14409
imp 14410 1129
imp 14411 89
imp 14412 89
imp 265 14413
imp 14414 89
imp 14415 89
all 14416
imp 14417 89
imp 14418 89
all 14419
imp 14420 89
= 5 5905
imp 14422 89
imp 2381 14423
imp 14424 89
imp 14425 89
all 14426
imp 14427 89
imp 14421 14428
all 14429
spec 1181 142 2910
spec 14430 5 14431
spec 14407 1 14432
mp 5030 14433 2910
+ 827 1376
= 184 14435
imp 14436 89
all 14437
imp 14438 89
imp 14439 1346
all 14440
all 14441
* 621 142
s 14443
+ 14444 1
+ 628 667
s 14446
* 14447 5
s 14448
= 14445 14449
imp 14450 89
all 14451
imp 14452 89
* 1 14449
+ 14454 14443
= 17 14455
imp 14456 89
all 14457
imp 14458 89
imp 14459 89
imp 14453 14460
imp 14461 89
imp 14462 89
imp 14442 14463
imp 14464 89
imp 14465 89
imp 265 14466
imp 14467 89
imp 14468 89
all 14469
imp 14470 89
imp 14471 89
all 14472
imp 14473 89
+ 1330 2516
= 184 14475
imp 14476 89
all 14477
imp 14478 89
imp 14479 1573
all 14480
all 14481
s 14190
* 14483 5
s 14484
= 769 14485
imp 14486 89
all 14487
imp 14488 89
* 1 14485
+ 14490 127
= 17 14491
imp 14492 89
all 14493
imp 14494 89
imp 14495 89
imp 14489 14496
imp 14497 89
imp 14498 89
imp 14482 14499
imp 14500 89
imp 14501 89
imp 265 14502
imp 14503 89
imp 14504 89
all 14505
imp 14506 89
imp 14507 89
all 14508
imp 14509 89
* 370 285
* 1822 621
= 14512 1
* 127 5031
* 142 1070
= 14515 1006
subst 1668 5 5031 2910 4823
refl 14514
law 14518
subst 14516 5031 5 14517 14519
* 1 901
= 1 14515
= 14515 1
* 1171 285
spec 7950 285 7951
= 14512 5903
refl 14511
law 14527
subst 14526 370 1171 7956 14528
= 1 14512
spec 7963 285 7969
subst 14530 14511 14514 14531 14528
subst 14523 14511 14524 14529 14532
subst 14523 14524 14521 14525 14533
subst 14522 14514 14521 14534 14519
subst 14513 14524 14521 14525 14529
subst 14513 14521 14514 14535 14536
subst 14513 14514 163 14520 14537
imp 620 1573
all 14539
all 14540
* 13901 827
s 14542
+ 14543 1
= 14544 13979
imp 14545 89
all 14546
imp 14547 89
+ 13984 14542
= 17 14549
imp 14550 89
all 14551
imp 14552 89
imp 14553 89
imp 14548 14554
imp 14555 89
imp 14556 89
imp 14541 14557
imp 14558 89
imp 14559 89
imp 265 14560
imp 14561 89
imp 14562 89
all 14563
imp 14564 89
imp 14565 89
all 14566
imp 14567 89
s 148
+ 142 183
+ 285 127
s 14571
= 14572 1
+ 51 5090
+ 285 412
= 1 14575
= 14575 1
+ 51 17
+ 142 14578
+ 51 127
+ 285 14580
= 14581 1
+ 51 148
+ 51 14571
= 14584 328
spec 10734 17 10735
refl 14583
law 14587
subst 14585 148 5090 14586 14588
+ 285 328
+ 51 1424
= 14590 14591
spec 10978 51 10979
spec 14592 17 14593
subst 14582 14583 14574 14589 14594
= 14575 1424
= 412 1
+ 17 51
spec 11022 51 11023
+ 127 51
= 1 14600
= 14600 1
s 14374
s 9448
= 14604 208
refl 14603
law 14606
subst 14605 14374 17 14377 14607
addS 17 0
law 14609
subst 14602 14603 183 14608 14610
refl 14598
law 14612
subst 14601 14598 183 14611 14613
subst 14597 14598 14578 14599 14614
refl 14570
law 14616
subst 14596 183 14578 14615 14617
subst 14577 14579 14574 14595 14618
subst 14576 14570 14574 14619 14617
+ 5090 51
+ 5085 51
= 14622 1
+ 51 142
+ 17 14624
+ 127 328
+ 51 128
= 14626 14627
+ 142 8
+ 5 143
= 14629 14630
all 14631
spec 34 17 2910
spec 14632 51 14633
spec 14628 142 14634
+ 142 51
+ 17 14636
+ 285 51
+ 127 14638
= 14639 128
spec 10734 51 10735
refl 14637
law 14642
subst 14640 14636 14624 14641 14643
+ 127 1424
= 5093 14645
= 11500 14629
all 14647
spec 23 17 2910
spec 14648 142 14649
spec 14646 51 14650
subst 14623 14637 14625 14644 14651
subst 14623 14625 14574 14635 14652
s 5090
= 1 14622
+ 5090 0
s 14656
+ 5085 0
s 14658
= 14659 208
add0 5090
law 14661
refl 14657
law 14663
subst 14660 14656 5090 14662 14664
addS 5090 0
law 14666
subst 14623 14657 14654 14665 14667
refl 14621
law 14669
subst 14655 14621 14654 14668 14670
= 14572 208
refl 14569
law 14673
subst 14672 148 5090 14586 14674
subst 14573 14654 14621 14671 14675
subst 14573 14621 14574 14653 14676
subst 14573 14574 14570 14620 14677
+ 827 628
= 184 14679
imp 14680 89
all 14681
imp 14682 89
imp 14683 1346
all 14684
all 14685
+ 628 285
s 14687
* 14688 5
s 14689
= 7725 14690
imp 14691 89
all 14692
imp 14693 89
* 1 14690
+ 14695 7723
= 17 14696
imp 14697 89
all 14698
imp 14699 89
imp 14700 89
imp 14694 14701
imp 14702 89
imp 14703 89
imp 14686 14704
imp 14705 89
imp 14706 89
imp 265 14707
imp 14708 89
imp 14709 89
all 14710
imp 14711 89
imp 14712 89
all 14713
imp 14714 89
+ 1330 794
= 184 14716
imp 14717 89
all 14718
imp 14719 89
imp 14720 1573
all 14721
all 14722
s 1227
* 14724 5
s 14725
= 769 14726
imp 14727 89
all 14728
imp 14729 89
* 1 14726
+ 14731 127
= 17 14732
imp 14733 89
all 14734
imp 14735 89
imp 14736 89
imp 14730 14737
imp 14738 89
imp 14739 89
imp 14723 14740
imp 14741 89
imp 14742 89
imp 265 14743
imp 14744 89
imp 14745 89
all 14746
imp 14747 89
imp 14748 89
all 14749
imp 14750 89
s 14716
= 184 14752
imp 14753 89
all 14754
imp 14755 89
imp 14756 1573
all 14757
all 14758
s 11102
+ 14760 1
s 14724
* 14762 5
s 14763
= 14761 14764
imp 14765 89
all 14766
imp 14767 89
* 1 14764
+ 14769 11102
= 17 14770
imp 14771 89
all 14772
imp 14773 89
imp 14774 89
imp 14768 14775
imp 14776 89
imp 14777 89
imp 14759 14778
imp 14779 89
imp 14780 89
imp 265 14781
imp 14782 89
imp 14783 89
all 14784
imp 14785 89
imp 14786 89
all 14787
imp 14788 89
imp 14751 14789
imp 897 2166
all 14791
all 14792
= 13485 906
imp 14794 89
all 14795
imp 14796 89
+ 911 13483
= 17 14798
imp 14799 89
all 14800
imp 14801 89
imp 14802 89
imp 14797 14803
imp 14804 89
imp 14805 89
imp 14793 14806
imp 14807 89
imp 14808 89
imp 265 14809
imp 14810 89
imp 14811 89
all 14812
imp 14813 89
imp 14814 89
all 14815
imp 14816 89
imp 13164 14817
all 14818
spec 934 285 2910
spec 14819 148 14820
spec 14790 370 14821
= 14014 14726
imp 14823 89
all 14824
imp 14825 89
+ 14731 10597
= 17 14827
imp 14828 89
all 14829
imp 14830 89
imp 14831 89
imp 14826 14832
imp 14833 89
imp 14834 89
imp 14723 14835
imp 14836 89
imp 14837 89
imp 265 14838
imp 14839 89
imp 14840 89
all 14841
imp 14842 89
imp 14843 89
all 14844
imp 14845 89
imp 13600 14846
spec 14847 1 2910
mp 1360 14848 2910
mp 14715 14822 14849
subst 14568 14569 14570 14678 14850
subst 14510 14511 163 14538 14851
intro 14852
mp 5032 2910 2910
intro 14854
intro 14855
mp 5034 2910 14856
intro 14857
dne 14858
mp 5032 14853 14859
intro 14860
mp 1360 2910 2910
intro 14862
intro 14863
mp 5034 2910 14864
intro 14865
dne 14866
mp 1360 14861 14867
intro 14868
mp 5035 14869 2910
mp 14474 2910 14870
intro 14871
gen 14872
mp 5037 14434 14873
intro 14874
dne 14875
intro 14876
gen 14877
intro 14878
gen 14879
mp 14230 14385 14880
intro 14881
gen 14882
gen 14883
gen 14884
mp 1273 14189 14885
intro 14886
= 323 4982
imp 14888 89
all 14889
imp 14890 89
+ 4987 142
= 17 14892
imp 14893 89
all 14894
imp 14895 89
imp 14896 89
imp 14891 14897
imp 14898 89
imp 14899 89
imp 4979 14900
imp 14901 89
imp 14902 89
imp 265 14903
imp 14904 89
imp 14905 89
all 14906
imp 14907 89
imp 14908 89
all 14909
imp 14910 89
imp 5007 119
imp 14911 14912
all 14913
all 14914
imp 1210 14915
all 14916
= 323 252
imp 14918 89
all 14919
imp 14920 89
+ 257 142
= 17 14922
imp 14923 89
all 14924
imp 14925 89
imp 14926 89
imp 14921 14927
imp 14928 89
imp 14929 89
imp 4951 14930
imp 14931 89
imp 14932 89
imp 265 14933
imp 14934 89
imp 14935 89
all 14936
imp 14937 89
imp 14938 89
all 14939
imp 14940 89
imp 4962 119
imp 14941 14942
all 14943
all 14944
ind 1210
imp 14244 1113
spec 1115 17 2910
spec 14947 1 14948
mp 4962 14949 2910
subst 1047 1 51 14950 4259
spec 14947 5 14948
mp 14941 14952 2910
subst 1931 51 1 14951 14953
intro 14954
intro 14955
gen 14956
gen 14957
mp 14945 14946 14958
= 17 5008
imp 14960 89
imp 4508 14961
imp 14962 89
imp 14963 89
all 14964
imp 13241 963
all 14966
all 14967
= 769 13249
imp 14969 89
all 14970
imp 14971 89
+ 13254 127
= 17 14973
imp 14974 89
all 14975
imp 14976 89
imp 14977 89
imp 14972 14978
imp 14979 89
imp 14980 89
imp 14968 14981
imp 14982 89
imp 14983 89
imp 265 14984
imp 14985 89
imp 14986 89
all 14987
imp 14988 89
imp 14989 89
all 14990
imp 14991 89
imp 1403 5033
imp 14993 89
imp 14994 89
all 14995
imp 14996 89
imp 14992 14997
imp 897 1346
all 14999
all 15000
imp 15001 1129
imp 15002 89
imp 15003 89
imp 265 15004
imp 15005 89
imp 15006 89
all 15007
imp 15008 89
imp 15009 89
all 15010
imp 15011 89
imp 1632 14401
imp 15013 89
imp 15014 89
all 15015
imp 15016 89
imp 15012 15017
all 15018
spec 1181 127 2910
spec 15019 17 15020
spec 14998 5 15021
mp 14911 15022 2910
= 17 5031
imp 15024 89
imp 1403 15025
imp 15026 89
imp 15027 89
all 15028
= 323 13249
imp 15030 89
all 15031
imp 15032 89
+ 13254 142
= 17 15034
imp 15035 89
all 15036
imp 15037 89
imp 15038 89
imp 15033 15039
imp 15040 89
imp 15041 89
imp 14968 15042
imp 15043 89
imp 15044 89
imp 265 15045
imp 15046 89
imp 15047 89
all 15048
imp 15049 89
imp 15050 89
all 15051
imp 15052 89
imp 13286 1346
all 15054
all 15055
= 769 13295
imp 15057 89
all 15058
imp 15059 89
+ 13300 127
= 17 15061
imp 15062 89
all 15063
imp 15064 89
imp 15065 89
imp 15060 15066
imp 15067 89
imp 15068 89
imp 15056 15069
imp 15070 89
imp 15071 89
imp 265 15072
imp 15073 89
imp 15074 89
all 15075
imp 15076 89
imp 15077 89
all 15078
imp 15079 89
imp 13148 14401
imp 15081 89
imp 15082 89
all 15083
imp 15084 89
imp 15080 15085
spec 14430 127 14431
spec 15086 5 15087
mp 15053 15088 2910
= 10608 1
mp 15024 2910 2910
intro 15091
intro 15092
mp 15026 2910 15093
intro 15094
dne 15095
subst 1705 17 5031 15096 4772
= 10608 5903
imp 1375 12981
imp 15099 89
imp 15100 89
imp 265 15101
imp 15102 89
imp 15103 89
all 15104
imp 15105 89
imp 15106 89
all 15107
imp 15108 89
= 4312 2518
imp 15110 89
all 15111
imp 15112 89
+ 2523 285
= 17 15114
imp 15115 89
all 15116
imp 15117 89
imp 15118 89
imp 15113 15119
imp 15120 89
imp 15121 89
imp 13137 15122
imp 15123 89
imp 15124 89
imp 265 15125
imp 15126 89
imp 15127 89
all 15128
imp 15129 89
imp 15130 89
all 15131
imp 15132 89
imp 13148 1931
imp 15133 15134
imp 13323 13942
imp 15136 89
imp 15137 89
imp 265 15138
imp 15139 89
imp 15140 89
all 15141
imp 15142 89
imp 15143 89
all 15144
imp 15145 89
imp 13334 119
imp 15146 15147
all 15148
spec 15149 5 2910
spec 15135 1 15150
= 127 286
imp 15152 89
imp 15109 15153
mp 15109 2910 2910
intro 15155
intro 15156
mp 15154 2910 15157
intro 15158
dne 15159
mp 15109 15151 15160
mp 1403 2910 2910
intro 15162
intro 15163
mp 15026 2910 15164
intro 15165
dne 15166
mp 1403 15161 15167
refl 286
law 15169
subst 15098 5 1 15168 15170
subst 15090 5031 17 15097 15171
mp 15152 2910 2910
intro 15173
intro 15174
mp 15154 2910 15175
intro 15176
dne 15177
subst 3135 286 17 15172 15178
mp 6391 2910 15179
intro 15180
gen 15181
mp 15029 15089 15182
intro 15183
dne 15184
mp 37 2910 15185
intro 15186
gen 15187
mp 14965 15023 15188
intro 15189
dne 15190
intro 15191
intro 15192
gen 15193
gen 15194
intro 15195
gen 15196
mp 14917 14959 15197
gen 15198
mp 1212 14887 15199
intro 15200
imp 14965 89
= 127 5031
imp 15203 89
imp 1403 15204
imp 15205 89
imp 15206 89
all 15207
imp 15208 89
* 667 17
s 15210
= 7 15211
imp 15212 89
all 15213
imp 15214 89
* 1 15211
+ 15216 5
= 127 15217
imp 15218 89
all 15219
imp 15220 89
imp 15221 89
imp 15215 15222
imp 15223 89
imp 15224 89
all 15225
= 285 277
imp 15227 89
all 15228
imp 15229 89
imp 15230 89
imp 275 15231
imp 15232 89
imp 15233 89
all 15234
imp 15235 89
all 15236
spec 449 5 2910
spec 15237 1 15238
spec 447 127 15239
= 142 5903
imp 15241 89
imp 13148 15242
imp 15243 89
imp 15244 89
all 15245
imp 15246 89
spec 15245 1 2910
= 142 258
imp 15249 89
all 15250
imp 15251 89
imp 15252 89
imp 256 15253
imp 15254 89
= 621 277
imp 15256 89
all 15257
imp 15258 89
imp 15259 89
imp 275 15260
imp 15261 89
= 621 955
imp 15263 89
all 15264
imp 15265 89
imp 15266 89
imp 954 15267
imp 15268 89
imp 15262 15269
imp 1277 15270
all 15271
all 15272
= 184 1282
imp 15274 89
all 15275
imp 15276 89
+ 1287 17
= 142 15278
imp 15279 89
all 15280
imp 15281 89
imp 15282 89
imp 15277 15283
imp 15284 89
imp 15285 89
imp 15273 15286
imp 15287 89
imp 15288 89
imp 15255 15289
imp 15290 89
imp 15291 89
all 15292
imp 15293 89
spec 1401 17 2910
* 51 17
s 15296
= 250 15297
imp 15298 89
all 15299
imp 15300 89
* 1 15297
+ 15302 51
= 127 15303
imp 15304 89
all 15305
imp 15306 89
imp 15307 89
imp 15301 15308
imp 15309 89
* 289 142
s 15311
= 1143 15312
imp 15313 89
all 15314
imp 15315 89
* 1 15312
+ 15317 1141
= 285 15318
imp 15319 89
all 15320
imp 15321 89
imp 15322 89
imp 15316 15323
imp 15324 89
imp 851 15325
imp 947 15326
all 15327
all 15328
imp 15329 15225
imp 15330 89
imp 15331 89
imp 15310 15332
imp 15333 89
spec 15292 5 2910
mp 15310 2910 2910
= 769 2516
imp 15337 89
all 15338
imp 15339 89
= 7 493
imp 15341 89
all 15342
imp 15343 89
* 1 493
+ 15345 5
= 621 15346
imp 15347 89
all 15348
imp 15349 89
imp 15350 89
imp 15344 15351
imp 15352 89
s 412
* 15354 285
s 15355
= 950 15356
imp 15357 89
all 15358
imp 15359 89
* 1 15356
+ 15361 948
= 621 15362
imp 15363 89
all 15364
imp 15365 89
imp 15366 89
imp 15360 15367
imp 15368 89
imp 15353 15369
imp 15340 15370
* 289 621
s 15372
= 1333 15373
imp 15374 89
all 15375
imp 15376 89
* 1 15373
+ 15378 1331
= 628 15379
imp 15380 89
all 15381
imp 15382 89
imp 15383 89
imp 15377 15384
imp 15385 89
imp 637 15386
imp 13286 15387
all 15388
spec 15389 5 2910
spec 15371 1 15390
= 2143 1376
imp 15392 89
all 15393
imp 15394 89
= 2804 5
imp 15396 89
all 15397
imp 15398 89
imp 15399 9086
imp 6446 15400
= 323 17
imp 15402 89
all 15403
imp 15404 89
imp 123 9776
imp 15405 15406
all 15407
spec 140 6 2910
spec 15408 621 15409
spec 15401 893 15410
mp 947 15411 2910
spec 117 621 2910
mp 15395 15412 15413
mp 4976 15391 15414
mp 851 15415 2910
intro 15416
intro 15417
gen 15418
gen 15419
mp 15329 2910 15420
mp 15224 15421 2910
intro 15422
mp 15331 15336 15423
intro 15424
mp 15334 15335 15425
intro 15426
mp 15294 15295 15427
intro 15428
mp 1403 2910 15429
* 4980 17
s 15431
= 1072 15432
imp 15433 89
all 15434
imp 15435 89
* 1 15432
+ 15437 1070
= 127 15438
imp 15439 89
all 15440
imp 15441 89
imp 15442 89
imp 15436 15443
imp 15444 89
= 323 15432
imp 15446 89
all 15447
imp 15448 89
+ 15437 142
= 127 15450
imp 15451 89
all 15452
imp 15453 89
imp 15454 89
imp 15449 15455
imp 15456 89
* 13247 127
s 15458
= 4312 15459
imp 15460 89
all 15461
imp 15462 89
* 1 15459
+ 15464 285
= 142 15465
imp 15466 89
all 15467
imp 15468 89
imp 15469 89
imp 15463 15470
imp 15471 89
= 7 15459
imp 15473 89
all 15474
imp 15475 89
+ 15464 5
= 142 15477
imp 15478 89
all 15479
imp 15480 89
imp 15481 89
imp 15476 15482
imp 15483 89
imp 15484 3135
imp 15472 15485
* 13293 142
s 15487
= 184 15488
imp 15489 89
all 15490
imp 15491 89
* 1 15488
+ 15493 17
= 285 15494
imp 15495 89
all 15496
imp 15497 89
imp 15498 89
imp 15492 15499
imp 15500 89
= 7 15488
imp 15502 89
all 15503
imp 15504 89
+ 15493 5
= 285 15506
imp 15507 89
all 15508
imp 15509 89
imp 15510 89
imp 15505 15511
imp 15512 89
imp 15513 119
imp 15501 15514
all 15515
= 184 493
imp 15517 89
all 15518
imp 15519 89
+ 15345 17
= 621 15521
imp 15522 89
all 15523
imp 15524 89
imp 15525 89
imp 15520 15526
imp 15527 89
imp 15353 119
imp 15528 15529
all 15530
all 15531
= 628 571
imp 15533 89
all 15534
imp 15535 89
imp 15536 89
imp 569 15537
imp 15538 89
= 628 721
imp 15540 89
all 15541
imp 15542 89
imp 15543 89
imp 720 15544
imp 15545 89
imp 15546 119
imp 15539 15547
all 15548
all 15549
all 15550
spec 734 17 2910
spec 15551 5 15552
spec 15532 322 15553
spec 15516 127 15554
spec 15486 5031 15555
mp 15457 15556 2910
= 4312 667
imp 15558 89
all 15559
imp 15560 89
= 9911 893
imp 15562 89
all 15563
imp 15564 89
* 893 127
s 15566
= 7 15567
imp 15568 89
all 15569
imp 15570 89
* 1 15567
+ 15572 5
= 142 15573
imp 15574 89
all 15575
imp 15576 89
imp 15577 89
imp 15571 15578
imp 15579 89
= 864 15459
imp 15581 89
all 15582
imp 15583 89
+ 15464 862
= 142 15585
imp 15586 89
all 15587
imp 15588 89
imp 15589 89
imp 15584 15590
imp 15591 89
imp 15580 15592
imp 15565 15593
imp 4976 15326
all 15595
spec 15596 142 2910
spec 15594 1 15597
spec 107 322 2910
mp 15561 15598 15599
mp 15224 15600 2910
mp 15445 15557 15601
mp 15203 15430 15602
intro 15603
mp 15206 15248 15604
intro 15605
mp 15247 2910 15606
intro 15607
gen 15608
mp 15226 15240 15609
intro 15610
dne 15611
intro 15612
mp 1128 2910 2910
intro 15614
intro 15615
mp 1130 2910 15616
intro 15617
dne 15618
mp 1128 15613 15619
intro 15620
mp 900 2910 2910
intro 15622
intro 15623
mp 1130 2910 15624
intro 15625
dne 15626
mp 900 15621 15627
intro 15628
mp 1131 2910 2910
intro 15630
intro 15631
mp 1133 2910 15632
intro 15633
dne 15634
mp 1131 15629 15635
intro 15636
mp 265 2910 2910
intro 15638
intro 15639
mp 1133 2910 15640
intro 15641
dne 15642
mp 265 15637 15643
intro 15644
mp 1134 15645 2910
mp 15209 2910 15646
intro 15647
gen 15648
mp 1136 2910 15649
intro 15650
dne 15651
mp 15202 2910 15652
intro 15653
gen 15654
mp 1139 2910 15655
intro 15656
dne 15657
intro 15658
gen 15659
gen 15660
gen 15661
mp 1182 15201 15662
intro 15663
= 5 51
= 323 15297
imp 15666 89
all 15667
imp 15668 89
+ 15302 142
= 127 15670
imp 15671 89
all 15672
imp 15673 89
imp 15674 89
imp 15669 15675
imp 15676 89
= 7 15297
imp 15678 89
all 15679
imp 15680 89
+ 15302 5
= 127 15682
imp 15683 89
all 15684
imp 15685 89
imp 15686 89
imp 15681 15687
imp 15688 89
imp 15689 2651
imp 15677 15690
* 51 127
s 15692
= 184 15693
imp 15694 89
all 15695
imp 15696 89
* 1 15693
+ 15698 17
= 142 15699
imp 15700 89
all 15701
imp 15702 89
imp 15703 89
imp 15697 15704
imp 15705 89
= 7 15693
imp 15707 89
all 15708
imp 15709 89
+ 15698 5
= 142 15711
imp 15712 89
all 15713
imp 15714 89
imp 15715 89
imp 15710 15716
imp 15717 89
imp 15718 119
imp 15706 15719
all 15720
= 621 571
imp 15722 89
all 15723
imp 15724 89
imp 15725 89
imp 569 15726
imp 15727 89
= 621 721
imp 15729 89
all 15730
imp 15731 89
imp 15732 89
imp 720 15733
imp 15734 89
imp 15735 119
imp 15728 15736
all 15737
all 15738
all 15739
spec 734 5 2910
spec 15740 1 15741
spec 732 0 15742
spec 15721 17 15743
spec 15691 51 15744
mp 1100 15745 2910
mp 265 15746 2910
intro 15747
mp 1100 2910 2910
intro 15749
intro 15750
mp 1102 2910 15751
intro 15752
dne 15753
mp 1100 15748 15754
intro 15755
mp 1088 2910 2910
intro 15757
intro 15758
mp 1102 2910 15759
intro 15760
dne 15761
mp 1088 15756 15762
intro 15763
mp 1103 2910 2910
intro 15765
intro 15766
mp 1105 2910 15767
intro 15768
dne 15769
mp 1103 15764 15770
intro 15771
mp 1105 2910 15640
intro 15773
dne 15774
mp 265 15772 15775
intro 15776
mp 1106 15777 2910
mp 4763 2910 15778
intro 15779
gen 15780
mp 1108 2910 15781
intro 15782
dne 15783
mp 15665 2910 15784
intro 15785
gen 15786
mp 1111 2910 15787
intro 15788
dne 15789
intro 15790
gen 15791
gen 15792
mp 1116 15664 15793
intro 15794
= 7962 17
spec 11477 59 2910
* 285 69
= 15798 1
* 8748 5
= 15800 1
= 15800 64
refl 7961
law 15803
subst 15802 1822 127 2910 15804
subst 15801 370 17 2910 15805
= 1 15800
* 285 70
= 8749 15808
* 6430 1
* 621 59
= 15810 15811
all 15812
spec 86 142 2910
spec 15813 5 15814
spec 15809 1 15815
subst 15807 7961 7962 15816 15804
subst 15799 7961 17 15806 15817
mp 15796 15797 15818
intro 15819
mp 11479 2910 15820
intro 15821
gen 15822
mp 373 2910 15823
intro 15824
dne 15825
mp 11445 2910 15826
intro 15827
gen 15828
mp 373 2910 15829
intro 15830
dne 15831
intro 15832
intro 15833
gen 15834
gen 15835
gen 15836
mp 1069 15795 15837
intro 15838
imp 1140 89
all 15840
imp 15841 89
imp 1054 15842
all 15843
imp 1112 89
all 15845
imp 15846 89
ind 1054
spec 15845 51 2910
mp 320 15849 4470
intro 15850
mp 15847 15848 15851
imp 5007 89
all 15853
imp 15854 89
spec 15853 1459 2910
s 8594
+ 15857 1
= 15858 4982
imp 15859 89
all 15860
imp 15861 89
+ 4987 8594
= 17 15863
imp 15864 89
all 15865
imp 15866 89
imp 15867 89
imp 15862 15868
imp 15869 89
imp 15870 89
imp 4979 15871
imp 15872 89
imp 15873 89
imp 265 15874
imp 15875 89
imp 15876 89
all 15877
imp 15878 89
imp 15879 89
all 15880
imp 15881 89
imp 1170 15882
s 10671
+ 15884 1
= 15885 906
imp 15886 89
all 15887
imp 15888 89
+ 911 10671
= 17 15890
imp 15891 89
all 15892
imp 15893 89
imp 15894 89
imp 15889 15895
imp 15896 89
imp 15897 89
imp 5019 15898
imp 15899 89
imp 15900 89
imp 265 15901
imp 15902 89
imp 15903 89
all 15904
imp 15905 89
imp 15906 89
all 15907
imp 15908 89
imp 1226 15909
all 15910
spec 934 17 2910
spec 15911 5 15912
spec 15883 1 15913
mp 892 15914 2910
mp 931 15856 15915
intro 15916
mp 15855 2910 15917
intro 15918
gen 15919
mp 1053 2910 15920
intro 15921
dne 15922
intro 15923
gen 15924
mp 15844 15852 15925
gen 15926
mp 1056 15839 15927
intro 15928
= 13 42
imp 15930 1968
spec 46 1 2910
spec 45 5 15932
spec 15931 17 15933
mp 1037 2910 2910
intro 15935
intro 15936
mp 1045 2910 15937
intro 15938
dne 15939
= 18 18
spec 1033 5 2910
refl 18
law 15943
mp 15941 15942 15944
intro 15945
mp 1035 15940 15946
mp 1036 15934 15947
intro 15948
gen 15949
gen 15950
gen 15951
mp 1051 15929 15952
intro 15953
imp 2734 89
all 15955
imp 15956 89
spec 1029 5 2910
spec 15957 1 15958
imp 1360 4339
imp 15960 89
imp 15961 89
all 15962
imp 15963 89
imp 1467 1368
imp 1329 15965
imp 15966 89
imp 15964 15967
imp 15968 89
imp 15969 89
imp 4337 15970
imp 15971 89
imp 15972 89
imp 2715 15973
imp 15974 89
imp 15975 89
all 15976
imp 15977 89
imp 15978 89
all 15979
imp 15980 89
imp 1667 89
all 15982
imp 15983 89
imp 1458 4339
imp 15985 89
imp 15986 89
all 15987
imp 15988 89
imp 15989 15967
imp 15990 89
imp 15991 89
imp 1431 15992
imp 15993 89
imp 15994 89
imp 1429 15995
imp 15996 89
imp 15997 89
all 15998
imp 15999 89
spec 15982 5 2910
spec 15998 1 2910
mp 1022 16002 2910
intro 16003
mp 16000 16001 16004
intro 16005
mp 15984 2910 16006
intro 16007
gen 16008
mp 1024 2910 16009
intro 16010
dne 16011
mp 15981 2910 16012
intro 16013
gen 16014
mp 1027 15959 16015
intro 16016
dne 16017
gen 16018
gen 16019
mp 1030 15954 16020
intro 16021
imp 349 15957
all 16023
all 16024
= 7 6
imp 16026 89
all 16027
imp 16028 89
imp 11979 15957
imp 4407 89
all 16031
imp 16032 89
imp 349 16033
all 16034
spec 16035 208 2910
spec 16030 1 16036
spec 107 208 2910
mp 16029 16037 16038
gen 16039
intro 16040
all 16030
imp 16024 16042
all 16043
= 7 0
imp 16045 89
all 16046
imp 16047 89
imp 16048 1028
all 16049
ind 16024
spec 196 1 2910
imp 112 201
imp 269 16053
spec 9089 0 9090
spec 16054 1 16055
mp 16048 16056 2910
mp 112 16057 4899
mp 195 16052 16058
intro 16059
dne 16060
intro 16061
gen 16062
mp 16050 16051 16063
imp 1512 89
imp 939 1514
imp 14336 5939
imp 16067 89
imp 16068 89
all 16069
imp 16070 89
imp 2322 1011
imp 1004 16072
imp 16073 89
imp 16071 16074
imp 16075 89
imp 16076 89
imp 6185 16077
imp 16078 89
imp 16079 89
imp 16066 16080
imp 16081 89
imp 16082 89
all 16083
imp 16084 89
spec 15955 0 2910
imp 1512 1514
= 64 5
imp 16088 89
imp 14244 16089
imp 16090 89
imp 16091 89
all 16092
imp 16093 89
imp 207 1528
imp 1526 16095
imp 16096 89
imp 16094 16097
imp 16098 89
imp 16099 89
imp 10093 16100
imp 16101 89
imp 16102 89
imp 16087 16103
imp 16104 89
spec 16083 1 2910
mp 16087 2910 6255
imp 4951 309
imp 16108 89
imp 16109 89
imp 265 16110
imp 16111 89
imp 16112 89
all 16113
imp 16114 89
imp 16115 89
all 16116
imp 16117 89
imp 56 89
imp 16118 16119
imp 16120 89
spec 16092 51 2910
spec 320 17 2910
mp 16118 2910 16123
mp 56 16124 4438
intro 16125
mp 16121 16122 16126
intro 16127
mp 16094 2910 16128
mp 16096 16129 12075
intro 16130
mp 16099 10107 16131
intro 16132
mp 16102 16107 16133
intro 16134
mp 16105 16106 16135
intro 16136
mp 16085 16086 16137
intro 16138
mp 15957 2910 16139
intro 16140
imp 4494 89
all 16142
imp 16143 89
imp 4587 89
all 16145
imp 16146 89
imp 16147 89
all 16148
imp 16149 89
imp 532 16150
spec 16151 1 2910
+ 252 1
= 16153 17
imp 16154 89
all 16155
imp 16156 89
= 7 252
imp 16158 89
all 16159
imp 16160 89
= 184 15297
imp 16162 89
all 16163
imp 16164 89
+ 15297 1
= 16166 5
imp 16167 89
all 16168
imp 16169 89
imp 16170 201
imp 16165 16171
s 55
spec 9089 16173 9090
spec 16172 5 16174
= 208 16173
= 6 1
imp 16177 201
spec 125 208 2910
spec 16178 16173 16179
= 1 252
= 252 1
+ 1 51
spec 15 1 2910
spec 14 51 16184
+ 5 51
= 1 16186
= 16186 1
s 5915
s 10532
= 16190 208
add0 1
law 16192
refl 16189
law 16194
subst 16191 5915 1 16193 16195
addS 1 0
law 16197
subst 16188 16189 208 16196 16198
refl 16183
law 16200
subst 16187 16183 208 16199 16201
= 252 208
refl 16173
law 16204
subst 16203 55 1 4438 16205
subst 16182 208 16183 16202 16206
subst 16182 16183 328 16185 16207
subst 16181 16173 328 16208 16205
subst 16177 16183 328 16185 16202
subst 16177 328 16173 16209 16210
mp 16176 16180 16211
mp 16161 16175 16212
= 1926 17
imp 16214 89
all 16215
imp 16216 89
= 16153 1822
imp 16218 89
all 16219
imp 16220 89
= 16166 8748
imp 16222 89
all 16223
imp 16224 89
= 9487 5
imp 16226 89
all 16227
imp 16228 89
imp 16229 16170
imp 16225 16230
+ 15693 1
= 16232 17
imp 16233 89
all 16234
imp 16235 89
= 16232 5
imp 16237 89
all 16238
imp 16239 89
imp 123 16240
imp 16236 16241
all 16242
spec 140 16173 2910
spec 16243 370 16244
spec 16231 5 16245
= 16166 1790
imp 16247 89
all 16248
imp 16249 89
imp 123 16250
imp 332 16251
imp 1329 16252
= 16166 6430
imp 16254 89
all 16255
imp 16256 89
imp 123 16257
imp 332 16258
imp 1598 16259
all 16260
= 16166 163
imp 16262 89
all 16263
imp 16264 89
imp 123 16265
imp 332 16266
imp 1526 16267
all 16268
all 16269
spec 344 51 2910
spec 16270 127 16271
spec 16261 1 16272
spec 16253 1 16273
imp 939 89
imp 4881 89
imp 16276 1925
spec 351 127 2910
spec 16277 51 16278
mp 16275 16279 2910
mp 1004 16274 16280
= 1006 0
mul0 127
law 16283
subst 16282 0 1 4744 16284
subst 1931 370 0 16285 8811
mp 940 2910 16286
intro 16287
mp 206 16288 4903
intro 16289
mp 4716 4900 16290
mp 361 16281 16291
spec 107 1 2910
mp 107 16292 16293
mp 16221 16246 16294
imp 11399 16229
spec 125 370 2910
spec 16296 5 16297
mp 1061 16298 2910
mp 16217 16295 16299
mp 16157 16213 16300
mp 349 16152 16301
imp 2397 89
all 16303
imp 16304 89
imp 4567 89
all 16306
imp 16307 89
imp 2887 2630
imp 16309 89
imp 16310 89
all 16311
imp 16312 89
imp 16313 2639
imp 16314 89
imp 16315 89
imp 12157 16316
imp 16317 89
imp 16318 89
imp 2873 16319
imp 16320 89
imp 16321 89
all 16322
imp 16323 89
imp 16324 89
all 16325
imp 16326 89
= 412 0
imp 2808 16328
imp 2141 16328
imp 13286 2827
all 16331
all 16332
imp 16333 15069
imp 16334 89
imp 16335 89
imp 265 16336
imp 16337 89
imp 16338 89
all 16339
imp 16340 89
imp 16341 89
all 16342
imp 16343 89
imp 16344 2347
imp 16345 89
imp 16346 89
all 16347
imp 16348 89
imp 16349 2976
imp 16350 89
imp 16351 89
imp 16330 16352
imp 16353 89
imp 16354 89
imp 16329 16355
imp 16356 89
imp 16357 89
all 16358
imp 16359 89
spec 16325 183 2910
= 183 0
imp 2147 16362
imp 1555 16362
imp 13241 2166
all 16365
all 16366
imp 16367 14981
imp 16368 89
imp 16369 89
imp 265 16370
imp 16371 89
imp 16372 89
all 16373
imp 16374 89
imp 16375 89
all 16376
imp 16377 89
= 1459 285
imp 16379 89
imp 16378 16380
imp 16381 89
imp 16382 89
all 16383
imp 16384 89
imp 1599 2193
imp 2129 16386
imp 16387 89
imp 16385 16388
imp 16389 89
imp 16390 89
imp 16364 16391
imp 16392 89
imp 16393 89
imp 16363 16394
imp 16395 89
spec 16358 5 2910
mp 2147 2910 2910
intro 16398
dne 16399
intro 16400
mp 16363 2910 16401
mp 1555 2910 2910
intro 16403
dne 16404
intro 16405
mp 16364 2910 16406
imp 4976 1573
all 16408
all 16409
= 14761 4982
imp 16411 89
all 16412
imp 16413 89
+ 4987 11102
= 17 16415
imp 16416 89
all 16417
imp 16418 89
imp 16419 89
imp 16414 16420
imp 16421 89
imp 16422 89
imp 16410 16423
imp 16424 89
imp 16425 89
imp 265 16426
imp 16427 89
imp 16428 89
all 16429
imp 16430 89
imp 16431 89
all 16432
imp 16433 89
* 5903 5
= 16435 142
imp 16436 89
imp 16434 16437
imp 16438 89
spec 16383 5903 2910
= 13485 13249
imp 16441 89
all 16442
imp 16443 89
+ 13254 13483
= 17 16445
imp 16446 89
all 16447
imp 16448 89
imp 16449 89
imp 16444 16450
imp 16451 89
imp 16452 89
imp 16367 16453
imp 16454 89
imp 16455 89
imp 265 16456
imp 16457 89
imp 16458 89
all 16459
imp 16460 89
imp 16461 89
all 16462
imp 16463 89
imp 2220 16464
spec 13556 17 13557
spec 16465 1 16466
mp 1632 16467 2910
mp 16434 2910 16468
* 862 17
= 16470 1
* 621 64
* 628 7904
= 16473 1
= 16473 2188
refl 16472
law 16476
subst 16475 64 127 2910 16477
subst 16474 7723 142 2910 16478
* 1 1070
= 1 16473
* 1 6430
* 5 10764
= 16483 59
refl 16482
law 16485
subst 16484 6430 1070 10767 16486
spec 10634 5 10635
* 1600 5
* 5741 17
= 16490 1459
refl 16489
law 16492
subst 16491 1600 5903 5908 16493
= 1 16490
spec 10646 5 10652
subst 16495 16489 16472 16496 16493
subst 16474 16489 16435 16494 16497
subst 16474 16435 16482 16488 16498
subst 16474 16482 16480 16487 16499
subst 16481 16472 16480 16500 16477
subst 16471 16482 16480 16487 16488
subst 16471 16480 16472 16501 16502
subst 16471 16472 142 16479 16503
mp 16436 16469 16504
intro 16505
mp 16439 16440 16506
intro 16507
mp 16385 2910 16508
= 2188 0
refl 127
law 16511
subst 4547 127 0 2910 16512
subst 16510 0 127 16513 5733
= 1 13901
refl 7723
law 16516
subst 16515 7723 142 2910 16517
subst 3338 7723 0 16514 16518
mp 1555 2910 16519
intro 16520
mp 1467 4249 16521
intro 16522
intro 16523
mp 16387 16509 16524
intro 16525
mp 16390 16407 16526
intro 16527
mp 16393 16402 16528
intro 16529
mp 16396 16397 16530
intro 16531
mp 16360 16361 16532
intro 16533
intro 16534
mp 994 2910 2910
intro 16536
intro 16537
mp 4389 2910 16538
intro 16539
dne 16540
mp 994 16535 16541
intro 16542
mp 1632 2910 2910
intro 16544
intro 16545
mp 4389 2910 16546
intro 16547
dne 16548
mp 1632 16543 16549
intro 16550
mp 4390 16551 2910
mp 16327 2910 16552
intro 16553
gen 16554
mp 4392 2910 16555
intro 16556
dne 16557
intro 16558
mp 4395 2910 2910
intro 16560
intro 16561
mp 4397 2910 16562
intro 16563
dne 16564
mp 4395 16559 16565
intro 16566
mp 4393 2910 2910
intro 16568
intro 16569
mp 4397 2910 16570
intro 16571
dne 16572
mp 4393 16567 16573
intro 16574
mp 4398 2910 2910
intro 16576
intro 16577
mp 4400 2910 16578
intro 16579
dne 16580
mp 4398 16575 16581
intro 16582
mp 4400 2910 6562
intro 16584
dne 16585
mp 943 16583 16586
intro 16587
mp 4401 2910 2910
intro 16589
intro 16590
mp 4403 2910 16591
intro 16592
dne 16593
mp 4401 16588 16594
intro 16595
mp 1617 2910 2910
intro 16597
intro 16598
mp 4403 2910 16599
intro 16600
dne 16601
mp 1617 16596 16602
intro 16603
mp 4404 16604 2910
mp 16308 2910 16605
intro 16606
gen 16607
mp 4406 2910 16608
intro 16609
dne 16610
mp 16305 2910 16611
intro 16612
gen 16613
mp 16032 16302 16614
intro 16615
dne 16616
mp 16144 2910 16617
intro 16618
gen 16619
mp 1063 2910 16620
intro 16621
dne 16622
mp 15957 2910 16623
intro 16624
mp 1528 16141 16625
intro 16626
dne 16627
mp 15957 2910 16628
intro 16629
mp 206 2910 2910
intro 16631
dne 16632
intro 16633
intro 16634
mp 16096 16129 16635
intro 16636
mp 16099 10107 16637
intro 16638
mp 16102 16107 16639
intro 16640
mp 16105 16106 16641
intro 16642
mp 16085 16086 16643
intro 16644
mp 15957 2910 16645
intro 16646
mp 207 16630 16647
intro 16648
dne 16649
mp 15957 2910 16650
intro 16651
intro 4713
mp 16096 16129 16653
intro 16654
mp 16099 10107 16655
intro 16656
mp 16102 16107 16657
intro 16658
mp 16105 16106 16659
intro 16660
mp 16085 16086 16661
intro 16662
mp 15957 2910 16663
intro 16664
mp 16065 16652 16665
intro 16666
dne 16667
intro 16668
imp 1884 16150
spec 16670 1 2910
imp 136 201
imp 844 16672
spec 9089 5 9090
spec 16673 17 16674
mp 349 16675 2910
= 769 6
imp 16677 89
all 16678
imp 16679 89
imp 16680 136
spec 247 5 2910
spec 16681 17 16682
mp 690 16683 2910
mp 488 16676 16684
mp 532 16671 16685
intro 16686
gen 16687
mp 16035 16669 16688
intro 16689
gen 16690
intro 16691
gen 16692
mp 16044 16064 16693
mp 16025 16041 16694
gen 16695
mp 1030 16022 16696
intro 16697
s 8608
+ 16699 1
= 16700 4982
imp 16701 89
all 16702
imp 16703 89
+ 4987 8608
= 17 16705
imp 16706 89
all 16707
imp 16708 89
imp 16709 89
imp 16704 16710
imp 16711 89
imp 16712 89
imp 4979 16713
imp 16714 89
imp 16715 89
imp 265 16716
imp 16717 89
imp 16718 89
all 16719
imp 16720 89
imp 16721 89
all 16722
imp 16723 89
s 8706
+ 16725 1
= 16726 13249
imp 16727 89
all 16728
imp 16729 89
+ 13254 8706
= 17 16731
imp 16732 89
all 16733
imp 16734 89
imp 16735 89
imp 16730 16736
imp 16737 89
imp 16738 89
imp 14968 16739
imp 16740 89
imp 16741 89
imp 265 16742
imp 16743 89
imp 16744 89
all 16745
imp 16746 89
imp 16747 89
all 16748
imp 16749 89
= 7 490
imp 16751 89
all 16752
imp 16753 89
* 1 490
+ 16755 5
= 621 16756
imp 16757 89
all 16758
imp 16759 89
imp 16760 89
imp 16754 16761
imp 16762 89
imp 16763 284
imp 13241 16764
all 16765
all 16766
imp 16767 89
imp 16738 16768
imp 16769 89
imp 16770 89
all 16771
imp 16772 89
imp 16773 89
all 16774
imp 637 284
imp 13286 16776
all 16777
all 16778
imp 16779 89
imp 15068 16780
imp 16781 89
imp 16782 89
all 16783
imp 16784 89
imp 16785 89
all 16786
imp 16787 89
= 827 796
imp 16789 89
all 16790
imp 16791 89
imp 16792 89
imp 793 16793
imp 16794 89
imp 16795 284
imp 787 16796
all 16797
all 16798
imp 16799 89
imp 783 16800
imp 16801 89
imp 16802 89
all 16803
imp 16804 89
imp 16805 89
all 16806
imp 16807 89
all 16808
all 16809
spec 819 5 2910
spec 16810 1 16811
spec 817 412 16812
spec 16788 2039 16813
* 621 794
s 16815
+ 16816 1
= 16817 13295
imp 16818 89
all 16819
imp 16820 89
+ 13300 16815
= 17 16822
imp 16823 89
all 16824
imp 16825 89
imp 16826 89
imp 16821 16827
imp 16828 89
imp 16829 89
imp 15056 16830
imp 16831 89
imp 16832 89
imp 265 16833
imp 16834 89
imp 16835 89
all 16836
imp 16837 89
imp 16838 89
all 16839
imp 16840 89
imp 13345 1573
all 16842
all 16843
* 628 827
s 16845
+ 16846 1
= 16847 13351
imp 16848 89
all 16849
imp 16850 89
+ 13356 16845
= 17 16852
imp 16853 89
all 16854
imp 16855 89
imp 16856 89
imp 16851 16857
imp 16858 89
imp 16859 89
imp 16844 16860
imp 16861 89
imp 16862 89
imp 265 16863
imp 16864 89
imp 16865 89
all 16866
imp 16867 89
imp 16868 89
all 16869
imp 16870 89
= 127 258
imp 16872 89
all 16873
imp 16874 89
imp 16875 89
imp 256 16876
imp 16877 89
= 285 1338
imp 16879 89
all 16880
imp 16881 89
imp 16882 89
imp 1337 16883
imp 16884 89
imp 15233 16885
imp 13286 16886
all 16887
all 16888
= 127 16822
imp 16890 89
all 16891
imp 16892 89
imp 16893 89
imp 16821 16894
imp 16895 89
imp 16896 89
imp 16889 16897
imp 16898 89
imp 16899 89
imp 16878 16900
imp 16901 89
imp 16902 89
all 16903
imp 16904 89
spec 16869 5 2910
spec 16903 1 2910
= 250 15693
imp 16908 89
all 16909
imp 16910 89
+ 15698 51
= 142 16912
imp 16913 89
all 16914
imp 16915 89
imp 16916 89
imp 16911 16917
imp 16918 89
= 328 893
imp 16920 89
all 16921
imp 16922 89
= 328 1376
imp 16924 89
all 16925
imp 16926 89
* 51 142
s 16928
= 7 16929
imp 16930 89
all 16931
imp 16932 89
* 1 16929
+ 16934 5
= 285 16935
imp 16936 89
all 16937
imp 16938 89
imp 16939 89
imp 16933 16940
imp 16941 89
imp 16942 15689
imp 16927 16943
spec 16766 0 2910
spec 16944 51 16945
spec 356 285 2910
mp 16923 16946 16947
mp 16919 16948 2910
mp 265 2910 16949
= 5 628
imp 16951 89
* 289 285
s 16953
= 950 16954
imp 16955 89
all 16956
imp 16957 89
* 1 16954
+ 16959 948
= 621 16960
imp 16961 89
all 16962
imp 16963 89
imp 16964 89
imp 16958 16965
imp 16966 89
+ 289 1
= 16968 2516
imp 16969 89
all 16970
imp 16971 89
+ 15354 1
= 16973 3041
imp 16974 89
all 16975
imp 16976 89
* 15354 621
s 16978
= 7 16979
imp 16980 89
all 16981
imp 16982 89
* 1 16979
+ 16984 5
= 628 16985
imp 16986 89
all 16987
imp 16988 89
imp 16989 89
imp 16983 16990
imp 16991 89
* 15354 142
s 16993
= 7 16994
imp 16995 89
all 16996
imp 16997 89
* 1 16994
+ 16999 5
= 285 17000
imp 17001 89
all 17002
imp 17003 89
imp 17004 89
imp 16998 17005
imp 17006 89
imp 16992 17007
imp 16977 17008
imp 803 16763
imp 13345 17010
all 17011
spec 17012 6 2910
spec 17009 10995 17013
= 16973 6
imp 17015 89
all 17016
imp 17017 89
imp 9086 17018
spec 190 6 2910
spec 17019 628 17020
mp 1277 17021 2910
mp 16972 17014 17022
* 412 621
s 17024
= 7 17025
imp 17026 89
all 17027
imp 17028 89
* 1 17025
+ 17030 5
= 628 17031
imp 17032 89
all 17033
imp 17034 89
imp 17035 89
imp 17029 17036
imp 17037 89
= 1333 16979
imp 17039 89
all 17040
imp 17041 89
+ 16984 1331
= 628 17043
imp 17044 89
all 17045
imp 17046 89
imp 17047 89
imp 17042 17048
imp 17049 89
imp 17038 17050
imp 6462 17051
* 289 628
s 17053
= 1560 17054
imp 17055 89
all 17056
imp 17057 89
* 1 17054
+ 17059 1558
= 794 17060
imp 17061 89
all 17062
imp 17063 89
imp 17064 89
imp 17058 17065
imp 17066 89
imp 803 17067
imp 2495 17068
all 17069
spec 17070 5 2910
spec 17052 1 17071
mp 1277 17072 2910
all 17012
imp 13402 837
all 17075
all 17076
= 769 3041
imp 17078 89
all 17079
imp 17080 89
imp 728 17038
imp 17081 17082
imp 17077 17083
s 2150
= 184 17085
imp 17086 89
all 17087
imp 17088 89
* 183 827
s 17090
= 7 17091
imp 17092 89
all 17093
imp 17094 89
* 1 17091
+ 17096 5
= 1330 17097
imp 17098 89
all 17099
imp 17100 89
imp 17101 89
imp 17095 17102
imp 17103 89
imp 17104 803
imp 17089 17105
all 17106
all 17107
imp 16763 803
imp 13345 17109
imp 17108 17110
all 17111
* 183 1330
s 17113
= 7 17114
imp 17115 89
all 17116
imp 17117 89
* 1 17114
+ 17119 5
= 1557 17120
imp 17121 89
all 17122
imp 17123 89
imp 17124 89
imp 17118 17125
imp 17126 89
imp 17127 836
imp 620 17128
all 17129
all 17130
imp 637 836
imp 844 17132
imp 17131 17133
all 17134
all 17135
* 183 1557
s 17137
= 7 17138
imp 17139 89
all 17140
imp 17141 89
* 1 17138
+ 17143 5
= 2150 17144
imp 17145 89
all 17146
imp 17147 89
imp 17148 89
imp 17142 17149
imp 17150 89
= 1330 630
imp 17152 89
all 17153
imp 17154 89
imp 17155 89
imp 627 17156
imp 17157 89
imp 17151 17158
imp 620 17159
all 17160
all 17161
= 794 747
imp 17163 89
all 17164
imp 17165 89
imp 17166 89
imp 745 17167
imp 17168 89
imp 17169 17104
imp 844 17170
imp 17162 17171
all 17172
all 17173
all 17174
* 183 2150
s 17176
= 7 17177
imp 17178 89
all 17179
imp 17180 89
* 1 17177
+ 17182 5
= 2811 17183
imp 17184 89
all 17185
imp 17186 89
imp 17187 89
imp 17181 17188
imp 17189 89
imp 17190 637
imp 620 17191
all 17192
all 17193
imp 851 17127
imp 844 17195
imp 17194 17196
all 17197
all 17198
all 17199
all 17200
= 2496 829
imp 17202 89
all 17203
imp 17204 89
imp 17205 89
imp 826 17206
imp 17207 89
imp 17208 637
imp 620 17209
all 17210
all 17211
= 2150 630
imp 17213 89
all 17214
imp 17215 89
imp 17216 89
imp 627 17217
imp 17218 89
imp 851 17219
imp 844 17220
imp 17212 17221
all 17222
all 17223
all 17224
all 17225
all 17226
spec 860 285 2910
spec 17227 142 17228
spec 17201 127 17229
spec 17175 17 17230
spec 17136 1376 17231
spec 17112 5 17232
spec 17084 1 17233
mp 17074 17234 2910
mp 13241 17235 2910
mp 284 17236 2910
mp 16763 17073 17237
mp 16967 17023 17238
intro 17239
= 25 794
imp 17241 89
all 17242
imp 17243 89
imp 1932 9086
imp 136 17245
spec 225 5 2910
spec 17246 628 17247
spec 16681 628 16682
mp 13241 17249 2910
mp 17244 17248 17250
mp 16952 17251 2910
mp 1277 17240 17252
mp 962 2910 17253
intro 17254
* 17 1330
s 17256
+ 17257 1
s 6
* 17259 142
s 17260
= 17258 17261
imp 17262 89
all 17263
imp 17264 89
* 1 17261
+ 17266 17256
= 285 17267
imp 17268 89
all 17269
imp 17270 89
imp 17271 89
imp 17265 17272
imp 17273 89
subst 1668 5 628 2910 4823
* 13406 142
s 17276
= 1333 17277
imp 17278 89
all 17279
imp 17280 89
* 1 17277
+ 17282 1331
= 285 17283
imp 17284 89
all 17285
imp 17286 89
imp 17287 89
imp 17281 17288
imp 17289 89
* 2516 127
s 17291
= 7 17292
imp 17293 89
all 17294
imp 17295 89
* 1 17292
+ 17297 5
= 142 17298
imp 17299 89
all 17300
imp 17301 89
imp 17302 89
imp 17296 17303
imp 17304 89
= 9924 17292
imp 17306 89
all 17307
imp 17308 89
+ 17297 628
= 142 17310
imp 17311 89
all 17312
imp 17313 89
imp 17314 89
imp 17309 17315
imp 17316 89
+ 2516 1
* 3041 142
s 17319
= 17318 17320
imp 17321 89
all 17322
imp 17323 89
* 1 17320
+ 17325 794
= 285 17326
imp 17327 89
all 17328
imp 17329 89
imp 17330 89
imp 17324 17331
imp 17332 89
= 7 17320
imp 17334 89
all 17335
imp 17336 89
+ 17325 5
= 285 17338
imp 17339 89
all 17340
imp 17341 89
imp 17342 89
imp 17337 17343
imp 17344 89
imp 17345 9957
imp 17333 17346
* 3194 285
s 17348
= 184 17349
imp 17350 89
all 17351
imp 17352 89
* 1 17349
+ 17354 17
= 621 17355
imp 17356 89
all 17357
imp 17358 89
imp 17359 89
imp 17353 17360
imp 17361 89
= 7 17349
imp 17363 89
all 17364
imp 17365 89
+ 17354 5
= 621 17367
imp 17368 89
all 17369
imp 17370 89
imp 17371 89
imp 17366 17372
imp 17373 89
imp 17374 119
imp 17362 17375
all 17376
= 184 17025
imp 17378 89
all 17379
imp 17380 89
+ 17030 17
= 628 17382
imp 17383 89
all 17384
imp 17385 89
imp 17386 89
imp 17381 17387
imp 17388 89
imp 17038 119
imp 17389 17390
all 17391
all 17392
= 794 571
imp 17394 89
all 17395
imp 17396 89
imp 17397 89
imp 569 17398
imp 17399 89
= 794 721
imp 17401 89
all 17402
imp 17403 89
imp 17404 89
imp 720 17405
imp 17406 89
imp 17407 119
imp 17400 17408
all 17409
all 17410
all 17411
spec 734 127 2910
spec 17412 17 17413
spec 17393 628 17414
spec 17377 621 17415
spec 17347 1 17416
* 2516 285
s 17418
= 9924 17419
imp 17420 89
all 17421
imp 17422 89
* 1 17419
+ 17424 628
= 621 17425
imp 17426 89
all 17427
imp 17428 89
imp 17429 89
imp 17423 17430
imp 17431 89
= 17318 2516
imp 17433 89
all 17434
imp 17435 89
+ 3041 1
= 17437 3041
imp 17438 89
all 17439
imp 17440 89
* 3041 621
s 17442
= 7 17443
imp 17444 89
all 17445
imp 17446 89
* 1 17443
+ 17448 5
= 628 17449
imp 17450 89
all 17451
imp 17452 89
imp 17453 89
imp 17447 17454
imp 17455 89
imp 17456 17345
imp 17441 17457
spec 17012 628 2910
spec 17458 621 17459
spec 107 1376 2910
mp 17436 17460 17461
mp 17432 17462 2910
mp 17317 17417 17463
= 184 534
imp 17465 89
all 17466
imp 17467 89
* 1 534
+ 17469 17
= 285 17470
imp 17471 89
all 17472
imp 17473 89
imp 17474 89
imp 17468 17475
imp 17476 89
subst 17477 5 628 2910 2910
mp 17305 17464 17478
subst 17290 621 1 17479 2910
subst 17274 628 5 17275 17480
mp 962 2910 17481
intro 17482
mp 16952 17255 17483
intro 17484
dne 17485
intro 17486
intro 17487
gen 17488
gen 17489
mp 14968 2910 17490
mp 16738 17491 2910
intro 17492
mp 16741 16950 17493
intro 17494
mp 16744 16907 17495
intro 17496
mp 16905 16906 17497
intro 17498
intro 17499
mp 16767 2910 2910
intro 17501
intro 17502
mp 16769 2910 17503
intro 17504
dne 17505
mp 16767 17500 17506
intro 17507
mp 16738 2910 2910
intro 17509
intro 17510
mp 16769 2910 17511
intro 17512
dne 17513
mp 16738 17508 17514
intro 17515
mp 16770 17516 2910
mp 16871 2910 17517
intro 17518
gen 17519
mp 16772 2910 17520
intro 17521
dne 17522
mp 16841 2910 17523
intro 17524
gen 17525
mp 16775 16814 17526
intro 17527
dne 17528
intro 17529
mp 783 2910 2910
intro 17531
intro 17532
mp 882 2910 17533
intro 17534
dne 17535
mp 783 17530 17536
intro 17537
mp 880 2910 2910
intro 17539
intro 17540
mp 882 2910 17541
intro 17542
dne 17543
mp 880 17538 17544
intro 17545
mp 883 2910 2910
intro 17547
intro 17548
mp 885 2910 17549
intro 17550
dne 17551
mp 883 17546 17552
intro 17553
mp 885 2910 15640
intro 17555
dne 17556
mp 265 17554 17557
intro 17558
mp 886 17559 2910
mp 16750 2910 17560
intro 17561
gen 17562
mp 888 2910 17563
intro 17564
dne 17565
mp 16724 2910 17566
intro 17567
gen 17568
mp 891 2910 17569
intro 17570
dne 17571
intro 17572
gen 17573
gen 17574
gen 17575
mp 935 16698 17576
intro 17577
* 412 628
s 17579
= 7 17580
imp 17581 89
all 17582
imp 17583 89
* 1 17580
+ 17585 5
= 794 17586
imp 17587 89
all 17588
imp 17589 89
imp 17590 89
imp 17584 17591
imp 17592 89
imp 17593 89
all 17594
imp 836 89
all 17596
imp 17597 89
= 1330 277
imp 17599 89
all 17600
imp 17601 89
imp 17602 89
imp 275 17603
imp 17604 89
imp 17605 89
all 17606
imp 17607 89
all 17608
spec 449 621 2910
spec 17609 285 17610
spec 17598 5 17611
= 184 17580
imp 17613 89
all 17614
imp 17615 89
+ 17585 17
= 794 17617
imp 17618 89
all 17619
imp 17620 89
imp 17621 89
imp 17616 17622
imp 17623 89
* 322 794
s 17625
= 7 17626
imp 17627 89
all 17628
imp 17629 89
* 1 17626
+ 17631 5
= 827 17632
imp 17633 89
all 17634
imp 17635 89
imp 17636 89
imp 17630 17637
imp 17638 89
* 322 621
s 17640
= 184 17641
imp 17642 89
all 17643
imp 17644 89
* 1 17641
+ 17646 17
= 628 17647
imp 17648 89
all 17649
imp 17650 89
imp 17651 89
imp 17645 17652
imp 17653 89
= 7 17641
imp 17655 89
all 17656
imp 17657 89
+ 17646 5
= 628 17659
imp 17660 89
all 17661
imp 17662 89
imp 17663 89
imp 17658 17664
imp 17665 89
imp 17666 119
imp 17654 17667
* 667 628
s 17669
= 184 17670
imp 17671 89
all 17672
imp 17673 89
* 1 17670
+ 17675 17
= 794 17676
imp 17677 89
all 17678
imp 17679 89
imp 17680 89
imp 17674 17681
imp 17682 89
= 7 17670
imp 17684 89
all 17685
imp 17686 89
+ 17675 5
= 794 17688
imp 17689 89
all 17690
imp 17691 89
imp 17692 89
imp 17687 17693
imp 17694 89
imp 17695 119
imp 17683 17696
all 17697
* 412 794
s 17699
= 184 17700
imp 17701 89
all 17702
imp 17703 89
* 1 17700
+ 17705 17
= 827 17706
imp 17707 89
all 17708
imp 17709 89
imp 17710 89
imp 17704 17711
imp 17712 89
= 7 17700
imp 17714 89
all 17715
imp 17716 89
+ 17705 5
= 827 17718
imp 17719 89
all 17720
imp 17721 89
imp 17722 89
imp 17717 17723
imp 17724 89
imp 17725 119
imp 17713 17726
all 17727
all 17728
= 1330 571
imp 17730 89
all 17731
imp 17732 89
imp 17733 89
imp 569 17734
imp 17735 89
= 1330 721
imp 17737 89
all 17738
imp 17739 89
imp 17740 89
imp 720 17741
imp 17742 89
imp 17743 119
imp 17736 17744
all 17745
all 17746
all 17747
spec 734 285 2910
spec 17748 142 17749
spec 17729 17 17750
spec 17698 1 17751
spec 17668 5 17752
= 769 142
imp 17754 89
all 17755
imp 17756 89
= 323 285
imp 17758 89
all 17759
imp 17760 89
imp 17639 17666
imp 17761 17762
imp 787 17105
all 17764
spec 17765 17 2910
spec 17763 1 17766
mp 17757 17767 2910
mp 17593 17768 2910
mp 15353 17753 17769
mp 15528 17770 2910
subst 17639 1 5 17771 2910
mp 17624 2910 17772
intro 17773
gen 17774
mp 17595 17612 17775
intro 17776
dne 17777
intro 17778
intro 17779
intro 17780
gen 17781
gen 17782
gen 17783
gen 17784
gen 17785
gen 17786
gen 17787
mp 861 17578 17788
intro 17789
imp 477 397
imp 361 17791
all 17792
= 5127 5
imp 17794 89
all 17795
imp 17796 89
imp 17797 89
imp 17793 17798
imp 17799 89
imp 17800 89
imp 361 17801
imp 17802 89
imp 17803 89
all 17804
+ 621 127
+ 17806 1
= 17807 5
imp 17808 89
all 17809
imp 17810 89
imp 17811 89
imp 400 17812
imp 17813 89
imp 17814 89
imp 361 17815
imp 17816 89
imp 17817 89
all 17818
imp 17819 89
spec 410 128 2910
spec 17820 5 17821
imp 836 284
imp 947 17823
all 17824
all 17825
imp 17826 89
imp 1194 17827
imp 17828 89
imp 17829 89
all 17830
imp 17831 89
imp 17832 89
all 17833
imp 17834 89
imp 803 754
imp 787 17836
all 17837
all 17838
imp 17839 89
all 17840
imp 12303 397
imp 361 17842
all 17843
imp 836 754
imp 947 17845
all 17846
all 17847
imp 17848 89
all 17849
imp 17850 89
imp 9824 17851
imp 17844 17852
imp 361 17853
imp 17104 754
imp 620 17855
all 17856
all 17857
imp 17858 89
all 17859
imp 17860 89
imp 12418 17861
imp 400 17862
imp 361 17863
all 17864
= 1557 630
imp 17866 89
all 17867
imp 17868 89
imp 17869 89
imp 627 17870
imp 17871 89
imp 17872 754
imp 620 17873
all 17874
all 17875
imp 17876 89
all 17877
imp 17878 89
imp 15399 17879
imp 400 17880
imp 361 17881
all 17882
all 17883
spec 767 142 2910
spec 17884 127 17885
spec 17865 17 17886
spec 17854 1 17887
mp 361 17888 2910
mp 17793 17889 2910
= 1549 17806
imp 17891 89
all 17892
imp 17893 89
imp 17811 9824
imp 17894 17895
imp 123 12418
imp 12382 17897
all 17898
spec 140 142 2910
spec 17899 5124 17900
spec 17896 1 17901
= 5124 5124
spec 5121 5 2910
refl 5124
law 17905
mp 17903 17904 17906
intro 17907
mp 5123 17902 17908
mp 17797 17909 2910
mp 4881 17890 17910
= 4312 1282
imp 17912 89
all 17913
imp 17914 89
+ 1287 285
= 17 17916
imp 17917 89
all 17918
imp 17919 89
imp 17920 89
imp 17915 17921
imp 17922 89
imp 17104 284
imp 1277 17924
all 17925
all 17926
imp 17927 89
imp 17923 17928
imp 17929 89
imp 17930 89
all 17931
imp 17932 89
imp 17933 89
all 17934
imp 17935 89
* 667 127
s 17937
= 323 17938
imp 17939 89
all 17940
imp 17941 89
* 1 17938
+ 17943 142
= 5 17944
imp 17945 89
all 17946
imp 17947 89
imp 17948 89
imp 17942 17949
imp 17950 89
= 142 16756
imp 17952 89
all 17953
imp 17954 89
imp 17955 89
imp 16754 17956
imp 17957 89
= 127 16756
imp 17959 89
all 17960
imp 17961 89
imp 17962 89
imp 16754 17963
imp 17964 89
imp 17958 17965
imp 947 17966
all 17967
all 17968
imp 17969 89
imp 17951 17970
imp 17971 89
imp 17972 89
all 17973
imp 12303 525
imp 361 17975
all 17976
imp 9828 606
imp 361 17978
all 17979
* 893 142
s 17981
= 184 17982
imp 17983 89
all 17984
imp 17985 89
* 1 17982
+ 17987 17
= 5 17988
imp 17989 89
all 17990
imp 17991 89
imp 17992 89
imp 17986 17993
imp 17994 89
= 285 630
imp 17996 89
all 17997
imp 17998 89
imp 17999 89
imp 627 18000
imp 18001 89
imp 18002 644
imp 1277 18003
all 18004
all 18005
imp 18006 89
imp 17995 18007
imp 18008 89
imp 18009 89
all 18010
imp 18011 89
imp 393 18012
imp 17980 18013
imp 602 18014
imp 393 481
imp 361 18016
all 18017
= 5 15521
imp 18019 89
all 18020
imp 18021 89
imp 18022 89
imp 15520 18023
imp 18024 89
= 621 796
imp 18026 89
all 18027
imp 18028 89
imp 18029 89
imp 793 18030
imp 18031 89
= 127 796
imp 18033 89
all 18034
imp 18035 89
imp 18036 89
imp 793 18037
imp 18038 89
imp 18032 18039
imp 620 18040
all 18041
all 18042
imp 18043 89
imp 18025 18044
imp 18045 89
imp 18046 89
all 18047
imp 18048 89
imp 477 18049
imp 18018 18050
imp 473 18051
all 18052
spec 660 1 2910
spec 659 5 18054
spec 18053 127 18055
spec 18015 17 18056
mp 332 18057 2910
mp 17977 18058 2910
= 17807 17
imp 18060 89
all 18061
imp 18062 89
= 128 17806
imp 18064 89
all 18065
imp 18066 89
+ 628 142
= 143 18068
imp 18069 89
all 18070
imp 18071 89
+ 18068 1
= 18073 5
imp 18074 89
all 18075
imp 18076 89
imp 18077 739
imp 18072 18078
spec 4884 5119 4885
spec 18079 5 18080
+ 17 285
= 18082 5119
spec 18065 285 2910
spec 11022 285 11023
mp 18083 18084 18085
intro 18086
mp 18067 18081 18087
mp 18063 18088 2910
mp 132 18059 18089
= 9911 1378
imp 18091 89
all 18092
imp 18093 89
+ 1383 621
= 17 18095
imp 18096 89
all 18097
imp 18098 89
imp 18099 89
imp 18094 18100
imp 18101 89
imp 17127 284
imp 1372 18103
all 18104
all 18105
imp 18106 89
imp 18102 18107
imp 18108 89
imp 18109 89
all 18110
imp 18111 89
imp 18112 89
all 18113
imp 18114 89
spec 18113 1 2910
imp 836 17965
imp 947 18117
all 18118
all 18119
imp 18120 89
imp 17951 18121
imp 18122 89
spec 17931 17 2910
mp 17951 2910 2910
= 285 17031
imp 18126 89
all 18127
imp 18128 89
imp 18129 89
imp 17029 18130
imp 18131 89
= 142 17031
imp 18133 89
all 18134
imp 18135 89
imp 18136 89
imp 17029 18137
imp 18138 89
imp 18132 18139
imp 6446 18140
= 285 796
imp 18142 89
all 18143
imp 18144 89
imp 18145 89
imp 793 18146
imp 18147 89
imp 18032 18148
imp 1372 18149
all 18150
spec 18151 5 2910
spec 18141 1 18152
mp 947 18153 2910
* 412 827
s 18155
= 7 18156
imp 18157 89
all 18158
imp 18159 89
* 1 18156
+ 18161 5
= 1330 18162
imp 18163 89
all 18164
imp 18165 89
imp 18166 89
imp 18160 18167
imp 18168 89
imp 18169 18132
imp 6446 18170
imp 17127 18032
imp 1372 18172
all 18173
spec 18174 5 2910
spec 18171 1 18175
mp 947 18176 2910
mp 836 18177 2910
mp 17958 18154 18178
intro 18179
intro 18180
gen 18181
gen 18182
mp 18120 18125 18183
intro 18184
mp 18123 18124 18185
intro 18186
mp 17933 18116 18187
intro 18188
intro 18189
mp 17969 2910 2910
intro 18191
intro 18192
mp 17971 2910 18193
intro 18194
dne 18195
mp 17969 18190 18196
intro 18197
intro 18125
intro 18199
mp 17971 2910 18200
intro 18201
dne 18202
mp 17951 18198 18203
intro 18204
mp 17972 18205 2910
mp 18115 2910 18206
intro 18207
gen 18208
mp 17974 18090 18209
intro 18210
dne 18211
mp 17936 2910 18212
intro 18213
gen 18214
mp 17841 17911 18215
intro 18216
dne 18217
intro 18218
mp 17797 2910 2910
intro 18220
intro 18221
mp 17799 2910 18222
intro 18223
dne 18224
mp 17797 18219 18225
intro 18226
mp 17793 2910 2910
intro 18228
intro 18229
mp 17799 2910 18230
intro 18231
dne 18232
mp 17793 18227 18233
intro 18234
mp 17800 2910 2910
intro 18236
intro 18237
mp 17802 2910 18238
intro 18239
dne 18240
mp 17800 18235 18241
intro 18242
mp 361 2910 2910
intro 18244
intro 18245
mp 17802 2910 18246
intro 18247
dne 18248
mp 361 18243 18249
intro 18250
mp 17803 18251 2910
mp 17835 2910 18252
intro 18253
gen 18254
mp 17805 17822 18255
intro 18256
dne 18257
gen 18258
gen 18259
gen 18260
gen 18261
mp 820 17790 18262
intro 18263
imp 803 17965
imp 1973 18265
all 18266
all 18267
imp 18268 89
all 18269
imp 18270 89
imp 393 18271
all 18272
spec 18272 5 2910
mp 8959 18274 8981
intro 18275
= 184 322
imp 18277 89
all 18278
imp 18279 89
imp 18280 18265
all 18281
all 18282
imp 18283 89
all 18284
imp 18285 89
imp 532 18286
imp 18272 18287
all 18288
= 2 17
imp 18290 89
all 18291
imp 18292 89
imp 269 755
all 18294
all 18295
imp 18296 89
all 18297
imp 18298 89
imp 18293 18299
ind 18272
= 0 277
imp 18302 89
all 18303
imp 18304 89
imp 18305 89
imp 275 18306
imp 18307 89
imp 16763 18308
imp 269 18309
all 18310
all 18311
spec 18297 0 2910
= 184 17
imp 18314 89
all 18315
imp 18316 89
spec 196 5 2910
= 769 0
imp 18319 89
all 18320
imp 18321 89
imp 112 9086
imp 18322 18323
spec 15408 0 15409
spec 18324 5 18325
mp 269 18326 2910
mp 18293 18327 6070
mp 18317 18318 18328
intro 18329
dne 18330
intro 18331
intro 18332
gen 18333
gen 18334
mp 18312 18313 18335
intro 18336
intro 18337
mp 18300 18301 18338
mp 393 2910 2910
= 184 667
imp 18341 89
all 18342
imp 18343 89
imp 836 644
imp 18344 18345
all 18346
all 18347
imp 18348 89
all 18349
imp 18350 89
imp 17038 89
all 18352
imp 803 89
all 18354
imp 18355 89
= 827 277
imp 18357 89
all 18358
imp 18359 89
imp 18360 89
imp 275 18361
imp 18362 89
imp 18363 89
all 18364
imp 18365 89
all 18366
spec 449 285 2910
spec 18367 142 18368
spec 18356 5 18369
imp 17104 18039
imp 897 18371
all 18372
all 18373
imp 18374 89
all 18375
imp 18376 89
* 322 285
s 18378
= 184 18379
imp 18380 89
all 18381
imp 18382 89
* 1 18379
+ 18384 17
= 5 18385
imp 18386 89
all 18387
imp 18388 89
imp 18389 89
imp 18383 18390
imp 18391 89
imp 18148 18039
imp 787 18393
all 18394
all 18395
imp 18396 89
imp 18392 18397
imp 18398 89
imp 18399 89
all 18400
imp 12303 2024
imp 361 18402
all 18403
* 667 621
s 18405
= 184 18406
imp 18407 89
all 18408
imp 18409 89
* 1 18406
+ 18411 17
= 5 18412
imp 18413 89
all 18414
imp 18415 89
imp 18416 89
imp 18410 18417
imp 18418 89
= 621 829
imp 18420 89
all 18421
imp 18422 89
imp 18423 89
imp 826 18424
imp 18425 89
= 127 829
imp 18427 89
all 18428
imp 18429 89
imp 18430 89
imp 826 18431
imp 18432 89
imp 18426 18433
imp 947 18434
all 18435
all 18436
imp 18437 89
imp 18419 18438
imp 18439 89
imp 18440 89
all 18441
imp 18442 89
imp 12303 18443
imp 18404 18444
imp 9127 18445
imp 393 3895
imp 361 18447
all 18448
= 5 17617
imp 18450 89
all 18451
imp 18452 89
imp 18453 89
imp 17616 18454
imp 18455 89
= 628 17097
imp 18457 89
all 18458
imp 18459 89
imp 18460 89
imp 17095 18461
imp 18462 89
= 127 17097
imp 18464 89
all 18465
imp 18466 89
imp 18467 89
imp 17095 18468
imp 18469 89
imp 18463 18470
imp 620 18471
all 18472
all 18473
imp 18474 89
imp 18456 18475
imp 18476 89
imp 18477 89
all 18478
imp 18479 89
imp 9828 18480
imp 18449 18481
imp 2469 18482
all 18483
= 794 630
imp 18485 89
all 18486
imp 18487 89
imp 18488 89
imp 627 18489
imp 18490 89
imp 18491 644
imp 620 18492
all 18493
all 18494
imp 18495 89
imp 616 18496
imp 18497 89
imp 18498 89
all 18499
imp 18500 89
imp 393 18501
imp 609 18502
imp 602 18503
all 18504
all 18505
spec 660 5 2910
spec 18506 127 18507
spec 18484 17 18508
spec 18446 1 18509
mp 473 18510 2910
= 8 628
imp 18512 89
all 18513
imp 18514 89
imp 18515 2024
imp 361 18516
spec 18517 1 2910
mp 361 18518 2910
= 143 621
imp 18520 89
all 18521
imp 18522 89
imp 4881 123
imp 3328 18524
spec 140 1 2910
spec 139 127 18526
spec 18525 285 18527
mp 477 18528 2910
mp 18523 18529 2910
mp 9828 18519 18530
intro 18531
intro 18532
gen 18533
mp 484 18511 18534
= 2143 142
imp 18536 89
all 18537
imp 18538 89
imp 15399 123
imp 17244 18540
spec 139 621 18526
spec 18541 127 18542
* 322 628
s 18544
= 7 18545
imp 18546 89
all 18547
imp 18548 89
* 1 18545
+ 18550 5
= 794 18551
imp 18552 89
all 18553
imp 18554 89
imp 18555 89
imp 18549 18556
imp 18557 89
= 8 794
imp 18559 89
all 18560
imp 18561 89
imp 18558 18562
= 8 827
imp 18564 89
all 18565
imp 18566 89
imp 836 18567
all 18568
= 8 1330
imp 18570 89
all 18571
imp 18572 89
imp 17605 18573
all 18574
all 18575
spec 665 621 2910
spec 18576 285 18577
spec 18569 17 18578
spec 18563 1 18579
mp 17038 18580 2910
mp 18515 18543 18581
mp 18539 18582 2910
mp 477 18535 18583
imp 17127 18433
imp 4976 18585
all 18586
all 18587
imp 18588 89
all 18589
imp 18590 89
spec 18589 1 2910
= 5 285
imp 18593 89
= 769 628
imp 18595 89
all 18596
imp 18597 89
= 621 17718
imp 18599 89
all 18600
imp 18601 89
imp 18602 89
imp 17717 18603
imp 18604 89
= 142 17718
imp 18606 89
all 18607
imp 18608 89
imp 18609 89
imp 17717 18610
imp 18611 89
imp 18605 18612
imp 18598 18613
= 285 17097
imp 18615 89
all 18616
imp 18617 89
imp 18618 89
imp 17095 18619
imp 18620 89
imp 18463 18621
imp 1277 18622
all 18623
spec 18624 5 2910
spec 18614 1 18625
mp 787 18626 2910
* 412 1330
s 18628
= 7 18629
imp 18630 89
all 18631
imp 18632 89
* 1 18629
+ 18634 5
= 1557 18635
imp 18636 89
all 18637
imp 18638 89
imp 18639 89
imp 18633 18640
imp 18641 89
imp 18642 18605
imp 18598 18643
imp 17151 18463
imp 1277 18645
all 18646
spec 18647 5 2910
spec 18644 1 18648
mp 787 18649 2910
mp 17104 18650 2910
mp 18148 18627 18651
intro 18652
spec 17246 285 17247
spec 16681 285 16682
mp 897 18655 2910
mp 9062 18654 18656
mp 18594 18657 2910
mp 787 18653 18658
mp 18039 2910 18659
intro 18660
* 6 794
s 18662
= 184 18663
imp 18664 89
all 18665
imp 18666 89
* 1 18663
+ 18668 17
= 142 18669
imp 18670 89
all 18671
imp 18672 89
imp 18673 89
imp 18667 18674
imp 18675 89
subst 1668 5 285 2910 4823
* 893 827
s 18678
= 7 18679
imp 18680 89
all 18681
imp 18682 89
* 1 18679
+ 18684 5
= 1330 18685
imp 18686 89
all 18687
imp 18688 89
imp 18689 89
imp 18683 18690
imp 18691 89
* 1376 794
s 18693
= 7 18694
imp 18695 89
all 18696
imp 18697 89
* 1 18694
+ 18699 5
= 142 18700
imp 18701 89
all 18702
imp 18703 89
imp 18704 89
imp 18698 18705
imp 18706 89
= 323 18679
imp 18708 89
all 18709
imp 18710 89
+ 18684 142
= 1330 18712
imp 18713 89
all 18714
imp 18715 89
imp 18716 89
imp 18711 18717
imp 18718 89
* 1376 1330
s 18720
= 4312 18721
imp 18722 89
all 18723
imp 18724 89
* 1 18721
+ 18726 285
= 1557 18727
imp 18728 89
all 18729
imp 18730 89
imp 18731 89
imp 18725 18732
imp 18733 89
= 7 18721
imp 18735 89
all 18736
imp 18737 89
+ 18726 5
= 1557 18739
imp 18740 89
all 18741
imp 18742 89
imp 18743 89
imp 18738 18744
imp 18745 89
imp 18746 3135
imp 18734 18747
* 2516 1557
s 18749
= 184 18750
imp 18751 89
all 18752
imp 18753 89
* 1 18750
+ 18755 17
= 2150 18756
imp 18757 89
all 18758
imp 18759 89
imp 18760 89
imp 18754 18761
imp 18762 89
= 7 18750
imp 18764 89
all 18765
imp 18766 89
+ 18755 5
= 2150 18768
imp 18769 89
all 18770
imp 18771 89
imp 18772 89
imp 18767 18773
imp 18774 89
imp 18775 119
imp 18763 18776
all 18777
* 412 2150
s 18779
= 184 18780
imp 18781 89
all 18782
imp 18783 89
* 1 18780
+ 18785 17
= 2811 18786
imp 18787 89
all 18788
imp 18789 89
imp 18790 89
imp 18784 18791
imp 18792 89
= 7 18780
imp 18794 89
all 18795
imp 18796 89
+ 18785 5
= 2811 18798
imp 18799 89
all 18800
imp 18801 89
imp 18802 89
imp 18797 18803
imp 18804 89
imp 18805 119
imp 18793 18806
all 18807
all 18808
= 2496 571
imp 18810 89
all 18811
imp 18812 89
imp 18813 89
imp 569 18814
imp 18815 89
= 2496 721
imp 18817 89
all 18818
imp 18819 89
imp 18820 89
imp 720 18821
imp 18822 89
imp 18823 119
imp 18816 18824
all 18825
all 18826
all 18827
spec 734 827 2910
spec 18828 794 18829
spec 18809 285 18830
spec 18778 127 18831
spec 18748 1 18832
mp 18719 18833 2910
mp 18692 18834 2910
subst 18707 127 1 18835 2910
intro 18836
* 6 1330
s 18838
= 184 18839
imp 18840 89
all 18841
imp 18842 89
* 1 18839
+ 18844 17
= 1557 18845
imp 18846 89
all 18847
imp 18848 89
imp 18849 89
imp 18843 18850
imp 18851 89
refl 285
law 18853
subst 9525 285 5 18677 18854
subst 18852 5 285 18855 2910
mp 18692 18837 18856
subst 18676 285 5 18677 18857
mp 18039 2910 18858
intro 18859
mp 18594 18661 18860
intro 18861
dne 18862
intro 18863
intro 18864
gen 18865
gen 18866
mp 18374 18592 18867
intro 18868
intro 18869
mp 18396 2910 2910
intro 18871
intro 18872
mp 18398 2910 18873
intro 18874
dne 18875
mp 18396 18870 18876
intro 18877
mp 18392 2910 2910
intro 18879
intro 18880
mp 18398 2910 18881
intro 18882
dne 18883
mp 18392 18878 18884
intro 18885
mp 18399 18886 2910
mp 18591 2910 18887
intro 18888
gen 18889
mp 18401 18584 18890
intro 18891
dne 18892
mp 18377 2910 18893
intro 18894
gen 18895
mp 18353 18370 18896
intro 18897
dne 18898
mp 18351 2910 18899
intro 18900
gen 18901
mp 18270 18340 18902
intro 18903
dne 18904
intro 18905
= 25 183
imp 18907 89
all 18908
imp 18909 89
imp 201 123
imp 18910 18911
spec 139 208 18526
spec 18912 17 18913
spec 117 1 2910
mp 117 18914 18915
mp 532 18916 2910
mp 393 18906 18917
intro 18918
intro 18919
gen 18920
mp 18289 18339 18921
mp 18273 18276 18922
intro 18923
intro 18924
intro 18925
gen 18926
gen 18927
gen 18928
gen 18929
mp 768 18264 18930
intro 18931
+ 579 5
= 18933 285
imp 18934 89
all 18935
imp 18936 89
imp 18937 89
imp 720 18938
imp 18939 89
+ 579 17
= 18941 285
imp 18942 89
all 18943
imp 18944 89
imp 18945 89
imp 569 18946
imp 18947 89
= 769 18379
imp 18949 89
all 18950
imp 18951 89
* 18379 1
+ 18953 127
= 18954 621
imp 18955 89
all 18956
imp 18957 89
imp 18958 89
imp 18952 18959
imp 18960 89
= 7 18379
imp 18962 89
all 18963
imp 18964 89
+ 18953 5
= 18966 621
imp 18967 89
all 18968
imp 18969 89
imp 18970 89
imp 18965 18971
imp 18972 89
imp 18973 1931
imp 18961 18974
* 18406 1
+ 18976 17
= 18977 628
imp 18978 89
all 18979
imp 18980 89
imp 18981 89
imp 18410 18982
imp 18983 89
= 7 18406
imp 18985 89
all 18986
imp 18987 89
+ 18976 5
= 18989 628
imp 18990 89
all 18991
imp 18992 89
imp 18993 89
imp 18988 18994
imp 18995 89
imp 18996 119
imp 18984 18997
all 18998
= 691 794
imp 19000 89
all 19001
imp 19002 89
imp 19003 89
imp 690 19004
imp 19005 89
= 418 794
imp 19007 89
all 19008
imp 19009 89
imp 19010 89
imp 416 19011
imp 19012 89
imp 19013 119
imp 19006 19014
all 19015
all 19016
spec 710 142 2910
spec 19017 270 19018
spec 18999 5 19019
spec 18975 1 19020
+ 18384 5
= 621 19022
imp 19023 89
all 19024
imp 19025 89
imp 19026 89
imp 18965 19027
imp 19028 89
imp 19029 18973
* 623 1
+ 19031 5
= 19032 628
imp 19033 89
all 19034
imp 19035 89
imp 19036 89
imp 627 19037
imp 19038 89
imp 637 19039
all 19040
= 794 277
imp 19042 89
all 19043
imp 19044 89
imp 19045 89
imp 275 19046
imp 19047 89
= 432 794
imp 19049 89
all 19050
imp 19051 89
imp 19052 89
imp 275 19053
imp 19054 89
imp 19048 19055
all 19056
all 19057
spec 715 142 2910
spec 19058 127 19059
spec 19041 17 19060
spec 19030 5 19061
mp 578 19062 2910
mp 18948 19021 19063
spec 19030 1 19061
mp 728 19065 2910
mp 18940 19064 19066
intro 19067
intro 19068
gen 19069
gen 19070
gen 19071
gen 19072
gen 19073
mp 735 18932 19074
intro 19075
mp 275 2910 2910
intro 19077
intro 19078
mp 283 2910 19079
intro 19080
dne 19081
mp 275 2910 19082
mp 281 2910 2910
intro 19084
intro 19085
mp 283 2910 19086
intro 19087
dne 19088
spec 18943 1 2910
* 537 5
+ 19091 17
= 19092 1
subst 5117 142 277 2910 9960
= 19092 42
= 579 570
spec 66 271 2910
spec 19096 1 19097
refl 432
law 19099
subst 19095 431 276 19098 19100
subst 19093 277 142 19094 19101
mp 433 19090 19102
intro 19103
mp 18945 2910 19104
intro 19105
gen 19106
mp 280 19089 19107
intro 19108
dne 19109
mp 436 19083 19110
intro 19111
intro 19112
gen 19113
gen 19114
gen 19115
gen 19116
mp 716 19076 19117
intro 19118
imp 677 89
all 19120
+ 672 17
= 673 19122
= 9946 11021
imp 19124 6416
spec 9952 17 9953
spec 19125 672 19126
+ 15210 142
= 19128 1
* 667 1
+ 19130 127
+ 15210 127
= 19131 19132
= 769 667
imp 19134 89
all 19135
imp 19136 89
= 323 893
imp 19138 89
all 19139
imp 19140 89
+ 967 127
= 19142 621
+ 19130 142
= 19144 621
imp 19145 219
imp 19143 19146
imp 19141 19147
= 4312 1376
imp 19149 89
all 19150
imp 19151 89
+ 1281 142
= 19153 628
* 893 1
+ 19155 285
= 19156 628
imp 19157 219
imp 19154 19158
imp 19152 19159
all 19160
= 9911 2516
imp 19162 89
all 19163
imp 19164 89
+ 1377 285
= 19166 794
* 1376 1
+ 19168 17
= 19169 794
imp 19170 219
imp 19167 19171
imp 19165 19172
all 19173
all 19174
= 323 3041
imp 19176 89
all 19177
imp 19178 89
+ 2517 127
= 19180 827
* 2516 1
+ 19182 17
= 19183 827
imp 19184 219
imp 19181 19185
imp 19179 19186
all 19187
all 19188
all 19189
all 9879
spec 685 285 2910
spec 19191 142 19192
spec 19190 17 19193
spec 19175 127 19194
spec 19161 1 19195
spec 19148 5 19196
mp 19137 19197 2910
mp 677 19198 2910
mp 674 19199 2910
mp 123 4807 19200
= 4312 893
imp 19202 89
all 19203
imp 19204 89
= 19128 621
= 19131 621
imp 19207 393
imp 19206 19208
imp 19205 19209
= 9911 1376
imp 19211 89
all 19212
imp 19213 89
+ 1281 285
= 19215 628
+ 19155 142
= 19217 628
imp 19218 219
imp 19216 19219
imp 19214 19220
all 19221
= 9924 2516
imp 19223 89
all 19224
imp 19225 89
+ 1377 621
= 19227 794
imp 19228 19171
imp 19226 19229
all 19230
all 19231
spec 19190 127 19193
spec 19232 17 19233
spec 19222 5 19234
spec 19210 1 19235
mp 671 19236 2910
mp 674 19237 2910
mp 677 19238 2910
mp 219 19201 19239
subst 1668 5 1 19240 4823
subst 1047 1 5 19241 4259
refl 19122
law 19243
subst 19133 5 1 19242 19244
= 1 19142
refl 676
law 19247
subst 19246 676 285 2910 19248
subst 3529 676 19122 19245 19249
subst 19129 285 19122 19250 2910
mp 19123 19127 19251
mp 6391 2910 19252
intro 19253
gen 19254
mp 19121 2910 19255
intro 19256
dne 19257
mp 37 2910 19258
intro 19259
gen 19260
mp 694 2910 19261
intro 19262
dne 19263
intro 19264
mp 702 2910 2910
intro 19266
intro 19267
mp 704 2910 19268
intro 19269
dne 19270
mp 702 19265 19271
intro 19272
mp 416 2910 2910
intro 19274
intro 19275
mp 704 2910 19276
intro 19277
dne 19278
mp 416 19273 19279
intro 19280
mp 705 19281 2910
intro 19282
mp 695 2910 2910
intro 19284
intro 19285
mp 697 2910 19286
intro 19287
dne 19288
mp 695 19283 19289
intro 19290
intro 12022
intro 19292
mp 697 2910 19293
intro 19294
dne 19295
mp 690 19291 19296
intro 19297
mp 698 19298 2910
intro 19299
intro 19300
gen 19301
gen 19302
gen 19303
gen 19304
mp 711 19119 19305
intro 19306
s 19128
+ 19308 1
= 19309 19128
imp 19310 89
all 19311
imp 19312 89
spec 196 673 2910
+ 19142 1
= 19315 19128
imp 19316 89
all 19317
imp 19318 89
= 19309 19142
imp 19320 89
all 19321
imp 19322 89
+ 15566 285
s 19324
+ 19325 1
* 893 17
+ 19327 142
= 19326 19328
imp 19329 89
all 19330
imp 19331 89
+ 19328 1
= 19333 5
imp 19334 89
all 19335
imp 19336 89
= 19326 5
imp 19338 89
all 19339
imp 19340 89
imp 19337 19341
imp 19332 19342
* 1376 142
+ 19344 621
s 19345
+ 19346 1
= 19347 17
imp 19348 89
all 19349
imp 19350 89
= 19347 5
imp 19352 89
all 19353
imp 19354 89
imp 123 19355
imp 19351 19356
all 19357
s 673
spec 140 19359 2910
spec 19358 676 19360
spec 19343 673 19361
+ 15210 667
+ 19363 1
= 19364 19142
imp 19365 89
all 19366
imp 19367 89
= 19309 19363
imp 19369 89
all 19370
imp 19371 89
+ 15566 893
= 19326 19373
imp 19374 89
all 19375
imp 19376 89
+ 19373 1
= 19378 5
imp 19379 89
all 19380
imp 19381 89
imp 19382 19341
imp 19377 19383
+ 672 322
spec 19358 19385 19360
spec 19384 676 19386
+ 15210 322
+ 19388 1
= 19389 19363
imp 19390 89
all 19391
imp 19392 89
= 19309 19388
imp 19394 89
all 19395
imp 19396 89
+ 15566 667
= 19326 19398
imp 19399 89
all 19400
imp 19401 89
+ 19398 1
= 19403 5
imp 19404 89
all 19405
imp 19406 89
imp 19407 19341
imp 19402 19408
+ 672 412
spec 19358 19410 19360
spec 19409 19385 19411
= 19359 19410
= 19308 1
imp 19414 19341
spec 125 19359 2910
spec 19415 19410 19416
= 1 19388
addS 672 127
law 19419
refl 19410
law 19421
subst 19418 19410 19359 19420 19422
mp 19413 19417 19423
mp 19397 19412 19424
+ 15210 1
= 19426 15210
imp 19427 89
all 19428
imp 19429 89
+ 15566 1
= 19431 15566
imp 19432 89
all 19433
imp 19434 89
+ 15566 5
= 19403 19436
imp 19437 89
all 19438
imp 19439 89
imp 10016 19440
imp 19435 19441
+ 19344 1
= 19443 19344
imp 19444 89
all 19445
imp 19446 89
+ 19344 17
+ 19448 1
+ 19344 5
= 19449 19450
imp 19451 89
all 19452
imp 19453 89
imp 123 19454
imp 19447 19455
all 19456
+ 17418 1
= 19458 127
imp 19459 89
all 19460
imp 19461 89
+ 17418 17
+ 19463 1
= 19464 150
imp 19465 89
all 19466
imp 19467 89
imp 123 19468
imp 19462 19469
all 19470
all 19471
spec 159 672 2910
spec 19472 672 19473
spec 19457 412 19474
spec 19442 322 19475
spec 107 672 2910
mp 19430 19476 19477
mp 671 19478 2910
mp 19393 19425 19479
mp 19372 19387 19480
+ 967 1
= 19482 19142
imp 19483 89
all 19484
imp 19485 89
= 19364 967
imp 19487 89
all 19488
imp 19489 89
= 19378 19327
imp 19491 89
all 19492
imp 19493 89
+ 19327 1
= 19495 5
imp 19496 89
all 19497
imp 19498 89
imp 19499 19382
imp 19494 19500
+ 19344 1376
+ 19502 1
= 19503 17
imp 19504 89
all 19505
imp 19506 89
= 19503 5
imp 19508 89
all 19509
imp 19510 89
imp 123 19511
imp 19507 19512
all 19513
spec 140 19385 2910
spec 19514 675 19515
spec 19501 676 19516
* 667 183
+ 19518 1
= 19519 967
imp 19520 89
all 19521
imp 19522 89
= 19364 19518
imp 19524 89
all 19525
imp 19526 89
* 893 412
= 19378 19528
imp 19529 89
all 19530
imp 19531 89
+ 19528 1
= 19533 5
imp 19534 89
all 19535
imp 19536 89
imp 19537 19382
imp 19532 19538
* 322 6
spec 19514 19540 19515
spec 19539 675 19541
= 19385 19540
= 19363 1
imp 19544 19382
spec 125 19385 2910
spec 19545 19540 19546
= 1 19518
mulS 322 5
law 19549
refl 19540
law 19551
subst 19548 19540 19385 19550 19552
mp 19543 19547 19553
mp 19527 19542 19554
= 19533 1281
imp 19556 89
all 19557
imp 19558 89
imp 9086 19559
imp 15565 19560
= 9924 1376
imp 19562 89
all 19563
imp 19564 89
* 1376 17
+ 19566 1
= 19567 1377
imp 19568 89
all 19569
imp 19570 89
imp 123 19571
imp 19565 19572
all 19573
= 17318 127
imp 19575 89
all 19576
imp 19577 89
* 2516 17
+ 19579 1
= 19580 163
imp 19581 89
all 19582
imp 19583 89
imp 123 19584
imp 19578 19585
all 19586
all 19587
spec 172 322 2910
spec 19588 322 19589
spec 19574 6 19590
spec 19561 1 19591
mp 15561 19592 15599
mp 201 19593 2910
mp 19523 19555 19594
mp 19490 19517 19595
= 676 676
spec 19484 17 2910
mp 19597 19598 19248
intro 19599
mp 19486 19596 19600
mp 19368 19481 19601
mp 19323 19362 19602
= 676 673
= 19142 1
imp 19605 19337
spec 125 676 2910
spec 19606 673 19607
= 1 19128
refl 673
law 19610
subst 19609 673 285 2910 19611
subst 19605 285 673 19612 2910
mp 19604 19608 19613
mp 19319 19603 19614
mp 19313 19314 19615
intro 19616
imp 219 89
spec 351 1 2910
spec 350 5 19619
mp 19618 19620 2910
mp 201 19617 19621
intro 19622
dne 19623
intro 19624
intro 19625
intro 19626
gen 19627
gen 19628
gen 19629
gen 19630
gen 19631
gen 19632
mp 686 19307 19633
intro 19634
+ 5 276
= 19636 142
spec 3326 276 2910
* 5 537
+ 17 19639
= 19640 1
spec 9558 276 9559
subst 19641 277 142 19094 19642
mp 19637 19638 19643
intro 19644
mp 3328 2910 19645
intro 19646
gen 19647
mp 280 19089 19648
intro 19649
dne 19650
intro 19651
gen 19652
gen 19653
gen 19654
gen 19655
mp 666 19635 19656
intro 19657
s 9903
* 19659 1
* 18379 17
s 19661
= 19660 19662
imp 19663 89
all 19664
imp 19665 89
imp 1884 19666
all 19667
imp 19668 89
all 19669
imp 219 481
imp 361 19671
all 19672
* 6 621
s 19674
* 19675 1
* 17025 17
s 19677
= 19676 19678
imp 19679 89
all 19680
imp 19681 89
imp 532 19682
all 19683
imp 19684 89
all 19685
imp 19686 89
imp 19673 19687
imp 473 19688
spec 551 17 2910
spec 19689 5 19690
mp 602 19691 2910
mp 609 19692 2910
+ 18384 127
= 5 19694
imp 19695 89
all 19696
imp 19697 89
imp 19698 89
imp 18952 19699
imp 19700 89
imp 803 18039
imp 787 19702
all 19703
all 19704
imp 19705 89
imp 19701 19706
imp 19707 89
imp 19708 89
all 19709
imp 19710 89
s 19091
* 536 285
+ 19713 17
* 19712 19714
+ 285 19715
= 19716 571
imp 19717 89
all 19718
imp 19719 89
imp 19720 89
imp 569 19721
imp 19722 89
* 18406 127
s 19724
* 18405 628
+ 19726 142
* 19725 19727
+ 628 19728
= 19729 630
imp 19730 89
all 19731
imp 19732 89
imp 19733 89
imp 627 19734
imp 19735 89
imp 637 19736
imp 620 19737
all 19738
all 19739
imp 19740 89
imp 19723 19741
imp 19742 89
s 431
* 270 142
+ 19745 5
* 19744 19746
+ 142 19747
spec 19709 19748 2910
= 25 536
imp 19750 89
all 19751
imp 19752 89
imp 136 16680
spec 190 5 2910
spec 19754 270 19755
= 143 536
imp 19757 89
all 19758
imp 19759 89
imp 4881 136
imp 9816 19761
imp 123 739
imp 1409 19763
all 19764
spec 140 5 2910
spec 19765 127 19766
spec 19762 270 19767
mp 3129 19768 2910
+ 16928 1
= 19770 536
imp 19771 89
all 19772
imp 19773 89
= 143 16928
imp 19775 89
all 19776
imp 19777 89
* 51 285
= 1424 19779
imp 19780 89
all 19781
imp 19782 89
+ 19779 1
= 19784 5
imp 19785 89
all 19786
imp 19787 89
imp 19788 4881
imp 19783 19789
imp 123 9824
imp 12350 19791
all 19792
spec 140 127 2910
spec 19793 15692 19794
spec 19790 270 19795
= 127 15692
spec 11603 15692 11604
= 1 16928
spec 56 127 2910
refl 15692
law 19801
subst 19799 15692 127 19800 19802
mp 19797 19798 19803
mp 19778 19796 19804
= 143 142
imp 19806 89
all 19807
imp 19808 89
= 19784 672
imp 19810 89
all 19811
imp 19812 89
imp 4881 19813
imp 9772 19814
= 328 667
imp 19816 89
all 19817
imp 19818 89
+ 15296 1
= 19820 967
imp 19821 89
all 19822
imp 19823 89
imp 123 19824
imp 19819 19825
all 19826
= 19820 163
imp 19828 89
all 19829
imp 19830 89
imp 123 19831
imp 602 19832
all 19833
all 19834
spec 172 51 2910
spec 19835 183 19836
spec 19827 127 19837
spec 19815 127 19838
spec 356 17 2910
mp 9768 19839 19840
spec 107 127 2910
mp 19809 19841 19842
mp 19774 19805 19843
mp 19760 19769 19844
mp 19753 19756 19845
mp 569 2910 19846
* 1 19746
+ 19848 142
* 19849 271
+ 19850 5
= 19748 19851
spec 19718 19849 2910
s 579
* 19854 19714
+ 285 19855
* 1 19714
+ 19857 285
* 19858 537
+ 19859 17
= 19856 19860
s 18953
* 18378 621
+ 19863 5
* 19862 19864
+ 621 19865
* 1 19864
+ 19867 621
* 19868 18379
+ 19869 5
= 19866 19870
all 19871
s 18976
* 18405 17
+ 19874 5
* 19873 19875
+ 17 19876
* 1 19875
+ 19878 17
* 19879 18406
+ 19880 5
= 19877 19881
all 19882
all 19883
spec 564 270 2910
spec 19884 142 19885
spec 19872 5 19886
spec 19861 1 19887
mp 19852 19853 19888
intro 19889
mp 19720 19847 19890
intro 19891
mp 19723 2910 19892
= 19031 19728
imp 19894 89
all 19895
imp 19896 89
* 17580 1
= 19898 5
imp 19899 89
all 19900
imp 19901 89
+ 794 5
= 19903 17617
imp 19904 89
all 19905
imp 19906 89
imp 19907 89
imp 17616 19908
imp 19909 89
imp 19902 19910
imp 17624 19911
+ 19863 127
* 19662 19913
= 184 17626
imp 19915 89
all 19916
imp 19917 89
+ 17631 17
= 827 19919
imp 19920 89
all 19921
imp 19922 89
imp 19923 89
imp 19918 19924
imp 19925 89
* 17626 1
= 19927 5
imp 19928 89
all 19929
imp 19930 89
+ 827 5
= 19932 19919
imp 19933 89
all 19934
imp 19935 89
imp 19936 89
imp 19918 19937
imp 19938 89
imp 19931 19939
imp 19926 19940
all 19941
= 184 18156
imp 19943 89
all 19944
imp 19945 89
+ 18161 17
= 1330 19947
imp 19948 89
all 19949
imp 19950 89
imp 19951 89
imp 19946 19952
imp 19953 89
* 18156 1
= 19955 5
imp 19956 89
all 19957
imp 19958 89
+ 1330 5
= 19960 19947
imp 19961 89
all 19962
imp 19963 89
imp 19964 89
imp 19946 19965
imp 19966 89
imp 19959 19967
imp 19954 19968
all 19969
all 19970
= 1557 571
imp 19972 89
all 19973
imp 19974 89
imp 19975 89
imp 569 19976
imp 19977 89
+ 1557 5
= 19979 571
imp 19980 89
all 19981
imp 19982 89
imp 19983 89
imp 569 19984
imp 19985 89
imp 583 19986
imp 19978 19987
all 19988
all 19989
all 19990
spec 597 621 2910
spec 19991 285 19992
spec 19971 5 19993
spec 19942 1 19994
spec 19912 19914 19995
mp 637 19996 2910
= 19031 19725
imp 19998 89
all 19999
imp 20000 89
* 893 628
s 20002
* 20003 142
s 20004
= 19898 20005
imp 20006 89
all 20007
imp 20008 89
* 20005 5
= 19898 20010
imp 20011 89
all 20012
imp 20013 89
imp 20009 20014
= 19927 17
imp 20016 89
all 20017
imp 20018 89
= 19927 69
imp 20020 89
all 20021
imp 20022 89
imp 20019 20023
all 20024
spec 381 19659 2910
spec 20025 19662 20026
spec 20015 19913 20027
* 6 628
s 20029
* 20030 1
= 20031 20005
imp 20032 89
all 20033
imp 20034 89
imp 6410 20035
spec 20036 5 2910
mp 620 20037 2910
mp 20001 20028 20038
mp 19897 19997 20039
intro 20040
intro 20041
gen 20042
gen 20043
mp 19740 19893 20044
intro 20045
mp 19743 19749 20046
intro 20047
mp 19711 2910 20048
intro 20049
gen 20050
mp 19670 19693 20051
intro 20052
dne 20053
intro 20054
intro 20055
intro 20056
gen 20057
gen 20058
gen 20059
gen 20060
mp 661 19658 20061
intro 20062
mp 569 2910 2910
intro 20064
intro 20065
mp 577 2910 20066
intro 20067
dne 20068
mp 569 2910 20069
mp 575 2910 2910
intro 20071
intro 20072
mp 577 2910 20073
intro 20074
dne 20075
= 7104 19694
imp 20077 89
all 20078
imp 20079 89
= 18953 17
imp 20081 89
all 20082
+ 628 127
+ 18411 142
= 20084 20085
imp 20086 89
all 20087
imp 20088 89
* 8 18379
+ 20090 127
= 7104 20091
spec 20087 8 2910
* 18 18406
+ 20094 142
= 11021 20095
* 5 18379
+ 20097 127
refl 621
law 20099
subst 2134 621 20098 2910 20100
* 17 18406
+ 20102 142
+ 20103 1
= 20104 20095
* 18406 5
= 1 20106
refl 18953
law 20108
subst 20107 18953 17 2910 20109
subst 1705 17 18953 20110 4772
+ 20103 20106
= 20112 1
* 1 8681
* 5 8681
+ 286 127
+ 20115 20116
+ 5 20117
+ 5031 20118
+ 20114 20119
+ 1 20120
= 1 20095
= 20095 1
+ 20115 286
+ 5 20124
+ 5031 20125
+ 20114 20126
+ 1 20127
+ 20128 127
* 5 8743
* 17 8743
+ 20131 10608
+ 17 20132
+ 1070 20133
+ 20130 20134
+ 5 20135
+ 20136 142
= 20137 1
+ 20127 127
+ 1 20139
+ 20135 142
+ 5 20141
= 20142 8
= 20141 1
+ 20126 127
+ 20114 20145
+ 20134 142
+ 20130 20147
+ 20130 1
= 20148 20149
= 20147 1
+ 20125 127
+ 5031 20152
+ 20133 142
+ 1070 20154
+ 1070 1
= 20155 20156
= 20154 1
+ 20124 127
+ 5 20159
+ 20132 142
+ 17 20161
= 20162 25
+ 20132 1
+ 10608 1
+ 20131 20165
= 20164 20166
* 621 628
* 127 20168
+ 20169 5
+ 20170 1
+ 20169 8
= 20171 20172
all 20173
spec 23 20115 2910
spec 20174 286 20175
spec 20167 127 20176
refl 20160
law 20178
subst 20163 20159 20117 20177 20179
+ 20133 1
+ 17 20164
= 20181 20182
+ 127 8
= 174 20184
all 20185
spec 23 5 2910
spec 20186 20124 20187
spec 20183 127 20188
subst 20158 20160 20118 20180 20189
refl 20153
law 20191
subst 20157 20152 20118 20190 20192
+ 20134 1
+ 1070 20181
= 20194 20195
+ 10743 5
+ 20197 1
+ 10743 8
= 20198 20199
all 20200
spec 23 5031 2910
spec 20201 20125 20202
spec 20196 127 20203
subst 20151 20153 20119 20193 20204
refl 20146
law 20206
subst 20150 20145 20119 20205 20207
+ 20135 1
+ 20130 20194
= 20209 20210
* 17 20168
+ 20212 5
+ 20213 1
+ 20212 8
= 20214 20215
all 20216
spec 23 20114 2910
spec 20217 20126 20218
spec 20211 127 20219
subst 20144 20146 20120 20208 20220
refl 20140
law 20222
subst 20143 20139 20120 20221 20223
+ 20136 1
+ 5 20209
= 20225 20226
spec 23 1 2910
spec 22 20127 20228
spec 20227 127 20229
subst 20138 20140 20121 20224 20230
= 20095 9946
= 20094 1
+ 8681 285
+ 51 20234
* 13 20235
+ 8743 621
+ 51 20237
* 11437 20238
= 20239 1
+ 20114 5031
+ 1 20241
+ 20242 20125
+ 20130 1070
+ 5 20244
+ 20245 20133
= 20246 1
+ 20241 20125
+ 1 20248
+ 20244 20133
+ 5 20250
= 20251 8
+ 20244 1
+ 20130 20156
= 20253 20254
spec 20217 5031 20218
spec 20255 20125 20256
refl 20249
law 20258
subst 20252 20248 20127 20257 20259
+ 20245 1
+ 5 20253
= 20261 20262
spec 22 20241 20228
spec 20263 20125 20264
subst 20247 20249 20128 20260 20265
* 1 20235
* 5 20235
+ 20267 20268
* 5 20238
* 17 20238
+ 20270 20271
= 20272 1
+ 20242 20268
+ 20245 20271
= 20275 20261
= 20271 1
* 5 51
* 5 20234
+ 20278 20279
* 17 20237
+ 8450 20281
= 20282 1
+ 5 20279
+ 17 20281
= 20285 25
+ 8743 1
* 17 20287
+ 20131 70
= 20288 20289
* 127 8
+ 163 370
= 20291 20292
all 20293
spec 74 5 2910
spec 20294 8681 20295
spec 20290 285 20296
refl 20284
law 20298
subst 20286 20279 20124 20297 20299
+ 1 20281
= 20282 20301
refl 20280
law 20303
subst 20302 20278 5 14342 20304
subst 20283 20284 20125 20300 20305
* 17 328
+ 8450 70
= 20307 20308
spec 20294 51 20295
spec 20309 20234 20310
subst 20277 20280 20125 20306 20311
refl 20274
law 20313
subst 20276 20268 20125 20312 20314
+ 1 20271
= 20272 20316
= 20270 1
* 1 20234
+ 52 20319
* 5 20237
+ 20278 20321
= 20322 1
+ 1 20319
+ 5 20321
= 20325 8
* 5 20287
+ 20130 59
= 20327 20328
spec 74 1 2910
spec 73 8681 20330
spec 20329 285 20331
refl 20324
law 20333
subst 20326 20319 20241 20332 20334
+ 1 20321
= 20322 20336
refl 20320
law 20338
subst 20337 52 1 4757 20339
subst 20323 20324 20242 20335 20340
* 5 328
+ 20278 59
= 20342 20343
spec 73 51 20330
spec 20344 20234 20345
subst 20318 20320 20242 20341 20346
refl 20269
law 20348
subst 20317 20267 20242 20347 20349
subst 20273 20274 20243 20315 20350
* 11437 1
+ 59 70
= 20352 20353
spec 80 1 2910
spec 79 5 20355
spec 20354 20235 20356
subst 20240 20269 20243 20351 20357
subst 20240 20243 20128 20266 20358
* 13 18379
* 11437 18406
= 20361 20352
= 18406 1
+ 20234 51
+ 20237 51
= 20365 1
+ 51 285
+ 8681 20367
+ 8743 328
+ 51 20287
= 20369 20370
+ 20168 8
+ 20168 1
+ 5 20373
= 20372 20374
all 20375
spec 34 8681 2910
spec 20376 51 20377
spec 20371 285 20378
+ 8681 14638
+ 621 51
+ 8743 20381
= 20382 20287
spec 11093 51 11094
refl 20380
law 20385
subst 20383 14638 20367 20384 20386
+ 20237 1
+ 8743 1549
= 20388 20389
+ 20168 5
+ 20391 1
= 20392 20372
all 20393
spec 23 8681 2910
spec 20394 285 20395
spec 20390 51 20396
subst 20366 20380 20368 20387 20397
subst 20366 20368 20235 20379 20398
s 20234
= 1 20365
+ 20234 0
s 20402
+ 20237 0
s 20404
= 20405 208
add0 20234
law 20407
refl 20403
law 20409
subst 20406 20402 20234 20408 20410
addS 20234 0
law 20412
subst 20366 20403 20400 20411 20413
refl 20364
law 20415
subst 20401 20364 20400 20414 20416
= 18406 208
= 18405 1
* 14624 285
* 20367 621
= 20421 1
+ 285 8681
spec 11093 8681 11094
+ 19779 8681
* 51 621
+ 20426 8743
+ 1 8743
= 20427 20428
spec 56 285 2910
refl 20425
law 20431
subst 20429 19779 285 20430 20432
* 20367 1
+ 55 1363
= 20434 20435
+ 51 5
* 20437 1
+ 55 59
= 20438 20439
all 20440
spec 80 51 2910
spec 20441 142 20442
spec 20436 285 20443
subst 20422 20425 20423 20433 20444
subst 20422 20423 20234 20424 20445
= 18405 5903
= 667 1
= 1 14638
= 14638 1
+ 142 0
s 20451
= 14254 208
add0 142
law 20454
refl 20452
law 20456
subst 20453 20451 142 20455 20457
addS 142 0
law 20459
subst 20450 20452 322 20458 20460
refl 14636
law 20462
subst 20449 14636 322 20461 20463
subst 20448 14636 14624 14641 20464
refl 18378
law 20466
subst 20447 322 14624 20465 20467
subst 20419 20420 20234 20446 20468
refl 18379
law 20470
subst 20418 18378 20234 20469 20471
subst 20363 20400 20364 20417 20472
subst 20363 20364 20235 20399 20473
refl 20360
law 20475
subst 20362 18379 20235 20474 20476
= 20094 18411
refl 20090
law 20479
subst 20478 8 13 11463 20480
subst 20233 20360 20236 20477 20481
subst 20233 20236 20128 20359 20482
refl 20091
law 20484
subst 20232 20090 20128 20483 20485
subst 20123 20129 20121 20231 20486
subst 20122 20091 20121 20487 20485
+ 20118 20242
+ 10608 142
+ 20131 20490
+ 17 20491
+ 20492 20245
= 20493 1
+ 5031 20117
+ 20114 20495
+ 1 20496
+ 5 20497
+ 1070 20491
+ 20130 20499
+ 5 20500
+ 17 20501
= 20502 1
+ 5 20496
+ 1 20504
+ 17 20500
+ 5 20506
= 20507 8
= 20506 1
+ 5 20495
+ 20114 20510
+ 17 20499
+ 20130 20512
= 20513 20149
+ 17 20156
+ 1070 25
= 20515 20516
+ 5 128
= 20184 20518
all 20519
spec 34 5 2910
spec 20520 5031 20521
spec 20517 20117 20522
refl 20511
law 20524
subst 20514 20510 20119 20523 20525
+ 17 20149
+ 20130 25
= 20527 20528
spec 20520 20114 20521
spec 20529 20495 20530
subst 20509 20511 20120 20526 20531
refl 20505
law 20533
subst 20508 20504 20120 20532 20534
spec 20520 1 20521
spec 32 20496 20536
subst 20503 20505 20121 20535 20537
+ 20117 20242
+ 5 20539
+ 20491 20245
+ 17 20541
= 20542 25
= 20541 1
+ 5031 20116
+ 20114 20545
+ 1 20546
+ 20115 20547
+ 1070 20490
+ 20130 20549
+ 5 20550
+ 20131 20551
= 20552 1
+ 20115 20546
+ 1 20554
+ 20131 20550
+ 5 20556
= 20557 8
= 20556 1
+ 20115 20545
+ 20114 20560
+ 20131 20549
+ 20130 20562
= 20563 20149
+ 20131 20156
+ 20131 1
+ 1070 20566
= 20565 20567
+ 20169 1
+ 5 20569
= 20172 20570
all 20571
spec 34 20115 2910
spec 20572 5031 20573
spec 20568 20116 20574
refl 20561
law 20576
subst 20564 20560 20495 20575 20577
+ 20131 20149
+ 20130 20566
= 20579 20580
spec 20572 20114 20573
spec 20581 20545 20582
subst 20559 20561 20496 20578 20583
refl 20555
law 20585
subst 20558 20554 20496 20584 20586
+ 20131 8
+ 5 20566
= 20588 20589
spec 20572 1 20573
spec 20590 20546 20591
subst 20553 20555 20497 20587 20592
+ 20116 20242
+ 20115 20594
+ 20490 20245
+ 20131 20596
= 20597 20566
= 20596 1
+ 5031 127
+ 20114 20600
+ 1 20601
+ 286 20602
+ 1070 142
+ 20130 20604
+ 5 20605
+ 10608 20606
= 20607 1
+ 286 20601
+ 1 20609
+ 10608 20605
+ 5 20611
= 20612 8
= 20611 1
+ 286 20600
+ 20114 20615
+ 10608 20604
+ 20130 20617
= 20618 20149
+ 10608 20156
+ 1070 20165
= 20620 20621
+ 10671 8
+ 10671 1
+ 5 20624
= 20623 20625
all 20626
spec 34 286 2910
spec 20627 5031 20628
spec 20622 127 20629
refl 20616
law 20631
subst 20619 20615 20545 20630 20632
+ 10608 20149
+ 20130 20165
= 20634 20635
spec 20627 20114 20628
spec 20636 20600 20637
subst 20614 20616 20546 20633 20638
refl 20610
law 20640
subst 20613 20609 20546 20639 20641
+ 10608 8
+ 5 20165
= 20643 20644
spec 20627 1 20628
spec 20645 20601 20646
subst 20608 20610 20547 20642 20647
+ 127 20242
+ 286 20649
+ 142 20245
+ 10608 20651
= 20652 20165
= 20651 1
+ 127 20241
+ 1 20655
+ 142 20244
+ 5 20657
= 20658 8
= 20657 1
+ 127 5031
+ 20114 20661
+ 142 1070
+ 20130 20663
= 20664 20149
spec 10616 5031 10617
refl 20662
law 20667
subst 20665 20661 20600 20666 20668
+ 142 20149
+ 20130 143
= 20670 20671
+ 285 8
+ 5 1424
= 20673 20674
all 20675
spec 34 127 2910
spec 20676 20114 20677
spec 20672 5031 20678
subst 20660 20662 20601 20669 20679
refl 20656
law 20681
subst 20659 20655 20601 20680 20682
spec 20676 1 20677
spec 14631 20241 20684
subst 20654 20656 20602 20683 20685
refl 20650
law 20687
subst 20653 20649 20602 20686 20688
+ 20490 1
+ 10608 143
= 20690 20691
+ 10671 5
+ 20693 1
= 20694 20623
all 20695
spec 23 286 2910
spec 20696 127 20697
spec 20692 20242 20698
subst 20599 20650 20603 20689 20699
subst 20599 20603 20547 20648 20700
refl 20595
law 20702
subst 20598 20594 20547 20701 20703
+ 20491 1
+ 20131 20690
= 20705 20706
spec 20174 20116 20175
spec 20707 20242 20708
subst 20544 20595 20548 20704 20709
subst 20544 20548 20497 20593 20710
refl 20540
law 20712
subst 20543 20539 20497 20711 20713
+ 20492 1
+ 17 20705
= 20715 20716
spec 20186 20117 20187
spec 20717 20242 20718
subst 20494 20540 20498 20714 20719
subst 20494 20498 20121 20538 20720
+ 20118 18953
+ 20492 20106
= 20723 20715
= 20106 1
* 20235 1
* 20238 5
= 20727 1
* 20234 1
+ 55 20729
* 20237 5
+ 251 20731
= 20732 1
+ 1 20729
+ 5 20731
= 20735 8
= 20731 1
+ 13812 1363
* 8743 5
+ 20739 6430
= 20740 1
+ 20114 1363
+ 20130 6430
= 20743 20149
= 1600 5903
spec 66 285 2910
spec 20745 1 20746
refl 20742
law 20748
subst 20744 1363 5031 20747 20749
= 20740 11751
= 20739 1
* 142 5031
* 285 1070
= 20754 1
* 5008 285
* 286 1
* 5 1363
= 20757 20758
spec 85 142 7908
spec 20759 285 20760
* 1006 285
* 1790 621
= 20763 5903
spec 13782 1 13783
refl 20762
law 20766
subst 20764 1006 5008 20765 20767
= 1 20763
spec 15813 1 15814
spec 7966 285 20770
subst 20769 20762 20753 20771 20767
subst 20755 20762 20756 20768 20772
subst 20755 20756 20114 20761 20773
* 285 6430
= 20775 1363
refl 13813
law 20777
subst 20776 1363 5031 20747 20778
* 8743 1
* 285 1600
= 20780 20781
spec 15813 285 15814
spec 20782 1 20783
subst 20752 13813 20753 20779 20784
subst 20752 20753 20114 20774 20785
refl 20738
law 20787
subst 20751 13812 20114 20786 20788
subst 20741 20742 20241 20750 20789
* 20237 1
+ 20780 1600
= 20791 20792
* 20391 1
* 20168 1
+ 20795 59
= 20794 20796
all 20797
spec 80 8681 2910
spec 20798 285 20799
spec 20793 1 20800
subst 20737 20738 20241 20790 20801
refl 20734
law 20803
subst 20736 20729 20241 20802 20804
+ 1 20731
= 20732 20806
refl 20730
law 20808
subst 20807 55 1 4438 20809
subst 20733 20734 20242 20805 20810
* 20238 1
+ 55 20791
= 20812 20813
spec 20441 20234 20442
spec 20814 1 20815
subst 20728 20730 20242 20811 20816
= 20106 64
subst 20818 18379 20235 20474 20109
subst 20725 20726 20242 20817 20819
refl 20722
law 20821
subst 20724 18953 20242 20820 20822
+ 1 20106
= 20112 20824
= 20103 1
= 20103 9946
= 20102 1
= 20102 70
refl 20097
law 20830
subst 20829 18379 20235 20474 20831
subst 20828 20268 20125 20312 20832
refl 20098
law 20834
subst 20827 20097 20125 20833 20835
subst 20826 20152 20118 20190 20836
+ 20098 18953
refl 20838
law 20839
subst 20825 20098 20118 20837 20840
subst 20113 20722 20489 20823 20841
subst 20113 20489 20121 20721 20842
subst 20113 20121 20091 20488 20843
subst 20105 18953 17 20111 20844
subst 20096 20098 621 20101 20845
mp 20092 20093 20846
intro 20847
mp 20089 2910 20848
intro 20849
gen 20850
mp 20083 2910 20851
intro 20852
dne 20853
mp 20080 2910 20854
intro 20855
gen 20856
mp 574 20076 20857
intro 20858
dne 20859
mp 588 20070 20860
intro 20861
intro 20862
intro 20863
gen 20864
gen 20865
gen 20866
gen 20867
gen 20868
mp 598 20063 20869
intro 20870
* 770 1917
+ 127 20872
= 20873 1
* 127 127
* 17 20875
* 1 20876
+ 17 2044
+ 5 20878
+ 20877 20879
+ 7898 20880
+ 7889 20881
+ 64 20882
* 5 1917
+ 20884 127
* 20885 322
+ 20886 17
= 1 20887
= 20887 1
+ 20877 20878
+ 7898 20890
+ 7889 20891
+ 64 20892
+ 20893 5
* 5 2039
* 142 142
* 127 20896
* 5 20897
+ 127 4439
+ 20898 20899
+ 7900 20900
+ 20895 20901
+ 7904 20902
+ 20903 17
= 20904 1
+ 20892 5
+ 64 20906
+ 20902 17
+ 7904 20908
+ 7904 1
= 20909 20910
= 20908 1
+ 20891 5
+ 7889 20913
+ 20901 17
+ 20895 20915
+ 20895 1
= 20916 20917
= 20915 1
+ 20890 5
+ 7898 20920
+ 20900 17
+ 7900 20922
+ 7900 1
= 20923 20924
= 20922 1
+ 20878 5
+ 20877 20927
+ 20899 17
+ 20898 20929
+ 20898 1
= 20930 20931
= 20929 1
+ 5 2044
+ 17 20934
+ 127 25
+ 17 128
= 20936 20937
spec 14632 5 14633
spec 20938 2044 20939
+ 2044 5
+ 17 20941
+ 4439 17
+ 127 20943
= 20944 128
+ 4439 1
+ 1 4439
= 20946 20947
spec 15 2044 2910
spec 20948 5 20949
refl 20942
law 20951
subst 20945 20941 20934 20950 20952
+ 20899 1
+ 127 20946
= 20954 20955
spec 14648 2044 14649
spec 20956 5 20957
subst 20933 20942 20935 20953 20958
subst 20933 20935 20879 20940 20959
refl 20928
law 20961
subst 20932 20927 20879 20960 20962
+ 20900 1
+ 20898 20954
= 20964 20965
* 285 285
* 142 20967
* 17 20968
+ 20969 5
+ 20970 1
+ 20969 8
= 20971 20972
all 20973
spec 23 20877 2910
spec 20974 20878 20975
spec 20966 5 20976
subst 20926 20928 20880 20963 20977
refl 20921
law 20979
subst 20925 20920 20880 20978 20980
+ 20901 1
+ 7900 20964
= 20982 20983
* 17 8681
+ 20985 5
+ 20986 1
+ 20985 8
= 20987 20988
all 20989
spec 23 7898 2910
spec 20990 20890 20991
spec 20984 5 20992
subst 20919 20921 20881 20981 20993
refl 20914
law 20995
subst 20918 20913 20881 20994 20996
+ 20902 1
+ 20895 20982
= 20998 20999
* 17 901
+ 21001 5
+ 21002 1
+ 21001 8
= 21003 21004
all 21005
spec 23 7889 2910
spec 21006 20891 21007
spec 21000 5 21008
subst 20912 20914 20882 20997 21009
refl 20907
law 21011
subst 20911 20906 20882 21010 21012
+ 20903 1
+ 7904 20998
= 21014 21015
+ 20941 1
+ 2044 8
= 21017 21018
all 21019
spec 23 64 2910
spec 21020 20892 21021
spec 21016 5 21022
subst 20905 20907 20883 21013 21023
= 20887 42
= 20886 1
+ 7898 17
+ 64 21027
* 21028 14580
+ 7900 127
+ 7904 21030
* 21031 14624
= 21032 1
+ 64 7889
+ 21034 20891
+ 7904 20895
+ 21036 1
+ 7904 20917
= 21037 21038
spec 21020 7889 21021
spec 21039 20891 21040
* 64 14580
* 21027 14580
+ 21042 21043
* 7904 14624
* 21030 14624
+ 21045 21046
= 21047 1
+ 21034 21043
+ 21036 21046
= 21050 21037
= 21046 1
+ 7898 20877
+ 21053 20878
+ 7900 20898
+ 21055 1
+ 7900 20931
= 21056 21057
spec 20990 20877 20991
spec 21058 20878 21059
* 7898 14580
* 17 14580
+ 21061 21062
* 7900 14624
* 127 14624
+ 21064 21065
= 21066 1
+ 21053 21062
+ 21055 21065
= 21069 21056
= 21065 1
+ 8450 2044
* 127 51
+ 21073 4439
= 21074 20947
refl 21072
law 21076
subst 21075 8450 17 8451 21077
* 127 328
+ 21073 370
= 21079 21080
* 142 8
+ 1822 1006
= 21082 21083
all 21084
spec 74 17 2910
spec 21085 51 21086
spec 21081 127 21087
subst 21071 21072 20878 21078 21088
refl 21068
law 21090
subst 21070 21062 20878 21089 21091
+ 1 21065
= 21066 21093
= 21064 1
* 7898 51
* 7898 127
+ 21096 21097
* 7900 51
* 7900 142
+ 21099 21100
= 21101 1
+ 7898 21097
+ 7900 21100
= 21104 20924
= 21100 1
* 2044 127
* 1 21107
* 4439 142
* 5 21109
= 21110 59
spec 8930 127 8931
refl 21108
law 21113
subst 21111 21107 20876 21112 21114
* 7900 1
* 5 8928
= 21116 21117
spec 85 2044 7908
spec 21118 127 21119
subst 21106 21108 20877 21115 21120
refl 21103
law 21122
subst 21105 21097 20877 21121 21123
+ 1 21100
= 21101 21125
spec 53 7898 2910
refl 21098
law 21128
subst 21126 21096 7898 21127 21129
subst 21102 21103 21053 21124 21130
* 7900 328
+ 21099 21116
= 21132 21133
* 20985 8
* 20985 5
* 20985 1
+ 21136 21137
= 21135 21138
all 21139
spec 74 7898 2910
spec 21140 51 21141
spec 21134 127 21142
subst 21095 21098 21053 21131 21143
refl 21063
law 21145
subst 21094 21061 21053 21144 21146
subst 21067 21068 21054 21092 21147
* 21030 1
+ 21116 370
= 21149 21150
* 20986 1
+ 21137 59
= 21152 21153
all 21154
spec 80 7898 2910
spec 21155 17 21156
spec 21151 14580 21157
subst 21052 21063 21054 21148 21158
subst 21052 21054 20891 21060 21159
refl 21049
law 21161
subst 21051 21043 20891 21160 21162
+ 1 21046
= 21047 21164
= 21045 1
* 64 51
* 64 127
+ 21167 21168
* 7904 51
* 7904 142
+ 21170 21171
= 21172 1
+ 64 21168
+ 7904 21171
= 21175 20910
spec 7907 127 7909
refl 21174
law 21178
subst 21176 21168 7889 21177 21179
+ 1 21171
= 21172 21181
spec 53 64 2910
refl 21169
law 21184
subst 21182 21167 64 21183 21185
subst 21173 21174 21034 21180 21186
* 7904 328
+ 21170 7905
= 21188 21189
* 2044 8
* 2044 5
+ 21192 8896
= 21191 21193
all 21194
spec 74 64 2910
spec 21195 51 21196
spec 21190 127 21197
subst 21166 21169 21034 21187 21198
refl 21044
law 21200
subst 21165 21042 21034 21199 21201
subst 21048 21049 21035 21163 21202
* 21031 1
+ 7905 21149
= 21204 21205
* 20941 1
+ 8896 59
= 21207 21208
all 21209
spec 80 64 2910
spec 21210 21027 21211
spec 21206 14580 21212
subst 21033 21044 21035 21203 21213
subst 21033 21035 20893 21041 21214
* 21028 412
* 21031 322
= 21217 21204
= 322 1
spec 10616 51 10617
= 1 14636
= 14636 1
= 20452 208
refl 14604
law 21224
subst 21223 9448 127 9450 21225
addS 127 0
law 21227
subst 21222 14604 412 21226 21228
refl 14600
law 21230
subst 21221 14600 412 21229 21231
subst 21219 14600 14580 21220 21232
refl 21216
law 21234
subst 21218 412 14580 21233 21235
* 1 322
= 20886 21237
= 20885 1
+ 64 7898
+ 21240 17
+ 7904 7900
+ 21242 1
+ 7904 20924
= 21243 21244
spec 21020 7898 21021
spec 21245 17 21246
= 20885 11021
= 20884 1
* 1 20934
* 5 25
+ 7904 59
= 21251 21252
spec 73 5 20330
spec 21253 2044 21254
= 20884 59
= 1917 1
= 1917 42
refl 554
law 21259
subst 21258 462 2044 7942 21260
subst 21257 20941 20934 20950 21261
refl 557
law 21263
subst 21256 554 20934 21262 21264
subst 21249 21250 21240 21255 21265
refl 558
law 21267
subst 21248 557 21240 21266 21268
subst 21239 21241 21028 21247 21269
refl 559
law 21271
subst 21238 558 21028 21270 21272
subst 21026 21216 21029 21236 21273
subst 21026 21029 20893 21215 21274
refl 560
law 21276
subst 21025 559 20893 21275 21277
subst 20889 20894 20883 21024 21278
subst 20888 560 20883 21279 21277
+ 20877 20934
+ 7898 21281
+ 7889 21282
+ 64 21283
+ 17 21284
+ 17 4439
+ 20898 21286
+ 7900 21287
+ 20895 21288
+ 7904 21289
+ 127 21290
= 21291 1
+ 17 21283
+ 64 21293
+ 127 21289
+ 7904 21295
= 21296 20910
= 21295 1
+ 17 21282
+ 7889 21299
+ 127 21288
+ 20895 21301
= 21302 20917
= 21301 1
+ 17 21281
+ 7898 21305
+ 127 21287
+ 7900 21307
= 21308 20924
= 21307 1
+ 20877 20935
+ 127 21286
+ 20898 21312
= 21313 20931
refl 21311
law 21315
subst 21314 20935 20879 20940 21316
+ 127 20931
+ 20898 128
= 21318 21319
spec 14632 20877 14633
spec 21320 20934 21321
subst 21310 21311 20880 21317 21322
refl 21306
law 21324
subst 21309 21305 20880 21323 21325
+ 127 20924
+ 7900 128
= 21327 21328
spec 14632 7898 14633
spec 21329 21281 21330
subst 21304 21306 20881 21326 21331
refl 21300
law 21333
subst 21303 21299 20881 21332 21334
+ 127 20917
+ 20895 128
= 21336 21337
spec 14632 7889 14633
spec 21338 21282 21339
subst 21298 21300 20882 21335 21340
refl 21294
law 21342
subst 21297 21293 20882 21341 21343
+ 127 20910
+ 7904 128
= 21345 21346
spec 14632 64 14633
spec 21347 21283 21348
subst 21292 21294 20883 21344 21349
= 20873 128
= 20872 1
+ 1 1171
+ 51 21353
* 21354 20934
+ 5 7947
+ 51 21356
* 21357 21286
= 21358 1
+ 7889 21053
+ 64 21360
+ 20934 21361
+ 20895 21055
+ 7904 21363
+ 21286 21364
= 21365 1
+ 20877 2044
+ 7898 21367
+ 7889 21368
+ 64 21369
+ 5 21370
+ 20898 4439
+ 7900 21372
+ 20895 21373
+ 7904 21374
+ 17 21375
= 21376 1
+ 5 21369
+ 64 21378
+ 17 21374
+ 7904 21380
= 21381 20910
= 21380 1
+ 5 21368
+ 7889 21384
+ 17 21373
+ 20895 21386
= 21387 20917
= 21386 1
+ 5 21367
+ 7898 21390
+ 17 21372
+ 7900 21392
= 21393 20924
+ 17 20931
+ 20898 25
= 21395 21396
spec 20520 20877 20521
spec 21397 2044 21398
refl 21391
law 21400
subst 21394 21390 21281 21399 21401
+ 17 20924
+ 7900 25
= 21403 21404
spec 20520 7898 20521
spec 21405 21367 21406
subst 21389 21391 21282 21402 21407
refl 21385
law 21409
subst 21388 21384 21282 21408 21410
+ 17 20917
+ 20895 25
= 21412 21413
spec 20520 7889 20521
spec 21414 21368 21415
subst 21383 21385 21283 21411 21416
refl 21379
law 21418
subst 21382 21378 21283 21417 21419
+ 17 20910
+ 7904 25
= 21421 21422
spec 20520 64 20521
spec 21423 21369 21424
subst 21377 21379 21284 21420 21425
+ 2044 21361
+ 5 21427
+ 4439 21364
+ 17 21429
= 21430 25
= 21429 1
+ 2044 21360
+ 64 21433
+ 4439 21363
+ 7904 21435
= 21436 20910
= 21435 1
+ 2044 21053
+ 7889 21439
+ 4439 21055
+ 20895 21441
= 21442 20917
= 21441 1
+ 2044 20877
+ 7898 21445
+ 4439 20898
+ 7900 21447
= 21448 20924
spec 20948 20877 20949
refl 21446
law 21451
subst 21449 21445 21367 21450 21452
+ 4439 20924
+ 7900 20946
= 21454 21455
+ 8681 8
+ 8681 1
+ 5 21458
= 21457 21459
all 21460
spec 34 2044 2910
spec 21461 7898 21462
spec 21456 20877 21463
subst 21444 21446 21368 21453 21464
refl 21440
law 21466
subst 21443 21439 21368 21465 21467
+ 4439 20917
+ 20895 20946
= 21469 21470
spec 21461 7889 21462
spec 21471 21053 21472
subst 21438 21440 21369 21468 21473
refl 21434
law 21475
subst 21437 21433 21369 21474 21476
+ 4439 20910
+ 7904 20946
= 21478 21479
spec 21461 64 21462
spec 21480 21360 21481
subst 21432 21434 21370 21477 21482
refl 21428
law 21484
subst 21431 21427 21370 21483 21485
+ 21286 1
+ 17 20946
= 21487 21488
spec 20186 2044 20187
spec 21489 21361 21490
subst 21366 21428 21371 21486 21491
subst 21366 21371 21284 21426 21492
* 51 20934
* 21353 20934
+ 21494 21495
* 51 21286
* 21356 21286
+ 21497 21498
= 21499 1
+ 20934 21495
+ 21286 21498
= 21502 21487
= 21498 1
+ 7889 20877
+ 21240 21505
+ 20895 20898
+ 21242 21507
= 21508 1
+ 7898 21505
+ 64 21510
+ 7900 21507
+ 7904 21512
= 21513 20910
+ 7900 20917
+ 20895 20924
= 21515 21516
+ 20985 1
+ 5 21518
= 20988 21519
all 21520
spec 34 7898 2910
spec 21521 7889 21522
spec 21517 20877 21523
refl 21511
law 21525
subst 21514 21510 21360 21524 21526
spec 21245 21505 21246
subst 21509 21511 21361 21527 21528
* 1171 20934
+ 21250 21530
* 5 21286
* 7947 21286
+ 21532 21533
= 21534 1
+ 21240 21530
+ 21242 21533
= 21537 21243
= 21533 1
* 1171 5
* 1171 2044
+ 21540 21541
* 7947 17
* 7947 4439
+ 21543 21544
= 21545 1
+ 7889 21541
+ 20895 21544
= 21548 20917
= 21544 1
* 127 2044
* 1 21551
* 142 4439
* 5 21553
= 21554 59
= 21553 1
* 462 127
* 1916 142
= 21558 5008
refl 21557
law 21560
subst 21559 462 2044 7942 21561
= 1 21558
* 142 370
= 8877 21564
spec 7967 17 7968
spec 21565 127 21566
subst 21563 21557 21551 21567 21561
subst 21556 21557 21107 21562 21568
subst 21556 21107 20876 21112 21569
refl 21552
law 21571
subst 21555 21551 20876 21570 21572
spec 7950 2044 7951
subst 21550 21552 20877 21573 21574
refl 21547
law 21576
subst 21549 21541 20877 21575 21577
+ 1 21544
= 21545 21579
= 21543 1
* 5 161
= 21582 59
refl 6919
law 21584
subst 21583 163 7879 13794 21585
spec 7950 5 7951
subst 21581 6919 7889 21586 21587
refl 21542
law 21589
subst 21580 21540 7889 21588 21590
subst 21546 21547 21505 21578 21591
* 7947 25
+ 21543 7948
= 21593 21594
* 2034 8
* 2034 5
* 2034 1
+ 21597 21598
= 21596 21599
all 21600
spec 74 1171 2910
spec 21601 5 21602
spec 21595 2044 21603
subst 21539 21542 21505 21592 21604
refl 21536
law 21606
subst 21538 21530 21505 21605 21607
+ 1 21533
= 21534 21609
refl 21531
law 21611
subst 21610 21250 21240 21255 21612
subst 21535 21536 21506 21608 21613
* 21356 1
+ 59 7948
= 21615 21616
spec 79 1171 20355
spec 21617 20934 21618
subst 21504 21531 21506 21614 21619
subst 21504 21506 21361 21529 21620
refl 21501
law 21622
subst 21503 21495 21361 21621 21623
+ 1 21498
= 21499 21625
= 21497 1
* 51 2044
+ 251 21628
* 51 4439
+ 15296 21630
= 21631 1
+ 5 21628
+ 17 21630
= 21634 25
spec 56 2044 2910
refl 21633
law 21637
subst 21635 21628 2044 21636 21638
+ 1 21630
= 21631 21640
spec 56 5 2910
refl 21629
law 21643
subst 21641 251 5 21642 21644
subst 21632 21633 20934 21639 21645
* 51 25
+ 15296 55
= 21647 21648
* 51 8
+ 251 55
= 21650 21651
all 21652
spec 74 51 2910
spec 21653 5 21654
spec 21649 2044 21655
subst 21627 21629 20934 21646 21656
refl 21496
law 21658
subst 21626 21494 20934 21657 21659
subst 21500 21501 21362 21624 21660
* 21357 1
+ 55 21615
= 21662 21663
spec 20441 21353 20442
spec 21664 20934 21665
subst 21359 21496 21362 21661 21666
subst 21359 21362 21284 21493 21667
* 21354 554
* 21357 1917
= 21670 21662
refl 21669
law 21672
subst 21671 554 20934 21262 21673
* 1 1917
= 20872 21675
= 770 1
+ 21353 51
+ 21356 51
= 21679 1
+ 51 1171
+ 1 21681
+ 5 328
+ 51 8
= 21683 21684
spec 34 1 2910
spec 33 51 21686
spec 21685 1171 21687
+ 1171 51
+ 1 21689
+ 7947 51
+ 5 21691
= 21692 8
+ 7947 1
+ 1 7947
= 21694 21695
spec 15 1171 2910
spec 21696 51 21697
refl 21690
law 21699
subst 21693 21689 21681 21698 21700
+ 21356 1
+ 5 21694
= 21702 21703
spec 22 1171 20228
spec 21704 51 21705
subst 21680 21690 21682 21701 21706
subst 21680 21682 21354 21688 21707
s 21353
= 1 21679
+ 21353 0
s 21711
+ 21356 0
s 21713
= 21714 208
add0 21353
law 21716
refl 21712
law 21718
subst 21715 21711 21353 21717 21719
addS 21353 0
law 21721
subst 21680 21712 21709 21720 21722
refl 21678
law 21724
subst 21710 21678 21709 21723 21725
= 770 208
= 672 1
* 14580 1
* 14624 5
= 21730 1
+ 55 370
+ 251 1822
= 21733 1
+ 1 370
+ 5 1822
= 21736 8
refl 21735
law 21738
subst 21737 370 1171 7956 21739
+ 1 1822
= 21733 21741
refl 21732
law 21743
subst 21742 55 1 4438 21744
subst 21734 21735 21353 21740 21745
* 14624 1
+ 55 1006
= 21747 21748
spec 20441 127 20442
spec 21749 1 21750
subst 21731 21732 21353 21746 21751
= 672 64
refl 417
law 21754
subst 21753 412 14580 21233 21755
subst 21728 21729 21353 21752 21756
refl 553
law 21758
subst 21727 417 21353 21757 21759
subst 21677 21709 21678 21726 21760
subst 21677 21678 21354 21708 21761
refl 555
law 21763
subst 21676 553 21354 21762 21764
subst 21352 21669 21355 21674 21765
subst 21352 21355 21284 21668 21766
refl 556
law 21768
subst 21351 555 21284 21767 21769
subst 20874 21285 20883 21350 21770
subst 20874 20883 560 21280 21771
gen 21772
gen 21773
gen 21774
gen 21775
mp 565 20871 21776
intro 21777
imp 532 19666
all 21779
imp 21780 89
all 21781
imp 21782 89
imp 219 21783
all 21784
spec 21784 1 2910
mp 107 21786 16293
intro 21787
imp 416 19666
all 21789
imp 21790 89
all 21791
imp 21792 89
imp 349 21793
imp 21784 21794
all 21795
imp 16048 543
all 21797
imp 21798 89
all 21799
imp 21800 89
imp 112 21801
ind 21784
s 9837
* 21804 1
* 271 0
s 21806
= 21805 21807
imp 21808 89
all 21809
imp 21810 89
imp 16048 21811
all 21812
spec 21799 0 2910
mp 21813 21814 16063
intro 21815
intro 21816
mp 21802 21803 21817
spec 18912 5 18913
mp 117 21819 18915
mp 349 21820 2910
mp 219 2910 21821
* 18406 17
s 21823
= 19676 21824
imp 21825 89
all 21826
imp 21827 89
imp 9070 21828
all 21829
imp 21830 89
all 21831
imp 21832 89
* 493 5
= 21834 19862
imp 21835 89
all 21836
imp 21837 89
imp 21838 89
all 21839
* 623 5
= 21841 19873
imp 21842 89
all 21843
imp 21844 89
imp 21845 89
all 21846
imp 21847 89
imp 1884 21848
imp 19809 21849
imp 18404 21850
imp 9127 21851
imp 9828 3895
imp 361 21853
all 21854
* 789 5
s 19898
= 21856 21857
imp 21858 89
all 21859
imp 21860 89
imp 21861 89
all 21862
imp 21863 89
imp 349 21864
imp 3328 21865
imp 21855 21866
imp 2469 21867
all 21868
imp 477 2133
imp 361 21870
all 21871
* 822 5
* 17700 1
s 21874
= 21873 21875
imp 21876 89
all 21877
imp 21878 89
imp 21879 89
all 21880
imp 21881 89
imp 349 21882
imp 488 21883
imp 21872 21884
imp 2992 21885
all 21886
all 21887
spec 509 127 2910
spec 21888 17 21889
spec 21869 17 21890
spec 21852 5 21891
mp 473 21892 2910
mp 484 21893 2910
spec 107 17 2910
mp 8963 21894 21895
mp 844 21896 2910
* 20003 17
s 21898
= 20031 21899
imp 21900 89
all 21901
imp 21902 89
imp 12006 21903
all 21904
imp 21905 89
all 21906
imp 21907 89
= 7 893
imp 21909 89
all 21910
imp 21911 89
* 18663 1
* 18694 17
s 21914
= 21913 21915
imp 21916 89
all 21917
imp 21918 89
imp 21912 21919
all 21920
imp 21921 89
all 21922
imp 21923 89
* 142 21899
+ 21925 17
* 20003 21926
s 21927
= 20031 21928
imp 21929 89
all 21930
imp 21931 89
imp 12006 21932
all 21933
* 17 19862
+ 21935 1
spec 21922 21936 2910
* 822 1
= 21938 5
imp 21939 89
all 21940
imp 21941 89
s 20106
* 19725 21943
* 127 21943
+ 21945 5
* 18406 21946
s 21947
= 1 21928
* 20003 1
s 21950
* 142 21951
+ 21952 1
* 20003 21953
s 21954
* 20005 21951
= 21955 21956
* 18694 1
s 21958
* 5 21959
+ 21960 1
* 18694 21961
s 21962
* 18694 5
s 21964
* 21965 21959
= 21963 21966
all 21967
spec 520 18406 2910
spec 21968 127 21969
spec 21957 5 21970
refl 21948
law 21972
subst 21949 21948 21944 21971 21973
imp 4547 89
* 20005 21899
= 20031 21976
imp 21977 89
all 21978
imp 21979 89
* 18694 285
s 21981
= 21938 21982
imp 21983 89
all 21984
imp 21985 89
* 21982 5
= 21938 21987
imp 21988 89
all 21989
imp 21990 89
imp 21986 21991
= 19955 17
imp 21993 89
all 21994
imp 21995 89
= 19955 69
imp 21997 89
all 21998
imp 21999 89
imp 21996 22000
all 22001
* 208 621
s 22003
spec 381 22004 2910
spec 22002 19725 22005
spec 21992 21943 22006
= 21913 21982
imp 22008 89
all 22009
imp 22010 89
imp 6410 22011
spec 22012 1 2910
spec 225 1 2910
spec 224 142 22014
spec 246 142 9071
mp 12006 22016 2910
mp 12303 22015 22017
mp 21975 22018 2910
mp 1925 22013 22019
mp 20035 22007 22020
mp 21980 2910 22021
intro 22022
* 18694 127
s 22024
* 21982 22025
= 21913 22026
imp 22027 89
all 22028
imp 22029 89
subst 1047 1 142 2910 4259
* 893 794
s 22032
* 22033 1
= 22034 5
imp 22035 89
all 22036
imp 22037 89
* 21943 19725
= 1 21976
* 20005 1
* 1 20005
= 22041 22042
spec 66 19725 2910
spec 22043 21943 22044
refl 21944
law 22046
subst 22040 21944 22039 22045 22047
* 17670 1
= 22049 21899
imp 22050 89
all 22051
imp 22052 89
= 22034 22025
imp 22054 89
all 22055
imp 22056 89
* 22025 5
= 22034 22058
imp 22059 89
all 22060
imp 22061 89
imp 22057 22062
* 1376 827
s 22064
* 22065 1
= 22066 17
imp 22067 89
all 22068
imp 22069 89
= 22066 69
imp 22071 89
all 22072
imp 22073 89
imp 22070 22074
all 22075
spec 381 17641 2910
spec 22076 21943 22077
spec 22063 19725 22078
* 17641 17
= 22080 21943
spec 22051 17 2910
mp 22081 22082 2910
intro 22083
mp 22053 22079 22084
subst 22038 22039 21944 22048 22085
subst 22030 142 1 22031 22086
mp 21980 2910 22087
intro 22088
mp 21975 22023 22089
intro 22090
dne 22091
subst 21942 21944 21948 21974 22092
intro 22093
gen 22094
mp 21934 21937 22095
intro 22096
mp 21924 2910 22097
intro 22098
gen 22099
mp 21837 2910 22100
intro 22101
dne 22102
mp 21908 2910 22103
intro 22104
gen 22105
mp 21840 21897 22106
intro 22107
dne 22108
mp 21833 2910 22109
intro 22110
gen 22111
mp 21782 21822 22112
intro 22113
dne 22114
intro 22115
intro 22116
gen 22117
mp 21796 21818 22118
mp 21785 21788 22119
intro 22120
intro 22121
gen 22122
gen 22123
mp 552 21778 22124
intro 22125
s 163
* 17 22127
+ 22128 5
* 127 22129
s 22130
= 22131 1
* 17 17
* 5 22133
* 1 22134
+ 1459 7904
+ 22135 22136
+ 51 22137
s 462
* 22139 22127
= 1 22140
= 22140 1
+ 51 7904
+ 51 1459
* 22143 22144
+ 51 2044
+ 51 7879
* 22146 22147
= 22148 1
+ 22135 7904
+ 22144 22150
* 5 20876
+ 22152 2044
+ 22147 22153
= 22154 1
+ 1459 22150
+ 51 22156
+ 7879 22153
+ 51 22158
= 22159 328
+ 22152 1
+ 7879 22161
+ 7879 1
+ 22152 22163
= 22162 22164
+ 2039 8
+ 2039 1
+ 5 22167
= 22166 22168
all 22169
spec 34 1459 2910
spec 22170 22135 22171
spec 22165 7904 22172
refl 22157
law 22174
subst 22160 22156 22137 22173 22175
+ 22147 1
+ 51 22163
= 22177 22178
+ 20437 1
= 22180 21684
all 22181
spec 23 51 2910
spec 22182 1459 22183
spec 22179 22150 22184
subst 22155 22157 22138 22176 22185
* 51 22144
* 7904 22144
+ 22187 22188
* 51 22147
* 2044 22147
+ 22190 22191
= 22192 1
+ 22144 22188
+ 22147 22191
= 22195 22177
= 22191 1
+ 7904 22135
+ 2044 1
+ 1 2044
= 22199 22200
spec 15 7904 2910
spec 22201 22135 22202
* 7904 1459
+ 21170 22204
* 2044 51
* 2044 7879
+ 22206 22207
= 22208 1
+ 7904 22204
+ 2044 22207
= 22211 22199
= 22207 1
* 1 22133
* 5 22214
* 5 20875
* 17 22216
= 22217 1
* 64 22133
spec 7907 22133 7909
* 59 22133
* 69 20875
* 1 20875
= 22222 22223
refl 22221
law 22225
subst 22224 59 64 7917 22226
= 1 22222
spec 84 22133 7927
subst 22228 22221 22215 22229 22226
subst 22218 22221 22219 22227 22230
subst 22218 22219 22135 22220 22231
* 17 1459
* 5 22233
* 127 7879
* 17 22235
= 22236 70
= 22235 1
* 1459 17
spec 8905 17 8906
* 70 17
* 163 127
= 22242 1171
refl 22241
law 22244
subst 22243 70 1459 8536 22245
= 1 22242
spec 7924 17 8917
subst 22247 22241 22233 22248 22245
subst 22238 22241 22239 22246 22249
subst 22238 22239 22214 22240 22250
refl 22234
law 22252
subst 22237 22233 22214 22251 22253
spec 10747 1459 10748
subst 22213 22234 22215 22254 22255
subst 22213 22215 22135 22232 22256
refl 22210
law 22258
subst 22212 22204 22135 22257 22259
+ 1 22207
= 22208 22261
spec 53 7904 2910
refl 22205
law 22264
subst 22262 21170 7904 22263 22265
subst 22209 22210 22198 22260 22266
* 2044 328
+ 22206 8896
= 22268 22269
* 4439 8
+ 8897 8928
= 22271 22272
all 22273
spec 74 7904 2910
spec 22274 51 22275
spec 22270 1459 22276
subst 22197 22205 22198 22267 22277
subst 22197 22198 22150 22203 22278
refl 22194
law 22280
subst 22196 22188 22150 22279 22281
+ 1 22191
= 22192 22283
= 22190 1
* 51 51
* 51 1459
+ 22286 22287
* 51 7879
+ 22286 22289
= 22290 1
+ 51 22287
+ 51 22289
= 22293 328
spec 56 1459 2910
refl 22292
law 22296
subst 22294 22287 1459 22295 22297
+ 1 22289
= 22290 22299
spec 56 51 2910
refl 22288
law 22302
subst 22300 22286 51 22301 22303
subst 22291 22292 22144 22298 22304
* 51 328
+ 22286 55
= 22306 22307
spec 21653 51 21654
spec 22308 1459 22309
subst 22285 22288 22144 22305 22310
refl 22189
law 22312
subst 22284 22187 22144 22311 22313
subst 22193 22194 22151 22282 22314
* 22146 1
+ 55 8896
= 22316 22317
spec 20441 7904 20442
spec 22318 22144 22319
subst 22149 22189 22151 22315 22320
subst 22149 22151 22138 22186 22321
* 22143 511
* 22146 22127
= 22324 22316
= 22127 1
+ 1459 51
+ 1 7879
= 22163 22328
spec 15 1459 2910
spec 22329 51 22330
s 1459
+ 7879 51
= 1 22333
= 22333 1
+ 1459 0
s 22336
+ 7879 0
s 22338
= 22339 208
add0 1459
law 22341
refl 22337
law 22343
subst 22340 22336 1459 22342 22344
addS 1459 0
law 22346
subst 22335 22337 22332 22345 22347
refl 22327
law 22349
subst 22334 22327 22332 22348 22350
= 22127 208
refl 511
law 22353
subst 22352 70 1459 8536 22354
subst 22326 22332 22327 22351 22355
subst 22326 22327 22144 22331 22356
refl 22323
law 22358
subst 22325 511 22144 22357 22359
* 1 22127
= 22140 22361
= 22139 1
+ 7904 51
spec 22201 51 22202
s 7904
+ 2044 51
= 1 22367
= 22367 1
+ 7904 0
s 22370
+ 2044 0
s 22372
= 22373 208
add0 7904
law 22375
refl 22371
law 22377
subst 22374 22370 7904 22376 22378
addS 7904 0
law 22380
subst 22369 22371 22366 22379 22381
refl 22364
law 22383
subst 22368 22364 22366 22382 22384
= 22139 208
refl 516
law 22387
subst 22386 69 7904 8418 22388
subst 22363 22366 22364 22385 22389
subst 22363 22364 22143 22365 22390
refl 517
law 22392
subst 22362 516 22143 22391 22393
subst 22142 22323 22145 22360 22394
subst 22142 22145 22138 22322 22395
subst 22141 517 22138 22396 22393
+ 22137 51
+ 7879 2044
+ 22152 22399
+ 22400 51
= 22401 1
+ 51 22136
+ 22135 22403
+ 22152 328
+ 51 22161
= 22405 22406
* 17 20897
+ 22408 8
+ 22408 1
+ 5 22410
= 22409 22411
all 22412
spec 34 22135 2910
spec 22413 51 22414
spec 22407 22136 22415
+ 22136 51
+ 22135 22417
+ 22399 51
+ 22152 22419
= 22420 22161
= 22419 1
+ 1459 22143
+ 7879 328
= 22424 22178
spec 22170 51 22171
spec 22425 7904 22426
+ 1459 22364
+ 7879 22367
= 22429 22163
refl 22428
law 22431
subst 22430 22364 22143 22365 22432
+ 22399 1
+ 7879 22199
= 22434 22435
+ 2039 5
+ 22437 1
= 22438 22166
all 22439
spec 23 1459 2910
spec 22440 7904 22441
spec 22436 51 22442
subst 22422 22428 22423 22433 22443
subst 22422 22423 22403 22427 22444
refl 22418
law 22446
subst 22421 22417 22403 22445 22447
+ 22400 1
+ 22152 22434
= 22449 22450
+ 22408 5
+ 22452 1
= 22453 22409
all 22454
spec 23 22135 2910
spec 22455 22136 22456
spec 22451 51 22457
subst 22402 22418 22404 22448 22458
subst 22402 22404 22138 22416 22459
s 22137
= 1 22401
+ 22137 0
s 22463
+ 22400 0
s 22465
= 22466 208
add0 22137
law 22468
refl 22464
law 22470
subst 22467 22463 22137 22469 22471
addS 22137 0
law 22473
subst 22402 22464 22461 22472 22474
refl 22398
law 22476
subst 22462 22398 22461 22475 22477
= 22131 208
= 22130 1
* 1 7904
+ 22481 5
+ 1 22482
* 17 22483
+ 7895 17
+ 5 22485
* 127 22486
= 22487 1
* 17 22482
+ 70 22489
* 127 22485
+ 163 22491
= 22492 1
+ 1459 22489
+ 7879 22491
= 22495 22163
= 22491 1
* 17 22481
+ 22498 69
* 127 7895
+ 22500 462
= 22501 1
+ 22135 69
+ 22152 462
= 22504 22161
refl 22503
law 22506
subst 22505 69 7904 8418 22507
+ 1 462
= 22501 22509
= 22500 1
* 17 7904
* 1 22512
* 5 21551
= 22514 59
= 21551 1
* 7904 17
spec 10747 17 10748
* 69 17
= 21557 1171
refl 22519
law 22521
subst 22520 69 7904 8418 22522
= 1 21557
spec 10757 17 10758
subst 22524 22519 22512 22525 22522
subst 22516 22519 22517 22523 22526
subst 22516 22517 22134 22518 22527
refl 22513
law 22529
subst 22515 22512 22134 22528 22530
* 1459 7904
spec 8905 7904 8906
* 70 7904
* 163 2044
= 22535 7898
refl 22534
law 22537
subst 22536 70 1459 8536 22538
= 1 22535
spec 7924 7904 8917
subst 22540 22534 22498 22541 22538
subst 22511 22534 22532 22539 22542
subst 22511 22532 22513 22533 22543
subst 22511 22513 22135 22531 22544
refl 22499
law 22546
subst 22510 22498 22135 22545 22547
subst 22502 22503 22150 22508 22548
+ 7895 1
* 127 22550
+ 22500 370
= 22551 22552
spec 21085 22481 21086
spec 22553 5 22554
subst 22497 22499 22150 22549 22555
refl 22494
law 22557
subst 22496 22489 22150 22556 22558
+ 1 22491
= 22492 22560
refl 22490
law 22562
subst 22561 70 1459 8536 22563
subst 22493 22494 22156 22559 22564
spec 21085 1 21086
spec 20293 22482 22566
subst 22488 22490 22156 22565 22567
subst 22488 22156 22137 22173 22568
= 22130 370
= 22129 1
+ 22482 1
+ 22485 5
= 22573 1
+ 22481 13
+ 7895 8
+ 5 22550
= 22576 22577
* 17 4439
+ 22579 8
+ 22579 1
+ 5 22581
= 22580 22582
all 22583
spec 34 22481 2910
spec 22584 1 22585
spec 22578 5 22586
+ 22481 8
+ 7895 18
= 22589 22550
refl 22588
law 22591
subst 22590 8 13 11463 22592
+ 22485 1
+ 7895 25
= 22594 22595
+ 22579 5
+ 22597 1
= 22598 22580
all 22599
spec 23 22481 2910
spec 22600 5 22601
spec 22596 1 22602
subst 22574 22588 22575 22593 22603
subst 22574 22575 22483 22587 22604
= 22129 13
= 22128 1
* 5 22144
* 17 22147
= 22609 1
+ 5 22481
spec 9558 22481 9559
* 5 1459
+ 20278 22613
* 17 7879
+ 8450 22615
= 22616 1
+ 5 22613
+ 17 22615
= 22619 25
= 22615 1
* 64 17
spec 7907 17 7909
* 59 17
* 69 127
= 22625 1171
refl 22624
law 22627
subst 22626 59 64 7917 22628
= 1 22625
spec 84 17 7927
subst 22630 22624 22613 22631 22628
subst 22621 22624 22622 22629 22632
subst 22621 22622 22481 22623 22633
refl 22618
law 22635
subst 22620 22613 22481 22634 22636
+ 1 22615
= 22616 22638
refl 22614
law 22640
subst 22639 20278 5 14342 22641
subst 22617 22618 22611 22637 22642
spec 20309 1459 20310
subst 22610 22614 22611 22643 22644
subst 22610 22611 22482 22612 22645
= 22128 70
refl 512
law 22648
subst 22647 511 22144 22357 22649
subst 22607 22608 22482 22646 22650
refl 513
law 22652
subst 22606 512 22482 22651 22653
subst 22571 22572 22483 22605 22654
refl 514
law 22656
subst 22570 513 22483 22655 22657
subst 22480 22484 22137 22569 22658
refl 515
law 22660
subst 22479 514 22137 22659 22661
subst 22132 22461 22398 22478 22662
subst 22132 22398 22138 22460 22663
subst 22132 22138 517 22397 22664
gen 22665
gen 22666
gen 22667
mp 521 22126 22668
intro 22669
* 17025 5
* 17641 1
s 22672
= 22671 22673
imp 22674 89
all 22675
imp 22676 89
imp 22677 89
all 22678
imp 22679 89
= 58 285
imp 22681 89
all 22682
spec 18403 208 2910
spec 356 1 2910
mp 356 22684 22685
spec 9078 127 9091
+ 208 5
= 22688 17
spec 530 5 2910
+ 6 17
= 22691 1
+ 51 13
+ 183 5
= 1 22694
= 22694 1
+ 14578 5
= 22697 1
+ 51 18
= 22699 328
refl 21684
law 22701
subst 22700 8 13 11463 22702
+ 14578 1
+ 51 25
= 22704 22705
spec 22182 5 22183
spec 22706 1 22707
subst 22698 21684 22693 22703 22708
= 22694 13
= 183 1
spec 9558 51 9559
= 1 14598
= 14598 1
= 14603 208
refl 16190
law 22716
subst 22715 10532 5 10534 22717
addS 5 0
law 22719
subst 22714 16190 6 22718 22720
refl 16186
law 22722
subst 22713 16186 6 22721 22723
subst 22711 16186 20437 22712 22724
refl 7
law 22726
subst 22710 6 20437 22725 22727
subst 22696 22180 22693 22709 22728
subst 22695 7 22693 22729 22727
+ 328 5
spec 22182 1 22183
spec 22181 5 22732
= 22691 42
refl 22688
law 22735
subst 22734 208 328 16210 22736
subst 22692 22731 22693 22733 22737
subst 22692 22693 7 22730 22738
subst 22692 7 17 2910 22739
mp 22689 22690 22740
intro 22741
mp 532 22687 22742
mp 5977 22743 2910
mp 1884 22686 22744
* 18545 5
s 22049
= 22746 22747
imp 22748 89
all 22749
imp 22750 89
imp 22751 89
all 22752
imp 22753 89
* 17025 1
* 17024 17024
* 17024 22756
s 22757
= 22755 22758
imp 22759 89
all 22760
= 328 17024
imp 22762 89
all 22763
imp 22764 89
spec 460 489 2910
= 328 672
imp 22767 89
all 22768
imp 22769 89
imp 361 22770
imp 9772 22771
spec 368 183 2910
spec 22772 285 22773
mp 9768 22774 19840
mp 2469 22775 2910
mp 22765 22766 22776
* 667 794
s 22778
* 22779 5
s 22034
= 22780 22781
imp 22782 89
all 22783
imp 22784 89
imp 22785 89
all 22786
imp 22787 89
* 322 17
* 322 18544
* 22789 22790
+ 22791 5
* 18545 22792
= 22793 22747
imp 22794 89
all 22795
imp 22796 89
* 412 17024
* 9863 22798
+ 22799 1
spec 22786 22800 2910
* 17025 22800
* 17641 22799
s 22803
= 22802 22804
spec 22795 22799 2910
= 22793 1
* 17025 22799
+ 22808 22755
* 18545 22791
+ 22810 22746
= 22811 1
+ 22808 22758
* 18544 18544
* 18544 22814
s 22815
+ 22810 22816
= 22817 1
* 622 22799
s 22819
+ 22808 22820
* 17579 22791
s 22822
+ 22810 22823
= 22824 1
+ 17025 622
* 22826 22799
s 22827
+ 18545 17579
* 22829 22791
s 22830
* 1 22791
s 22832
= 22831 22833
= 1 17670
= 17670 1
+ 412 183
* 22837 621
s 22838
+ 322 412
* 22840 628
s 22841
= 22842 1
+ 17024 622
s 22844
= 1 22829
+ 18545 1
+ 18544 1
s 22848
= 22847 22849
spec 11 17024 2910
spec 22850 622 22851
refl 22826
law 22853
subst 22846 22826 22845 22852 22854
= 22842 208
* 22840 1
+ 675 417
= 22857 22858
+ 667 5
* 22860 1
+ 19130 59
= 22861 22862
all 22863
spec 80 412 2910
spec 22864 183 22865
spec 22859 621 22866
refl 22839
law 22868
subst 22856 22838 22844 22867 22869
subst 22843 22845 22826 22855 22870
s 5905
= 17670 22872
+ 412 17
s 22874
= 1 22840
addS 412 17
law 22877
refl 22837
law 22879
subst 22876 22837 22875 22878 22880
= 667 208
+ 322 127
= 1 22883
refl 22874
law 22885
subst 22884 22874 142 2910 22886
refl 322
law 22888
subst 22882 142 22874 22887 22889
subst 20448 22875 22837 22881 22890
refl 17641
law 22892
subst 22873 322 22837 22891 22893
subst 22836 22839 22826 22871 22894
subst 22835 17641 22826 22895 22893
refl 22828
law 22897
subst 22834 22826 17641 22896 22898
+ 22808 22819
s 22900
+ 22810 22822
s 22902
= 22903 208
= 1 22830
* 22829 1
* 18545 1
* 17579 1
+ 22907 22908
= 22906 22909
+ 22779 5
* 22911 1
* 22779 1
+ 22913 59
= 22912 22914
all 22915
spec 80 17025 2910
spec 22916 622 22917
spec 22910 22799 22918
refl 22827
law 22920
subst 22905 22827 22900 22919 22921
refl 22901
law 22923
subst 22904 22900 22827 22922 22924
addS 22808 22819
law 22926
subst 22825 22901 22828 22925 22927
subst 22825 22828 22804 22899 22928
+ 22810 208
= 22817 22930
= 1 22822
= 22822 1
* 183 9863
* 621 22798
* 22934 22935
* 628 22790
* 1 22937
= 22938 22815
* 412 22789
= 1 22940
= 22940 1
* 412 9849
* 412 17
* 322 22944
= 22945 675
refl 22943
law 22947
subst 22946 9849 621 2910 22948
+ 7895 7879
+ 7904 22950
+ 5 22951
= 1 22945
= 22945 1
+ 5 7904
* 14580 22955
* 14624 20878
= 22957 1
+ 22955 22950
+ 20878 1
+ 17 22199
= 22960 22961
spec 20186 7904 20187
spec 22962 22950 22963
* 51 22955
* 127 22955
+ 22965 22966
* 51 20878
* 142 20878
+ 22968 22969
= 22970 1
+ 22955 22966
+ 20878 22969
= 22973 22960
= 22969 1
+ 7879 7895
+ 1 2039
= 22167 22977
spec 15 7879 2910
spec 22978 7895 22979
* 127 7904
+ 163 22981
* 142 2044
+ 161 22983
= 22984 1
+ 7879 22981
+ 2039 22983
= 22987 22167
= 22983 1
* 5 462
* 17 1916
= 22991 70
refl 22990
law 22993
subst 22992 462 2044 7942 22994
* 7879 17
spec 7980 17 7981
* 163 17
* 161 127
= 22999 1171
refl 22998
law 23001
subst 23000 163 7879 13794 23002
= 1 22999
spec 13800 17 13801
subst 23004 22998 22981 23005 23002
subst 22989 22998 22996 23003 23006
subst 22989 22996 22990 22997 23007
subst 22989 22990 7895 22995 23008
refl 22986
law 23010
subst 22988 22981 7895 23009 23011
+ 1 22983
= 22984 23013
refl 22982
law 23015
subst 23014 163 7879 13794 23016
subst 22985 22986 22976 23012 23017
* 142 25
+ 161 1006
= 23019 23020
* 285 8
+ 1790 1363
= 23022 23023
all 23024
spec 74 127 2910
spec 23025 5 23026
spec 23021 7904 23027
subst 22975 22982 22976 23018 23028
subst 22975 22976 22950 22980 23029
refl 22972
law 23031
subst 22974 22966 22950 23030 23032
+ 1 22969
= 22970 23034
= 22968 1
* 51 7904
+ 251 23037
+ 15296 21628
= 23039 1
+ 5 23037
+ 17 21628
= 23042 25
spec 56 7904 2910
refl 23041
law 23045
subst 23043 23037 7904 23044 23046
+ 1 21628
= 23039 23048
refl 23038
law 23050
subst 23049 251 5 21642 23051
subst 23040 23041 22955 23047 23052
spec 21649 7904 21655
subst 23036 23038 22955 23053 23054
refl 22967
law 23056
subst 23035 22965 22955 23055 23057
subst 22971 22972 22959 23033 23058
spec 21749 22955 21750
subst 22958 22967 22959 23059 23060
subst 22958 22959 22952 22964 23061
* 14580 9849
* 14624 22944
= 23064 21747
= 22944 1
* 14578 5
* 14580 17
= 23068 1
+ 251 69
+ 15296 462
= 23071 1
+ 5 69
+ 17 462
= 23074 25
refl 23073
law 23076
subst 23075 69 7904 8418 23077
= 23071 22509
refl 23070
law 23080
subst 23079 251 5 21642 23081
subst 23072 23073 22955 23078 23082
= 21729 21732
spec 20441 17 20442
spec 23084 5 23085
subst 23069 23070 22955 23083 23086
= 22944 1459
refl 9849
law 23089
subst 23088 183 14578 14615 23090
subst 23066 23067 22955 23087 23091
refl 23063
law 23093
subst 23065 9849 22955 23092 23094
* 1 22944
= 22945 23096
subst 23097 412 14580 21233 22948
subst 22954 23063 22956 23095 23098
subst 22954 22956 22952 23062 23099
subst 22953 22943 22952 23100 22948
+ 5 7879
* 14578 23102
+ 17 2039
* 14580 23104
= 23105 1
+ 7904 7895
+ 23102 23107
+ 2044 22579
+ 23104 23109
= 23110 1
+ 7879 23107
+ 5 23112
+ 2039 23109
+ 17 23114
= 23115 25
= 23114 1
+ 7904 22976
+ 2039 22579
+ 2044 23119
= 23120 22199
refl 23118
law 23122
subst 23121 22976 22950 22980 23123
+ 2039 22199
+ 2044 22167
= 23125 23126
+ 901 8
+ 901 1
+ 5 23129
= 23128 23130
all 23131
spec 34 7879 2910
spec 23132 7904 23133
spec 23127 7895 23134
subst 23117 23118 22951 23124 23135
refl 23113
law 23137
subst 23116 23112 22951 23136 23138
+ 23104 1
+ 17 22167
= 23140 23141
spec 20186 7879 20187
spec 23142 23107 23143
subst 23111 23113 22952 23139 23144
* 51 23102
* 17 23102
+ 23146 23147
* 51 23104
* 127 23104
+ 23149 23150
= 23151 1
+ 23102 23147
+ 23104 23150
= 23154 23140
= 23150 1
+ 69 22615
* 127 2039
+ 462 23158
= 23159 1
+ 7904 22615
+ 2044 23158
= 23162 22199
= 23158 1
* 7904 127
spec 10747 127 10748
* 462 142
= 23167 5008
refl 22625
law 23169
subst 23168 69 7904 8418 23170
= 1 23167
spec 10757 127 10758
subst 23172 22625 22615 23173 23170
subst 23164 22625 23165 23171 23174
subst 23164 23165 7895 23166 23175
refl 23161
law 23177
subst 23163 22615 7895 23176 23178
+ 1 23158
= 23159 23180
refl 23157
law 23182
subst 23181 69 7904 8418 23183
subst 23160 23161 23107 23179 23184
* 127 25
+ 462 370
= 23186 23187
spec 21085 5 21086
spec 23188 7879 23189
subst 23156 23157 23107 23185 23190
refl 23153
law 23192
subst 23155 23147 23107 23191 23193
+ 1 23150
= 23151 23195
= 23149 1
+ 251 22289
* 51 2039
+ 15296 23199
= 23200 1
+ 5 22289
+ 17 23199
= 23203 25
spec 56 7879 2910
refl 23202
law 23206
subst 23204 22289 7879 23205 23207
+ 1 23199
= 23200 23209
refl 23198
law 23211
subst 23210 251 5 21642 23212
subst 23201 23202 23102 23208 23213
spec 21649 7879 21655
subst 23197 23198 23102 23214 23215
refl 23148
law 23217
subst 23196 23146 23102 23216 23218
subst 23152 23153 23108 23194 23219
spec 23084 23102 23085
subst 23106 23148 23108 23220 23221
subst 23106 23108 22952 23145 23222
* 14578 9863
* 14580 22789
= 23225 21729
= 22789 1
* 14580 5
* 14624 17
= 23229 1
+ 251 163
+ 15296 161
= 23232 1
+ 5 163
+ 17 161
= 23235 25
refl 23234
law 23237
subst 23236 163 7879 13794 23238
+ 1 161
= 23232 23240
refl 23231
law 23242
subst 23241 251 5 21642 23243
subst 23233 23234 23102 23239 23244
spec 21749 5 21750
subst 23230 23231 23102 23245 23246
= 22789 1459
refl 9863
law 23249
subst 23248 412 14580 21233 23250
subst 23227 23228 23102 23247 23251
refl 23224
law 23253
subst 23226 9863 23102 23252 23254
* 1 22789
= 22940 23256
refl 22934
law 23258
subst 23257 183 14578 14615 23259
subst 22942 23224 23103 23255 23260
subst 22942 23103 22952 23223 23261
subst 22942 22952 22943 23101 23262
subst 22942 22943 17024 22949 23263
subst 22941 22934 17024 23264 23259
* 18544 1
= 23266 22815
= 1 22937
= 22937 1
* 621 412
* 23270 17024
* 628 322
* 23272 18544
* 1 18544
= 23273 23274
spec 5906 412 5907
refl 23271
law 23277
subst 23275 23270 17024 23276 23278
= 1 23273
* 23272 1
* 628 675
= 23281 23282
spec 10650 412 10651
spec 23283 17024 23284
subst 23280 23271 22935 23285 23278
subst 23269 23271 22756 23279 23286
refl 22935
law 23288
subst 23268 22935 22756 23287 23289
refl 22757
law 23291
subst 23267 22756 22935 23290 23292
subst 22939 17024 22934 23265 23293
* 22789 1
* 17579 23295
* 22940 2188
= 23296 23297
* 17625 59
* 672 2851
= 23299 23300
all 23301
* 15210 59
* 967 70
= 23303 23304
all 23305
all 23306
spec 468 183 2910
spec 23307 621 23308
spec 23302 9863 23309
spec 23298 22798 23310
subst 22933 22936 22757 23294 23311
refl 22819
law 23313
subst 22932 22819 22757 23312 23314
refl 22813
law 23316
subst 22931 22757 22819 23315 23317
subst 22818 22821 22804 22929 23318
+ 22810 1
= 22811 23320
refl 22809
law 23322
subst 23321 22755 22758 2910 23323
subst 22812 22813 22804 23319 23324
+ 22791 1
* 18545 23326
+ 22810 22907
= 23327 23328
* 22779 8
+ 22780 22913
= 23330 23331
all 23332
spec 74 17025 2910
spec 23333 22799 23334
spec 23329 1 23335
subst 22807 22809 22804 23325 23336
mp 22805 22806 23337
intro 23338
mp 22797 22801 23339
intro 23340
mp 22788 2910 23341
intro 23342
gen 23343
mp 22761 22777 23344
intro 23345
dne 23346
mp 22754 2910 23347
intro 23348
gen 23349
mp 22683 22745 23350
intro 23351
dne 23352
mp 22680 2910 23353
intro 23354
gen 23355
mp 348 2910 23356
intro 23357
dne 23358
intro 23359
intro 23360
intro 23361
intro 23362
gen 23363
gen 23364
gen 23365
gen 23366
mp 510 22670 23367
intro 23368
* 1916 69
= 23370 1
* 127 83
* 127 69
* 142 23373
= 23374 1
* 127 7906
* 161 163
= 1 23377
spec 13800 70 13801
refl 464
law 23380
subst 23378 464 23376 23379 23381
= 23374 1006
= 23373 1
* 17 163
= 1 23385
= 23385 1
= 23385 70
refl 7906
law 23389
subst 23388 70 1459 8536 23390
subst 23387 22613 22481 22634 23391
subst 23386 7906 22481 23392 23390
* 17 64
= 22981 1
= 22990 59
refl 2284
law 23397
subst 23396 69 7904 8418 23398
* 1459 5
spec 8905 5 8906
* 70 5
= 22998 1459
refl 23402
law 23404
subst 23403 70 1459 8536 23405
= 1 22998
spec 7924 5 8917
subst 23407 23402 23394 23408 23405
subst 23395 23402 23400 23406 23409
subst 23395 23400 2284 23401 23410
subst 23395 2284 22481 23399 23411
= 23373 370
refl 83
law 23414
subst 23413 59 64 7917 23415
subst 23384 23394 22481 23412 23416
subst 23384 22481 7906 23393 23417
refl 23372
law 23419
subst 23383 83 7906 23418 23420
subst 23375 23376 464 23382 23421
spec 21565 59 21566
subst 23371 23372 464 23422 23423
gen 23424
gen 23425
gen 23426
gen 23427
mp 469 23369 23428
intro 23429
* 17 22133
s 23431
= 9852 23432
imp 23433 89
all 23434
imp 23435 89
s 59
* 6 23437
= 23438 455
spec 23434 23437 2910
s 64
* 208 23441
* 1 1
* 1 23443
s 23444
= 23442 23445
* 6 5
s 23447
* 17259 23448
= 23449 1
+ 23443 23444
+ 23443 23451
+ 23443 23452
+ 1 23453
+ 1 23454
+ 1 23455
+ 51 23456
+ 51 23457
* 208 208
* 208 23459
s 23460
* 6 6
* 6 23462
s 23463
= 1 23464
= 23464 1
+ 23457 51
+ 453 454
+ 453 23468
+ 453 23469
+ 5 23470
+ 5 23471
+ 5 23472
+ 51 23473
+ 23474 51
= 23475 1
+ 23456 51
+ 51 23477
+ 23473 51
+ 51 23479
= 23480 328
= 23479 1
+ 51 23455
+ 1 23483
spec 21685 23455 21687
+ 23455 51
+ 1 23486
+ 23472 51
+ 5 23488
= 23489 8
= 23488 1
+ 51 23454
+ 1 23492
spec 21685 23454 21687
+ 23454 51
+ 1 23495
+ 23471 51
+ 5 23497
= 23498 8
= 23497 1
+ 51 23453
+ 1 23501
spec 21685 23453 21687
+ 23453 51
+ 1 23504
+ 23470 51
+ 5 23506
= 23507 8
= 23506 1
+ 51 23452
+ 23443 23510
+ 453 328
+ 453 1
+ 51 23513
= 23512 23514
+ 22133 8
+ 22133 1
+ 5 23517
= 23516 23518
all 23519
spec 34 23443 2910
spec 23520 51 23521
spec 23515 23452 23522
+ 23452 51
+ 23443 23524
+ 23469 51
+ 453 23526
= 23527 23513
= 23526 1
+ 51 23451
+ 23443 23530
spec 23515 23451 23522
+ 23451 51
+ 23443 23533
+ 23468 51
+ 453 23535
= 23536 23513
= 23535 1
+ 51 23444
+ 23443 23539
spec 23515 23444 23522
+ 23444 51
+ 23443 23542
+ 454 51
+ 453 23544
= 23545 23513
+ 454 1
+ 1 454
= 23547 23548
spec 15 23444 2910
spec 23549 51 23550
refl 23543
law 23552
subst 23546 23542 23539 23551 23553
+ 23468 1
+ 453 23547
= 23555 23556
+ 22133 5
+ 23558 1
= 23559 23516
all 23560
spec 23 23443 2910
spec 23561 23444 23562
spec 23557 51 23563
subst 23538 23543 23540 23554 23564
subst 23538 23540 23530 23541 23565
refl 23534
law 23567
subst 23537 23533 23530 23566 23568
+ 23469 1
+ 453 23555
= 23570 23571
spec 23561 23451 23562
spec 23572 51 23573
subst 23529 23534 23531 23569 23574
subst 23529 23531 23510 23532 23575
refl 23525
law 23577
subst 23528 23524 23510 23576 23578
+ 23470 1
+ 453 23570
= 23580 23581
spec 23561 23452 23562
spec 23582 51 23583
subst 23509 23525 23511 23579 23584
subst 23509 23511 23501 23523 23585
refl 23505
law 23587
subst 23508 23504 23501 23586 23588
+ 23471 1
+ 5 23580
= 23590 23591
spec 22 23453 20228
spec 23592 51 23593
subst 23500 23505 23502 23589 23594
subst 23500 23502 23492 23503 23595
refl 23496
law 23597
subst 23499 23495 23492 23596 23598
+ 23472 1
+ 5 23590
= 23600 23601
spec 22 23454 20228
spec 23602 51 23603
subst 23491 23496 23493 23599 23604
subst 23491 23493 23483 23494 23605
refl 23487
law 23607
subst 23490 23486 23483 23606 23608
+ 23473 1
+ 5 23600
= 23610 23611
spec 22 23455 20228
spec 23612 51 23613
subst 23482 23487 23484 23609 23614
subst 23482 23484 23457 23485 23615
refl 23478
law 23617
subst 23481 23477 23457 23616 23618
+ 23474 1
+ 51 23610
= 23620 23621
spec 22182 23456 22183
spec 23622 51 23623
subst 23476 23478 23458 23619 23624
s 23457
= 1 23475
+ 23457 0
s 23628
+ 23474 0
s 23630
= 23631 208
add0 23457
law 23633
refl 23629
law 23635
subst 23632 23628 23457 23634 23636
addS 23457 0
law 23638
subst 23476 23629 23626 23637 23639
refl 23467
law 23641
subst 23627 23467 23626 23640 23642
= 23464 208
= 23463 1
+ 1 23443
+ 1 23646
+ 51 23647
* 328 23648
+ 5 453
+ 5 23650
+ 51 23651
* 20437 23652
= 23653 1
+ 1 23452
+ 23648 23655
+ 5 23469
+ 23652 23657
= 23658 1
+ 23647 23655
+ 51 23660
+ 23651 23657
+ 51 23662
= 23663 328
= 23662 1
+ 23646 23655
+ 1 23666
+ 23650 23657
+ 5 23668
= 23669 8
= 23668 1
+ 23443 23655
+ 1 23672
+ 453 23657
+ 5 23674
= 23675 8
+ 453 8
+ 5 23513
= 23677 23678
spec 23520 1 23521
spec 23679 23452 23680
refl 23673
law 23682
subst 23676 23672 23454 23681 23683
+ 23650 1
= 23685 23678
spec 22 23443 20228
spec 23686 23655 23687
subst 23671 23673 23455 23684 23688
refl 23667
law 23690
subst 23670 23666 23455 23689 23691
+ 23651 1
+ 5 23685
= 23693 23694
spec 22 23646 20228
spec 23695 23655 23696
subst 23665 23667 23456 23692 23697
refl 23661
law 23699
subst 23664 23660 23456 23698 23700
+ 23652 1
+ 51 23693
= 23702 23703
spec 22182 23647 22183
spec 23704 23655 23705
subst 23659 23661 23457 23701 23706
* 51 23648
* 1 23648
+ 23708 23709
* 51 23652
* 5 23652
+ 23711 23712
= 23713 1
+ 23648 23709
+ 23652 23712
= 23716 23702
= 23712 1
* 1 23647
+ 52 23719
* 5 23651
+ 20278 23721
= 23722 1
+ 1 23719
+ 5 23721
= 23725 8
= 23721 1
* 1 23646
+ 23443 23728
* 5 23650
+ 453 23730
= 23731 23513
* 5 8
+ 453 59
= 23733 23734
spec 73 1 20330
spec 23735 23443 23736
refl 23729
law 23738
subst 23732 23728 23451 23737 23739
spec 23735 23646 23736
subst 23727 23729 23452 23740 23741
refl 23724
law 23743
subst 23726 23719 23452 23742 23744
+ 1 23721
= 23722 23746
refl 23720
law 23748
subst 23747 52 1 4757 23749
subst 23723 23724 23655 23745 23750
spec 20344 23647 20345
subst 23718 23720 23655 23751 23752
refl 23715
law 23754
subst 23717 23709 23655 23753 23755
+ 1 23712
= 23713 23757
= 23711 1
* 51 23647
+ 22286 23760
* 51 23651
+ 22286 23762
= 23763 1
+ 51 23760
+ 51 23762
= 23766 328
= 23762 1
* 51 23646
+ 55 23769
* 51 23650
+ 251 23771
= 23772 1
+ 1 23769
+ 5 23771
= 23775 8
= 23771 1
* 51 23443
+ 55 23778
* 51 453
+ 251 23780
= 23781 1
+ 1 23778
+ 5 23780
= 23784 8
spec 56 23443 2910
refl 23783
law 23787
subst 23785 23778 23443 23786 23788
+ 1 23780
= 23781 23790
refl 23779
law 23792
subst 23791 55 1 4438 23793
subst 23782 23783 23646 23789 23794
spec 21653 1 21654
spec 21652 23443 23796
subst 23777 23779 23646 23795 23797
refl 23774
law 23799
subst 23776 23769 23646 23798 23800
+ 1 23771
= 23772 23802
refl 23770
law 23804
subst 23803 55 1 4438 23805
subst 23773 23774 23647 23801 23806
spec 21652 23646 23796
subst 23768 23770 23647 23807 23808
refl 23765
law 23810
subst 23767 23760 23647 23809 23811
+ 1 23762
= 23763 23813
refl 23761
law 23815
subst 23814 22286 51 22301 23816
subst 23764 23765 23648 23812 23817
spec 22308 23647 22309
subst 23759 23761 23648 23818 23819
refl 23710
law 23821
subst 23758 23708 23648 23820 23822
subst 23714 23715 23656 23756 23823
spec 20441 1 20442
spec 20440 23648 23825
subst 23654 23710 23656 23824 23826
subst 23654 23656 23457 23707 23827
* 328 23459
* 20437 23462
= 23830 20438
= 23462 1
* 328 328
* 20437 20437
= 23834 1
+ 328 23646
spec 22181 23646 22732
* 1 328
+ 22306 23838
* 51 20437
* 5 20437
+ 23840 23841
= 23842 1
+ 328 23838
+ 20437 23841
= 23845 22180
= 23841 1
+ 52 23443
+ 20278 453
+ 1 453
= 23849 23850
refl 23848
law 23852
subst 23851 52 1 4757 23853
spec 20344 1 20345
subst 23847 23848 23646 23854 23855
refl 23844
law 23857
subst 23846 23838 23646 23856 23858
+ 1 23841
= 23842 23860
= 23840 1
+ 22286 251
= 23863 1
+ 51 55
+ 51 251
= 23866 328
refl 23865
law 23868
subst 23867 55 1 4438 23869
+ 1 251
= 23863 23871
refl 22307
law 23873
subst 23872 22286 51 22301 23874
subst 23864 23865 328 23870 23875
spec 22308 1 22309
subst 23862 22307 328 23876 23877
refl 23839
law 23879
subst 23861 22306 328 23878 23880
subst 23843 23844 23836 23859 23881
spec 20440 328 23825
subst 23835 23839 23836 23882 23883
subst 23835 23836 23648 23837 23884
* 328 208
* 20437 6
= 23887 20438
refl 23886
law 23889
subst 23888 208 328 16210 23890
* 1 6
= 23462 23892
refl 23459
law 23894
subst 23893 208 328 16210 23895
subst 23832 23886 23833 23891 23896
subst 23832 23833 23648 23885 23897
refl 23829
law 23899
subst 23831 23459 23648 23898 23900
* 1 23462
= 23463 23902
refl 23460
law 23904
subst 23903 208 328 16210 23905
subst 23645 23829 23649 23901 23906
subst 23645 23649 23457 23828 23907
refl 23461
law 23909
subst 23644 23460 23457 23908 23910
subst 23466 23626 23467 23643 23911
subst 23466 23467 23458 23625 23912
subst 23465 23461 23458 23913 23910
+ 51 328
+ 51 23646
* 23915 23916
+ 51 20437
+ 51 23650
* 23918 23919
= 23920 1
+ 1 23655
+ 51 23922
+ 23916 23923
+ 5 23657
+ 51 23925
+ 23919 23926
= 23927 1
+ 23646 23923
+ 51 23929
+ 23650 23926
+ 51 23931
= 23932 328
= 23931 1
+ 23443 23923
+ 1 23935
+ 453 23926
+ 5 23937
= 23938 8
= 23937 1
+ 23443 23922
+ 51 23941
+ 453 23925
+ 51 23943
= 23944 328
= 23943 1
spec 23679 23655 23680
subst 23946 23673 23455 23684 23947
refl 23942
law 23949
subst 23945 23941 23455 23948 23950
spec 23515 23922 23522
subst 23940 23942 23483 23951 23952
refl 23936
law 23954
subst 23939 23935 23483 23953 23955
spec 23686 23923 23687
subst 23934 23936 23484 23956 23957
subst 23934 23484 23457 23485 23958
refl 23930
law 23960
subst 23933 23929 23457 23959 23961
+ 23919 1
+ 51 23685
= 23963 23964
spec 22182 23646 22183
spec 23965 23923 23966
subst 23928 23930 23458 23962 23967
* 51 23916
* 328 23916
+ 23969 23970
* 51 23919
* 20437 23919
+ 23972 23973
= 23974 1
+ 23916 23970
+ 23919 23973
= 23977 23963
= 23973 1
+ 1 23451
+ 23916 23980
+ 5 23468
+ 23919 23982
= 23983 1
+ 23646 23980
+ 51 23985
+ 23650 23982
+ 51 23987
= 23988 328
= 23987 1
+ 23443 23980
+ 1 23991
+ 453 23982
+ 5 23993
= 23994 8
spec 23679 23451 23680
refl 23992
law 23997
subst 23995 23991 23655 23996 23998
spec 23686 23980 23687
subst 23990 23992 23922 23999 24000
refl 23986
law 24002
subst 23989 23985 23922 24001 24003
spec 23965 23980 23966
subst 23984 23986 23923 24004 24005
* 1 23916
+ 23969 24007
* 5 23919
+ 23972 24009
= 24010 1
+ 23916 24007
+ 23919 24009
= 24013 23963
= 24009 1
+ 52 23728
+ 20278 23730
= 24017 1
+ 1 23728
+ 5 23730
= 24020 8
refl 24019
law 24022
subst 24021 23728 23451 23737 24023
+ 1 23730
= 24017 24025
refl 24016
law 24027
subst 24026 52 1 4757 24028
subst 24018 24019 23980 24024 24029
spec 20344 23646 20345
subst 24015 24016 23980 24030 24031
refl 24012
law 24033
subst 24014 24007 23980 24032 24034
+ 1 24009
= 24010 24036
= 23972 1
+ 22286 23769
+ 22286 23771
= 24040 1
+ 51 23769
+ 51 23771
= 24043 328
refl 24042
law 24045
subst 24044 23769 23646 23798 24046
= 24040 23802
refl 24039
law 24049
subst 24048 22286 51 22301 24050
subst 24041 24042 23916 24047 24051
spec 22308 23646 22309
subst 24038 24039 23916 24052 24053
refl 24008
law 24055
subst 24037 23969 23916 24054 24056
subst 24011 24012 23981 24035 24057
spec 20440 23916 23825
subst 23979 24008 23981 24058 24059
subst 23979 23981 23923 24006 24060
refl 23976
law 24062
subst 23978 23970 23923 24061 24063
+ 1 23973
= 23974 24065
refl 23971
law 24067
subst 24066 23969 23916 24054 24068
subst 23975 23976 23924 24064 24069
* 23918 1
+ 55 20438
= 24071 24072
spec 20441 328 20442
spec 24073 23916 24074
subst 23921 23971 23924 24070 24075
subst 23921 23924 23458 23968 24076
* 208 1
s 24078
* 23915 24079
* 23918 23448
= 24081 24071
= 23448 1
+ 23646 51
+ 23650 51
= 24085 1
+ 51 23443
+ 1 24087
spec 21685 23443 21687
+ 23443 51
+ 1 24090
+ 453 51
+ 5 24092
= 24093 8
= 23513 23850
spec 15 23443 2910
spec 24095 51 24096
refl 24091
law 24098
subst 24094 24090 24087 24097 24099
spec 23686 51 23687
subst 24086 24091 24088 24100 24101
subst 24086 24088 23916 24089 24102
s 23646
= 1 24085
+ 23646 0
s 24106
+ 23650 0
s 24108
= 24109 208
add0 23646
law 24111
refl 24107
law 24113
subst 24110 24106 23646 24112 24114
addS 23646 0
law 24116
subst 24086 24107 24104 24115 24117
refl 24084
law 24119
subst 24105 24084 24104 24118 24120
= 23448 208
= 23447 1
* 328 1
* 20437 5
= 24125 1
+ 55 23443
+ 251 453
= 24128 23850
refl 24127
law 24130
subst 24129 55 1 4438 24131
spec 20440 1 23825
subst 24126 24127 23646 24132 24133
= 23447 64
refl 24078
law 24136
subst 24135 208 328 16210 24137
subst 24123 24124 23646 24134 24138
refl 24079
law 24140
subst 24122 24078 23646 24139 24141
subst 24083 24104 24084 24121 24142
subst 24083 24084 23916 24103 24143
refl 24080
law 24145
subst 24082 24079 23916 24144 24146
* 1 23448
= 23449 24148
s 208
= 17259 1
+ 328 51
+ 20437 51
= 24153 1
+ 51 16183
+ 51 16186
= 24156 328
refl 24155
law 24158
subst 24157 16183 328 16185 24159
spec 22181 51 22732
subst 24154 24155 23915 24160 24161
s 328
= 1 24153
+ 328 0
s 24165
+ 20437 0
s 24167
= 24168 208
add0 328
law 24170
refl 24166
law 24172
subst 24169 24165 328 24171 24173
addS 328 0
law 24175
subst 24154 24166 24163 24174 24176
refl 24152
law 24178
subst 24164 24152 24163 24177 24179
= 17259 208
refl 24150
law 24182
subst 24181 208 328 16210 24183
subst 24151 24163 24152 24180 24184
subst 24151 24152 23915 24162 24185
* 24150 24079
refl 24187
law 24188
subst 24149 24150 23915 24186 24189
subst 23450 24080 23917 24147 24190
subst 23450 23917 23458 24077 24191
subst 23450 23458 23461 23914 24192
subst 23446 208 5 11975 24193
mp 23439 23440 24194
intro 24195
mp 23436 2910 24196
intro 24197
gen 24198
mp 211 11968 24199
intro 24200
dne 24201
intro 24202
gen 24203
mp 461 23430 24204
intro 24205
spec 213 1 2910
mp 207 24207 10110
intro 24208
gen 24209
mp 452 24206 24210
intro 24211
imp 439 89
all 24213
= 18933 17
imp 24215 89
all 24216
imp 24217 89
imp 24218 89
imp 720 24219
imp 24220 89
imp 24221 89
all 24222
imp 24223 89
* 208 5
spec 429 24225 2910
spec 24224 17 24226
imp 728 89
all 24228
imp 24229 89
spec 24228 1 2910
imp 18940 728
* 490 1
+ 24233 5
= 24234 621
imp 24235 89
all 24236
imp 24237 89
imp 24238 89
imp 16754 24239
imp 24240 89
imp 24241 16763
all 24242
= 432 628
imp 24244 89
all 24245
imp 24246 89
imp 24247 89
imp 275 24248
imp 24249 89
= 628 277
imp 24251 89
all 24252
imp 24253 89
imp 24254 89
imp 275 24255
imp 24256 89
imp 24250 24257
all 24258
all 24259
spec 443 127 2910
spec 24260 17 24261
spec 24243 5 24262
spec 24232 1 24263
mp 439 24264 2910
mp 284 24231 24265
intro 24266
mp 24230 2910 24267
intro 24268
gen 24269
mp 24214 24227 24270
intro 24271
dne 24272
gen 24273
gen 24274
gen 24275
mp 450 24212 24276
intro 24277
mp 438 2910 19079
intro 24279
dne 24280
mp 275 2910 24281
mp 436 2910 2910
intro 24283
intro 24284
mp 438 2910 24285
intro 24286
dne 24287
spec 573 1 2910
= 1 19092
subst 24290 432 142 2910 19100
subst 3338 432 277 19101 24291
mp 278 24289 24292
intro 24293
mp 575 2910 24294
intro 24295
gen 24296
mp 435 24288 24297
intro 24298
dne 24299
mp 281 24282 24300
intro 24301
intro 24302
gen 24303
gen 24304
gen 24305
gen 24306
mp 444 24278 24307
intro 24308
= 418 183
imp 24310 89
all 24311
imp 24312 89
imp 24313 89
imp 416 24314
imp 24315 89
imp 24316 89
all 24317
imp 24318 89
imp 428 24319
all 24320
= 11980 0
imp 24322 89
all 24323
imp 24324 89
imp 24325 89
imp 11979 24326
imp 24327 89
imp 24328 89
all 24329
imp 24330 89
ind 428
+ 58 0
= 24333 0
imp 24334 89
all 24335
imp 24336 89
imp 24337 89
imp 356 24338
imp 24339 89
spec 24329 0 2910
mp 356 2910 22685
* 208 0
+ 24343 0
= 24344 0
spec 24335 0 2910
* 6 0
+ 24347 0
= 24348 1
mul0 208
law 24350
add0 24343
law 24352
subst 24349 24343 0 24351 24353
mp 24345 24346 24354
intro 24355
mp 24337 24342 24356
intro 24357
mp 24340 24341 24358
intro 24359
mp 24331 24332 24360
+ 675 5
= 24362 412
imp 24363 89
all 24364
imp 24365 89
imp 24366 89
imp 9070 24367
imp 24368 89
imp 24369 89
all 24370
imp 24371 89
mp 422 2910 2910
intro 24373
intro 24374
mp 424 2910 24375
intro 24376
dne 24377
+ 19130 5
= 24379 322
imp 24380 89
all 24381
imp 24382 89
imp 24383 89
imp 12006 24384
imp 24385 89
imp 24386 89
all 24387
imp 24388 89
= 6 412
imp 24390 89
= 16968 322
imp 24392 89
all 24393
imp 24394 89
+ 675 183
= 24396 412
imp 24397 89
all 24398
imp 24399 89
imp 24400 89
imp 24395 24401
imp 24402 89
spec 24387 6 2910
imp 22711 89
= 16973 5
imp 24406 89
all 24407
imp 24408 89
imp 24405 24409
imp 9086 24410
spec 225 6 2910
spec 24411 412 24412
mp 18280 24413 2910
mp 24391 24414 2910
mp 24395 2910 24415
+ 417 6
= 24417 183
spec 24398 1 2910
+ 672 183
= 24420 1
s 418
s 19122
= 24423 208
refl 24422
law 24425
subst 24424 418 17 2910 24426
addS 417 5
law 24428
subst 24421 24422 183 24427 24429
mp 24418 24419 24430
intro 24431
mp 24400 24416 24432
intro 24433
mp 24403 24404 24434
intro 24435
mp 24389 2910 24436
intro 24437
+ 675 0
= 24439 412
imp 24440 89
all 24441
imp 24442 89
imp 24443 89
imp 9772 24444
imp 24445 89
spec 24387 0 2910
spec 356 127 2910
mp 9772 2910 24448
* 412 208
+ 24450 0
= 24451 183
spec 24441 208 2910
+ 19540 0
= 24454 1
+ 417 412
= 19385 1
+ 64 1
+ 64 183
= 24458 24459
= 1 322
= 1 183
refl 6
law 24463
subst 24462 6 412 2910 24464
refl 412
law 24466
subst 24461 412 6 24465 24467
+ 58 6
refl 24469
law 24470
subst 24460 6 412 24468 24471
subst 24457 24417 183 24430 24472
mulS 412 1
law 24474
add0 24450
law 24476
subst 24455 24450 24456 24475 24477
subst 24455 24456 183 24473 24478
mp 24452 24453 24479
intro 24480
mp 24443 24449 24481
intro 24482
mp 24446 24447 24483
intro 24484
mp 24389 2910 24485
intro 24486
mp 24391 24438 24487
intro 24488
dne 24489
mp 24389 2910 24490
intro 24491
gen 24492
mp 421 24378 24493
intro 24494
dne 24495
intro 24496
mp 424 2910 19276
intro 24498
dne 24499
mp 416 24497 24500
mp 24372 2910 24501
intro 24502
gen 24503
mp 427 2910 24504
intro 24505
dne 24506
intro 24507
gen 24508
mp 24321 24361 24509
gen 24510
mp 430 24309 24511
intro 24512
= 8 412
imp 24514 89
all 24515
imp 24516 89
imp 24517 397
imp 361 24518
all 24519
imp 24520 401
imp 24521 89
imp 24522 89
imp 361 24523
imp 24524 89
imp 24525 89
all 24526
imp 24527 89
imp 409 24528
all 24529
imp 1678 397
imp 361 24531
all 24532
imp 24533 215
imp 24534 89
imp 24535 89
imp 361 24536
imp 24537 89
imp 24538 89
all 24539
imp 24540 89
ind 409
= 59 183
imp 24543 89
all 24544
imp 24545 89
imp 1678 24546
imp 361 24547
all 24548
imp 117 89
imp 24549 24550
imp 24551 89
imp 24552 89
imp 356 24553
imp 24554 89
spec 24539 208 2910
= 328 0
imp 24557 89
all 24558
imp 24559 89
spec 196 0 2910
spec 4732 1 4733
spec 4731 0 24562
mp 361 24563 2910
mp 1678 24564 2910
mp 24560 24561 24565
intro 24566
dne 24567
intro 24568
intro 24569
gen 24570
mp 24549 2910 24571
mp 117 24572 18915
intro 24573
mp 24552 24342 24574
intro 24575
mp 24555 24556 24576
intro 24577
mp 24541 24542 24578
= 8 322
imp 24580 89
all 24581
imp 24582 89
imp 24583 397
imp 361 24584
all 24585
imp 739 89
imp 24586 24587
imp 24588 89
imp 24589 89
imp 361 24590
imp 24591 89
imp 24592 89
all 24593
imp 24594 89
* 5 183
= 328 24596
imp 24597 89
all 24598
imp 24599 89
* 17 412
= 59 24601
imp 24602 89
all 24603
imp 24604 89
imp 24517 24605
imp 361 24606
all 24607
= 128 24596
imp 24609 89
all 24610
imp 24611 89
imp 24612 89
imp 24608 24613
imp 24614 89
imp 24615 89
imp 24600 24616
imp 24617 89
spec 24593 23892 2910
spec 367 6 5052
mp 361 24620 2910
spec 356 5 2910
mp 10130 24621 24622
mp 24600 2910 24623
imp 24462 89
spec 8435 183 8437
imp 477 525
imp 361 24627
spec 24628 1 2910
mp 361 24629 2910
spec 246 17 9071
spec 224 183 22014
mp 24517 24632 2910
mp 24625 24633 2910
mp 416 24631 24634
mp 393 24630 24635
mp 397 24626 24636
mp 24605 2910 24637
intro 24638
= 64 24596
spec 24603 5 2910
= 1459 24601
subst 1047 1 183 2910 4259
* 1 412
= 417 24644
spec 66 183 2910
spec 24645 5 24646
subst 24642 183 1 24643 24647
mp 24640 24641 24648
intro 24649
mp 24605 2910 24650
intro 24651
mp 24625 24639 24652
intro 24653
dne 24654
intro 24655
intro 24656
gen 24657
mp 24608 2910 24658
= 8 24596
imp 24660 89
all 24661
imp 24662 89
spec 4884 1 4885
spec 19764 23892 24664
mp 136 24665 2910
spec 388 1 2910
spec 387 6 24667
mp 10130 24668 24622
mp 24663 24666 24669
mp 24612 24659 24670
intro 24671
mp 24615 24624 24672
intro 24673
mp 24618 24619 24674
intro 24675
intro 24676
mp 136 2910 2910
intro 24678
intro 24679
mp 402 2910 24680
intro 24681
dne 24682
mp 136 24677 24683
intro 24684
mp 400 2910 2910
intro 24686
intro 24687
mp 402 2910 24688
intro 24689
dne 24690
mp 400 24685 24691
intro 24692
mp 403 2910 2910
intro 24694
intro 24695
mp 405 2910 24696
intro 24697
dne 24698
mp 403 24693 24699
intro 24700
mp 405 2910 18246
intro 24702
dne 24703
mp 361 24701 24704
intro 24705
mp 406 24706 2910
mp 24595 2910 24707
intro 24708
gen 24709
mp 408 2910 24710
intro 24711
dne 24712
intro 24713
gen 24714
mp 24530 24579 24715
gen 24716
mp 411 24513 24717
intro 24718
+ 8450 1
= 24720 69
imp 24721 89
all 24722
imp 24723 89
= 25 8450
imp 24725 89
all 24726
imp 24727 89
= 128 21073
imp 24729 89
all 24730
imp 24731 89
+ 21073 1
= 24733 5
imp 24734 89
all 24735
imp 24736 89
imp 24737 136
imp 24732 24738
spec 19765 20278 19766
spec 24739 59 24740
= 5 20278
imp 1931 136
spec 125 5 2910
spec 24743 20278 24744
= 1 8450
refl 20278
law 24747
subst 24746 20278 5 14342 24748
mp 24742 24745 24749
mp 24728 24741 24750
= 24733 163
imp 24752 89
all 24753
imp 24754 89
imp 361 24755
imp 8963 24756
= 162 1822
imp 24758 89
all 24759
imp 24760 89
imp 123 24761
imp 19809 24762
all 24763
= 9487 163
imp 24765 89
all 24766
imp 24767 89
imp 123 24768
imp 9820 24769
all 24770
all 24771
spec 172 5 2910
spec 24772 5 24773
spec 24764 51 24774
spec 24757 1 24775
mp 8959 24776 8981
mp 361 24777 2910
mp 24724 24751 24778
intro 24779
gen 24780
gen 24781
mp 389 24719 24782
intro 24783
= 1006 462
imp 24785 89
all 24786
imp 24787 89
* 127 64
= 24789 69
spec 24786 64 2910
* 142 7904
= 24792 1
* 370 5
* 1822 17
= 24795 1459
refl 24794
law 24797
subst 24796 370 17 2910 24798
= 1 24795
spec 7963 5 7969
subst 24800 24794 24789 24801 24798
subst 24793 24794 69 24799 24802
mp 24790 24791 24803
intro 24804
mp 24788 2910 24805
intro 24806
gen 24807
mp 373 2910 24808
intro 24809
dne 24810
intro 24811
gen 24812
gen 24813
gen 24814
mp 382 24784 24815
intro 24816
+ 22286 1
= 24818 69
imp 24819 89
all 24820
imp 24821 89
= 328 22286
imp 24823 89
all 24824
imp 24825 89
= 24818 5
imp 24827 89
all 24828
imp 24829 89
imp 24830 361
imp 24826 24831
spec 4732 22286 4733
spec 24832 59 24833
= 51 22286
imp 4765 361
spec 125 51 2910
spec 24836 22286 24837
= 1 22286
refl 22286
law 24840
subst 24839 22286 51 22301 24841
mp 24835 24838 24842
mp 24826 24834 24843
= 24818 163
imp 24845 89
all 24846
imp 24847 89
imp 361 24848
imp 602 24849
= 19820 1822
imp 24851 89
all 24852
imp 24853 89
imp 123 24854
imp 473 24855
all 24856
spec 19835 5 19836
spec 24857 51 24858
spec 24850 1 24859
mp 332 24860 2910
mp 361 24861 2910
mp 24822 24844 24862
intro 24863
intro 24864
gen 24865
gen 24866
mp 369 24817 24867
intro 24868
gen 10136
mp 357 24869 24870
intro 24871
imp 1047 89
spec 224 5 22014
mp 219 24874 11731
spec 24743 1 24744
subst 1047 1 5 2910 4259
mp 119 24876 24877
mp 123 2910 24878
intro 24879
mp 24873 24875 24880
intro 24881
gen 24882
gen 24883
mp 352 24872 24884
intro 24885
+ 22789 1
= 24887 163
imp 24888 89
all 24889
imp 24890 89
= 334 22789
imp 24892 89
all 24893
imp 24894 89
= 1237 17937
imp 24896 89
all 24897
imp 24898 89
+ 17937 1
= 24900 5
imp 24901 89
all 24902
imp 24903 89
= 1237 5
imp 24905 89
all 24906
imp 24907 89
imp 24904 24908
imp 24899 24909
= 14445 17
imp 24911 89
all 24912
imp 24913 89
= 14445 5
imp 24915 89
all 24916
imp 24917 89
imp 123 24918
imp 24914 24919
all 24920
spec 140 22127 2910
spec 24921 9863 24922
spec 24910 70 24923
+ 161 51
+ 24925 1
= 24926 22789
imp 24927 89
all 24928
imp 24929 89
= 334 24925
imp 24931 89
all 24932
imp 24933 89
+ 1235 51
= 1237 24935
imp 24936 89
all 24937
imp 24938 89
+ 24935 1
= 24940 5
imp 24941 89
all 24942
imp 24943 89
imp 24944 24908
imp 24939 24945
+ 163 51
spec 24921 24947 24922
spec 24946 9863 24948
= 22127 24947
= 333 1
imp 24951 24908
spec 125 22127 2910
spec 24952 24947 24953
= 1 24925
= 24925 1
spec 22978 51 22979
= 24925 16183
refl 24947
law 24959
subst 24958 163 7879 13794 24960
subst 24956 22333 22147 24957 24961
subst 24955 24947 22147 24962 24960
s 7879
+ 2039 51
= 1 24965
= 24965 1
+ 2039 0
s 24968
= 24969 208
add0 7879
law 24971
refl 22339
law 24973
subst 24970 22338 7879 24972 24974
addS 7879 0
law 24976
subst 24967 22339 24964 24975 24977
refl 22333
law 24979
subst 24966 22333 24964 24978 24980
= 333 208
refl 22127
law 24983
subst 24982 163 7879 13794 24984
subst 24951 24964 22333 24981 24985
subst 24951 22333 22147 24957 24986
subst 24951 22147 24947 24963 24987
mp 24950 24954 24988
mp 24934 24949 24989
+ 161 17
+ 24991 1
= 24992 22789
imp 24993 89
all 24994
imp 24995 89
= 24926 24991
imp 24997 89
all 24998
imp 24999 89
+ 1235 127
= 24940 25001
imp 25002 89
all 25003
imp 25004 89
+ 25001 1
= 25006 5
imp 25007 89
all 25008
imp 25009 89
imp 25010 24944
imp 25005 25011
+ 14443 51
+ 25013 1
= 25014 17
imp 25015 89
all 25016
imp 25017 89
= 25014 5
imp 25019 89
all 25020
imp 25021 89
imp 123 25022
imp 25018 25023
all 25024
+ 163 5
spec 140 24947 2910
spec 25025 25026 25027
spec 25012 9863 25028
= 162 161
imp 25030 89
all 25031
imp 25032 89
= 6411 1235
imp 25034 89
all 25035
imp 25036 89
+ 1235 5
= 24940 25038
imp 25039 89
all 25040
imp 25041 89
imp 361 25042
imp 25037 25043
+ 14443 1
= 25045 14443
imp 25046 89
all 25047
imp 25048 89
+ 14443 17
+ 25050 1
+ 14443 5
= 25051 25052
imp 25053 89
all 25054
imp 25055 89
imp 123 25056
imp 25049 25057
all 25058
= 2998 127
imp 25060 89
all 25061
imp 25062 89
+ 2997 17
+ 25064 1
= 25065 150
imp 25066 89
all 25067
imp 25068 89
imp 123 25069
imp 25063 25070
all 25071
all 25072
spec 159 163 2910
spec 25073 163 25074
spec 25059 51 25075
spec 25044 5 25076
spec 107 163 2910
mp 25033 25077 25078
mp 332 25079 2910
mp 25000 25029 25080
= 25026 9863
= 24991 1
imp 25083 25010
spec 125 25026 2910
spec 25084 9863 25085
= 1 22789
subst 25087 9863 23102 23252 23250
+ 7879 5
spec 22978 5 22979
= 24991 42
refl 25026
law 25092
subst 25091 163 7879 13794 25093
subst 25083 25089 23102 25090 25094
subst 25083 23102 9863 25088 25095
mp 25082 25086 25096
mp 24996 25081 25097
mp 24930 24990 25098
mp 24895 24924 25099
= 4312 142
imp 25101 89
all 25102
imp 25103 89
= 24900 1822
imp 25105 89
all 25106
imp 25107 89
imp 136 25108
imp 25104 25109
= 9911 285
imp 25111 89
all 25112
imp 25113 89
= 19495 1790
imp 25115 89
all 25116
imp 25117 89
imp 123 25118
imp 25114 25119
all 25120
= 19567 163
imp 25122 89
all 25123
imp 25124 89
imp 123 25125
imp 13398 25126
all 25127
all 25128
spec 172 412 2910
spec 25129 17 25130
spec 25121 5 25131
spec 25110 1 25132
mp 327 25133 2910
mp 123 25134 2910
mp 24891 25100 25135
intro 25136
intro 25137
intro 25138
gen 25139
gen 25140
gen 25141
gen 25142
mp 345 24886 25143
intro 25144
= 51 258
imp 25146 89
all 25147
imp 25148 89
imp 25149 89
imp 256 25150
imp 25151 89
= 51 277
imp 25153 89
all 25154
imp 25155 89
imp 25156 89
imp 275 25157
imp 25158 89
s 7947
+ 25160 1
= 25161 291
imp 25162 89
all 25163
imp 25164 89
+ 296 7947
= 51 25166
imp 25167 89
all 25168
imp 25169 89
imp 25170 89
imp 25165 25171
imp 25172 89
imp 25159 25173
imp 269 25174
all 25175
all 25176
imp 25152 89
imp 25177 25178
imp 25179 89
imp 25180 89
imp 25152 25181
imp 25182 89
imp 25183 89
all 25184
imp 25185 89
spec 318 51 2910
s 22286
= 250 25188
imp 25189 89
all 25190
imp 25191 89
* 1 25188
+ 25193 51
= 51 25194
imp 25195 89
all 25196
imp 25197 89
imp 25198 89
imp 25192 25199
imp 25200 89
* 183 51
s 25202
= 7 25203
imp 25204 89
all 25205
imp 25206 89
* 1 25203
+ 25208 5
= 51 25209
imp 25210 89
all 25211
imp 25212 89
imp 25213 89
imp 25207 25214
imp 25215 89
+ 24964 1
* 289 51
s 25218
= 25217 25219
imp 25220 89
all 25221
imp 25222 89
* 1 25219
+ 25224 7879
= 51 25225
imp 25226 89
all 25227
imp 25228 89
imp 25229 89
imp 25223 25230
imp 25231 89
imp 25216 25232
imp 269 25233
all 25234
all 25235
imp 25201 89
imp 25236 25237
imp 25238 89
imp 25239 89
imp 25201 25240
imp 25241 89
spec 25184 51 2910
+ 249 0
= 25244 25188
spec 25190 0 2910
= 25244 1
+ 51 51
= 1 25188
= 25188 1
= 1 25248
= 25248 1
+ 51 0
s 25253
= 25254 208
add0 51
law 25256
refl 25254
law 25258
subst 25255 25253 51 25257 25259
addS 51 0
law 25261
subst 25252 25254 249 25260 25262
refl 25248
law 25264
subst 25251 25248 249 25263 25265
= 25188 208
refl 25188
law 25268
subst 25267 22286 51 22301 25269
subst 25250 249 25248 25266 25270
subst 25249 25188 25248 25271 25269
+ 25248 0
add0 25248
law 25274
= 25244 5915
refl 25244
law 25277
subst 25276 249 25248 25266 25278
subst 25247 25273 25248 25275 25279
subst 25247 25248 25188 25272 25280
mp 25245 25246 25281
intro 25282
mp 25192 2910 25283
* 0 25188
+ 25285 51
= 51 25286
spec 25196 0 2910
= 1 25286
= 25286 1
+ 0 51
spec 3 51 2910
= 25286 16183
= 25285 1
* 0 25248
spec 49 25248 2910
= 25285 48
refl 25285
law 25298
subst 25297 25188 25248 25271 25299
subst 25294 25295 0 25296 25300
refl 25286
law 25302
subst 25293 25285 0 25301 25303
subst 25290 25291 51 25292 25304
subst 25289 25286 51 25305 25303
mp 25287 25288 25306
intro 25307
mp 25198 25284 25308
intro 25309
mp 25201 2910 25310
mp 25236 2910 18335
mp 25201 25312 25310
intro 25313
mp 25239 25311 25314
intro 25315
mp 25242 25243 25316
intro 25317
mp 25186 25187 25318
intro 25319
gen 25320
mp 321 25145 25321
intro 25322
+ 14598 1
= 25324 16186
imp 25325 89
all 25326
imp 25327 89
= 11500 18
imp 25329 89
all 25330
imp 25331 89
imp 25332 1409
all 25333
spec 181 5 2910
spec 25334 1 25335
spec 179 51 25336
= 184 16186
imp 25338 89
all 25339
imp 25340 89
= 25324 183
imp 25342 89
all 25343
imp 25344 89
+ 14600 1
= 25346 412
imp 25347 89
all 25348
imp 25349 89
= 25346 5
imp 25351 89
all 25352
imp 25353 89
imp 9086 25354
imp 25350 25355
+ 14636 1
= 25357 17
imp 25358 89
all 25359
imp 25360 89
= 25357 5
imp 25362 89
all 25363
imp 25364 89
imp 123 25365
imp 25361 25366
all 25367
spec 140 16186 2910
spec 25368 6 25369
spec 25356 16183 25370
= 16186 6
imp 22714 25354
spec 125 16186 2910
spec 25373 6 25374
subst 24462 6 20437 22725 24464
subst 22714 20437 6 25376 22712
mp 25372 25375 25377
mp 25345 25371 25378
= 7 16186
imp 25380 89
all 25381
imp 25382 89
imp 201 9086
imp 9836 25384
spec 15408 208 15409
spec 25385 16183 25386
mp 188 25387 2910
= 208 16183
spec 16178 16183 16179
subst 16187 16183 328 16185 16201
subst 16177 328 16183 25391 16210
mp 25389 25390 25392
mp 25383 25388 25393
mp 25341 25379 25394
mp 25328 25337 25395
intro 25396
gen 25397
gen 25398
mp 248 25323 25399
intro 25400
imp 132 89
= 236 235
= 235 13765
imp 25404 9122
imp 5977 25405
= 13765 236
imp 25407 1656
imp 1409 25408
all 25409
spec 241 5 2910
spec 25410 17 25411
spec 25406 1 25412
imp 24587 477
spec 221 17 2910
spec 25414 5 25415
mp 25402 25416 2910
mp 488 25413 25417
* 127 6
= 1 25419
refl 235
law 25421
subst 25420 235 236 2910 25422
mp 25403 25418 25423
subst 1668 5 17 25424 4823
mp 37 2910 25425
intro 25426
= 13765 235
imp 25428 6391
imp 147 25429
* 142 208
= 25431 236
imp 25432 5084
imp 3333 25433
all 25434
spec 241 17 2910
spec 25435 5 25436
spec 25430 1 25437
mp 132 25438 2910
mp 237 25439 2910
mp 37 2910 25440
intro 25441
mp 25402 25427 25442
intro 25443
dne 25444
intro 25445
gen 25446
gen 25447
gen 25448
mp 245 25401 25449
intro 25450
= 23892 0
= 142 143
= 1 20451
refl 9448
law 25455
subst 25454 9448 127 9450 25456
subst 25453 0 1 4744 25457
subst 3135 128 17 2910 25458
intro 25459
= 24458 0
= 20910 0
imp 25462 206
spec 233 64 2910
spec 25463 1 25464
+ 7904 5
= 25466 1
= 1 24596
mulS 1 5
law 25469
refl 23892
law 25471
subst 25468 23892 24458 25470 25472
subst 25467 23892 0 2910 25473
mp 25461 25465 25474
mp 206 25460 25475
intro 25476
+ 25419 23892
+ 25419 0
= 25478 25479
+ 1 24596
= 25481 5915
= 24596 0
imp 25482 25483
+ 1 24601
= 25485 13
= 24601 5
imp 25486 25487
all 25488
spec 46 23892 2910
spec 25489 0 25490
spec 25484 25419 25491
* 142 183
+ 25493 24596
= 25494 1
* 128 6
* 5124 183
= 25497 1
* 17 6
* 127 183
= 25500 1
+ 25493 0
= 1 25502
add0 25419
law 25504
refl 25479
law 25506
subst 25503 25479 25419 25505 25507
= 1 25493
refl 25419
law 25510
subst 25509 25419 25499 2910 25511
subst 25501 25419 25479 25508 25512
* 1 183
= 25497 25514
refl 25496
law 25516
subst 25515 128 17 2910 25517
subst 25498 25499 25479 25513 25518
+ 7879 127
+ 64 25520
+ 1 25521
= 1 25497
* 11021 20437
+ 5 142
* 25525 14578
= 25526 1
+ 1 64
+ 25528 25520
+ 22955 1
+ 5 20910
= 25530 25531
spec 22 64 20228
spec 25532 25520 25533
* 1 20437
* 127 20437
+ 25535 25536
* 5 14578
* 142 14578
+ 25538 25539
= 25540 1
+ 25528 25536
+ 22955 25539
= 25543 25530
= 25539 1
+ 127 7879
spec 10616 7879 10617
+ 21073 163
+ 8482 161
= 25549 1
+ 127 163
+ 142 161
= 25552 143
refl 25551
law 25554
subst 25553 163 7879 13794 25555
= 25549 23240
spec 53 127 2910
refl 25548
law 25559
subst 25557 21073 127 25558 25560
subst 25550 25551 25546 25556 25561
* 142 328
+ 8482 1006
= 25563 25564
spec 23025 51 23026
spec 25565 5 25566
subst 25545 25548 25546 25562 25567
subst 25545 25546 25520 25547 25568
refl 25542
law 25570
subst 25544 25536 25520 25569 25571
+ 1 25539
= 25540 25573
= 25538 1
+ 52 64
+ 20278 7904
+ 1 7904
= 25577 25578
refl 25576
law 25580
subst 25579 52 1 4757 25581
spec 20344 5 20345
subst 25575 25576 25528 25582 25583
refl 25537
law 25585
subst 25574 25535 25528 25584 25586
subst 25541 25542 25529 25572 25587
* 25525 1
+ 59 1006
= 25589 25590
spec 79 127 20355
spec 25591 20437 25592
subst 25527 25537 25529 25588 25593
subst 25527 25529 25522 25534 25594
* 11021 6
* 25525 183
= 25597 25589
refl 25596
law 25599
subst 25598 6 20437 22725 25600
spec 10616 1 10617
subst 25515 128 11021 25602 25517
subst 25498 25596 25524 25601 25603
subst 25498 25524 25522 25595 25604
subst 25523 25496 25522 25605 25517
+ 25520 25528
+ 2039 142
+ 25608 22955
= 25609 1
+ 64 127
+ 1 25611
+ 7879 25612
+ 7904 142
+ 5 25614
+ 2039 25615
= 25616 1
+ 7879 25611
+ 1 25618
+ 2039 25614
+ 5 25620
= 25621 8
+ 2039 20910
+ 7904 22167
= 25623 25624
spec 23132 64 23133
spec 25625 127 25626
refl 25619
law 25628
subst 25622 25618 25521 25627 25629
spec 23132 1 23133
spec 22169 25611 25631
subst 25617 25619 25522 25630 25632
+ 127 25528
+ 7879 25634
+ 142 22955
+ 2039 25636
= 25637 22167
= 25636 1
+ 127 64
+ 1 25640
+ 142 7904
+ 5 25642
= 25643 8
spec 10616 64 10617
refl 25641
law 25646
subst 25644 25640 25611 25645 25647
spec 14631 64 20684
subst 25639 25641 25612 25648 25649
refl 25635
law 25651
subst 25638 25634 25612 25650 25652
+ 25608 1
+ 2039 143
= 25654 25655
+ 901 5
+ 25657 1
= 25658 23128
all 25659
spec 23 7879 2910
spec 25660 127 25661
spec 25656 25528 25662
subst 25610 25635 25613 25653 25663
subst 25610 25613 25522 25633 25664
+ 25520 23892
+ 25608 24596
= 25667 25654
= 24596 1
= 24596 59
subst 25670 6 20437 22725 25472
subst 25669 25535 25528 25584 25671
refl 25666
law 25673
subst 25668 23892 25528 25672 25674
= 25494 25481
= 25493 1
= 25493 1006
subst 25678 6 20437 22725 25511
subst 25677 25536 25520 25569 25679
refl 25478
law 25681
subst 25676 25419 25520 25680 25682
subst 25495 25666 25607 25675 25683
subst 25495 25607 25522 25665 25684
subst 25495 25522 25496 25606 25685
subst 25495 25496 25479 25519 25686
mp 25480 25492 25687
mp 25452 25477 25688
mp 6391 2910 25689
intro 25690
gen 25691
mp 131 2910 25692
intro 25693
dne 25694
intro 25695
intro 25696
gen 25697
gen 25698
gen 25699
mp 242 25451 25700
intro 25701
+ 5 208
= 25703 0
= 208 0
imp 25704 25705
imp 232 25706
all 25707
= 5915 0
imp 25709 1514
ind 232
mp 25710 25711 6255
= 9 0
nz 8
law 25714
s 18
= 25716 1
+ 17 6
= 1 25718
addS 5 1
law 25720
refl 25703
law 25722
subst 25719 25703 9 25721 25723
subst 25717 25703 0 2910 25724
mp 25713 25715 25725
intro 25726
dne 25727
intro 25728
intro 25729
gen 25730
mp 25708 25712 25731
gen 25732
mp 234 25702 25733
intro 25734
spec 15408 1 15409
spec 9088 5 25736
spec 17246 1 17247
mp 123 25738 2910
mp 202 25739 2910
mp 201 25737 25740
mp 219 25741 2910
mp 18317 18318 25742
intro 25743
dne 25744
intro 25745
intro 25746
gen 25747
gen 25748
mp 230 25735 25749
intro 25750
mp 207 24207 2910
spec 325 1 2910
+ 322 5
= 25754 1
= 1 148
refl 150
law 25757
subst 25756 150 17 2910 25758
subst 1705 17 150 25759 4772
= 25754 143
+ 51 11021
+ 127 208
+ 142 6
= 1 25764
= 25764 1
+ 142 20437
= 25767 1
+ 51 5124
= 25769 328
refl 14627
law 25771
subst 25770 128 11021 25602 25772
+ 142 328
+ 51 143
= 25774 25775
spec 20676 51 20677
spec 25776 1 25777
subst 25768 14627 25762 25773 25778
= 25764 143
refl 25763
law 25781
subst 25780 208 328 16210 25782
subst 25766 14626 25762 25779 25783
subst 25765 25763 25762 25784 25782
+ 14580 1
+ 14624 5
= 25787 1
+ 14624 1
= 25789 25775
spec 22182 127 22183
spec 25790 1 25791
subst 25788 14627 25762 25773 25792
= 25754 13
refl 769
law 25795
subst 25794 412 14580 21233 25796
subst 25755 25786 25762 25793 25797
subst 25755 25762 25763 25785 25798
subst 25761 208 5 11975 25799
subst 25755 150 17 25760 25800
mp 9079 25753 25801
intro 25802
mp 327 2910 25803
intro 25804
gen 25805
mp 211 25752 25806
intro 25807
dne 25808
mp 9082 2910 25809
intro 25810
= 127 128
subst 25812 0 1 4744 14380
subst 2651 25 5 2910 25813
mp 37 2910 25814
intro 25815
dne 25816
mp 9082 2910 25817
intro 25818
mp 207 25811 25819
intro 25820
dne 25821
mp 9082 2910 25822
intro 25823
gen 25824
mp 122 2910 25825
intro 25826
dne 25827
intro 25828
intro 25829
gen 25830
gen 25831
mp 226 25751 25832
intro 25833
imp 201 89
= 8 183
imp 25836 89
all 25837
imp 25838 89
imp 25835 25839
all 25840
imp 221 25841
all 25842
imp 112 89
imp 25844 1678
all 25845
ind 221
mp 112 2910 4899
intro 25848
dne 25849
intro 25850
gen 25851
mp 25846 25847 25852
spec 190 1 2910
spec 189 17 25854
spec 25414 1 2910
imp 739 9800
spec 190 17 2910
spec 25857 1 25858
mp 136 25859 2910
subst 9776 208 5 11975 25860
mp 9082 2910 25861
intro 25862
mp 401 25856 25863
mp 393 25855 25864
subst 24583 208 5 11975 25865
mp 8990 2910 25866
intro 25867
gen 25868
mp 211 25752 25869
intro 25870
dne 25871
mp 25839 2910 25872
intro 25873
spec 112 6 2910
subst 24517 0 1 4744 25875
mp 25839 2910 25876
intro 25877
mp 207 25874 25878
intro 25879
dne 25880
intro 25881
gen 25882
intro 25883
gen 25884
mp 25843 25853 25885
mp 222 25834 25886
intro 25887
imp 25705 89
= 6 208
imp 25890 89
all 25891
imp 25892 89
imp 25889 25893
imp 213 25894
all 25895
= 0 208
imp 25897 89
all 25898
imp 25899 89
imp 1527 25900
ind 213
dne 12787
intro 25903
mp 25901 25902 25904
= 208 208
spec 25891 1 2910
refl 208
law 25908
mp 25906 25907 25909
intro 25910
intro 25911
intro 25912
gen 25913
mp 25896 25905 25914
mp 214 25888 25915
intro 25916
mp 201 25737 2910
spec 125 1 2910
spec 124 5 25919
subst 1668 5 1 2910 4823
mp 1047 25920 25921
mp 219 25918 25922
mp 18317 18318 25923
intro 25924
intro 25925
gen 25926
gen 25927
mp 205 25917 25928
intro 25929
nz 1
law 25931
= 25703 10532
+ 1 6
= 25934 5915
= 6 0
imp 25935 25936
+ 1 183
= 25938 13
= 183 5
imp 25939 25940
all 25941
spec 46 208 2910
spec 25942 0 25943
spec 25937 5 25944
= 25718 1
= 1 14374
refl 10532
law 25948
subst 25947 10532 5 10534 25949
subst 22696 5 10532 25950 2910
+ 17 20437
= 25952 1
+ 17 328
= 25954 22705
spec 20520 51 20521
spec 25955 1 25956
subst 25953 21684 22693 22703 25957
= 25718 25
subst 25959 208 328 16210 25723
subst 25946 21683 22693 25958 25960
subst 25946 22693 7 22730 25961
subst 25946 7 10532 25951 25962
mp 25933 25945 25963
mp 25705 25932 25964
mp 89 2910 25965
intro 25966
gen 25967
mp 194 2910 25968
intro 25969
dne 25970
intro 25971
gen 25972
mp 197 25930 25973
intro 25974
spec 9834 1 2910
+ 412 5
= 25977 208
= 1 150
refl 25
law 25980
subst 25979 25 5 2910 25981
subst 1668 5 25 25982 4823
= 25977 1
+ 51 42
s 25
s 150
= 1 25987
= 25987 1
+ 42 51
+ 10986 51
= 25991 1
+ 1 14578
spec 21685 17 21687
+ 1 14598
+ 5 14600
= 25996 8
refl 25995
law 25998
subst 25997 14598 14578 14599 25999
+ 10986 1
= 26001 20518
spec 22 17 20228
spec 26002 51 26003
subst 25992 25995 25993 26000 26004
subst 25992 25993 25985 25994 26005
s 42
= 1 25991
+ 42 0
s 26009
+ 10986 0
s 26011
= 26012 208
add0 42
law 26014
refl 26010
law 26016
subst 26013 26009 42 26015 26017
addS 42 0
law 26019
subst 25992 26010 26007 26018 26020
refl 25990
law 26022
subst 26008 25990 26007 26021 26023
= 25987 208
refl 25986
law 26026
subst 26025 25 42 11024 26027
subst 25989 26007 25990 26024 26028
subst 25989 25990 25985 26006 26029
subst 25988 25986 25985 26030 26027
+ 14580 5
= 26032 1
+ 51 150
= 26034 328
refl 22705
law 26036
subst 26035 25 42 11024 26037
= 25786 14627
spec 22182 17 22183
spec 26039 1 26040
subst 26033 22705 25985 26038 26041
= 25977 13
refl 184
law 26044
subst 26043 183 14578 14615 26045
subst 25984 22704 25985 26042 26046
subst 25984 25985 25986 26031 26047
subst 25978 25 5 25983 26048
mp 185 25976 26049
intro 26050
mp 9836 2910 26051
intro 26052
gen 26053
mp 122 2910 26054
intro 26055
dne 26056
intro 26057
gen 26058
gen 26059
mp 191 25975 26060
intro 26061
spec 145 1 2910
+ 128 5
= 26064 18
= 11500 128
= 5124 127
imp 26066 26067
= 5127 8
= 5119 5
imp 26069 26070
all 26071
spec 40 128 2910
spec 26072 17 26073
spec 26068 5 26074
+ 5124 17
= 26076 1
+ 1 10986
+ 148 5
= 1 26079
= 26079 1
+ 5090 5
= 26082 1
+ 5 11021
spec 32 127 20536
+ 17 5124
= 26086 25
refl 20518
law 26088
subst 26087 128 11021 25602 26089
+ 5090 1
+ 17 143
= 26091 26092
spec 20186 127 20187
spec 26093 1 26094
subst 26083 20518 26084 26090 26095
subst 26083 26084 26078 26085 26096
= 26079 13
refl 174
law 26099
subst 26098 150 10986 11310 26100
subst 26081 26001 26078 26097 26101
subst 26080 174 26078 26102 26100
+ 11021 5
+ 25525 17
= 26105 1
+ 1 150
+ 5 148
= 26108 8
refl 26107
law 26110
subst 26109 150 10986 11310 26111
+ 25525 1
= 26113 14630
spec 22 127 20228
spec 26114 5 26115
subst 26106 26107 26078 26112 26116
= 26076 42
refl 26064
law 26119
subst 26118 128 11021 25602 26120
subst 26077 26104 26078 26117 26121
subst 26077 26078 174 26103 26122
subst 26077 174 18 2910 26123
mp 26065 26075 26124
mp 129 26063 26125
intro 26126
mp 147 2910 26127
intro 26128
gen 26129
mp 177 2910 26130
intro 26131
dne 26132
intro 26133
gen 26134
gen 26135
gen 26136
mp 182 26062 26137
intro 26138
= 6411 161
imp 26140 89
all 26141
imp 26142 89
= 25045 1235
imp 26144 89
all 26145
imp 26146 89
+ 7879 1006
+ 1235 26148
= 26149 161
spec 26145 26148 2910
+ 2039 64
+ 14443 26152
= 26153 1171
= 1 7104
refl 584
law 26156
subst 26155 584 142 2910 26157
subst 5117 142 584 26158 9960
* 7104 5
+ 2039 26160
+ 14443 26161
* 7104 1
= 26162 26163
= 1 5124
refl 128
law 26166
subst 26165 128 17 2910 26167
subst 1705 17 128 26168 4772
= 26162 1
+ 7879 901
+ 5031 26171
+ 64 26172
* 584 128
* 7104 5124
= 1 26175
= 26175 1
+ 5 285
* 26178 11021
+ 17 621
* 26180 25525
= 26181 1
+ 64 7879
+ 5031 901
+ 26183 26184
+ 7904 2039
+ 1070 8608
+ 26186 26187
= 26188 1
+ 7879 26184
+ 64 26190
+ 2039 26187
+ 7904 26192
= 26193 20910
+ 2039 20156
+ 1070 22167
= 26195 26196
spec 23132 5031 23133
spec 26197 901 26198
refl 26191
law 26200
subst 26194 26190 26172 26199 26201
+ 26186 1
= 26203 25624
spec 21020 7879 21021
spec 26204 26184 26205
subst 26189 26191 26173 26202 26206
* 5 11021
* 285 11021
+ 26208 26209
* 17 25525
* 621 25525
+ 26211 26212
= 26213 1
+ 26183 26209
+ 26186 26212
= 26216 26203
= 26212 1
+ 1363 1235
+ 6430 14443
= 26220 1
+ 5031 1235
+ 1070 14443
= 26223 20156
spec 20745 127 20746
refl 26222
law 26226
subst 26224 1235 901 26225 26227
+ 1 14443
= 26220 26229
refl 26219
law 26231
subst 26230 1363 5031 20747 26232
subst 26221 26222 26184 26228 26233
* 621 8
+ 6430 1600
= 26235 26236
spec 11782 1 11783
spec 26237 127 26238
subst 26218 26219 26184 26234 26239
refl 26215
law 26241
subst 26217 26209 26184 26240 26242
+ 1 26212
= 26213 26244
= 26211 1
+ 59 7879
+ 69 2039
= 26248 22977
refl 26247
law 26250
subst 26249 59 64 7917 26251
spec 20294 1 20295
spec 72 127 26253
subst 26246 26247 26183 26252 26254
refl 26210
law 26256
subst 26245 26208 26183 26255 26257
subst 26214 26215 26185 26243 26258
* 26180 1
+ 70 1600
= 26260 26261
* 150 1
+ 370 59
= 26263 26264
all 26265
spec 80 5 2910
spec 26266 285 26267
spec 26262 11021 26268
subst 26182 26210 26185 26259 26269
subst 26182 26185 26173 26207 26270
* 26178 128
* 26180 5124
= 26273 26260
refl 26272
law 26275
subst 26274 128 11021 25602 26276
* 1 5124
= 26175 26278
spec 11093 5 11094
refl 26174
law 26281
subst 26279 584 26178 26280 26282
subst 26177 26272 26179 26277 26283
subst 26177 26179 26173 26271 26284
subst 26176 26174 26173 26285 26282
+ 5031 7879
+ 64 26287
+ 901 26288
+ 1070 2039
+ 7904 26290
+ 8608 26291
= 26292 1
+ 901 26287
+ 64 26294
+ 8608 26290
+ 7904 26296
= 26297 20910
= 26296 1
+ 901 7879
+ 5031 26300
+ 8608 2039
+ 1070 26302
= 26303 20156
+ 8608 1
+ 1 8608
= 26305 26306
spec 15 901 2910
spec 26307 7879 26308
refl 26301
law 26310
subst 26304 26300 26171 26309 26311
+ 8608 20156
+ 1070 26305
= 26313 26314
+ 8706 8
+ 8706 1
+ 5 26317
= 26316 26318
all 26319
spec 34 901 2910
spec 26320 5031 26321
spec 26315 7879 26322
subst 26299 26301 26172 26312 26323
refl 26295
law 26325
subst 26298 26294 26172 26324 26326
+ 8608 20910
+ 7904 26305
= 26328 26329
spec 26320 64 26321
spec 26330 26287 26331
subst 26293 26295 26173 26327 26332
* 584 1
+ 7879 26334
+ 901 26335
+ 8608 26161
= 26337 26305
= 26161 1
+ 64 5031
+ 7879 26340
+ 7904 1070
+ 2039 26342
= 26343 1
+ 7879 5031
+ 64 26345
+ 2039 1070
+ 7904 26347
= 26348 20910
spec 22978 5031 22979
refl 26346
law 26351
subst 26349 26345 26287 26350 26352
spec 25625 5031 25626
subst 26344 26346 26288 26353 26354
= 26161 22167
= 26160 1
* 26178 1
* 26180 5
= 26359 1
+ 59 1363
+ 69 6430
= 26362 1
+ 64 1363
+ 7904 6430
= 26365 20910
refl 26364
law 26367
subst 26366 1363 5031 20747 26368
= 26362 11751
refl 26361
law 26371
subst 26370 59 64 7917 26372
subst 26363 26364 26340 26369 26373
spec 26262 1 26268
subst 26360 26361 26340 26374 26375
= 26160 64
refl 26334
law 26378
subst 26377 584 26178 26280 26379
subst 26357 26358 26340 26376 26380
refl 26335
law 26382
subst 26356 26334 26340 26381 26383
subst 26339 26341 26288 26355 26384
refl 26336
law 26386
subst 26338 26335 26288 26385 26387
+ 1 26161
= 26162 26389
+ 1235 26335
refl 26391
law 26392
subst 26390 1235 901 26225 26393
subst 26170 26336 26289 26388 26394
subst 26170 26289 26173 26333 26395
subst 26170 26173 26174 26286 26396
subst 26164 128 17 26169 26397
subst 26154 584 142 26159 26398
mp 26150 26151 26399
intro 26400
mp 26147 2910 26401
intro 26402
gen 26403
mp 131 2910 26404
intro 26405
dne 26406
mp 26143 2910 26407
intro 26408
gen 26409
mp 146 2910 26410
intro 26411
dne 26412
intro 26413
intro 26414
gen 26415
gen 26416
gen 26417
gen 26418
mp 173 26139 26419
intro 26420
+ 14571 1
= 26422 148
imp 26423 89
all 26424
imp 26425 89
+ 1238 1
= 26427 14571
imp 26428 89
all 26429
imp 26430 89
+ 14571 8
= 26432 148
spec 26429 8 2910
+ 1238 18
= 26435 11021
+ 7104 1
= 26435 26437
= 26435 1
+ 5 5085
+ 1 26440
+ 584 128
+ 7104 5124
= 1 26443
= 26443 1
+ 26178 11021
+ 26180 25525
= 26447 1
+ 1 5085
+ 5 26449
spec 32 5085 20536
+ 285 11021
+ 5 26452
+ 621 25525
+ 17 26454
= 26455 25
= 26454 1
+ 1 14571
+ 5 1238
= 26459 8
spec 11093 127 11094
refl 26458
law 26462
subst 26460 14571 5085 26461 26463
+ 628 8
+ 5 2143
= 26465 26466
all 26467
spec 34 285 2910
spec 26468 1 26469
spec 10977 127 26470
subst 26457 26458 26449 26464 26471
refl 26453
law 26473
subst 26456 26452 26449 26472 26474
+ 26180 1
+ 17 1549
= 26476 26477
spec 20186 285 20187
spec 26478 11021 26479
subst 26448 26453 26450 26475 26480
subst 26448 26450 26441 26451 26481
+ 26178 128
+ 26180 5124
= 26484 26476
refl 26483
law 26486
subst 26485 128 11021 25602 26487
+ 1 5124
= 26443 26489
refl 26442
law 26491
subst 26490 584 26178 26280 26492
subst 26445 26483 26446 26488 26493
subst 26445 26446 26441 26482 26494
subst 26444 26442 26441 26495 26492
+ 5085 13
+ 5102 11437
= 26498 1
+ 1 26178
+ 127 26500
+ 5 26180
+ 142 26502
= 26503 1
+ 127 26178
+ 1 26505
+ 142 26180
+ 5 26507
= 26508 8
+ 142 25
= 26510 26092
spec 20676 5 20677
spec 26511 285 26512
refl 26506
law 26514
subst 26509 26505 26440 26513 26515
spec 14631 26178 20684
subst 26504 26506 26441 26516 26517
+ 285 13
+ 127 26519
+ 621 11437
+ 142 26521
= 26522 143
= 26521 1
+ 1 584
+ 5 7104
= 26526 8
refl 26525
law 26528
subst 26527 584 26178 26280 26529
spec 10977 5 26470
subst 26524 26525 26500 26530 26531
refl 26520
law 26533
subst 26523 26519 26500 26532 26534
+ 142 1549
= 5108 26536
= 11511 20673
all 26538
spec 23 127 2910
spec 26539 285 26540
spec 26537 13 26541
subst 26499 26520 26501 26535 26542
subst 26499 26501 26441 26518 26543
+ 5085 8
+ 5102 18
= 26546 5108
refl 26545
law 26548
subst 26547 8 13 11463 26549
+ 1 18
= 26435 26551
refl 26432
law 26553
subst 26552 14571 5085 26461 26554
subst 26439 26545 26497 26550 26555
subst 26439 26497 26441 26544 26556
subst 26439 26441 26442 26496 26557
subst 26438 128 17 26169 26558
subst 26436 584 142 26159 26559
mp 26433 26434 26560
intro 26561
mp 26431 2910 26562
intro 26563
gen 26564
mp 131 2910 26565
intro 26566
dne 26567
mp 26426 2910 26568
intro 26569
gen 26570
mp 146 2910 26571
intro 26572
dne 26573
intro 26574
intro 26575
gen 26576
gen 26577
gen 26578
gen 26579
mp 160 26421 26580
intro 26581
= 14629 17
spec 9818 8 2910
+ 285 18
= 26585 1
= 26585 13
= 1 5119
subst 26588 5124 127 2910 17906
subst 4547 127 5124 26589 16512
+ 1 25525
+ 5119 5
= 1 26592
= 26592 1
+ 18082 5
= 26595 1
+ 5 9946
spec 32 142 20536
+ 17 584
= 26599 25
spec 10734 1 10735
refl 14630
law 26602
subst 26600 143 9946 26601 26603
+ 18082 1
+ 17 1424
= 26605 26606
spec 20186 142 20187
spec 26607 1 26608
subst 26596 14630 26597 26604 26609
subst 26596 26597 26591 26598 26610
= 26592 13
spec 10734 5 10735
refl 11500
law 26614
subst 26612 5124 25525 26613 26615
subst 26594 26113 26591 26611 26616
subst 26593 11500 26591 26617 26615
+ 142 13
+ 285 11437
= 26620 1
+ 5 5119
= 26622 8
refl 26489
law 26624
subst 26623 5124 25525 26613 26625
spec 10978 1 10979
spec 20675 5 26627
subst 26621 26489 26591 26626 26628
= 26585 1424
refl 14629
law 26631
subst 26630 8 13 11463 26632
subst 26586 26619 26591 26629 26633
subst 26586 26591 11500 26618 26634
subst 26587 5124 127 26590 26635
subst 26586 128 17 26169 26636
mp 26583 26584 26637
intro 26638
mp 9820 2910 26639
intro 26640
gen 26641
mp 131 2910 26642
intro 26643
dne 26644
mp 1409 2910 26645
intro 26646
gen 26647
mp 131 2910 26648
intro 26649
dne 26650
intro 26651
intro 26652
gen 26653
gen 26654
gen 26655
mp 141 26582 26656
intro 26657
= 10532 1
spec 121 0 2910
= 14374 1
subst 26661 5 1 2910 10534
mp 26659 26660 26662
intro 26663
intro 26664
gen 26665
gen 26666
mp 126 26658 26667
intro 26668
= 16183 208
spec 115 51 2910
= 1 6
subst 26672 208 328 16210 25909
subst 16188 328 208 26673 16185
mp 26670 26671 26674
intro 26675
gen 26676
mp 118 26669 26677
intro 26678
spec 110 1 2910
mp 3 26680 9634
intro 26681
gen 26682
mp 113 26679 26683
intro 26684
= 5915 1
spec 105 0 2910
mp 26686 26687 16193
intro 26688
gen 26689
mp 108 26685 26690
intro 26691
* 1 0
= 26693 0
spec 100 0 2910
mul0 1
law 26696
mp 26694 26695 26697
intro 26698
gen 26699
mp 103 26692 26700
intro 26701
spec 95 1 2910
mp 56 26703 4438
intro 26704
gen 26705
mp 98 26702 26706
intro 26707
spec 90 51 2910
mp 53 26709 4757
intro 26710
gen 26711
mp 93 26708 26712
intro 26713
* 69 208
* 17 236
= 26715 26716
imp 84 26717
all 26718
* 59 0
* 5 26693
= 26720 26721
ind 84
* 69 0
= 26724 1
= 4916 70
= 1 6257
refl 26693
law 26728
subst 26727 26693 0 26697 26729
refl 6257
law 26731
subst 26726 0 26693 26730 26732
= 1 4916
subst 26734 6257 0 6272 26732
subst 4715 6257 26721 26733 26735
mul0 59
law 26737
subst 26725 0 26721 26736 26738
mp 26722 26723 26739
* 462 6
= 26741 1
+ 82 69
* 462 5
+ 26744 462
= 26745 1
+ 83 69
+ 23373 462
= 26748 1
+ 59 5
* 17 26750
+ 69 17
* 127 26752
= 26753 370
= 1 25499
mulS 5 1
law 26756
refl 236
law 26758
subst 26755 236 26750 26757 26759
refl 26751
law 26761
subst 26754 26750 236 26760 26762
= 1 26753
* 127 1691
+ 23373 370
= 26765 26766
spec 21085 59 21086
spec 26767 5 26768
subst 26764 26751 26747 26769 26762
subst 26749 26751 26716 26763 26770
= 26745 22509
refl 26743
law 26773
subst 26772 82 83 2910 26774
subst 26746 26747 26716 26771 26775
mulS 69 1
law 26777
subst 26742 26743 26716 26776 26778
intro 26779
gen 26780
mp 26719 26740 26781
gen 26782
gen 26783
mp 87 26714 26784
intro 26785
* 1031 5
= 26787 1
* 1 18
* 5 1031
= 26790 1
+ 1459 64
+ 7879 7904
= 26793 1
+ 70 64
+ 163 7904
= 26796 2418
spec 66 1 2910
spec 65 5 26798
refl 26795
law 26800
subst 26797 64 59 26799 26801
= 26793 25578
spec 65 17 26798
refl 26792
law 26805
subst 26803 1459 70 26804 26806
subst 26794 26795 77 26802 26807
* 5 128
+ 7879 59
= 26809 26810
spec 73 17 20330
spec 26811 5 26812
subst 26791 26792 77 26808 26813
* 1031 1
* 1 1031
= 26815 26816
spec 66 18 2910
spec 26817 1 26818
subst 26788 26789 77 26814 26819
gen 26820
gen 26821
gen 26822
mp 81 26786 26823
intro 26824
* 17 25703
+ 69 235
= 26826 26827
imp 72 26828
all 26829
* 5 5915
+ 59 6257
= 26831 26832
ind 72
* 17 10532
= 26835 1
= 69 1
+ 59 0
+ 69 0
= 26839 1691
refl 26838
law 26841
subst 26840 0 6257 26735 26842
= 1 26839
add0 59
law 26845
subst 26844 26838 59 26846 26842
subst 26837 26838 26832 26843 26847
= 26835 70
refl 26831
law 26850
subst 26849 5915 1 16193 26851
subst 26836 59 26832 26848 26852
mp 26833 26834 26853
* 127 25718
= 26855 1
* 17 9
* 127 25716
= 26858 1
+ 68 17
* 127 18
+ 26861 127
= 26862 1
+ 71 17
+ 462 163
+ 26865 127
= 26866 1
+ 70 17
+ 69 26868
+ 163 127
+ 462 26870
= 26871 1885
mulS 17 1
law 26873
subst 25420 235 26868 26874 25422
refl 26869
law 26876
subst 26872 26868 235 26875 26877
+ 26865 1
+ 462 2418
= 26879 26880
+ 6393 1
+ 1916 8
= 26882 26883
all 26884
spec 23 69 2910
spec 26885 70 26886
spec 26881 17 26887
subst 26867 26869 26827 26878 26888
= 26862 11021
refl 26860
law 26891
subst 26890 68 71 2910 26892
subst 26863 26864 26827 26889 26893
mulS 17 8
law 26895
subst 26859 26860 26827 26894 26896
= 26855 370
refl 26826
law 26899
subst 26898 25703 9 25721 26900
subst 26856 26857 26827 26897 26901
intro 26902
gen 26903
mp 26830 26854 26904
gen 26905
gen 26906
mp 75 26825 26907
intro 26908
= 236 24225
imp 65 26910
all 26911
= 26693 48
ind 65
= 6257 1
subst 6583 48 0 6581 6585
subst 26915 0 48 26916 26697
mp 26913 26914 26917
= 25499 1
= 26752 1
+ 64 5
* 6 17
= 1 26922
spec 62 1 2910
spec 61 5 26924
refl 24225
law 26926
subst 26923 24225 26921 26925 26927
= 26752 42
refl 26750
law 26930
subst 26929 59 64 2910 26931
subst 26920 26921 24225 26928 26932
subst 26919 26750 24225 26933 26757
intro 26934
gen 26935
mp 26912 26918 26936
gen 26937
mp 67 26909 26938
intro 26939
* 6 208
+ 236 208
= 26941 26942
imp 61 26943
all 26944
+ 26693 0
= 24343 26946
ind 61
= 24347 1
= 1 6258
add0 26693
law 26951
refl 26946
law 26953
subst 26950 26946 26693 26952 26954
subst 4715 26693 26946 26955 26730
subst 26949 0 26946 26956 24351
mp 26947 26948 26957
* 183 6
= 26959 1
+ 9849 183
= 26961 1
+ 60 6
+ 69 5
+ 26964 183
= 26965 1
+ 60 5
s 26967
+ 26964 17
s 26969
= 26970 1
+ 26750 1
s 26972
+ 26752 5
s 26974
= 26975 1
+ 26750 208
+ 26752 6
= 26978 25934
refl 26977
law 26980
subst 26979 26750 236 26760 26981
= 1 26978
addS 26750 1
law 26984
subst 26983 26977 26973 26985 26981
subst 26976 26977 26942 26982 26986
= 26970 208
+ 26964 1
+ 1691 5
= 26989 26990
+ 554 1
+ 1885 5
= 26992 26993
all 26994
spec 29 59 2910
spec 26995 1 26996
spec 26991 5 26997
refl 26968
law 26999
subst 26988 26967 26972 26998 27000
subst 26971 26973 26942 26987 27001
addS 60 5
law 27003
subst 26966 26968 26942 27002 27004
= 26961 25938
subst 27006 58 60 2910 24471
subst 26962 26963 26942 27005 27007
mulS 6 1
law 27009
subst 26960 24469 26942 27008 27010
intro 27011
gen 27012
mp 26945 26958 27013
gen 27014
mp 63 26940 27015
intro 27016
* 51 208
= 27018 208
imp 56 27019
all 27020
* 51 0
= 27022 0
ind 56
mul0 51
law 27025
mp 27023 27024 27026
* 51 6
= 27028 1
+ 55 51
+ 251 51
= 27031 1
+ 55 0
s 27033
+ 251 0
s 27035
= 27036 1
subst 16203 55 1 2910 16205
= 27036 208
add0 55
law 27040
refl 27034
law 27042
subst 27039 27033 55 27041 27043
subst 27037 16173 208 27038 27044
addS 55 0
law 27046
subst 27032 27034 208 27045 27047
mulS 51 1
law 27049
subst 27029 27030 208 27048 27050
intro 27051
gen 27052
mp 27021 27027 27053
mp 57 27017 27054
intro 27055
= 20278 1
+ 26693 1
+ 6257 5
= 27059 1
= 27059 13
refl 27058
law 27062
subst 27061 26693 0 26697 27063
subst 27060 2 1 9634 27064
mulS 1 0
law 27066
subst 27057 27058 1 27065 27067
gen 27068
mp 54 27056 27069
intro 27070
* 0 208
= 27072 0
imp 49 27073
all 27074
* 0 0
= 27076 0
ind 49
mul0 0
law 27079
mp 27077 27078 27080
* 0 6
= 27082 1
+ 48 0
+ 6582 0
= 27085 1
add0 48
law 27087
subst 27086 48 0 2910 27088
mulS 0 1
law 27090
subst 27083 27084 0 27089 27091
intro 27092
gen 27093
mp 27075 27081 27094
mp 50 27071 27095
intro 27096
= 128 25
imp 27098 6391
= 143 8
imp 27100 5084
all 27101
spec 40 17 2910
spec 27102 5 27103
spec 27099 1 27104
= 150 1
= 10986 1
spec 14 5 16184
subst 27107 13 8 27108 2910
subst 27106 42 8 27109 11024
mp 36 27105 27110
intro 27111
gen 27112
gen 27113
gen 27114
mp 47 27097 27115
intro 27116
+ 17 208
= 27118 25703
imp 27119 37
imp 38 27120
all 27121
= 10532 5915
imp 27123 119
ind 38
subst 26661 5915 1 16193 2910
subst 1931 10532 1 27126 25950
intro 27127
mp 27124 27125 27128
= 25986 9
inj 25 8
law 27131
+ 127 6
= 27133 1
subst 27134 25703 9 25721 2910
= 1 27133
addS 17 1
law 27137
refl 27118
law 27139
subst 27136 27118 25986 27138 27140
subst 25989 27118 9 27135 27141
mp 27130 27132 27142
mp 36 2910 27143
intro 27144
intro 27145
gen 27146
mp 27122 27129 27147
gen 27148
gen 27149
mp 41 27117 27150
intro 27151
+ 127 18
= 27153 1
+ 1031 5
= 27155 1
+ 11437 1
+ 11560 1
= 27158 20937
spec 20186 17 20187
spec 27159 1 27160
= 27155 13
spec 11022 5 11023
refl 19
law 27164
subst 27162 18 11437 27163 27165
subst 27156 27157 31 27161 27166
= 1 27155
= 1038 20936
spec 14648 5 14649
spec 27169 1 27170
subst 27168 19 20 27171 27165
subst 27154 19 31 27167 27172
gen 27173
gen 27174
gen 27175
mp 35 27152 27176
intro 27177
+ 17 13
+ 150 17
= 1 27180
spec 14648 1 14649
spec 20185 5 27182
refl 26
law 27184
subst 27181 26 27179 27183 27185
= 27153 128
refl 20
law 27188
subst 27187 8 13 11463 27189
subst 27154 27179 26 27186 27190
subst 27156 20 26 27191 27171
gen 27192
gen 27193
gen 27194
mp 30 27178 27195
intro 27196
+ 18 208
+ 17 25703
= 27198 27199
imp 21 27200
all 27201
+ 8 0
+ 5 5915
= 27203 27204
ind 21
+ 18 0
= 27207 1
= 18 25
= 1 10532
refl 5915
law 27211
subst 27210 5915 1 16193 27212
refl 8
law 27214
subst 27209 1 5915 27213 27215
add0 8
law 27217
subst 27208 8 27204 27216 27218
mp 27205 27206 27219
+ 1031 6
= 27221 1
s 19
s 27155
= 27224 1
s 20
s 27153
= 27227 1
+ 17 9
+ 127 25716
= 27230 128
refl 27229
law 27232
subst 27231 9 25703 25724 27233
= 1 27230
addS 17 8
law 27236
subst 27235 27229 27226 27237 27233
subst 27228 27229 27199 27234 27238
= 27224 208
refl 27223
law 27241
subst 27240 19 20 2910 27242
subst 27225 27226 27199 27239 27243
addS 18 1
law 27245
subst 27222 27223 27199 27244 27246
intro 27247
gen 27248
mp 27202 27220 27249
gen 27250
gen 27251
mp 24 27197 27252
intro 27253
= 25703 22688
imp 14 27255
all 27256
= 5915 2
ind 14
= 1 11501
refl 2
law 27261
subst 27260 2 1 9634 27262
subst 26659 1 2 27263 16193
mp 27258 27259 27264
s 13
= 1 22691
spec 11 1 2910
spec 10 5 27268
subst 27267 22688 27266 27269 22736
= 25716 208
refl 9
law 27272
subst 27271 8 13 2910 27273
subst 25717 27266 22688 27270 27274
subst 25946 9 22688 27275 25721
intro 27276
gen 27277
mp 27257 27265 27278
gen 27279
mp 16 27254 27280
intro 27281
+ 6 208
s 25703
= 27283 27284
imp 10 27285
all 27286
+ 208 0
= 27288 16189
ind 10
+ 6 0
= 27291 1
subst 25890 1 5915 27213 25909
add0 208
law 27294
subst 27292 208 16189 27293 27295
mp 27289 27290 27296
+ 183 6
= 27298 1
s 7
s 22694
= 27301 1
s 9
s 25716
= 27304 208
refl 27303
law 27306
subst 27305 9 25703 25724 27307
= 27301 208
refl 27300
law 27310
subst 27309 7 9 2910 27311
subst 27302 27303 27284 27308 27312
addS 6 1
law 27314
subst 27299 27300 27284 27313 27315
intro 27316
gen 27317
mp 27287 27297 27318
gen 27319
mp 12 27282 27320
intro 27321
+ 0 208
= 27323 208
imp 3 27324
all 27325
= 6267 0
ind 3
mp 27327 27328 6269
+ 0 6
= 27330 1
s 2
s 11501
= 27333 208
refl 27332
law 27335
subst 27334 2 1 2910 27336
addS 0 1
law 27338
subst 27331 27332 208 27337 27339
intro 27340
gen 27341
mp 27326 27329 27342
mp 4 27322 27343"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 5
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 4
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 3
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 9
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 11
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 9
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 6
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 12
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 8
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 9
theorem result16 : part16.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part16.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 5 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 4 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 3 result9
    (link Peanis.Theory.pa target part9.rest 9 result10
    (link Peanis.Theory.pa target part10.rest 11 result11
    (link Peanis.Theory.pa target part11.rest 9 result12
    (link Peanis.Theory.pa target part12.rest 6 result13
    (link Peanis.Theory.pa target part13.rest 12 result14
    (link Peanis.Theory.pa target part14.rest 8 result15
    (link Peanis.Theory.pa target part15.rest 9 result16 bodyOk)))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0)))) → False)) → False) → (((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((n0 = 0) → (n2 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n0) → False)) → False) → ((((n0 * n2) + n6) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n6 : Nat, ((((((∀ n7 : Nat, (((n0 + n7) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n2 = 0) → (n3 = 0)) → (((((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n3) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n3) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n3) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n7 * n6) = n2) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n0) → False)) → False) → (((n2 = 0) → False) → (((∀ n7 : Nat, (((n0 * n7) = n6) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, ((((((∀ n7 : Nat, (((n0 + n7) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → (((((n1 = 0) → (n4 = 0)) → (((((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n7 * n6) = n1) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n7 : Nat, (((n0 * n7) = n6) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n4) → False)) → False) → (((Nat.succ 0) + n5) = n4)) → ((((∀ n6 : Nat, (((n4 + n6) = (Nat.succ 0)) → False)) → False) → (n5 = 0)) → False)) → False) → (n3 = n5))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0))))) → ((∃ n2 : Nat, ((n0 * n2) = n1)) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((n0 = 0) → (n2 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n0)) → (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n0)) ∧ (((n0 * n2) + n6) = n1))))) → ((∃ n6 : Nat, (((∃ n7 : Nat, ((n0 + n7) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n2 = 0) → (n3 = 0)) ∧ ((∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n3)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n3) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n3) * n9))) + n7)))))))) ∧ ((n7 * n6) = n2))) ∧ ((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n0)) → (((n2 = 0) → False) → ((∃ n7 : Nat, ((n0 * n7) = n6)) → False))))))) → ((∃ n6 : Nat, (((∃ n7 : Nat, ((n0 + n7) = (Nat.succ 0))) → (n4 = 0)) ∧ (((n1 = 0) → (n4 = 0)) ∧ ((∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ ((n7 * n6) = n1))) ∧ ((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n0)) → (((n1 = 0) → False) → ((∃ n7 : Nat, ((n0 * n7) = n6)) → False))))))) → ((((∃ n6 : Nat, (((Nat.succ 0) + n6) = n4)) → (((Nat.succ 0) + n5) = n4)) ∧ ((∃ n6 : Nat, ((n4 + n6) = (Nat.succ 0))) → (n5 = 0))) → (n3 = n5))))))))))))) :=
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
