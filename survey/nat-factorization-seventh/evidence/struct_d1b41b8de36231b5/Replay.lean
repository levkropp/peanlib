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
* 1 11
s 27
= 4 28
imp 29 7
all 30
imp 31 7
v n2
* 3 28
+ 34 1
= 33 35
imp 36 7
all 37
imp 38 7
imp 39 7
imp 32 40
imp 41 7
s 33
+ 43 3
v n7
= 44 45
imp 46 7
all 47
imp 48 7
s 11
+ 50 3
* 43 5
s 52
= 51 53
imp 54 7
all 55
imp 56 7
* 3 53
+ 58 11
= 13 59
imp 60 7
all 61
imp 62 7
imp 63 7
imp 57 64
imp 65 7
v n8
* 11 67
s 68
+ 69 3
s 43
* 71 5
s 72
= 70 73
imp 74 7
all 75
imp 76 7
* 3 73
+ 78 68
= 13 79
imp 80 7
all 81
imp 82 7
imp 83 7
imp 77 84
imp 85 7
imp 66 86
imp 49 87
all 88
all 89
s 5
+ 91 3
v n5
s 93
* 94 11
s 95
= 92 96
imp 97 7
all 98
imp 99 7
* 3 96
+ 101 5
= 33 102
imp 103 7
all 104
imp 105 7
imp 106 7
imp 100 107
imp 108 7
imp 109 7
imp 90 110
imp 111 7
imp 112 7
imp 42 113
imp 114 7
imp 115 7
all 116
imp 117 7
imp 118 7
all 119
imp 120 7
= 12 33
imp 122 7
all 123
imp 124 7
imp 121 125
all 126
v n11
= 44 128
imp 129 7
all 130
imp 131 7
v n12
* 11 133
s 134
+ 135 3
= 136 73
imp 137 7
all 138
imp 139 7
+ 78 134
= 13 141
imp 142 7
all 143
imp 144 7
imp 145 7
imp 140 146
imp 147 7
imp 66 148
imp 132 149
all 150
all 151
s 45
+ 153 3
v n9
s 155
* 156 11
s 157
= 154 158
imp 159 7
all 160
imp 161 7
* 3 158
+ 163 45
= 33 164
imp 165 7
all 166
imp 167 7
imp 168 7
imp 162 169
imp 170 7
imp 171 7
imp 152 172
imp 173 7
imp 174 7
imp 42 175
imp 176 7
imp 177 7
all 178
imp 179 7
imp 180 7
all 181
imp 182 7
= 13 0
= 5 0
imp 184 185
+ 1 3
= 187 93
imp 188 7
all 189
imp 190 7
v n6
= 51 192
imp 193 7
all 194
imp 195 7
* 93 13
+ 197 3
= 198 192
imp 199 7
imp 196 200
imp 201 7
imp 202 7
all 203
imp 204 7
imp 191 205
imp 206 7
imp 186 207
imp 208 7
+ 155 3
= 210 1
imp 211 7
all 212
imp 213 7
imp 214 185
= 44 155
imp 216 7
all 217
imp 218 7
v n14
* 11 220
s 221
+ 222 3
= 223 73
imp 224 7
all 225
imp 226 7
+ 78 221
= 13 228
imp 229 7
all 230
imp 231 7
imp 232 7
imp 227 233
imp 234 7
imp 66 235
imp 219 236
all 237
all 238
* 153 11
s 240
= 92 241
imp 242 7
all 243
imp 244 7
* 3 241
+ 246 5
= 33 247
imp 248 7
all 249
imp 250 7
imp 251 7
imp 245 252
imp 253 7
imp 254 7
imp 239 255
imp 256 7
imp 257 7
imp 42 258
imp 259 7
imp 260 7
all 261
imp 262 7
imp 263 7
all 264
imp 265 7
* 3 11
= 267 93
imp 268 7
imp 266 269
imp 270 7
imp 271 7
all 272
imp 273 7
= 4 155
imp 275 7
all 276
imp 277 7
imp 184 7
* 155 3
= 280 11
imp 281 7
all 282
imp 283 7
imp 284 7
imp 279 285
imp 278 286
imp 287 7
imp 274 288
imp 289 7
imp 290 7
imp 186 291
imp 292 7
imp 293 7
imp 215 294
imp 295 7
imp 296 7
all 297
imp 298 7
= 33 0
imp 214 300
= 192 0
imp 302 300
= 44 67
imp 304 7
all 305
imp 306 7
imp 307 236
all 308
all 309
s 192
* 311 11
s 312
= 92 313
imp 314 7
all 315
imp 316 7
* 3 313
+ 318 5
= 33 319
imp 320 7
all 321
imp 322 7
imp 323 7
imp 317 324
imp 325 7
imp 326 7
imp 310 327
imp 328 7
imp 329 7
imp 42 330
imp 331 7
imp 332 7
all 333
imp 334 7
imp 335 7
all 336
imp 337 7
= 267 45
imp 339 7
imp 338 340
imp 341 7
imp 342 7
all 343
imp 344 7
imp 302 7
imp 346 285
imp 278 347
imp 348 7
imp 345 349
imp 350 7
imp 351 7
imp 303 352
imp 353 7
imp 354 7
imp 301 355
imp 356 7
imp 357 7
all 358
imp 359 7
+ 45 3
= 361 33
imp 362 7
all 363
imp 364 7
+ 192 3
= 366 11
imp 365 367
+ 33 3
= 369 45
imp 370 7
all 371
imp 372 7
= 3 0
imp 373 374
imp 375 7
imp 368 376
imp 377 7
= 33 3
imp 378 379
imp 360 380
imp 299 381
imp 209 382
imp 183 383
all 384
all 385
all 386
all 387
all 388
imp 127 389
imp 26 390
all 391
all 392
all 393"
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
+ 1330 1
= 2742 51
imp 2743 89
all 2744
imp 2745 89
imp 2746 940
imp 2613 940
v n15
* 5 2749
s 2750
+ 2751 1
= 2752 291
imp 2753 89
all 2754
imp 2755 89
+ 296 2750
= 142 2757
imp 2758 89
all 2759
imp 2760 89
imp 2761 89
imp 2756 2762
imp 2763 89
imp 284 2764
imp 947 2765
all 2766
all 2767
imp 2768 982
imp 2769 89
imp 2770 89
imp 265 2771
imp 2772 89
imp 2773 89
all 2774
imp 2775 89
imp 2776 89
all 2777
imp 2778 89
imp 2779 2630
imp 2780 89
imp 2781 89
all 2782
imp 2783 89
= 250 1330
imp 2785 89
all 2786
imp 2787 89
* 1330 1
= 2789 5
imp 2790 89
all 2791
imp 2792 89
imp 2793 89
imp 2636 2794
imp 2788 2795
imp 2796 89
imp 2784 2797
imp 2798 89
imp 2799 89
imp 2748 2800
imp 2801 89
imp 2802 89
imp 2747 2803
imp 2804 89
imp 2805 89
all 2806
imp 2807 89
imp 2808 89
all 2809
+ 1557 1
= 2811 51
imp 2812 89
all 2813
imp 2814 89
imp 2815 940
v n16
* 5 2817
s 2818
+ 2819 1
= 2820 291
imp 2821 89
all 2822
imp 2823 89
+ 296 2818
= 142 2825
imp 2826 89
all 2827
imp 2828 89
imp 2829 89
imp 2824 2830
imp 2831 89
imp 284 2832
imp 947 2833
all 2834
all 2835
imp 2836 982
imp 2837 89
imp 2838 89
imp 265 2839
imp 2840 89
imp 2841 89
all 2842
imp 2843 89
imp 2844 89
all 2845
imp 2846 89
imp 2847 995
imp 2848 89
imp 2849 89
all 2850
imp 2851 89
= 250 1557
imp 2853 89
all 2854
imp 2855 89
* 1557 1
= 2857 5
imp 2858 89
all 2859
imp 2860 89
imp 2861 89
imp 1005 2862
imp 2856 2863
imp 2864 89
imp 2852 2865
imp 2866 89
imp 2867 89
imp 943 2868
imp 2869 89
imp 2870 89
imp 2816 2871
imp 2872 89
imp 2873 89
all 2874
imp 2875 89
imp 2876 89
all 2877
imp 2878 89
hyp
spec 1029 628 2880
spec 2879 142 2881
= 13 17
imp 393 2883
imp 136 940
imp 2885 89
imp 2884 2886
imp 2887 89
imp 2746 1430
imp 1372 2765
all 2890
all 2891
imp 2892 1392
imp 2893 89
imp 2894 89
imp 265 2895
imp 2896 89
imp 2897 89
all 2898
imp 2899 89
imp 2900 89
all 2901
imp 2902 89
imp 2903 2591
imp 2904 89
imp 2905 89
all 2906
imp 2907 89
imp 2597 2794
imp 2788 2909
imp 2910 89
imp 2908 2911
imp 2912 89
imp 2913 89
imp 2575 2914
imp 2915 89
imp 2916 89
imp 2889 2917
imp 2918 89
imp 2919 89
all 2920
imp 2921 89
imp 2746 1555
imp 2495 2765
all 2924
all 2925
imp 2926 2532
imp 2927 89
imp 2928 89
imp 265 2929
imp 2930 89
imp 2931 89
all 2932
imp 2933 89
imp 2934 89
all 2935
imp 2936 89
imp 2937 2347
imp 2938 89
imp 2939 89
all 2940
imp 2941 89
imp 2142 2794
imp 2788 2943
imp 2944 89
imp 2942 2945
imp 2946 89
imp 2947 89
imp 2465 2948
imp 2949 89
imp 2950 89
imp 2923 2951
imp 2952 89
imp 2953 89
all 2954
imp 2955 89
imp 2613 2141
= 328 628
imp 2958 89
all 2959
imp 2960 89
= 7 794
imp 2962 89
all 2963
imp 2964 89
* 628 621
+ 2966 1
= 2967 794
imp 2968 89
imp 2965 2969
imp 2970 89
imp 2971 89
all 2972
imp 2973 89
imp 2961 2974
imp 2975 89
imp 2957 2976
imp 2977 89
imp 2815 2141
= 184 1557
imp 2980 89
all 2981
imp 2982 89
imp 2983 2833
all 2984
all 2985
s 827
* 2987 5
s 2988
= 769 2989
imp 2990 89
all 2991
imp 2992 89
* 1 2989
+ 2994 127
= 17 2995
imp 2996 89
all 2997
imp 2998 89
imp 2999 89
imp 2993 3000
imp 3001 89
imp 3002 89
imp 2986 3003
imp 3004 89
imp 3005 89
imp 265 3006
imp 3007 89
imp 3008 89
all 3009
imp 3010 89
imp 3011 89
all 3012
imp 3013 89
imp 3014 2630
imp 3015 89
imp 3016 89
all 3017
imp 3018 89
imp 2636 2862
imp 2856 3020
imp 3021 89
imp 3019 3022
imp 3023 89
imp 3024 89
imp 2957 3025
imp 3026 89
imp 3027 89
imp 2979 3028
imp 3029 89
imp 3030 89
all 3031
imp 3032 89
imp 2815 1555
= 794 0
imp 3035 1555
imp 2495 2833
all 3037
all 3038
imp 3039 2532
imp 3040 89
imp 3041 89
imp 265 3042
imp 3043 89
imp 3044 89
all 3045
imp 3046 89
imp 3047 89
all 3048
imp 3049 89
= 64 827
imp 3051 89
imp 3050 3052
imp 3053 89
imp 3054 89
all 3055
imp 3056 89
imp 3035 89
imp 3058 2862
imp 2856 3059
imp 3060 89
imp 3057 3061
imp 3062 89
imp 3063 89
imp 3036 3064
imp 3065 89
imp 3066 89
imp 3034 3067
imp 3068 89
imp 3069 89
all 3070
imp 3071 89
imp 2815 942
imp 2574 942
imp 1277 2833
all 3075
all 3076
imp 3077 1447
imp 3078 89
imp 3079 89
imp 265 3080
imp 3081 89
imp 3082 89
all 3083
imp 3084 89
imp 3085 89
all 3086
imp 3087 89
imp 3088 2591
imp 3089 89
imp 3090 89
all 3091
imp 3092 89
imp 2597 2862
imp 2856 3094
imp 3095 89
imp 3093 3096
imp 3097 89
imp 3098 89
imp 3074 3099
imp 3100 89
imp 3101 89
imp 3073 3102
imp 3103 89
imp 3104 89
all 3105
imp 3106 89
= 25 142
imp 3108 89
all 3109
imp 3110 89
imp 3111 390
imp 1409 206
imp 3113 89
imp 3112 3114
imp 3115 89
= 142 1
imp 3116 3117
imp 3107 3118
imp 3072 3119
imp 3033 3120
imp 2978 3121
imp 2574 2613
= 328 794
imp 3124 89
all 3125
imp 3126 89
= 7 827
imp 3128 89
all 3129
imp 3130 89
* 794 628
+ 3132 1
= 3133 827
imp 3134 89
imp 3131 3135
imp 3136 89
imp 3137 89
all 3138
imp 3139 89
imp 3127 3140
imp 3141 89
imp 3123 3142
imp 3143 89
+ 2150 1
= 3145 51
imp 3146 89
all 3147
imp 3148 89
imp 3149 2613
= 184 2150
imp 3151 89
all 3152
imp 3153 89
v n17
* 5 3155
s 3156
+ 3157 1
= 3158 291
imp 3159 89
all 3160
imp 3161 89
+ 296 3156
= 142 3163
imp 3164 89
all 3165
imp 3166 89
imp 3167 89
imp 3162 3168
imp 3169 89
imp 284 3170
imp 3154 3171
all 3172
all 3173
s 1330
* 3175 5
s 3176
= 769 3177
imp 3178 89
all 3179
imp 3180 89
* 1 3177
+ 3182 127
= 17 3183
imp 3184 89
all 3185
imp 3186 89
imp 3187 89
imp 3181 3188
imp 3189 89
imp 3190 89
imp 3174 3191
imp 3192 89
imp 3193 89
imp 265 3194
imp 3195 89
imp 3196 89
all 3197
imp 3198 89
imp 3199 89
all 3200
imp 3201 89
imp 3202 2591
imp 3203 89
imp 3204 89
all 3205
imp 3206 89
= 250 2150
imp 3208 89
all 3209
imp 3210 89
* 2150 1
= 3212 5
imp 3213 89
all 3214
imp 3215 89
imp 3216 89
imp 2597 3217
imp 3211 3218
imp 3219 89
imp 3207 3220
imp 3221 89
imp 3222 89
imp 3123 3223
imp 3224 89
imp 3225 89
imp 3150 3226
imp 3227 89
imp 3228 89
all 3229
imp 3230 89
imp 3149 2141
= 827 0
imp 3233 2141
imp 2983 3171
all 3235
all 3236
imp 3237 3003
imp 3238 89
imp 3239 89
imp 265 3240
imp 3241 89
imp 3242 89
all 3243
imp 3244 89
imp 3245 89
all 3246
imp 3247 89
= 64 1330
imp 3249 89
imp 3248 3250
imp 3251 89
imp 3252 89
all 3253
imp 3254 89
imp 3233 89
imp 3256 3217
imp 3211 3257
imp 3258 89
imp 3255 3259
imp 3260 89
imp 3261 89
imp 3234 3262
imp 3263 89
imp 3264 89
imp 3232 3265
imp 3266 89
imp 3267 89
all 3268
imp 3269 89
imp 3149 942
imp 3035 942
imp 1277 3171
all 3273
all 3274
imp 3275 1447
imp 3276 89
imp 3277 89
imp 265 3278
imp 3279 89
imp 3280 89
all 3281
imp 3282 89
imp 3283 89
all 3284
imp 3285 89
imp 3286 3052
imp 3287 89
imp 3288 89
all 3289
imp 3290 89
imp 3058 3217
imp 3211 3292
imp 3293 89
imp 3291 3294
imp 3295 89
imp 3296 89
imp 3272 3297
imp 3298 89
imp 3299 89
imp 3271 3300
imp 3301 89
imp 3302 89
all 3303
imp 3304 89
= 25 285
imp 3306 89
all 3307
imp 3308 89
imp 3309 474
= 1424 17
imp 3311 89
all 3312
imp 3313 89
imp 3314 206
imp 3315 89
imp 3310 3316
imp 3317 89
= 285 1
imp 3318 3319
imp 3305 3320
imp 3270 3321
imp 3231 3322
imp 3144 3323
all 3324
imp 3035 2574
= 328 827
imp 3327 89
all 3328
imp 3329 89
= 7 1330
imp 3331 89
all 3332
imp 3333 89
* 827 794
+ 3335 1
= 3336 1330
imp 3337 89
imp 3334 3338
imp 3339 89
imp 3340 89
all 3341
imp 3342 89
imp 3330 3343
imp 3344 89
imp 3326 3345
imp 3346 89
v n13
+ 3348 1
= 3349 51
imp 3350 89
all 3351
imp 3352 89
imp 3353 2574
= 184 3348
imp 3355 89
all 3356
imp 3357 89
v n18
* 5 3359
s 3360
+ 3361 1
= 3362 291
imp 3363 89
all 3364
imp 3365 89
+ 296 3360
= 142 3367
imp 3368 89
all 3369
imp 3370 89
imp 3371 89
imp 3366 3372
imp 3373 89
imp 284 3374
imp 3358 3375
all 3376
all 3377
s 1557
* 3379 5
s 3380
= 769 3381
imp 3382 89
all 3383
imp 3384 89
* 1 3381
+ 3386 127
= 17 3387
imp 3388 89
all 3389
imp 3390 89
imp 3391 89
imp 3385 3392
imp 3393 89
imp 3394 89
imp 3378 3395
imp 3396 89
imp 3397 89
imp 265 3398
imp 3399 89
imp 3400 89
all 3401
imp 3402 89
imp 3403 89
all 3404
imp 3405 89
imp 3406 3052
imp 3407 89
imp 3408 89
all 3409
imp 3410 89
= 250 3348
imp 3412 89
all 3413
imp 3414 89
* 3348 1
= 3416 5
imp 3417 89
all 3418
imp 3419 89
imp 3420 89
imp 3058 3421
imp 3415 3422
imp 3423 89
imp 3411 3424
imp 3425 89
imp 3426 89
imp 3326 3427
imp 3428 89
imp 3429 89
imp 3354 3430
imp 3431 89
imp 3432 89
all 3433
imp 3434 89
imp 3353 1430
= 1330 0
imp 3437 1430
imp 1372 3375
all 3439
all 3440
imp 3441 1392
imp 3442 89
imp 3443 89
imp 265 3444
imp 3445 89
imp 3446 89
all 3447
imp 3448 89
imp 3449 89
all 3450
imp 3451 89
= 64 1557
imp 3453 89
imp 3452 3454
imp 3455 89
imp 3456 89
all 3457
imp 3458 89
imp 3437 89
imp 3460 3421
imp 3415 3461
imp 3462 89
imp 3459 3463
imp 3464 89
imp 3465 89
imp 3438 3466
imp 3467 89
imp 3468 89
imp 3436 3469
imp 3470 89
imp 3471 89
all 3472
imp 3473 89
imp 3353 942
imp 3233 942
imp 1277 3375
all 3477
all 3478
imp 3479 1447
imp 3480 89
imp 3481 89
imp 265 3482
imp 3483 89
imp 3484 89
all 3485
imp 3486 89
imp 3487 89
all 3488
imp 3489 89
imp 3490 3250
imp 3491 89
imp 3492 89
all 3493
imp 3494 89
imp 3256 3421
imp 3415 3496
imp 3497 89
imp 3495 3498
imp 3499 89
imp 3500 89
imp 3476 3501
imp 3502 89
imp 3503 89
imp 3475 3504
imp 3505 89
imp 3506 89
all 3507
imp 3508 89
= 621 1
imp 2460 3510
imp 3509 3511
imp 3474 3512
imp 3435 3513
imp 3347 3514
all 3515
all 3516
imp 3233 3035
= 328 1330
imp 3519 89
all 3520
imp 3521 89
= 7 1557
imp 3523 89
all 3524
imp 3525 89
* 1330 827
+ 3527 1
= 3528 1557
imp 3529 89
imp 3526 3530
imp 3531 89
imp 3532 89
all 3533
imp 3534 89
imp 3522 3535
imp 3536 89
imp 3518 3537
imp 3538 89
+ 2496 1
= 3540 51
imp 3541 89
all 3542
imp 3543 89
imp 3544 1555
imp 3233 1555
v n19
* 5 3547
s 3548
+ 3549 1
= 3550 291
imp 3551 89
all 3552
imp 3553 89
+ 296 3548
= 142 3555
imp 3556 89
all 3557
imp 3558 89
imp 3559 89
imp 3554 3560
imp 3561 89
imp 284 3562
imp 2495 3563
all 3564
all 3565
imp 3566 2532
imp 3567 89
imp 3568 89
imp 265 3569
imp 3570 89
imp 3571 89
all 3572
imp 3573 89
imp 3574 89
all 3575
imp 3576 89
imp 3577 3250
imp 3578 89
imp 3579 89
all 3580
imp 3581 89
= 250 2496
imp 3583 89
all 3584
imp 3585 89
* 2496 1
= 3587 5
imp 3588 89
all 3589
imp 3590 89
imp 3591 89
imp 3256 3592
imp 3586 3593
imp 3594 89
imp 3582 3595
imp 3596 89
imp 3597 89
imp 3546 3598
imp 3599 89
imp 3600 89
imp 3545 3601
imp 3602 89
imp 3603 89
all 3604
imp 3605 89
imp 3544 1430
= 1557 0
imp 3608 1430
imp 1372 3563
all 3610
all 3611
imp 3612 1392
imp 3613 89
imp 3614 89
imp 265 3615
imp 3616 89
imp 3617 89
all 3618
imp 3619 89
imp 3620 89
all 3621
imp 3622 89
= 64 2150
imp 3624 89
imp 3623 3625
imp 3626 89
imp 3627 89
all 3628
imp 3629 89
imp 3608 89
imp 3631 3592
imp 3586 3632
imp 3633 89
imp 3630 3634
imp 3635 89
imp 3636 89
imp 3609 3637
imp 3638 89
imp 3639 89
imp 3607 3640
imp 3641 89
imp 3642 89
all 3643
imp 3644 89
imp 3544 942
imp 3437 942
imp 1277 3563
all 3648
all 3649
imp 3650 1447
imp 3651 89
imp 3652 89
imp 265 3653
imp 3654 89
imp 3655 89
all 3656
imp 3657 89
imp 3658 89
all 3659
imp 3660 89
imp 3661 3454
imp 3662 89
imp 3663 89
all 3664
imp 3665 89
imp 3460 3592
imp 3586 3667
imp 3668 89
imp 3666 3669
imp 3670 89
imp 3671 89
imp 3647 3672
imp 3673 89
imp 3674 89
imp 3646 3675
imp 3676 89
imp 3677 89
all 3678
imp 3679 89
imp 3680 2652
imp 3645 3681
imp 3606 3682
imp 3539 3683
all 3684
all 3685
all 3686
imp 3437 1555
= 328 1557
imp 3689 89
all 3690
imp 3691 89
= 7 2150
imp 3693 89
all 3694
imp 3695 89
* 1557 285
+ 3697 1
= 3698 2150
imp 3699 89
imp 3696 3700
imp 3701 89
imp 3702 89
all 3703
imp 3704 89
imp 3692 3705
imp 3706 89
imp 3688 3707
imp 3708 89
+ 2749 1
= 3710 51
imp 3711 89
all 3712
imp 3713 89
imp 3714 1555
v n20
* 5 3716
s 3717
+ 3718 1
= 3719 291
imp 3720 89
all 3721
imp 3722 89
+ 296 3717
= 142 3724
imp 3725 89
all 3726
imp 3727 89
imp 3728 89
imp 3723 3729
imp 3730 89
imp 284 3731
imp 2495 3732
all 3733
all 3734
imp 3735 2532
imp 3736 89
imp 3737 89
imp 265 3738
imp 3739 89
imp 3740 89
all 3741
imp 3742 89
imp 3743 89
all 3744
imp 3745 89
imp 3746 2347
imp 3747 89
imp 3748 89
all 3749
imp 3750 89
= 250 2749
imp 3752 89
all 3753
imp 3754 89
* 2749 1
= 3756 5
imp 3757 89
all 3758
imp 3759 89
imp 3760 89
imp 2142 3761
imp 3755 3762
imp 3763 89
imp 3751 3764
imp 3765 89
imp 3766 89
imp 2465 3767
imp 3768 89
imp 3769 89
imp 3715 3770
imp 3771 89
imp 3772 89
all 3773
imp 3774 89
imp 3714 1430
= 2150 0
imp 3777 1430
imp 1372 3732
all 3779
all 3780
imp 3781 1392
imp 3782 89
imp 3783 89
imp 265 3784
imp 3785 89
imp 3786 89
all 3787
imp 3788 89
imp 3789 89
all 3790
imp 3791 89
= 64 3348
imp 3793 89
imp 3792 3794
imp 3795 89
imp 3796 89
all 3797
imp 3798 89
imp 3777 89
imp 3800 3761
imp 3755 3801
imp 3802 89
imp 3799 3803
imp 3804 89
imp 3805 89
imp 3778 3806
imp 3807 89
imp 3808 89
imp 3776 3809
imp 3810 89
imp 3811 89
all 3812
imp 3813 89
imp 3714 942
imp 3608 942
imp 1277 3732
all 3817
all 3818
imp 3819 1447
imp 3820 89
imp 3821 89
imp 265 3822
imp 3823 89
imp 3824 89
all 3825
imp 3826 89
imp 3827 89
all 3828
imp 3829 89
imp 3830 3625
imp 3831 89
imp 3832 89
all 3833
imp 3834 89
imp 3631 3761
imp 3755 3836
imp 3837 89
imp 3835 3838
imp 3839 89
imp 3840 89
imp 3816 3841
imp 3842 89
imp 3843 89
imp 3815 3844
imp 3845 89
imp 3846 89
all 3847
imp 3848 89
imp 3849 2652
imp 3814 3850
imp 3775 3851
imp 3709 3852
all 3853
all 3854
all 3855
all 3856
= 1600 628
imp 3858 89
all 3859
imp 3860 89
= 59 1330
imp 3862 89
all 3863
imp 3864 89
= 1 827
imp 2111 3866
imp 3865 3867
all 3868
imp 3869 89
imp 2552 3870
imp 3871 89
= 59 1557
imp 3873 89
all 3874
imp 3875 89
= 1 1330
imp 2111 3877
imp 3876 3878
all 3879
imp 3880 89
imp 2788 3881
imp 3882 89
= 2474 3348
imp 3884 89
imp 2473 3885
imp 3886 89
imp 3887 89
all 3888
imp 3889 89
imp 2469 3890
imp 3891 89
imp 2465 3892
imp 3893 89
+ 2817 1
= 3895 51
imp 3896 89
all 3897
imp 3898 89
imp 3899 1555
v n21
* 5 3901
s 3902
+ 3903 1
= 3904 291
imp 3905 89
all 3906
imp 3907 89
+ 296 3902
= 142 3909
imp 3910 89
all 3911
imp 3912 89
imp 3913 89
imp 3908 3914
imp 3915 89
imp 284 3916
imp 2495 3917
all 3918
all 3919
imp 3920 2532
imp 3921 89
imp 3922 89
imp 265 3923
imp 3924 89
imp 3925 89
all 3926
imp 3927 89
imp 3928 89
all 3929
imp 3930 89
imp 3931 2347
imp 3932 89
imp 3933 89
all 3934
imp 3935 89
= 250 2817
imp 3937 89
all 3938
imp 3939 89
* 2817 1
= 3941 5
imp 3942 89
all 3943
imp 3944 89
imp 3945 89
imp 2142 3946
imp 3940 3947
imp 3948 89
imp 3936 3949
imp 3950 89
imp 3951 89
imp 2465 3952
imp 3953 89
imp 3954 89
imp 3900 3955
imp 3956 89
imp 3957 89
all 3958
imp 3959 89
imp 3899 1430
= 3348 0
imp 3962 1430
imp 1372 3917
all 3964
all 3965
imp 3966 1392
imp 3967 89
imp 3968 89
imp 265 3969
imp 3970 89
imp 3971 89
all 3972
imp 3973 89
imp 3974 89
all 3975
imp 3976 89
= 64 2496
imp 3978 89
imp 3977 3979
imp 3980 89
imp 3981 89
all 3982
imp 3983 89
imp 3962 89
imp 3985 3946
imp 3940 3986
imp 3987 89
imp 3984 3988
imp 3989 89
imp 3990 89
imp 3963 3991
imp 3992 89
imp 3993 89
imp 3961 3994
imp 3995 89
imp 3996 89
all 3997
imp 3998 89
imp 3899 942
imp 1277 3917
all 4001
all 4002
imp 4003 1447
imp 4004 89
imp 4005 89
imp 265 4006
imp 4007 89
imp 4008 89
all 4009
imp 4010 89
imp 4011 89
all 4012
imp 4013 89
imp 4014 2630
imp 4015 89
imp 4016 89
all 4017
imp 4018 89
imp 2636 3946
imp 3940 4020
imp 4021 89
imp 4019 4022
imp 4023 89
imp 4024 89
imp 2614 4025
imp 4026 89
imp 4027 89
imp 4000 4028
imp 4029 89
imp 4030 89
all 4031
imp 4032 89
imp 4033 2652
imp 3999 4034
imp 3960 4035
imp 3894 4036
all 4037
all 4038
all 4039
all 4040
all 4041
imp 2133 4042
imp 3883 4043
= 59 2150
imp 4045 89
all 4046
imp 4047 89
= 1 1557
imp 2111 4049
imp 4048 4050
all 4051
imp 4052 89
imp 2856 4053
imp 4054 89
+ 3155 1
= 4056 51
imp 4057 89
all 4058
imp 4059 89
imp 4060 1555
v n22
* 5 4062
s 4063
+ 4064 1
= 4065 291
imp 4066 89
all 4067
imp 4068 89
+ 296 4063
= 142 4070
imp 4071 89
all 4072
imp 4073 89
imp 4074 89
imp 4069 4075
imp 4076 89
imp 284 4077
imp 2495 4078
all 4079
all 4080
imp 4081 2532
imp 4082 89
imp 4083 89
imp 265 4084
imp 4085 89
imp 4086 89
all 4087
imp 4088 89
imp 4089 89
all 4090
imp 4091 89
imp 4092 2347
imp 4093 89
imp 4094 89
all 4095
imp 4096 89
= 250 3155
imp 4098 89
all 4099
imp 4100 89
* 3155 1
= 4102 5
imp 4103 89
all 4104
imp 4105 89
imp 4106 89
imp 2142 4107
imp 4101 4108
imp 4109 89
imp 4097 4110
imp 4111 89
imp 4112 89
imp 2465 4113
imp 4114 89
imp 4115 89
imp 4061 4116
imp 4117 89
imp 4118 89
all 4119
imp 4120 89
imp 4060 1430
imp 1372 4078
all 4123
all 4124
imp 4125 1392
imp 4126 89
imp 4127 89
imp 265 4128
imp 4129 89
imp 4130 89
all 4131
imp 4132 89
imp 4133 89
all 4134
imp 4135 89
imp 4136 2591
imp 4137 89
imp 4138 89
all 4139
imp 4140 89
imp 2597 4107
imp 4101 4142
imp 4143 89
imp 4141 4144
imp 4145 89
imp 4146 89
imp 2575 4147
imp 4148 89
imp 4149 89
imp 4122 4150
imp 4151 89
imp 4152 89
all 4153
imp 4154 89
imp 4060 942
imp 1277 4078
all 4157
all 4158
imp 4159 1447
imp 4160 89
imp 4161 89
imp 265 4162
imp 4163 89
imp 4164 89
all 4165
imp 4166 89
imp 4167 89
all 4168
imp 4169 89
imp 4170 2630
imp 4171 89
imp 4172 89
all 4173
imp 4174 89
imp 2636 4107
imp 4101 4176
imp 4177 89
imp 4175 4178
imp 4179 89
imp 4180 89
imp 2614 4181
imp 4182 89
imp 4183 89
imp 4156 4184
imp 4185 89
imp 4186 89
all 4187
imp 4188 89
imp 4189 2652
imp 4155 4190
imp 4121 4191
imp 2485 4192
all 4193
all 4194
all 4195
all 4196
all 4197
imp 397 4198
imp 4055 4199
all 4200
spec 2665 794 2880
spec 4201 621 4202
spec 4044 285 4203
mp 3872 4204 2880
* 5 3348
s 4206
+ 4207 1
= 4208 291
imp 4209 89
all 4210
imp 4211 89
+ 296 4206
= 142 4213
imp 4214 89
all 4215
imp 4216 89
imp 4217 89
imp 4212 4218
imp 4219 89
imp 284 4220
imp 3154 4221
all 4222
all 4223
+ 2516 1
= 4225 3177
imp 4226 89
all 4227
imp 4228 89
+ 3182 794
= 17 4230
imp 4231 89
all 4232
imp 4233 89
imp 4234 89
imp 4229 4235
imp 4236 89
imp 4237 89
imp 4224 4238
imp 4239 89
imp 4240 89
imp 265 4241
imp 4242 89
imp 4243 89
all 4244
imp 4245 89
imp 4246 89
all 4247
imp 4248 89
imp 3358 2512
all 4250
all 4251
imp 4252 3395
imp 4253 89
imp 4254 89
imp 265 4255
imp 4256 89
imp 4257 89
all 4258
imp 4259 89
imp 4260 89
all 4261
imp 4262 89
imp 4263 2133
spec 4264 285 2880
mp 4249 4265 2880
mp 3861 4205 4266
spec 3857 142 4267
spec 3687 127 4268
spec 3517 17 4269
spec 3325 1 4270
spec 3122 5 4271
mp 2485 4272 2880
mp 2956 4273 2880
mp 2922 4274 2880
mp 2808 4275 2880
= 42 127
imp 477 4277
imp 739 942
imp 4279 89
imp 4278 4280
imp 4281 89
+ 2987 1
= 4283 3381
imp 4284 89
all 4285
imp 4286 89
+ 3386 827
= 17 4288
imp 4289 89
all 4290
imp 4291 89
imp 4292 89
imp 4287 4293
imp 4294 89
imp 4295 89
imp 4252 4296
imp 4297 89
imp 4298 89
imp 265 4299
imp 4300 89
imp 4301 89
all 4302
imp 4303 89
imp 4304 89
all 4305
imp 4306 89
imp 2574 940
imp 2847 2591
imp 4309 89
imp 4310 89
all 4311
imp 4312 89
imp 4313 3096
imp 4314 89
imp 4315 89
imp 4308 4316
imp 4317 89
imp 4318 89
imp 2816 4319
imp 4320 89
imp 4321 89
all 4322
imp 4323 89
= 1 794
imp 4324 4325
imp 4307 4326
= 184 2496
imp 4328 89
all 4329
imp 4330 89
imp 4331 2765
all 4332
all 4333
s 2150
* 4335 5
s 4336
= 323 4337
imp 4338 89
all 4339
imp 4340 89
* 1 4337
+ 4342 142
= 17 4343
imp 4344 89
all 4345
imp 4346 89
imp 4347 89
imp 4341 4348
imp 4349 89
imp 4350 89
imp 4334 4351
imp 4352 89
imp 4353 89
imp 265 4354
imp 4355 89
imp 4356 89
all 4357
imp 4358 89
imp 4359 89
all 4360
imp 4361 89
imp 3149 940
imp 947 3171
all 4364
all 4365
imp 4366 982
imp 4367 89
imp 4368 89
imp 265 4369
imp 4370 89
imp 4371 89
all 4372
imp 4373 89
imp 4374 89
all 4375
imp 4376 89
imp 4377 995
imp 4378 89
imp 4379 89
all 4380
imp 4381 89
imp 1005 3217
imp 3211 4383
imp 4384 89
imp 4382 4385
imp 4386 89
imp 4387 89
imp 943 4388
imp 4389 89
imp 4390 89
imp 4363 4391
imp 4392 89
imp 4393 89
all 4394
imp 4395 89
imp 4396 3866
imp 4362 4397
all 4398
imp 2836 1195
imp 4400 89
imp 4401 89
imp 265 4402
imp 4403 89
imp 4404 89
all 4405
imp 4406 89
imp 4407 89
all 4408
imp 4409 89
imp 3353 940
imp 947 3375
all 4412
all 4413
imp 4414 982
imp 4415 89
imp 4416 89
imp 265 4417
imp 4418 89
imp 4419 89
all 4420
imp 4421 89
imp 4422 89
all 4423
imp 4424 89
imp 4425 995
imp 4426 89
imp 4427 89
all 4428
imp 4429 89
imp 1005 3421
imp 3415 4431
imp 4432 89
imp 4430 4433
imp 4434 89
imp 4435 89
imp 943 4436
imp 4437 89
imp 4438 89
imp 4411 4439
imp 4440 89
imp 4441 89
all 4442
imp 4443 89
imp 4444 1668
imp 4410 4445
all 4446
all 4447
imp 2788 4448
spec 2740 794 2880
spec 4449 628 4450
mp 2552 2880 2880
intro 4452
intro 4453
mp 3871 2880 4454
intro 4455
dne 4456
mp 2552 4451 4457
spec 4399 285 4458
spec 4327 1 4459
mp 4249 4460 2880
mp 2808 4461 2880
refl 1
law 4463
subst 1047 1 628 4462 4464
subst 4282 628 1 4465 2880
mp 2888 4276 4466
mp 1656 2880 4467
intro 4468
gen 4469
mp 2810 2882 4470
intro 4471
dne 4472
intro 4473
intro 4474
intro 4475
intro 4476
intro 4477
gen 4478
gen 4479
gen 4480
gen 4481
gen 4482
intro 4483
intro 4484
gen 4485
gen 4486
gen 4487
intro 4488
imp 1430 940
= 64 142
imp 4491 89
imp 1632 4492
imp 4493 89
imp 4494 89
all 4495
imp 4496 89
imp 1467 1644
imp 1598 4498
imp 4499 89
imp 4497 4500
imp 4501 89
imp 4502 89
imp 4490 4503
imp 4504 89
imp 4505 89
imp 1617 4506
imp 4507 89
imp 4508 89
all 4509
imp 4510 89
imp 4511 1705
imp 939 942
imp 940 942
imp 1280 1447
imp 4515 89
imp 4516 89
imp 265 4517
imp 4518 89
imp 4519 89
all 4520
imp 4521 89
imp 4522 89
all 4523
imp 4524 89
= 52 17
imp 4526 89
imp 4525 4527
imp 4528 89
imp 4529 89
all 4530
imp 4531 89
= 1006 51
imp 4533 89
all 4534
imp 4535 89
imp 4536 89
imp 2322 4537
imp 1004 4538
imp 4539 89
imp 4532 4540
imp 4541 89
imp 4542 89
imp 4514 4543
imp 4544 89
imp 4545 89
imp 4513 4546
imp 4547 89
imp 1428 1430
imp 942 1430
imp 1403 995
imp 4551 89
imp 4552 89
all 4553
imp 4554 89
imp 4555 2723
imp 4556 89
imp 4557 89
imp 4550 4558
imp 4559 89
imp 4560 89
imp 4549 4561
imp 4562 89
= 1 142
imp 2397 4564
all 4565
imp 4563 4566
+ 794 1
= 4568 51
imp 4569 89
all 4570
imp 4571 89
imp 4572 940
imp 2141 940
imp 947 4221
all 4575
all 4576
imp 4577 982
imp 4578 89
imp 4579 89
imp 265 4580
imp 4581 89
imp 4582 89
all 4583
imp 4584 89
imp 4585 89
all 4586
imp 4587 89
imp 4588 2347
imp 4589 89
imp 4590 89
all 4591
imp 4592 89
= 250 794
imp 4594 89
all 4595
imp 4596 89
* 794 1
= 4598 5
imp 4599 89
all 4600
imp 4601 89
imp 4602 89
imp 2142 4603
imp 4597 4604
imp 4605 89
imp 4593 4606
imp 4607 89
imp 4608 89
imp 4574 4609
imp 4610 89
imp 4611 89
imp 4573 4612
imp 4613 89
imp 4614 89
all 4615
imp 4616 89
imp 4617 1668
all 4618
imp 4508 4619
all 4620
imp 2381 995
imp 4622 89
imp 4623 89
all 4624
imp 4625 89
imp 1005 2230
imp 2129 4627
imp 4628 89
imp 4626 4629
imp 4630 89
imp 4631 89
imp 943 4632
imp 4633 89
imp 4634 89
imp 2367 4635
imp 4636 89
imp 2490 940
imp 947 2512
all 4639
all 4640
imp 4641 982
imp 4642 89
imp 4643 89
imp 265 4644
imp 4645 89
imp 4646 89
all 4647
imp 4648 89
imp 4649 89
all 4650
imp 4651 89
imp 4652 1634
imp 4653 89
imp 4654 89
all 4655
imp 4656 89
imp 1599 2558
imp 2552 4658
imp 4659 89
imp 4657 4660
imp 4661 89
imp 4662 89
imp 1618 4663
imp 4664 89
imp 4665 89
imp 4638 4666
imp 4667 89
imp 4668 89
all 4669
imp 4670 89
imp 4671 1668
all 4672
imp 4637 4673
all 4674
all 4675
spec 1674 127 2880
spec 4676 5 4677
spec 4621 17 4678
spec 4567 51 4679
imp 206 1430
imp 1403 2684
imp 4682 89
imp 4683 89
all 4684
imp 4685 89
= 1363 51
imp 4687 89
all 4688
imp 4689 89
imp 4690 89
imp 207 4691
imp 1329 4692
imp 4693 89
imp 4686 4694
imp 4695 89
imp 4696 89
imp 4681 4697
imp 4698 89
imp 4699 89
imp 4549 4700
imp 4701 89
imp 4525 4702
imp 1329 4703
imp 787 1346
all 4705
all 4706
imp 4707 881
imp 4708 89
imp 4709 89
imp 265 4710
imp 4711 89
imp 4712 89
all 4713
imp 4714 89
imp 4715 89
all 4716
imp 4717 89
imp 1632 2684
imp 4719 89
imp 4720 89
all 4721
imp 4722 89
= 1600 51
imp 4724 89
all 4725
imp 4726 89
imp 4727 89
imp 207 4728
imp 1598 4729
imp 4730 89
imp 4723 4731
imp 4732 89
imp 4733 89
imp 2682 4734
imp 4735 89
imp 4736 89
imp 1617 4737
imp 4738 89
imp 4718 4739
imp 1598 4740
all 4741
spec 2709 127 2880
spec 4742 17 4743
spec 4704 5 4744
mp 1004 4745 2880
mp 1206 4746 2880
mp 4548 4680 4747
spec 4512 1 4748
mp 2734 4749 2880
intro 4750
intro 4751
gen 4752
gen 4753
intro 4754
gen 4755
gen 4756
mp 2741 4489 4757
intro 4758
= 250 51
imp 4760 89
all 4761
imp 4762 89
spec 196 51 2880
= 250 5
imp 4765 89
all 4766
imp 4767 89
imp 739 4768
imp 1004 4769
imp 123 4768
imp 2714 4771
all 4772
spec 140 249 2880
spec 4773 17 4774
spec 4770 51 4775
mp 1526 4776 2880
mp 1512 4777 2880
mp 4763 4764 4778
intro 4779
dne 4780
intro 4781
mp 1513 2880 4782
= 0 1
imp 4784 89
imp 361 4785
spec 204 0 2880
spec 4786 1 4787
imp 1170 361
imp 1226 361
all 4790
spec 2670 17 2880
= 328 249
imp 4793 89
all 4794
imp 4795 89
imp 4768 361
imp 4796 4797
imp 123 361
imp 332 4799
all 4800
spec 140 51 2880
spec 4801 249 4802
spec 4798 17 4803
spec 117 51 2880
mp 4796 4804 4805
mp 1526 4806 2880
mp 602 4792 4807
spec 4791 5 4808
spec 4789 1 4809
mp 892 4810 2880
mp 361 4788 4811
subst 1047 1 0 2880 4464
mp 4784 4812 4813
intro 4814
mp 206 4815 2880
intro 4816
dne 4817
intro 4818
mp 2682 2880 4819
imp 53 89
imp 892 4821
imp 4822 89
spec 2687 1 2880
mp 892 2880 2880
spec 53 1 2880
mp 53 4825 4826
intro 4827
mp 4823 4824 4828
intro 4829
mp 2689 2880 4830
= 17 51
= 51 17
= 51 1
imp 4834 89
imp 4768 4835
spec 204 51 2880
spec 4836 17 4837
mp 1526 4838 2880
refl 17
law 4840
subst 1705 17 51 2880 4841
mp 4833 4839 4842
intro 4843
spec 2680 17 2880
mp 2693 4845 2880
mp 4832 4844 4846
intro 4847
intro 4848
intro 4849
mp 2696 4831 4850
intro 4851
mp 2699 4820 4852
intro 4853
mp 2702 4783 4854
intro 4855
intro 4856
intro 4857
gen 4858
gen 4859
gen 4860
mp 2710 4759 4861
intro 4862
spec 2678 1 2880
spec 2677 51 4864
mp 2070 4865 2880
spec 97 1 2880
mp 97 4866 4867
intro 4868
gen 4869
mp 2681 4863 4870
intro 4871
imp 393 1931
imp 136 4873
spec 229 5 2880
spec 4874 1 4875
imp 207 136
imp 1064 4877
spec 2674 5 2880
spec 4878 1 4879
mp 1060 4880 2880
mp 207 4881 2880
mp 123 4876 4882
spec 2674 1 2880
spec 2673 5 4884
mp 397 4885 2880
mp 2322 4886 2880
mp 219 4883 4887
mp 119 2880 4888
intro 4889
refl 5
law 4891
subst 1668 5 0 2880 4892
subst 119 0 5 4893 2880
intro 4894
= 48 17
imp 4896 89
all 4897
imp 4898 89
spec 2415 5 2880
subst 525 1 0 2880 2880
mp 4899 4900 4901
mp 940 4895 4902
subst 1047 1 5 4903 4464
mp 119 2880 4904
intro 4905
mp 207 4890 4906
intro 4907
dne 4908
mp 119 2880 4909
intro 4910
subst 1931 0 1 4813 2880
intro 4912
spec 2415 1 2880
subst 397 5 0 2880 2880
mp 2414 4914 4915
mp 206 4913 4916
mp 119 2880 4917
intro 4918
mp 2322 4911 4919
intro 4920
dne 4921
intro 4922
intro 4923
gen 4924
gen 4925
mp 2679 4872 4926
intro 4927
= 2418 17
imp 4929 89
all 4930
imp 4931 89
= 128 163
imp 4933 89
all 4934
imp 4935 89
= 143 161
imp 4937 89
all 4938
imp 4939 89
= 162 5
imp 4941 89
all 4942
imp 4943 89
imp 4944 739
imp 4940 4945
= 1424 5
imp 4947 89
all 4948
imp 4949 89
imp 123 4950
imp 3314 4951
all 4952
spec 140 17 2880
spec 4953 70 4954
spec 4946 5 4955
= 143 1822
imp 4957 89
all 4958
imp 4959 89
imp 361 4960
spec 388 17 2880
spec 4961 1 4962
imp 4785 361
imp 112 4964
spec 225 0 2880
spec 4965 1 4966
spec 112 1 2880
mp 112 4967 4968
refl 0
law 4970
subst 206 0 1 2880 4971
mp 206 2880 4972
intro 4973
mp 4785 4969 4974
mp 361 4963 4975
mp 4936 4956 4976
= 163 1
imp 4978 4944
spec 125 70 2880
spec 4979 5 4980
mp 1057 4981 2880
mp 4932 4977 4982
intro 4983
* 17 0
mul0 17
law 4986
= 163 370
refl 70
law 4989
subst 4988 1 0 2880 4990
subst 4978 4985 0 4987 4991
= 1 163
subst 4993 70 5 2880 4990
subst 1931 70 0 4992 4994
mp 940 2880 4995
intro 4996
mp 207 4984 4997
mp 132 2880 4998
intro 4999
gen 5000
mp 1059 2880 5001
intro 5002
dne 5003
intro 5004
intro 5005
gen 5006
gen 5007
mp 2675 4928 5008
intro 5009
imp 1140 361
all 5011
imp 2668 5012
all 5013
imp 1112 361
all 5015
ind 2668
imp 269 877
all 5018
all 5019
imp 5020 1101
imp 5021 89
imp 5022 89
imp 265 5023
imp 5024 89
imp 5025 89
all 5026
imp 5027 89
imp 5028 89
all 5029
imp 5030 89
imp 5031 1113
spec 1115 5 2880
spec 5032 1 5033
mp 1112 5034 2880
subst 1047 1 51 5035 4464
spec 107 51 2880
subst 361 51 1 5036 5037
intro 5038
gen 5039
mp 5016 5017 5040
= 184 1376
imp 5042 89
all 5043
imp 5044 89
imp 5045 1156
all 5046
all 5047
s 667
* 5049 5
s 5050
= 769 5051
imp 5052 89
all 5053
imp 5054 89
* 1 5051
+ 5056 127
= 17 5057
imp 5058 89
all 5059
imp 5060 89
imp 5061 89
imp 5055 5062
imp 5063 89
imp 5064 89
imp 5048 5065
imp 5066 89
imp 5067 89
imp 265 5068
imp 5069 89
imp 5070 89
all 5071
imp 5072 89
imp 5073 89
all 5074
imp 5075 89
* 1 142
= 5 5077
imp 5078 89
imp 4525 5079
imp 5080 89
imp 5081 89
all 5082
imp 5083 89
imp 5076 5084
imp 897 963
all 5086
all 5087
imp 5088 1129
imp 5089 89
imp 5090 89
imp 265 5091
imp 5092 89
imp 5093 89
all 5094
imp 5095 89
imp 5096 89
all 5097
imp 5098 89
* 1 285
= 5 5100
imp 5101 89
imp 1360 5102
imp 5103 89
imp 5104 89
all 5105
imp 5106 89
imp 5099 5107
all 5108
spec 1181 17 2880
spec 5109 5 5110
spec 5085 1 5111
mp 1140 5112 2880
mp 1172 2880 2880
intro 5114
intro 5115
mp 1174 2880 5116
intro 5117
dne 5118
subst 1668 5 1171 5119 4892
spec 368 1 2880
spec 367 127 5121
imp 4525 361
spec 5123 1 2880
mp 1170 2880 2880
intro 5125
intro 5126
mp 1174 2880 5127
intro 5128
dne 5129
mp 1170 5124 5130
mp 361 5122 5131
mp 473 5132 2880
subst 361 1171 5 5120 5133
mp 332 2880 5134
intro 5135
gen 5136
mp 1177 5113 5137
intro 5138
dne 5139
intro 5140
gen 5141
intro 5142
gen 5143
mp 5014 5041 5144
intro 5145
gen 5146
mp 2671 5010 5147
intro 5148
= 142 5
+ 127 285
= 128 5151
imp 5152 89
all 5153
imp 5154 89
+ 17 142
= 18 5156
imp 5155 5157
+ 5151 1
= 5159 127
imp 5160 89
all 5161
imp 5162 89
imp 5163 940
imp 5164 89
imp 5158 5165
imp 5166 89
+ 142 621
= 143 5168
imp 5169 89
all 5170
imp 5171 89
imp 5172 5152
+ 5168 1
= 5174 142
imp 5175 89
all 5176
imp 5177 89
imp 5178 206
imp 5179 89
imp 5173 5180
imp 5181 89
= 1 285
imp 5182 5183
+ 285 17
= 1424 5185
imp 5186 89
all 5187
imp 5188 89
+ 142 5
= 143 5190
imp 5189 5191
+ 5185 1
= 5193 285
imp 5194 89
all 5195
imp 5196 89
imp 5197 206
imp 5198 89
imp 5192 5199
imp 5200 89
imp 5201 1047
all 5202
spec 1050 17 2880
spec 5203 142 5204
spec 5184 5 5205
= 1031 1
imp 739 5207
imp 477 942
imp 5209 89
imp 5208 5210
imp 5211 89
imp 2746 2141
imp 2983 2765
all 5214
all 5215
imp 5216 3003
imp 5217 89
imp 5218 89
imp 265 5219
imp 5220 89
imp 5221 89
all 5222
imp 5223 89
imp 5224 89
all 5225
imp 5226 89
imp 5227 2630
imp 5228 89
imp 5229 89
all 5230
imp 5231 89
imp 5232 2797
imp 5233 89
imp 5234 89
imp 2957 5235
imp 5236 89
imp 5237 89
imp 5213 5238
imp 5239 89
imp 5240 89
all 5241
imp 5242 89
= 2966 0
imp 5244 1555
= 64 3132
imp 5246 89
imp 2937 5247
imp 5248 89
imp 5249 89
all 5250
imp 5251 89
imp 5244 89
imp 5253 2794
imp 2788 5254
imp 5255 89
imp 5252 5256
imp 5257 89
imp 5258 89
imp 5245 5259
imp 5260 89
imp 5261 89
imp 2923 5262
imp 5263 89
imp 5264 89
all 5265
imp 5266 89
= 3132 0
imp 5268 2141
= 64 3335
imp 5270 89
imp 3014 5271
imp 5272 89
imp 5273 89
all 5274
imp 5275 89
imp 5268 89
imp 5277 2862
imp 2856 5278
imp 5279 89
imp 5276 5280
imp 5281 89
imp 5282 89
imp 5269 5283
imp 5284 89
imp 5285 89
imp 2979 5286
imp 5287 89
imp 5288 89
all 5289
imp 5290 89
= 142 128
imp 4324 5292
imp 3072 5293
imp 5291 5294
= 3335 0
imp 5296 2613
= 64 3527
imp 5298 89
imp 3202 5299
imp 5300 89
imp 5301 89
all 5302
imp 5303 89
imp 5296 89
imp 5305 3217
imp 3211 5306
imp 5307 89
imp 5304 5308
imp 5309 89
imp 5310 89
imp 5297 5311
imp 5312 89
imp 5313 89
imp 3150 5314
imp 5315 89
imp 5316 89
all 5317
imp 5318 89
imp 3286 3250
imp 5320 89
imp 5321 89
all 5322
imp 5323 89
imp 5324 3259
imp 5325 89
imp 5326 89
imp 3476 5327
imp 5328 89
imp 5329 89
imp 3271 5330
imp 5331 89
imp 5332 89
all 5333
imp 5334 89
imp 3035 940
imp 4377 3052
imp 5337 89
imp 5338 89
all 5339
imp 5340 89
imp 5341 3294
imp 5342 89
imp 5343 89
imp 5336 5344
imp 5345 89
imp 5346 89
imp 4363 5347
imp 5348 89
imp 5349 89
all 5350
imp 5351 89
= 285 8
imp 5352 5353
imp 5335 5354
imp 5319 5355
all 5356
= 3527 0
imp 5358 1430
* 1557 1330
= 64 5360
imp 5361 89
imp 3452 5362
imp 5363 89
imp 5364 89
all 5365
imp 5366 89
imp 5358 89
imp 5368 3421
imp 3415 5369
imp 5370 89
imp 5367 5371
imp 5372 89
imp 5373 89
imp 5359 5374
imp 5375 89
imp 5376 89
imp 3436 5377
imp 5378 89
imp 5379 89
all 5380
imp 5381 89
imp 3490 3454
imp 5383 89
imp 5384 89
all 5385
imp 5386 89
imp 5387 3463
imp 5388 89
imp 5389 89
imp 3647 5390
imp 5391 89
imp 5392 89
imp 3475 5393
imp 5394 89
imp 5395 89
all 5396
imp 5397 89
imp 3233 940
imp 4425 3250
imp 5400 89
imp 5401 89
all 5402
imp 5403 89
imp 5404 3498
imp 5405 89
imp 5406 89
imp 5399 5407
imp 5408 89
imp 5409 89
imp 4411 5410
imp 5411 89
imp 5412 89
all 5413
imp 5414 89
imp 5415 2398
imp 5398 5416
imp 5382 5417
all 5418
all 5419
* 1557 142
= 5421 0
imp 5422 1430
* 2150 285
= 64 5424
imp 5425 89
imp 3623 5426
imp 5427 89
imp 5428 89
all 5429
imp 5430 89
imp 5422 89
imp 5432 3592
imp 3586 5433
imp 5434 89
imp 5431 5435
imp 5436 89
imp 5437 89
imp 5423 5438
imp 5439 89
imp 5440 89
imp 3607 5441
imp 5442 89
imp 5443 89
all 5444
imp 5445 89
imp 3661 3625
imp 5447 89
imp 5448 89
all 5449
imp 5450 89
imp 5451 3634
imp 5452 89
imp 5453 89
imp 3816 5454
imp 5455 89
imp 5456 89
imp 3646 5457
imp 5458 89
imp 5459 89
all 5460
imp 5461 89
imp 3544 940
imp 947 3563
all 5464
all 5465
imp 5466 982
imp 5467 89
imp 5468 89
imp 265 5469
imp 5470 89
imp 5471 89
all 5472
imp 5473 89
imp 5474 89
all 5475
imp 5476 89
imp 5477 1634
imp 5478 89
imp 5479 89
all 5480
imp 5481 89
imp 1599 3592
imp 3586 5483
imp 5484 89
imp 5482 5485
imp 5486 89
imp 5487 89
imp 1618 5488
imp 5489 89
imp 5490 89
imp 5463 5491
imp 5492 89
imp 5493 89
all 5494
imp 5495 89
imp 5496 2398
imp 5462 5497
imp 5446 5498
all 5499
all 5500
all 5501
imp 207 5502
imp 2597 5503
imp 3883 5504
imp 3792 2325
imp 5506 89
imp 5507 89
all 5508
imp 5509 89
imp 2293 3761
imp 3755 5511
imp 5512 89
imp 5510 5513
imp 5514 89
imp 5515 89
imp 2323 5516
imp 5517 89
imp 5518 89
imp 3776 5519
imp 5520 89
imp 5521 89
all 5522
imp 5523 89
imp 3830 2347
imp 5525 89
imp 5526 89
all 5527
imp 5528 89
imp 5529 3764
imp 5530 89
imp 5531 89
imp 2345 5532
imp 5533 89
imp 5534 89
imp 3815 5535
imp 5536 89
imp 5537 89
all 5538
imp 5539 89
imp 3714 940
imp 947 3732
all 5542
all 5543
imp 5544 982
imp 5545 89
imp 5546 89
imp 265 5547
imp 5548 89
imp 5549 89
all 5550
imp 5551 89
imp 5552 89
all 5553
imp 5554 89
imp 5555 1634
imp 5556 89
imp 5557 89
all 5558
imp 5559 89
imp 1599 3761
imp 3755 5561
imp 5562 89
imp 5560 5563
imp 5564 89
imp 5565 89
imp 1618 5566
imp 5567 89
imp 5568 89
imp 5541 5569
imp 5570 89
imp 5571 89
all 5572
imp 5573 89
imp 5574 2398
imp 5540 5575
imp 5524 5576
all 5577
all 5578
all 5579
imp 207 5580
imp 2322 5581
imp 4055 5582
all 5583
spec 2409 794 2880
spec 5584 621 5585
spec 5505 285 5586
mp 3872 5587 2880
= 48 794
imp 5589 89
all 5590
imp 5591 89
spec 2415 628 2880
= 59 827
imp 5594 89
all 5595
imp 5596 89
subst 5597 621 0 2880 2880
mp 5592 5593 5598
mp 2574 2880 5599
intro 5600
mp 2636 5588 5601
= 794 1
= 2966 1
* 621 0
mul0 621
law 5606
= 2966 2188
refl 2285
law 5609
subst 5608 285 0 2880 5610
subst 5604 5605 0 5607 5611
= 1 2966
imp 2613 206
* 628 5
+ 5615 1
= 5616 794
imp 5617 89
imp 2965 5618
imp 5619 89
imp 5620 89
all 5621
imp 5622 89
imp 2961 5623
imp 5624 89
imp 5614 5625
imp 5626 89
imp 2574 206
* 794 5
+ 5629 1
= 5630 827
imp 5631 89
imp 3131 5632
imp 5633 89
imp 5634 89
all 5635
imp 5636 89
imp 3127 5637
imp 5638 89
imp 5628 5639
imp 5640 89
imp 5641 3510
imp 3144 5642
* 827 17
+ 5644 1
= 5645 1330
imp 5646 89
imp 3334 5647
imp 5648 89
imp 5649 89
all 5650
imp 5651 89
imp 3330 5652
imp 5653 89
imp 5336 5654
imp 5655 89
imp 3035 206
* 827 5
+ 5658 1
= 5659 1330
imp 5660 89
imp 3334 5661
imp 5662 89
imp 5663 89
all 5664
imp 5665 89
imp 3330 5666
imp 5667 89
imp 5657 5668
imp 5669 89
imp 5670 119
imp 5656 5671
all 5672
= 1885 1557
imp 5674 89
imp 1884 5675
imp 5676 89
imp 5677 89
all 5678
imp 5679 89
imp 602 5680
imp 5681 89
imp 943 5682
imp 5683 89
= 2418 1557
imp 5685 89
imp 1884 5686
imp 5687 89
imp 5688 89
all 5689
imp 5690 89
imp 602 5691
imp 5692 89
imp 2417 5693
imp 5694 89
imp 5695 119
imp 5684 5696
all 5697
all 5698
spec 2434 628 2880
spec 5699 621 5700
spec 5673 285 5701
spec 5643 1 5702
mp 2978 5703 2880
+ 1600 0
= 5705 628
imp 5706 89
imp 2961 5707
imp 5708 89
* 794 17
+ 5710 1
= 5711 827
imp 5712 89
imp 3131 5713
imp 5714 89
imp 5715 89
all 5716
imp 5717 89
imp 3127 5718
imp 5719 89
imp 4308 5720
imp 5721 89
imp 5620 5722
imp 5634 5656
all 5724
= 1691 1330
imp 5726 89
imp 532 5727
imp 5728 89
imp 5729 5684
all 5730
all 5731
spec 1900 628 2880
spec 5732 621 5733
spec 5725 1 5734
spec 5723 0 5735
= 0 621
imp 5737 89
= 2 628
imp 5739 89
all 5740
imp 5741 89
spec 4965 621 4966
spec 112 621 2880
mp 5742 5743 5744
subst 206 0 621 2880 4971
mp 2613 5601 5746
intro 5747
mp 5738 5745 5748
mp 2961 2880 5749
+ 5615 0
= 5751 1
* 1 621
= 1 5615
* 1 628
= 2188 5755
spec 66 621 2880
spec 5756 1 5757
refl 1600
law 5759
subst 5754 1600 5753 5758 5760
+ 5753 0
add0 5753
law 5763
+ 1 0
= 5751 5765
refl 5705
law 5767
subst 5766 1600 5753 5758 5768
subst 5752 5762 5753 5764 5769
subst 5752 5753 1600 5761 5770
subst 5752 1600 628 2880 5771
mp 5706 5750 5772
intro 5773
mp 5709 5736 5774
mp 5627 5704 5775
subst 5608 285 1 5776 5610
subst 5604 1600 628 2880 5777
subst 5613 2285 628 5778 5610
subst 5603 2285 0 5612 5779
mp 2574 2880 5780
intro 5781
mp 2142 5602 5782
spec 5420 127 5783
spec 5357 17 5784
spec 5295 142 5785
imp 940 2141
= 64 17
imp 5788 89
imp 3014 5789
imp 5790 89
imp 5791 89
all 5792
imp 5793 89
imp 2322 2862
imp 2856 5795
imp 5796 89
imp 5794 5797
imp 5798 89
imp 5799 89
imp 5787 5800
imp 5801 89
imp 5802 89
imp 2979 5803
imp 5804 89
imp 5805 89
all 5806
imp 5807 89
subst 5808 628 2285 5779 2880
mp 5267 5786 5809
mp 2922 5810 2880
mp 5243 5811 2880
subst 5212 127 5156 5812 2880
mp 5167 5206 5813
subst 1668 5 142 5814 4892
mp 5150 2880 5815
intro 5816
gen 5817
mp 3860 2880 5818
intro 5819
dne 5820
mp 2651 2880 5821
intro 5822
= 128 142
imp 5824 89
all 5825
imp 5826 89
imp 5827 485
imp 147 206
imp 5829 89
imp 5828 5830
imp 5831 89
imp 5832 5829
imp 3318 3315
all 5834
spec 2463 17 2880
spec 5835 5 5836
spec 5833 1 5837
mp 2460 5838 2880
imp 1514 1430
imp 2589 1517
imp 5841 89
imp 5842 89
all 5843
imp 5844 89
imp 1527 2558
imp 2552 5846
imp 5847 89
imp 5845 5848
imp 5849 89
imp 5850 89
imp 5840 5851
imp 5852 89
imp 5853 89
imp 2573 5854
imp 5855 89
imp 5856 89
all 5857
imp 5858 89
imp 2779 1517
imp 5860 89
imp 5861 89
all 5862
imp 5863 89
imp 1527 2794
imp 2788 5865
imp 5866 89
imp 5864 5867
imp 5868 89
imp 5869 89
imp 1515 5870
imp 5871 89
imp 5872 89
imp 2747 5873
imp 5874 89
imp 5875 89
all 5876
imp 5877 89
imp 5878 206
spec 2440 628 2880
spec 5879 17 5880
imp 940 1555
imp 2937 5789
imp 5883 89
imp 5884 89
all 5885
imp 5886 89
imp 2322 2794
imp 2788 5888
imp 5889 89
imp 5887 5890
imp 5891 89
imp 5892 89
imp 5882 5893
imp 5894 89
imp 5895 89
imp 2923 5896
imp 5897 89
imp 5898 89
all 5899
imp 5900 89
subst 5901 621 0 2880 2880
mp 5859 5881 5902
subst 1705 17 0 5903 4841
spec 112 5 2880
subst 393 0 17 5904 5905
mp 132 5839 5906
subst 1047 1 0 5907 4464
imp 1514 1555
imp 2543 1517
imp 5910 89
imp 5911 89
all 5912
imp 5913 89
imp 5914 5848
imp 5915 89
imp 5916 89
imp 5909 5917
imp 5918 89
imp 5919 89
imp 2491 5920
imp 5921 89
imp 5922 89
all 5923
imp 5924 89
spec 5879 127 5880
imp 5227 5789
imp 5927 89
imp 5928 89
all 5929
imp 5930 89
imp 5931 5890
imp 5932 89
imp 5933 89
imp 5787 5934
imp 5935 89
imp 5936 89
imp 5213 5937
imp 5938 89
imp 5939 89
all 5940
imp 5941 89
= 2474 0
imp 5943 89
imp 2473 5944
imp 5945 89
imp 5946 89
all 5947
imp 5948 89
imp 2469 5949
imp 5950 89
imp 2465 5951
imp 5952 89
= 5616 0
imp 5954 89
imp 2965 5955
imp 5956 89
imp 5957 89
all 5958
imp 5959 89
imp 2961 5960
imp 5961 89
imp 5614 5962
imp 5963 89
imp 5964 206
spec 2454 285 2880
spec 5965 142 5966
= 2967 5
imp 5968 89
imp 2965 5969
imp 5970 89
imp 5971 89
all 5972
imp 5973 89
imp 2961 5974
imp 5975 89
imp 2957 5976
imp 5977 89
subst 5978 621 0 2880 2880
mp 5953 5967 5979
subst 5942 142 0 5980 2880
mp 5925 5926 5981
subst 3117 0 1 5908 5982
mp 2651 2880 5983
intro 5984
mp 2636 5823 5985
intro 5986
dne 5987
intro 5988
intro 5989
intro 5990
intro 5991
intro 5992
gen 5993
gen 5994
gen 5995
gen 5996
gen 5997
intro 5998
intro 5999
gen 6000
gen 6001
gen 6002
mp 2666 5149 6003
intro 6004
mp 2457 2880 2880
intro 6006
intro 6007
mp 2459 2880 6008
intro 6009
dne 6010
mp 132 6011 2880
intro 6012
intro 6013
gen 6014
gen 6015
gen 6016
mp 2464 6005 6017
intro 6018
imp 940 1514
+ 4985 1
= 6021 0
imp 6022 89
imp 532 6023
imp 6024 89
imp 6025 89
all 6026
imp 6027 89
imp 332 6028
imp 6029 89
imp 6020 6030
imp 6031 89
= 1885 0
imp 6033 89
imp 1884 6034
imp 6035 89
imp 6036 89
all 6037
imp 6038 89
imp 602 6039
imp 6040 89
imp 943 6041
imp 6042 89
= 2418 0
imp 6044 89
imp 1884 6045
imp 6046 89
imp 6047 89
all 6048
imp 6049 89
imp 602 6050
imp 6051 89
imp 2417 6052
imp 6053 89
imp 6054 119
imp 6043 6055
= 162 0
imp 6057 89
imp 1925 6058
imp 6059 89
imp 6060 89
all 6061
imp 6062 89
imp 473 6063
imp 6064 89
imp 4490 6065
imp 6066 89
imp 1430 206
= 1926 0
imp 6069 89
imp 1925 6070
imp 6071 89
imp 6072 89
all 6073
imp 6074 89
imp 473 6075
imp 6076 89
imp 6068 6077
imp 6078 89
imp 6079 119
imp 6067 6080
all 6081
all 6056
all 6083
spec 2434 0 2880
spec 6084 5 6085
spec 6082 1 6086
spec 6056 0 6087
mp 2452 6088 2880
intro 4971
mp 6020 2880 6090
* 5 0
+ 6092 0
= 6093 0
imp 6094 89
imp 332 6095
imp 6096 89
spec 6026 0 2880
mp 332 2880 2880
+ 4985 0
= 6100 1
+ 0 0
add0 0
law 6103
= 6100 5765
mul0 5
law 6106
refl 6093
law 6108
subst 6105 6092 0 6107 6109
subst 6101 6102 0 6104 6110
mp 6094 6099 6111
intro 6112
mp 6097 6098 6113
intro 6114
intro 6115
mp 6029 6091 6116
intro 6117
mp 6032 6089 6118
intro 6119
gen 6120
gen 6121
mp 2455 6019 6122
intro 6123
imp 1514 942
imp 4525 1517
imp 6126 89
imp 6127 89
all 6128
imp 6129 89
imp 1527 1011
imp 1004 6131
imp 6132 89
imp 6130 6133
imp 6134 89
imp 6135 89
imp 6125 6136
imp 6137 89
imp 6138 89
imp 4513 6139
imp 6140 89
imp 6141 942
imp 1360 1517
imp 6143 89
imp 6144 89
all 6145
imp 6146 89
imp 1527 1368
imp 1329 6148
imp 6149 89
imp 6147 6150
imp 6151 89
imp 6152 89
imp 1515 6153
imp 6154 89
imp 6155 89
imp 2715 6156
imp 6157 89
imp 6158 940
all 6159
spec 1542 17 2880
spec 6160 5 6161
spec 6142 1 6162
mp 1539 6163 2880
mp 940 2880 6164
intro 6165
gen 6166
mp 2437 2880 6167
intro 6168
dne 6169
intro 6170
gen 6171
gen 6172
mp 2441 6124 6173
intro 6174
mp 1893 2880 2880
intro 6176
intro 6177
mp 1895 2880 6178
intro 6179
dne 6180
= 0 17
imp 6182 89
= 2 127
imp 6184 89
all 6185
imp 6186 89
spec 4965 17 4966
spec 112 17 2880
mp 6187 6188 6189
subst 206 0 17 2880 4971
mp 942 2880 6191
intro 6192
mp 6183 6190 6193
mp 602 6181 6194
= 162 285
imp 6196 89
imp 1925 6197
imp 6198 89
imp 6199 89
all 6200
imp 6201 89
imp 473 6202
imp 6203 89
imp 4490 6204
mp 6203 2880 2880
intro 6206
intro 6207
mp 6205 2880 6208
intro 6209
dne 6210
= 0 127
imp 6212 89
= 2 142
imp 6214 89
all 6215
imp 6216 89
spec 4965 127 4966
spec 112 127 2880
mp 6217 6218 6219
subst 206 0 127 2880 4971
mp 1430 2880 6221
intro 6222
mp 6213 6220 6223
mp 473 6211 6224
= 127 17
imp 6226 202
+ 1916 5
= 6228 285
imp 6229 89
imp 620 6230
imp 6231 89
= 769 621
imp 6233 89
all 6234
imp 6235 89
+ 2244 17
= 6237 621
imp 6238 89
imp 6236 6239
imp 6240 89
= 7 621
imp 6242 89
all 6243
imp 6244 89
+ 1235 1
= 6246 621
imp 6247 89
imp 6245 6248
imp 6249 89
= 142 127
imp 6251 1932
imp 6252 89
imp 6250 6253
imp 6241 6254
= 323 628
imp 6256 89
all 6257
imp 6258 89
+ 2285 127
= 6260 628
imp 6261 89
imp 6259 6262
imp 6263 89
* 621 5
+ 6265 1
= 6266 628
imp 6267 89
imp 2473 6268
imp 6269 89
= 285 5
imp 2651 89
imp 6271 6272
imp 6273 89
imp 6270 6274
imp 6264 6275
all 6276
= 769 794
imp 6278 89
all 6279
imp 6280 89
+ 2966 17
= 6282 794
imp 6283 89
imp 6281 6284
imp 6285 89
= 621 5
imp 6287 1932
imp 6288 89
imp 5620 6289
imp 6286 6290
all 6291
all 6292
= 769 827
imp 6294 89
all 6295
imp 6296 89
* 794 127
+ 6298 17
= 6299 827
imp 6300 89
imp 6297 6301
imp 6302 89
imp 5634 1934
imp 6303 6304
all 6305
all 6306
all 6307
= 1917 1330
imp 6309 89
imp 1915 6310
imp 6311 89
= 1926 1330
imp 6313 89
imp 1925 6314
imp 6315 89
imp 6316 1934
imp 6312 6317
all 6318
all 6319
all 6320
all 6321
spec 1941 285 2880
spec 6322 142 6323
spec 6308 127 6324
spec 6293 5 6325
spec 6277 17 6326
spec 6255 1 6327
mp 6232 6328 2880
mp 6199 6329 2880
mp 6226 2880 2880
intro 6331
intro 6332
mp 6227 6330 6333
intro 6334
dne 6335
intro 6336
mp 6196 2880 2880
intro 6338
intro 6339
mp 6198 2880 6340
intro 6341
dne 6342
mp 6196 6337 6343
intro 6344
mp 1925 2880 2880
intro 6346
intro 6347
mp 6198 2880 6348
intro 6349
dne 6350
mp 1925 6345 6351
intro 6352
mp 6199 6353 2880
mp 6226 2880 6354
intro 6355
gen 6356
mp 6201 6225 6357
intro 6358
dne 6359
intro 6360
mp 1886 2880 2880
intro 6362
intro 6363
mp 1888 2880 6364
intro 6365
dne 6366
mp 1886 6361 6367
intro 6368
mp 1884 2880 2880
intro 6370
intro 6371
mp 1888 2880 6372
intro 6373
dne 6374
mp 1884 6369 6375
intro 6376
mp 1889 6377 2880
mp 37 2880 6378
intro 6379
gen 6380
mp 1891 6195 6381
intro 6382
dne 6383
mp 119 2880 6384
intro 6385
mp 2417 2880 2880
intro 6387
intro 6388
mp 2428 2880 6389
intro 6390
dne 6391
mp 942 6392 2880
subst 1047 1 0 6393 4464
mp 943 2880 2880
intro 6395
intro 6396
mp 1895 2880 6397
intro 6398
dne 6399
mp 942 6400 2880
subst 1931 0 1 6394 6401
mp 119 2880 6402
intro 6403
mp 1005 6386 6404
intro 6405
dne 6406
intro 6407
intro 6408
gen 6409
gen 6410
gen 6411
gen 6412
mp 2435 6175 6413
intro 6414
spec 49 1 2880
* 0 5
= 1 6417
refl 48
law 6419
subst 6418 48 5 2880 6420
subst 1931 48 0 6416 6421
mp 940 2880 6422
intro 6423
gen 6424
mp 2413 2880 6425
intro 6426
dne 6427
intro 6428
gen 6429
mp 2416 6415 6430
intro 6431
= 127 18
imp 4572 942
imp 1277 4221
all 6435
all 6436
imp 6437 1447
imp 6438 89
imp 6439 89
imp 265 6440
imp 6441 89
imp 6442 89
all 6443
imp 6444 89
imp 6445 89
all 6446
imp 6447 89
imp 6448 2347
imp 6449 89
imp 6450 89
all 6451
imp 6452 89
imp 6453 4606
imp 6454 89
imp 6455 89
imp 2345 6456
imp 6457 89
imp 6458 89
imp 6434 6459
imp 6460 89
imp 6461 89
all 6462
= 142 1031
imp 2490 2141
imp 5244 2141
imp 2983 2512
all 6467
all 6468
imp 6469 3003
imp 6470 89
imp 6471 89
imp 265 6472
imp 6473 89
imp 6474 89
all 6475
imp 6476 89
imp 6477 89
all 6478
imp 6479 89
imp 6480 5247
imp 6481 89
imp 6482 89
all 6483
imp 6484 89
imp 5253 2558
imp 2552 6486
imp 6487 89
imp 6485 6488
imp 6489 89
imp 6490 89
imp 6466 6491
imp 6492 89
imp 6493 89
imp 6465 6494
imp 6495 89
imp 6496 89
all 6497
imp 6498 89
imp 5268 940
imp 2779 5271
imp 6501 89
imp 6502 89
all 6503
imp 6504 89
imp 5277 2794
imp 2788 6506
imp 6507 89
imp 6505 6508
imp 6509 89
imp 6510 89
imp 6500 6511
imp 6512 89
imp 6513 89
imp 2747 6514
imp 6515 89
imp 6516 89
all 6517
imp 6518 89
+ 142 127
= 1 6520
imp 6519 6521
imp 4572 2242
= 2285 0
imp 6524 2242
imp 2251 4221
all 6526
all 6527
imp 6528 2272
imp 6529 89
imp 6530 89
imp 265 6531
imp 6532 89
imp 6533 89
all 6534
imp 6535 89
imp 6536 89
all 6537
imp 6538 89
= 2284 2966
imp 6540 89
imp 6539 6541
imp 6542 89
imp 6543 89
all 6544
imp 6545 89
imp 6524 89
= 4598 69
imp 6548 89
all 6549
imp 6550 89
imp 6551 89
imp 6547 6552
imp 4597 6553
imp 6554 89
imp 6546 6555
imp 6556 89
imp 6557 89
imp 6525 6558
imp 6559 89
imp 6560 89
imp 6523 6561
imp 6562 89
= 6520 0
imp 2490 6564
imp 5244 6564
+ 1330 827
= 184 6567
imp 6568 89
all 6569
imp 6570 89
imp 6571 2512
all 6572
all 6573
+ 794 628
s 6575
* 6576 5
s 6577
= 769 6578
imp 6579 89
all 6580
imp 6581 89
* 1 6578
+ 6583 127
= 17 6584
imp 6585 89
all 6586
imp 6587 89
imp 6588 89
imp 6582 6589
imp 6590 89
imp 6591 89
imp 6574 6592
imp 6593 89
imp 6594 89
imp 265 6595
imp 6596 89
imp 6597 89
all 6598
imp 6599 89
imp 6600 89
all 6601
imp 6602 89
imp 6603 5247
imp 6604 89
imp 6605 89
all 6606
imp 6607 89
imp 6608 6488
imp 6609 89
imp 6610 89
imp 6566 6611
imp 6612 89
imp 6613 89
imp 6565 6614
imp 6615 89
imp 5296 940
imp 2847 5299
imp 6618 89
imp 6619 89
all 6620
imp 6621 89
imp 5305 2862
imp 2856 6623
imp 6624 89
imp 6622 6625
imp 6626 89
imp 6627 89
imp 6617 6628
imp 6629 89
imp 6630 89
imp 2816 6631
imp 6632 89
imp 6633 89
all 6634
imp 6635 89
+ 285 142
= 1 6637
imp 6636 6638
all 6639
imp 6616 6640
imp 5358 940
imp 4377 5362
imp 6643 89
imp 6644 89
all 6645
imp 6646 89
imp 5368 3217
imp 3211 6648
imp 6649 89
imp 6647 6650
imp 6651 89
imp 6652 89
imp 6642 6653
imp 6654 89
imp 6655 89
imp 4363 6656
imp 6657 89
imp 6658 89
all 6659
imp 6660 89
imp 6661 1668
all 6662
imp 6516 6663
all 6664
imp 4425 1634
imp 6666 89
imp 6667 89
all 6668
imp 6669 89
imp 1599 3421
imp 3415 6671
imp 6672 89
imp 6670 6673
imp 6674 89
imp 6675 89
imp 1618 6676
imp 6677 89
imp 6678 89
imp 4411 6679
imp 6680 89
imp 6681 89
all 6682
imp 6683 89
imp 6684 1668
all 6685
imp 2873 6686
all 6687
all 6688
spec 1674 628 2880
spec 6689 2285 6690
spec 6665 1031 6691
spec 6641 59 6692
imp 4572 1430
imp 2613 1430
imp 1372 4221
all 6696
all 6697
imp 6698 1392
imp 6699 89
imp 6700 89
imp 265 6701
imp 6702 89
imp 6703 89
all 6704
imp 6705 89
imp 6706 89
all 6707
imp 6708 89
= 1459 628
imp 6710 89
imp 6709 6711
imp 6712 89
imp 6713 89
all 6714
imp 6715 89
= 4598 17
imp 6717 89
all 6718
imp 6719 89
imp 6720 89
imp 2636 6721
imp 4597 6722
imp 6723 89
imp 6716 6724
imp 6725 89
imp 6726 89
imp 6695 6727
imp 6728 89
imp 6729 89
imp 6694 6730
imp 6731 89
imp 2111 4325
imp 5597 6733
all 6734
imp 6735 89
imp 4597 6736
imp 6737 89
imp 2574 1555
= 1171 794
imp 6740 89
imp 2543 6741
imp 6742 89
imp 6743 89
all 6744
imp 6745 89
= 2553 127
imp 6747 89
all 6748
imp 6749 89
imp 6750 89
imp 2597 6751
imp 2552 6752
imp 6753 89
imp 6746 6754
imp 6755 89
imp 6756 89
imp 6739 6757
imp 6758 89
imp 6759 89
imp 2491 6760
imp 6761 89
imp 2589 2630
imp 6763 89
imp 6764 89
all 6765
imp 6766 89
imp 6767 2639
imp 6768 89
imp 6769 89
imp 6695 6770
imp 6771 89
imp 6772 89
imp 2573 6773
imp 6774 89
* 1 163
= 6776 3132
imp 6777 89
imp 6603 6778
imp 6779 89
imp 6780 89
all 6781
imp 6782 89
= 2553 163
imp 6784 89
all 6785
imp 6786 89
imp 6787 89
imp 5253 6788
imp 2552 6789
imp 6790 89
imp 6783 6791
imp 6792 89
imp 6793 89
imp 6566 6794
imp 6795 89
imp 6796 89
imp 6565 6797
imp 6798 89
imp 6775 6799
imp 6762 6800
imp 2636 6801
imp 2597 6802
imp 3872 6803
imp 3035 2141
= 1459 827
imp 6806 89
imp 5227 6807
imp 6808 89
imp 6809 89
all 6810
imp 6811 89
= 2789 17
imp 6813 89
all 6814
imp 6815 89
imp 6816 89
imp 3058 6817
imp 2788 6818
imp 6819 89
imp 6812 6820
imp 6821 89
imp 6822 89
imp 6805 6823
imp 6824 89
imp 6825 89
imp 5213 6826
imp 6827 89
imp 2937 2591
imp 6829 89
imp 6830 89
all 6831
imp 6832 89
imp 6833 2911
imp 6834 89
imp 6835 89
imp 6739 6836
imp 6837 89
imp 6838 89
imp 2923 6839
imp 6840 89
= 6637 0
imp 2746 6842
imp 5268 6842
+ 1557 1330
= 184 6845
imp 6846 89
all 6847
imp 6848 89
imp 6849 2765
all 6850
all 6851
s 2247
* 6853 5
s 6854
= 769 6855
imp 6856 89
all 6857
imp 6858 89
* 1 6855
+ 6860 127
= 17 6861
imp 6862 89
all 6863
imp 6864 89
imp 6865 89
imp 6859 6866
imp 6867 89
imp 6868 89
imp 6852 6869
imp 6870 89
imp 6871 89
imp 265 6872
imp 6873 89
imp 6874 89
all 6875
imp 6876 89
imp 6877 89
all 6878
imp 6879 89
= 2284 3335
imp 6881 89
imp 6880 6882
imp 6883 89
imp 6884 89
all 6885
imp 6886 89
= 2789 69
imp 6888 89
all 6889
imp 6890 89
imp 6891 89
imp 5277 6892
imp 2788 6893
imp 6894 89
imp 6887 6895
imp 6896 89
imp 6897 89
imp 6844 6898
imp 6899 89
imp 6900 89
imp 6843 6901
imp 6902 89
imp 6841 6903
imp 6828 6904
imp 2597 6905
imp 3058 6906
imp 3883 6907
all 6908
imp 2815 2613
imp 3233 2613
imp 3154 2833
all 6912
all 6913
imp 6914 3191
imp 6915 89
imp 6916 89
imp 265 6917
imp 6918 89
imp 6919 89
all 6920
imp 6921 89
imp 6922 89
all 6923
imp 6924 89
= 1459 1330
imp 6926 89
imp 6925 6927
imp 6928 89
imp 6929 89
all 6930
imp 6931 89
= 2857 17
imp 6933 89
all 6934
imp 6935 89
imp 6936 89
imp 3256 6937
imp 2856 6938
imp 6939 89
imp 6932 6940
imp 6941 89
imp 6942 89
imp 6911 6943
imp 6944 89
imp 6945 89
imp 6910 6946
imp 6947 89
imp 3088 3052
imp 6949 89
imp 6950 89
all 6951
imp 6952 89
imp 6953 3061
imp 6954 89
imp 6955 89
imp 3272 6956
imp 6957 89
imp 6958 89
imp 3073 6959
imp 6960 89
+ 621 17
= 6962 0
imp 2815 6963
imp 5296 6963
+ 2150 794
= 184 6966
imp 6967 89
all 6968
imp 6969 89
imp 6970 2833
all 6971
all 6972
+ 1330 621
s 6974
* 6975 5
s 6976
= 769 6977
imp 6978 89
all 6979
imp 6980 89
* 1 6977
+ 6982 127
= 17 6983
imp 6984 89
all 6985
imp 6986 89
imp 6987 89
imp 6981 6988
imp 6989 89
imp 6990 89
imp 6973 6991
imp 6992 89
imp 6993 89
imp 265 6994
imp 6995 89
imp 6996 89
all 6997
imp 6998 89
imp 6999 89
all 7000
imp 7001 89
= 2284 3527
imp 7003 89
imp 7002 7004
imp 7005 89
imp 7006 89
all 7007
imp 7008 89
= 2857 69
imp 7010 89
all 7011
imp 7012 89
imp 7013 89
imp 5305 7014
imp 2856 7015
imp 7016 89
imp 7009 7017
imp 7018 89
imp 7019 89
imp 6965 7020
imp 7021 89
imp 7022 89
imp 6964 7023
imp 7024 89
imp 6961 7025
imp 6948 7026
imp 3058 7027
imp 3256 7028
imp 4055 7029
all 7030
all 7031
= 59 3348
imp 7033 89
all 7034
imp 7035 89
= 1 2150
imp 2111 7037
imp 7036 7038
all 7039
imp 7040 89
imp 3211 7041
imp 7042 89
imp 3149 1430
imp 1372 3171
all 7045
all 7046
imp 7047 1392
imp 7048 89
imp 7049 89
imp 265 7050
imp 7051 89
imp 7052 89
all 7053
imp 7054 89
imp 7055 89
all 7056
imp 7057 89
= 1459 1557
imp 7059 89
imp 7058 7060
imp 7061 89
imp 7062 89
all 7063
imp 7064 89
= 3212 17
imp 7066 89
all 7067
imp 7068 89
imp 7069 89
imp 3460 7070
imp 3211 7071
imp 7072 89
imp 7065 7073
imp 7074 89
imp 7075 89
imp 3438 7076
imp 7077 89
imp 7078 89
imp 7044 7079
imp 7080 89
imp 3149 2242
imp 5358 2242
imp 2251 3171
all 7084
all 7085
imp 7086 2272
imp 7087 89
imp 7088 89
imp 265 7089
imp 7090 89
imp 7091 89
all 7092
imp 7093 89
imp 7094 89
all 7095
imp 7096 89
= 2284 5360
imp 7098 89
imp 7097 7099
imp 7100 89
imp 7101 89
all 7102
imp 7103 89
= 3212 69
imp 7105 89
all 7106
imp 7107 89
imp 7108 89
imp 5368 7109
imp 3211 7110
imp 7111 89
imp 7104 7112
imp 7113 89
imp 7114 89
imp 7083 7115
imp 7116 89
imp 7117 89
imp 7082 7118
imp 7119 89
imp 5332 7120
imp 7081 7121
imp 3256 7122
imp 3460 7123
imp 7043 7124
all 7125
all 7126
all 7127
= 59 2496
imp 7129 89
all 7130
imp 7131 89
= 1 3348
imp 2111 7133
imp 7132 7134
all 7135
imp 7136 89
imp 3415 7137
imp 7138 89
= 1459 2150
imp 7140 89
imp 3452 7141
imp 7142 89
imp 7143 89
all 7144
imp 7145 89
= 3416 17
imp 7147 89
all 7148
imp 7149 89
imp 7150 89
imp 3631 7151
imp 3415 7152
imp 7153 89
imp 7146 7154
imp 7155 89
imp 7156 89
imp 3609 7157
imp 7158 89
imp 7159 89
imp 3436 7160
imp 7161 89
imp 3490 1634
imp 7163 89
imp 7164 89
all 7165
imp 7166 89
imp 7167 6673
imp 7168 89
imp 7169 89
imp 2206 7170
imp 7171 89
imp 7172 89
imp 3475 7173
imp 7174 89
imp 3353 2242
imp 5422 2242
imp 2251 3375
all 7178
all 7179
imp 7180 2272
imp 7181 89
imp 7182 89
imp 265 7183
imp 7184 89
imp 7185 89
all 7186
imp 7187 89
imp 7188 89
all 7189
imp 7190 89
= 2284 5424
imp 7192 89
imp 7191 7193
imp 7194 89
imp 7195 89
all 7196
imp 7197 89
= 3416 69
imp 7199 89
all 7200
imp 7201 89
imp 7202 89
imp 5432 7203
imp 3415 7204
imp 7205 89
imp 7198 7206
imp 7207 89
imp 7208 89
imp 7177 7209
imp 7210 89
imp 7211 89
imp 7176 7212
imp 7213 89
imp 7175 7214
imp 7162 7215
imp 1599 7216
imp 3631 7217
imp 7139 7218
all 7219
all 7220
all 7221
all 7222
= 59 2749
imp 7224 89
all 7225
imp 7226 89
= 1 2496
imp 2111 7228
imp 7227 7229
all 7230
imp 7231 89
imp 3586 7232
imp 7233 89
imp 3623 2182
imp 7235 89
imp 7236 89
all 7237
imp 7238 89
= 3587 17
imp 7240 89
all 7241
imp 7242 89
imp 7243 89
imp 2142 7244
imp 3586 7245
imp 7246 89
imp 7239 7247
imp 7248 89
imp 7249 89
imp 2149 7250
imp 7251 89
imp 7252 89
imp 3607 7253
imp 7254 89
imp 3661 1634
imp 7256 89
imp 7257 89
all 7258
imp 7259 89
imp 7260 5485
imp 7261 89
imp 7262 89
imp 2206 7263
imp 7264 89
imp 7265 89
imp 3646 7266
imp 7267 89
imp 3544 2242
imp 2251 3563
all 7270
all 7271
imp 7272 2272
imp 7273 89
imp 7274 89
imp 265 7275
imp 7276 89
imp 7277 89
all 7278
imp 7279 89
imp 7280 89
all 7281
imp 7282 89
imp 7283 2287
imp 7284 89
imp 7285 89
all 7286
imp 7287 89
= 3587 69
imp 7289 89
all 7290
imp 7291 89
imp 7292 89
imp 2293 7293
imp 3586 7294
imp 7295 89
imp 7288 7296
imp 7297 89
imp 7298 89
imp 2246 7299
imp 7300 89
imp 7301 89
imp 7269 7302
imp 7303 89
imp 7268 7304
imp 7255 7305
imp 1599 7306
imp 2142 7307
imp 7234 7308
all 7309
all 7310
all 7311
all 7312
all 7313
spec 2320 628 2880
spec 7314 621 7315
spec 7223 285 7316
spec 7128 127 7317
spec 7032 17 7318
spec 6909 5 7319
spec 6804 1 7320
mp 6738 7321 2880
mp 2636 7322 2880
mp 2142 7323 2880
mp 6732 7324 2880
mp 6461 7325 2880
mp 6563 6693 7326
spec 6522 142 7327
mp 6499 7328 2880
mp 6464 2880 7329
intro 7330
gen 7331
mp 6463 2880 7332
intro 7333
dne 7334
mp 6433 2880 7335
intro 7336
gen 7337
mp 2365 2880 7338
intro 7339
dne 7340
intro 7341
intro 7342
intro 7343
gen 7344
gen 7345
gen 7346
intro 7347
intro 7348
intro 7349
gen 7350
gen 7351
gen 7352
mp 2410 6432 7353
intro 7354
imp 4572 6564
imp 6524 6564
imp 6571 4221
all 7358
all 7359
imp 7360 6592
imp 7361 89
imp 7362 89
imp 265 7363
imp 7364 89
imp 7365 89
all 7366
imp 7367 89
imp 7368 89
all 7369
imp 7370 89
* 1 462
= 7372 2966
imp 7373 89
imp 7371 7374
imp 7375 89
imp 7376 89
all 7377
imp 7378 89
= 4598 462
imp 7380 89
all 7381
imp 7382 89
imp 7383 89
imp 6547 7384
imp 4597 7385
imp 7386 89
imp 7379 7387
imp 7388 89
imp 7389 89
imp 7357 7390
imp 7391 89
imp 7392 89
imp 7356 7393
imp 7394 89
imp 6709 2182
imp 7396 89
imp 7397 89
all 7398
imp 7399 89
imp 2142 6721
imp 4597 7401
imp 7402 89
imp 7400 7403
imp 7404 89
imp 7405 89
imp 2149 7406
imp 7407 89
imp 7408 89
imp 6694 7409
imp 7410 89
imp 2490 6842
imp 5244 6842
imp 6849 2512
all 7414
all 7415
imp 7416 6869
imp 7417 89
imp 7418 89
imp 265 7419
imp 7420 89
imp 7421 89
all 7422
imp 7423 89
imp 7424 89
all 7425
imp 7426 89
* 1 1916
= 7428 3132
imp 7429 89
imp 7427 7430
imp 7431 89
imp 7432 89
all 7433
imp 7434 89
= 2553 1916
imp 7436 89
all 7437
imp 7438 89
imp 7439 89
imp 5253 7440
imp 2552 7441
imp 7442 89
imp 7435 7443
imp 7444 89
imp 7445 89
imp 7413 7446
imp 7447 89
imp 7448 89
imp 7412 7449
imp 7450 89
= 2742 5
imp 7452 89
all 7453
imp 7454 89
imp 7455 4768
imp 2788 7456
spec 4773 794 4774
spec 7457 51 7458
mp 2552 7459 4457
mp 2490 7460 2880
mp 4763 4764 7461
intro 7462
dne 7463
intro 7464
mp 7412 2880 7465
= 0 2966
= 328 3132
imp 7468 89
all 7469
imp 7470 89
spec 4786 2966 4787
= 328 5658
imp 7473 89
all 7474
imp 7475 89
imp 361 7476
imp 3330 7477
spec 368 628 2880
spec 7478 621 7479
= 0 628
imp 7481 89
= 2 794
imp 7483 89
all 7484
imp 7485 89
spec 4965 628 4966
spec 112 628 2880
mp 7486 7487 7488
subst 206 0 628 2880 4971
mp 2574 2880 7490
intro 7491
mp 7482 7489 7492
mp 3127 7480 7493
mp 2613 2880 5746
intro 7495
mp 5738 5745 7496
mp 2961 7494 7497
mp 7471 7472 7498
= 1 3132
refl 2966
law 7501
subst 7500 2966 0 2880 7502
mp 7467 7499 7503
intro 7504
mp 5244 7505 2880
intro 7506
dne 7507
intro 7508
mp 7413 2880 7509
s 1916
+ 7511 1
= 7512 6578
imp 7513 89
all 7514
imp 7515 89
+ 6583 1916
= 17 7517
imp 7518 89
all 7519
imp 7520 89
imp 7521 89
imp 7516 7522
imp 7523 89
imp 7524 89
imp 7360 7525
imp 7526 89
imp 7527 89
imp 265 7528
imp 7529 89
imp 7530 89
all 7531
imp 7532 89
imp 7533 89
all 7534
imp 7535 89
* 59 462
= 7537 2966
imp 7538 89
imp 7536 7539
imp 7540 89
spec 7433 59 2880
= 1237 6855
imp 7543 89
all 7544
imp 7545 89
+ 6860 1235
= 17 7547
imp 7548 89
all 7549
imp 7550 89
imp 7551 89
imp 7546 7552
imp 7553 89
imp 7554 89
imp 7416 7555
imp 7556 89
imp 7557 89
imp 265 7558
imp 7559 89
imp 7560 89
all 7561
imp 7562 89
imp 7563 89
all 7564
imp 7565 89
imp 2543 7566
imp 787 2765
all 7568
all 7569
imp 7570 881
imp 7571 89
imp 7572 89
imp 265 7573
imp 7574 89
imp 7575 89
all 7576
imp 7577 89
imp 7578 89
all 7579
imp 7580 89
+ 2150 621
= 184 7582
imp 7583 89
all 7584
imp 7585 89
imp 7586 2765
all 7587
all 7588
* 621 127
s 7590
+ 7591 1
+ 1330 142
s 7593
* 7594 5
s 7595
= 7592 7596
imp 7597 89
all 7598
imp 7599 89
* 1 7596
+ 7601 7590
= 17 7602
imp 7603 89
all 7604
imp 7605 89
imp 7606 89
imp 7600 7607
imp 7608 89
imp 7609 89
imp 7589 7610
imp 7611 89
imp 7612 89
imp 265 7613
imp 7614 89
imp 7615 89
all 7616
imp 7617 89
imp 7618 89
all 7619
imp 7620 89
imp 7581 7621
all 7622
imp 2495 4221
all 7624
all 7625
= 323 2518
imp 7627 89
all 7628
imp 7629 89
+ 2523 142
= 17 7631
imp 7632 89
all 7633
imp 7634 89
imp 7635 89
imp 7630 7636
imp 7637 89
imp 7638 89
imp 7626 7639
imp 7640 89
imp 7641 89
imp 265 7642
imp 7643 89
imp 7644 89
all 7645
imp 7646 89
imp 7647 89
all 7648
imp 7649 89
imp 787 2833
all 7651
all 7652
imp 7653 881
imp 7654 89
imp 7655 89
imp 265 7656
imp 7657 89
imp 7658 89
all 7659
imp 7660 89
imp 7661 89
all 7662
imp 7663 89
+ 3348 621
= 184 7665
imp 7666 89
all 7667
imp 7668 89
imp 7669 2833
all 7670
all 7671
+ 1557 142
s 7673
* 7674 5
s 7675
= 1237 7676
imp 7677 89
all 7678
imp 7679 89
* 1 7676
+ 7681 1235
= 17 7682
imp 7683 89
all 7684
imp 7685 89
imp 7686 89
imp 7680 7687
imp 7688 89
imp 7689 89
imp 7672 7690
imp 7691 89
imp 7692 89
imp 265 7693
imp 7694 89
imp 7695 89
all 7696
imp 7697 89
imp 7698 89
all 7699
imp 7700 89
imp 7664 7701
all 7702
all 7703
imp 6480 7704
imp 787 3171
all 7706
all 7707
imp 7708 881
imp 7709 89
imp 7710 89
imp 265 7711
imp 7712 89
imp 7713 89
all 7714
imp 7715 89
imp 7716 89
all 7717
imp 7718 89
imp 1231 3171
all 7720
all 7721
imp 7722 1255
imp 7723 89
imp 7724 89
imp 265 7725
imp 7726 89
imp 7727 89
all 7728
imp 7729 89
imp 7730 89
all 7731
imp 7732 89
imp 7719 7733
all 7734
all 7735
imp 7581 7736
all 7737
spec 1272 794 2880
spec 7738 285 7739
spec 7705 5 7740
mp 7650 7741 2880
spec 7623 142 7742
spec 7567 1 7743
mp 6709 7744 2880
mp 7536 2880 7745
* 69 1916
= 7747 1
* 5 127
* 7749 1459
* 2039 7749
= 7751 1
* 628 1459
* 794 7749
= 7754 4598
refl 7753
law 7756
subst 7755 1459 621 2880 7757
* 1 7749
= 7751 7759
refl 7750
law 7761
subst 7760 7749 628 2880 7762
subst 7752 7753 2966 7758 7763
* 5 2044
* 1 7765
= 1 7751
* 1 2044
* 5 7768
* 127 142
* 5 7770
* 17 7771
= 7772 1
* 64 2044
* 5 17
* 7775 1
* 5 70
= 7776 7777
spec 86 1 2880
spec 85 5 7779
spec 7778 2044 7780
* 59 2044
* 69 7770
* 1 7770
= 7783 7784
= 70 1459
spec 66 5 2880
spec 7786 1 7787
refl 7782
law 7789
subst 7785 59 64 7788 7790
= 1 7783
* 163 1
* 127 59
= 7793 7794
all 7795
spec 86 5 2880
spec 7796 1 7797
spec 84 2044 7798
subst 7792 7782 7769 7799 7790
subst 7773 7782 7774 7791 7800
subst 7773 7774 7766 7781 7801
* 127 1459
* 5 7803
* 142 7749
* 17 7805
= 7806 70
= 7805 1
* 5 1916
= 7809 59
= 1006 5077
spec 66 127 2880
spec 7811 17 7812
refl 7372
law 7814
subst 7810 462 2044 7813 7815
* 1171 17
* 5 142
* 7818 1
* 5 1006
= 7819 7820
spec 85 127 7779
spec 7821 17 7822
* 370 17
* 1822 127
= 7825 1171
spec 7811 1 7812
refl 7824
law 7828
subst 7826 370 1171 7827 7829
= 1 7825
* 1822 1
* 142 59
= 7832 7833
* 1790 1
* 285 59
= 7835 7836
all 7837
spec 86 127 2880
spec 7838 1 7839
spec 7834 17 7840
subst 7831 7824 7803 7841 7829
subst 7808 7824 7817 7830 7842
subst 7808 7817 7372 7823 7843
subst 7808 7372 7768 7816 7844
refl 7804
law 7846
subst 7807 7803 7768 7845 7847
* 2039 1
* 17 1006
= 7849 7850
spec 7796 127 7797
spec 7851 1459 7852
subst 7752 7804 7769 7848 7853
subst 7752 7769 7766 7802 7854
subst 7767 7750 7766 7855 7762
* 64 462
* 7775 1916
= 7858 7776
refl 7857
law 7860
subst 7859 462 2044 7813 7861
= 7747 7428
refl 7537
law 7864
subst 7863 59 64 7788 7865
subst 7748 7857 7774 7862 7866
subst 7748 7774 7766 7781 7867
subst 7748 7766 7750 7856 7868
subst 7748 7750 2966 7764 7869
mp 7538 7746 7870
intro 7871
mp 7541 7542 7872
intro 7873
mp 7435 2880 7874
= 2553 142
imp 7876 89
all 7877
imp 7878 89
imp 7879 89
= 2789 285
imp 7881 89
all 7882
imp 7883 89
imp 7884 89
= 2789 1790
imp 7886 89
all 7887
imp 7888 89
imp 7889 89
imp 2794 7890
imp 7885 7891
imp 3883 7892
imp 2862 7014
imp 6937 7894
imp 4055 7895
all 7896
spec 2124 794 2880
spec 7897 127 7898
spec 7893 17 7899
mp 3872 7900 2880
imp 2574 2141
= 5077 794
imp 7903 89
imp 6480 7904
imp 7905 89
imp 7906 89
all 7907
imp 7908 89
imp 2597 7880
imp 2552 7910
imp 7911 89
imp 7909 7912
imp 7913 89
imp 7914 89
imp 7902 7915
imp 7916 89
imp 7917 89
imp 6465 7918
imp 7919 89
imp 2746 2613
imp 3035 2613
imp 3154 2765
all 7923
all 7924
imp 7925 3191
imp 7926 89
imp 7927 89
imp 265 7928
imp 7929 89
imp 7930 89
all 7931
imp 7932 89
imp 7933 89
all 7934
imp 7935 89
imp 7936 3052
imp 7937 89
imp 7938 89
all 7939
imp 7940 89
imp 3058 2794
imp 2788 7942
imp 7943 89
imp 7941 7944
imp 7945 89
imp 7946 89
imp 7922 7947
imp 7948 89
imp 7949 89
imp 7921 7950
imp 7951 89
imp 7952 7943
imp 2847 3250
imp 7954 89
imp 7955 89
all 7956
imp 7957 89
imp 3256 2862
imp 2856 7959
imp 7960 89
imp 7958 7961
imp 7962 89
imp 7963 89
imp 5399 7964
imp 7965 89
imp 7966 89
imp 2816 7967
imp 7968 89
imp 7969 7960
all 7970
imp 4393 4384
all 7972
all 7973
spec 1500 794 2880
spec 7974 628 7975
spec 7971 285 7976
spec 7953 127 7977
mp 7920 7978 2880
mp 2552 7979 4457
mp 2597 7980 2880
mp 7880 7901 7981
imp 2613 1555
= 1171 628
imp 7984 89
imp 2543 7985
imp 7986 89
imp 7987 89
all 7988
imp 7989 89
imp 2636 6751
imp 2552 7991
imp 7992 89
imp 7990 7993
imp 7994 89
imp 7995 89
imp 7983 7996
imp 7997 89
imp 7998 89
imp 2491 7999
imp 8000 89
imp 5227 2591
imp 8002 89
imp 8003 89
all 8004
imp 8005 89
imp 8006 2911
imp 8007 89
imp 8008 89
imp 7902 8009
imp 8010 89
imp 8011 89
imp 5213 8012
imp 8013 89
imp 8014 2910
imp 2847 3052
imp 8016 89
imp 8017 89
all 8018
imp 8019 89
imp 8020 3061
imp 8021 89
imp 8022 89
imp 5336 8023
imp 8024 89
imp 8025 89
imp 2816 8026
imp 8027 89
imp 8028 3060
all 8029
spec 7974 621 7975
spec 8030 142 8031
spec 8015 17 8032
mp 8001 8033 2880
mp 2552 8034 4457
mp 2636 8035 2880
mp 6751 7982 8036
intro 8037
intro 8038
mp 7442 7875 8039
intro 8040
mp 7445 7510 8041
intro 8042
mp 7448 7466 8043
intro 8044
intro 8045
mp 2181 2880 2880
intro 8047
intro 8048
mp 7396 2880 8049
intro 8050
dne 8051
mp 2181 8046 8052
intro 8053
mp 6709 2880 2880
intro 8055
intro 8056
mp 7396 2880 8057
intro 8058
dne 8059
mp 6709 8054 8060
intro 8061
mp 7397 8062 2880
mp 7451 2880 8063
intro 8064
gen 8065
mp 7399 2880 8066
intro 8067
dne 8068
intro 8069
mp 7402 2880 2880
intro 8071
intro 8072
mp 7404 2880 8073
intro 8074
dne 8075
mp 7402 8070 8076
intro 8077
mp 7400 2880 2880
intro 8079
intro 8080
mp 7404 2880 8081
intro 8082
dne 8083
mp 7400 8078 8084
intro 8085
mp 7405 2880 2880
intro 8087
intro 8088
mp 7407 2880 8089
intro 8090
dne 8091
mp 7405 8086 8092
intro 8093
mp 2149 2880 2880
intro 8095
intro 8096
mp 7407 2880 8097
intro 8098
dne 8099
mp 2149 8094 8100
intro 8101
mp 7408 2880 2880
intro 8103
intro 8104
mp 7410 2880 8105
intro 8106
dne 8107
mp 7408 8102 8108
intro 8109
mp 6694 2880 2880
intro 8111
intro 8112
mp 7410 2880 8113
intro 8114
dne 8115
mp 6694 8110 8116
intro 8117
mp 7411 8118 2880
intro 8119
mp 2183 2880 8049
intro 8121
dne 8122
mp 2181 8120 8123
intro 8124
mp 2180 2880 2880
intro 8126
intro 8127
mp 2183 2880 8128
intro 8129
dne 8130
mp 2180 8125 8131
intro 8132
mp 2184 8133 2880
mp 7395 2880 8134
intro 8135
gen 8136
mp 2186 2880 8137
intro 8138
dne 8139
intro 8140
mp 2195 2880 2880
intro 8142
intro 8143
mp 2197 2880 8144
intro 8145
dne 8146
mp 2195 8141 8147
intro 8148
mp 2187 2880 2880
intro 8150
intro 8151
mp 2197 2880 8152
intro 8153
dne 8154
mp 2187 8149 8155
intro 8156
mp 2198 2880 2880
intro 8158
intro 8159
mp 2200 2880 8160
intro 8161
dne 8162
mp 2198 8157 8163
intro 8164
mp 2200 2880 8097
intro 8166
dne 8167
mp 2149 8165 8168
intro 8169
mp 2201 2880 2880
intro 8171
intro 8172
mp 2203 2880 8173
intro 8174
dne 8175
mp 2201 8170 8176
intro 8177
mp 2148 2880 2880
intro 8179
intro 8180
mp 2203 2880 8181
intro 8182
dne 8183
mp 2148 8178 8184
intro 8185
mp 2204 8186 2880
intro 8187
intro 8188
intro 8189
intro 8190
intro 8191
gen 8192
gen 8193
gen 8194
gen 8195
gen 8196
gen 8197
gen 8198
mp 2321 7355 8199
intro 8200
imp 378 1064
imp 1064 378
imp 8203 89
imp 8202 8204
imp 606 2083
all 8206
imp 481 1113
imp 397 8208
all 8209
= 59 161
imp 8211 89
all 8212
imp 8213 89
imp 8214 397
imp 397 8214
imp 8216 89
imp 8215 8217
imp 8218 89
imp 8210 8219
all 8220
spec 2109 5 2880
spec 8221 1 8222
spec 2107 17 8223
imp 2111 4564
imp 481 8225
all 8226
imp 8227 89
imp 1004 8228
mp 8227 2880 2880
intro 8230
intro 8231
mp 8229 2880 8232
intro 8233
dne 8234
spec 8226 1 8235
mp 606 8236 2880
mp 2111 8237 2880
subst 606 1 127 8238 2880
mp 1848 2880 8239
intro 8240
dne 8241
intro 8242
intro 8243
gen 8244
mp 8207 8224 8245
mp 8202 2880 2880
intro 8247
intro 8248
mp 8205 8246 8249
intro 8250
dne 8251
mp 378 8252 2880
mp 1064 2880 8253
intro 8254
intro 8255
intro 8256
intro 8257
gen 8258
gen 8259
gen 8260
mp 2125 8201 8261
intro 8262
imp 2048 397
imp 397 2048
imp 8265 89
imp 8264 8266
= 59 7770
imp 8268 89
all 8269
imp 8270 89
imp 8271 525
imp 525 8271
imp 8273 89
imp 8272 8274
imp 8275 89
imp 8210 8276
imp 8214 606
imp 606 8214
imp 8279 89
imp 8278 8280
imp 8281 89
imp 2085 8282
all 8283
spec 2097 5 2880
spec 8284 17 8285
spec 8277 1 8286
mp 2101 8287 2880
mp 8264 2880 2880
intro 8289
intro 8290
mp 8267 8288 8291
intro 8292
dne 8293
= 370 1171
spec 66 17 2880
spec 8295 5 8296
subst 1060 69 7775 8297 2880
mp 2048 8294 8298
intro 8299
mp 2102 2880 8300
= 1 462
refl 69
law 8303
subst 8302 69 7775 8297 8304
= 70 127
imp 8306 89
all 8307
imp 8308 89
= 70 163
imp 8310 89
all 8311
imp 8312 89
imp 8309 8313
spec 381 1 2880
spec 380 5 8315
spec 8314 17 8316
mp 397 8317 2880
subst 1060 7775 69 8305 8318
intro 8319
mp 2103 8301 8320
intro 8321
intro 8322
gen 8323
gen 8324
gen 8325
mp 2110 8263 8326
intro 8327
* 17 51
spec 53 17 2880
= 59 163
imp 8331 89
all 8332
imp 8333 89
imp 525 2070
imp 397 8335
all 8336
imp 8337 89
imp 2066 8338
imp 8339 89
imp 8340 89
imp 97 8341
imp 8342 89
= 55 127
imp 8344 89
all 8345
imp 8346 89
imp 606 2070
imp 525 8348
all 8349
imp 8350 89
imp 8347 8351
imp 8352 89
imp 8353 89
imp 2066 8354
imp 8355 89
= 59 1916
imp 8357 89
all 8358
imp 8359 89
* 142 51
= 59 8361
imp 8362 89
all 8363
imp 8364 89
imp 8360 8365
imp 8214 8366
imp 8356 8367
= 55 142
imp 8369 89
all 8370
imp 8371 89
imp 481 2070
imp 606 8373
all 8374
imp 8375 89
imp 8372 8376
imp 8377 89
imp 8378 89
imp 8347 8379
imp 8380 89
= 59 8329
imp 8382 89
all 8383
imp 8384 89
imp 2043 8385
imp 2048 8386
imp 8381 8387
all 8388
imp 2024 606
imp 481 8390
all 8391
imp 8392 89
imp 2016 8393
imp 8394 89
imp 8395 89
imp 2020 8396
imp 8397 89
imp 2038 2048
imp 2043 8399
imp 8398 8400
all 8401
all 8402
spec 2055 1 2880
spec 2054 5 8404
spec 8403 51 8405
spec 8389 17 8406
spec 8368 1 8407
spec 2081 1 2880
spec 2080 5 8409
mp 2085 8410 2880
mp 8343 8408 8411
= 1459 70
spec 8332 17 2880
spec 8295 1 8296
subst 4993 70 1459 8415 4990
mp 8413 8414 8416
intro 8417
mp 8334 8412 8418
mp 2089 8419 2880
subst 1060 8329 17 8330 8420
intro 8421
mp 2090 2880 8422
= 70 142
imp 8424 89
all 8425
imp 8426 89
= 70 1822
imp 8428 89
all 8429
imp 8430 89
imp 8427 8431
spec 380 17 8315
spec 8432 5 8433
mp 525 8434 2880
intro 8435
mp 2091 8423 8436
intro 8437
intro 8438
gen 8439
gen 8440
gen 8441
mp 2098 8328 8442
intro 8443
spec 97 5 2880
mp 2066 2880 8445
mp 97 2880 4867
spec 2058 1 2880
spec 2057 51 8448
spec 8206 1 2880
mp 525 8450 2880
mp 397 8451 2880
mp 1113 8449 8452
intro 8453
intro 8454
gen 8455
mp 2073 8447 8456
intro 8457
mp 2076 8446 8458
intro 8459
intro 8460
gen 8461
gen 8462
mp 2082 8444 8463
intro 8464
spec 92 5 2880
subst 1064 5 1 2880 8466
intro 8467
gen 8468
gen 8469
mp 2059 8465 8470
intro 8471
* 127 621
= 59 8473
imp 8474 89
all 8475
imp 8476 89
= 59 901
imp 8478 89
all 8479
imp 8480 89
* 142 628
= 59 8482
imp 8483 89
all 8484
imp 8485 89
* 142 621
= 59 8487
imp 8488 89
all 8489
imp 8490 89
imp 8491 397
imp 8486 8492
all 8493
imp 8494 89
imp 8481 8495
imp 8496 89
imp 8497 89
imp 8477 8498
imp 8499 89
imp 8500 89
all 8501
* 285 794
= 59 8503
imp 8504 89
all 8505
imp 8506 89
imp 8507 1742
all 8508
imp 8509 89
imp 397 8510
imp 8511 89
imp 8512 89
imp 8486 8513
imp 8514 89
imp 8515 89
all 8516
imp 8517 89
spec 2007 7818 2880
spec 8518 7749 8519
= 70 7770
imp 8521 89
all 8522
imp 8523 89
= 370 901
imp 8525 89
all 8526
imp 8527 89
= 370 8473
imp 8529 89
all 8530
imp 8531 89
mp 8497 2880 2880
intro 8533
intro 8534
mp 8499 2880 8535
intro 8536
dne 8537
mp 8494 2880 2880
intro 8539
intro 8540
mp 8496 8538 8541
intro 8542
dne 8543
spec 8493 17 8544
= 2034 2034
spec 8530 285 2880
refl 2034
law 8548
mp 8546 8547 8549
intro 8550
mp 8532 8545 8551
= 2039 2039
spec 8526 142 2880
refl 2039
law 8555
mp 8553 8554 8556
intro 8557
mp 8528 8552 8558
* 142 285
= 370 8560
imp 8561 89
all 8562
imp 8563 89
= 70 8560
imp 8565 89
all 8566
imp 8567 89
imp 1064 1010
imp 1848 8569
imp 1060 1367
imp 1471 8571
all 8572
spec 1068 17 2880
spec 8573 5 8574
spec 8570 7770 8575
= 370 8487
imp 8577 89
all 8578
imp 8579 89
= 370 8482
imp 8581 89
all 8582
imp 8583 89
* 285 628
= 59 8585
imp 8586 89
all 8587
imp 8588 89
imp 8589 525
imp 8507 8590
= 70 8487
imp 8592 89
all 8593
imp 8594 89
all 8591
imp 8596 89
imp 8595 8597
= 70 8482
imp 8599 89
all 8600
imp 8601 89
imp 8598 89
imp 8603 89
imp 8602 8604
mp 8603 2880 2880
intro 8606
intro 8607
mp 8605 2880 8608
intro 8609
dne 8610
mp 8596 2880 2880
intro 8612
intro 8613
mp 8598 8611 8614
intro 8615
dne 8616
spec 8591 17 8617
mp 8584 8618 2880
mp 8580 8619 2880
mp 374 8576 8620
* 285 621
= 59 8622
imp 8623 89
all 8624
imp 8625 89
* 285 17
* 8627 1
= 8628 1790
imp 8629 89
all 8630
imp 8631 89
imp 1060 8632
* 621 17
* 8634 1
= 8635 6265
imp 8636 89
all 8637
imp 8638 89
imp 1060 8639
all 8640
spec 2011 127 2880
spec 8641 1 8642
spec 8633 142 8643
= 59 628
imp 8645 89
all 8646
imp 8647 89
imp 8648 2024
imp 2133 8649
= 1363 621
imp 8651 89
all 8652
imp 8653 89
all 8650
imp 8655 89
imp 8654 8656
= 1363 628
imp 8658 89
all 8659
imp 8660 89
imp 8657 89
imp 8662 89
imp 8661 8663
mp 8662 2880 2880
intro 8665
intro 8666
mp 8664 2880 8667
intro 8668
dne 8669
mp 8655 2880 2880
intro 8671
intro 8672
mp 8657 8670 8673
intro 8674
dne 8675
spec 8650 1 8676
= 7832 8482
imp 8678 89
all 8679
imp 8680 89
imp 8632 1060
imp 1599 8682
imp 8639 1060
imp 2142 8684
all 8685
spec 1324 127 2880
spec 8686 1 8687
spec 8683 621 8688
mp 1467 8689 2880
= 1 1822
refl 370
law 8692
subst 8691 370 5 2880 8693
mp 8602 2880 2880
intro 8695
intro 8696
mp 8605 2880 8697
intro 8698
dne 8699
subst 8507 5 370 8694 8700
mp 8681 8690 8701
mp 8648 8677 8702
= 7832 8487
imp 8704 89
all 8705
imp 8706 89
spec 8683 285 8688
mp 1467 8708 2880
mp 8595 2880 2880
intro 8710
intro 8711
mp 8598 8611 8712
intro 8713
dne 8714
subst 8589 5 370 8694 8715
mp 8707 8709 8716
mp 2024 8703 8717
mp 481 8644 8718
subst 8626 370 5 2880 8719
mp 8568 8621 8720
mp 8564 2880 8721
intro 8722
gen 8723
mp 1063 8559 8724
intro 8725
dne 8726
mp 8524 2880 8727
intro 8728
gen 8729
mp 8502 8520 8730
intro 8731
dne 8732
mp 2048 2880 8733
intro 8734
= 1 2044
= 1171 0
spec 49 17 2880
subst 8737 0 5 4893 8738
refl 7775
law 8740
subst 8736 7775 0 8739 8741
spec 102 1 2880
subst 1060 0 7775 8742 8743
mp 2048 2880 8744
intro 8745
mp 2322 8735 8746
intro 8747
dne 8748
intro 8749
intro 8750
intro 8751
gen 8752
gen 8753
gen 8754
gen 8755
gen 8756
mp 2056 8472 8757
intro 8758
* 1916 1
= 8760 161
imp 8761 89
all 8762
imp 8763 89
spec 8762 1 2880
* 1916 5
= 8766 1
* 127 70
* 142 163
= 8769 1006
refl 8768
law 8771
subst 8770 70 5 2880 8772
= 1 8769
= 8769 1
subst 8770 70 1459 8415 8772
subst 8775 7803 7768 7845 8776
subst 8774 8768 7768 8777 8772
* 2044 1
* 7770 5
= 8780 1
* 17 1171
* 127 7818
= 8783 1
* 1459 127
* 7749 1
* 5 370
= 8786 8787
spec 85 17 7779
spec 8788 127 8789
* 70 127
* 163 142
= 8792 5077
refl 8791
law 8794
subst 8793 70 1459 8415 8795
= 1 8792
all 7834
spec 86 17 2880
spec 8798 1 8799
spec 7795 127 8800
subst 8797 8791 8782 8801 8795
subst 8784 8791 8785 8796 8802
subst 8784 8785 7768 8790 8803
* 17 370
* 127 1822
= 8806 370
refl 8805
law 8808
subst 8807 370 1171 7827 8809
* 7770 1
* 127 1006
= 8811 8812
spec 8798 127 8799
spec 8813 1 8814
subst 8781 8805 8782 8810 8815
subst 8781 8782 7768 8804 8816
= 8766 64
refl 1316
law 8819
subst 8818 462 2044 7813 8820
subst 8767 8779 7768 8817 8821
subst 8767 7768 8768 8778 8822
subst 8767 8768 163 8773 8823
mp 1317 8765 8824
intro 8825
mp 8764 2880 8826
intro 8827
gen 8828
mp 1059 2880 8829
intro 8830
dne 8831
intro 8832
gen 8833
gen 8834
gen 8835
mp 2012 8759 8836
intro 8837
= 25 17
imp 8839 89
all 8840
imp 8841 89
= 128 127
imp 8843 89
all 8844
imp 8845 89
imp 481 1742
all 8847
imp 8848 89
imp 397 8849
imp 8850 89
imp 8851 89
imp 606 8852
imp 8853 89
imp 8854 89
all 8855
imp 8856 89
imp 8846 8857
imp 3111 2002
all 8859
spec 2005 5 2880
spec 8860 5 8861
spec 8858 1 8862
spec 107 5 2880
mp 8842 8863 8864
gen 8865
gen 8866
mp 2008 8838 8867
intro 8868
= 25 412
imp 8870 89
all 8871
imp 8872 89
imp 8873 2002
all 8874
all 8875
imp 2005 8876
all 8877
= 25 0
imp 8879 89
all 8880
imp 8881 89
imp 8882 2002
all 8883
all 8884
ind 2005
imp 525 1681
all 8887
imp 8888 89
imp 92 8889
imp 8890 89
imp 8891 89
imp 397 8892
imp 8893 89
spec 2000 1 2880
= 70 17
imp 8896 89
all 8897
imp 8898 89
imp 525 525
imp 397 8900
all 8901
imp 8902 89
imp 8899 8903
imp 8904 89
imp 8905 89
imp 1060 8906
imp 8907 89
spec 1679 5 2880
mp 8882 8909 2880
subst 1668 5 0 8910 4892
spec 1689 1 2880
subst 8908 0 5 8911 8912
mp 8894 8895 8913
intro 8914
intro 8915
gen 8916
gen 8917
mp 8885 8886 8918
imp 942 1047
= 1707 17
imp 8921 89
all 8922
imp 8923 89
imp 8924 89
imp 532 8925
imp 8926 89
imp 602 8927
imp 8928 89
imp 8920 8929
imp 8930 89
imp 8931 89
all 8932
spec 1740 1 2880
spec 1739 5 8934
imp 1993 89
all 8936
imp 8937 89
imp 1874 89
all 8939
imp 3309 2002
= 25 621
imp 8942 89
all 8943
imp 8944 89
imp 8945 2002
all 8946
spec 8947 1 2880
spec 8941 17 8948
= 7 322
imp 8950 89
all 8951
imp 8952 89
spec 247 1 2880
spec 246 127 8954
= 128 322
imp 8956 89
all 8957
imp 8958 89
imp 739 201
imp 1973 8960
= 769 17
imp 8962 89
all 8963
imp 8964 89
= 769 5
imp 8966 89
all 8967
imp 8968 89
imp 123 8969
imp 8965 8970
all 8971
spec 140 208 2880
spec 8972 17 8973
spec 8961 412 8974
mp 8928 2880 2880
intro 8976
intro 8977
mp 8930 2880 8978
intro 8979
dne 8980
mp 602 8981 6194
mp 532 2880 2880
intro 8983
intro 8984
mp 8926 8982 8985
intro 8986
dne 8987
mp 532 8975 8988
mp 8959 8989 2880
mp 8953 8955 8990
mp 477 8949 8991
imp 2024 1858
all 8993
imp 8994 89
imp 606 8995
imp 8996 89
imp 8997 89
imp 481 8998
imp 8999 89
imp 9000 89
all 9001
imp 9002 89
spec 9001 1 2880
= 17 127
imp 1555 9005
= 328 285
imp 9007 89
all 9008
imp 9009 89
+ 1363 127
= 9011 142
imp 9012 89
all 9013
imp 9014 89
imp 9015 89
imp 1915 9016
imp 9017 89
imp 9010 9018
imp 9019 89
imp 9006 9020
imp 9021 89
imp 2024 397
imp 606 9023
all 9024
imp 9025 89
imp 481 9026
imp 9027 89
imp 9028 89
imp 525 9029
imp 9030 89
imp 9031 9000
imp 9022 9032
= 5 142
imp 2141 9034
+ 1600 17
= 9036 285
imp 9037 89
all 9038
imp 9039 89
imp 9040 89
imp 787 9041
imp 9042 89
imp 2469 9043
imp 9044 89
imp 9035 9045
imp 9046 89
imp 8648 397
imp 525 9048
all 9049
imp 9050 89
imp 2024 9051
imp 9052 89
imp 9053 89
imp 397 9054
imp 9055 89
imp 8648 9023
all 9057
imp 9058 89
imp 481 9059
imp 9060 89
imp 9061 89
imp 2024 9062
imp 9063 89
imp 9056 9064
imp 9047 9065
all 9066
imp 2613 1968
+ 2188 17
= 9069 127
imp 9070 89
all 9071
imp 9072 89
imp 9073 89
imp 947 9074
imp 9075 89
imp 2961 9076
imp 9077 89
imp 9068 9078
imp 9079 89
imp 2133 397
imp 525 9081
all 9082
imp 9083 89
imp 8648 9084
imp 9085 89
imp 9086 89
imp 397 9087
imp 9088 89
imp 2133 1751
all 9090
imp 9091 89
imp 525 9092
imp 9093 89
imp 9094 89
imp 8648 9095
imp 9096 89
imp 9089 9097
imp 9080 9098
all 9099
all 9100
spec 1998 127 2880
spec 9101 17 9102
spec 9067 5 9103
spec 9033 1 9104
mp 1985 9105 2880
mp 1874 9106 2880
mp 1993 9004 9107
intro 9108
mp 9003 2880 9109
intro 9110
gen 9111
mp 8940 8992 9112
intro 9113
dne 9114
mp 8938 2880 9115
intro 9116
gen 9117
mp 8933 8935 9118
intro 9119
dne 9120
mp 2002 2880 9121
intro 9122
subst 8908 0 5 4893 8912
mp 8894 8895 9124
intro 9125
mp 2002 2880 9126
intro 9127
mp 2322 9123 9128
intro 9129
dne 9130
intro 9131
gen 9132
gen 9133
intro 9134
gen 9135
mp 8878 8919 9136
mp 2006 8869 9137
intro 9138
imp 481 9023
all 9140
imp 9141 89
imp 481 9142
imp 9143 89
imp 9144 89
imp 606 9145
imp 9146 89
imp 9147 9000
imp 2024 1742
all 9149
imp 9150 89
imp 397 9151
imp 9152 89
imp 9153 89
imp 481 9154
imp 9155 89
imp 525 9023
all 9157
imp 9158 89
imp 481 9159
imp 9160 89
imp 9161 89
imp 397 9162
imp 9163 89
imp 9156 9164
all 9165
spec 1762 17 2880
spec 9166 127 9167
spec 9148 1 9168
+ 142 1363
= 1800 9170
imp 9171 89
all 9172
imp 9173 89
imp 9174 89
all 9175
imp 9176 89
+ 142 6265
+ 285 1600
= 9178 9179
imp 9180 89
all 9181
imp 9182 89
imp 9183 89
all 9184
imp 9185 89
imp 9031 9147
imp 9186 9187
+ 285 5615
+ 127 2188
= 9189 9190
imp 9191 89
all 9192
imp 9193 89
imp 9194 89
all 9195
imp 9196 89
imp 481 9048
all 9198
imp 9199 89
imp 2024 9200
imp 9201 89
imp 9202 89
imp 606 9203
imp 9204 89
imp 9205 9056
imp 9197 9206
all 9207
+ 142 5629
+ 127 4598
= 9209 9210
imp 9211 89
all 9212
imp 9213 89
imp 9214 89
all 9215
imp 9216 89
imp 606 9081
all 9218
imp 9219 89
imp 8648 9220
imp 9221 89
imp 9222 89
imp 525 9223
imp 9224 89
imp 9225 9089
imp 9217 9226
all 9227
all 9228
spec 1879 127 2880
spec 9229 5 9230
spec 9208 17 9231
spec 9188 1 9232
imp 1555 1705
+ 1363 5
= 9235 142
imp 9236 89
all 9237
imp 9238 89
imp 9239 89
imp 1925 9240
imp 9241 89
imp 9010 9242
imp 9243 89
imp 9234 9244
imp 9245 89
+ 17 6265
= 9247 9179
imp 9248 89
all 9249
imp 9250 89
imp 9251 89
all 9252
imp 9253 89
imp 9246 9254
imp 940 4564
= 1725 285
imp 9257 89
all 9258
imp 9259 89
imp 9260 89
imp 349 9261
imp 9262 89
imp 332 9263
imp 9264 89
imp 9256 9265
imp 9266 89
+ 621 370
= 1778 9268
imp 9269 89
all 9270
imp 9271 89
imp 9272 89
all 9273
imp 9274 89
imp 9267 9275
all 9276
spec 1966 17 2880
spec 9277 127 9278
spec 9255 5 9279
mp 1985 9280 2880
mp 9177 9233 9281
mp 1874 9282 2880
mp 1866 9169 9283
intro 9284
intro 9285
gen 9286
gen 9287
gen 9288
gen 9289
mp 1999 9139 9290
intro 9291
imp 2429 89
all 9293
= 1691 285
imp 9295 89
imp 532 9296
imp 9297 89
imp 9298 89
all 9299
imp 9300 89
imp 332 9301
imp 9302 89
imp 1902 9303
imp 9304 89
imp 9305 89
all 9306
imp 9307 89
spec 1910 17 2880
spec 9308 5 9309
+ 285 1006
= 1823 9311
imp 9312 89
all 9313
imp 9314 89
imp 9315 89
all 9316
imp 9317 89
spec 9316 1 2880
+ 5 70
+ 127 4985
= 9320 9321
spec 1958 0 2880
= 1778 1
+ 163 17
= 9325 1
* 127 0
+ 142 9327
= 1 9328
= 9328 1
+ 127 0
add0 127
law 9332
= 9328 143
refl 9321
law 9335
subst 9334 4985 0 4987 9336
subst 9330 9331 127 9333 9337
subst 9329 9321 127 9338 9336
= 5 127
imp 942 9340
+ 370 17
= 9342 142
imp 9343 89
all 9344
imp 9345 89
imp 9346 89
imp 844 9347
imp 9348 89
imp 602 9349
imp 9350 89
imp 9341 9351
imp 9352 89
imp 6205 89
imp 1430 4564
+ 1006 5
= 9356 285
imp 9357 89
all 9358
imp 9359 89
imp 9360 89
imp 1884 9361
imp 9362 89
imp 473 9363
imp 9364 89
imp 9355 9365
imp 9366 89
imp 9367 2419
imp 9354 9368
+ 8627 1
= 9370 621
imp 9371 89
imp 6245 9372
imp 9373 89
imp 9374 89
all 9375
imp 9376 89
imp 9010 9377
imp 9378 89
imp 1618 9379
imp 9380 89
imp 1555 5183
= 9235 621
imp 9383 89
all 9384
imp 9385 89
imp 9386 89
imp 1925 9387
imp 9388 89
imp 9010 9389
imp 9390 89
imp 9382 9391
imp 9392 89
imp 9393 1927
imp 9381 9394
all 9395
= 1885 628
imp 9397 89
imp 1884 9398
imp 9399 89
imp 9400 89
all 9401
imp 9402 89
imp 602 9403
imp 9404 89
imp 943 9405
imp 9406 89
= 1 621
imp 942 9408
= 1707 628
imp 9410 89
all 9411
imp 9412 89
imp 9413 89
imp 532 9414
imp 9415 89
imp 602 9416
imp 9417 89
imp 9409 9418
imp 9419 89
= 1691 621
imp 9420 9421
imp 9407 9422
all 9423
all 9424
spec 1954 127 2880
spec 9425 17 9426
spec 9396 1 9427
spec 9369 5 9428
mp 2429 9429 2880
mp 9353 9430 2880
subst 9326 127 9321 9339 9431
+ 1459 5
= 1 9325
= 9325 42
refl 1725
law 9436
subst 9435 70 1459 8415 9437
subst 9434 1725 9433 9438 9437
+ 5 1459
= 25 42
spec 15 5 2880
spec 9441 1459 9442
= 1778 25
refl 9320
law 9445
subst 9444 70 1459 8415 9446
subst 9324 9440 9433 9443 9447
subst 9324 9433 1725 9439 9448
subst 9324 1725 9321 9432 9449
mp 9322 9323 9450
intro 9451
mp 1960 9319 9452
intro 9453
mp 9318 2880 9454
intro 9455
gen 9456
mp 9294 9310 9457
intro 9458
dne 9459
intro 9460
gen 9461
gen 9462
gen 9463
mp 1967 9292 9464
intro 9465
+ 1916 1
= 9467 285
imp 9468 89
imp 1925 9469
imp 9470 89
imp 9471 89
all 9472
imp 9473 89
imp 473 9474
imp 9475 89
imp 1431 9476
imp 9477 89
imp 9367 1889
imp 9478 9479
imp 473 9480
imp 9393 1930
imp 9381 9482
imp 9010 9483
all 9484
imp 9421 89
imp 532 9486
imp 9487 89
imp 9420 9488
imp 9407 9489
imp 602 9490
all 9491
all 9492
spec 1948 127 2880
spec 9493 17 9494
spec 9485 5 9495
spec 9481 1 9496
mp 602 9497 6194
mp 1896 9498 2880
mp 1718 9499 2880
mp 1692 2880 2880
intro 9501
intro 9502
mp 1694 9500 9503
intro 9504
dne 9505
mp 1692 2880 9506
intro 9507
= 554 1
mp 1706 2880 2880
intro 9510
intro 9511
mp 1717 2880 9512
intro 9513
dne 9514
mp 942 9515 2880
spec 3 1 2880
= 554 13
= 462 1
spec 49 5 2880
= 462 1459
subst 9521 17 0 2880 8304
subst 9519 6417 0 9520 9522
refl 1691
law 9524
subst 9518 69 0 9523 9525
subst 9509 2 1 9517 9526
subst 9509 1 127 9516 9527
mp 1692 2880 9528
intro 9529
mp 1005 9508 9530
intro 9531
dne 9532
intro 9533
intro 9534
gen 9535
gen 9536
gen 9537
gen 9538
mp 1955 9466 9539
intro 9540
mp 602 6181 2880
= 554 142
imp 9543 89
imp 1973 9544
imp 9545 89
= 1974 285
imp 9547 89
all 9548
imp 9549 89
imp 9550 89
imp 1973 9551
imp 9552 89
imp 1915 9548
imp 9554 89
+ 2244 1
= 9556 621
imp 9557 89
imp 6245 9558
imp 9559 89
imp 1968 89
imp 2651 9561
+ 1790 1
= 9563 621
imp 9564 89
imp 6245 9565
imp 9566 89
imp 5150 1932
imp 9568 89
imp 9567 9569
imp 6241 9570
spec 6277 1 6326
spec 9571 17 9572
mp 6232 9573 2880
mp 9555 9574 2880
mp 1968 2880 2880
intro 9576
intro 9577
mp 9562 9575 9578
intro 9579
dne 9580
subst 9560 5 17 9581 2880
intro 9582
mp 1915 2880 2880
mp 9547 9584 2880
intro 9585
mp 9555 9583 9586
mp 1921 2880 9587
intro 9588
gen 9589
mp 9549 2880 9590
intro 9591
dne 9592
intro 9593
mp 9550 2880 2880
intro 9595
intro 9596
mp 9552 2880 9597
intro 9598
dne 9599
mp 9550 9594 9600
intro 9601
mp 1973 2880 2880
intro 9603
intro 9604
mp 9552 2880 9605
intro 9606
dne 9607
mp 1973 9602 9608
intro 9609
imp 1430 9034
imp 473 9553
imp 9612 89
imp 9611 9613
mp 9612 2880 2880
intro 9615
intro 9616
mp 9614 2880 9617
intro 9618
dne 9619
mp 473 9620 2880
mp 9553 9610 9621
intro 9622
mp 1886 9623 6367
intro 9624
mp 1884 9625 6375
intro 9626
mp 1889 9627 2880
mp 9546 2880 9628
intro 9629
gen 9630
mp 1891 9542 9631
intro 9632
dne 9633
intro 9634
intro 9635
intro 9636
gen 9637
gen 9638
gen 9639
gen 9640
mp 1949 9541 9641
intro 9642
= 285 208
imp 9644 89
all 9645
spec 451 142 2880
= 328 412
imp 9648 89
all 9649
imp 9650 89
= 328 322
imp 9652 89
all 9653
imp 9654 89
= 323 5
imp 9656 89
all 9657
imp 9658 89
imp 9659 361
imp 9655 9660
spec 4801 183 4802
spec 9661 142 9662
imp 112 356
spec 190 0 2880
spec 9664 17 9665
mp 6187 9666 6189
mp 9651 9663 9667
intro 9584
intro 9669
mp 1920 2880 9670
intro 9671
dne 9672
mp 1915 9668 9673
mp 9010 9647 9674
= 142 17
imp 1656 89
imp 9676 9677
imp 9678 89
= 323 6
imp 9680 89
all 9681
imp 9682 89
* 208 142
+ 9684 127
= 9685 621
imp 9686 89
imp 9683 9687
imp 9688 89
* 208 17
+ 9690 5
= 9691 621
imp 9692 89
imp 188 9693
imp 9694 89
= 128 285
imp 9696 89
all 9697
imp 9698 89
= 1424 127
imp 9700 89
all 9701
imp 9702 89
= 1549 5
imp 9704 89
all 9705
imp 9706 89
= 8 621
imp 9708 89
all 9709
imp 9710 89
imp 9711 3319
imp 9707 9712
spec 229 142 2880
spec 9713 17 9714
= 769 183
imp 9716 89
all 9717
imp 9718 89
* 6 127
+ 9720 17
= 9721 628
+ 58 142
= 9723 628
imp 9724 477
imp 9722 9725
imp 9719 9726
= 323 412
imp 9728 89
all 9729
imp 9730 89
* 183 5
+ 9732 127
= 9733 794
* 183 1
+ 9735 285
= 9736 794
imp 9737 219
imp 9734 9738
imp 9731 9739
all 9740
+ 667 1
= 9742 322
imp 9743 89
all 9744
imp 9745 89
* 412 5
+ 9747 142
= 9748 827
= 691 827
imp 9750 219
imp 9749 9751
imp 9746 9752
all 9753
all 9754
= 673 1330
= 676 1330
imp 9757 219
imp 9756 9758
imp 671 9759
all 9760
all 9761
all 9762
= 673 1557
= 676 1557
imp 9765 219
imp 9764 9766
imp 671 9767
all 9768
all 9769
all 9770
all 9771
spec 685 621 2880
spec 9772 1 9773
spec 9763 5 9774
spec 9755 127 9775
spec 9741 17 9776
spec 9727 142 9777
mp 188 9778 2880
mp 9692 9779 2880
mp 9686 9780 2880
mp 9703 9715 9781
= 9742 183
imp 9783 89
all 9784
imp 9785 89
* 6 285
+ 9787 142
= 9788 628
+ 58 17
= 9790 628
imp 9791 9711
imp 9789 9792
imp 9786 9793
+ 893 1
= 9795 412
imp 9796 89
all 9797
imp 9798 89
+ 9732 285
= 9800 794
+ 9735 127
= 9802 794
imp 9803 219
imp 9801 9804
imp 9799 9805
all 9806
+ 1376 1
= 9808 322
imp 9809 89
all 9810
imp 9811 89
+ 9747 621
= 9813 827
imp 9814 9751
imp 9812 9815
all 9816
all 9817
spec 9763 127 9774
spec 9818 5 9819
spec 9807 142 9820
spec 9794 17 9821
mp 9683 9822 2880
mp 9686 9823 2880
mp 9692 9824 2880
mp 9699 9782 9825
mp 9676 2880 9826
+ 9684 5
= 9685 9828
+ 1 142
= 9830 42
imp 9831 9676
+ 1 285
= 9833 13
imp 9834 6271
all 9835
spec 46 127 2880
spec 9836 5 9837
spec 9832 9684 9838
= 9788 1
= 628 1
= 9721 9790
refl 142
law 9843
subst 5183 142 17 9826 9844
refl 9691
law 9846
subst 9842 17 142 9845 9847
= 1 9721
subst 9849 9691 621 2880 9847
subst 9841 9691 9828 9848 9850
subst 9840 621 9828 9851 2880
mp 9829 9839 9852
mp 1656 9827 9853
intro 9854
intro 9855
mp 9692 2880 2880
intro 9857
intro 9858
mp 9694 2880 9859
intro 9860
dne 9861
mp 9692 9856 9862
intro 9863
mp 188 2880 2880
intro 9865
intro 9866
mp 9694 2880 9867
intro 9868
dne 9869
mp 188 9864 9870
intro 9871
+ 1171 17
= 9873 628
imp 9874 89
imp 8969 9875
imp 9876 89
subst 9877 285 208 2880 2880
mp 9695 9872 9878
intro 9879
mp 9686 2880 2880
intro 9881
intro 9882
mp 9688 2880 9883
intro 9884
dne 9885
mp 9686 9880 9886
intro 9887
mp 9683 2880 2880
intro 9889
intro 9890
mp 9688 2880 9891
intro 9892
dne 9893
mp 9683 9888 9894
intro 9895
= 9742 5
imp 9897 89
all 9898
imp 9899 89
+ 5100 142
= 9901 628
imp 9902 89
imp 9900 9903
imp 9904 89
subst 9905 285 208 2880 2880
mp 9689 9896 9906
mp 9679 2880 9907
intro 9908
gen 9909
mp 9646 9675 9910
intro 9911
dne 9912
intro 9913
intro 9914
gen 9915
gen 9916
gen 9917
gen 9918
gen 9919
gen 9920
mp 1942 9643 9921
intro 9922
= 1691 142
imp 9924 89
imp 532 9925
imp 9926 89
imp 9927 89
all 9928
imp 9929 89
imp 9930 89
all 9931
imp 9932 89
imp 361 9933
spec 1703 5 2880
spec 9934 1 9935
mp 361 9936 4975
imp 9294 89
imp 1930 89
all 9939
imp 9940 89
imp 473 9941
imp 9942 89
imp 6068 9943
imp 9944 89
imp 9945 89
all 9946
imp 9947 89
spec 9946 5 2880
imp 1889 9478
imp 1930 9381
all 9951
imp 9488 9407
all 9953
all 9954
spec 1900 127 2880
spec 9955 17 9956
spec 9952 5 9957
spec 9950 1 9958
mp 1695 9959 2880
mp 1896 9949 9960
intro 9961
mp 9948 2880 9962
intro 9963
gen 9964
mp 1697 2880 9965
intro 9966
dne 9967
mp 9938 2880 9968
intro 9969
gen 9970
mp 1700 9937 9971
intro 9972
dne 9973
mp 1909 2880 9974
intro 9975
imp 206 1514
+ 6092 1
= 9978 17
imp 9979 89
imp 349 9980
imp 9981 89
imp 9982 89
all 9983
imp 9984 89
imp 361 9985
imp 9986 89
imp 9977 9987
imp 9988 89
spec 1907 0 2880
mp 9977 2880 6090
mp 361 4788 2880
mp 4784 9992 4813
intro 9993
dne 9994
intro 9995
mp 9986 9991 9996
intro 9997
mp 9989 9990 9998
intro 9999
mp 1909 2880 10000
intro 10001
mp 207 9976 10002
intro 10003
dne 10004
gen 10005
gen 10006
mp 1911 9923 10007
intro 10008
spec 4786 17 4787
= 328 183
imp 10011 89
all 10012
imp 10013 89
imp 201 361
imp 10014 10015
spec 4801 208 4802
spec 10016 17 10017
spec 9664 1 9665
mp 112 10019 4968
mp 356 10018 10020
mp 1694 2880 8985
intro 10022
dne 10023
mp 532 10021 10024
mp 602 10010 10025
subst 1705 17 0 2880 4841
mp 6182 10026 10027
intro 10028
dne 10029
intro 10030
mp 943 2880 10031
spec 1890 1 2880
mp 1695 10033 2880
intro 10034
intro 10035
mp 1893 10032 10036
intro 10037
intro 10038
gen 10039
gen 10040
gen 10041
gen 10042
mp 1901 10009 10043
intro 10044
+ 127 69
+ 0 70
= 10046 10047
imp 10048 89
all 10049
imp 10050 89
imp 10051 89
all 10052
imp 10053 89
spec 1788 1 2880
spec 1787 5 10055
+ 142 69
= 10057 10047
imp 10058 89
all 10059
imp 10060 89
imp 10061 89
all 10062
imp 10063 89
+ 142 70
= 10046 10065
imp 10066 89
all 10067
imp 10068 89
imp 10069 89
all 10070
imp 10071 89
+ 142 163
+ 285 370
= 10073 10074
imp 10075 89
all 10076
imp 10077 89
imp 10078 89
all 10079
imp 10080 89
+ 285 163
+ 17 370
= 10082 10083
imp 10084 89
all 10085
imp 10086 89
imp 10087 89
all 10088
imp 10089 89
= 10073 10083
imp 10091 89
all 10092
imp 10093 89
imp 10094 89
all 10095
imp 10096 89
imp 10090 10097
imp 10081 10098
+ 285 1822
= 10100 1833
imp 10101 89
all 10102
imp 10103 89
imp 10104 89
all 10105
imp 10106 89
= 10100 1824
imp 10108 89
all 10109
imp 10110 89
imp 10111 89
all 10112
imp 10113 89
imp 1831 10114
imp 10107 10115
all 10116
spec 1820 1 2880
spec 1819 5 10118
spec 10117 17 10119
spec 10099 0 10120
+ 127 70
= 10057 10122
imp 10123 89
all 10124
imp 10125 89
imp 10126 89
all 10127
imp 10128 89
= 1778 10074
imp 10130 89
all 10131
imp 10132 89
imp 10133 89
all 10134
imp 10135 89
imp 10090 10136
spec 1843 1 2880
spec 1842 17 10138
spec 10137 5 10139
= 70 285
imp 10141 89
all 10142
imp 10143 89
+ 285 6265
+ 17 1600
= 10145 10146
imp 10147 89
all 10148
imp 10149 89
imp 10150 89
all 10151
imp 10152 89
imp 10153 10090
imp 10144 10154
= 370 621
imp 10156 89
all 10157
imp 10158 89
+ 127 5615
+ 17 2188
= 10160 10161
imp 10162 89
all 10163
imp 10164 89
imp 10165 89
all 10166
imp 10167 89
imp 10168 1831
imp 10159 10169
all 10170
spec 1853 1 2880
spec 1852 127 10172
spec 10171 17 10173
spec 10155 5 10174
mp 1863 2880 2880
intro 10176
intro 10177
mp 1865 2880 10178
intro 10179
dne 10180
mp 606 2880 2880
intro 10182
intro 10183
mp 1862 10181 10184
intro 10185
dne 10186
mp 606 10175 10187
mp 1799 10188 2880
mp 10129 10140 10189
mp 10072 10121 10190
spec 1856 1 2880
spec 1855 17 10192
mp 525 2880 2880
intro 10194
intro 10195
mp 1865 2880 10196
intro 10197
dne 10198
mp 525 10193 10199
mp 10064 10191 10200
mp 10054 10056 10201
mp 397 2880 10202
mp 606 2880 10187
imp 2024 525
imp 481 10205
all 10206
imp 10207 89
imp 10144 10208
imp 10209 89
imp 10210 89
imp 8427 10211
mp 10210 2880 2880
intro 10213
intro 10214
mp 10212 2880 10215
intro 10216
dne 10217
mp 10207 2880 2880
intro 10219
intro 10220
mp 10209 10218 10221
intro 10222
dne 10223
spec 10206 1 10224
+ 285 69
= 10226 10047
imp 10227 89
all 10228
imp 10229 89
imp 10230 89
all 10231
imp 10232 89
spec 1787 127 10055
= 10226 10065
imp 10235 89
all 10236
imp 10237 89
imp 10238 89
all 10239
imp 10240 89
+ 621 163
= 10242 10074
imp 10243 89
all 10244
imp 10245 89
imp 10246 89
all 10247
imp 10248 89
= 10242 10083
imp 10250 89
all 10251
imp 10252 89
imp 10253 89
all 10254
imp 10255 89
imp 10090 10256
imp 10249 10257
+ 628 1822
= 10259 1833
imp 10260 89
all 10261
imp 10262 89
imp 10263 89
all 10264
imp 10265 89
= 10259 1824
imp 10267 89
all 10268
imp 10269 89
imp 10270 89
all 10271
imp 10272 89
imp 1831 10273
imp 10266 10274
all 10275
spec 1819 127 10118
spec 10276 17 10277
spec 10258 0 10278
+ 285 70
= 10057 10280
imp 10281 89
all 10282
imp 10283 89
imp 10284 89
all 10285
imp 10286 89
spec 10137 127 10139
= 70 621
imp 10289 89
all 10290
imp 10291 89
= 9189 10161
imp 10293 89
all 10294
imp 10295 89
imp 10296 89
all 10297
imp 10298 89
imp 10299 10090
imp 10292 10300
= 370 628
imp 10302 89
all 10303
imp 10304 89
+ 127 5629
+ 17 4598
= 10306 10307
imp 10308 89
all 10309
imp 10310 89
imp 10311 89
all 10312
imp 10313 89
imp 10314 1831
imp 10305 10315
all 10316
spec 1852 142 10172
spec 10317 17 10318
spec 10301 127 10319
mp 481 10320 2880
+ 142 1600
= 10145 10322
imp 10323 89
all 10324
imp 10325 89
imp 10326 89
all 10327
imp 10328 89
+ 621 5615
= 10330 10161
imp 10331 89
all 10332
imp 10333 89
imp 10334 89
all 10335
imp 10336 89
+ 17 5615
+ 621 2188
= 10338 10339
imp 10340 89
all 10341
imp 10342 89
imp 10343 89
all 10344
imp 10345 89
imp 10337 10346
+ 17 5629
= 10348 9210
imp 10349 89
all 10350
imp 10351 89
imp 10352 89
all 10353
imp 10354 89
imp 10314 10355
all 10356
spec 1843 142 2880
spec 10357 127 10358
spec 10347 17 10359
mp 10329 10360 2880
mp 9186 10321 10361
mp 10287 10288 10362
mp 10241 10279 10363
mp 525 10193 2880
mp 10064 10364 10365
mp 10233 10234 10366
mp 606 10225 10367
mp 481 10368 2880
intro 10369
intro 10370
gen 10371
mp 1868 10204 10372
intro 10373
mp 1871 10203 10374
intro 10375
intro 10376
intro 10377
gen 10378
gen 10379
gen 10380
gen 10381
mp 1880 10045 10382
intro 10383
+ 0 1006
= 1823 10385
imp 10386 89
all 10387
imp 10388 89
imp 10389 89
all 10390
imp 10391 89
+ 17 9327
= 10393 1779
imp 10394 89
all 10395
imp 10396 89
spec 10390 0 2880
+ 5 4985
= 10399 10047
spec 10395 1 2880
= 10393 1
+ 0 163
= 1 10403
= 10403 1
+ 0 1459
spec 3 1459 2880
= 10403 2
refl 10047
law 10409
subst 10408 70 1459 8415 10410
subst 10405 10406 1459 10407 10411
subst 10404 10047 1459 10412 10410
subst 4978 1459 10047 10413 8415
subst 1931 70 10047 10414 4994
+ 5 0
add0 5
law 10417
= 10393 25
refl 10399
law 10420
subst 10419 4985 0 4987 10421
subst 10402 10416 5 10418 10422
subst 10402 5 10047 10415 10423
mp 10400 10401 10424
intro 10425
mp 10397 10398 10426
intro 10427
mp 10392 2880 10428
intro 10429
gen 10430
mp 1059 2880 10431
intro 10432
dne 10433
intro 10434
gen 10435
gen 10436
mp 1857 10384 10437
intro 10438
+ 127 1600
= 9178 10440
imp 10441 89
all 10442
imp 10443 89
imp 10444 89
all 10445
imp 10446 89
+ 142 2188
= 9189 10448
imp 10449 89
all 10450
imp 10451 89
imp 10452 89
all 10453
imp 10454 89
+ 621 5629
+ 285 4598
= 10456 10457
imp 10458 89
all 10459
imp 10460 89
imp 10461 89
all 10462
imp 10463 89
* 628 462
+ 285 10465
= 10466 10448
imp 10467 89
all 10468
imp 10469 89
spec 10462 69 2880
* 621 69
+ 142 10472
* 621 70
+ 127 10474
= 10473 10475
spec 10468 70 2880
= 10466 1
* 8634 5
+ 142 10479
* 628 127
* 10481 17
+ 285 10482
= 10483 1
+ 285 8634
= 10485 1
= 9178 1
+ 127 8635
* 10481 5
+ 142 10489
= 10490 1
* 17 621
* 1 10492
+ 10493 127
* 628 163
+ 142 10495
= 1 10496
= 10496 1
+ 127 10493
= 143 9830
spec 15 127 2880
spec 10500 10493 10501
= 10496 143
= 10495 1
* 621 1459
* 628 7749
= 10506 1
* 1 8634
* 5 10481
= 10509 59
spec 5756 17 5757
refl 10508
law 10512
subst 10510 8634 10492 10511 10513
* 5753 17
* 862 1
* 5 2188
= 10516 10517
spec 85 621 7779
spec 10518 17 10519
* 1600 17
* 5615 127
= 10522 1171
refl 10521
law 10524
subst 10523 1600 5753 5758 10525
= 1 10522
* 5615 1
* 628 59
= 10528 10529
* 5629 1
* 794 59
= 10531 10532
all 10533
spec 86 621 2880
spec 10534 1 10535
spec 10530 17 10536
subst 10527 10521 10505 10537 10525
subst 10507 10521 10515 10526 10538
subst 10507 10515 10508 10520 10539
subst 10507 10508 10493 10514 10540
= 10495 2188
refl 10474
law 10543
subst 10542 70 1459 8415 10544
subst 10504 10505 10493 10541 10545
refl 10475
law 10547
subst 10503 10474 10493 10546 10548
subst 10498 10499 10494 10502 10549
subst 10497 10475 10494 10550 10548
= 10490 143
= 10489 1
* 10492 1
* 127 628
* 10555 5
= 10556 1
* 17 5753
* 127 862
= 10559 1
* 1459 621
spec 8788 621 8789
* 70 621
* 163 628
= 10564 5755
refl 10563
law 10566
subst 10565 70 1459 8415 10567
= 1 10564
spec 7795 621 8800
subst 10569 10563 10558 10570 10567
subst 10560 10563 10561 10568 10571
subst 10560 10561 10493 10562 10572
* 17 1600
* 127 5615
= 10575 370
refl 10574
law 10577
subst 10576 1600 5753 5758 10578
* 10555 1
* 127 2188
= 10580 10581
spec 8798 621 8799
spec 10582 1 10583
subst 10557 10574 10558 10579 10584
subst 10557 10558 10493 10573 10585
= 10489 64
refl 8635
law 10588
subst 10587 8634 10492 10511 10589
subst 10553 10554 10493 10586 10590
refl 10488
law 10592
subst 10552 8635 10493 10591 10593
subst 10491 10499 10494 10502 10594
subst 10491 10494 10475 10551 10595
+ 142 64
= 9178 10597
= 1 10481
refl 8634
law 10600
subst 10599 8634 285 2880 10601
refl 1792
law 10603
subst 10598 285 8634 10602 10604
subst 10487 10488 10475 10596 10605
subst 10486 1792 10475 10606 2880
+ 285 1459
= 10483 10608
refl 10480
law 10610
subst 10609 8634 285 2880 10611
subst 10484 1791 10475 10607 10612
* 5 10492
+ 10614 142
= 1 10483
+ 142 10614
= 1424 9833
spec 15 142 2880
spec 10618 10614 10619
= 10483 1424
= 10482 1
* 10492 5
* 10555 17
= 10624 1
* 17 1070
* 17 628
* 127 10627
= 10628 1
* 7775 621
= 8779 8805
spec 7796 17 7797
spec 10631 621 10632
* 69 621
* 462 628
= 10635 5755
refl 10634
law 10637
subst 10636 69 7775 8297 10638
= 1 10635
= 1316 8768
spec 8798 5 8799
spec 10641 621 10642
subst 10640 10634 10626 10643 10638
subst 10629 10634 10630 10639 10644
subst 10629 10630 10614 10633 10645
* 17 6265
* 628 17
* 127 10648
= 10649 370
spec 5756 5 5757
refl 10647
law 10652
subst 10650 6265 1070 10651 10653
spec 10582 5 10583
subst 10625 10647 10626 10654 10655
subst 10625 10626 10614 10646 10656
= 10482 1459
refl 10479
law 10659
subst 10658 8634 10492 10511 10660
subst 10622 10623 10614 10657 10661
subst 10621 10479 10614 10662 10611
subst 10484 10617 10615 10620 10663
subst 10616 10480 10615 10664 10611
= 10466 1424
= 10465 1
* 621 7775
* 628 2044
= 10669 1
* 5 8634
* 17 10481
= 10672 70
refl 10671
law 10674
subst 10673 8634 10492 10511 10675
* 1070 17
* 10627 1
* 17 2188
= 10678 10679
spec 7796 621 7797
spec 10680 17 10681
* 6265 17
* 10648 127
= 10684 1171
refl 10683
law 10686
subst 10685 6265 1070 10651 10687
= 1 10684
* 10648 1
* 628 70
= 10690 10691
spec 10534 5 10535
spec 10692 17 10693
subst 10689 10683 10668 10694 10687
subst 10670 10683 10677 10688 10695
subst 10670 10677 10671 10682 10696
subst 10670 10671 10614 10676 10697
= 10465 2188
refl 10472
law 10700
subst 10699 69 7775 8297 10701
subst 10667 10668 10614 10698 10702
refl 10473
law 10704
subst 10666 10472 10614 10703 10705
subst 10478 10617 10615 10620 10706
subst 10478 10615 10480 10665 10707
subst 10478 10480 10475 10613 10708
mp 10476 10477 10709
intro 10710
mp 10470 10471 10711
intro 10712
mp 10464 2880 10713
intro 10714
gen 10715
mp 1795 2880 10716
intro 10717
dne 10718
mp 10455 2880 10719
intro 10720
gen 10721
mp 1798 2880 10722
intro 10723
dne 10724
mp 10447 2880 10725
intro 10726
gen 10727
mp 1847 2880 10728
intro 10729
dne 10730
intro 10731
intro 10732
gen 10733
gen 10734
gen 10735
gen 10736
mp 1854 10439 10737
intro 10738
spec 9184 1 2880
= 1824 1823
spec 9172 5 2880
+ 142 8627
= 1 10743
refl 1823
law 10745
subst 10744 1823 1824 2880 10746
mp 10741 10742 10747
intro 10748
mp 9174 10740 10749
intro 10750
mp 9186 2880 10751
intro 10752
gen 10753
mp 1827 2880 10754
intro 10755
dne 10756
mp 9177 2880 10757
intro 10758
gen 10759
mp 1830 2880 10760
intro 10761
dne 10762
intro 10763
gen 10764
gen 10765
gen 10766
mp 1844 10739 10767
intro 10768
= 10145 10440
imp 10770 89
all 10771
imp 10772 89
imp 10773 89
all 10774
imp 10775 89
= 10330 10448
imp 10777 89
all 10778
imp 10779 89
imp 10780 89
all 10781
imp 10782 89
+ 628 5629
= 10784 10457
imp 10785 89
all 10786
imp 10787 89
imp 10788 89
all 10789
imp 10790 89
+ 794 5658
+ 621 2553
= 10792 10793
imp 10794 89
all 10795
imp 10796 89
imp 10797 89
all 10798
imp 10799 89
* 794 148
+ 628 10801
= 10802 10457
imp 10803 89
all 10804
imp 10805 89
spec 10798 150 2880
* 628 150
+ 621 10808
* 628 25
+ 142 10810
= 10809 10811
spec 10804 25 2880
= 10802 1
+ 621 10481
+ 10815 5615
* 794 142
+ 628 10817
+ 10818 5710
= 10819 1
+ 285 10648
+ 10821 5615
+ 621 6298
+ 10823 5710
= 10824 1
+ 9189 10648
+ 621 5710
+ 10827 6298
= 10828 1
+ 10448 10648
+ 285 5629
+ 10831 6298
= 10832 1
+ 10627 142
+ 5755 10834
* 794 150
+ 285 10836
= 1 10837
= 10837 1
+ 5755 10627
+ 142 10840
* 127 794
+ 1141 10842
+ 285 10843
= 10844 1
+ 142 10627
+ 5755 10846
+ 285 10842
+ 1141 10848
+ 1141 1
= 10849 10850
spec 10618 10627 10619
refl 10847
law 10853
subst 10851 10846 10834 10852 10854
+ 285 10850
+ 1141 1424
= 10856 10857
+ 621 8
+ 5 1549
= 10859 10860
all 10861
spec 34 142 2880
spec 10862 5755 10863
spec 10858 10627 10864
subst 10845 10847 10835 10855 10865
= 10837 1424
= 10836 1
* 628 42
+ 5 127
* 794 10870
= 10871 1
+ 2188 10648
+ 5629 6298
= 10874 1
+ 5755 10648
+ 1141 6298
= 10877 10850
* 1 794
= 4598 10879
spec 66 628 2880
spec 10880 17 10881
refl 10876
law 10883
subst 10878 10648 10627 10882 10884
+ 1 6298
= 10874 10886
spec 10880 1 10881
refl 10873
law 10889
subst 10887 2188 5755 10888 10890
subst 10875 10876 10840 10885 10891
* 794 8
+ 5629 4598
= 10893 10894
* 827 8
+ 5658 2553
= 10896 10897
all 10898
spec 74 628 2880
spec 10899 1 10900
spec 10895 17 10901
subst 10872 10873 10840 10892 10902
= 10836 4598
+ 1 127
= 128 10905
spec 15 17 2880
spec 10906 1 10907
refl 10810
law 10909
subst 10904 25 42 10908 10910
subst 10868 10869 10840 10903 10911
refl 10811
law 10913
subst 10867 10810 10840 10912 10914
subst 10839 10841 10835 10866 10915
subst 10838 10811 10835 10916 10914
+ 5755 142
+ 10918 10627
+ 1141 285
+ 10920 10842
= 10921 1
+ 10920 1
= 10923 10857
* 17 827
+ 10925 5
+ 10926 1
+ 10925 8
= 10927 10928
all 10929
spec 23 5755 2880
spec 10930 142 10931
spec 10924 10627 10932
subst 10922 10847 10835 10855 10933
+ 10918 10648
+ 10920 6298
= 10936 10923
refl 10935
law 10938
subst 10937 10648 10627 10882 10939
= 10832 10886
= 10831 1
+ 142 5755
spec 10618 5755 10619
= 10831 1424
refl 10448
law 10946
subst 10945 2188 5755 10888 10947
subst 10942 10943 10918 10944 10948
refl 10830
law 10950
subst 10941 10448 10918 10949 10951
subst 10833 10935 10919 10940 10952
subst 10833 10919 10835 10934 10953
subst 10833 10835 10811 10917 10954
= 10828 10886
refl 10826
law 10957
subst 10956 9189 10448 2880 10958
subst 10829 10830 10811 10955 10959
+ 10627 285
+ 862 10961
= 1 10828
+ 862 285
+ 10964 10627
* 17 794
+ 10966 621
+ 10967 10842
= 10968 1
+ 285 10627
+ 862 10970
+ 621 10842
+ 10966 10972
+ 10966 1
= 10973 10974
+ 1 621
= 1549 10976
spec 15 285 2880
spec 10977 10627 10978
refl 10971
law 10980
subst 10975 10970 10961 10979 10981
+ 10967 1
+ 10966 1549
= 10983 10984
* 127 827
+ 10986 5
+ 10987 1
+ 10986 8
= 10988 10989
all 10990
spec 23 862 2880
spec 10991 285 10992
spec 10985 10627 10993
subst 10969 10971 10962 10982 10994
+ 10964 10648
+ 10967 6298
= 10997 10983
refl 10996
law 10999
subst 10998 10648 10627 10882 11000
= 10827 1
+ 285 862
spec 10977 862 10978
= 10827 1549
spec 10880 5 10881
refl 9189
law 11007
subst 11005 5615 862 11006 11008
subst 11002 11003 10964 11004 11009
subst 10956 9189 10964 11010 10958
subst 10829 10996 10965 11001 11011
subst 10829 10965 10962 10995 11012
subst 10963 10826 10962 11013 10958
+ 10961 862
+ 10842 621
+ 11016 10966
= 11017 1
+ 10627 10964
+ 10842 10974
+ 10842 1
+ 10966 11021
= 11020 11022
* 142 827
+ 11024 8
+ 11024 1
+ 5 11026
= 11025 11027
all 11028
spec 34 10627 2880
spec 11029 862 11030
spec 11023 285 11031
+ 10627 11003
+ 621 10966
+ 10842 11034
= 11035 11021
refl 11033
law 11037
subst 11036 11003 10964 11004 11038
+ 11016 1
+ 10842 1549
= 11040 11041
+ 11024 5
+ 11043 1
= 11044 11025
all 11045
spec 23 10627 2880
spec 11046 285 11047
spec 11042 862 11048
subst 11018 11033 11019 11039 11049
subst 11018 11019 10962 11032 11050
+ 10961 5615
+ 11016 5710
= 11053 11040
refl 11052
law 11055
subst 11054 5615 862 11006 11056
+ 1 5710
= 10824 11058
= 10823 1
= 10823 1549
refl 10821
law 11062
subst 11061 10648 10627 10882 11063
subst 11060 10970 10961 10979 11064
refl 10822
law 11066
subst 11059 10821 10961 11065 11067
subst 10825 11052 11015 11057 11068
subst 10825 11015 10962 11051 11069
subst 10825 10962 10826 11014 11070
subst 10825 10826 10811 10960 11071
= 10819 11058
refl 10816
law 11074
subst 11073 10815 10821 2880 11075
subst 10820 10822 10811 11072 11076
+ 10555 621
+ 862 11078
= 1 10819
+ 11078 862
* 142 794
+ 11082 628
+ 11083 10966
= 11084 1
+ 862 621
+ 10555 11086
+ 11082 10974
+ 11082 1
+ 10966 11089
= 11088 11090
* 285 827
+ 11092 8
+ 11092 1
+ 5 11094
= 11093 11095
all 11096
spec 34 10555 2880
spec 11097 862 11098
spec 11091 621 11099
+ 621 862
+ 10555 11101
+ 628 10966
+ 11082 11103
= 11104 11089
+ 1 628
= 2143 11106
spec 15 621 2880
spec 11107 862 11108
refl 11102
law 11110
subst 11105 11101 11086 11109 11111
+ 11083 1
+ 11082 2143
= 11113 11114
+ 11092 5
+ 11116 1
= 11117 11093
all 11118
spec 23 10555 2880
spec 11119 621 11120
spec 11115 862 11121
subst 11085 11102 11087 11112 11122
subst 11085 11087 11079 11100 11123
+ 11078 5615
+ 11083 5710
= 11126 11113
refl 11125
law 11128
subst 11127 5615 862 11006 11129
= 10818 1
+ 621 10555
spec 11107 10555 11108
= 10818 2143
spec 10880 127 10881
refl 10815
law 11136
subst 11134 10481 10555 11135 11137
subst 11131 11132 11078 11133 11138
subst 11073 10815 11078 11139 11075
subst 10820 11125 11081 11130 11140
subst 10820 11081 11079 11124 11141
subst 11080 10816 11079 11142 11075
+ 862 10555
+ 621 11144
+ 10966 11082
+ 628 11146
= 11147 1
+ 862 11132
+ 628 11082
+ 10966 11150
= 11151 10974
refl 11149
law 11153
subst 11152 11132 11078 11133 11154
+ 628 10974
+ 10966 2143
= 11156 11157
+ 794 8
+ 5 4568
= 11159 11160
all 11161
spec 34 621 2880
spec 11162 862 11163
spec 11158 10555 11164
subst 11148 11149 11079 11155 11165
= 10802 2143
= 10801 1
* 628 10870
* 794 5156
= 11170 1
+ 5615 10481
+ 5710 10817
= 11173 1
+ 862 10481
+ 10966 10817
= 11176 10974
refl 11175
law 11178
subst 11177 10481 10555 11135 11179
+ 1 10817
= 11173 11181
refl 11172
law 11183
subst 11182 5615 862 11006 11184
subst 11174 11175 11144 11180 11185
* 794 25
+ 5710 4598
= 11187 11188
spec 10899 5 10900
spec 11189 127 11190
subst 11171 11172 11144 11186 11191
= 10801 4598
spec 10500 5 10501
refl 10808
law 11195
subst 11193 150 10870 11194 11196
subst 11168 11169 11144 11192 11197
refl 10809
law 11199
subst 11167 10808 11144 11198 11200
subst 10814 11145 11079 11166 11201
subst 10814 11079 10816 11143 11202
subst 10814 10816 10811 11077 11203
mp 10812 10813 11204
intro 11205
mp 10806 10807 11206
intro 11207
mp 10800 2880 11208
intro 11209
gen 11210
mp 10451 2880 11211
intro 11212
dne 11213
mp 10791 2880 11214
intro 11215
gen 11216
mp 10454 2880 11217
intro 11218
dne 11219
mp 10783 2880 11220
intro 11221
gen 11222
mp 1795 2880 11223
intro 11224
dne 11225
mp 10776 2880 11226
intro 11227
gen 11228
mp 1798 2880 11229
intro 11230
dne 11231
intro 11232
intro 11233
gen 11234
gen 11235
gen 11236
gen 11237
mp 1821 10769 11238
intro 11239
+ 127 161
= 1006 11241
imp 11242 89
all 11243
imp 11244 89
= 1006 161
imp 11246 89
all 11247
imp 11248 89
= 1363 5190
imp 11250 89
all 11251
imp 11252 89
= 1363 142
imp 11254 89
all 11255
imp 11256 89
imp 11253 11257
imp 1367 11258
= 1600 18
imp 11260 89
all 11261
imp 11262 89
= 1600 17
imp 11264 89
all 11265
imp 11266 89
imp 11263 11267
imp 1643 11268
all 11269
spec 1776 127 2880
spec 11270 17 11271
spec 11259 163 11272
= 163 163
spec 11247 5 2880
refl 163
law 11276
mp 11274 11275 11277
intro 11278
mp 11249 11273 11279
= 370 1778
spec 11243 1 2880
= 1822 1
= 1 11241
refl 1778
law 11285
subst 11284 1778 1779 2880 11286
+ 0 1822
= 1 11288
= 11288 1
+ 0 1171
spec 3 1171 2880
= 11288 2
refl 1779
law 11294
subst 11293 370 1171 7827 11295
subst 11290 11291 1171 11292 11296
subst 11289 1779 1171 11297 11295
subst 11283 1171 1779 11298 7827
subst 11283 1779 1778 11287 11299
mp 11281 11282 11300
intro 11301
mp 11245 11280 11302
mp 1848 2880 11303
intro 11304
gen 11305
mp 1782 2880 11306
intro 11307
dne 11308
mp 374 2880 11309
intro 11310
gen 11311
mp 1785 2880 11312
intro 11313
dne 11314
intro 11315
gen 11316
gen 11317
mp 1789 11240 11318
intro 11319
+ 5 17
= 370 11321
imp 11322 89
all 11323
imp 11324 89
= 1006 17
imp 11326 89
all 11327
imp 11328 89
= 1006 18
imp 11330 89
all 11331
imp 11332 89
imp 11333 1010
imp 11329 11334
= 1363 18
imp 11336 89
all 11337
imp 11338 89
imp 11339 1367
imp 1471 11340
all 11341
spec 1771 17 2880
spec 11342 1 11343
spec 11335 5 11344
mp 1064 11345 2880
spec 9441 1 9442
subst 1010 8 13 11347 2880
mp 11325 11346 11348
intro 11349
intro 11350
gen 11351
gen 11352
gen 11353
mp 1777 11320 11354
intro 11355
= 1006 1031
imp 11357 89
all 11358
= 1363 127
imp 11360 89
all 11361
imp 11362 89
+ 6520 1
= 11364 142
imp 11365 89
all 11366
imp 11367 89
spec 102 142 2880
subst 1643 0 17 10027 11369
intro 11370
= 128 0
imp 11372 89
all 11373
imp 11374 89
spec 1679 17 2880
+ 127 142
+ 11377 1
+ 0 142
= 11378 11379
imp 11380 89
all 11381
imp 11382 89
+ 5190 1
+ 0 5
= 11384 11385
imp 11386 89
all 11387
imp 11388 89
= 143 0
imp 11390 89
all 11391
imp 11392 89
imp 11389 11393
+ 584 1
= 11395 18
imp 11396 89
all 11397
imp 11398 89
imp 11399 3314
all 11400
spec 181 17 2880
spec 11401 0 11402
spec 11394 127 11403
= 11364 11379
imp 11405 89
all 11406
imp 11407 89
= 11378 6520
imp 11409 89
all 11410
imp 11411 89
+ 142 285
+ 11413 1
= 11414 6637
imp 11415 89
all 11416
imp 11417 89
+ 6637 1
= 11419 5
imp 11420 89
all 11421
imp 11422 89
= 11414 5
imp 11424 89
all 11425
imp 11426 89
imp 11423 11427
imp 11418 11428
+ 0 127
+ 285 621
+ 11431 1
= 11432 17
imp 11433 89
all 11434
imp 11435 89
= 11432 5
imp 11437 89
all 11438
imp 11439 89
imp 123 11440
imp 11436 11441
all 11442
+ 17 127
spec 140 11444 2880
spec 11443 1031 11445
spec 11429 11430 11446
= 11444 1031
= 11377 1
imp 11449 11427
spec 125 11444 2880
spec 11450 1031 11451
spec 10500 17 10501
refl 1031
law 11454
subst 6521 1031 11444 11453 11455
mp 11448 11452 11456
mp 11412 11447 11457
= 143 11379
imp 11459 89
all 11460
imp 11461 89
= 11419 285
imp 11463 89
all 11464
imp 11465 89
imp 4950 11423
imp 11466 11467
+ 621 285
+ 11469 1
= 11470 17
imp 11471 89
all 11472
imp 11473 89
= 11470 5
imp 11475 89
all 11476
imp 11477 89
imp 123 11478
imp 11474 11479
all 11480
spec 140 1031 2880
spec 11481 127 11482
spec 11468 11430 11483
mp 11368 11484 2880
= 127 11430
imp 3117 4950
spec 125 127 2880
spec 11487 11430 11488
= 1 11379
spec 3 127 2880
refl 11430
law 11492
subst 11490 11430 127 11491 11493
mp 11486 11489 11494
mp 11462 11485 11495
mp 11408 11458 11496
mp 11383 11404 11497
mp 11375 11376 11498
mp 942 11371 11499
intro 11500
= 9563 142
imp 11502 89
all 11503
imp 11504 89
= 11364 1790
imp 11506 89
all 11507
imp 11508 89
= 11419 8634
imp 11510 89
all 11511
imp 11512 89
+ 8634 1
= 11514 5
imp 11515 89
all 11516
imp 11517 89
imp 11518 11423
imp 11513 11519
spec 11481 1006 11482
spec 11520 127 11521
= 1031 1006
= 6520 1
imp 11524 11423
spec 125 1031 2880
spec 11525 1006 11526
= 1 1790
refl 1006
law 11529
subst 11528 1006 1031 2880 11530
mp 11523 11527 11531
mp 11509 11522 11532
= 9370 142
imp 11534 89
all 11535
imp 11536 89
= 9563 8627
imp 11538 89
all 11539
imp 11540 89
= 11514 7590
imp 11542 89
all 11543
imp 11544 89
+ 7590 1
= 11546 5
imp 11547 89
all 11548
imp 11549 89
imp 11550 11518
imp 11545 11551
+ 10481 1
= 11553 17
imp 11554 89
all 11555
imp 11556 89
= 11553 5
imp 11558 89
all 11559
imp 11560 89
imp 123 11561
imp 11557 11562
all 11563
spec 140 1006 2880
spec 11564 1822 11565
spec 11552 127 11566
= 1424 285
imp 11568 89
all 11569
imp 11570 89
= 1549 621
imp 11572 89
all 11573
imp 11574 89
= 11514 6265
imp 11576 89
all 11577
imp 11578 89
imp 123 11579
imp 11575 11580
= 2143 628
imp 11582 89
all 11583
imp 11584 89
+ 10648 1
= 11586 5615
imp 11587 89
all 11588
imp 11589 89
imp 123 11590
imp 11585 11591
all 11592
= 4568 127
imp 11594 89
all 11595
imp 11596 89
= 5711 163
imp 11598 89
all 11599
imp 11600 89
imp 123 11601
imp 11597 11602
all 11603
all 11604
spec 172 142 2880
spec 11605 142 11606
spec 11593 1 11607
spec 11581 5 11608
spec 107 142 2880
mp 11571 11609 11610
imp 401 393
spec 221 5 2880
spec 11612 1 11613
mp 215 11614 2880
mp 219 11611 11615
mp 11541 11567 11616
= 1822 127
= 8627 1
imp 11619 11550
spec 125 1822 2880
spec 11620 127 11621
mp 11618 11622 2880
mp 11537 11617 11623
mp 11505 11533 11624
mp 11368 11501 11625
mp 11363 2880 11626
intro 11627
= 1600 142
imp 11629 89
all 11630
imp 11631 89
spec 11630 1 2880
= 9170 6520
+ 1 6265
= 11635 9830
= 6265 142
imp 11636 11637
+ 1 10648
= 11639 13
= 10648 5
imp 11640 11641
all 11642
spec 46 1363 2880
spec 11643 127 11644
spec 11638 142 11645
= 10145 1
+ 8627 1363
+ 7590 6265
= 11649 1
* 285 25
* 621 150
= 11652 1
= 11652 1600
refl 11651
law 11655
subst 11654 25 5 2880 11656
subst 11653 1790 6520 2880 11657
= 1 11652
* 621 128
+ 7590 1600
= 11660 11661
* 628 8
+ 5615 2188
= 11663 11664
all 11665
spec 74 285 2880
spec 11666 17 11667
spec 11662 1 11668
subst 11659 11651 11648 11669 11656
subst 11650 11651 6520 11658 11670
= 10145 11635
= 1 7590
refl 8627
law 11674
subst 11673 8627 142 2880 11675
refl 9170
law 11677
subst 11672 142 8627 11676 11678
subst 11647 11648 6520 11671 11679
mp 11634 11646 11680
mp 11360 11633 11681
intro 11682
mp 11632 2880 11683
intro 11684
gen 11685
mp 122 2880 11686
intro 11687
dne 11688
mp 11363 2880 11689
intro 11690
mp 215 11628 11691
intro 11692
dne 11693
mp 11363 2880 11694
intro 11695
gen 11696
mp 11359 2880 11697
intro 11698
dne 11699
mp 11329 2880 11700
intro 11701
gen 11702
mp 373 2880 11703
intro 11704
dne 11705
intro 11706
intro 11707
gen 11708
gen 11709
gen 11710
mp 1772 11356 11711
intro 11712
mp 1747 2880 2880
intro 11714
intro 11715
mp 1749 2880 11716
intro 11717
dne 11718
mp 397 2880 2880
intro 11720
intro 11721
mp 1746 11719 11722
intro 11723
dne 11724
mp 397 2880 11725
mp 1749 2880 10196
intro 11727
dne 11728
mp 525 2880 11729
imp 606 525
imp 481 11731
all 11732
imp 11733 89
imp 8309 11734
imp 11735 89
imp 11736 89
imp 8427 11737
mp 11736 2880 2880
intro 11739
intro 11740
mp 11738 2880 11741
intro 11742
dne 11743
mp 11733 2880 2880
intro 11745
intro 11746
mp 11735 11744 11747
intro 11748
dne 11749
spec 11732 1 11750
mp 606 11751 2880
mp 525 11752 2880
intro 11753
intro 11754
gen 11755
mp 1753 11730 11756
intro 11757
mp 1756 11726 11758
intro 11759
intro 11760
gen 11761
gen 11762
gen 11763
mp 1763 11713 11764
intro 11765
imp 1718 89
all 11767
imp 11768 89
imp 9367 89
all 11770
imp 11771 89
spec 11770 1 2880
imp 1889 9367
imp 1930 9393
all 11775
imp 9488 9420
all 11777
all 11778
spec 1722 127 2880
spec 11779 17 11780
spec 11776 5 11781
spec 11774 1 11782
mp 1695 11783 2880
mp 1718 11773 11784
intro 11785
mp 11772 2880 11786
intro 11787
gen 11788
mp 1697 2880 11789
intro 11790
dne 11791
mp 11769 2880 11792
intro 11793
gen 11794
mp 1700 9937 11795
intro 11796
dne 11797
mp 1739 2880 11798
intro 11799
= 5 5
imp 206 11801
+ 59 17
= 11803 17
imp 11804 89
all 11805
imp 11806 89
imp 11807 89
imp 201 11808
imp 11809 89
imp 361 11810
imp 11811 89
imp 11802 11812
imp 11813 89
spec 1737 5 2880
intro 4892
mp 11802 2880 11816
mp 11811 11817 9996
intro 11818
mp 11814 11815 11819
intro 11820
mp 1739 2880 11821
intro 11822
mp 207 11800 11823
intro 11824
dne 11825
gen 11826
gen 11827
mp 1741 11766 11828
intro 11829
mp 1706 2880 10031
mp 532 2880 10024
spec 1709 5 2880
mp 1694 2880 9503
intro 11834
dne 11835
mp 1692 11833 11836
intro 11837
mp 1711 11832 11838
intro 11839
intro 11840
mp 1715 11831 11841
intro 11842
intro 11843
gen 11844
gen 11845
gen 11846
gen 11847
mp 1723 11830 11848
intro 11849
spec 451 1 2880
mp 361 11851 2880
imp 2425 89
all 11853
imp 11854 89
imp 9301 89
all 11856
imp 11857 89
subst 1668 5 208 2880 4892
= 7 183
imp 11860 89
all 11861
imp 11862 89
+ 9735 5
= 11864 142
imp 11865 89
all 11866
imp 11867 89
imp 11868 89
imp 11863 11869
imp 11870 89
imp 11871 89
all 11872
spec 429 1 2880
spec 428 17 11874
+ 9747 1
= 11876 285
imp 11877 89
imp 8953 11878
imp 11879 89
imp 11880 89
all 11881
imp 11882 89
imp 11883 89
all 11884
imp 11885 89
= 7 667
imp 11887 89
all 11888
imp 11889 89
+ 672 1
= 11891 621
imp 11892 89
imp 11890 11893
imp 11894 89
imp 11895 89
all 11896
imp 11897 89
imp 11898 89
all 11899
imp 11900 89
spec 11899 1 2880
imp 690 11866
imp 11903 89
spec 11881 5 2880
mp 690 2880 2880
mp 11865 11906 2880
intro 11907
mp 11904 11905 11908
intro 11909
mp 11883 11902 11910
intro 11911
mp 11901 2880 11912
intro 11913
gen 11914
mp 11867 2880 11915
intro 11916
dne 11917
intro 11918
mp 11868 2880 2880
intro 11920
intro 11921
mp 11870 2880 11922
intro 11923
dne 11924
mp 11868 11919 11925
intro 11926
mp 11863 2880 2880
intro 11928
intro 11929
mp 11870 2880 11930
intro 11931
dne 11932
mp 11863 11927 11933
intro 11934
mp 11871 11935 2880
mp 11886 2880 11936
intro 11937
gen 11938
mp 11873 11875 11939
intro 11940
dne 11941
subst 11858 208 5 11859 11942
mp 11855 2880 11943
intro 11944
gen 11945
mp 211 11852 11946
intro 11947
dne 11948
intro 11949
gen 11950
gen 11951
mp 1704 11850 11952
intro 11953
mp 102 2880 8743
spec 92 1 2880
mp 92 2880 11956
intro 2880
intro 11958
gen 11959
mp 1683 11957 11960
intro 11961
mp 1686 11955 11962
intro 11963
gen 11964
mp 1690 11954 11965
intro 11966
spec 229 1 2880
spec 228 0 11968
mp 1678 11969 2880
mp 112 11970 4968
intro 11971
gen 11972
mp 1680 11967 11973
intro 11974
imp 2220 2182
imp 11976 89
imp 11977 89
all 11978
imp 11979 89
imp 11980 2196
imp 11981 89
imp 11982 89
imp 2345 11983
imp 11984 89
imp 11985 89
imp 2205 11986
imp 11987 89
imp 2147 1555
imp 2495 2166
all 11990
all 11991
imp 11992 2532
imp 11993 89
imp 11994 89
imp 265 11995
imp 11996 89
imp 11997 89
all 11998
imp 11999 89
imp 12000 89
all 12001
imp 12002 89
imp 12003 2347
imp 12004 89
imp 12005 89
all 12006
imp 12007 89
imp 12008 2355
imp 12009 89
imp 12010 89
imp 2465 12011
imp 12012 89
imp 12013 89
imp 11989 12014
imp 12015 89
= 17 142
imp 12016 12017
imp 11988 12018
imp 6709 7985
imp 12020 89
imp 12021 89
all 12022
imp 12023 89
= 4598 127
imp 12025 89
all 12026
imp 12027 89
imp 12028 89
imp 2636 12029
imp 4597 12030
imp 12031 89
imp 12024 12032
imp 12033 89
imp 12034 89
imp 6695 12035
imp 12036 89
imp 12037 89
imp 6694 12038
imp 12039 89
imp 4588 2630
imp 12041 89
imp 12042 89
all 12043
imp 12044 89
imp 2636 4603
imp 4597 12046
imp 12047 89
imp 12045 12048
imp 12049 89
imp 12050 89
imp 2748 12051
imp 12052 89
imp 12053 89
imp 4573 12054
imp 12055 89
imp 12056 1656
imp 12040 12057
all 12058
imp 4652 2591
imp 12060 89
imp 12061 89
all 12062
imp 12063 89
imp 12064 2600
imp 12065 89
imp 12066 89
imp 4308 12067
imp 12068 89
imp 12069 89
imp 4638 12070
imp 12071 89
imp 12072 5150
imp 6762 12073
all 12074
all 12075
imp 3035 1430
= 1171 827
imp 12078 89
imp 2903 12079
imp 12080 89
imp 12081 89
all 12082
imp 12083 89
= 2789 127
imp 12085 89
all 12086
imp 12087 89
imp 12088 89
imp 3058 12089
imp 2788 12090
imp 12091 89
imp 12084 12092
imp 12093 89
imp 12094 89
imp 12077 12095
imp 12096 89
imp 12097 89
imp 2889 12098
imp 12099 89
imp 2779 3052
imp 12101 89
imp 12102 89
all 12103
imp 12104 89
imp 12105 7944
imp 12106 89
imp 12107 89
imp 5336 12108
imp 12109 89
imp 12110 89
imp 2747 12111
imp 12112 89
imp 12113 1656
imp 12100 12114
all 12115
all 12116
all 12117
imp 2815 1430
imp 1372 2833
all 12120
all 12121
imp 12122 1392
imp 12123 89
imp 12124 89
imp 265 12125
imp 12126 89
imp 12127 89
all 12128
imp 12129 89
imp 12130 89
all 12131
imp 12132 89
imp 12133 1589
imp 12134 89
imp 12135 89
all 12136
imp 12137 89
= 2857 127
imp 12139 89
all 12140
imp 12141 89
imp 12142 89
imp 1599 12143
imp 2856 12144
imp 12145 89
imp 12138 12146
imp 12147 89
imp 12148 89
imp 1556 12149
imp 12150 89
imp 12151 89
imp 12119 12152
imp 12153 89
imp 2847 1634
imp 12155 89
imp 12156 89
all 12157
imp 12158 89
imp 1599 2862
imp 2856 12160
imp 12161 89
imp 12159 12162
imp 12163 89
imp 12164 89
imp 1618 12165
imp 12166 89
imp 12167 89
imp 2816 12168
imp 12169 89
imp 12170 1656
imp 12154 12171
all 12172
all 12173
all 12174
all 12175
spec 1663 285 2880
spec 12176 142 12177
spec 12118 5 12178
spec 12076 1 12179
spec 12059 127 12180
spec 12019 17 12181
mp 1655 12182 2880
mp 1616 12183 2880
mp 9340 2880 12184
intro 12185
gen 12186
mp 1666 2880 12187
intro 12188
dne 12189
intro 12190
gen 12191
intro 12192
gen 12193
gen 12194
gen 12195
gen 12196
mp 1675 11975 12197
intro 12198
imp 1553 89
= 8 285
imp 12201 89
all 12202
imp 12203 89
imp 12204 3117
imp 4950 12205
spec 229 127 2880
spec 12206 5 12207
imp 1587 2024
all 12209
imp 12210 1409
imp 1409 12210
imp 12212 89
imp 12211 12213
imp 1632 1633
all 12215
imp 2220 2346
all 12217
imp 12003 8648
all 12219
imp 12220 9703
imp 9703 12220
imp 12222 89
imp 12221 12223
imp 12224 89
imp 2230 12225
imp 12218 12226
imp 2142 12227
imp 2129 12228
imp 4588 2629
all 12230
imp 2983 4221
all 12232
all 12233
imp 12234 3003
imp 12235 89
imp 12236 89
imp 265 12237
imp 12238 89
imp 12239 89
all 12240
imp 12241 89
imp 12242 89
all 12243
imp 12244 89
imp 12245 2133
all 12246
= 1549 17
imp 12248 89
all 12249
imp 12250 89
imp 12247 12251
imp 12251 12247
imp 12253 89
imp 12252 12254
imp 12255 89
imp 4603 12256
imp 12231 12257
imp 2636 12258
imp 4597 12259
all 12260
imp 4652 994
all 12262
imp 3154 2512
all 12264
all 12265
imp 12266 3191
imp 12267 89
imp 12268 89
imp 265 12269
imp 12270 89
imp 12271 89
all 12272
imp 12273 89
imp 12274 89
all 12275
imp 12276 89
imp 12277 606
all 12278
= 2143 17
imp 12280 89
all 12281
imp 12282 89
imp 12279 12283
imp 12283 12279
imp 12285 89
imp 12284 12286
imp 12287 89
imp 2558 12288
imp 12263 12289
imp 1005 12290
imp 2552 12291
all 12292
all 12293
imp 2779 994
all 12295
imp 2903 606
all 12297
imp 12298 1409
imp 1409 12298
imp 12300 89
imp 12299 12301
imp 12302 89
imp 2794 12303
imp 12296 12304
imp 1005 12305
imp 2788 12306
all 12307
all 12308
all 12309
spec 1422 285 2880
spec 12310 127 12311
spec 12294 142 12312
spec 12261 5 12313
spec 12229 1 12314
= 2143 5
imp 12316 89
all 12317
imp 12318 89
imp 12319 89
imp 12320 2473
spec 351 285 2880
spec 12321 51 12322
mp 12200 12323 2880
mp 1598 12315 12324
mp 1599 12325 2880
imp 2363 12218
imp 12056 12231
all 12328
imp 4652 995
imp 12330 89
imp 12331 89
all 12332
imp 12333 89
imp 1005 2558
imp 2552 12335
imp 12336 89
imp 12334 12337
imp 12338 89
imp 12339 89
imp 943 12340
imp 12341 89
imp 12342 89
imp 4638 12343
imp 12344 89
imp 12345 12263
all 12346
all 12347
spec 1495 285 2880
spec 12348 142 12349
spec 12329 5 12350
spec 12327 1 12351
mp 1655 12352 2880
mp 12216 12326 12353
imp 2363 2354
imp 12056 12047
all 12356
imp 12345 12336
all 12358
all 12359
spec 1500 285 2880
spec 12360 142 12361
spec 12357 5 12362
spec 12355 1 12363
mp 1655 12364 2880
mp 1598 12365 12324
mp 1599 12366 2880
mp 1644 12354 12367
mp 12211 2880 2880
intro 12369
intro 12370
mp 12214 12368 12371
intro 12372
dne 12373
imp 12016 12220
imp 4588 2133
all 12376
imp 12056 12377
all 12378
imp 4652 606
all 12380
imp 12345 12381
all 12382
all 12383
spec 1507 285 2880
spec 12384 142 12385
spec 12379 127 12386
spec 12375 17 12387
mp 1616 12388 2880
mp 12210 12374 12389
mp 1409 12208 12390
imp 1632 2024
all 12392
imp 12393 3111
imp 3111 12393
imp 12395 89
imp 12394 12396
imp 1587 1588
all 12398
imp 12003 2346
all 12400
imp 2220 8648
all 12402
imp 12403 9699
imp 9699 12403
imp 12405 89
imp 12404 12406
imp 12407 89
imp 2230 12408
imp 12401 12409
imp 2142 12410
imp 2129 12411
imp 6709 2133
all 12413
imp 12414 1409
imp 1409 12414
imp 12416 89
imp 12415 12417
imp 12418 89
imp 4603 12419
imp 12231 12420
imp 2636 12421
imp 4597 12422
all 12423
imp 2543 606
all 12425
imp 12426 3314
imp 3314 12426
imp 12428 89
imp 12427 12429
imp 12430 89
imp 2558 12431
imp 12263 12432
imp 1005 12433
imp 2552 12434
all 12435
all 12436
spec 12310 5 12311
spec 12437 142 12438
spec 12424 127 12439
spec 12412 17 12440
mp 1598 12441 12324
mp 1599 12442 2880
imp 12016 12401
spec 12329 127 12350
spec 12444 17 12445
mp 1616 12446 2880
mp 12399 12443 12447
imp 12016 2354
spec 12357 127 12362
spec 12449 17 12450
mp 1616 12451 2880
mp 1598 12452 12324
mp 1599 12453 2880
mp 1605 12448 12454
mp 12394 2880 2880
intro 12456
intro 12457
mp 12397 12455 12458
intro 12459
dne 12460
imp 2363 12403
spec 12379 5 12386
spec 12462 1 12463
mp 1655 12464 2880
mp 12393 12461 12465
mp 3111 12391 12466
mp 1656 2880 12467
intro 12468
imp 1632 1517
imp 12470 89
imp 12471 89
all 12472
imp 12473 89
imp 1527 1644
imp 1598 12475
imp 12476 89
imp 12474 12477
imp 12478 89
imp 12479 89
imp 1515 12480
imp 12481 89
imp 12482 89
imp 1617 12483
imp 12484 89
imp 2220 1517
imp 12486 89
imp 12487 89
all 12488
imp 12489 89
imp 1527 2230
imp 2129 12491
imp 12492 89
imp 12490 12493
imp 12494 89
imp 12495 89
imp 6125 12496
imp 12497 89
imp 12498 89
imp 2205 12499
imp 12500 89
imp 12501 942
imp 4588 1517
imp 12503 89
imp 12504 89
all 12505
imp 12506 89
imp 1527 4603
imp 4597 12508
imp 12509 89
imp 12507 12510
imp 12511 89
imp 12512 89
imp 1515 12513
imp 12514 89
imp 12515 89
imp 4573 12516
imp 12517 89
imp 12518 940
all 12519
spec 1542 285 2880
spec 12520 5 12521
spec 12502 1 12522
imp 206 942
= 1459 5
imp 12525 89
imp 2220 12526
imp 12527 89
imp 12528 89
all 12529
imp 12530 89
imp 207 2193
imp 2129 12532
imp 12533 89
imp 12531 12534
imp 12535 89
imp 12536 89
imp 12524 12537
imp 12538 89
imp 12539 89
imp 2205 12540
imp 12541 89
subst 12542 142 0 2880 2880
mp 12485 12523 12543
subst 1668 5 0 12544 4892
imp 8737 89
imp 1587 12546
imp 12547 89
imp 12548 89
all 12549
imp 12550 89
imp 1527 1605
imp 1598 12552
imp 12553 89
imp 12551 12554
imp 12555 89
imp 12556 89
imp 5840 12557
imp 12558 89
imp 12559 89
imp 1554 12560
imp 12561 89
imp 12003 1517
imp 12563 89
imp 12564 89
all 12565
imp 12566 89
imp 12567 12493
imp 12568 89
imp 12569 89
imp 5909 12570
imp 12571 89
imp 12572 89
imp 11989 12573
imp 12574 89
imp 12575 1555
spec 12520 127 12521
spec 12576 17 12577
imp 206 1555
= 5077 5
imp 12580 89
imp 12003 12581
imp 12582 89
imp 12583 89
all 12584
imp 12585 89
= 2188 142
imp 12587 89
all 12588
imp 12589 89
imp 12590 89
imp 207 12591
imp 2129 12592
imp 12593 89
imp 12586 12594
imp 12595 89
imp 12596 89
imp 12579 12597
imp 12598 89
imp 12599 89
imp 11989 12600
imp 12601 89
subst 12602 142 0 2880 2880
mp 12562 12578 12603
subst 3117 0 5 12545 12604
mp 1656 2880 12605
intro 12606
mp 1599 12469 12607
intro 12608
dne 12609
mp 1656 2880 12610
intro 12611
imp 2363 2205
imp 12056 4573
all 12614
imp 12345 4638
all 12616
all 12617
spec 1547 285 2880
spec 12618 142 12619
spec 12615 5 12620
spec 12613 1 12621
mp 1655 12622 2880
mp 1553 12623 2880
subst 1668 5 0 12624 4892
imp 12016 11989
spec 12615 127 12620
spec 12626 17 12627
mp 1616 12628 2880
mp 1553 12629 2880
subst 3117 0 5 12625 12630
mp 1656 2880 12631
intro 12632
mp 12200 12612 12633
intro 12634
dne 12635
intro 12636
intro 12637
gen 12638
gen 12639
gen 12640
gen 12641
gen 12642
gen 12643
mp 1664 12199 12644
intro 12645
mp 939 2880 2880
intro 12647
mp 1013 2880 2880
intro 12649
intro 12650
mp 1015 2880 12651
intro 12652
dne 12653
mp 1013 12648 12654
intro 12655
mp 1000 2880 2880
intro 12657
intro 12658
mp 1015 2880 12659
intro 12660
dne 12661
mp 1000 12656 12662
intro 12663
mp 1016 2880 2880
intro 12665
intro 12666
mp 1018 2880 12667
intro 12668
dne 12669
mp 1016 12664 12670
intro 12671
mp 1018 2880 6397
intro 12673
dne 12674
mp 943 12672 12675
intro 12676
mp 1019 2880 2880
intro 12678
intro 12679
mp 1021 2880 12680
intro 12681
dne 12682
mp 1019 12677 12683
intro 12684
mp 941 2880 2880
intro 12686
intro 12687
mp 1021 2880 12688
intro 12689
dne 12690
mp 941 12685 12691
intro 12692
mp 1022 12693 2880
intro 12694
intro 12695
gen 12696
gen 12697
gen 12698
gen 12699
mp 1548 12646 12700
intro 12701
mp 1514 2880 4971
intro 12703
mp 1530 2880 2880
intro 12705
intro 12706
mp 1532 2880 12707
intro 12708
dne 12709
mp 1530 12704 12710
intro 12711
mp 1522 2880 2880
intro 12713
intro 12714
mp 1532 2880 12715
intro 12716
dne 12717
mp 1522 12712 12718
intro 12719
mp 1533 2880 2880
intro 12721
intro 12722
mp 1535 2880 12723
intro 12724
dne 12725
mp 1533 12720 12726
intro 12727
mp 1515 2880 2880
intro 12729
intro 12730
mp 1535 2880 12731
intro 12732
dne 12733
mp 1515 12728 12734
intro 12735
mp 1536 2880 2880
intro 12737
intro 12738
mp 1538 2880 12739
intro 12740
dne 12741
mp 1536 12736 12742
intro 12743
mp 1513 2880 2880
intro 12745
intro 12746
mp 1538 2880 12747
intro 12748
dne 12749
mp 1513 12744 12750
intro 12751
mp 1539 12752 2880
intro 12753
gen 12754
gen 12755
gen 12756
mp 1543 12702 12757
intro 12758
spec 604 5 2880
imp 1458 1460
imp 1616 12761
imp 12003 2182
imp 12763 89
imp 12764 89
all 12765
imp 12766 89
imp 12767 2196
imp 12768 89
imp 12769 89
imp 2465 12770
imp 12771 89
imp 12772 89
imp 11989 12773
imp 12774 89
imp 1587 1633
imp 12775 12776
all 12777
imp 6448 6711
imp 12779 89
imp 12780 89
all 12781
imp 12782 89
imp 12783 6724
imp 12784 89
imp 12785 89
imp 2614 12786
imp 12787 89
imp 12788 89
imp 6434 12789
imp 12790 89
imp 2381 2346
imp 12791 12792
all 12793
all 12794
imp 2628 1461
imp 12796 89
imp 12797 89
all 12798
imp 12799 89
= 2553 17
imp 12801 89
all 12802
imp 12803 89
imp 12804 89
imp 1467 12805
imp 2552 12806
imp 12807 89
imp 12800 12808
imp 12809 89
imp 12810 89
imp 1431 12811
imp 12812 89
imp 12813 89
imp 2612 12814
imp 12815 89
imp 4588 994
imp 12816 12817
all 12818
all 12819
all 12820
spec 1489 142 2880
spec 12821 127 12822
spec 12795 17 12823
spec 12778 5 12824
spec 12762 1 12825
mp 1483 12826 2880
mp 993 12827 2880
mp 994 12760 12828
intro 12829
intro 12830
gen 12831
intro 12832
gen 12833
gen 12834
gen 12835
gen 12836
mp 1508 12759 12837
intro 12838
mp 1004 2880 2880
mp 1005 12840 2880
intro 12841
mp 1013 12842 12654
intro 12843
mp 1000 12844 12662
intro 12845
mp 1016 12846 12670
intro 12847
mp 943 12848 12675
intro 12849
mp 1019 12850 12683
intro 12851
mp 941 12852 12691
intro 12853
mp 1022 12854 2880
intro 12855
intro 12856
intro 12857
gen 12858
gen 12859
gen 12860
gen 12861
mp 1501 12839 12862
intro 12863
intro 12828
gen 12865
intro 12866
gen 12867
gen 12868
gen 12869
gen 12870
mp 1496 12864 12871
intro 12872
= 7775 142
imp 1434 1296
imp 12875 89
imp 12876 89
imp 265 12877
imp 12878 89
imp 12879 89
all 12880
imp 12881 89
imp 12882 89
all 12883
imp 12884 89
= 323 1378
imp 12886 89
all 12887
imp 12888 89
+ 1383 142
= 17 12890
imp 12891 89
all 12892
imp 12893 89
imp 12894 89
imp 12889 12895
imp 12896 89
imp 12897 89
imp 1576 12898
imp 12899 89
imp 12900 89
imp 265 12901
imp 12902 89
imp 12903 89
all 12904
imp 12905 89
imp 12906 89
all 12907
imp 12908 89
imp 1587 119
imp 12909 12910
imp 11992 7639
imp 12912 89
imp 12913 89
imp 265 12914
imp 12915 89
imp 12916 89
all 12917
imp 12918 89
imp 12919 89
all 12920
imp 12921 89
imp 12003 119
imp 12922 12923
all 12924
imp 4577 1195
imp 12926 89
imp 12927 89
imp 265 12928
imp 12929 89
imp 12930 89
all 12931
imp 12932 89
imp 12933 89
all 12934
imp 12935 89
imp 4588 119
imp 12936 12937
all 12938
all 12939
spec 1211 285 2880
spec 12940 127 12941
spec 12925 1 12942
spec 12911 5 12943
mp 1458 12944 2880
mp 12885 12945 2880
subst 1588 1 5 12946 2880
intro 12947
mp 1460 2880 2880
intro 12949
intro 12950
mp 1462 2880 12951
intro 12952
dne 12953
mp 1460 12948 12954
intro 12955
mp 1458 2880 2880
intro 12957
intro 12958
mp 1462 2880 12959
intro 12960
dne 12961
mp 1458 12956 12962
intro 12963
mp 1463 12964 2880
mp 12874 2880 12965
intro 12966
gen 12967
mp 1465 2880 12968
intro 12969
dne 12970
intro 12971
mp 1474 2880 2880
intro 12973
intro 12974
mp 1476 2880 12975
intro 12976
dne 12977
mp 1474 12972 12978
intro 12979
mp 1466 2880 2880
intro 12981
intro 12982
mp 1476 2880 12983
intro 12984
dne 12985
mp 1466 12980 12986
intro 12987
mp 1477 2880 2880
intro 12989
intro 12990
mp 1479 2880 12991
intro 12992
dne 12993
mp 1477 12988 12994
intro 12995
mp 1431 2880 2880
intro 12997
intro 12998
mp 1479 2880 12999
intro 13000
dne 13001
mp 1431 12996 13002
intro 13003
mp 1480 2880 2880
intro 13005
intro 13006
mp 1482 2880 13007
intro 13008
dne 13009
mp 1480 13004 13010
intro 13011
mp 1429 2880 2880
intro 13013
intro 13014
mp 1482 2880 13015
intro 13016
dne 13017
mp 1429 13012 13018
intro 13019
mp 1483 13020 2880
intro 13021
intro 13022
gen 13023
gen 13024
gen 13025
gen 13026
gen 13027
mp 1490 12873 13028
intro 13029
imp 1360 89
all 13031
imp 787 1573
all 13033
all 13034
imp 13035 881
imp 13036 89
imp 13037 89
imp 265 13038
imp 13039 89
imp 13040 89
all 13041
imp 13042 89
imp 13043 89
all 13044
imp 13045 89
imp 13046 89
all 13047
imp 13048 89
spec 1055 142 2880
spec 13049 5 13050
imp 2495 1573
all 13052
all 13053
imp 13054 2532
imp 13055 89
imp 13056 89
imp 265 13057
imp 13058 89
imp 13059 89
all 13060
imp 13061 89
imp 13062 89
all 13063
imp 13064 89
imp 13065 89
all 13066
imp 787 2166
all 13068
all 13069
imp 13070 881
imp 13071 89
imp 13072 89
imp 265 13073
imp 13074 89
imp 13075 89
all 13076
imp 13077 89
imp 13078 89
all 13079
imp 13080 89
imp 13081 89
all 13082
imp 13083 89
spec 1055 285 2880
spec 13084 142 13085
= 10678 285
imp 13087 89
all 13088
imp 13089 89
= 2188 127
imp 13091 89
all 13092
imp 13093 89
= 10678 2044
imp 13095 89
all 13096
imp 13097 89
* 10842 1
= 13099 163
imp 13100 89
all 13101
imp 13102 89
imp 13103 4602
imp 1005 13104
* 161 1
= 13106 1822
imp 13107 89
all 13108
imp 13109 89
imp 13110 1060
imp 1467 13111
all 13112
spec 1324 5 2880
spec 13113 621 13114
spec 13105 17 13115
subst 8736 7775 142 2880 8741
subst 3319 7775 0 8739 13117
mp 1555 2880 13118
intro 13119
mp 2322 13116 13120
= 13099 5
imp 13122 89
all 13123
imp 13124 89
subst 13125 142 7775 13117 2880
mp 13098 13121 13126
mp 13094 2880 13127
intro 13128
= 10678 5
imp 13130 89
all 13131
imp 13132 89
= 13099 17
imp 13134 89
all 13135
imp 13136 89
imp 1060 13125
imp 13137 13138
* 11024 1
= 13140 17
imp 13141 89
all 13142
imp 13143 89
= 13140 5
imp 13145 89
all 13146
imp 13147 89
imp 1060 13148
imp 13144 13149
all 13150
spec 1068 1070 2880
spec 13151 1 13152
spec 13139 142 13153
= 184 2516
imp 13155 89
all 13156
imp 13157 89
imp 13158 1573
all 13159
all 13160
s 11024
+ 13162 1
s 893
* 13164 5
s 13165
= 13163 13166
imp 13167 89
all 13168
imp 13169 89
* 1 13166
+ 13171 11024
= 17 13172
imp 13173 89
all 13174
imp 13175 89
imp 13176 89
imp 13170 13177
imp 13178 89
imp 13179 89
imp 13161 13180
imp 13181 89
imp 13182 89
imp 265 13183
imp 13184 89
imp 13185 89
all 13186
imp 13187 89
imp 13188 89
all 13189
imp 13190 89
= 323 621
imp 13192 89
all 13193
imp 13194 89
= 9742 628
imp 13196 89
all 13197
imp 13198 89
= 184 2987
imp 13200 89
all 13201
imp 13202 89
imp 13203 2166
all 13204
all 13205
* 285 1330
s 13207
+ 13208 1
s 1376
* 13210 5
s 13211
= 13209 13212
imp 13213 89
all 13214
imp 13215 89
* 1 13212
+ 13217 13207
= 17 13218
imp 13219 89
all 13220
imp 13221 89
imp 13222 89
imp 13216 13223
imp 13224 89
imp 13225 89
imp 13206 13226
imp 13227 89
imp 13228 89
imp 265 13229
imp 13230 89
imp 13231 89
all 13232
imp 13233 89
imp 13234 89
all 13235
imp 13236 89
imp 2983 2166
all 13238
all 13239
imp 13240 3003
imp 13241 89
imp 13242 89
imp 265 13243
imp 13244 89
imp 13245 89
all 13246
imp 13247 89
imp 13248 89
all 13249
imp 13250 89
imp 13251 13125
imp 13237 13252
imp 13199 13253
= 9795 794
imp 13255 89
all 13256
imp 13257 89
= 184 3175
imp 13259 89
all 13260
imp 13261 89
imp 13262 4221
all 13263
all 13264
s 2516
* 13266 5
s 13267
= 323 13268
imp 13269 89
all 13270
imp 13271 89
* 1 13268
+ 13273 142
= 17 13274
imp 13275 89
all 13276
imp 13277 89
imp 13278 89
imp 13272 13279
imp 13280 89
imp 13281 89
imp 13265 13282
imp 13283 89
imp 13284 89
imp 265 13285
imp 13286 89
imp 13287 89
all 13288
imp 13289 89
imp 13290 89
all 13291
imp 13292 89
imp 4224 3191
imp 13294 89
imp 13295 89
imp 265 13296
imp 13297 89
imp 13298 89
all 13299
imp 13300 89
imp 13301 89
all 13302
imp 13303 89
imp 13304 1060
imp 13293 13305
imp 13258 13306
all 13307
= 9808 127
imp 13309 89
all 13310
imp 13311 89
= 184 3379
imp 13313 89
all 13314
imp 13315 89
imp 13316 2512
all 13317
all 13318
s 2987
* 13320 5
s 13321
= 323 13322
imp 13323 89
all 13324
imp 13325 89
* 1 13322
+ 13327 142
= 17 13328
imp 13329 89
all 13330
imp 13331 89
imp 13332 89
imp 13326 13333
imp 13334 89
imp 13335 89
imp 13319 13336
imp 13337 89
imp 13338 89
imp 265 13339
imp 13340 89
imp 13341 89
all 13342
imp 13343 89
imp 13344 89
all 13345
imp 13346 89
imp 4652 1060
imp 13347 13348
imp 13312 13349
all 13350
all 13351
imp 1277 2765
all 13353
all 13354
imp 13355 1296
imp 13356 89
imp 13357 89
imp 265 13358
imp 13359 89
imp 13360 89
all 13361
imp 13362 89
imp 13363 89
all 13364
imp 13365 89
imp 2779 1060
imp 13366 13367
imp 147 13368
all 13369
all 13370
all 13371
spec 1314 621 2880
spec 13372 412 13373
spec 13352 285 13374
spec 13308 1070 13375
spec 13254 1 13376
= 1549 142
imp 13378 89
all 13379
imp 13380 89
imp 13381 89
spec 12321 127 12322
mp 13382 13383 2880
mp 13195 13377 13384
imp 1277 1573
all 13386
all 13387
imp 13388 1296
imp 13389 89
imp 13390 89
imp 265 13391
imp 13392 89
imp 13393 89
all 13394
imp 13395 89
imp 13396 89
all 13397
imp 13398 89
* 127 1330
s 13400
+ 13401 1
= 13402 13212
imp 13403 89
all 13404
imp 13405 89
+ 13217 13400
= 17 13407
imp 13408 89
all 13409
imp 13410 89
imp 13411 89
imp 13406 13412
imp 13413 89
imp 13414 89
imp 13206 13415
imp 13416 89
imp 13417 89
imp 265 13418
imp 13419 89
imp 13420 89
all 13421
imp 13422 89
imp 13423 89
all 13424
imp 13425 89
imp 2180 13426
imp 787 4221
all 13428
all 13429
imp 13430 881
imp 13431 89
imp 13432 89
imp 265 13433
imp 13434 89
imp 13435 89
all 13436
imp 13437 89
imp 13438 89
all 13439
imp 13440 89
imp 897 4221
all 13442
all 13443
* 127 1557
s 13445
+ 13446 1
= 13447 906
imp 13448 89
all 13449
imp 13450 89
+ 911 13445
= 17 13452
imp 13453 89
all 13454
imp 13455 89
imp 13456 89
imp 13451 13457
imp 13458 89
imp 13459 89
imp 13444 13460
imp 13461 89
imp 13462 89
imp 265 13463
imp 13464 89
imp 13465 89
all 13466
imp 13467 89
imp 13468 89
all 13469
imp 13470 89
imp 13441 13471
all 13472
spec 934 621 2880
spec 13473 127 13474
spec 13427 5 13475
mp 13399 13476 2880
mp 13191 13385 13477
mp 13065 13478 2880
mp 13133 13154 13479
imp 13251 2024
spec 13481 1 2880
mp 13065 13482 2880
mp 481 13480 13483
mp 13090 13129 13484
intro 13485
imp 2180 1588
spec 13487 5 2880
mp 13399 13488 2880
mp 12874 13486 13489
mp 89 2880 13490
intro 13491
gen 13492
mp 13067 13086 13493
intro 13494
dne 13495
mp 89 2880 13496
intro 13497
gen 13498
mp 13032 13051 13499
intro 13500
dne 13501
intro 13502
dne 13503
intro 13504
mp 1410 2880 13505
imp 13388 1447
imp 13507 89
imp 13508 89
imp 265 13509
imp 13510 89
imp 13511 89
all 13512
imp 13513 89
imp 13514 89
all 13515
imp 13516 89
imp 13517 89
all 13518
spec 13084 17 13085
imp 1060 1010
imp 11329 13521
all 13522
spec 1068 5 2880
spec 13523 1 13524
spec 1066 142 13525
imp 13054 7639
imp 13527 89
imp 13528 89
imp 265 13529
imp 13530 89
imp 13531 89
all 13532
imp 13533 89
imp 13534 89
all 13535
imp 13536 89
= 2143 285
imp 13538 89
all 13539
imp 13540 89
= 9742 2989
imp 13542 89
all 13543
imp 13544 89
+ 2994 285
= 17 13546
imp 13547 89
all 13548
imp 13549 89
imp 13550 89
imp 13545 13551
imp 13552 89
imp 13553 89
imp 13240 13554
imp 13555 89
imp 13556 89
imp 265 13557
imp 13558 89
imp 13559 89
all 13560
imp 13561 89
imp 13562 89
all 13563
imp 13564 89
imp 2180 1064
imp 13565 13566
imp 13541 13567
= 4568 621
imp 13569 89
all 13570
imp 13571 89
= 323 3177
imp 13573 89
all 13574
imp 13575 89
+ 3182 142
= 17 13577
imp 13578 89
all 13579
imp 13580 89
imp 13581 89
imp 13576 13582
imp 13583 89
imp 13584 89
imp 4224 13585
imp 13586 89
imp 13587 89
imp 265 13588
imp 13589 89
imp 13590 89
all 13591
imp 13592 89
imp 13593 89
all 13594
imp 13595 89
imp 7626 2532
imp 13597 89
imp 13598 89
imp 265 13599
imp 13600 89
imp 13601 89
all 13602
imp 13603 89
imp 13604 89
all 13605
imp 13606 89
imp 13607 1060
imp 13596 13608
imp 13572 13609
all 13610
= 2486 127
imp 13612 89
all 13613
imp 13614 89
= 323 3381
imp 13616 89
all 13617
imp 13618 89
+ 3386 142
= 17 13620
imp 13621 89
all 13622
imp 13623 89
imp 13624 89
imp 13619 13625
imp 13626 89
imp 13627 89
imp 4252 13628
imp 13629 89
imp 13630 89
imp 265 13631
imp 13632 89
imp 13633 89
all 13634
imp 13635 89
imp 13636 89
all 13637
imp 13638 89
imp 13639 13348
imp 13615 13640
all 13641
all 13642
spec 13372 285 13373
spec 13643 127 13644
spec 13611 5 13645
spec 13568 1 13646
mp 13381 13647 2880
mp 13537 13648 2880
mp 13517 13649 2880
mp 1060 13526 13650
spec 479 17 2880
spec 13487 1 2880
mp 13517 13653 2880
mp 1460 13652 13654
intro 13655
mp 481 13651 13656
mp 10144 2880 13657
intro 13658
gen 13659
mp 13519 13520 13660
intro 13661
dne 13662
intro 13663
gen 13664
intro 13665
mp 1411 13506 13666
intro 13667
intro 13668
intro 13669
intro 13670
intro 13671
gen 13672
gen 13673
gen 13674
gen 13675
gen 13676
mp 1423 13030 13677
intro 13678
spec 372 1 2880
= 142 208
imp 13681 89
all 13682
spec 213 127 2880
mp 1467 13684 2880
= 163 17
* 163 208
= 13687 235
* 161 208
* 127 208
= 13689 13690
= 161 127
imp 13691 13692
* 1235 208
= 13694 236
= 1235 5
imp 13695 13696
all 13697
spec 244 163 2880
spec 13698 17 13699
spec 13693 1 13700
= 13106 370
* 161 285
= 13703 1
* 2244 17
= 13705 1
= 1363 5100
spec 66 142 2880
spec 13707 17 13708
subst 13706 161 2039 13709 2880
= 1 13705
* 8560 17
= 13712 1
* 142 2034
= 13714 1
* 7749 142
spec 7851 142 7852
= 13703 5100
spec 7811 5 7812
refl 8792
law 13720
subst 13718 163 7749 13719 13721
= 1 13703
* 142 70
= 13106 13724
spec 7838 5 7839
spec 13725 142 13726
subst 13723 8792 8783 13727 13721
subst 13715 8792 13716 13722 13728
subst 13715 13716 7771 13717 13729
* 142 8627
= 13731 1006
spec 13707 5 13708
refl 8806
law 13734
subst 13732 1822 7818 13733 13735
* 8560 1
* 142 1363
= 13737 13738
spec 7838 142 7839
spec 13739 5 13740
subst 13713 8806 8783 13736 13741
subst 13713 8783 7771 13730 13742
= 13705 1459
spec 13707 127 13708
refl 8766
law 13746
subst 13744 1916 7770 13745 13747
subst 13706 8780 7771 13743 13748
subst 13711 8766 7771 13749 13747
subst 13704 13716 7771 13717 13722
subst 13704 7771 8766 13750 13751
subst 13704 8766 2039 13710 13752
subst 13702 142 208 2880 13753
mp 13688 13701 13754
mp 13686 2880 13755
intro 13756
gen 13757
mp 13683 13685 13758
intro 13759
dne 13760
mp 1057 13680 13761
intro 13762
mp 374 2880 13763
intro 13764
gen 13765
mp 1319 2880 13766
intro 13767
dne 13768
intro 13769
intro 13770
gen 13771
gen 13772
gen 13773
mp 1325 13679 13774
intro 13775
spec 13084 1 13085
= 9742 1378
imp 13778 89
all 13779
imp 13780 89
+ 1383 285
= 17 13782
imp 13783 89
all 13784
imp 13785 89
imp 13786 89
imp 13781 13787
imp 13788 89
imp 13789 89
imp 1576 13790
imp 13791 89
imp 13792 89
imp 265 13793
imp 13794 89
imp 13795 89
all 13796
imp 13797 89
imp 13798 89
all 13799
imp 13800 89
= 7592 1378
imp 13802 89
all 13803
imp 13804 89
+ 1383 7590
= 17 13806
imp 13807 89
all 13808
imp 13809 89
imp 13810 89
imp 13805 13811
imp 13812 89
imp 13813 89
imp 1576 13814
imp 13815 89
imp 13816 89
imp 265 13817
imp 13818 89
imp 13819 89
all 13820
imp 13821 89
imp 13822 89
all 13823
imp 13824 89
* 628 142
s 13826
+ 13827 1
= 13828 2518
imp 13829 89
all 13830
imp 13831 89
+ 2523 13826
= 17 13833
imp 13834 89
all 13835
imp 13836 89
imp 13837 89
imp 13832 13838
imp 13839 89
imp 13840 89
imp 11992 13841
imp 13842 89
imp 13843 89
imp 265 13844
imp 13845 89
imp 13846 89
all 13847
imp 13848 89
imp 13849 89
all 13850
imp 13851 89
imp 12003 11283
imp 13852 13853
= 323 2989
imp 13855 89
all 13856
imp 13857 89
+ 2994 142
= 17 13859
imp 13860 89
all 13861
imp 13862 89
imp 13863 89
imp 13858 13864
imp 13865 89
imp 13866 89
imp 12234 13867
imp 13868 89
imp 13869 89
imp 265 13870
imp 13871 89
imp 13872 89
all 13873
imp 13874 89
imp 13875 89
all 13876
imp 13877 89
imp 12245 119
imp 13878 13879
all 13880
imp 4641 1195
imp 13882 89
imp 13883 89
imp 265 13884
imp 13885 89
imp 13886 89
all 13887
imp 13888 89
imp 13889 89
all 13890
imp 13891 89
imp 4652 119
imp 13892 13893
all 13894
all 13895
spec 1211 621 2880
spec 13896 142 13897
spec 13881 370 13898
spec 13854 17 13899
imp 620 2166
all 13901
all 13902
s 9747
= 13828 13904
imp 13905 89
all 13906
imp 13907 89
* 1 13904
+ 13909 13826
= 17 13910
imp 13911 89
all 13912
imp 13913 89
imp 13914 89
imp 13908 13915
imp 13916 89
imp 13917 89
imp 13903 13918
imp 13919 89
imp 13920 89
imp 265 13921
imp 13922 89
imp 13923 89
all 13924
imp 13925 89
imp 13926 89
all 13927
imp 13928 89
+ 1557 628
= 184 13930
imp 13931 89
all 13932
imp 13933 89
imp 13934 2166
all 13935
all 13936
s 10481
+ 13938 1
+ 827 285
s 13940
* 13941 5
s 13942
= 13939 13943
imp 13944 89
all 13945
imp 13946 89
* 1 13943
+ 13948 10481
= 17 13949
imp 13950 89
all 13951
imp 13952 89
imp 13953 89
imp 13947 13954
imp 13955 89
imp 13956 89
imp 13937 13957
imp 13958 89
imp 13959 89
imp 265 13960
imp 13961 89
imp 13962 89
all 13963
imp 13964 89
imp 13965 89
all 13966
imp 13967 89
imp 2381 13968
imp 7586 4221
all 13970
all 13971
s 6298
+ 13973 1
= 13974 7596
imp 13975 89
all 13976
imp 13977 89
+ 7601 6298
= 17 13979
imp 13980 89
all 13981
imp 13982 89
imp 13983 89
imp 13978 13984
imp 13985 89
imp 13986 89
imp 13972 13987
imp 13988 89
imp 13989 89
imp 265 13990
imp 13991 89
imp 13992 89
all 13993
imp 13994 89
imp 13995 89
all 13996
imp 13997 89
imp 13441 13998
all 13999
= 9795 2518
imp 14001 89
all 14002
imp 14003 89
+ 2523 621
= 17 14005
imp 14006 89
all 14007
imp 14008 89
imp 14009 89
imp 14004 14010
imp 14011 89
imp 14012 89
imp 13054 14013
imp 14014 89
imp 14015 89
imp 265 14016
imp 14017 89
imp 14018 89
all 14019
imp 14020 89
imp 14021 89
all 14022
imp 14023 89
imp 787 2512
all 14025
all 14026
imp 14027 881
imp 14028 89
imp 14029 89
imp 265 14030
imp 14031 89
imp 14032 89
all 14033
imp 14034 89
imp 14035 89
all 14036
imp 14037 89
imp 7669 2512
all 14039
all 14040
imp 14041 7690
imp 14042 89
imp 14043 89
imp 265 14044
imp 14045 89
imp 14046 89
all 14047
imp 14048 89
imp 14049 89
all 14050
imp 14051 89
imp 14038 14052
all 14053
all 14054
imp 13251 14055
imp 1231 2765
all 14057
all 14058
imp 14059 1255
imp 14060 89
imp 14061 89
imp 265 14062
imp 14063 89
imp 14064 89
all 14065
imp 14066 89
imp 14067 89
all 14068
imp 14069 89
imp 7581 14070
all 14071
all 14072
imp 13441 14073
all 14074
spec 1272 621 2880
spec 14075 285 14076
spec 14056 127 14077
mp 14024 14078 2880
spec 14000 5 14079
spec 13969 1 14080
mp 13046 14081 2880
subst 13929 584 142 2880 14082
mp 13825 13900 14083
mp 13801 14084 2880
= 370 370
= 1006 1822
imp 14087 89
spec 14088 1 2880
mp 14086 14089 8693
intro 14090
subst 1367 370 17 14085 14091
mp 1848 2880 14092
intro 14093
gen 14094
mp 13048 13777 14095
intro 14096
dne 14097
mp 374 2880 14098
intro 14099
gen 14100
mp 146 2880 14101
intro 14102
dne 14103
intro 14104
intro 14105
intro 14106
gen 14107
gen 14108
gen 14109
gen 14110
gen 14111
mp 1315 13776 14112
intro 14113
+ 794 893
= 184 14115
imp 14116 89
all 14117
imp 14118 89
imp 14119 963
all 14120
all 14121
+ 621 322
s 14123
* 14124 5
s 14125
= 1237 14126
imp 14127 89
all 14128
imp 14129 89
* 1 14126
+ 14131 1235
= 17 14132
imp 14133 89
all 14134
imp 14135 89
imp 14136 89
imp 14130 14137
imp 14138 89
imp 14139 89
imp 14122 14140
imp 14141 89
imp 14142 89
imp 265 14143
imp 14144 89
imp 14145 89
all 14146
imp 14147 89
imp 14148 89
all 14149
imp 14150 89
imp 5099 14151
all 14152
imp 1268 14153
all 14154
imp 269 1156
all 14156
all 14157
imp 14158 1101
imp 14159 89
imp 14160 89
imp 265 14161
imp 14162 89
imp 14163 89
all 14164
imp 14165 89
imp 14166 89
all 14167
imp 14168 89
+ 628 0
= 184 14170
imp 14171 89
all 14172
imp 14173 89
imp 14174 1156
all 14175
all 14176
+ 285 0
s 14178
* 14179 5
s 14180
= 7512 14181
imp 14182 89
all 14183
imp 14184 89
* 1 14181
+ 14186 1916
= 17 14187
imp 14188 89
all 14189
imp 14190 89
imp 14191 89
imp 14185 14192
imp 14193 89
imp 14194 89
imp 14177 14195
imp 14196 89
imp 14197 89
imp 265 14198
imp 14199 89
imp 14200 89
all 14201
imp 14202 89
imp 14203 89
all 14204
imp 14205 89
imp 14169 14206
all 14207
ind 1268
+ 794 0
= 184 14210
imp 14211 89
all 14212
imp 14213 89
imp 14214 963
all 14215
all 14216
+ 621 0
s 14218
* 14219 5
s 14220
= 769 14221
imp 14222 89
all 14223
imp 14224 89
* 1 14221
+ 14226 127
= 17 14227
imp 14228 89
all 14229
imp 14230 89
imp 14231 89
imp 14225 14232
imp 14233 89
imp 14234 89
imp 14217 14235
imp 14236 89
imp 14237 89
imp 265 14238
imp 14239 89
imp 14240 89
all 14241
imp 14242 89
imp 14243 89
all 14244
imp 14245 89
= 1 69
imp 269 963
all 14248
all 14249
imp 14250 1101
imp 14251 89
imp 14252 89
imp 265 14253
imp 14254 89
imp 14255 89
all 14256
imp 14257 89
imp 14258 89
all 14259
imp 14260 89
imp 14261 1113
spec 1115 127 2880
spec 14262 1 14263
mp 14169 14264 2880
subst 1047 1 51 14265 4464
spec 53 5 2880
subst 8896 51 1 14266 14267
refl 59
law 14269
subst 14247 59 5 14268 14270
imp 620 963
all 14272
all 14273
= 9742 13904
imp 14275 89
all 14276
imp 14277 89
+ 13909 285
= 17 14279
imp 14280 89
all 14281
imp 14282 89
imp 14283 89
imp 14278 14284
imp 14285 89
imp 14286 89
imp 14274 14287
imp 14288 89
imp 14289 89
imp 265 14290
imp 14291 89
imp 14292 89
all 14293
imp 14294 89
imp 14295 89
all 14296
imp 14297 89
+ 17 0
= 1 9331
add0 17
law 14301
refl 14299
law 14303
subst 14300 14299 17 14302 14304
subst 14298 17 14299 14305 2880
subst 14246 5 59 14271 14306
intro 14307
gen 14308
mp 14208 14209 14309
imp 5045 1346
all 14311
all 14312
imp 14313 5065
imp 14314 89
imp 14315 89
imp 265 14316
imp 14317 89
imp 14318 89
all 14319
imp 14320 89
imp 14321 89
all 14322
imp 14323 89
= 5 5753
imp 14325 89
imp 13517 14326
imp 14327 89
imp 14328 89
all 14329
imp 14330 89
imp 14324 14331
imp 897 1573
all 14333
all 14334
imp 14335 1129
imp 14336 89
imp 14337 89
imp 265 14338
imp 14339 89
imp 14340 89
all 14341
imp 14342 89
imp 14343 89
all 14344
imp 14345 89
= 5 5755
imp 14347 89
imp 2381 14348
imp 14349 89
imp 14350 89
all 14351
imp 14352 89
imp 14346 14353
all 14354
spec 1181 142 2880
spec 14355 5 14356
spec 14332 1 14357
mp 5099 14358 2880
+ 827 1376
= 184 14360
imp 14361 89
all 14362
imp 14363 89
imp 14364 1346
all 14365
all 14366
* 621 142
s 14368
+ 14369 1
+ 628 667
s 14371
* 14372 5
s 14373
= 14370 14374
imp 14375 89
all 14376
imp 14377 89
* 1 14374
+ 14379 14368
= 17 14380
imp 14381 89
all 14382
imp 14383 89
imp 14384 89
imp 14378 14385
imp 14386 89
imp 14387 89
imp 14367 14388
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
+ 1330 2516
= 184 14400
imp 14401 89
all 14402
imp 14403 89
imp 14404 1573
all 14405
all 14406
s 14115
* 14408 5
s 14409
= 769 14410
imp 14411 89
all 14412
imp 14413 89
* 1 14410
+ 14415 127
= 17 14416
imp 14417 89
all 14418
imp 14419 89
imp 14420 89
imp 14414 14421
imp 14422 89
imp 14423 89
imp 14407 14424
imp 14425 89
imp 14426 89
imp 265 14427
imp 14428 89
imp 14429 89
all 14430
imp 14431 89
imp 14432 89
all 14433
imp 14434 89
* 370 285
* 1822 621
= 14437 1
* 127 5100
* 142 1070
= 14440 1006
subst 1668 5 5100 2880 4892
refl 14439
law 14443
subst 14441 5100 5 14442 14444
* 1 901
= 1 14440
= 14440 1
* 1171 285
spec 7821 285 7822
= 14437 5753
refl 14436
law 14452
subst 14451 370 1171 7827 14453
= 1 14437
spec 7834 285 7840
subst 14455 14436 14439 14456 14453
subst 14448 14436 14449 14454 14457
subst 14448 14449 14446 14450 14458
subst 14447 14439 14446 14459 14444
subst 14438 14449 14446 14450 14454
subst 14438 14446 14439 14460 14461
subst 14438 14439 163 14445 14462
imp 620 1573
all 14464
all 14465
* 13826 827
s 14467
+ 14468 1
= 14469 13904
imp 14470 89
all 14471
imp 14472 89
+ 13909 14467
= 17 14474
imp 14475 89
all 14476
imp 14477 89
imp 14478 89
imp 14473 14479
imp 14480 89
imp 14481 89
imp 14466 14482
imp 14483 89
imp 14484 89
imp 265 14485
imp 14486 89
imp 14487 89
all 14488
imp 14489 89
imp 14490 89
all 14491
imp 14492 89
s 148
+ 142 183
+ 285 127
s 14496
= 14497 1
+ 51 5156
+ 285 412
= 1 14500
= 14500 1
+ 51 17
+ 142 14503
+ 51 127
+ 285 14505
= 14506 1
+ 51 148
+ 51 14496
= 14509 328
spec 10618 17 10619
refl 14508
law 14512
subst 14510 148 5156 14511 14513
+ 285 328
+ 51 1424
= 14515 14516
spec 10862 51 10863
spec 14517 17 14518
subst 14507 14508 14499 14514 14519
= 14500 1424
= 412 1
+ 17 51
spec 10906 51 10907
+ 127 51
= 1 14525
= 14525 1
s 14299
s 9331
= 14529 208
refl 14528
law 14531
subst 14530 14299 17 14302 14532
addS 17 0
law 14534
subst 14527 14528 183 14533 14535
refl 14523
law 14537
subst 14526 14523 183 14536 14538
subst 14522 14523 14503 14524 14539
refl 14495
law 14541
subst 14521 183 14503 14540 14542
subst 14502 14504 14499 14520 14543
subst 14501 14495 14499 14544 14542
+ 5156 51
+ 5151 51
= 14547 1
+ 51 142
+ 17 14549
+ 127 328
+ 51 128
= 14551 14552
+ 142 8
+ 5 143
= 14554 14555
all 14556
spec 34 17 2880
spec 14557 51 14558
spec 14553 142 14559
+ 142 51
+ 17 14561
+ 285 51
+ 127 14563
= 14564 128
spec 10618 51 10619
refl 14562
law 14567
subst 14565 14561 14549 14566 14568
+ 127 1424
= 5159 14570
= 11384 14554
all 14572
spec 23 17 2880
spec 14573 142 14574
spec 14571 51 14575
subst 14548 14562 14550 14569 14576
subst 14548 14550 14499 14560 14577
s 5156
= 1 14547
+ 5156 0
s 14581
+ 5151 0
s 14583
= 14584 208
add0 5156
law 14586
refl 14582
law 14588
subst 14585 14581 5156 14587 14589
addS 5156 0
law 14591
subst 14548 14582 14579 14590 14592
refl 14546
law 14594
subst 14580 14546 14579 14593 14595
= 14497 208
refl 14494
law 14598
subst 14597 148 5156 14511 14599
subst 14498 14579 14546 14596 14600
subst 14498 14546 14499 14578 14601
subst 14498 14499 14495 14545 14602
+ 827 628
= 184 14604
imp 14605 89
all 14606
imp 14607 89
imp 14608 1346
all 14609
all 14610
+ 628 285
s 14612
* 14613 5
s 14614
= 7592 14615
imp 14616 89
all 14617
imp 14618 89
* 1 14615
+ 14620 7590
= 17 14621
imp 14622 89
all 14623
imp 14624 89
imp 14625 89
imp 14619 14626
imp 14627 89
imp 14628 89
imp 14611 14629
imp 14630 89
imp 14631 89
imp 265 14632
imp 14633 89
imp 14634 89
all 14635
imp 14636 89
imp 14637 89
all 14638
imp 14639 89
+ 1330 794
= 184 14641
imp 14642 89
all 14643
imp 14644 89
imp 14645 1573
all 14646
all 14647
s 1227
* 14649 5
s 14650
= 769 14651
imp 14652 89
all 14653
imp 14654 89
* 1 14651
+ 14656 127
= 17 14657
imp 14658 89
all 14659
imp 14660 89
imp 14661 89
imp 14655 14662
imp 14663 89
imp 14664 89
imp 14648 14665
imp 14666 89
imp 14667 89
imp 265 14668
imp 14669 89
imp 14670 89
all 14671
imp 14672 89
imp 14673 89
all 14674
imp 14675 89
s 14641
= 184 14677
imp 14678 89
all 14679
imp 14680 89
imp 14681 1573
all 14682
all 14683
s 10986
+ 14685 1
s 14649
* 14687 5
s 14688
= 14686 14689
imp 14690 89
all 14691
imp 14692 89
* 1 14689
+ 14694 10986
= 17 14695
imp 14696 89
all 14697
imp 14698 89
imp 14699 89
imp 14693 14700
imp 14701 89
imp 14702 89
imp 14684 14703
imp 14704 89
imp 14705 89
imp 265 14706
imp 14707 89
imp 14708 89
all 14709
imp 14710 89
imp 14711 89
all 14712
imp 14713 89
imp 14676 14714
imp 897 2166
all 14716
all 14717
= 13402 906
imp 14719 89
all 14720
imp 14721 89
+ 911 13400
= 17 14723
imp 14724 89
all 14725
imp 14726 89
imp 14727 89
imp 14722 14728
imp 14729 89
imp 14730 89
imp 14718 14731
imp 14732 89
imp 14733 89
imp 265 14734
imp 14735 89
imp 14736 89
all 14737
imp 14738 89
imp 14739 89
all 14740
imp 14741 89
imp 13081 14742
all 14743
spec 934 285 2880
spec 14744 148 14745
spec 14715 370 14746
= 13939 14651
imp 14748 89
all 14749
imp 14750 89
+ 14656 10481
= 17 14752
imp 14753 89
all 14754
imp 14755 89
imp 14756 89
imp 14751 14757
imp 14758 89
imp 14759 89
imp 14648 14760
imp 14761 89
imp 14762 89
imp 265 14763
imp 14764 89
imp 14765 89
all 14766
imp 14767 89
imp 14768 89
all 14769
imp 14770 89
imp 13517 14771
spec 14772 1 2880
mp 1360 14773 2880
mp 14640 14747 14774
subst 14493 14494 14495 14603 14775
subst 14435 14436 163 14463 14776
intro 14777
mp 5101 2880 2880
intro 14779
intro 14780
mp 5103 2880 14781
intro 14782
dne 14783
mp 5101 14778 14784
intro 14785
mp 1360 2880 2880
intro 14787
intro 14788
mp 5103 2880 14789
intro 14790
dne 14791
mp 1360 14786 14792
intro 14793
mp 5104 14794 2880
mp 14399 2880 14795
intro 14796
gen 14797
mp 5106 14359 14798
intro 14799
dne 14800
intro 14801
gen 14802
intro 14803
gen 14804
mp 14155 14310 14805
intro 14806
gen 14807
gen 14808
gen 14809
mp 1273 14114 14810
intro 14811
= 323 5051
imp 14813 89
all 14814
imp 14815 89
+ 5056 142
= 17 14817
imp 14818 89
all 14819
imp 14820 89
imp 14821 89
imp 14816 14822
imp 14823 89
imp 14824 89
imp 5048 14825
imp 14826 89
imp 14827 89
imp 265 14828
imp 14829 89
imp 14830 89
all 14831
imp 14832 89
imp 14833 89
all 14834
imp 14835 89
imp 5076 119
imp 14836 14837
all 14838
all 14839
imp 1210 14840
all 14841
= 323 252
imp 14843 89
all 14844
imp 14845 89
+ 257 142
= 17 14847
imp 14848 89
all 14849
imp 14850 89
imp 14851 89
imp 14846 14852
imp 14853 89
imp 14854 89
imp 5020 14855
imp 14856 89
imp 14857 89
imp 265 14858
imp 14859 89
imp 14860 89
all 14861
imp 14862 89
imp 14863 89
all 14864
imp 14865 89
imp 5031 119
imp 14866 14867
all 14868
all 14869
ind 1210
imp 14169 1113
spec 1115 17 2880
spec 14872 1 14873
mp 5031 14874 2880
subst 1047 1 51 14875 4464
spec 14872 5 14873
mp 14866 14877 2880
subst 1931 51 1 14876 14878
intro 14879
intro 14880
gen 14881
gen 14882
mp 14870 14871 14883
= 17 5077
imp 14885 89
imp 4525 14886
imp 14887 89
imp 14888 89
all 14889
imp 13158 963
all 14891
all 14892
= 769 13166
imp 14894 89
all 14895
imp 14896 89
+ 13171 127
= 17 14898
imp 14899 89
all 14900
imp 14901 89
imp 14902 89
imp 14897 14903
imp 14904 89
imp 14905 89
imp 14893 14906
imp 14907 89
imp 14908 89
imp 265 14909
imp 14910 89
imp 14911 89
all 14912
imp 14913 89
imp 14914 89
all 14915
imp 14916 89
imp 1403 5102
imp 14918 89
imp 14919 89
all 14920
imp 14921 89
imp 14917 14922
imp 897 1346
all 14924
all 14925
imp 14926 1129
imp 14927 89
imp 14928 89
imp 265 14929
imp 14930 89
imp 14931 89
all 14932
imp 14933 89
imp 14934 89
all 14935
imp 14936 89
imp 1632 14326
imp 14938 89
imp 14939 89
all 14940
imp 14941 89
imp 14937 14942
all 14943
spec 1181 127 2880
spec 14944 17 14945
spec 14923 5 14946
mp 14836 14947 2880
= 17 5100
imp 14949 89
imp 1403 14950
imp 14951 89
imp 14952 89
all 14953
= 323 13166
imp 14955 89
all 14956
imp 14957 89
+ 13171 142
= 17 14959
imp 14960 89
all 14961
imp 14962 89
imp 14963 89
imp 14958 14964
imp 14965 89
imp 14966 89
imp 14893 14967
imp 14968 89
imp 14969 89
imp 265 14970
imp 14971 89
imp 14972 89
all 14973
imp 14974 89
imp 14975 89
all 14976
imp 14977 89
imp 13203 1346
all 14979
all 14980
= 769 13212
imp 14982 89
all 14983
imp 14984 89
+ 13217 127
= 17 14986
imp 14987 89
all 14988
imp 14989 89
imp 14990 89
imp 14985 14991
imp 14992 89
imp 14993 89
imp 14981 14994
imp 14995 89
imp 14996 89
imp 265 14997
imp 14998 89
imp 14999 89
all 15000
imp 15001 89
imp 15002 89
all 15003
imp 15004 89
imp 13065 14326
imp 15006 89
imp 15007 89
all 15008
imp 15009 89
imp 15005 15010
spec 14355 127 14356
spec 15011 5 15012
mp 14978 15013 2880
= 10492 1
mp 14949 2880 2880
intro 15016
intro 15017
mp 14951 2880 15018
intro 15019
dne 15020
subst 1705 17 5100 15021 4841
= 10492 5753
imp 1375 12898
imp 15024 89
imp 15025 89
imp 265 15026
imp 15027 89
imp 15028 89
all 15029
imp 15030 89
imp 15031 89
all 15032
imp 15033 89
= 9742 2518
imp 15035 89
all 15036
imp 15037 89
+ 2523 285
= 17 15039
imp 15040 89
all 15041
imp 15042 89
imp 15043 89
imp 15038 15044
imp 15045 89
imp 15046 89
imp 13054 15047
imp 15048 89
imp 15049 89
imp 265 15050
imp 15051 89
imp 15052 89
all 15053
imp 15054 89
imp 15055 89
all 15056
imp 15057 89
imp 13065 1931
imp 15058 15059
imp 13240 13867
imp 15061 89
imp 15062 89
imp 265 15063
imp 15064 89
imp 15065 89
all 15066
imp 15067 89
imp 15068 89
all 15069
imp 15070 89
imp 13251 119
imp 15071 15072
all 15073
spec 15074 5 2880
spec 15060 1 15075
= 127 286
imp 15077 89
imp 15034 15078
mp 15034 2880 2880
intro 15080
intro 15081
mp 15079 2880 15082
intro 15083
dne 15084
mp 15034 15076 15085
mp 1403 2880 2880
intro 15087
intro 15088
mp 14951 2880 15089
intro 15090
dne 15091
mp 1403 15086 15092
refl 286
law 15094
subst 15023 5 1 15093 15095
subst 15015 5100 17 15022 15096
mp 15077 2880 2880
intro 15098
intro 15099
mp 15079 2880 15100
intro 15101
dne 15102
subst 3117 286 17 15097 15103
mp 6226 2880 15104
intro 15105
gen 15106
mp 14954 15014 15107
intro 15108
dne 15109
mp 37 2880 15110
intro 15111
gen 15112
mp 14890 14948 15113
intro 15114
dne 15115
intro 15116
intro 15117
gen 15118
gen 15119
intro 15120
gen 15121
mp 14842 14884 15122
gen 15123
mp 1212 14812 15124
intro 15125
imp 14890 89
= 127 5100
imp 15128 89
imp 1403 15129
imp 15130 89
imp 15131 89
all 15132
imp 15133 89
* 667 17
s 15135
= 7 15136
imp 15137 89
all 15138
imp 15139 89
* 1 15136
+ 15141 5
= 127 15142
imp 15143 89
all 15144
imp 15145 89
imp 15146 89
imp 15140 15147
imp 15148 89
imp 15149 89
all 15150
= 285 277
imp 15152 89
all 15153
imp 15154 89
imp 15155 89
imp 275 15156
imp 15157 89
imp 15158 89
all 15159
imp 15160 89
all 15161
spec 449 5 2880
spec 15162 1 15163
spec 447 127 15164
= 142 5753
imp 15166 89
imp 13065 15167
imp 15168 89
imp 15169 89
all 15170
imp 15171 89
spec 15170 1 2880
= 142 258
imp 15174 89
all 15175
imp 15176 89
imp 15177 89
imp 256 15178
imp 15179 89
= 621 277
imp 15181 89
all 15182
imp 15183 89
imp 15184 89
imp 275 15185
imp 15186 89
= 621 955
imp 15188 89
all 15189
imp 15190 89
imp 15191 89
imp 954 15192
imp 15193 89
imp 15187 15194
imp 1277 15195
all 15196
all 15197
= 184 1282
imp 15199 89
all 15200
imp 15201 89
+ 1287 17
= 142 15203
imp 15204 89
all 15205
imp 15206 89
imp 15207 89
imp 15202 15208
imp 15209 89
imp 15210 89
imp 15198 15211
imp 15212 89
imp 15213 89
imp 15180 15214
imp 15215 89
imp 15216 89
all 15217
imp 15218 89
spec 1401 17 2880
* 51 17
s 15221
= 250 15222
imp 15223 89
all 15224
imp 15225 89
* 1 15222
+ 15227 51
= 127 15228
imp 15229 89
all 15230
imp 15231 89
imp 15232 89
imp 15226 15233
imp 15234 89
* 289 142
s 15236
= 1143 15237
imp 15238 89
all 15239
imp 15240 89
* 1 15237
+ 15242 1141
= 285 15243
imp 15244 89
all 15245
imp 15246 89
imp 15247 89
imp 15241 15248
imp 15249 89
imp 851 15250
imp 947 15251
all 15252
all 15253
imp 15254 15150
imp 15255 89
imp 15256 89
imp 15235 15257
imp 15258 89
spec 15217 5 2880
mp 15235 2880 2880
= 769 2516
imp 15262 89
all 15263
imp 15264 89
= 7 493
imp 15266 89
all 15267
imp 15268 89
* 1 493
+ 15270 5
= 621 15271
imp 15272 89
all 15273
imp 15274 89
imp 15275 89
imp 15269 15276
imp 15277 89
s 412
* 15279 285
s 15280
= 950 15281
imp 15282 89
all 15283
imp 15284 89
* 1 15281
+ 15286 948
= 621 15287
imp 15288 89
all 15289
imp 15290 89
imp 15291 89
imp 15285 15292
imp 15293 89
imp 15278 15294
imp 15265 15295
* 289 621
s 15297
= 1333 15298
imp 15299 89
all 15300
imp 15301 89
* 1 15298
+ 15303 1331
= 628 15304
imp 15305 89
all 15306
imp 15307 89
imp 15308 89
imp 15302 15309
imp 15310 89
imp 637 15311
imp 13203 15312
all 15313
spec 15314 5 2880
spec 15296 1 15315
= 2143 1376
imp 15317 89
all 15318
imp 15319 89
= 4568 5
imp 15321 89
all 15322
imp 15323 89
imp 15324 8969
imp 6281 15325
= 323 17
imp 15327 89
all 15328
imp 15329 89
imp 123 9659
imp 15330 15331
all 15332
spec 140 6 2880
spec 15333 621 15334
spec 15326 893 15335
mp 947 15336 2880
spec 117 621 2880
mp 15320 15337 15338
mp 5045 15316 15339
mp 851 15340 2880
intro 15341
intro 15342
gen 15343
gen 15344
mp 15254 2880 15345
mp 15149 15346 2880
intro 15347
mp 15256 15261 15348
intro 15349
mp 15259 15260 15350
intro 15351
mp 15219 15220 15352
intro 15353
mp 1403 2880 15354
* 5049 17
s 15356
= 1072 15357
imp 15358 89
all 15359
imp 15360 89
* 1 15357
+ 15362 1070
= 127 15363
imp 15364 89
all 15365
imp 15366 89
imp 15367 89
imp 15361 15368
imp 15369 89
= 323 15357
imp 15371 89
all 15372
imp 15373 89
+ 15362 142
= 127 15375
imp 15376 89
all 15377
imp 15378 89
imp 15379 89
imp 15374 15380
imp 15381 89
* 13164 127
s 15383
= 9742 15384
imp 15385 89
all 15386
imp 15387 89
* 1 15384
+ 15389 285
= 142 15390
imp 15391 89
all 15392
imp 15393 89
imp 15394 89
imp 15388 15395
imp 15396 89
= 7 15384
imp 15398 89
all 15399
imp 15400 89
+ 15389 5
= 142 15402
imp 15403 89
all 15404
imp 15405 89
imp 15406 89
imp 15401 15407
imp 15408 89
imp 15409 3117
imp 15397 15410
* 13210 142
s 15412
= 184 15413
imp 15414 89
all 15415
imp 15416 89
* 1 15413
+ 15418 17
= 285 15419
imp 15420 89
all 15421
imp 15422 89
imp 15423 89
imp 15417 15424
imp 15425 89
= 7 15413
imp 15427 89
all 15428
imp 15429 89
+ 15418 5
= 285 15431
imp 15432 89
all 15433
imp 15434 89
imp 15435 89
imp 15430 15436
imp 15437 89
imp 15438 119
imp 15426 15439
all 15440
= 184 493
imp 15442 89
all 15443
imp 15444 89
+ 15270 17
= 621 15446
imp 15447 89
all 15448
imp 15449 89
imp 15450 89
imp 15445 15451
imp 15452 89
imp 15278 119
imp 15453 15454
all 15455
all 15456
= 628 571
imp 15458 89
all 15459
imp 15460 89
imp 15461 89
imp 569 15462
imp 15463 89
= 628 721
imp 15465 89
all 15466
imp 15467 89
imp 15468 89
imp 720 15469
imp 15470 89
imp 15471 119
imp 15464 15472
all 15473
all 15474
all 15475
spec 734 17 2880
spec 15476 5 15477
spec 15457 322 15478
spec 15441 127 15479
spec 15411 5100 15480
mp 15382 15481 2880
= 9742 667
imp 15483 89
all 15484
imp 15485 89
= 9795 893
imp 15487 89
all 15488
imp 15489 89
* 893 127
s 15491
= 7 15492
imp 15493 89
all 15494
imp 15495 89
* 1 15492
+ 15497 5
= 142 15498
imp 15499 89
all 15500
imp 15501 89
imp 15502 89
imp 15496 15503
imp 15504 89
= 864 15384
imp 15506 89
all 15507
imp 15508 89
+ 15389 862
= 142 15510
imp 15511 89
all 15512
imp 15513 89
imp 15514 89
imp 15509 15515
imp 15516 89
imp 15505 15517
imp 15490 15518
imp 5045 15251
all 15520
spec 15521 142 2880
spec 15519 1 15522
spec 107 322 2880
mp 15486 15523 15524
mp 15149 15525 2880
mp 15370 15482 15526
mp 15128 15355 15527
intro 15528
mp 15131 15173 15529
intro 15530
mp 15172 2880 15531
intro 15532
gen 15533
mp 15151 15165 15534
intro 15535
dne 15536
intro 15537
mp 1128 2880 2880
intro 15539
intro 15540
mp 1130 2880 15541
intro 15542
dne 15543
mp 1128 15538 15544
intro 15545
mp 900 2880 2880
intro 15547
intro 15548
mp 1130 2880 15549
intro 15550
dne 15551
mp 900 15546 15552
intro 15553
mp 1131 2880 2880
intro 15555
intro 15556
mp 1133 2880 15557
intro 15558
dne 15559
mp 1131 15554 15560
intro 15561
mp 265 2880 2880
intro 15563
intro 15564
mp 1133 2880 15565
intro 15566
dne 15567
mp 265 15562 15568
intro 15569
mp 1134 15570 2880
mp 15134 2880 15571
intro 15572
gen 15573
mp 1136 2880 15574
intro 15575
dne 15576
mp 15127 2880 15577
intro 15578
gen 15579
mp 1139 2880 15580
intro 15581
dne 15582
intro 15583
gen 15584
gen 15585
gen 15586
mp 1182 15126 15587
intro 15588
= 5 51
= 323 15222
imp 15591 89
all 15592
imp 15593 89
+ 15227 142
= 127 15595
imp 15596 89
all 15597
imp 15598 89
imp 15599 89
imp 15594 15600
imp 15601 89
= 7 15222
imp 15603 89
all 15604
imp 15605 89
+ 15227 5
= 127 15607
imp 15608 89
all 15609
imp 15610 89
imp 15611 89
imp 15606 15612
imp 15613 89
imp 15614 2651
imp 15602 15615
* 51 127
s 15617
= 184 15618
imp 15619 89
all 15620
imp 15621 89
* 1 15618
+ 15623 17
= 142 15624
imp 15625 89
all 15626
imp 15627 89
imp 15628 89
imp 15622 15629
imp 15630 89
= 7 15618
imp 15632 89
all 15633
imp 15634 89
+ 15623 5
= 142 15636
imp 15637 89
all 15638
imp 15639 89
imp 15640 89
imp 15635 15641
imp 15642 89
imp 15643 119
imp 15631 15644
all 15645
= 621 571
imp 15647 89
all 15648
imp 15649 89
imp 15650 89
imp 569 15651
imp 15652 89
= 621 721
imp 15654 89
all 15655
imp 15656 89
imp 15657 89
imp 720 15658
imp 15659 89
imp 15660 119
imp 15653 15661
all 15662
all 15663
all 15664
spec 734 5 2880
spec 15665 1 15666
spec 732 0 15667
spec 15646 17 15668
spec 15616 51 15669
mp 1100 15670 2880
mp 265 15671 2880
intro 15672
mp 1100 2880 2880
intro 15674
intro 15675
mp 1102 2880 15676
intro 15677
dne 15678
mp 1100 15673 15679
intro 15680
mp 1088 2880 2880
intro 15682
intro 15683
mp 1102 2880 15684
intro 15685
dne 15686
mp 1088 15681 15687
intro 15688
mp 1103 2880 2880
intro 15690
intro 15691
mp 1105 2880 15692
intro 15693
dne 15694
mp 1103 15689 15695
intro 15696
mp 1105 2880 15565
intro 15698
dne 15699
mp 265 15697 15700
intro 15701
mp 1106 15702 2880
mp 4832 2880 15703
intro 15704
gen 15705
mp 1108 2880 15706
intro 15707
dne 15708
mp 15590 2880 15709
intro 15710
gen 15711
mp 1111 2880 15712
intro 15713
dne 15714
intro 15715
gen 15716
gen 15717
mp 1116 15589 15718
intro 15719
= 7833 17
spec 11361 59 2880
* 285 69
= 15723 1
* 8627 5
= 15725 1
= 15725 64
refl 7832
law 15728
subst 15727 1822 127 2880 15729
subst 15726 370 17 2880 15730
= 1 15725
* 285 70
= 8628 15733
* 6265 1
* 621 59
= 15735 15736
all 15737
spec 86 142 2880
spec 15738 5 15739
spec 15734 1 15740
subst 15732 7832 7833 15741 15729
subst 15724 7832 17 15731 15742
mp 15721 15722 15743
intro 15744
mp 11363 2880 15745
intro 15746
gen 15747
mp 373 2880 15748
intro 15749
dne 15750
mp 11329 2880 15751
intro 15752
gen 15753
mp 373 2880 15754
intro 15755
dne 15756
intro 15757
intro 15758
gen 15759
gen 15760
gen 15761
mp 1069 15720 15762
intro 15763
imp 1140 89
all 15765
imp 15766 89
imp 1054 15767
all 15768
imp 1112 89
all 15770
imp 15771 89
ind 1054
spec 15770 51 2880
spec 320 1 2880
mp 320 15774 15775
intro 15776
mp 15772 15773 15777
imp 5076 89
all 15779
imp 15780 89
spec 15779 1459 2880
s 8473
+ 15783 1
= 15784 5051
imp 15785 89
all 15786
imp 15787 89
+ 5056 8473
= 17 15789
imp 15790 89
all 15791
imp 15792 89
imp 15793 89
imp 15788 15794
imp 15795 89
imp 15796 89
imp 5048 15797
imp 15798 89
imp 15799 89
imp 265 15800
imp 15801 89
imp 15802 89
all 15803
imp 15804 89
imp 15805 89
all 15806
imp 15807 89
imp 1170 15808
s 10555
+ 15810 1
= 15811 906
imp 15812 89
all 15813
imp 15814 89
+ 911 10555
= 17 15816
imp 15817 89
all 15818
imp 15819 89
imp 15820 89
imp 15815 15821
imp 15822 89
imp 15823 89
imp 5088 15824
imp 15825 89
imp 15826 89
imp 265 15827
imp 15828 89
imp 15829 89
all 15830
imp 15831 89
imp 15832 89
all 15833
imp 15834 89
imp 1226 15835
all 15836
spec 934 17 2880
spec 15837 5 15838
spec 15809 1 15839
mp 892 15840 2880
mp 931 15782 15841
intro 15842
mp 15781 2880 15843
intro 15844
gen 15845
mp 1053 2880 15846
intro 15847
dne 15848
intro 15849
gen 15850
mp 15769 15778 15851
gen 15852
mp 1056 15764 15853
intro 15854
= 13 42
imp 15856 1968
spec 46 1 2880
spec 45 5 15858
spec 15857 17 15859
mp 1037 2880 2880
intro 15861
intro 15862
mp 1045 2880 15863
intro 15864
dne 15865
= 18 18
spec 1033 5 2880
refl 18
law 15869
mp 15867 15868 15870
intro 15871
mp 1035 15866 15872
mp 1036 15860 15873
intro 15874
gen 15875
gen 15876
gen 15877
mp 1051 15855 15878
intro 15879
imp 2734 89
all 15881
imp 15882 89
spec 1029 5 2880
spec 15883 1 15884
imp 1360 4492
imp 15886 89
imp 15887 89
all 15888
imp 15889 89
imp 1467 1368
imp 1329 15891
imp 15892 89
imp 15890 15893
imp 15894 89
imp 15895 89
imp 4490 15896
imp 15897 89
imp 15898 89
imp 2715 15899
imp 15900 89
imp 15901 89
all 15902
imp 15903 89
imp 15904 89
all 15905
imp 15906 89
imp 1667 89
all 15908
imp 15909 89
imp 1458 4492
imp 15911 89
imp 15912 89
all 15913
imp 15914 89
imp 15915 15893
imp 15916 89
imp 15917 89
imp 1431 15918
imp 15919 89
imp 15920 89
imp 1429 15921
imp 15922 89
imp 15923 89
all 15924
imp 15925 89
spec 15908 5 2880
spec 15924 1 2880
mp 1022 15928 2880
intro 15929
mp 15926 15927 15930
intro 15931
mp 15910 2880 15932
intro 15933
gen 15934
mp 1024 2880 15935
intro 15936
dne 15937
mp 15907 2880 15938
intro 15939
gen 15940
mp 1027 15885 15941
intro 15942
dne 15943
gen 15944
gen 15945
mp 1030 15880 15946
intro 15947
imp 349 15883
all 15949
all 15950
= 7 6
imp 15952 89
all 15953
imp 15954 89
imp 11863 15883
imp 1632 995
imp 15957 89
imp 15958 89
all 15959
imp 15960 89
imp 1005 1644
imp 1598 15962
imp 15963 89
imp 15961 15964
imp 15965 89
imp 15966 89
imp 943 15967
imp 15968 89
imp 15969 89
imp 1617 15970
imp 15971 89
imp 15972 89
all 15973
imp 15974 89
imp 15975 89
all 15976
imp 15977 89
imp 349 15978
all 15979
spec 15980 208 2880
spec 15956 1 15981
spec 107 208 2880
mp 15955 15982 15983
gen 15984
intro 15985
all 15956
imp 15950 15987
all 15988
= 7 0
imp 15990 89
all 15991
imp 15992 89
imp 15993 1028
all 15994
ind 15950
spec 196 1 2880
imp 112 201
imp 269 15998
spec 8972 0 8973
spec 15999 1 16000
mp 15993 16001 2880
mp 112 16002 4968
mp 195 15997 16003
intro 16004
dne 16005
intro 16006
gen 16007
mp 15995 15996 16008
imp 1512 89
imp 939 1514
imp 14261 5789
imp 16012 89
imp 16013 89
all 16014
imp 16015 89
imp 2322 1011
imp 1004 16017
imp 16018 89
imp 16016 16019
imp 16020 89
imp 16021 89
imp 6020 16022
imp 16023 89
imp 16024 89
imp 16011 16025
imp 16026 89
imp 16027 89
all 16028
imp 16029 89
spec 15881 0 2880
imp 1512 1514
= 64 5
imp 16033 89
imp 14169 16034
imp 16035 89
imp 16036 89
all 16037
imp 16038 89
imp 207 1528
imp 1526 16040
imp 16041 89
imp 16039 16042
imp 16043 89
imp 16044 89
imp 9977 16045
imp 16046 89
imp 16047 89
imp 16032 16048
imp 16049 89
spec 16028 1 2880
mp 16032 2880 6090
imp 5020 309
imp 16053 89
imp 16054 89
imp 265 16055
imp 16056 89
imp 16057 89
all 16058
imp 16059 89
imp 16060 89
all 16061
imp 16062 89
imp 56 89
imp 16063 16064
imp 16065 89
spec 16037 51 2880
spec 320 17 2880
mp 16063 2880 16068
spec 56 1 2880
mp 56 16069 16070
intro 16071
mp 16066 16067 16072
intro 16073
mp 16039 2880 16074
mp 16041 16075 11959
intro 16076
mp 16044 9991 16077
intro 16078
mp 16047 16052 16079
intro 16080
mp 16050 16051 16081
intro 16082
mp 16030 16031 16083
intro 16084
mp 15883 2880 16085
intro 16086
imp 4511 89
all 16088
imp 16089 89
imp 4637 89
all 16091
imp 16092 89
imp 16093 89
all 16094
imp 16095 89
imp 532 16096
spec 16097 1 2880
+ 252 1
= 16099 17
imp 16100 89
all 16101
imp 16102 89
= 7 252
imp 16104 89
all 16105
imp 16106 89
= 184 15222
imp 16108 89
all 16109
imp 16110 89
+ 15222 1
= 16112 5
imp 16113 89
all 16114
imp 16115 89
imp 16116 201
imp 16111 16117
s 55
spec 8972 16119 8973
spec 16118 5 16120
= 208 16119
= 6 1
imp 16123 201
spec 125 208 2880
spec 16124 16119 16125
= 1 252
= 252 1
+ 1 51
spec 15 1 2880
spec 14 51 16130
+ 5 51
= 1 16132
= 16132 1
s 5765
s 10416
= 16136 208
add0 1
law 16138
refl 16135
law 16140
subst 16137 5765 1 16139 16141
addS 1 0
law 16143
subst 16134 16135 208 16142 16144
refl 16129
law 16146
subst 16133 16129 208 16145 16147
= 252 208
refl 16119
law 16150
subst 16149 55 1 16070 16151
subst 16128 208 16129 16148 16152
subst 16128 16129 328 16131 16153
subst 16127 16119 328 16154 16151
subst 16123 16129 328 16131 16148
subst 16123 328 16119 16155 16156
mp 16122 16126 16157
mp 16107 16121 16158
= 1926 17
imp 16160 89
all 16161
imp 16162 89
= 16099 1822
imp 16164 89
all 16165
imp 16166 89
= 16112 8627
imp 16168 89
all 16169
imp 16170 89
= 9370 5
imp 16172 89
all 16173
imp 16174 89
imp 16175 16116
imp 16171 16176
+ 15618 1
= 16178 17
imp 16179 89
all 16180
imp 16181 89
= 16178 5
imp 16183 89
all 16184
imp 16185 89
imp 123 16186
imp 16182 16187
all 16188
spec 140 16119 2880
spec 16189 370 16190
spec 16177 5 16191
= 16112 1790
imp 16193 89
all 16194
imp 16195 89
imp 123 16196
imp 332 16197
imp 1329 16198
= 16112 6265
imp 16200 89
all 16201
imp 16202 89
imp 123 16203
imp 332 16204
imp 1598 16205
all 16206
= 16112 163
imp 16208 89
all 16209
imp 16210 89
imp 123 16211
imp 332 16212
imp 1526 16213
all 16214
all 16215
spec 344 51 2880
spec 16216 127 16217
spec 16207 1 16218
spec 16199 1 16219
imp 939 89
imp 4950 89
imp 16222 1925
spec 351 127 2880
spec 16223 51 16224
mp 16221 16225 2880
mp 1004 16220 16226
= 1006 0
mul0 127
law 16229
subst 16228 0 1 4813 16230
subst 1931 370 0 16231 8694
mp 940 2880 16232
intro 16233
mp 206 16234 4972
intro 16235
mp 4785 4969 16236
mp 361 16227 16237
spec 107 1 2880
mp 107 16238 16239
mp 16167 16192 16240
imp 11283 16175
spec 125 370 2880
spec 16242 5 16243
mp 1061 16244 2880
mp 16163 16241 16245
mp 16103 16159 16246
mp 349 16098 16247
imp 2397 89
all 16249
imp 16250 89
imp 4617 89
all 16252
imp 16253 89
imp 4652 2630
imp 16255 89
imp 16256 89
all 16257
imp 16258 89
imp 16259 2639
imp 16260 89
imp 16261 89
imp 2748 16262
imp 16263 89
imp 16264 89
imp 4638 16265
imp 16266 89
imp 16267 89
all 16268
imp 16269 89
imp 16270 89
all 16271
imp 16272 89
= 412 0
imp 4572 16274
imp 2141 16274
imp 13203 4221
all 16277
all 16278
imp 16279 14994
imp 16280 89
imp 16281 89
imp 265 16282
imp 16283 89
imp 16284 89
all 16285
imp 16286 89
imp 16287 89
all 16288
imp 16289 89
imp 16290 2347
imp 16291 89
imp 16292 89
all 16293
imp 16294 89
imp 16295 4606
imp 16296 89
imp 16297 89
imp 16276 16298
imp 16299 89
imp 16300 89
imp 16275 16301
imp 16302 89
imp 16303 89
all 16304
imp 16305 89
spec 16271 183 2880
= 183 0
imp 2147 16308
imp 1555 16308
imp 13158 2166
all 16311
all 16312
imp 16313 14906
imp 16314 89
imp 16315 89
imp 265 16316
imp 16317 89
imp 16318 89
all 16319
imp 16320 89
imp 16321 89
all 16322
imp 16323 89
= 1459 285
imp 16325 89
imp 16324 16326
imp 16327 89
imp 16328 89
all 16329
imp 16330 89
imp 1599 2193
imp 2129 16332
imp 16333 89
imp 16331 16334
imp 16335 89
imp 16336 89
imp 16310 16337
imp 16338 89
imp 16339 89
imp 16309 16340
imp 16341 89
spec 16304 5 2880
mp 2147 2880 2880
intro 16344
dne 16345
intro 16346
mp 16309 2880 16347
mp 1555 2880 2880
intro 16349
dne 16350
intro 16351
mp 16310 2880 16352
imp 5045 1573
all 16354
all 16355
= 14686 5051
imp 16357 89
all 16358
imp 16359 89
+ 5056 10986
= 17 16361
imp 16362 89
all 16363
imp 16364 89
imp 16365 89
imp 16360 16366
imp 16367 89
imp 16368 89
imp 16356 16369
imp 16370 89
imp 16371 89
imp 265 16372
imp 16373 89
imp 16374 89
all 16375
imp 16376 89
imp 16377 89
all 16378
imp 16379 89
* 5753 5
= 16381 142
imp 16382 89
imp 16380 16383
imp 16384 89
spec 16329 5753 2880
= 13402 13166
imp 16387 89
all 16388
imp 16389 89
+ 13171 13400
= 17 16391
imp 16392 89
all 16393
imp 16394 89
imp 16395 89
imp 16390 16396
imp 16397 89
imp 16398 89
imp 16313 16399
imp 16400 89
imp 16401 89
imp 265 16402
imp 16403 89
imp 16404 89
all 16405
imp 16406 89
imp 16407 89
all 16408
imp 16409 89
imp 2220 16410
spec 13473 17 13474
spec 16411 1 16412
mp 1632 16413 2880
mp 16380 2880 16414
* 862 17
= 16416 1
* 621 64
* 628 7775
= 16419 1
= 16419 2188
refl 16418
law 16422
subst 16421 64 127 2880 16423
subst 16420 7590 142 2880 16424
* 1 1070
= 1 16419
* 1 6265
* 5 10648
= 16429 59
refl 16428
law 16431
subst 16430 6265 1070 10651 16432
spec 10518 5 10519
* 1600 5
* 5615 17
= 16436 1459
refl 16435
law 16438
subst 16437 1600 5753 5758 16439
= 1 16436
spec 10530 5 10536
subst 16441 16435 16418 16442 16439
subst 16420 16435 16381 16440 16443
subst 16420 16381 16428 16434 16444
subst 16420 16428 16426 16433 16445
subst 16427 16418 16426 16446 16423
subst 16417 16428 16426 16433 16434
subst 16417 16426 16418 16447 16448
subst 16417 16418 142 16425 16449
mp 16382 16415 16450
intro 16451
mp 16385 16386 16452
intro 16453
mp 16331 2880 16454
mp 2129 2880 2880
= 2188 0
refl 127
law 16458
subst 4564 127 0 2880 16459
subst 16457 0 127 16460 5607
= 1 13826
refl 7590
law 16463
subst 16462 7590 142 2880 16464
subst 3319 7590 0 16461 16465
mp 1555 2880 16466
intro 16467
mp 1467 16456 16468
intro 16469
intro 16470
mp 16333 16455 16471
intro 16472
mp 16336 16353 16473
intro 16474
mp 16339 16348 16475
intro 16476
mp 16342 16343 16477
intro 16478
mp 16306 16307 16479
intro 16480
intro 16481
mp 994 2880 2880
intro 16483
intro 16484
mp 15957 2880 16485
intro 16486
dne 16487
mp 994 16482 16488
intro 16489
mp 1632 2880 2880
intro 16491
intro 16492
mp 15957 2880 16493
intro 16494
dne 16495
mp 1632 16490 16496
intro 16497
mp 15958 16498 2880
mp 16273 2880 16499
intro 16500
gen 16501
mp 15960 2880 16502
intro 16503
dne 16504
intro 16505
mp 15963 2880 2880
intro 16507
intro 16508
mp 15965 2880 16509
intro 16510
dne 16511
mp 15963 16506 16512
intro 16513
mp 15961 2880 2880
intro 16515
intro 16516
mp 15965 2880 16517
intro 16518
dne 16519
mp 15961 16514 16520
intro 16521
mp 15966 2880 2880
intro 16523
intro 16524
mp 15968 2880 16525
intro 16526
dne 16527
mp 15966 16522 16528
intro 16529
mp 15968 2880 6397
intro 16531
dne 16532
mp 943 16530 16533
intro 16534
mp 15969 2880 2880
intro 16536
intro 16537
mp 15971 2880 16538
intro 16539
dne 16540
mp 15969 16535 16541
intro 16542
mp 1617 2880 2880
intro 16544
intro 16545
mp 15971 2880 16546
intro 16547
dne 16548
mp 1617 16543 16549
intro 16550
mp 15972 16551 2880
mp 16254 2880 16552
intro 16553
gen 16554
mp 15974 2880 16555
intro 16556
dne 16557
mp 16251 2880 16558
intro 16559
gen 16560
mp 15977 16248 16561
intro 16562
dne 16563
mp 16090 2880 16564
intro 16565
gen 16566
mp 1063 2880 16567
intro 16568
dne 16569
mp 15883 2880 16570
intro 16571
mp 1528 16087 16572
intro 16573
dne 16574
mp 15883 2880 16575
intro 16576
mp 206 2880 2880
intro 16578
dne 16579
intro 16580
intro 16581
mp 16041 16075 16582
intro 16583
mp 16044 9991 16584
intro 16585
mp 16047 16052 16586
intro 16587
mp 16050 16051 16588
intro 16589
mp 16030 16031 16590
intro 16591
mp 15883 2880 16592
intro 16593
mp 207 16577 16594
intro 16595
dne 16596
mp 15883 2880 16597
intro 16598
intro 4782
mp 16041 16075 16600
intro 16601
mp 16044 9991 16602
intro 16603
mp 16047 16052 16604
intro 16605
mp 16050 16051 16606
intro 16607
mp 16030 16031 16608
intro 16609
mp 15883 2880 16610
intro 16611
mp 16010 16599 16612
intro 16613
dne 16614
intro 16615
imp 1884 16096
spec 16617 1 2880
imp 136 201
imp 844 16619
spec 8972 5 8973
spec 16620 17 16621
mp 349 16622 2880
= 769 6
imp 16624 89
all 16625
imp 16626 89
imp 16627 136
spec 247 5 2880
spec 16628 17 16629
mp 690 16630 2880
mp 488 16623 16631
mp 532 16618 16632
intro 16633
gen 16634
mp 15980 16616 16635
intro 16636
gen 16637
intro 16638
gen 16639
mp 15989 16009 16640
mp 15951 15986 16641
gen 16642
mp 1030 15948 16643
intro 16644
s 8487
+ 16646 1
= 16647 5051
imp 16648 89
all 16649
imp 16650 89
+ 5056 8487
= 17 16652
imp 16653 89
all 16654
imp 16655 89
imp 16656 89
imp 16651 16657
imp 16658 89
imp 16659 89
imp 5048 16660
imp 16661 89
imp 16662 89
imp 265 16663
imp 16664 89
imp 16665 89
all 16666
imp 16667 89
imp 16668 89
all 16669
imp 16670 89
s 8585
+ 16672 1
= 16673 13166
imp 16674 89
all 16675
imp 16676 89
+ 13171 8585
= 17 16678
imp 16679 89
all 16680
imp 16681 89
imp 16682 89
imp 16677 16683
imp 16684 89
imp 16685 89
imp 14893 16686
imp 16687 89
imp 16688 89
imp 265 16689
imp 16690 89
imp 16691 89
all 16692
imp 16693 89
imp 16694 89
all 16695
imp 16696 89
= 7 490
imp 16698 89
all 16699
imp 16700 89
* 1 490
+ 16702 5
= 621 16703
imp 16704 89
all 16705
imp 16706 89
imp 16707 89
imp 16701 16708
imp 16709 89
imp 16710 284
imp 13158 16711
all 16712
all 16713
imp 16714 89
imp 16685 16715
imp 16716 89
imp 16717 89
all 16718
imp 16719 89
imp 16720 89
all 16721
imp 637 284
imp 13203 16723
all 16724
all 16725
imp 16726 89
imp 14993 16727
imp 16728 89
imp 16729 89
all 16730
imp 16731 89
imp 16732 89
all 16733
imp 16734 89
= 827 796
imp 16736 89
all 16737
imp 16738 89
imp 16739 89
imp 793 16740
imp 16741 89
imp 16742 284
imp 787 16743
all 16744
all 16745
imp 16746 89
imp 783 16747
imp 16748 89
imp 16749 89
all 16750
imp 16751 89
imp 16752 89
all 16753
imp 16754 89
all 16755
all 16756
spec 819 5 2880
spec 16757 1 16758
spec 817 412 16759
spec 16735 2039 16760
* 621 794
s 16762
+ 16763 1
= 16764 13212
imp 16765 89
all 16766
imp 16767 89
+ 13217 16762
= 17 16769
imp 16770 89
all 16771
imp 16772 89
imp 16773 89
imp 16768 16774
imp 16775 89
imp 16776 89
imp 14981 16777
imp 16778 89
imp 16779 89
imp 265 16780
imp 16781 89
imp 16782 89
all 16783
imp 16784 89
imp 16785 89
all 16786
imp 16787 89
imp 13262 1573
all 16789
all 16790
* 628 827
s 16792
+ 16793 1
= 16794 13268
imp 16795 89
all 16796
imp 16797 89
+ 13273 16792
= 17 16799
imp 16800 89
all 16801
imp 16802 89
imp 16803 89
imp 16798 16804
imp 16805 89
imp 16806 89
imp 16791 16807
imp 16808 89
imp 16809 89
imp 265 16810
imp 16811 89
imp 16812 89
all 16813
imp 16814 89
imp 16815 89
all 16816
imp 16817 89
= 127 258
imp 16819 89
all 16820
imp 16821 89
imp 16822 89
imp 256 16823
imp 16824 89
= 285 1338
imp 16826 89
all 16827
imp 16828 89
imp 16829 89
imp 1337 16830
imp 16831 89
imp 15158 16832
imp 13203 16833
all 16834
all 16835
= 127 16769
imp 16837 89
all 16838
imp 16839 89
imp 16840 89
imp 16768 16841
imp 16842 89
imp 16843 89
imp 16836 16844
imp 16845 89
imp 16846 89
imp 16825 16847
imp 16848 89
imp 16849 89
all 16850
imp 16851 89
spec 16816 5 2880
spec 16850 1 2880
= 250 15618
imp 16855 89
all 16856
imp 16857 89
+ 15623 51
= 142 16859
imp 16860 89
all 16861
imp 16862 89
imp 16863 89
imp 16858 16864
imp 16865 89
= 328 893
imp 16867 89
all 16868
imp 16869 89
= 328 1376
imp 16871 89
all 16872
imp 16873 89
* 51 142
s 16875
= 7 16876
imp 16877 89
all 16878
imp 16879 89
* 1 16876
+ 16881 5
= 285 16882
imp 16883 89
all 16884
imp 16885 89
imp 16886 89
imp 16880 16887
imp 16888 89
imp 16889 15614
imp 16874 16890
spec 16713 0 2880
spec 16891 51 16892
spec 356 285 2880
mp 16870 16893 16894
mp 16866 16895 2880
mp 265 2880 16896
= 5 628
imp 16898 89
* 289 285
s 16900
= 950 16901
imp 16902 89
all 16903
imp 16904 89
* 1 16901
+ 16906 948
= 621 16907
imp 16908 89
all 16909
imp 16910 89
imp 16911 89
imp 16905 16912
imp 16913 89
+ 289 1
= 16915 2516
imp 16916 89
all 16917
imp 16918 89
+ 15279 1
= 16920 2987
imp 16921 89
all 16922
imp 16923 89
* 15279 621
s 16925
= 7 16926
imp 16927 89
all 16928
imp 16929 89
* 1 16926
+ 16931 5
= 628 16932
imp 16933 89
all 16934
imp 16935 89
imp 16936 89
imp 16930 16937
imp 16938 89
* 15279 142
s 16940
= 7 16941
imp 16942 89
all 16943
imp 16944 89
* 1 16941
+ 16946 5
= 285 16947
imp 16948 89
all 16949
imp 16950 89
imp 16951 89
imp 16945 16952
imp 16953 89
imp 16939 16954
imp 16924 16955
imp 803 16710
imp 13262 16957
all 16958
spec 16959 6 2880
spec 16956 10879 16960
= 16920 6
imp 16962 89
all 16963
imp 16964 89
imp 8969 16965
spec 190 6 2880
spec 16966 628 16967
mp 1277 16968 2880
mp 16919 16961 16969
* 412 621
s 16971
= 7 16972
imp 16973 89
all 16974
imp 16975 89
* 1 16972
+ 16977 5
= 628 16978
imp 16979 89
all 16980
imp 16981 89
imp 16982 89
imp 16976 16983
imp 16984 89
= 1333 16926
imp 16986 89
all 16987
imp 16988 89
+ 16931 1331
= 628 16990
imp 16991 89
all 16992
imp 16993 89
imp 16994 89
imp 16989 16995
imp 16996 89
imp 16985 16997
imp 6297 16998
* 289 628
s 17000
= 1560 17001
imp 17002 89
all 17003
imp 17004 89
* 1 17001
+ 17006 1558
= 794 17007
imp 17008 89
all 17009
imp 17010 89
imp 17011 89
imp 17005 17012
imp 17013 89
imp 803 17014
imp 2495 17015
all 17016
spec 17017 5 2880
spec 16999 1 17018
mp 1277 17019 2880
all 16959
imp 13316 837
all 17022
all 17023
= 769 2987
imp 17025 89
all 17026
imp 17027 89
imp 728 16985
imp 17028 17029
imp 17024 17030
= 184 4335
imp 17032 89
all 17033
imp 17034 89
* 183 827
s 17036
= 7 17037
imp 17038 89
all 17039
imp 17040 89
* 1 17037
+ 17042 5
= 1330 17043
imp 17044 89
all 17045
imp 17046 89
imp 17047 89
imp 17041 17048
imp 17049 89
imp 17050 803
imp 17035 17051
all 17052
all 17053
imp 16710 803
imp 13262 17055
imp 17054 17056
all 17057
* 183 1330
s 17059
= 7 17060
imp 17061 89
all 17062
imp 17063 89
* 1 17060
+ 17065 5
= 1557 17066
imp 17067 89
all 17068
imp 17069 89
imp 17070 89
imp 17064 17071
imp 17072 89
imp 17073 836
imp 620 17074
all 17075
all 17076
imp 637 836
imp 844 17078
imp 17077 17079
all 17080
all 17081
* 183 1557
s 17083
= 7 17084
imp 17085 89
all 17086
imp 17087 89
* 1 17084
+ 17089 5
= 2150 17090
imp 17091 89
all 17092
imp 17093 89
imp 17094 89
imp 17088 17095
imp 17096 89
= 1330 630
imp 17098 89
all 17099
imp 17100 89
imp 17101 89
imp 627 17102
imp 17103 89
imp 17097 17104
imp 620 17105
all 17106
all 17107
= 794 747
imp 17109 89
all 17110
imp 17111 89
imp 17112 89
imp 745 17113
imp 17114 89
imp 17115 17050
imp 844 17116
imp 17108 17117
all 17118
all 17119
all 17120
* 183 2150
s 17122
= 7 17123
imp 17124 89
all 17125
imp 17126 89
* 1 17123
+ 17128 5
= 3348 17129
imp 17130 89
all 17131
imp 17132 89
imp 17133 89
imp 17127 17134
imp 17135 89
imp 17136 637
imp 620 17137
all 17138
all 17139
imp 851 17073
imp 844 17141
imp 17140 17142
all 17143
all 17144
all 17145
all 17146
= 2496 829
imp 17148 89
all 17149
imp 17150 89
imp 17151 89
imp 826 17152
imp 17153 89
imp 17154 637
imp 620 17155
all 17156
all 17157
= 2150 630
imp 17159 89
all 17160
imp 17161 89
imp 17162 89
imp 627 17163
imp 17164 89
imp 851 17165
imp 844 17166
imp 17158 17167
all 17168
all 17169
all 17170
all 17171
all 17172
spec 860 285 2880
spec 17173 142 17174
spec 17147 127 17175
spec 17121 17 17176
spec 17082 1376 17177
spec 17058 5 17178
spec 17031 1 17179
mp 17021 17180 2880
mp 13158 17181 2880
mp 284 17182 2880
mp 16710 17020 17183
mp 16914 16970 17184
intro 17185
= 25 794
imp 17187 89
all 17188
imp 17189 89
imp 1932 8969
imp 136 17191
spec 225 5 2880
spec 17192 628 17193
spec 16628 628 16629
mp 13158 17195 2880
mp 17190 17194 17196
mp 16899 17197 2880
mp 1277 17186 17198
mp 962 2880 17199
intro 17200
* 17 1330
s 17202
+ 17203 1
s 6
* 17205 142
s 17206
= 17204 17207
imp 17208 89
all 17209
imp 17210 89
* 1 17207
+ 17212 17202
= 285 17213
imp 17214 89
all 17215
imp 17216 89
imp 17217 89
imp 17211 17218
imp 17219 89
subst 1668 5 628 2880 4892
* 13320 142
s 17222
= 1333 17223
imp 17224 89
all 17225
imp 17226 89
* 1 17223
+ 17228 1331
= 285 17229
imp 17230 89
all 17231
imp 17232 89
imp 17233 89
imp 17227 17234
imp 17235 89
* 2516 127
s 17237
= 7 17238
imp 17239 89
all 17240
imp 17241 89
* 1 17238
+ 17243 5
= 142 17244
imp 17245 89
all 17246
imp 17247 89
imp 17248 89
imp 17242 17249
imp 17250 89
= 9808 17238
imp 17252 89
all 17253
imp 17254 89
+ 17243 628
= 142 17256
imp 17257 89
all 17258
imp 17259 89
imp 17260 89
imp 17255 17261
imp 17262 89
* 2987 142
s 17264
= 4225 17265
imp 17266 89
all 17267
imp 17268 89
* 1 17265
+ 17270 794
= 285 17271
imp 17272 89
all 17273
imp 17274 89
imp 17275 89
imp 17269 17276
imp 17277 89
= 7 17265
imp 17279 89
all 17280
imp 17281 89
+ 17270 5
= 285 17283
imp 17284 89
all 17285
imp 17286 89
imp 17287 89
imp 17282 17288
imp 17289 89
imp 17290 9841
imp 17278 17291
* 3175 285
s 17293
= 184 17294
imp 17295 89
all 17296
imp 17297 89
* 1 17294
+ 17299 17
= 621 17300
imp 17301 89
all 17302
imp 17303 89
imp 17304 89
imp 17298 17305
imp 17306 89
= 7 17294
imp 17308 89
all 17309
imp 17310 89
+ 17299 5
= 621 17312
imp 17313 89
all 17314
imp 17315 89
imp 17316 89
imp 17311 17317
imp 17318 89
imp 17319 119
imp 17307 17320
all 17321
= 184 16972
imp 17323 89
all 17324
imp 17325 89
+ 16977 17
= 628 17327
imp 17328 89
all 17329
imp 17330 89
imp 17331 89
imp 17326 17332
imp 17333 89
imp 16985 119
imp 17334 17335
all 17336
all 17337
= 794 571
imp 17339 89
all 17340
imp 17341 89
imp 17342 89
imp 569 17343
imp 17344 89
= 794 721
imp 17346 89
all 17347
imp 17348 89
imp 17349 89
imp 720 17350
imp 17351 89
imp 17352 119
imp 17345 17353
all 17354
all 17355
all 17356
spec 734 127 2880
spec 17357 17 17358
spec 17338 628 17359
spec 17322 621 17360
spec 17292 1 17361
* 2516 285
s 17363
= 9808 17364
imp 17365 89
all 17366
imp 17367 89
* 1 17364
+ 17369 628
= 621 17370
imp 17371 89
all 17372
imp 17373 89
imp 17374 89
imp 17368 17375
imp 17376 89
= 4225 2516
imp 17378 89
all 17379
imp 17380 89
= 4283 2987
imp 17382 89
all 17383
imp 17384 89
* 2987 621
s 17386
= 7 17387
imp 17388 89
all 17389
imp 17390 89
* 1 17387
+ 17392 5
= 628 17393
imp 17394 89
all 17395
imp 17396 89
imp 17397 89
imp 17391 17398
imp 17399 89
imp 17400 17290
imp 17385 17401
spec 16959 628 2880
spec 17402 621 17403
spec 107 1376 2880
mp 17381 17404 17405
mp 17377 17406 2880
mp 17263 17362 17407
= 184 534
imp 17409 89
all 17410
imp 17411 89
* 1 534
+ 17413 17
= 285 17414
imp 17415 89
all 17416
imp 17417 89
imp 17418 89
imp 17412 17419
imp 17420 89
subst 17421 5 628 2880 2880
mp 17251 17408 17422
subst 17236 621 1 17423 2880
subst 17220 628 5 17221 17424
mp 962 2880 17425
intro 17426
mp 16899 17201 17427
intro 17428
dne 17429
intro 17430
intro 17431
gen 17432
gen 17433
mp 14893 2880 17434
mp 16685 17435 2880
intro 17436
mp 16688 16897 17437
intro 17438
mp 16691 16854 17439
intro 17440
mp 16852 16853 17441
intro 17442
intro 17443
mp 16714 2880 2880
intro 17445
intro 17446
mp 16716 2880 17447
intro 17448
dne 17449
mp 16714 17444 17450
intro 17451
mp 16685 2880 2880
intro 17453
intro 17454
mp 16716 2880 17455
intro 17456
dne 17457
mp 16685 17452 17458
intro 17459
mp 16717 17460 2880
mp 16818 2880 17461
intro 17462
gen 17463
mp 16719 2880 17464
intro 17465
dne 17466
mp 16788 2880 17467
intro 17468
gen 17469
mp 16722 16761 17470
intro 17471
dne 17472
intro 17473
mp 783 2880 2880
intro 17475
intro 17476
mp 882 2880 17477
intro 17478
dne 17479
mp 783 17474 17480
intro 17481
mp 880 2880 2880
intro 17483
intro 17484
mp 882 2880 17485
intro 17486
dne 17487
mp 880 17482 17488
intro 17489
mp 883 2880 2880
intro 17491
intro 17492
mp 885 2880 17493
intro 17494
dne 17495
mp 883 17490 17496
intro 17497
mp 885 2880 15565
intro 17499
dne 17500
mp 265 17498 17501
intro 17502
mp 886 17503 2880
mp 16697 2880 17504
intro 17505
gen 17506
mp 888 2880 17507
intro 17508
dne 17509
mp 16671 2880 17510
intro 17511
gen 17512
mp 891 2880 17513
intro 17514
dne 17515
intro 17516
gen 17517
gen 17518
gen 17519
mp 935 16645 17520
intro 17521
* 412 628
s 17523
= 7 17524
imp 17525 89
all 17526
imp 17527 89
* 1 17524
+ 17529 5
= 794 17530
imp 17531 89
all 17532
imp 17533 89
imp 17534 89
imp 17528 17535
imp 17536 89
imp 17537 89
all 17538
imp 836 89
all 17540
imp 17541 89
= 1330 277
imp 17543 89
all 17544
imp 17545 89
imp 17546 89
imp 275 17547
imp 17548 89
imp 17549 89
all 17550
imp 17551 89
all 17552
spec 449 621 2880
spec 17553 285 17554
spec 17542 5 17555
= 184 17524
imp 17557 89
all 17558
imp 17559 89
+ 17529 17
= 794 17561
imp 17562 89
all 17563
imp 17564 89
imp 17565 89
imp 17560 17566
imp 17567 89
* 322 794
s 17569
= 7 17570
imp 17571 89
all 17572
imp 17573 89
* 1 17570
+ 17575 5
= 827 17576
imp 17577 89
all 17578
imp 17579 89
imp 17580 89
imp 17574 17581
imp 17582 89
* 322 621
s 17584
= 184 17585
imp 17586 89
all 17587
imp 17588 89
* 1 17585
+ 17590 17
= 628 17591
imp 17592 89
all 17593
imp 17594 89
imp 17595 89
imp 17589 17596
imp 17597 89
= 7 17585
imp 17599 89
all 17600
imp 17601 89
+ 17590 5
= 628 17603
imp 17604 89
all 17605
imp 17606 89
imp 17607 89
imp 17602 17608
imp 17609 89
imp 17610 119
imp 17598 17611
* 667 628
s 17613
= 184 17614
imp 17615 89
all 17616
imp 17617 89
* 1 17614
+ 17619 17
= 794 17620
imp 17621 89
all 17622
imp 17623 89
imp 17624 89
imp 17618 17625
imp 17626 89
= 7 17614
imp 17628 89
all 17629
imp 17630 89
+ 17619 5
= 794 17632
imp 17633 89
all 17634
imp 17635 89
imp 17636 89
imp 17631 17637
imp 17638 89
imp 17639 119
imp 17627 17640
all 17641
* 412 794
s 17643
= 184 17644
imp 17645 89
all 17646
imp 17647 89
* 1 17644
+ 17649 17
= 827 17650
imp 17651 89
all 17652
imp 17653 89
imp 17654 89
imp 17648 17655
imp 17656 89
= 7 17644
imp 17658 89
all 17659
imp 17660 89
+ 17649 5
= 827 17662
imp 17663 89
all 17664
imp 17665 89
imp 17666 89
imp 17661 17667
imp 17668 89
imp 17669 119
imp 17657 17670
all 17671
all 17672
= 1330 571
imp 17674 89
all 17675
imp 17676 89
imp 17677 89
imp 569 17678
imp 17679 89
= 1330 721
imp 17681 89
all 17682
imp 17683 89
imp 17684 89
imp 720 17685
imp 17686 89
imp 17687 119
imp 17680 17688
all 17689
all 17690
all 17691
spec 734 285 2880
spec 17692 142 17693
spec 17673 17 17694
spec 17642 1 17695
spec 17612 5 17696
= 769 142
imp 17698 89
all 17699
imp 17700 89
= 323 285
imp 17702 89
all 17703
imp 17704 89
imp 17583 17610
imp 17705 17706
imp 787 17051
all 17708
spec 17709 17 2880
spec 17707 1 17710
mp 17701 17711 2880
mp 17537 17712 2880
mp 15278 17697 17713
mp 15453 17714 2880
subst 17583 1 5 17715 2880
mp 17568 2880 17716
intro 17717
gen 17718
mp 17539 17556 17719
intro 17720
dne 17721
intro 17722
intro 17723
intro 17724
gen 17725
gen 17726
gen 17727
gen 17728
gen 17729
gen 17730
gen 17731
mp 861 17522 17732
intro 17733
imp 477 397
imp 361 17735
all 17736
= 5193 5
imp 17738 89
all 17739
imp 17740 89
imp 17741 89
imp 17737 17742
imp 17743 89
imp 17744 89
imp 361 17745
imp 17746 89
imp 17747 89
all 17748
+ 621 127
+ 17750 1
= 17751 5
imp 17752 89
all 17753
imp 17754 89
imp 17755 89
imp 400 17756
imp 17757 89
imp 17758 89
imp 361 17759
imp 17760 89
imp 17761 89
all 17762
imp 17763 89
spec 410 128 2880
spec 17764 5 17765
imp 836 284
imp 947 17767
all 17768
all 17769
imp 17770 89
imp 1194 17771
imp 17772 89
imp 17773 89
all 17774
imp 17775 89
imp 17776 89
all 17777
imp 17778 89
imp 803 754
imp 787 17780
all 17781
all 17782
imp 17783 89
all 17784
imp 12204 397
imp 361 17786
all 17787
imp 836 754
imp 947 17789
all 17790
all 17791
imp 17792 89
all 17793
imp 17794 89
imp 9707 17795
imp 17788 17796
imp 361 17797
imp 17050 754
imp 620 17799
all 17800
all 17801
imp 17802 89
all 17803
imp 17804 89
imp 12319 17805
imp 400 17806
imp 361 17807
all 17808
= 1557 630
imp 17810 89
all 17811
imp 17812 89
imp 17813 89
imp 627 17814
imp 17815 89
imp 17816 754
imp 620 17817
all 17818
all 17819
imp 17820 89
all 17821
imp 17822 89
imp 15324 17823
imp 400 17824
imp 361 17825
all 17826
all 17827
spec 767 142 2880
spec 17828 127 17829
spec 17809 17 17830
spec 17798 1 17831
mp 361 17832 2880
mp 17737 17833 2880
= 1549 17750
imp 17835 89
all 17836
imp 17837 89
imp 17755 9707
imp 17838 17839
imp 123 12319
imp 12283 17841
all 17842
spec 140 142 2880
spec 17843 5190 17844
spec 17840 1 17845
= 5190 5190
spec 5187 5 2880
refl 5190
law 17849
mp 17847 17848 17850
intro 17851
mp 5189 17846 17852
mp 17741 17853 2880
mp 4950 17834 17854
= 9742 1282
imp 17856 89
all 17857
imp 17858 89
+ 1287 285
= 17 17860
imp 17861 89
all 17862
imp 17863 89
imp 17864 89
imp 17859 17865
imp 17866 89
imp 17050 284
imp 1277 17868
all 17869
all 17870
imp 17871 89
imp 17867 17872
imp 17873 89
imp 17874 89
all 17875
imp 17876 89
imp 17877 89
all 17878
imp 17879 89
* 667 127
s 17881
= 323 17882
imp 17883 89
all 17884
imp 17885 89
* 1 17882
+ 17887 142
= 5 17888
imp 17889 89
all 17890
imp 17891 89
imp 17892 89
imp 17886 17893
imp 17894 89
= 142 16703
imp 17896 89
all 17897
imp 17898 89
imp 17899 89
imp 16701 17900
imp 17901 89
= 127 16703
imp 17903 89
all 17904
imp 17905 89
imp 17906 89
imp 16701 17907
imp 17908 89
imp 17902 17909
imp 947 17910
all 17911
all 17912
imp 17913 89
imp 17895 17914
imp 17915 89
imp 17916 89
all 17917
imp 12204 525
imp 361 17919
all 17920
imp 9711 606
imp 361 17922
all 17923
* 893 142
s 17925
= 184 17926
imp 17927 89
all 17928
imp 17929 89
* 1 17926
+ 17931 17
= 5 17932
imp 17933 89
all 17934
imp 17935 89
imp 17936 89
imp 17930 17937
imp 17938 89
= 285 630
imp 17940 89
all 17941
imp 17942 89
imp 17943 89
imp 627 17944
imp 17945 89
imp 17946 644
imp 1277 17947
all 17948
all 17949
imp 17950 89
imp 17939 17951
imp 17952 89
imp 17953 89
all 17954
imp 17955 89
imp 393 17956
imp 17924 17957
imp 602 17958
imp 393 481
imp 361 17960
all 17961
= 5 15446
imp 17963 89
all 17964
imp 17965 89
imp 17966 89
imp 15445 17967
imp 17968 89
= 621 796
imp 17970 89
all 17971
imp 17972 89
imp 17973 89
imp 793 17974
imp 17975 89
= 127 796
imp 17977 89
all 17978
imp 17979 89
imp 17980 89
imp 793 17981
imp 17982 89
imp 17976 17983
imp 620 17984
all 17985
all 17986
imp 17987 89
imp 17969 17988
imp 17989 89
imp 17990 89
all 17991
imp 17992 89
imp 477 17993
imp 17962 17994
imp 473 17995
all 17996
spec 660 1 2880
spec 659 5 17998
spec 17997 127 17999
spec 17959 17 18000
mp 332 18001 2880
mp 17921 18002 2880
= 17751 17
imp 18004 89
all 18005
imp 18006 89
= 128 17750
imp 18008 89
all 18009
imp 18010 89
+ 628 142
= 143 18012
imp 18013 89
all 18014
imp 18015 89
+ 18012 1
= 18017 5
imp 18018 89
all 18019
imp 18020 89
imp 18021 739
imp 18016 18022
spec 4953 5185 4954
spec 18023 5 18024
+ 17 285
= 18026 5185
spec 18009 285 2880
spec 10906 285 10907
mp 18027 18028 18029
intro 18030
mp 18011 18025 18031
mp 18007 18032 2880
mp 132 18003 18033
= 9795 1378
imp 18035 89
all 18036
imp 18037 89
+ 1383 621
= 17 18039
imp 18040 89
all 18041
imp 18042 89
imp 18043 89
imp 18038 18044
imp 18045 89
imp 17073 284
imp 1372 18047
all 18048
all 18049
imp 18050 89
imp 18046 18051
imp 18052 89
imp 18053 89
all 18054
imp 18055 89
imp 18056 89
all 18057
imp 18058 89
spec 18057 1 2880
imp 836 17909
imp 947 18061
all 18062
all 18063
imp 18064 89
imp 17895 18065
imp 18066 89
spec 17875 17 2880
mp 17895 2880 2880
= 285 16978
imp 18070 89
all 18071
imp 18072 89
imp 18073 89
imp 16976 18074
imp 18075 89
= 142 16978
imp 18077 89
all 18078
imp 18079 89
imp 18080 89
imp 16976 18081
imp 18082 89
imp 18076 18083
imp 6281 18084
= 285 796
imp 18086 89
all 18087
imp 18088 89
imp 18089 89
imp 793 18090
imp 18091 89
imp 17976 18092
imp 1372 18093
all 18094
spec 18095 5 2880
spec 18085 1 18096
mp 947 18097 2880
* 412 827
s 18099
= 7 18100
imp 18101 89
all 18102
imp 18103 89
* 1 18100
+ 18105 5
= 1330 18106
imp 18107 89
all 18108
imp 18109 89
imp 18110 89
imp 18104 18111
imp 18112 89
imp 18113 18076
imp 6281 18114
imp 17073 17976
imp 1372 18116
all 18117
spec 18118 5 2880
spec 18115 1 18119
mp 947 18120 2880
mp 836 18121 2880
mp 17902 18098 18122
intro 18123
intro 18124
gen 18125
gen 18126
mp 18064 18069 18127
intro 18128
mp 18067 18068 18129
intro 18130
mp 17877 18060 18131
intro 18132
intro 18133
mp 17913 2880 2880
intro 18135
intro 18136
mp 17915 2880 18137
intro 18138
dne 18139
mp 17913 18134 18140
intro 18141
intro 18069
intro 18143
mp 17915 2880 18144
intro 18145
dne 18146
mp 17895 18142 18147
intro 18148
mp 17916 18149 2880
mp 18059 2880 18150
intro 18151
gen 18152
mp 17918 18034 18153
intro 18154
dne 18155
mp 17880 2880 18156
intro 18157
gen 18158
mp 17785 17855 18159
intro 18160
dne 18161
intro 18162
mp 17741 2880 2880
intro 18164
intro 18165
mp 17743 2880 18166
intro 18167
dne 18168
mp 17741 18163 18169
intro 18170
mp 17737 2880 2880
intro 18172
intro 18173
mp 17743 2880 18174
intro 18175
dne 18176
mp 17737 18171 18177
intro 18178
mp 17744 2880 2880
intro 18180
intro 18181
mp 17746 2880 18182
intro 18183
dne 18184
mp 17744 18179 18185
intro 18186
mp 361 2880 2880
intro 18188
intro 18189
mp 17746 2880 18190
intro 18191
dne 18192
mp 361 18187 18193
intro 18194
mp 17747 18195 2880
mp 17779 2880 18196
intro 18197
gen 18198
mp 17749 17766 18199
intro 18200
dne 18201
gen 18202
gen 18203
gen 18204
gen 18205
mp 820 17734 18206
intro 18207
imp 803 17909
imp 1973 18209
all 18210
all 18211
imp 18212 89
all 18213
imp 18214 89
imp 393 18215
all 18216
spec 18216 5 2880
mp 8842 18218 8864
intro 18219
= 184 322
imp 18221 89
all 18222
imp 18223 89
imp 18224 18209
all 18225
all 18226
imp 18227 89
all 18228
imp 18229 89
imp 532 18230
imp 18216 18231
all 18232
= 2 17
imp 18234 89
all 18235
imp 18236 89
imp 269 755
all 18238
all 18239
imp 18240 89
all 18241
imp 18242 89
imp 18237 18243
ind 18216
= 0 277
imp 18246 89
all 18247
imp 18248 89
imp 18249 89
imp 275 18250
imp 18251 89
imp 16710 18252
imp 269 18253
all 18254
all 18255
spec 18241 0 2880
= 184 17
imp 18258 89
all 18259
imp 18260 89
spec 196 5 2880
= 769 0
imp 18263 89
all 18264
imp 18265 89
imp 112 8969
imp 18266 18267
spec 15333 0 15334
spec 18268 5 18269
mp 269 18270 2880
mp 18237 18271 5905
mp 18261 18262 18272
intro 18273
dne 18274
intro 18275
intro 18276
gen 18277
gen 18278
mp 18256 18257 18279
intro 18280
intro 18281
mp 18244 18245 18282
mp 393 2880 2880
= 184 667
imp 18285 89
all 18286
imp 18287 89
imp 836 644
imp 18288 18289
all 18290
all 18291
imp 18292 89
all 18293
imp 18294 89
imp 16985 89
all 18296
imp 803 89
all 18298
imp 18299 89
= 827 277
imp 18301 89
all 18302
imp 18303 89
imp 18304 89
imp 275 18305
imp 18306 89
imp 18307 89
all 18308
imp 18309 89
all 18310
spec 449 285 2880
spec 18311 142 18312
spec 18300 5 18313
imp 17050 17983
imp 897 18315
all 18316
all 18317
imp 18318 89
all 18319
imp 18320 89
* 322 285
s 18322
= 184 18323
imp 18324 89
all 18325
imp 18326 89
* 1 18323
+ 18328 17
= 5 18329
imp 18330 89
all 18331
imp 18332 89
imp 18333 89
imp 18327 18334
imp 18335 89
imp 18092 17983
imp 787 18337
all 18338
all 18339
imp 18340 89
imp 18336 18341
imp 18342 89
imp 18343 89
all 18344
imp 12204 2024
imp 361 18346
all 18347
* 667 621
s 18349
= 184 18350
imp 18351 89
all 18352
imp 18353 89
* 1 18350
+ 18355 17
= 5 18356
imp 18357 89
all 18358
imp 18359 89
imp 18360 89
imp 18354 18361
imp 18362 89
= 621 829
imp 18364 89
all 18365
imp 18366 89
imp 18367 89
imp 826 18368
imp 18369 89
= 127 829
imp 18371 89
all 18372
imp 18373 89
imp 18374 89
imp 826 18375
imp 18376 89
imp 18370 18377
imp 947 18378
all 18379
all 18380
imp 18381 89
imp 18363 18382
imp 18383 89
imp 18384 89
all 18385
imp 18386 89
imp 12204 18387
imp 18348 18388
imp 9010 18389
imp 393 8648
imp 361 18391
all 18392
= 5 17561
imp 18394 89
all 18395
imp 18396 89
imp 18397 89
imp 17560 18398
imp 18399 89
= 628 17043
imp 18401 89
all 18402
imp 18403 89
imp 18404 89
imp 17041 18405
imp 18406 89
= 127 17043
imp 18408 89
all 18409
imp 18410 89
imp 18411 89
imp 17041 18412
imp 18413 89
imp 18407 18414
imp 620 18415
all 18416
all 18417
imp 18418 89
imp 18400 18419
imp 18420 89
imp 18421 89
all 18422
imp 18423 89
imp 9711 18424
imp 18393 18425
imp 2469 18426
all 18427
= 794 630
imp 18429 89
all 18430
imp 18431 89
imp 18432 89
imp 627 18433
imp 18434 89
imp 18435 644
imp 620 18436
all 18437
all 18438
imp 18439 89
imp 616 18440
imp 18441 89
imp 18442 89
all 18443
imp 18444 89
imp 393 18445
imp 609 18446
imp 602 18447
all 18448
all 18449
spec 660 5 2880
spec 18450 127 18451
spec 18428 17 18452
spec 18390 1 18453
mp 473 18454 2880
= 8 628
imp 18456 89
all 18457
imp 18458 89
imp 18459 2024
imp 361 18460
spec 18461 1 2880
mp 361 18462 2880
= 143 621
imp 18464 89
all 18465
imp 18466 89
imp 4950 123
imp 3309 18468
spec 140 1 2880
spec 139 127 18470
spec 18469 285 18471
mp 477 18472 2880
mp 18467 18473 2880
mp 9711 18463 18474
intro 18475
intro 18476
gen 18477
mp 484 18455 18478
= 2143 142
imp 18480 89
all 18481
imp 18482 89
imp 15324 123
imp 17190 18484
spec 139 621 18470
spec 18485 127 18486
* 322 628
s 18488
= 7 18489
imp 18490 89
all 18491
imp 18492 89
* 1 18489
+ 18494 5
= 794 18495
imp 18496 89
all 18497
imp 18498 89
imp 18499 89
imp 18493 18500
imp 18501 89
= 8 794
imp 18503 89
all 18504
imp 18505 89
imp 18502 18506
= 8 827
imp 18508 89
all 18509
imp 18510 89
imp 836 18511
all 18512
= 8 1330
imp 18514 89
all 18515
imp 18516 89
imp 17549 18517
all 18518
all 18519
spec 665 621 2880
spec 18520 285 18521
spec 18513 17 18522
spec 18507 1 18523
mp 16985 18524 2880
mp 18459 18487 18525
mp 18483 18526 2880
mp 477 18479 18527
imp 17073 18377
imp 5045 18529
all 18530
all 18531
imp 18532 89
all 18533
imp 18534 89
spec 18533 1 2880
= 5 285
imp 18537 89
= 769 628
imp 18539 89
all 18540
imp 18541 89
= 621 17662
imp 18543 89
all 18544
imp 18545 89
imp 18546 89
imp 17661 18547
imp 18548 89
= 142 17662
imp 18550 89
all 18551
imp 18552 89
imp 18553 89
imp 17661 18554
imp 18555 89
imp 18549 18556
imp 18542 18557
= 285 17043
imp 18559 89
all 18560
imp 18561 89
imp 18562 89
imp 17041 18563
imp 18564 89
imp 18407 18565
imp 1277 18566
all 18567
spec 18568 5 2880
spec 18558 1 18569
mp 787 18570 2880
* 412 1330
s 18572
= 7 18573
imp 18574 89
all 18575
imp 18576 89
* 1 18573
+ 18578 5
= 1557 18579
imp 18580 89
all 18581
imp 18582 89
imp 18583 89
imp 18577 18584
imp 18585 89
imp 18586 18549
imp 18542 18587
imp 17097 18407
imp 1277 18589
all 18590
spec 18591 5 2880
spec 18588 1 18592
mp 787 18593 2880
mp 17050 18594 2880
mp 18092 18571 18595
intro 18596
spec 17192 285 17193
spec 16628 285 16629
mp 897 18599 2880
mp 8945 18598 18600
mp 18538 18601 2880
mp 787 18597 18602
mp 17983 2880 18603
intro 18604
* 6 794
s 18606
= 184 18607
imp 18608 89
all 18609
imp 18610 89
* 1 18607
+ 18612 17
= 142 18613
imp 18614 89
all 18615
imp 18616 89
imp 18617 89
imp 18611 18618
imp 18619 89
subst 1668 5 285 2880 4892
* 893 827
s 18622
= 7 18623
imp 18624 89
all 18625
imp 18626 89
* 1 18623
+ 18628 5
= 1330 18629
imp 18630 89
all 18631
imp 18632 89
imp 18633 89
imp 18627 18634
imp 18635 89
* 1376 794
s 18637
= 7 18638
imp 18639 89
all 18640
imp 18641 89
* 1 18638
+ 18643 5
= 142 18644
imp 18645 89
all 18646
imp 18647 89
imp 18648 89
imp 18642 18649
imp 18650 89
= 323 18623
imp 18652 89
all 18653
imp 18654 89
+ 18628 142
= 1330 18656
imp 18657 89
all 18658
imp 18659 89
imp 18660 89
imp 18655 18661
imp 18662 89
* 1376 1330
s 18664
= 9742 18665
imp 18666 89
all 18667
imp 18668 89
* 1 18665
+ 18670 285
= 1557 18671
imp 18672 89
all 18673
imp 18674 89
imp 18675 89
imp 18669 18676
imp 18677 89
= 7 18665
imp 18679 89
all 18680
imp 18681 89
+ 18670 5
= 1557 18683
imp 18684 89
all 18685
imp 18686 89
imp 18687 89
imp 18682 18688
imp 18689 89
imp 18690 3117
imp 18678 18691
* 2516 1557
s 18693
= 184 18694
imp 18695 89
all 18696
imp 18697 89
* 1 18694
+ 18699 17
= 2150 18700
imp 18701 89
all 18702
imp 18703 89
imp 18704 89
imp 18698 18705
imp 18706 89
= 7 18694
imp 18708 89
all 18709
imp 18710 89
+ 18699 5
= 2150 18712
imp 18713 89
all 18714
imp 18715 89
imp 18716 89
imp 18711 18717
imp 18718 89
imp 18719 119
imp 18707 18720
all 18721
* 412 2150
s 18723
= 184 18724
imp 18725 89
all 18726
imp 18727 89
* 1 18724
+ 18729 17
= 3348 18730
imp 18731 89
all 18732
imp 18733 89
imp 18734 89
imp 18728 18735
imp 18736 89
= 7 18724
imp 18738 89
all 18739
imp 18740 89
+ 18729 5
= 3348 18742
imp 18743 89
all 18744
imp 18745 89
imp 18746 89
imp 18741 18747
imp 18748 89
imp 18749 119
imp 18737 18750
all 18751
all 18752
= 2496 571
imp 18754 89
all 18755
imp 18756 89
imp 18757 89
imp 569 18758
imp 18759 89
= 2496 721
imp 18761 89
all 18762
imp 18763 89
imp 18764 89
imp 720 18765
imp 18766 89
imp 18767 119
imp 18760 18768
all 18769
all 18770
all 18771
spec 734 827 2880
spec 18772 794 18773
spec 18753 285 18774
spec 18722 127 18775
spec 18692 1 18776
mp 18663 18777 2880
mp 18636 18778 2880
subst 18651 127 1 18779 2880
intro 18780
* 6 1330
s 18782
= 184 18783
imp 18784 89
all 18785
imp 18786 89
* 1 18783
+ 18788 17
= 1557 18789
imp 18790 89
all 18791
imp 18792 89
imp 18793 89
imp 18787 18794
imp 18795 89
refl 285
law 18797
subst 9408 285 5 18621 18798
subst 18796 5 285 18799 2880
mp 18636 18781 18800
subst 18620 285 5 18621 18801
mp 17983 2880 18802
intro 18803
mp 18538 18605 18804
intro 18805
dne 18806
intro 18807
intro 18808
gen 18809
gen 18810
mp 18318 18536 18811
intro 18812
intro 18813
mp 18340 2880 2880
intro 18815
intro 18816
mp 18342 2880 18817
intro 18818
dne 18819
mp 18340 18814 18820
intro 18821
mp 18336 2880 2880
intro 18823
intro 18824
mp 18342 2880 18825
intro 18826
dne 18827
mp 18336 18822 18828
intro 18829
mp 18343 18830 2880
mp 18535 2880 18831
intro 18832
gen 18833
mp 18345 18528 18834
intro 18835
dne 18836
mp 18321 2880 18837
intro 18838
gen 18839
mp 18297 18314 18840
intro 18841
dne 18842
mp 18295 2880 18843
intro 18844
gen 18845
mp 18214 18284 18846
intro 18847
dne 18848
intro 18849
= 25 183
imp 18851 89
all 18852
imp 18853 89
imp 201 123
imp 18854 18855
spec 139 208 18470
spec 18856 17 18857
spec 117 1 2880
mp 117 18858 18859
mp 532 18860 2880
mp 393 18850 18861
intro 18862
intro 18863
gen 18864
mp 18233 18283 18865
mp 18217 18220 18866
intro 18867
intro 18868
intro 18869
gen 18870
gen 18871
gen 18872
gen 18873
mp 768 18208 18874
intro 18875
+ 579 5
= 18877 285
imp 18878 89
all 18879
imp 18880 89
imp 18881 89
imp 720 18882
imp 18883 89
+ 579 17
= 18885 285
imp 18886 89
all 18887
imp 18888 89
imp 18889 89
imp 569 18890
imp 18891 89
= 769 18323
imp 18893 89
all 18894
imp 18895 89
* 18323 1
+ 18897 127
= 18898 621
imp 18899 89
all 18900
imp 18901 89
imp 18902 89
imp 18896 18903
imp 18904 89
= 7 18323
imp 18906 89
all 18907
imp 18908 89
+ 18897 5
= 18910 621
imp 18911 89
all 18912
imp 18913 89
imp 18914 89
imp 18909 18915
imp 18916 89
imp 18917 1931
imp 18905 18918
* 18350 1
+ 18920 17
= 18921 628
imp 18922 89
all 18923
imp 18924 89
imp 18925 89
imp 18354 18926
imp 18927 89
= 7 18350
imp 18929 89
all 18930
imp 18931 89
+ 18920 5
= 18933 628
imp 18934 89
all 18935
imp 18936 89
imp 18937 89
imp 18932 18938
imp 18939 89
imp 18940 119
imp 18928 18941
all 18942
= 691 794
imp 18944 89
all 18945
imp 18946 89
imp 18947 89
imp 690 18948
imp 18949 89
= 418 794
imp 18951 89
all 18952
imp 18953 89
imp 18954 89
imp 416 18955
imp 18956 89
imp 18957 119
imp 18950 18958
all 18959
all 18960
spec 710 142 2880
spec 18961 270 18962
spec 18943 5 18963
spec 18919 1 18964
+ 18328 5
= 621 18966
imp 18967 89
all 18968
imp 18969 89
imp 18970 89
imp 18909 18971
imp 18972 89
imp 18973 18917
* 623 1
+ 18975 5
= 18976 628
imp 18977 89
all 18978
imp 18979 89
imp 18980 89
imp 627 18981
imp 18982 89
imp 637 18983
all 18984
= 794 277
imp 18986 89
all 18987
imp 18988 89
imp 18989 89
imp 275 18990
imp 18991 89
= 432 794
imp 18993 89
all 18994
imp 18995 89
imp 18996 89
imp 275 18997
imp 18998 89
imp 18992 18999
all 19000
all 19001
spec 715 142 2880
spec 19002 127 19003
spec 18985 17 19004
spec 18974 5 19005
mp 578 19006 2880
mp 18892 18965 19007
spec 18974 1 19005
mp 728 19009 2880
mp 18884 19008 19010
intro 19011
intro 19012
gen 19013
gen 19014
gen 19015
gen 19016
gen 19017
mp 735 18876 19018
intro 19019
mp 275 2880 2880
intro 19021
intro 19022
mp 283 2880 19023
intro 19024
dne 19025
mp 275 2880 19026
mp 281 2880 2880
intro 19028
intro 19029
mp 283 2880 19030
intro 19031
dne 19032
spec 18887 1 2880
* 537 5
+ 19035 17
= 19036 1
subst 5183 142 277 2880 9844
= 19036 42
= 579 570
spec 66 271 2880
spec 19040 1 19041
refl 432
law 19043
subst 19039 431 276 19042 19044
subst 19037 277 142 19038 19045
mp 433 19034 19046
intro 19047
mp 18889 2880 19048
intro 19049
gen 19050
mp 280 19033 19051
intro 19052
dne 19053
mp 436 19027 19054
intro 19055
intro 19056
gen 19057
gen 19058
gen 19059
gen 19060
mp 716 19020 19061
intro 19062
imp 677 89
all 19064
+ 672 17
= 673 19066
= 9830 10905
imp 19068 6251
spec 9836 17 9837
spec 19069 672 19070
+ 15135 142
= 19072 1
* 667 1
+ 19074 127
+ 15135 127
= 19075 19076
= 769 667
imp 19078 89
all 19079
imp 19080 89
= 323 893
imp 19082 89
all 19083
imp 19084 89
+ 967 127
= 19086 621
+ 19074 142
= 19088 621
imp 19089 219
imp 19087 19090
imp 19085 19091
= 9742 1376
imp 19093 89
all 19094
imp 19095 89
+ 1281 142
= 19097 628
* 893 1
+ 19099 285
= 19100 628
imp 19101 219
imp 19098 19102
imp 19096 19103
all 19104
= 9795 2516
imp 19106 89
all 19107
imp 19108 89
+ 1377 285
= 19110 794
* 1376 1
+ 19112 17
= 19113 794
imp 19114 219
imp 19111 19115
imp 19109 19116
all 19117
all 19118
= 323 2987
imp 19120 89
all 19121
imp 19122 89
+ 2517 127
= 19124 827
* 2516 1
+ 19126 17
= 19127 827
imp 19128 219
imp 19125 19129
imp 19123 19130
all 19131
all 19132
all 19133
all 9763
spec 685 285 2880
spec 19135 142 19136
spec 19134 17 19137
spec 19119 127 19138
spec 19105 1 19139
spec 19092 5 19140
mp 19081 19141 2880
mp 677 19142 2880
mp 674 19143 2880
mp 123 4876 19144
= 9742 893
imp 19146 89
all 19147
imp 19148 89
= 19072 621
= 19075 621
imp 19151 393
imp 19150 19152
imp 19149 19153
= 9795 1376
imp 19155 89
all 19156
imp 19157 89
+ 1281 285
= 19159 628
+ 19099 142
= 19161 628
imp 19162 219
imp 19160 19163
imp 19158 19164
all 19165
= 9808 2516
imp 19167 89
all 19168
imp 19169 89
+ 1377 621
= 19171 794
imp 19172 19115
imp 19170 19173
all 19174
all 19175
spec 19134 127 19137
spec 19176 17 19177
spec 19166 5 19178
spec 19154 1 19179
mp 671 19180 2880
mp 674 19181 2880
mp 677 19182 2880
mp 219 19145 19183
subst 1668 5 1 19184 4892
subst 1047 1 5 19185 4464
refl 19066
law 19187
subst 19077 5 1 19186 19188
= 1 19086
refl 676
law 19191
subst 19190 676 285 2880 19192
subst 3510 676 19066 19189 19193
subst 19073 285 19066 19194 2880
mp 19067 19071 19195
mp 6226 2880 19196
intro 19197
gen 19198
mp 19065 2880 19199
intro 19200
dne 19201
mp 37 2880 19202
intro 19203
gen 19204
mp 694 2880 19205
intro 19206
dne 19207
intro 19208
mp 702 2880 2880
intro 19210
intro 19211
mp 704 2880 19212
intro 19213
dne 19214
mp 702 19209 19215
intro 19216
mp 416 2880 2880
intro 19218
intro 19219
mp 704 2880 19220
intro 19221
dne 19222
mp 416 19217 19223
intro 19224
mp 705 19225 2880
intro 19226
mp 695 2880 2880
intro 19228
intro 19229
mp 697 2880 19230
intro 19231
dne 19232
mp 695 19227 19233
intro 19234
intro 11906
intro 19236
mp 697 2880 19237
intro 19238
dne 19239
mp 690 19235 19240
intro 19241
mp 698 19242 2880
intro 19243
intro 19244
gen 19245
gen 19246
gen 19247
gen 19248
mp 711 19063 19249
intro 19250
s 19072
+ 19252 1
= 19253 19072
imp 19254 89
all 19255
imp 19256 89
spec 196 673 2880
+ 19086 1
= 19259 19072
imp 19260 89
all 19261
imp 19262 89
= 19253 19086
imp 19264 89
all 19265
imp 19266 89
+ 15491 285
s 19268
+ 19269 1
* 893 17
+ 19271 142
= 19270 19272
imp 19273 89
all 19274
imp 19275 89
+ 19272 1
= 19277 5
imp 19278 89
all 19279
imp 19280 89
= 19270 5
imp 19282 89
all 19283
imp 19284 89
imp 19281 19285
imp 19276 19286
* 1376 142
+ 19288 621
s 19289
+ 19290 1
= 19291 17
imp 19292 89
all 19293
imp 19294 89
= 19291 5
imp 19296 89
all 19297
imp 19298 89
imp 123 19299
imp 19295 19300
all 19301
s 673
spec 140 19303 2880
spec 19302 676 19304
spec 19287 673 19305
+ 15135 667
+ 19307 1
= 19308 19086
imp 19309 89
all 19310
imp 19311 89
= 19253 19307
imp 19313 89
all 19314
imp 19315 89
+ 15491 893
= 19270 19317
imp 19318 89
all 19319
imp 19320 89
+ 19317 1
= 19322 5
imp 19323 89
all 19324
imp 19325 89
imp 19326 19285
imp 19321 19327
+ 672 322
spec 19302 19329 19304
spec 19328 676 19330
+ 15135 322
+ 19332 1
= 19333 19307
imp 19334 89
all 19335
imp 19336 89
= 19253 19332
imp 19338 89
all 19339
imp 19340 89
+ 15491 667
= 19270 19342
imp 19343 89
all 19344
imp 19345 89
+ 19342 1
= 19347 5
imp 19348 89
all 19349
imp 19350 89
imp 19351 19285
imp 19346 19352
+ 672 412
spec 19302 19354 19304
spec 19353 19329 19355
= 19303 19354
= 19252 1
imp 19358 19285
spec 125 19303 2880
spec 19359 19354 19360
= 1 19332
addS 672 127
law 19363
refl 19354
law 19365
subst 19362 19354 19303 19364 19366
mp 19357 19361 19367
mp 19341 19356 19368
+ 15135 1
= 19370 15135
imp 19371 89
all 19372
imp 19373 89
+ 15491 1
= 19375 15491
imp 19376 89
all 19377
imp 19378 89
+ 15491 5
= 19347 19380
imp 19381 89
all 19382
imp 19383 89
imp 9900 19384
imp 19379 19385
+ 19288 1
= 19387 19288
imp 19388 89
all 19389
imp 19390 89
+ 19288 17
+ 19392 1
+ 19288 5
= 19393 19394
imp 19395 89
all 19396
imp 19397 89
imp 123 19398
imp 19391 19399
all 19400
+ 17363 1
= 19402 127
imp 19403 89
all 19404
imp 19405 89
+ 17363 17
+ 19407 1
= 19408 150
imp 19409 89
all 19410
imp 19411 89
imp 123 19412
imp 19406 19413
all 19414
all 19415
spec 159 672 2880
spec 19416 672 19417
spec 19401 412 19418
spec 19386 322 19419
spec 107 672 2880
mp 19374 19420 19421
mp 671 19422 2880
mp 19337 19369 19423
mp 19316 19331 19424
+ 967 1
= 19426 19086
imp 19427 89
all 19428
imp 19429 89
= 19308 967
imp 19431 89
all 19432
imp 19433 89
= 19322 19271
imp 19435 89
all 19436
imp 19437 89
+ 19271 1
= 19439 5
imp 19440 89
all 19441
imp 19442 89
imp 19443 19326
imp 19438 19444
+ 19288 1376
+ 19446 1
= 19447 17
imp 19448 89
all 19449
imp 19450 89
= 19447 5
imp 19452 89
all 19453
imp 19454 89
imp 123 19455
imp 19451 19456
all 19457
spec 140 19329 2880
spec 19458 675 19459
spec 19445 676 19460
* 667 183
+ 19462 1
= 19463 967
imp 19464 89
all 19465
imp 19466 89
= 19308 19462
imp 19468 89
all 19469
imp 19470 89
* 893 412
= 19322 19472
imp 19473 89
all 19474
imp 19475 89
+ 19472 1
= 19477 5
imp 19478 89
all 19479
imp 19480 89
imp 19481 19326
imp 19476 19482
* 322 6
spec 19458 19484 19459
spec 19483 675 19485
= 19329 19484
= 19307 1
imp 19488 19326
spec 125 19329 2880
spec 19489 19484 19490
= 1 19462
mulS 322 5
law 19493
refl 19484
law 19495
subst 19492 19484 19329 19494 19496
mp 19487 19491 19497
mp 19471 19486 19498
= 19477 1281
imp 19500 89
all 19501
imp 19502 89
imp 8969 19503
imp 15490 19504
= 9808 1376
imp 19506 89
all 19507
imp 19508 89
* 1376 17
+ 19510 1
= 19511 1377
imp 19512 89
all 19513
imp 19514 89
imp 123 19515
imp 19509 19516
all 19517
= 4225 127
imp 19519 89
all 19520
imp 19521 89
* 2516 17
+ 19523 1
= 19524 163
imp 19525 89
all 19526
imp 19527 89
imp 123 19528
imp 19522 19529
all 19530
all 19531
spec 172 322 2880
spec 19532 322 19533
spec 19518 6 19534
spec 19505 1 19535
mp 15486 19536 15524
mp 201 19537 2880
mp 19467 19499 19538
mp 19434 19461 19539
= 676 676
spec 19428 17 2880
mp 19541 19542 19192
intro 19543
mp 19430 19540 19544
mp 19312 19425 19545
mp 19267 19306 19546
= 676 673
= 19086 1
imp 19549 19281
spec 125 676 2880
spec 19550 673 19551
= 1 19072
refl 673
law 19554
subst 19553 673 285 2880 19555
subst 19549 285 673 19556 2880
mp 19548 19552 19557
mp 19263 19547 19558
mp 19257 19258 19559
intro 19560
imp 219 89
spec 351 1 2880
spec 350 5 19563
mp 19562 19564 2880
mp 201 19561 19565
intro 19566
dne 19567
intro 19568
intro 19569
intro 19570
gen 19571
gen 19572
gen 19573
gen 19574
gen 19575
gen 19576
mp 686 19251 19577
intro 19578
+ 5 276
= 19580 142
spec 3307 276 2880
* 5 537
+ 17 19583
= 19584 1
spec 9441 276 9442
subst 19585 277 142 19038 19586
mp 19581 19582 19587
intro 19588
mp 3309 2880 19589
intro 19590
gen 19591
mp 280 19033 19592
intro 19593
dne 19594
intro 19595
gen 19596
gen 19597
gen 19598
gen 19599
mp 666 19579 19600
intro 19601
s 9787
* 19603 1
* 18323 17
s 19605
= 19604 19606
imp 19607 89
all 19608
imp 19609 89
imp 1884 19610
all 19611
imp 19612 89
all 19613
imp 219 481
imp 361 19615
all 19616
* 6 621
s 19618
* 19619 1
* 16972 17
s 19621
= 19620 19622
imp 19623 89
all 19624
imp 19625 89
imp 532 19626
all 19627
imp 19628 89
all 19629
imp 19630 89
imp 19617 19631
imp 473 19632
spec 551 17 2880
spec 19633 5 19634
mp 602 19635 2880
mp 609 19636 2880
+ 18328 127
= 5 19638
imp 19639 89
all 19640
imp 19641 89
imp 19642 89
imp 18896 19643
imp 19644 89
imp 803 17983
imp 787 19646
all 19647
all 19648
imp 19649 89
imp 19645 19650
imp 19651 89
imp 19652 89
all 19653
imp 19654 89
s 19035
* 536 285
+ 19657 17
* 19656 19658
+ 285 19659
= 19660 571
imp 19661 89
all 19662
imp 19663 89
imp 19664 89
imp 569 19665
imp 19666 89
* 18350 127
s 19668
* 18349 628
+ 19670 142
* 19669 19671
+ 628 19672
= 19673 630
imp 19674 89
all 19675
imp 19676 89
imp 19677 89
imp 627 19678
imp 19679 89
imp 637 19680
imp 620 19681
all 19682
all 19683
imp 19684 89
imp 19667 19685
imp 19686 89
s 431
* 270 142
+ 19689 5
* 19688 19690
+ 142 19691
spec 19653 19692 2880
= 25 536
imp 19694 89
all 19695
imp 19696 89
imp 136 16627
spec 190 5 2880
spec 19698 270 19699
= 143 536
imp 19701 89
all 19702
imp 19703 89
imp 4950 136
imp 9699 19705
imp 123 739
imp 1409 19707
all 19708
spec 140 5 2880
spec 19709 127 19710
spec 19706 270 19711
mp 3111 19712 2880
+ 16875 1
= 19714 536
imp 19715 89
all 19716
imp 19717 89
= 143 16875
imp 19719 89
all 19720
imp 19721 89
* 51 285
= 1424 19723
imp 19724 89
all 19725
imp 19726 89
+ 19723 1
= 19728 5
imp 19729 89
all 19730
imp 19731 89
imp 19732 4950
imp 19727 19733
imp 123 9707
imp 12251 19735
all 19736
spec 140 127 2880
spec 19737 15617 19738
spec 19734 270 19739
= 127 15617
spec 11487 15617 11488
= 1 16875
spec 56 127 2880
refl 15617
law 19745
subst 19743 15617 127 19744 19746
mp 19741 19742 19747
mp 19722 19740 19748
= 143 142
imp 19750 89
all 19751
imp 19752 89
= 19728 672
imp 19754 89
all 19755
imp 19756 89
imp 4950 19757
imp 9655 19758
= 328 667
imp 19760 89
all 19761
imp 19762 89
+ 15221 1
= 19764 967
imp 19765 89
all 19766
imp 19767 89
imp 123 19768
imp 19763 19769
all 19770
= 19764 163
imp 19772 89
all 19773
imp 19774 89
imp 123 19775
imp 602 19776
all 19777
all 19778
spec 172 51 2880
spec 19779 183 19780
spec 19771 127 19781
spec 19759 127 19782
spec 356 17 2880
mp 9651 19783 19784
spec 107 127 2880
mp 19753 19785 19786
mp 19718 19749 19787
mp 19704 19713 19788
mp 19697 19700 19789
mp 569 2880 19790
* 1 19690
+ 19792 142
* 19793 271
+ 19794 5
= 19692 19795
spec 19662 19793 2880
s 579
* 19798 19658
+ 285 19799
* 1 19658
+ 19801 285
* 19802 537
+ 19803 17
= 19800 19804
s 18897
* 18322 621
+ 19807 5
* 19806 19808
+ 621 19809
* 1 19808
+ 19811 621
* 19812 18323
+ 19813 5
= 19810 19814
all 19815
s 18920
* 18349 17
+ 19818 5
* 19817 19819
+ 17 19820
* 1 19819
+ 19822 17
* 19823 18350
+ 19824 5
= 19821 19825
all 19826
all 19827
spec 564 270 2880
spec 19828 142 19829
spec 19816 5 19830
spec 19805 1 19831
mp 19796 19797 19832
intro 19833
mp 19664 19791 19834
intro 19835
mp 19667 2880 19836
= 18975 19672
imp 19838 89
all 19839
imp 19840 89
* 17524 1
= 19842 5
imp 19843 89
all 19844
imp 19845 89
+ 794 5
= 19847 17561
imp 19848 89
all 19849
imp 19850 89
imp 19851 89
imp 17560 19852
imp 19853 89
imp 19846 19854
imp 17568 19855
+ 19807 127
* 19606 19857
= 184 17570
imp 19859 89
all 19860
imp 19861 89
+ 17575 17
= 827 19863
imp 19864 89
all 19865
imp 19866 89
imp 19867 89
imp 19862 19868
imp 19869 89
* 17570 1
= 19871 5
imp 19872 89
all 19873
imp 19874 89
+ 827 5
= 19876 19863
imp 19877 89
all 19878
imp 19879 89
imp 19880 89
imp 19862 19881
imp 19882 89
imp 19875 19883
imp 19870 19884
all 19885
= 184 18100
imp 19887 89
all 19888
imp 19889 89
+ 18105 17
= 1330 19891
imp 19892 89
all 19893
imp 19894 89
imp 19895 89
imp 19890 19896
imp 19897 89
* 18100 1
= 19899 5
imp 19900 89
all 19901
imp 19902 89
+ 1330 5
= 19904 19891
imp 19905 89
all 19906
imp 19907 89
imp 19908 89
imp 19890 19909
imp 19910 89
imp 19903 19911
imp 19898 19912
all 19913
all 19914
= 1557 571
imp 19916 89
all 19917
imp 19918 89
imp 19919 89
imp 569 19920
imp 19921 89
+ 1557 5
= 19923 571
imp 19924 89
all 19925
imp 19926 89
imp 19927 89
imp 569 19928
imp 19929 89
imp 583 19930
imp 19922 19931
all 19932
all 19933
all 19934
spec 597 621 2880
spec 19935 285 19936
spec 19915 5 19937
spec 19886 1 19938
spec 19856 19858 19939
mp 637 19940 2880
= 18975 19669
imp 19942 89
all 19943
imp 19944 89
* 893 628
s 19946
* 19947 142
s 19948
= 19842 19949
imp 19950 89
all 19951
imp 19952 89
* 19949 5
= 19842 19954
imp 19955 89
all 19956
imp 19957 89
imp 19953 19958
= 19871 17
imp 19960 89
all 19961
imp 19962 89
= 19871 69
imp 19964 89
all 19965
imp 19966 89
imp 19963 19967
all 19968
spec 381 19603 2880
spec 19969 19606 19970
spec 19959 19857 19971
* 6 628
s 19973
* 19974 1
= 19975 19949
imp 19976 89
all 19977
imp 19978 89
imp 6245 19979
spec 19980 5 2880
mp 620 19981 2880
mp 19945 19972 19982
mp 19841 19941 19983
intro 19984
intro 19985
gen 19986
gen 19987
mp 19684 19837 19988
intro 19989
mp 19687 19693 19990
intro 19991
mp 19655 2880 19992
intro 19993
gen 19994
mp 19614 19637 19995
intro 19996
dne 19997
intro 19998
intro 19999
intro 20000
gen 20001
gen 20002
gen 20003
gen 20004
mp 661 19602 20005
intro 20006
mp 569 2880 2880
intro 20008
intro 20009
mp 577 2880 20010
intro 20011
dne 20012
mp 569 2880 20013
mp 575 2880 2880
intro 20015
intro 20016
mp 577 2880 20017
intro 20018
dne 20019
= 6962 19638
imp 20021 89
all 20022
imp 20023 89
= 18897 17
imp 20025 89
all 20026
+ 628 127
+ 18355 142
= 20028 20029
imp 20030 89
all 20031
imp 20032 89
* 8 18323
+ 20034 127
= 6962 20035
spec 20031 8 2880
* 18 18350
+ 20038 142
= 10905 20039
* 5 18323
+ 20041 127
refl 621
law 20043
subst 2134 621 20042 2880 20044
* 17 18350
+ 20046 142
+ 20047 1
= 20048 20039
* 18350 5
= 1 20050
refl 18897
law 20052
subst 20051 18897 17 2880 20053
subst 1705 17 18897 20054 4841
+ 20047 20050
= 20056 1
* 1 8560
* 5 8560
+ 286 127
+ 20059 20060
+ 5 20061
+ 5100 20062
+ 20058 20063
+ 1 20064
= 1 20039
= 20039 1
+ 20059 286
+ 5 20068
+ 5100 20069
+ 20058 20070
+ 1 20071
+ 20072 127
* 5 8622
* 17 8622
+ 20075 10492
+ 17 20076
+ 1070 20077
+ 20074 20078
+ 5 20079
+ 20080 142
= 20081 1
+ 20071 127
+ 1 20083
+ 20079 142
+ 5 20085
= 20086 8
= 20085 1
+ 20070 127
+ 20058 20089
+ 20078 142
+ 20074 20091
+ 20074 1
= 20092 20093
= 20091 1
+ 20069 127
+ 5100 20096
+ 20077 142
+ 1070 20098
+ 1070 1
= 20099 20100
= 20098 1
+ 20068 127
+ 5 20103
+ 20076 142
+ 17 20105
= 20106 25
+ 20076 1
+ 10492 1
+ 20075 20109
= 20108 20110
* 621 628
* 127 20112
+ 20113 5
+ 20114 1
+ 20113 8
= 20115 20116
all 20117
spec 23 20059 2880
spec 20118 286 20119
spec 20111 127 20120
refl 20104
law 20122
subst 20107 20103 20061 20121 20123
+ 20077 1
+ 17 20108
= 20125 20126
+ 127 8
= 174 20128
all 20129
spec 23 5 2880
spec 20130 20068 20131
spec 20127 127 20132
subst 20102 20104 20062 20124 20133
refl 20097
law 20135
subst 20101 20096 20062 20134 20136
+ 20078 1
+ 1070 20125
= 20138 20139
+ 10627 5
+ 20141 1
+ 10627 8
= 20142 20143
all 20144
spec 23 5100 2880
spec 20145 20069 20146
spec 20140 127 20147
subst 20095 20097 20063 20137 20148
refl 20090
law 20150
subst 20094 20089 20063 20149 20151
+ 20079 1
+ 20074 20138
= 20153 20154
* 17 20112
+ 20156 5
+ 20157 1
+ 20156 8
= 20158 20159
all 20160
spec 23 20058 2880
spec 20161 20070 20162
spec 20155 127 20163
subst 20088 20090 20064 20152 20164
refl 20084
law 20166
subst 20087 20083 20064 20165 20167
+ 20080 1
+ 5 20153
= 20169 20170
spec 23 1 2880
spec 22 20071 20172
spec 20171 127 20173
subst 20082 20084 20065 20168 20174
= 20039 9830
= 20038 1
+ 8560 285
+ 51 20178
* 13 20179
+ 8622 621
+ 51 20181
* 11321 20182
= 20183 1
+ 20058 5100
+ 1 20185
+ 20186 20069
+ 20074 1070
+ 5 20188
+ 20189 20077
= 20190 1
+ 20185 20069
+ 1 20192
+ 20188 20077
+ 5 20194
= 20195 8
+ 20188 1
+ 20074 20100
= 20197 20198
spec 20161 5100 20162
spec 20199 20069 20200
refl 20193
law 20202
subst 20196 20192 20071 20201 20203
+ 20189 1
+ 5 20197
= 20205 20206
spec 22 20185 20172
spec 20207 20069 20208
subst 20191 20193 20072 20204 20209
* 1 20179
* 5 20179
+ 20211 20212
* 5 20182
* 17 20182
+ 20214 20215
= 20216 1
+ 20186 20212
+ 20189 20215
= 20219 20205
= 20215 1
* 5 51
* 5 20178
+ 20222 20223
* 17 20181
+ 8329 20225
= 20226 1
+ 5 20223
+ 17 20225
= 20229 25
+ 8622 1
* 17 20231
+ 20075 70
= 20232 20233
* 127 8
+ 163 370
= 20235 20236
all 20237
spec 74 5 2880
spec 20238 8560 20239
spec 20234 285 20240
refl 20228
law 20242
subst 20230 20223 20068 20241 20243
+ 1 20225
= 20226 20245
refl 20224
law 20247
subst 20246 20222 5 14267 20248
subst 20227 20228 20069 20244 20249
* 17 328
+ 8329 70
= 20251 20252
spec 20238 51 20239
spec 20253 20178 20254
subst 20221 20224 20069 20250 20255
refl 20218
law 20257
subst 20220 20212 20069 20256 20258
+ 1 20215
= 20216 20260
= 20214 1
* 1 20178
+ 52 20263
* 5 20181
+ 20222 20265
= 20266 1
+ 1 20263
+ 5 20265
= 20269 8
* 5 20231
+ 20074 59
= 20271 20272
spec 74 1 2880
spec 73 8560 20274
spec 20273 285 20275
refl 20268
law 20277
subst 20270 20263 20185 20276 20278
+ 1 20265
= 20266 20280
refl 20264
law 20282
subst 20281 52 1 4826 20283
subst 20267 20268 20186 20279 20284
* 5 328
+ 20222 59
= 20286 20287
spec 73 51 20274
spec 20288 20178 20289
subst 20262 20264 20186 20285 20290
refl 20213
law 20292
subst 20261 20211 20186 20291 20293
subst 20217 20218 20187 20259 20294
* 11321 1
+ 59 70
= 20296 20297
spec 80 1 2880
spec 79 5 20299
spec 20298 20179 20300
subst 20184 20213 20187 20295 20301
subst 20184 20187 20072 20210 20302
* 13 18323
* 11321 18350
= 20305 20296
= 18350 1
+ 20178 51
+ 20181 51
= 20309 1
+ 51 285
+ 8560 20311
+ 8622 328
+ 51 20231
= 20313 20314
+ 20112 8
+ 20112 1
+ 5 20317
= 20316 20318
all 20319
spec 34 8560 2880
spec 20320 51 20321
spec 20315 285 20322
+ 8560 14563
+ 621 51
+ 8622 20325
= 20326 20231
spec 10977 51 10978
refl 20324
law 20329
subst 20327 14563 20311 20328 20330
+ 20181 1
+ 8622 1549
= 20332 20333
+ 20112 5
+ 20335 1
= 20336 20316
all 20337
spec 23 8560 2880
spec 20338 285 20339
spec 20334 51 20340
subst 20310 20324 20312 20331 20341
subst 20310 20312 20179 20323 20342
s 20178
= 1 20309
+ 20178 0
s 20346
+ 20181 0
s 20348
= 20349 208
add0 20178
law 20351
refl 20347
law 20353
subst 20350 20346 20178 20352 20354
addS 20178 0
law 20356
subst 20310 20347 20344 20355 20357
refl 20308
law 20359
subst 20345 20308 20344 20358 20360
= 18350 208
= 18349 1
* 14549 285
* 20311 621
= 20365 1
+ 285 8560
spec 10977 8560 10978
+ 19723 8560
* 51 621
+ 20370 8622
+ 1 8622
= 20371 20372
spec 56 285 2880
refl 20369
law 20375
subst 20373 19723 285 20374 20376
* 20311 1
+ 55 1363
= 20378 20379
+ 51 5
* 20381 1
+ 55 59
= 20382 20383
all 20384
spec 80 51 2880
spec 20385 142 20386
spec 20380 285 20387
subst 20366 20369 20367 20377 20388
subst 20366 20367 20178 20368 20389
= 18349 5753
= 667 1
= 1 14563
= 14563 1
+ 142 0
s 20395
= 14179 208
add0 142
law 20398
refl 20396
law 20400
subst 20397 20395 142 20399 20401
addS 142 0
law 20403
subst 20394 20396 322 20402 20404
refl 14561
law 20406
subst 20393 14561 322 20405 20407
subst 20392 14561 14549 14566 20408
refl 18322
law 20410
subst 20391 322 14549 20409 20411
subst 20363 20364 20178 20390 20412
refl 18323
law 20414
subst 20362 18322 20178 20413 20415
subst 20307 20344 20308 20361 20416
subst 20307 20308 20179 20343 20417
refl 20304
law 20419
subst 20306 18323 20179 20418 20420
= 20038 18355
refl 20034
law 20423
subst 20422 8 13 11347 20424
subst 20177 20304 20180 20421 20425
subst 20177 20180 20072 20303 20426
refl 20035
law 20428
subst 20176 20034 20072 20427 20429
subst 20067 20073 20065 20175 20430
subst 20066 20035 20065 20431 20429
+ 20062 20186
+ 10492 142
+ 20075 20434
+ 17 20435
+ 20436 20189
= 20437 1
+ 5100 20061
+ 20058 20439
+ 1 20440
+ 5 20441
+ 1070 20435
+ 20074 20443
+ 5 20444
+ 17 20445
= 20446 1
+ 5 20440
+ 1 20448
+ 17 20444
+ 5 20450
= 20451 8
= 20450 1
+ 5 20439
+ 20058 20454
+ 17 20443
+ 20074 20456
= 20457 20093
+ 17 20100
+ 1070 25
= 20459 20460
+ 5 128
= 20128 20462
all 20463
spec 34 5 2880
spec 20464 5100 20465
spec 20461 20061 20466
refl 20455
law 20468
subst 20458 20454 20063 20467 20469
+ 17 20093
+ 20074 25
= 20471 20472
spec 20464 20058 20465
spec 20473 20439 20474
subst 20453 20455 20064 20470 20475
refl 20449
law 20477
subst 20452 20448 20064 20476 20478
spec 20464 1 20465
spec 32 20440 20480
subst 20447 20449 20065 20479 20481
+ 20061 20186
+ 5 20483
+ 20435 20189
+ 17 20485
= 20486 25
= 20485 1
+ 5100 20060
+ 20058 20489
+ 1 20490
+ 20059 20491
+ 1070 20434
+ 20074 20493
+ 5 20494
+ 20075 20495
= 20496 1
+ 20059 20490
+ 1 20498
+ 20075 20494
+ 5 20500
= 20501 8
= 20500 1
+ 20059 20489
+ 20058 20504
+ 20075 20493
+ 20074 20506
= 20507 20093
+ 20075 20100
+ 20075 1
+ 1070 20510
= 20509 20511
+ 20113 1
+ 5 20513
= 20116 20514
all 20515
spec 34 20059 2880
spec 20516 5100 20517
spec 20512 20060 20518
refl 20505
law 20520
subst 20508 20504 20439 20519 20521
+ 20075 20093
+ 20074 20510
= 20523 20524
spec 20516 20058 20517
spec 20525 20489 20526
subst 20503 20505 20440 20522 20527
refl 20499
law 20529
subst 20502 20498 20440 20528 20530
+ 20075 8
+ 5 20510
= 20532 20533
spec 20516 1 20517
spec 20534 20490 20535
subst 20497 20499 20441 20531 20536
+ 20060 20186
+ 20059 20538
+ 20434 20189
+ 20075 20540
= 20541 20510
= 20540 1
+ 5100 127
+ 20058 20544
+ 1 20545
+ 286 20546
+ 1070 142
+ 20074 20548
+ 5 20549
+ 10492 20550
= 20551 1
+ 286 20545
+ 1 20553
+ 10492 20549
+ 5 20555
= 20556 8
= 20555 1
+ 286 20544
+ 20058 20559
+ 10492 20548
+ 20074 20561
= 20562 20093
+ 10492 20100
+ 1070 20109
= 20564 20565
+ 10555 8
+ 10555 1
+ 5 20568
= 20567 20569
all 20570
spec 34 286 2880
spec 20571 5100 20572
spec 20566 127 20573
refl 20560
law 20575
subst 20563 20559 20489 20574 20576
+ 10492 20093
+ 20074 20109
= 20578 20579
spec 20571 20058 20572
spec 20580 20544 20581
subst 20558 20560 20490 20577 20582
refl 20554
law 20584
subst 20557 20553 20490 20583 20585
+ 10492 8
+ 5 20109
= 20587 20588
spec 20571 1 20572
spec 20589 20545 20590
subst 20552 20554 20491 20586 20591
+ 127 20186
+ 286 20593
+ 142 20189
+ 10492 20595
= 20596 20109
= 20595 1
+ 127 20185
+ 1 20599
+ 142 20188
+ 5 20601
= 20602 8
= 20601 1
+ 127 5100
+ 20058 20605
+ 142 1070
+ 20074 20607
= 20608 20093
spec 10500 5100 10501
refl 20606
law 20611
subst 20609 20605 20544 20610 20612
+ 142 20093
+ 20074 143
= 20614 20615
+ 285 8
+ 5 1424
= 20617 20618
all 20619
spec 34 127 2880
spec 20620 20058 20621
spec 20616 5100 20622
subst 20604 20606 20545 20613 20623
refl 20600
law 20625
subst 20603 20599 20545 20624 20626
spec 20620 1 20621
spec 14556 20185 20628
subst 20598 20600 20546 20627 20629
refl 20594
law 20631
subst 20597 20593 20546 20630 20632
+ 20434 1
+ 10492 143
= 20634 20635
+ 10555 5
+ 20637 1
= 20638 20567
all 20639
spec 23 286 2880
spec 20640 127 20641
spec 20636 20186 20642
subst 20543 20594 20547 20633 20643
subst 20543 20547 20491 20592 20644
refl 20539
law 20646
subst 20542 20538 20491 20645 20647
+ 20435 1
+ 20075 20634
= 20649 20650
spec 20118 20060 20119
spec 20651 20186 20652
subst 20488 20539 20492 20648 20653
subst 20488 20492 20441 20537 20654
refl 20484
law 20656
subst 20487 20483 20441 20655 20657
+ 20436 1
+ 17 20649
= 20659 20660
spec 20130 20061 20131
spec 20661 20186 20662
subst 20438 20484 20442 20658 20663
subst 20438 20442 20065 20482 20664
+ 20062 18897
+ 20436 20050
= 20667 20659
= 20050 1
* 20179 1
* 20182 5
= 20671 1
* 20178 1
+ 55 20673
* 20181 5
+ 251 20675
= 20676 1
+ 1 20673
+ 5 20675
= 20679 8
= 20675 1
+ 13737 1363
* 8622 5
+ 20683 6265
= 20684 1
+ 20058 1363
+ 20074 6265
= 20687 20093
= 1600 5753
spec 66 285 2880
spec 20689 1 20690
refl 20686
law 20692
subst 20688 1363 5100 20691 20693
= 20684 11635
= 20683 1
* 142 5100
* 285 1070
= 20698 1
* 5077 285
* 286 1
* 5 1363
= 20701 20702
spec 85 142 7779
spec 20703 285 20704
* 1006 285
* 1790 621
= 20707 5753
spec 13707 1 13708
refl 20706
law 20710
subst 20708 1006 5077 20709 20711
= 1 20707
spec 15738 1 15739
spec 7837 285 20714
subst 20713 20706 20697 20715 20711
subst 20699 20706 20700 20712 20716
subst 20699 20700 20058 20705 20717
* 285 6265
= 20719 1363
refl 13738
law 20721
subst 20720 1363 5100 20691 20722
* 8622 1
* 285 1600
= 20724 20725
spec 15738 285 15739
spec 20726 1 20727
subst 20696 13738 20697 20723 20728
subst 20696 20697 20058 20718 20729
refl 20682
law 20731
subst 20695 13737 20058 20730 20732
subst 20685 20686 20185 20694 20733
* 20181 1
+ 20724 1600
= 20735 20736
* 20335 1
* 20112 1
+ 20739 59
= 20738 20740
all 20741
spec 80 8560 2880
spec 20742 285 20743
spec 20737 1 20744
subst 20681 20682 20185 20734 20745
refl 20678
law 20747
subst 20680 20673 20185 20746 20748
+ 1 20675
= 20676 20750
refl 20674
law 20752
subst 20751 55 1 16070 20753
subst 20677 20678 20186 20749 20754
* 20182 1
+ 55 20735
= 20756 20757
spec 20385 20178 20386
spec 20758 1 20759
subst 20672 20674 20186 20755 20760
= 20050 64
subst 20762 18323 20179 20418 20053
subst 20669 20670 20186 20761 20763
refl 20666
law 20765
subst 20668 18897 20186 20764 20766
+ 1 20050
= 20056 20768
= 20047 1
= 20047 9830
= 20046 1
= 20046 70
refl 20041
law 20774
subst 20773 18323 20179 20418 20775
subst 20772 20212 20069 20256 20776
refl 20042
law 20778
subst 20771 20041 20069 20777 20779
subst 20770 20096 20062 20134 20780
+ 20042 18897
refl 20782
law 20783
subst 20769 20042 20062 20781 20784
subst 20057 20666 20433 20767 20785
subst 20057 20433 20065 20665 20786
subst 20057 20065 20035 20432 20787
subst 20049 18897 17 20055 20788
subst 20040 20042 621 20045 20789
mp 20036 20037 20790
intro 20791
mp 20033 2880 20792
intro 20793
gen 20794
mp 20027 2880 20795
intro 20796
dne 20797
mp 20024 2880 20798
intro 20799
gen 20800
mp 574 20020 20801
intro 20802
dne 20803
mp 588 20014 20804
intro 20805
intro 20806
intro 20807
gen 20808
gen 20809
gen 20810
gen 20811
gen 20812
mp 598 20007 20813
intro 20814
* 770 1917
+ 127 20816
= 20817 1
* 127 127
* 17 20819
* 1 20820
+ 17 2044
+ 5 20822
+ 20821 20823
+ 7768 20824
+ 7759 20825
+ 64 20826
* 5 1917
+ 20828 127
* 20829 322
+ 20830 17
= 1 20831
= 20831 1
+ 20821 20822
+ 7768 20834
+ 7759 20835
+ 64 20836
+ 20837 5
* 5 2039
* 142 142
* 127 20840
* 5 20841
+ 127 7770
+ 20842 20843
+ 7771 20844
+ 20839 20845
+ 7775 20846
+ 20847 17
= 20848 1
+ 20836 5
+ 64 20850
+ 20846 17
+ 7775 20852
+ 7775 1
= 20853 20854
= 20852 1
+ 20835 5
+ 7759 20857
+ 20845 17
+ 20839 20859
+ 20839 1
= 20860 20861
= 20859 1
+ 20834 5
+ 7768 20864
+ 20844 17
+ 7771 20866
+ 7771 1
= 20867 20868
= 20866 1
+ 20822 5
+ 20821 20871
+ 20843 17
+ 20842 20873
+ 20842 1
= 20874 20875
= 20873 1
+ 5 2044
+ 17 20878
+ 127 25
+ 17 128
= 20880 20881
spec 14557 5 14558
spec 20882 2044 20883
+ 2044 5
+ 17 20885
+ 7770 17
+ 127 20887
= 20888 128
+ 7770 1
+ 1 7770
= 20890 20891
spec 15 2044 2880
spec 20892 5 20893
refl 20886
law 20895
subst 20889 20885 20878 20894 20896
+ 20843 1
+ 127 20890
= 20898 20899
spec 14573 2044 14574
spec 20900 5 20901
subst 20877 20886 20879 20897 20902
subst 20877 20879 20823 20884 20903
refl 20872
law 20905
subst 20876 20871 20823 20904 20906
+ 20844 1
+ 20842 20898
= 20908 20909
* 285 285
* 142 20911
* 17 20912
+ 20913 5
+ 20914 1
+ 20913 8
= 20915 20916
all 20917
spec 23 20821 2880
spec 20918 20822 20919
spec 20910 5 20920
subst 20870 20872 20824 20907 20921
refl 20865
law 20923
subst 20869 20864 20824 20922 20924
+ 20845 1
+ 7771 20908
= 20926 20927
* 17 8560
+ 20929 5
+ 20930 1
+ 20929 8
= 20931 20932
all 20933
spec 23 7768 2880
spec 20934 20834 20935
spec 20928 5 20936
subst 20863 20865 20825 20925 20937
refl 20858
law 20939
subst 20862 20857 20825 20938 20940
+ 20846 1
+ 20839 20926
= 20942 20943
* 17 901
+ 20945 5
+ 20946 1
+ 20945 8
= 20947 20948
all 20949
spec 23 7759 2880
spec 20950 20835 20951
spec 20944 5 20952
subst 20856 20858 20826 20941 20953
refl 20851
law 20955
subst 20855 20850 20826 20954 20956
+ 20847 1
+ 7775 20942
= 20958 20959
+ 20885 1
+ 2044 8
= 20961 20962
all 20963
spec 23 64 2880
spec 20964 20836 20965
spec 20960 5 20966
subst 20849 20851 20827 20957 20967
= 20831 42
= 20830 1
+ 7768 17
+ 64 20971
* 20972 14505
+ 7771 127
+ 7775 20974
* 20975 14549
= 20976 1
+ 64 7759
+ 20978 20835
+ 7775 20839
+ 20980 1
+ 7775 20861
= 20981 20982
spec 20964 7759 20965
spec 20983 20835 20984
* 64 14505
* 20971 14505
+ 20986 20987
* 7775 14549
* 20974 14549
+ 20989 20990
= 20991 1
+ 20978 20987
+ 20980 20990
= 20994 20981
= 20990 1
+ 7768 20821
+ 20997 20822
+ 7771 20842
+ 20999 1
+ 7771 20875
= 21000 21001
spec 20934 20821 20935
spec 21002 20822 21003
* 7768 14505
* 17 14505
+ 21005 21006
* 7771 14549
* 127 14549
+ 21008 21009
= 21010 1
+ 20997 21006
+ 20999 21009
= 21013 21000
= 21009 1
+ 8329 2044
* 127 51
+ 21017 7770
= 21018 20891
refl 21016
law 21020
subst 21019 8329 17 8330 21021
* 127 328
+ 21017 370
= 21023 21024
* 142 8
+ 1822 1006
= 21026 21027
all 21028
spec 74 17 2880
spec 21029 51 21030
spec 21025 127 21031
subst 21015 21016 20822 21022 21032
refl 21012
law 21034
subst 21014 21006 20822 21033 21035
+ 1 21009
= 21010 21037
= 21008 1
* 7768 51
* 7768 127
+ 21040 21041
* 7771 51
* 7771 142
+ 21043 21044
= 21045 1
+ 7768 21041
+ 7771 21044
= 21048 20868
= 21044 1
* 2044 127
* 1 21051
* 7770 142
* 5 21053
= 21054 59
spec 8813 127 8814
refl 21052
law 21057
subst 21055 21051 20820 21056 21058
* 7771 1
* 5 8811
= 21060 21061
spec 85 2044 7779
spec 21062 127 21063
subst 21050 21052 20821 21059 21064
refl 21047
law 21066
subst 21049 21041 20821 21065 21067
+ 1 21044
= 21045 21069
spec 53 7768 2880
refl 21042
law 21072
subst 21070 21040 7768 21071 21073
subst 21046 21047 20997 21068 21074
* 7771 328
+ 21043 21060
= 21076 21077
* 20929 8
* 20929 5
* 20929 1
+ 21080 21081
= 21079 21082
all 21083
spec 74 7768 2880
spec 21084 51 21085
spec 21078 127 21086
subst 21039 21042 20997 21075 21087
refl 21007
law 21089
subst 21038 21005 20997 21088 21090
subst 21011 21012 20998 21036 21091
* 20974 1
+ 21060 370
= 21093 21094
* 20930 1
+ 21081 59
= 21096 21097
all 21098
spec 80 7768 2880
spec 21099 17 21100
spec 21095 14505 21101
subst 20996 21007 20998 21092 21102
subst 20996 20998 20835 21004 21103
refl 20993
law 21105
subst 20995 20987 20835 21104 21106
+ 1 20990
= 20991 21108
= 20989 1
* 64 51
* 64 127
+ 21111 21112
* 7775 51
* 7775 142
+ 21114 21115
= 21116 1
+ 64 21112
+ 7775 21115
= 21119 20854
spec 7778 127 7780
refl 21118
law 21122
subst 21120 21112 7759 21121 21123
+ 1 21115
= 21116 21125
spec 53 64 2880
refl 21113
law 21128
subst 21126 21111 64 21127 21129
subst 21117 21118 20978 21124 21130
* 7775 328
+ 21114 7776
= 21132 21133
* 2044 8
* 2044 5
+ 21136 8779
= 21135 21137
all 21138
spec 74 64 2880
spec 21139 51 21140
spec 21134 127 21141
subst 21110 21113 20978 21131 21142
refl 20988
law 21144
subst 21109 20986 20978 21143 21145
subst 20992 20993 20979 21107 21146
* 20975 1
+ 7776 21093
= 21148 21149
* 20885 1
+ 8779 59
= 21151 21152
all 21153
spec 80 64 2880
spec 21154 20971 21155
spec 21150 14505 21156
subst 20977 20988 20979 21147 21157
subst 20977 20979 20837 20985 21158
* 20972 412
* 20975 322
= 21161 21148
= 322 1
spec 10500 51 10501
= 1 14561
= 14561 1
= 20396 208
refl 14529
law 21168
subst 21167 9331 127 9333 21169
addS 127 0
law 21171
subst 21166 14529 412 21170 21172
refl 14525
law 21174
subst 21165 14525 412 21173 21175
subst 21163 14525 14505 21164 21176
refl 21160
law 21178
subst 21162 412 14505 21177 21179
* 1 322
= 20830 21181
= 20829 1
+ 64 7768
+ 21184 17
+ 7775 7771
+ 21186 1
+ 7775 20868
= 21187 21188
spec 20964 7768 20965
spec 21189 17 21190
= 20829 10905
= 20828 1
* 1 20878
* 5 25
+ 7775 59
= 21195 21196
spec 73 5 20274
spec 21197 2044 21198
= 20828 59
= 1917 1
= 1917 42
refl 554
law 21203
subst 21202 462 2044 7813 21204
subst 21201 20885 20878 20894 21205
refl 557
law 21207
subst 21200 554 20878 21206 21208
subst 21193 21194 21184 21199 21209
refl 558
law 21211
subst 21192 557 21184 21210 21212
subst 21183 21185 20972 21191 21213
refl 559
law 21215
subst 21182 558 20972 21214 21216
subst 20970 21160 20973 21180 21217
subst 20970 20973 20837 21159 21218
refl 560
law 21220
subst 20969 559 20837 21219 21221
subst 20833 20838 20827 20968 21222
subst 20832 560 20827 21223 21221
+ 20821 20878
+ 7768 21225
+ 7759 21226
+ 64 21227
+ 17 21228
+ 17 7770
+ 20842 21230
+ 7771 21231
+ 20839 21232
+ 7775 21233
+ 127 21234
= 21235 1
+ 17 21227
+ 64 21237
+ 127 21233
+ 7775 21239
= 21240 20854
= 21239 1
+ 17 21226
+ 7759 21243
+ 127 21232
+ 20839 21245
= 21246 20861
= 21245 1
+ 17 21225
+ 7768 21249
+ 127 21231
+ 7771 21251
= 21252 20868
= 21251 1
+ 20821 20879
+ 127 21230
+ 20842 21256
= 21257 20875
refl 21255
law 21259
subst 21258 20879 20823 20884 21260
+ 127 20875
+ 20842 128
= 21262 21263
spec 14557 20821 14558
spec 21264 20878 21265
subst 21254 21255 20824 21261 21266
refl 21250
law 21268
subst 21253 21249 20824 21267 21269
+ 127 20868
+ 7771 128
= 21271 21272
spec 14557 7768 14558
spec 21273 21225 21274
subst 21248 21250 20825 21270 21275
refl 21244
law 21277
subst 21247 21243 20825 21276 21278
+ 127 20861
+ 20839 128
= 21280 21281
spec 14557 7759 14558
spec 21282 21226 21283
subst 21242 21244 20826 21279 21284
refl 21238
law 21286
subst 21241 21237 20826 21285 21287
+ 127 20854
+ 7775 128
= 21289 21290
spec 14557 64 14558
spec 21291 21227 21292
subst 21236 21238 20827 21288 21293
= 20817 128
= 20816 1
+ 1 1171
+ 51 21297
* 21298 20878
+ 5 7818
+ 51 21300
* 21301 21230
= 21302 1
+ 7759 20997
+ 64 21304
+ 20878 21305
+ 20839 20999
+ 7775 21307
+ 21230 21308
= 21309 1
+ 20821 2044
+ 7768 21311
+ 7759 21312
+ 64 21313
+ 5 21314
+ 20842 7770
+ 7771 21316
+ 20839 21317
+ 7775 21318
+ 17 21319
= 21320 1
+ 5 21313
+ 64 21322
+ 17 21318
+ 7775 21324
= 21325 20854
= 21324 1
+ 5 21312
+ 7759 21328
+ 17 21317
+ 20839 21330
= 21331 20861
= 21330 1
+ 5 21311
+ 7768 21334
+ 17 21316
+ 7771 21336
= 21337 20868
+ 17 20875
+ 20842 25
= 21339 21340
spec 20464 20821 20465
spec 21341 2044 21342
refl 21335
law 21344
subst 21338 21334 21225 21343 21345
+ 17 20868
+ 7771 25
= 21347 21348
spec 20464 7768 20465
spec 21349 21311 21350
subst 21333 21335 21226 21346 21351
refl 21329
law 21353
subst 21332 21328 21226 21352 21354
+ 17 20861
+ 20839 25
= 21356 21357
spec 20464 7759 20465
spec 21358 21312 21359
subst 21327 21329 21227 21355 21360
refl 21323
law 21362
subst 21326 21322 21227 21361 21363
+ 17 20854
+ 7775 25
= 21365 21366
spec 20464 64 20465
spec 21367 21313 21368
subst 21321 21323 21228 21364 21369
+ 2044 21305
+ 5 21371
+ 7770 21308
+ 17 21373
= 21374 25
= 21373 1
+ 2044 21304
+ 64 21377
+ 7770 21307
+ 7775 21379
= 21380 20854
= 21379 1
+ 2044 20997
+ 7759 21383
+ 7770 20999
+ 20839 21385
= 21386 20861
= 21385 1
+ 2044 20821
+ 7768 21389
+ 7770 20842
+ 7771 21391
= 21392 20868
spec 20892 20821 20893
refl 21390
law 21395
subst 21393 21389 21311 21394 21396
+ 7770 20868
+ 7771 20890
= 21398 21399
+ 8560 8
+ 8560 1
+ 5 21402
= 21401 21403
all 21404
spec 34 2044 2880
spec 21405 7768 21406
spec 21400 20821 21407
subst 21388 21390 21312 21397 21408
refl 21384
law 21410
subst 21387 21383 21312 21409 21411
+ 7770 20861
+ 20839 20890
= 21413 21414
spec 21405 7759 21406
spec 21415 20997 21416
subst 21382 21384 21313 21412 21417
refl 21378
law 21419
subst 21381 21377 21313 21418 21420
+ 7770 20854
+ 7775 20890
= 21422 21423
spec 21405 64 21406
spec 21424 21304 21425
subst 21376 21378 21314 21421 21426
refl 21372
law 21428
subst 21375 21371 21314 21427 21429
+ 21230 1
+ 17 20890
= 21431 21432
spec 20130 2044 20131
spec 21433 21305 21434
subst 21310 21372 21315 21430 21435
subst 21310 21315 21228 21370 21436
* 51 20878
* 21297 20878
+ 21438 21439
* 51 21230
* 21300 21230
+ 21441 21442
= 21443 1
+ 20878 21439
+ 21230 21442
= 21446 21431
= 21442 1
+ 7759 20821
+ 21184 21449
+ 20839 20842
+ 21186 21451
= 21452 1
+ 7768 21449
+ 64 21454
+ 7771 21451
+ 7775 21456
= 21457 20854
+ 7771 20861
+ 20839 20868
= 21459 21460
+ 20929 1
+ 5 21462
= 20932 21463
all 21464
spec 34 7768 2880
spec 21465 7759 21466
spec 21461 20821 21467
refl 21455
law 21469
subst 21458 21454 21304 21468 21470
spec 21189 21449 21190
subst 21453 21455 21305 21471 21472
* 1171 20878
+ 21194 21474
* 5 21230
* 7818 21230
+ 21476 21477
= 21478 1
+ 21184 21474
+ 21186 21477
= 21481 21187
= 21477 1
* 1171 5
* 1171 2044
+ 21484 21485
* 7818 17
* 7818 7770
+ 21487 21488
= 21489 1
+ 7759 21485
+ 20839 21488
= 21492 20861
= 21488 1
* 127 2044
* 1 21495
* 142 7770
* 5 21497
= 21498 59
= 21497 1
* 462 127
* 1916 142
= 21502 5077
refl 21501
law 21504
subst 21503 462 2044 7813 21505
= 1 21502
* 142 370
= 8760 21508
spec 7838 17 7839
spec 21509 127 21510
subst 21507 21501 21495 21511 21505
subst 21500 21501 21051 21506 21512
subst 21500 21051 20820 21056 21513
refl 21496
law 21515
subst 21499 21495 20820 21514 21516
spec 7821 2044 7822
subst 21494 21496 20821 21517 21518
refl 21491
law 21520
subst 21493 21485 20821 21519 21521
+ 1 21488
= 21489 21523
= 21487 1
* 5 161
= 21526 59
refl 6776
law 21528
subst 21527 163 7749 13719 21529
spec 7821 5 7822
subst 21525 6776 7759 21530 21531
refl 21486
law 21533
subst 21524 21484 7759 21532 21534
subst 21490 21491 21449 21522 21535
* 7818 25
+ 21487 7819
= 21537 21538
* 2034 8
* 2034 5
* 2034 1
+ 21541 21542
= 21540 21543
all 21544
spec 74 1171 2880
spec 21545 5 21546
spec 21539 2044 21547
subst 21483 21486 21449 21536 21548
refl 21480
law 21550
subst 21482 21474 21449 21549 21551
+ 1 21477
= 21478 21553
refl 21475
law 21555
subst 21554 21194 21184 21199 21556
subst 21479 21480 21450 21552 21557
* 21300 1
+ 59 7819
= 21559 21560
spec 79 1171 20299
spec 21561 20878 21562
subst 21448 21475 21450 21558 21563
subst 21448 21450 21305 21473 21564
refl 21445
law 21566
subst 21447 21439 21305 21565 21567
+ 1 21442
= 21443 21569
= 21441 1
* 51 2044
+ 251 21572
* 51 7770
+ 15221 21574
= 21575 1
+ 5 21572
+ 17 21574
= 21578 25
spec 56 2044 2880
refl 21577
law 21581
subst 21579 21572 2044 21580 21582
+ 1 21574
= 21575 21584
spec 56 5 2880
refl 21573
law 21587
subst 21585 251 5 21586 21588
subst 21576 21577 20878 21583 21589
* 51 25
+ 15221 55
= 21591 21592
* 51 8
+ 251 55
= 21594 21595
all 21596
spec 74 51 2880
spec 21597 5 21598
spec 21593 2044 21599
subst 21571 21573 20878 21590 21600
refl 21440
law 21602
subst 21570 21438 20878 21601 21603
subst 21444 21445 21306 21568 21604
* 21301 1
+ 55 21559
= 21606 21607
spec 20385 21297 20386
spec 21608 20878 21609
subst 21303 21440 21306 21605 21610
subst 21303 21306 21228 21437 21611
* 21298 554
* 21301 1917
= 21614 21606
refl 21613
law 21616
subst 21615 554 20878 21206 21617
* 1 1917
= 20816 21619
= 770 1
+ 21297 51
+ 21300 51
= 21623 1
+ 51 1171
+ 1 21625
+ 5 328
+ 51 8
= 21627 21628
spec 34 1 2880
spec 33 51 21630
spec 21629 1171 21631
+ 1171 51
+ 1 21633
+ 7818 51
+ 5 21635
= 21636 8
+ 7818 1
+ 1 7818
= 21638 21639
spec 15 1171 2880
spec 21640 51 21641
refl 21634
law 21643
subst 21637 21633 21625 21642 21644
+ 21300 1
+ 5 21638
= 21646 21647
spec 22 1171 20172
spec 21648 51 21649
subst 21624 21634 21626 21645 21650
subst 21624 21626 21298 21632 21651
s 21297
= 1 21623
+ 21297 0
s 21655
+ 21300 0
s 21657
= 21658 208
add0 21297
law 21660
refl 21656
law 21662
subst 21659 21655 21297 21661 21663
addS 21297 0
law 21665
subst 21624 21656 21653 21664 21666
refl 21622
law 21668
subst 21654 21622 21653 21667 21669
= 770 208
= 672 1
* 14505 1
* 14549 5
= 21674 1
+ 55 370
+ 251 1822
= 21677 1
+ 1 370
+ 5 1822
= 21680 8
refl 21679
law 21682
subst 21681 370 1171 7827 21683
+ 1 1822
= 21677 21685
refl 21676
law 21687
subst 21686 55 1 16070 21688
subst 21678 21679 21297 21684 21689
* 14549 1
+ 55 1006
= 21691 21692
spec 20385 127 20386
spec 21693 1 21694
subst 21675 21676 21297 21690 21695
= 672 64
refl 417
law 21698
subst 21697 412 14505 21177 21699
subst 21672 21673 21297 21696 21700
refl 553
law 21702
subst 21671 417 21297 21701 21703
subst 21621 21653 21622 21670 21704
subst 21621 21622 21298 21652 21705
refl 555
law 21707
subst 21620 553 21298 21706 21708
subst 21296 21613 21299 21618 21709
subst 21296 21299 21228 21612 21710
refl 556
law 21712
subst 21295 555 21228 21711 21713
subst 20818 21229 20827 21294 21714
subst 20818 20827 560 21224 21715
gen 21716
gen 21717
gen 21718
gen 21719
mp 565 20815 21720
intro 21721
imp 532 19610
all 21723
imp 21724 89
all 21725
imp 21726 89
imp 219 21727
all 21728
spec 21728 1 2880
mp 107 21730 16239
intro 21731
imp 416 19610
all 21733
imp 21734 89
all 21735
imp 21736 89
imp 349 21737
imp 21728 21738
all 21739
imp 15993 543
all 21741
imp 21742 89
all 21743
imp 21744 89
imp 112 21745
ind 21728
s 9720
* 21748 1
* 271 0
s 21750
= 21749 21751
imp 21752 89
all 21753
imp 21754 89
imp 15993 21755
all 21756
spec 21743 0 2880
mp 21757 21758 16008
intro 21759
intro 21760
mp 21746 21747 21761
spec 18856 5 18857
mp 117 21763 18859
mp 349 21764 2880
mp 219 2880 21765
* 18350 17
s 21767
= 19620 21768
imp 21769 89
all 21770
imp 21771 89
imp 8953 21772
all 21773
imp 21774 89
all 21775
imp 21776 89
* 493 5
= 21778 19806
imp 21779 89
all 21780
imp 21781 89
imp 21782 89
all 21783
* 623 5
= 21785 19817
imp 21786 89
all 21787
imp 21788 89
imp 21789 89
all 21790
imp 21791 89
imp 1884 21792
imp 19753 21793
imp 18348 21794
imp 9010 21795
imp 9711 8648
imp 361 21797
all 21798
* 789 5
s 19842
= 21800 21801
imp 21802 89
all 21803
imp 21804 89
imp 21805 89
all 21806
imp 21807 89
imp 349 21808
imp 3309 21809
imp 21799 21810
imp 2469 21811
all 21812
imp 477 2133
imp 361 21814
all 21815
* 822 5
* 17644 1
s 21818
= 21817 21819
imp 21820 89
all 21821
imp 21822 89
imp 21823 89
all 21824
imp 21825 89
imp 349 21826
imp 488 21827
imp 21816 21828
imp 2961 21829
all 21830
all 21831
spec 509 127 2880
spec 21832 17 21833
spec 21813 17 21834
spec 21796 5 21835
mp 473 21836 2880
mp 484 21837 2880
spec 107 17 2880
mp 8846 21838 21839
mp 844 21840 2880
* 19947 17
s 21842
= 19975 21843
imp 21844 89
all 21845
imp 21846 89
imp 11890 21847
all 21848
imp 21849 89
all 21850
imp 21851 89
= 7 893
imp 21853 89
all 21854
imp 21855 89
* 18607 1
* 18638 17
s 21858
= 21857 21859
imp 21860 89
all 21861
imp 21862 89
imp 21856 21863
all 21864
imp 21865 89
all 21866
imp 21867 89
* 142 21843
+ 21869 17
* 19947 21870
s 21871
= 19975 21872
imp 21873 89
all 21874
imp 21875 89
imp 11890 21876
all 21877
* 17 19806
+ 21879 1
spec 21866 21880 2880
* 822 1
= 21882 5
imp 21883 89
all 21884
imp 21885 89
s 20050
* 19669 21887
* 127 21887
+ 21889 5
* 18350 21890
s 21891
= 1 21872
* 19947 1
s 21894
* 142 21895
+ 21896 1
* 19947 21897
s 21898
* 19949 21895
= 21899 21900
* 18638 1
s 21902
* 5 21903
+ 21904 1
* 18638 21905
s 21906
* 18638 5
s 21908
* 21909 21903
= 21907 21910
all 21911
spec 520 18350 2880
spec 21912 127 21913
spec 21901 5 21914
refl 21892
law 21916
subst 21893 21892 21888 21915 21917
imp 4564 89
* 19949 21843
= 19975 21920
imp 21921 89
all 21922
imp 21923 89
* 18638 285
s 21925
= 21882 21926
imp 21927 89
all 21928
imp 21929 89
* 21926 5
= 21882 21931
imp 21932 89
all 21933
imp 21934 89
imp 21930 21935
= 19899 17
imp 21937 89
all 21938
imp 21939 89
= 19899 69
imp 21941 89
all 21942
imp 21943 89
imp 21940 21944
all 21945
* 208 621
s 21947
spec 381 21948 2880
spec 21946 19669 21949
spec 21936 21887 21950
= 21857 21926
imp 21952 89
all 21953
imp 21954 89
imp 6245 21955
spec 21956 1 2880
spec 225 1 2880
spec 224 142 21958
spec 246 142 8954
mp 11890 21960 2880
mp 12204 21959 21961
mp 21919 21962 2880
mp 1925 21957 21963
mp 19979 21951 21964
mp 21924 2880 21965
intro 21966
* 18638 127
s 21968
* 21926 21969
= 21857 21970
imp 21971 89
all 21972
imp 21973 89
subst 1047 1 142 2880 4464
* 893 794
s 21976
* 21977 1
= 21978 5
imp 21979 89
all 21980
imp 21981 89
* 21887 19669
= 1 21920
* 19949 1
* 1 19949
= 21985 21986
spec 66 19669 2880
spec 21987 21887 21988
refl 21888
law 21990
subst 21984 21888 21983 21989 21991
* 17614 1
= 21993 21843
imp 21994 89
all 21995
imp 21996 89
= 21978 21969
imp 21998 89
all 21999
imp 22000 89
* 21969 5
= 21978 22002
imp 22003 89
all 22004
imp 22005 89
imp 22001 22006
* 1376 827
s 22008
* 22009 1
= 22010 17
imp 22011 89
all 22012
imp 22013 89
= 22010 69
imp 22015 89
all 22016
imp 22017 89
imp 22014 22018
all 22019
spec 381 17585 2880
spec 22020 21887 22021
spec 22007 19669 22022
* 17585 17
= 22024 21887
spec 21995 17 2880
mp 22025 22026 2880
intro 22027
mp 21997 22023 22028
subst 21982 21983 21888 21992 22029
subst 21974 142 1 21975 22030
mp 21924 2880 22031
intro 22032
mp 21919 21967 22033
intro 22034
dne 22035
subst 21886 21888 21892 21918 22036
intro 22037
gen 22038
mp 21878 21881 22039
intro 22040
mp 21868 2880 22041
intro 22042
gen 22043
mp 21781 2880 22044
intro 22045
dne 22046
mp 21852 2880 22047
intro 22048
gen 22049
mp 21784 21841 22050
intro 22051
dne 22052
mp 21777 2880 22053
intro 22054
gen 22055
mp 21726 21766 22056
intro 22057
dne 22058
intro 22059
intro 22060
gen 22061
mp 21740 21762 22062
mp 21729 21732 22063
intro 22064
intro 22065
gen 22066
gen 22067
mp 552 21722 22068
intro 22069
s 163
* 17 22071
+ 22072 5
* 127 22073
s 22074
= 22075 1
* 17 17
* 5 22077
* 1 22078
+ 1459 7775
+ 22079 22080
+ 51 22081
s 462
* 22083 22071
= 1 22084
= 22084 1
+ 51 7775
+ 51 1459
* 22087 22088
+ 51 2044
+ 51 7749
* 22090 22091
= 22092 1
+ 22079 7775
+ 22088 22094
* 5 20820
+ 22096 2044
+ 22091 22097
= 22098 1
+ 1459 22094
+ 51 22100
+ 7749 22097
+ 51 22102
= 22103 328
+ 22096 1
+ 7749 22105
+ 7749 1
+ 22096 22107
= 22106 22108
+ 2039 8
+ 2039 1
+ 5 22111
= 22110 22112
all 22113
spec 34 1459 2880
spec 22114 22079 22115
spec 22109 7775 22116
refl 22101
law 22118
subst 22104 22100 22081 22117 22119
+ 22091 1
+ 51 22107
= 22121 22122
+ 20381 1
= 22124 21628
all 22125
spec 23 51 2880
spec 22126 1459 22127
spec 22123 22094 22128
subst 22099 22101 22082 22120 22129
* 51 22088
* 7775 22088
+ 22131 22132
* 51 22091
* 2044 22091
+ 22134 22135
= 22136 1
+ 22088 22132
+ 22091 22135
= 22139 22121
= 22135 1
+ 7775 22079
+ 2044 1
+ 1 2044
= 22143 22144
spec 15 7775 2880
spec 22145 22079 22146
* 7775 1459
+ 21114 22148
* 2044 51
* 2044 7749
+ 22150 22151
= 22152 1
+ 7775 22148
+ 2044 22151
= 22155 22143
= 22151 1
* 1 22077
* 5 22158
* 5 20819
* 17 22160
= 22161 1
* 64 22077
spec 7778 22077 7780
* 59 22077
* 69 20819
* 1 20819
= 22166 22167
refl 22165
law 22169
subst 22168 59 64 7788 22170
= 1 22166
spec 84 22077 7798
subst 22172 22165 22159 22173 22170
subst 22162 22165 22163 22171 22174
subst 22162 22163 22079 22164 22175
* 17 1459
* 5 22177
* 127 7749
* 17 22179
= 22180 70
= 22179 1
* 1459 17
spec 8788 17 8789
* 70 17
* 163 127
= 22186 1171
refl 22185
law 22188
subst 22187 70 1459 8415 22189
= 1 22186
spec 7795 17 8800
subst 22191 22185 22177 22192 22189
subst 22182 22185 22183 22190 22193
subst 22182 22183 22158 22184 22194
refl 22178
law 22196
subst 22181 22177 22158 22195 22197
spec 10631 1459 10632
subst 22157 22178 22159 22198 22199
subst 22157 22159 22079 22176 22200
refl 22154
law 22202
subst 22156 22148 22079 22201 22203
+ 1 22151
= 22152 22205
spec 53 7775 2880
refl 22149
law 22208
subst 22206 21114 7775 22207 22209
subst 22153 22154 22142 22204 22210
* 2044 328
+ 22150 8779
= 22212 22213
* 7770 8
+ 8780 8811
= 22215 22216
all 22217
spec 74 7775 2880
spec 22218 51 22219
spec 22214 1459 22220
subst 22141 22149 22142 22211 22221
subst 22141 22142 22094 22147 22222
refl 22138
law 22224
subst 22140 22132 22094 22223 22225
+ 1 22135
= 22136 22227
= 22134 1
* 51 51
* 51 1459
+ 22230 22231
* 51 7749
+ 22230 22233
= 22234 1
+ 51 22231
+ 51 22233
= 22237 328
spec 56 1459 2880
refl 22236
law 22240
subst 22238 22231 1459 22239 22241
+ 1 22233
= 22234 22243
spec 56 51 2880
refl 22232
law 22246
subst 22244 22230 51 22245 22247
subst 22235 22236 22088 22242 22248
* 51 328
+ 22230 55
= 22250 22251
spec 21597 51 21598
spec 22252 1459 22253
subst 22229 22232 22088 22249 22254
refl 22133
law 22256
subst 22228 22131 22088 22255 22257
subst 22137 22138 22095 22226 22258
* 22090 1
+ 55 8779
= 22260 22261
spec 20385 7775 20386
spec 22262 22088 22263
subst 22093 22133 22095 22259 22264
subst 22093 22095 22082 22130 22265
* 22087 511
* 22090 22071
= 22268 22260
= 22071 1
+ 1459 51
+ 1 7749
= 22107 22272
spec 15 1459 2880
spec 22273 51 22274
s 1459
+ 7749 51
= 1 22277
= 22277 1
+ 1459 0
s 22280
+ 7749 0
s 22282
= 22283 208
add0 1459
law 22285
refl 22281
law 22287
subst 22284 22280 1459 22286 22288
addS 1459 0
law 22290
subst 22279 22281 22276 22289 22291
refl 22271
law 22293
subst 22278 22271 22276 22292 22294
= 22071 208
refl 511
law 22297
subst 22296 70 1459 8415 22298
subst 22270 22276 22271 22295 22299
subst 22270 22271 22088 22275 22300
refl 22267
law 22302
subst 22269 511 22088 22301 22303
* 1 22071
= 22084 22305
= 22083 1
+ 7775 51
spec 22145 51 22146
s 7775
+ 2044 51
= 1 22311
= 22311 1
+ 7775 0
s 22314
+ 2044 0
s 22316
= 22317 208
add0 7775
law 22319
refl 22315
law 22321
subst 22318 22314 7775 22320 22322
addS 7775 0
law 22324
subst 22313 22315 22310 22323 22325
refl 22308
law 22327
subst 22312 22308 22310 22326 22328
= 22083 208
refl 516
law 22331
subst 22330 69 7775 8297 22332
subst 22307 22310 22308 22329 22333
subst 22307 22308 22087 22309 22334
refl 517
law 22336
subst 22306 516 22087 22335 22337
subst 22086 22267 22089 22304 22338
subst 22086 22089 22082 22266 22339
subst 22085 517 22082 22340 22337
+ 22081 51
+ 7749 2044
+ 22096 22343
+ 22344 51
= 22345 1
+ 51 22080
+ 22079 22347
+ 22096 328
+ 51 22105
= 22349 22350
* 17 20841
+ 22352 8
+ 22352 1
+ 5 22354
= 22353 22355
all 22356
spec 34 22079 2880
spec 22357 51 22358
spec 22351 22080 22359
+ 22080 51
+ 22079 22361
+ 22343 51
+ 22096 22363
= 22364 22105
= 22363 1
+ 1459 22087
+ 7749 328
= 22368 22122
spec 22114 51 22115
spec 22369 7775 22370
+ 1459 22308
+ 7749 22311
= 22373 22107
refl 22372
law 22375
subst 22374 22308 22087 22309 22376
+ 22343 1
+ 7749 22143
= 22378 22379
+ 2039 5
+ 22381 1
= 22382 22110
all 22383
spec 23 1459 2880
spec 22384 7775 22385
spec 22380 51 22386
subst 22366 22372 22367 22377 22387
subst 22366 22367 22347 22371 22388
refl 22362
law 22390
subst 22365 22361 22347 22389 22391
+ 22344 1
+ 22096 22378
= 22393 22394
+ 22352 5
+ 22396 1
= 22397 22353
all 22398
spec 23 22079 2880
spec 22399 22080 22400
spec 22395 51 22401
subst 22346 22362 22348 22392 22402
subst 22346 22348 22082 22360 22403
s 22081
= 1 22345
+ 22081 0
s 22407
+ 22344 0
s 22409
= 22410 208
add0 22081
law 22412
refl 22408
law 22414
subst 22411 22407 22081 22413 22415
addS 22081 0
law 22417
subst 22346 22408 22405 22416 22418
refl 22342
law 22420
subst 22406 22342 22405 22419 22421
= 22075 208
= 22074 1
* 1 7775
+ 22425 5
+ 1 22426
* 17 22427
+ 7765 17
+ 5 22429
* 127 22430
= 22431 1
* 17 22426
+ 70 22433
* 127 22429
+ 163 22435
= 22436 1
+ 1459 22433
+ 7749 22435
= 22439 22107
= 22435 1
* 17 22425
+ 22442 69
* 127 7765
+ 22444 462
= 22445 1
+ 22079 69
+ 22096 462
= 22448 22105
refl 22447
law 22450
subst 22449 69 7775 8297 22451
+ 1 462
= 22445 22453
= 22444 1
* 17 7775
* 1 22456
* 5 21495
= 22458 59
= 21495 1
* 7775 17
spec 10631 17 10632
* 69 17
= 21501 1171
refl 22463
law 22465
subst 22464 69 7775 8297 22466
= 1 21501
spec 10641 17 10642
subst 22468 22463 22456 22469 22466
subst 22460 22463 22461 22467 22470
subst 22460 22461 22078 22462 22471
refl 22457
law 22473
subst 22459 22456 22078 22472 22474
* 1459 7775
spec 8788 7775 8789
* 70 7775
* 163 2044
= 22479 7768
refl 22478
law 22481
subst 22480 70 1459 8415 22482
= 1 22479
spec 7795 7775 8800
subst 22484 22478 22442 22485 22482
subst 22455 22478 22476 22483 22486
subst 22455 22476 22457 22477 22487
subst 22455 22457 22079 22475 22488
refl 22443
law 22490
subst 22454 22442 22079 22489 22491
subst 22446 22447 22094 22452 22492
+ 7765 1
* 127 22494
+ 22444 370
= 22495 22496
spec 21029 22425 21030
spec 22497 5 22498
subst 22441 22443 22094 22493 22499
refl 22438
law 22501
subst 22440 22433 22094 22500 22502
+ 1 22435
= 22436 22504
refl 22434
law 22506
subst 22505 70 1459 8415 22507
subst 22437 22438 22100 22503 22508
spec 21029 1 21030
spec 20237 22426 22510
subst 22432 22434 22100 22509 22511
subst 22432 22100 22081 22117 22512
= 22074 370
= 22073 1
+ 22426 1
+ 22429 5
= 22517 1
+ 22425 13
+ 7765 8
+ 5 22494
= 22520 22521
* 17 7770
+ 22523 8
+ 22523 1
+ 5 22525
= 22524 22526
all 22527
spec 34 22425 2880
spec 22528 1 22529
spec 22522 5 22530
+ 22425 8
+ 7765 18
= 22533 22494
refl 22532
law 22535
subst 22534 8 13 11347 22536
+ 22429 1
+ 7765 25
= 22538 22539
+ 22523 5
+ 22541 1
= 22542 22524
all 22543
spec 23 22425 2880
spec 22544 5 22545
spec 22540 1 22546
subst 22518 22532 22519 22537 22547
subst 22518 22519 22427 22531 22548
= 22073 13
= 22072 1
* 5 22088
* 17 22091
= 22553 1
+ 5 22425
spec 9441 22425 9442
* 5 1459
+ 20222 22557
* 17 7749
+ 8329 22559
= 22560 1
+ 5 22557
+ 17 22559
= 22563 25
= 22559 1
* 64 17
spec 7778 17 7780
* 59 17
* 69 127
= 22569 1171
refl 22568
law 22571
subst 22570 59 64 7788 22572
= 1 22569
spec 84 17 7798
subst 22574 22568 22557 22575 22572
subst 22565 22568 22566 22573 22576
subst 22565 22566 22425 22567 22577
refl 22562
law 22579
subst 22564 22557 22425 22578 22580
+ 1 22559
= 22560 22582
refl 22558
law 22584
subst 22583 20222 5 14267 22585
subst 22561 22562 22555 22581 22586
spec 20253 1459 20254
subst 22554 22558 22555 22587 22588
subst 22554 22555 22426 22556 22589
= 22072 70
refl 512
law 22592
subst 22591 511 22088 22301 22593
subst 22551 22552 22426 22590 22594
refl 513
law 22596
subst 22550 512 22426 22595 22597
subst 22515 22516 22427 22549 22598
refl 514
law 22600
subst 22514 513 22427 22599 22601
subst 22424 22428 22081 22513 22602
refl 515
law 22604
subst 22423 514 22081 22603 22605
subst 22076 22405 22342 22422 22606
subst 22076 22342 22082 22404 22607
subst 22076 22082 517 22341 22608
gen 22609
gen 22610
gen 22611
mp 521 22070 22612
intro 22613
* 16972 5
* 17585 1
s 22616
= 22615 22617
imp 22618 89
all 22619
imp 22620 89
imp 22621 89
all 22622
imp 22623 89
= 58 285
imp 22625 89
all 22626
spec 18347 208 2880
spec 356 1 2880
mp 356 22628 22629
spec 8961 127 8974
+ 208 5
= 22632 17
spec 530 5 2880
+ 6 17
= 22635 1
+ 51 13
+ 183 5
= 1 22638
= 22638 1
+ 14503 5
= 22641 1
+ 51 18
= 22643 328
refl 21628
law 22645
subst 22644 8 13 11347 22646
+ 14503 1
+ 51 25
= 22648 22649
spec 22126 5 22127
spec 22650 1 22651
subst 22642 21628 22637 22647 22652
= 22638 13
= 183 1
spec 9441 51 9442
= 1 14523
= 14523 1
= 14528 208
refl 16136
law 22660
subst 22659 10416 5 10418 22661
addS 5 0
law 22663
subst 22658 16136 6 22662 22664
refl 16132
law 22666
subst 22657 16132 6 22665 22667
subst 22655 16132 20381 22656 22668
refl 7
law 22670
subst 22654 6 20381 22669 22671
subst 22640 22124 22637 22653 22672
subst 22639 7 22637 22673 22671
+ 328 5
spec 22126 1 22127
spec 22125 5 22676
= 22635 42
refl 22632
law 22679
subst 22678 208 328 16156 22680
subst 22636 22675 22637 22677 22681
subst 22636 22637 7 22674 22682
subst 22636 7 17 2880 22683
mp 22633 22634 22684
intro 22685
mp 532 22631 22686
mp 5827 22687 2880
mp 1884 22630 22688
* 18489 5
s 21993
= 22690 22691
imp 22692 89
all 22693
imp 22694 89
imp 22695 89
all 22696
imp 22697 89
* 16972 1
* 16971 16971
* 16971 22700
s 22701
= 22699 22702
imp 22703 89
all 22704
= 328 16971
imp 22706 89
all 22707
imp 22708 89
spec 460 489 2880
= 328 672
imp 22711 89
all 22712
imp 22713 89
imp 361 22714
imp 9655 22715
spec 368 183 2880
spec 22716 285 22717
mp 9651 22718 19784
mp 2469 22719 2880
mp 22709 22710 22720
* 667 794
s 22722
* 22723 5
s 21978
= 22724 22725
imp 22726 89
all 22727
imp 22728 89
imp 22729 89
all 22730
imp 22731 89
* 322 17
* 322 18488
* 22733 22734
+ 22735 5
* 18489 22736
= 22737 22691
imp 22738 89
all 22739
imp 22740 89
* 412 16971
* 9747 22742
+ 22743 1
spec 22730 22744 2880
* 16972 22744
* 17585 22743
s 22747
= 22746 22748
spec 22739 22743 2880
= 22737 1
* 16972 22743
+ 22752 22699
* 18489 22735
+ 22754 22690
= 22755 1
+ 22752 22702
* 18488 18488
* 18488 22758
s 22759
+ 22754 22760
= 22761 1
* 622 22743
s 22763
+ 22752 22764
* 17523 22735
s 22766
+ 22754 22767
= 22768 1
+ 16972 622
* 22770 22743
s 22771
+ 18489 17523
* 22773 22735
s 22774
* 1 22735
s 22776
= 22775 22777
= 1 17614
= 17614 1
+ 412 183
* 22781 621
s 22782
+ 322 412
* 22784 628
s 22785
= 22786 1
+ 16971 622
s 22788
= 1 22773
+ 18489 1
+ 18488 1
s 22792
= 22791 22793
spec 11 16971 2880
spec 22794 622 22795
refl 22770
law 22797
subst 22790 22770 22789 22796 22798
= 22786 208
* 22784 1
+ 675 417
= 22801 22802
+ 667 5
* 22804 1
+ 19074 59
= 22805 22806
all 22807
spec 80 412 2880
spec 22808 183 22809
spec 22803 621 22810
refl 22783
law 22812
subst 22800 22782 22788 22811 22813
subst 22787 22789 22770 22799 22814
s 5755
= 17614 22816
+ 412 17
s 22818
= 1 22784
addS 412 17
law 22821
refl 22781
law 22823
subst 22820 22781 22819 22822 22824
= 667 208
+ 322 127
= 1 22827
refl 22818
law 22829
subst 22828 22818 142 2880 22830
refl 322
law 22832
subst 22826 142 22818 22831 22833
subst 20392 22819 22781 22825 22834
refl 17585
law 22836
subst 22817 322 22781 22835 22837
subst 22780 22783 22770 22815 22838
subst 22779 17585 22770 22839 22837
refl 22772
law 22841
subst 22778 22770 17585 22840 22842
+ 22752 22763
s 22844
+ 22754 22766
s 22846
= 22847 208
= 1 22774
* 22773 1
* 18489 1
* 17523 1
+ 22851 22852
= 22850 22853
+ 22723 5
* 22855 1
* 22723 1
+ 22857 59
= 22856 22858
all 22859
spec 80 16972 2880
spec 22860 622 22861
spec 22854 22743 22862
refl 22771
law 22864
subst 22849 22771 22844 22863 22865
refl 22845
law 22867
subst 22848 22844 22771 22866 22868
addS 22752 22763
law 22870
subst 22769 22845 22772 22869 22871
subst 22769 22772 22748 22843 22872
+ 22754 208
= 22761 22874
= 1 22766
= 22766 1
* 183 9747
* 621 22742
* 22878 22879
* 628 22734
* 1 22881
= 22882 22759
* 412 22733
= 1 22884
= 22884 1
* 412 9732
* 412 17
* 322 22888
= 22889 675
refl 22887
law 22891
subst 22890 9732 621 2880 22892
+ 7765 7749
+ 7775 22894
+ 5 22895
= 1 22889
= 22889 1
+ 5 7775
* 14505 22899
* 14549 20822
= 22901 1
+ 22899 22894
+ 20822 1
+ 17 22143
= 22904 22905
spec 20130 7775 20131
spec 22906 22894 22907
* 51 22899
* 127 22899
+ 22909 22910
* 51 20822
* 142 20822
+ 22912 22913
= 22914 1
+ 22899 22910
+ 20822 22913
= 22917 22904
= 22913 1
+ 7749 7765
+ 1 2039
= 22111 22921
spec 15 7749 2880
spec 22922 7765 22923
* 127 7775
+ 163 22925
* 142 2044
+ 161 22927
= 22928 1
+ 7749 22925
+ 2039 22927
= 22931 22111
= 22927 1
* 5 462
* 17 1916
= 22935 70
refl 22934
law 22937
subst 22936 462 2044 7813 22938
* 7749 17
spec 7851 17 7852
* 163 17
* 161 127
= 22943 1171
refl 22942
law 22945
subst 22944 163 7749 13719 22946
= 1 22943
spec 13725 17 13726
subst 22948 22942 22925 22949 22946
subst 22933 22942 22940 22947 22950
subst 22933 22940 22934 22941 22951
subst 22933 22934 7765 22939 22952
refl 22930
law 22954
subst 22932 22925 7765 22953 22955
+ 1 22927
= 22928 22957
refl 22926
law 22959
subst 22958 163 7749 13719 22960
subst 22929 22930 22920 22956 22961
* 142 25
+ 161 1006
= 22963 22964
* 285 8
+ 1790 1363
= 22966 22967
all 22968
spec 74 127 2880
spec 22969 5 22970
spec 22965 7775 22971
subst 22919 22926 22920 22962 22972
subst 22919 22920 22894 22924 22973
refl 22916
law 22975
subst 22918 22910 22894 22974 22976
+ 1 22913
= 22914 22978
= 22912 1
* 51 7775
+ 251 22981
+ 15221 21572
= 22983 1
+ 5 22981
+ 17 21572
= 22986 25
spec 56 7775 2880
refl 22985
law 22989
subst 22987 22981 7775 22988 22990
+ 1 21572
= 22983 22992
refl 22982
law 22994
subst 22993 251 5 21586 22995
subst 22984 22985 22899 22991 22996
spec 21593 7775 21599
subst 22980 22982 22899 22997 22998
refl 22911
law 23000
subst 22979 22909 22899 22999 23001
subst 22915 22916 22903 22977 23002
spec 21693 22899 21694
subst 22902 22911 22903 23003 23004
subst 22902 22903 22896 22908 23005
* 14505 9732
* 14549 22888
= 23008 21691
= 22888 1
* 14503 5
* 14505 17
= 23012 1
+ 251 69
+ 15221 462
= 23015 1
+ 5 69
+ 17 462
= 23018 25
refl 23017
law 23020
subst 23019 69 7775 8297 23021
= 23015 22453
refl 23014
law 23024
subst 23023 251 5 21586 23025
subst 23016 23017 22899 23022 23026
= 21673 21676
spec 20385 17 20386
spec 23028 5 23029
subst 23013 23014 22899 23027 23030
= 22888 1459
refl 9732
law 23033
subst 23032 183 14503 14540 23034
subst 23010 23011 22899 23031 23035
refl 23007
law 23037
subst 23009 9732 22899 23036 23038
* 1 22888
= 22889 23040
subst 23041 412 14505 21177 22892
subst 22898 23007 22900 23039 23042
subst 22898 22900 22896 23006 23043
subst 22897 22887 22896 23044 22892
+ 5 7749
* 14503 23046
+ 17 2039
* 14505 23048
= 23049 1
+ 7775 7765
+ 23046 23051
+ 2044 22523
+ 23048 23053
= 23054 1
+ 7749 23051
+ 5 23056
+ 2039 23053
+ 17 23058
= 23059 25
= 23058 1
+ 7775 22920
+ 2039 22523
+ 2044 23063
= 23064 22143
refl 23062
law 23066
subst 23065 22920 22894 22924 23067
+ 2039 22143
+ 2044 22111
= 23069 23070
+ 901 8
+ 901 1
+ 5 23073
= 23072 23074
all 23075
spec 34 7749 2880
spec 23076 7775 23077
spec 23071 7765 23078
subst 23061 23062 22895 23068 23079
refl 23057
law 23081
subst 23060 23056 22895 23080 23082
+ 23048 1
+ 17 22111
= 23084 23085
spec 20130 7749 20131
spec 23086 23051 23087
subst 23055 23057 22896 23083 23088
* 51 23046
* 17 23046
+ 23090 23091
* 51 23048
* 127 23048
+ 23093 23094
= 23095 1
+ 23046 23091
+ 23048 23094
= 23098 23084
= 23094 1
+ 69 22559
* 127 2039
+ 462 23102
= 23103 1
+ 7775 22559
+ 2044 23102
= 23106 22143
= 23102 1
* 7775 127
spec 10631 127 10632
* 462 142
= 23111 5077
refl 22569
law 23113
subst 23112 69 7775 8297 23114
= 1 23111
spec 10641 127 10642
subst 23116 22569 22559 23117 23114
subst 23108 22569 23109 23115 23118
subst 23108 23109 7765 23110 23119
refl 23105
law 23121
subst 23107 22559 7765 23120 23122
+ 1 23102
= 23103 23124
refl 23101
law 23126
subst 23125 69 7775 8297 23127
subst 23104 23105 23051 23123 23128
* 127 25
+ 462 370
= 23130 23131
spec 21029 5 21030
spec 23132 7749 23133
subst 23100 23101 23051 23129 23134
refl 23097
law 23136
subst 23099 23091 23051 23135 23137
+ 1 23094
= 23095 23139
= 23093 1
+ 251 22233
* 51 2039
+ 15221 23143
= 23144 1
+ 5 22233
+ 17 23143
= 23147 25
spec 56 7749 2880
refl 23146
law 23150
subst 23148 22233 7749 23149 23151
+ 1 23143
= 23144 23153
refl 23142
law 23155
subst 23154 251 5 21586 23156
subst 23145 23146 23046 23152 23157
spec 21593 7749 21599
subst 23141 23142 23046 23158 23159
refl 23092
law 23161
subst 23140 23090 23046 23160 23162
subst 23096 23097 23052 23138 23163
spec 23028 23046 23029
subst 23050 23092 23052 23164 23165
subst 23050 23052 22896 23089 23166
* 14503 9747
* 14505 22733
= 23169 21673
= 22733 1
* 14505 5
* 14549 17
= 23173 1
+ 251 163
+ 15221 161
= 23176 1
+ 5 163
+ 17 161
= 23179 25
refl 23178
law 23181
subst 23180 163 7749 13719 23182
+ 1 161
= 23176 23184
refl 23175
law 23186
subst 23185 251 5 21586 23187
subst 23177 23178 23046 23183 23188
spec 21693 5 21694
subst 23174 23175 23046 23189 23190
= 22733 1459
refl 9747
law 23193
subst 23192 412 14505 21177 23194
subst 23171 23172 23046 23191 23195
refl 23168
law 23197
subst 23170 9747 23046 23196 23198
* 1 22733
= 22884 23200
refl 22878
law 23202
subst 23201 183 14503 14540 23203
subst 22886 23168 23047 23199 23204
subst 22886 23047 22896 23167 23205
subst 22886 22896 22887 23045 23206
subst 22886 22887 16971 22893 23207
subst 22885 22878 16971 23208 23203
* 18488 1
= 23210 22759
= 1 22881
= 22881 1
* 621 412
* 23214 16971
* 628 322
* 23216 18488
* 1 18488
= 23217 23218
spec 5756 412 5757
refl 23215
law 23221
subst 23219 23214 16971 23220 23222
= 1 23217
* 23216 1
* 628 675
= 23225 23226
spec 10534 412 10535
spec 23227 16971 23228
subst 23224 23215 22879 23229 23222
subst 23213 23215 22700 23223 23230
refl 22879
law 23232
subst 23212 22879 22700 23231 23233
refl 22701
law 23235
subst 23211 22700 22879 23234 23236
subst 22883 16971 22878 23209 23237
* 22733 1
* 17523 23239
* 22884 2188
= 23240 23241
* 17569 59
* 672 4598
= 23243 23244
all 23245
* 15135 59
* 967 70
= 23247 23248
all 23249
all 23250
spec 468 183 2880
spec 23251 621 23252
spec 23246 9747 23253
spec 23242 22742 23254
subst 22877 22880 22701 23238 23255
refl 22763
law 23257
subst 22876 22763 22701 23256 23258
refl 22757
law 23260
subst 22875 22701 22763 23259 23261
subst 22762 22765 22748 22873 23262
+ 22754 1
= 22755 23264
refl 22753
law 23266
subst 23265 22699 22702 2880 23267
subst 22756 22757 22748 23263 23268
+ 22735 1
* 18489 23270
+ 22754 22851
= 23271 23272
* 22723 8
+ 22724 22857
= 23274 23275
all 23276
spec 74 16972 2880
spec 23277 22743 23278
spec 23273 1 23279
subst 22751 22753 22748 23269 23280
mp 22749 22750 23281
intro 23282
mp 22741 22745 23283
intro 23284
mp 22732 2880 23285
intro 23286
gen 23287
mp 22705 22721 23288
intro 23289
dne 23290
mp 22698 2880 23291
intro 23292
gen 23293
mp 22627 22689 23294
intro 23295
dne 23296
mp 22624 2880 23297
intro 23298
gen 23299
mp 348 2880 23300
intro 23301
dne 23302
intro 23303
intro 23304
intro 23305
intro 23306
gen 23307
gen 23308
gen 23309
gen 23310
mp 510 22614 23311
intro 23312
* 1916 69
= 23314 1
* 127 83
* 127 69
* 142 23317
= 23318 1
* 127 7777
* 161 163
= 1 23321
spec 13725 70 13726
refl 464
law 23324
subst 23322 464 23320 23323 23325
= 23318 1006
= 23317 1
* 17 163
= 1 23329
= 23329 1
= 23329 70
refl 7777
law 23333
subst 23332 70 1459 8415 23334
subst 23331 22557 22425 22578 23335
subst 23330 7777 22425 23336 23334
* 17 64
= 22925 1
= 22934 59
refl 2284
law 23341
subst 23340 69 7775 8297 23342
* 1459 5
spec 8788 5 8789
* 70 5
= 22942 1459
refl 23346
law 23348
subst 23347 70 1459 8415 23349
= 1 22942
spec 7795 5 8800
subst 23351 23346 23338 23352 23349
subst 23339 23346 23344 23350 23353
subst 23339 23344 2284 23345 23354
subst 23339 2284 22425 23343 23355
= 23317 370
refl 83
law 23358
subst 23357 59 64 7788 23359
subst 23328 23338 22425 23356 23360
subst 23328 22425 7777 23337 23361
refl 23316
law 23363
subst 23327 83 7777 23362 23364
subst 23319 23320 464 23326 23365
spec 21509 59 21510
subst 23315 23316 464 23366 23367
gen 23368
gen 23369
gen 23370
gen 23371
mp 469 23313 23372
intro 23373
* 17 22077
s 23375
= 9735 23376
imp 23377 89
all 23378
imp 23379 89
s 59
* 6 23381
= 23382 455
spec 23378 23381 2880
s 64
* 208 23385
* 1 1
* 1 23387
s 23388
= 23386 23389
* 6 5
s 23391
* 17205 23392
= 23393 1
+ 23387 23388
+ 23387 23395
+ 23387 23396
+ 1 23397
+ 1 23398
+ 1 23399
+ 51 23400
+ 51 23401
* 208 208
* 208 23403
s 23404
* 6 6
* 6 23406
s 23407
= 1 23408
= 23408 1
+ 23401 51
+ 453 454
+ 453 23412
+ 453 23413
+ 5 23414
+ 5 23415
+ 5 23416
+ 51 23417
+ 23418 51
= 23419 1
+ 23400 51
+ 51 23421
+ 23417 51
+ 51 23423
= 23424 328
= 23423 1
+ 51 23399
+ 1 23427
spec 21629 23399 21631
+ 23399 51
+ 1 23430
+ 23416 51
+ 5 23432
= 23433 8
= 23432 1
+ 51 23398
+ 1 23436
spec 21629 23398 21631
+ 23398 51
+ 1 23439
+ 23415 51
+ 5 23441
= 23442 8
= 23441 1
+ 51 23397
+ 1 23445
spec 21629 23397 21631
+ 23397 51
+ 1 23448
+ 23414 51
+ 5 23450
= 23451 8
= 23450 1
+ 51 23396
+ 23387 23454
+ 453 328
+ 453 1
+ 51 23457
= 23456 23458
+ 22077 8
+ 22077 1
+ 5 23461
= 23460 23462
all 23463
spec 34 23387 2880
spec 23464 51 23465
spec 23459 23396 23466
+ 23396 51
+ 23387 23468
+ 23413 51
+ 453 23470
= 23471 23457
= 23470 1
+ 51 23395
+ 23387 23474
spec 23459 23395 23466
+ 23395 51
+ 23387 23477
+ 23412 51
+ 453 23479
= 23480 23457
= 23479 1
+ 51 23388
+ 23387 23483
spec 23459 23388 23466
+ 23388 51
+ 23387 23486
+ 454 51
+ 453 23488
= 23489 23457
+ 454 1
+ 1 454
= 23491 23492
spec 15 23388 2880
spec 23493 51 23494
refl 23487
law 23496
subst 23490 23486 23483 23495 23497
+ 23412 1
+ 453 23491
= 23499 23500
+ 22077 5
+ 23502 1
= 23503 23460
all 23504
spec 23 23387 2880
spec 23505 23388 23506
spec 23501 51 23507
subst 23482 23487 23484 23498 23508
subst 23482 23484 23474 23485 23509
refl 23478
law 23511
subst 23481 23477 23474 23510 23512
+ 23413 1
+ 453 23499
= 23514 23515
spec 23505 23395 23506
spec 23516 51 23517
subst 23473 23478 23475 23513 23518
subst 23473 23475 23454 23476 23519
refl 23469
law 23521
subst 23472 23468 23454 23520 23522
+ 23414 1
+ 453 23514
= 23524 23525
spec 23505 23396 23506
spec 23526 51 23527
subst 23453 23469 23455 23523 23528
subst 23453 23455 23445 23467 23529
refl 23449
law 23531
subst 23452 23448 23445 23530 23532
+ 23415 1
+ 5 23524
= 23534 23535
spec 22 23397 20172
spec 23536 51 23537
subst 23444 23449 23446 23533 23538
subst 23444 23446 23436 23447 23539
refl 23440
law 23541
subst 23443 23439 23436 23540 23542
+ 23416 1
+ 5 23534
= 23544 23545
spec 22 23398 20172
spec 23546 51 23547
subst 23435 23440 23437 23543 23548
subst 23435 23437 23427 23438 23549
refl 23431
law 23551
subst 23434 23430 23427 23550 23552
+ 23417 1
+ 5 23544
= 23554 23555
spec 22 23399 20172
spec 23556 51 23557
subst 23426 23431 23428 23553 23558
subst 23426 23428 23401 23429 23559
refl 23422
law 23561
subst 23425 23421 23401 23560 23562
+ 23418 1
+ 51 23554
= 23564 23565
spec 22126 23400 22127
spec 23566 51 23567
subst 23420 23422 23402 23563 23568
s 23401
= 1 23419
+ 23401 0
s 23572
+ 23418 0
s 23574
= 23575 208
add0 23401
law 23577
refl 23573
law 23579
subst 23576 23572 23401 23578 23580
addS 23401 0
law 23582
subst 23420 23573 23570 23581 23583
refl 23411
law 23585
subst 23571 23411 23570 23584 23586
= 23408 208
= 23407 1
+ 1 23387
+ 1 23590
+ 51 23591
* 328 23592
+ 5 453
+ 5 23594
+ 51 23595
* 20381 23596
= 23597 1
+ 1 23396
+ 23592 23599
+ 5 23413
+ 23596 23601
= 23602 1
+ 23591 23599
+ 51 23604
+ 23595 23601
+ 51 23606
= 23607 328
= 23606 1
+ 23590 23599
+ 1 23610
+ 23594 23601
+ 5 23612
= 23613 8
= 23612 1
+ 23387 23599
+ 1 23616
+ 453 23601
+ 5 23618
= 23619 8
+ 453 8
+ 5 23457
= 23621 23622
spec 23464 1 23465
spec 23623 23396 23624
refl 23617
law 23626
subst 23620 23616 23398 23625 23627
+ 23594 1
= 23629 23622
spec 22 23387 20172
spec 23630 23599 23631
subst 23615 23617 23399 23628 23632
refl 23611
law 23634
subst 23614 23610 23399 23633 23635
+ 23595 1
+ 5 23629
= 23637 23638
spec 22 23590 20172
spec 23639 23599 23640
subst 23609 23611 23400 23636 23641
refl 23605
law 23643
subst 23608 23604 23400 23642 23644
+ 23596 1
+ 51 23637
= 23646 23647
spec 22126 23591 22127
spec 23648 23599 23649
subst 23603 23605 23401 23645 23650
* 51 23592
* 1 23592
+ 23652 23653
* 51 23596
* 5 23596
+ 23655 23656
= 23657 1
+ 23592 23653
+ 23596 23656
= 23660 23646
= 23656 1
* 1 23591
+ 52 23663
* 5 23595
+ 20222 23665
= 23666 1
+ 1 23663
+ 5 23665
= 23669 8
= 23665 1
* 1 23590
+ 23387 23672
* 5 23594
+ 453 23674
= 23675 23457
* 5 8
+ 453 59
= 23677 23678
spec 73 1 20274
spec 23679 23387 23680
refl 23673
law 23682
subst 23676 23672 23395 23681 23683
spec 23679 23590 23680
subst 23671 23673 23396 23684 23685
refl 23668
law 23687
subst 23670 23663 23396 23686 23688
+ 1 23665
= 23666 23690
refl 23664
law 23692
subst 23691 52 1 4826 23693
subst 23667 23668 23599 23689 23694
spec 20288 23591 20289
subst 23662 23664 23599 23695 23696
refl 23659
law 23698
subst 23661 23653 23599 23697 23699
+ 1 23656
= 23657 23701
= 23655 1
* 51 23591
+ 22230 23704
* 51 23595
+ 22230 23706
= 23707 1
+ 51 23704
+ 51 23706
= 23710 328
= 23706 1
* 51 23590
+ 55 23713
* 51 23594
+ 251 23715
= 23716 1
+ 1 23713
+ 5 23715
= 23719 8
= 23715 1
* 51 23387
+ 55 23722
* 51 453
+ 251 23724
= 23725 1
+ 1 23722
+ 5 23724
= 23728 8
spec 56 23387 2880
refl 23727
law 23731
subst 23729 23722 23387 23730 23732
+ 1 23724
= 23725 23734
refl 23723
law 23736
subst 23735 55 1 16070 23737
subst 23726 23727 23590 23733 23738
spec 21597 1 21598
spec 21596 23387 23740
subst 23721 23723 23590 23739 23741
refl 23718
law 23743
subst 23720 23713 23590 23742 23744
+ 1 23715
= 23716 23746
refl 23714
law 23748
subst 23747 55 1 16070 23749
subst 23717 23718 23591 23745 23750
spec 21596 23590 23740
subst 23712 23714 23591 23751 23752
refl 23709
law 23754
subst 23711 23704 23591 23753 23755
+ 1 23706
= 23707 23757
refl 23705
law 23759
subst 23758 22230 51 22245 23760
subst 23708 23709 23592 23756 23761
spec 22252 23591 22253
subst 23703 23705 23592 23762 23763
refl 23654
law 23765
subst 23702 23652 23592 23764 23766
subst 23658 23659 23600 23700 23767
spec 20385 1 20386
spec 20384 23592 23769
subst 23598 23654 23600 23768 23770
subst 23598 23600 23401 23651 23771
* 328 23403
* 20381 23406
= 23774 20382
= 23406 1
* 328 328
* 20381 20381
= 23778 1
+ 328 23590
spec 22125 23590 22676
* 1 328
+ 22250 23782
* 51 20381
* 5 20381
+ 23784 23785
= 23786 1
+ 328 23782
+ 20381 23785
= 23789 22124
= 23785 1
+ 52 23387
+ 20222 453
+ 1 453
= 23793 23794
refl 23792
law 23796
subst 23795 52 1 4826 23797
spec 20288 1 20289
subst 23791 23792 23590 23798 23799
refl 23788
law 23801
subst 23790 23782 23590 23800 23802
+ 1 23785
= 23786 23804
= 23784 1
+ 22230 251
= 23807 1
+ 51 55
+ 51 251
= 23810 328
refl 23809
law 23812
subst 23811 55 1 16070 23813
+ 1 251
= 23807 23815
refl 22251
law 23817
subst 23816 22230 51 22245 23818
subst 23808 23809 328 23814 23819
spec 22252 1 22253
subst 23806 22251 328 23820 23821
refl 23783
law 23823
subst 23805 22250 328 23822 23824
subst 23787 23788 23780 23803 23825
spec 20384 328 23769
subst 23779 23783 23780 23826 23827
subst 23779 23780 23592 23781 23828
* 328 208
* 20381 6
= 23831 20382
refl 23830
law 23833
subst 23832 208 328 16156 23834
* 1 6
= 23406 23836
refl 23403
law 23838
subst 23837 208 328 16156 23839
subst 23776 23830 23777 23835 23840
subst 23776 23777 23592 23829 23841
refl 23773
law 23843
subst 23775 23403 23592 23842 23844
* 1 23406
= 23407 23846
refl 23404
law 23848
subst 23847 208 328 16156 23849
subst 23589 23773 23593 23845 23850
subst 23589 23593 23401 23772 23851
refl 23405
law 23853
subst 23588 23404 23401 23852 23854
subst 23410 23570 23411 23587 23855
subst 23410 23411 23402 23569 23856
subst 23409 23405 23402 23857 23854
+ 51 328
+ 51 23590
* 23859 23860
+ 51 20381
+ 51 23594
* 23862 23863
= 23864 1
+ 1 23599
+ 51 23866
+ 23860 23867
+ 5 23601
+ 51 23869
+ 23863 23870
= 23871 1
+ 23590 23867
+ 51 23873
+ 23594 23870
+ 51 23875
= 23876 328
= 23875 1
+ 23387 23867
+ 1 23879
+ 453 23870
+ 5 23881
= 23882 8
= 23881 1
+ 23387 23866
+ 51 23885
+ 453 23869
+ 51 23887
= 23888 328
= 23887 1
spec 23623 23599 23624
subst 23890 23617 23399 23628 23891
refl 23886
law 23893
subst 23889 23885 23399 23892 23894
spec 23459 23866 23466
subst 23884 23886 23427 23895 23896
refl 23880
law 23898
subst 23883 23879 23427 23897 23899
spec 23630 23867 23631
subst 23878 23880 23428 23900 23901
subst 23878 23428 23401 23429 23902
refl 23874
law 23904
subst 23877 23873 23401 23903 23905
+ 23863 1
+ 51 23629
= 23907 23908
spec 22126 23590 22127
spec 23909 23867 23910
subst 23872 23874 23402 23906 23911
* 51 23860
* 328 23860
+ 23913 23914
* 51 23863
* 20381 23863
+ 23916 23917
= 23918 1
+ 23860 23914
+ 23863 23917
= 23921 23907
= 23917 1
+ 1 23395
+ 23860 23924
+ 5 23412
+ 23863 23926
= 23927 1
+ 23590 23924
+ 51 23929
+ 23594 23926
+ 51 23931
= 23932 328
= 23931 1
+ 23387 23924
+ 1 23935
+ 453 23926
+ 5 23937
= 23938 8
spec 23623 23395 23624
refl 23936
law 23941
subst 23939 23935 23599 23940 23942
spec 23630 23924 23631
subst 23934 23936 23866 23943 23944
refl 23930
law 23946
subst 23933 23929 23866 23945 23947
spec 23909 23924 23910
subst 23928 23930 23867 23948 23949
* 1 23860
+ 23913 23951
* 5 23863
+ 23916 23953
= 23954 1
+ 23860 23951
+ 23863 23953
= 23957 23907
= 23953 1
+ 52 23672
+ 20222 23674
= 23961 1
+ 1 23672
+ 5 23674
= 23964 8
refl 23963
law 23966
subst 23965 23672 23395 23681 23967
+ 1 23674
= 23961 23969
refl 23960
law 23971
subst 23970 52 1 4826 23972
subst 23962 23963 23924 23968 23973
spec 20288 23590 20289
subst 23959 23960 23924 23974 23975
refl 23956
law 23977
subst 23958 23951 23924 23976 23978
+ 1 23953
= 23954 23980
= 23916 1
+ 22230 23713
+ 22230 23715
= 23984 1
+ 51 23713
+ 51 23715
= 23987 328
refl 23986
law 23989
subst 23988 23713 23590 23742 23990
= 23984 23746
refl 23983
law 23993
subst 23992 22230 51 22245 23994
subst 23985 23986 23860 23991 23995
spec 22252 23590 22253
subst 23982 23983 23860 23996 23997
refl 23952
law 23999
subst 23981 23913 23860 23998 24000
subst 23955 23956 23925 23979 24001
spec 20384 23860 23769
subst 23923 23952 23925 24002 24003
subst 23923 23925 23867 23950 24004
refl 23920
law 24006
subst 23922 23914 23867 24005 24007
+ 1 23917
= 23918 24009
refl 23915
law 24011
subst 24010 23913 23860 23998 24012
subst 23919 23920 23868 24008 24013
* 23862 1
+ 55 20382
= 24015 24016
spec 20385 328 20386
spec 24017 23860 24018
subst 23865 23915 23868 24014 24019
subst 23865 23868 23402 23912 24020
* 208 1
s 24022
* 23859 24023
* 23862 23392
= 24025 24015
= 23392 1
+ 23590 51
+ 23594 51
= 24029 1
+ 51 23387
+ 1 24031
spec 21629 23387 21631
+ 23387 51
+ 1 24034
+ 453 51
+ 5 24036
= 24037 8
= 23457 23794
spec 15 23387 2880
spec 24039 51 24040
refl 24035
law 24042
subst 24038 24034 24031 24041 24043
spec 23630 51 23631
subst 24030 24035 24032 24044 24045
subst 24030 24032 23860 24033 24046
s 23590
= 1 24029
+ 23590 0
s 24050
+ 23594 0
s 24052
= 24053 208
add0 23590
law 24055
refl 24051
law 24057
subst 24054 24050 23590 24056 24058
addS 23590 0
law 24060
subst 24030 24051 24048 24059 24061
refl 24028
law 24063
subst 24049 24028 24048 24062 24064
= 23392 208
= 23391 1
* 328 1
* 20381 5
= 24069 1
+ 55 23387
+ 251 453
= 24072 23794
refl 24071
law 24074
subst 24073 55 1 16070 24075
spec 20384 1 23769
subst 24070 24071 23590 24076 24077
= 23391 64
refl 24022
law 24080
subst 24079 208 328 16156 24081
subst 24067 24068 23590 24078 24082
refl 24023
law 24084
subst 24066 24022 23590 24083 24085
subst 24027 24048 24028 24065 24086
subst 24027 24028 23860 24047 24087
refl 24024
law 24089
subst 24026 24023 23860 24088 24090
* 1 23392
= 23393 24092
s 208
= 17205 1
+ 328 51
+ 20381 51
= 24097 1
+ 51 16129
+ 51 16132
= 24100 328
refl 24099
law 24102
subst 24101 16129 328 16131 24103
spec 22125 51 22676
subst 24098 24099 23859 24104 24105
s 328
= 1 24097
+ 328 0
s 24109
+ 20381 0
s 24111
= 24112 208
add0 328
law 24114
refl 24110
law 24116
subst 24113 24109 328 24115 24117
addS 328 0
law 24119
subst 24098 24110 24107 24118 24120
refl 24096
law 24122
subst 24108 24096 24107 24121 24123
= 17205 208
refl 24094
law 24126
subst 24125 208 328 16156 24127
subst 24095 24107 24096 24124 24128
subst 24095 24096 23859 24106 24129
* 24094 24023
refl 24131
law 24132
subst 24093 24094 23859 24130 24133
subst 23394 24024 23861 24091 24134
subst 23394 23861 23402 24021 24135
subst 23394 23402 23405 23858 24136
subst 23390 208 5 11859 24137
mp 23383 23384 24138
intro 24139
mp 23380 2880 24140
intro 24141
gen 24142
mp 211 11852 24143
intro 24144
dne 24145
intro 24146
gen 24147
mp 461 23374 24148
intro 24149
spec 213 1 2880
mp 207 24151 9994
intro 24152
gen 24153
mp 452 24150 24154
intro 24155
imp 439 89
all 24157
= 18877 17
imp 24159 89
all 24160
imp 24161 89
imp 24162 89
imp 720 24163
imp 24164 89
imp 24165 89
all 24166
imp 24167 89
* 208 5
spec 429 24169 2880
spec 24168 17 24170
imp 728 89
all 24172
imp 24173 89
spec 24172 1 2880
imp 18884 728
* 490 1
+ 24177 5
= 24178 621
imp 24179 89
all 24180
imp 24181 89
imp 24182 89
imp 16701 24183
imp 24184 89
imp 24185 16710
all 24186
= 432 628
imp 24188 89
all 24189
imp 24190 89
imp 24191 89
imp 275 24192
imp 24193 89
= 628 277
imp 24195 89
all 24196
imp 24197 89
imp 24198 89
imp 275 24199
imp 24200 89
imp 24194 24201
all 24202
all 24203
spec 443 127 2880
spec 24204 17 24205
spec 24187 5 24206
spec 24176 1 24207
mp 439 24208 2880
mp 284 24175 24209
intro 24210
mp 24174 2880 24211
intro 24212
gen 24213
mp 24158 24171 24214
intro 24215
dne 24216
gen 24217
gen 24218
gen 24219
mp 450 24156 24220
intro 24221
mp 438 2880 19023
intro 24223
dne 24224
mp 275 2880 24225
mp 436 2880 2880
intro 24227
intro 24228
mp 438 2880 24229
intro 24230
dne 24231
spec 573 1 2880
= 1 19036
subst 24234 432 142 2880 19044
subst 3319 432 277 19045 24235
mp 278 24233 24236
intro 24237
mp 575 2880 24238
intro 24239
gen 24240
mp 435 24232 24241
intro 24242
dne 24243
mp 281 24226 24244
intro 24245
intro 24246
gen 24247
gen 24248
gen 24249
gen 24250
mp 444 24222 24251
intro 24252
= 418 183
imp 24254 89
all 24255
imp 24256 89
imp 24257 89
imp 416 24258
imp 24259 89
imp 24260 89
all 24261
imp 24262 89
imp 428 24263
all 24264
= 11864 0
imp 24266 89
all 24267
imp 24268 89
imp 24269 89
imp 11863 24270
imp 24271 89
imp 24272 89
all 24273
imp 24274 89
ind 428
+ 58 0
= 24277 0
imp 24278 89
all 24279
imp 24280 89
imp 24281 89
imp 356 24282
imp 24283 89
spec 24273 0 2880
mp 356 2880 22629
* 208 0
+ 24287 0
= 24288 0
spec 24279 0 2880
* 6 0
+ 24291 0
= 24292 1
mul0 208
law 24294
add0 24287
law 24296
subst 24293 24287 0 24295 24297
mp 24289 24290 24298
intro 24299
mp 24281 24286 24300
intro 24301
mp 24284 24285 24302
intro 24303
mp 24275 24276 24304
+ 675 5
= 24306 412
imp 24307 89
all 24308
imp 24309 89
imp 24310 89
imp 8953 24311
imp 24312 89
imp 24313 89
all 24314
imp 24315 89
mp 422 2880 2880
intro 24317
intro 24318
mp 424 2880 24319
intro 24320
dne 24321
+ 19074 5
= 24323 322
imp 24324 89
all 24325
imp 24326 89
imp 24327 89
imp 11890 24328
imp 24329 89
imp 24330 89
all 24331
imp 24332 89
= 6 412
imp 24334 89
= 16915 322
imp 24336 89
all 24337
imp 24338 89
+ 675 183
= 24340 412
imp 24341 89
all 24342
imp 24343 89
imp 24344 89
imp 24339 24345
imp 24346 89
spec 24331 6 2880
imp 22655 89
= 16920 5
imp 24350 89
all 24351
imp 24352 89
imp 24349 24353
imp 8969 24354
spec 225 6 2880
spec 24355 412 24356
mp 18224 24357 2880
mp 24335 24358 2880
mp 24339 2880 24359
+ 417 6
= 24361 183
spec 24342 1 2880
+ 672 183
= 24364 1
s 418
s 19066
= 24367 208
refl 24366
law 24369
subst 24368 418 17 2880 24370
addS 417 5
law 24372
subst 24365 24366 183 24371 24373
mp 24362 24363 24374
intro 24375
mp 24344 24360 24376
intro 24377
mp 24347 24348 24378
intro 24379
mp 24333 2880 24380
intro 24381
+ 675 0
= 24383 412
imp 24384 89
all 24385
imp 24386 89
imp 24387 89
imp 9655 24388
imp 24389 89
spec 24331 0 2880
spec 356 127 2880
mp 9655 2880 24392
* 412 208
+ 24394 0
= 24395 183
spec 24385 208 2880
+ 19484 0
= 24398 1
+ 417 412
= 19329 1
+ 64 1
+ 64 183
= 24402 24403
= 1 322
= 1 183
refl 6
law 24407
subst 24406 6 412 2880 24408
refl 412
law 24410
subst 24405 412 6 24409 24411
+ 58 6
refl 24413
law 24414
subst 24404 6 412 24412 24415
subst 24401 24361 183 24374 24416
mulS 412 1
law 24418
add0 24394
law 24420
subst 24399 24394 24400 24419 24421
subst 24399 24400 183 24417 24422
mp 24396 24397 24423
intro 24424
mp 24387 24393 24425
intro 24426
mp 24390 24391 24427
intro 24428
mp 24333 2880 24429
intro 24430
mp 24335 24382 24431
intro 24432
dne 24433
mp 24333 2880 24434
intro 24435
gen 24436
mp 421 24322 24437
intro 24438
dne 24439
intro 24440
mp 424 2880 19220
intro 24442
dne 24443
mp 416 24441 24444
mp 24316 2880 24445
intro 24446
gen 24447
mp 427 2880 24448
intro 24449
dne 24450
intro 24451
gen 24452
mp 24265 24305 24453
gen 24454
mp 430 24253 24455
intro 24456
= 8 412
imp 24458 89
all 24459
imp 24460 89
imp 24461 397
imp 361 24462
all 24463
imp 24464 401
imp 24465 89
imp 24466 89
imp 361 24467
imp 24468 89
imp 24469 89
all 24470
imp 24471 89
imp 409 24472
all 24473
imp 1678 397
imp 361 24475
all 24476
imp 24477 215
imp 24478 89
imp 24479 89
imp 361 24480
imp 24481 89
imp 24482 89
all 24483
imp 24484 89
ind 409
= 59 183
imp 24487 89
all 24488
imp 24489 89
imp 1678 24490
imp 361 24491
all 24492
imp 117 89
imp 24493 24494
imp 24495 89
imp 24496 89
imp 356 24497
imp 24498 89
spec 24483 208 2880
= 328 0
imp 24501 89
all 24502
imp 24503 89
spec 196 0 2880
spec 4801 1 4802
spec 4800 0 24506
mp 361 24507 2880
mp 1678 24508 2880
mp 24504 24505 24509
intro 24510
dne 24511
intro 24512
intro 24513
gen 24514
mp 24493 2880 24515
mp 117 24516 18859
intro 24517
mp 24496 24286 24518
intro 24519
mp 24499 24500 24520
intro 24521
mp 24485 24486 24522
= 8 322
imp 24524 89
all 24525
imp 24526 89
imp 24527 397
imp 361 24528
all 24529
imp 739 89
imp 24530 24531
imp 24532 89
imp 24533 89
imp 361 24534
imp 24535 89
imp 24536 89
all 24537
imp 24538 89
* 5 183
= 328 24540
imp 24541 89
all 24542
imp 24543 89
* 17 412
= 59 24545
imp 24546 89
all 24547
imp 24548 89
imp 24461 24549
imp 361 24550
all 24551
= 128 24540
imp 24553 89
all 24554
imp 24555 89
imp 24556 89
imp 24552 24557
imp 24558 89
imp 24559 89
imp 24544 24560
imp 24561 89
spec 24537 23836 2880
spec 367 6 5121
mp 361 24564 2880
spec 356 5 2880
mp 10014 24565 24566
mp 24544 2880 24567
imp 24406 89
spec 8314 183 8316
imp 477 525
imp 361 24571
spec 24572 1 2880
mp 361 24573 2880
spec 246 17 8954
spec 224 183 21958
mp 24461 24576 2880
mp 24569 24577 2880
mp 416 24575 24578
mp 393 24574 24579
mp 397 24570 24580
mp 24549 2880 24581
intro 24582
= 64 24540
spec 24547 5 2880
= 1459 24545
subst 1047 1 183 2880 4464
* 1 412
= 417 24588
spec 66 183 2880
spec 24589 5 24590
subst 24586 183 1 24587 24591
mp 24584 24585 24592
intro 24593
mp 24549 2880 24594
intro 24595
mp 24569 24583 24596
intro 24597
dne 24598
intro 24599
intro 24600
gen 24601
mp 24552 2880 24602
= 8 24540
imp 24604 89
all 24605
imp 24606 89
spec 4953 1 4954
spec 19708 23836 24608
mp 136 24609 2880
spec 388 1 2880
spec 387 6 24611
mp 10014 24612 24566
mp 24607 24610 24613
mp 24556 24603 24614
intro 24615
mp 24559 24568 24616
intro 24617
mp 24562 24563 24618
intro 24619
intro 24620
mp 136 2880 2880
intro 24622
intro 24623
mp 402 2880 24624
intro 24625
dne 24626
mp 136 24621 24627
intro 24628
mp 400 2880 2880
intro 24630
intro 24631
mp 402 2880 24632
intro 24633
dne 24634
mp 400 24629 24635
intro 24636
mp 403 2880 2880
intro 24638
intro 24639
mp 405 2880 24640
intro 24641
dne 24642
mp 403 24637 24643
intro 24644
mp 405 2880 18190
intro 24646
dne 24647
mp 361 24645 24648
intro 24649
mp 406 24650 2880
mp 24539 2880 24651
intro 24652
gen 24653
mp 408 2880 24654
intro 24655
dne 24656
intro 24657
gen 24658
mp 24474 24523 24659
gen 24660
mp 411 24457 24661
intro 24662
+ 8329 1
= 24664 69
imp 24665 89
all 24666
imp 24667 89
= 25 8329
imp 24669 89
all 24670
imp 24671 89
= 128 21017
imp 24673 89
all 24674
imp 24675 89
+ 21017 1
= 24677 5
imp 24678 89
all 24679
imp 24680 89
imp 24681 136
imp 24676 24682
spec 19709 20222 19710
spec 24683 59 24684
= 5 20222
imp 1931 136
spec 125 5 2880
spec 24687 20222 24688
= 1 8329
refl 20222
law 24691
subst 24690 20222 5 14267 24692
mp 24686 24689 24693
mp 24672 24685 24694
= 24677 163
imp 24696 89
all 24697
imp 24698 89
imp 361 24699
imp 8846 24700
= 162 1822
imp 24702 89
all 24703
imp 24704 89
imp 123 24705
imp 19753 24706
all 24707
= 9370 163
imp 24709 89
all 24710
imp 24711 89
imp 123 24712
imp 9703 24713
all 24714
all 24715
spec 172 5 2880
spec 24716 5 24717
spec 24708 51 24718
spec 24701 1 24719
mp 8842 24720 8864
mp 361 24721 2880
mp 24668 24695 24722
intro 24723
gen 24724
gen 24725
mp 389 24663 24726
intro 24727
= 1006 462
imp 24729 89
all 24730
imp 24731 89
* 127 64
= 24733 69
spec 24730 64 2880
* 142 7775
= 24736 1
* 370 5
* 1822 17
= 24739 1459
refl 24738
law 24741
subst 24740 370 17 2880 24742
= 1 24739
spec 7834 5 7840
subst 24744 24738 24733 24745 24742
subst 24737 24738 69 24743 24746
mp 24734 24735 24747
intro 24748
mp 24732 2880 24749
intro 24750
gen 24751
mp 373 2880 24752
intro 24753
dne 24754
intro 24755
gen 24756
gen 24757
gen 24758
mp 382 24728 24759
intro 24760
+ 22230 1
= 24762 69
imp 24763 89
all 24764
imp 24765 89
= 328 22230
imp 24767 89
all 24768
imp 24769 89
= 24762 5
imp 24771 89
all 24772
imp 24773 89
imp 24774 361
imp 24770 24775
spec 4801 22230 4802
spec 24776 59 24777
= 51 22230
imp 4834 361
spec 125 51 2880
spec 24780 22230 24781
= 1 22230
refl 22230
law 24784
subst 24783 22230 51 22245 24785
mp 24779 24782 24786
mp 24770 24778 24787
= 24762 163
imp 24789 89
all 24790
imp 24791 89
imp 361 24792
imp 602 24793
= 19764 1822
imp 24795 89
all 24796
imp 24797 89
imp 123 24798
imp 473 24799
all 24800
spec 19779 5 19780
spec 24801 51 24802
spec 24794 1 24803
mp 332 24804 2880
mp 361 24805 2880
mp 24766 24788 24806
intro 24807
intro 24808
gen 24809
gen 24810
mp 369 24761 24811
intro 24812
gen 10020
mp 357 24813 24814
intro 24815
imp 1047 89
spec 224 5 21958
mp 219 24818 11615
spec 24687 1 24688
subst 1047 1 5 2880 4464
mp 119 24820 24821
mp 123 2880 24822
intro 24823
mp 24817 24819 24824
intro 24825
gen 24826
gen 24827
mp 352 24816 24828
intro 24829
+ 22733 1
= 24831 163
imp 24832 89
all 24833
imp 24834 89
= 334 22733
imp 24836 89
all 24837
imp 24838 89
= 1237 17881
imp 24840 89
all 24841
imp 24842 89
+ 17881 1
= 24844 5
imp 24845 89
all 24846
imp 24847 89
= 1237 5
imp 24849 89
all 24850
imp 24851 89
imp 24848 24852
imp 24843 24853
= 14370 17
imp 24855 89
all 24856
imp 24857 89
= 14370 5
imp 24859 89
all 24860
imp 24861 89
imp 123 24862
imp 24858 24863
all 24864
spec 140 22071 2880
spec 24865 9747 24866
spec 24854 70 24867
+ 161 51
+ 24869 1
= 24870 22733
imp 24871 89
all 24872
imp 24873 89
= 334 24869
imp 24875 89
all 24876
imp 24877 89
+ 1235 51
= 1237 24879
imp 24880 89
all 24881
imp 24882 89
+ 24879 1
= 24884 5
imp 24885 89
all 24886
imp 24887 89
imp 24888 24852
imp 24883 24889
+ 163 51
spec 24865 24891 24866
spec 24890 9747 24892
= 22071 24891
= 333 1
imp 24895 24852
spec 125 22071 2880
spec 24896 24891 24897
= 1 24869
= 24869 1
spec 22922 51 22923
= 24869 16129
refl 24891
law 24903
subst 24902 163 7749 13719 24904
subst 24900 22277 22091 24901 24905
subst 24899 24891 22091 24906 24904
s 7749
+ 2039 51
= 1 24909
= 24909 1
+ 2039 0
s 24912
= 24913 208
add0 7749
law 24915
refl 22283
law 24917
subst 24914 22282 7749 24916 24918
addS 7749 0
law 24920
subst 24911 22283 24908 24919 24921
refl 22277
law 24923
subst 24910 22277 24908 24922 24924
= 333 208
refl 22071
law 24927
subst 24926 163 7749 13719 24928
subst 24895 24908 22277 24925 24929
subst 24895 22277 22091 24901 24930
subst 24895 22091 24891 24907 24931
mp 24894 24898 24932
mp 24878 24893 24933
+ 161 17
+ 24935 1
= 24936 22733
imp 24937 89
all 24938
imp 24939 89
= 24870 24935
imp 24941 89
all 24942
imp 24943 89
+ 1235 127
= 24884 24945
imp 24946 89
all 24947
imp 24948 89
+ 24945 1
= 24950 5
imp 24951 89
all 24952
imp 24953 89
imp 24954 24888
imp 24949 24955
+ 14368 51
+ 24957 1
= 24958 17
imp 24959 89
all 24960
imp 24961 89
= 24958 5
imp 24963 89
all 24964
imp 24965 89
imp 123 24966
imp 24962 24967
all 24968
+ 163 5
spec 140 24891 2880
spec 24969 24970 24971
spec 24956 9747 24972
= 162 161
imp 24974 89
all 24975
imp 24976 89
= 6246 1235
imp 24978 89
all 24979
imp 24980 89
+ 1235 5
= 24884 24982
imp 24983 89
all 24984
imp 24985 89
imp 361 24986
imp 24981 24987
+ 14368 1
= 24989 14368
imp 24990 89
all 24991
imp 24992 89
+ 14368 17
+ 24994 1
+ 14368 5
= 24995 24996
imp 24997 89
all 24998
imp 24999 89
imp 123 25000
imp 24993 25001
all 25002
* 628 285
+ 25004 1
= 25005 127
imp 25006 89
all 25007
imp 25008 89
+ 25004 17
+ 25010 1
= 25011 150
imp 25012 89
all 25013
imp 25014 89
imp 123 25015
imp 25009 25016
all 25017
all 25018
spec 159 163 2880
spec 25019 163 25020
spec 25003 51 25021
spec 24988 5 25022
spec 107 163 2880
mp 24977 25023 25024
mp 332 25025 2880
mp 24944 24973 25026
= 24970 9747
= 24935 1
imp 25029 24954
spec 125 24970 2880
spec 25030 9747 25031
= 1 22733
subst 25033 9747 23046 23196 23194
+ 7749 5
spec 22922 5 22923
= 24935 42
refl 24970
law 25038
subst 25037 163 7749 13719 25039
subst 25029 25035 23046 25036 25040
subst 25029 23046 9747 25034 25041
mp 25028 25032 25042
mp 24940 25027 25043
mp 24874 24934 25044
mp 24839 24868 25045
= 9742 142
imp 25047 89
all 25048
imp 25049 89
= 24844 1822
imp 25051 89
all 25052
imp 25053 89
imp 136 25054
imp 25050 25055
= 9795 285
imp 25057 89
all 25058
imp 25059 89
= 19439 1790
imp 25061 89
all 25062
imp 25063 89
imp 123 25064
imp 25060 25065
all 25066
= 19511 163
imp 25068 89
all 25069
imp 25070 89
imp 123 25071
imp 13312 25072
all 25073
all 25074
spec 172 412 2880
spec 25075 17 25076
spec 25067 5 25077
spec 25056 1 25078
mp 327 25079 2880
mp 123 25080 2880
mp 24835 25046 25081
intro 25082
intro 25083
intro 25084
gen 25085
gen 25086
gen 25087
gen 25088
mp 345 24830 25089
intro 25090
= 51 258
imp 25092 89
all 25093
imp 25094 89
imp 25095 89
imp 256 25096
imp 25097 89
= 51 277
imp 25099 89
all 25100
imp 25101 89
imp 25102 89
imp 275 25103
imp 25104 89
s 7818
+ 25106 1
= 25107 291
imp 25108 89
all 25109
imp 25110 89
+ 296 7818
= 51 25112
imp 25113 89
all 25114
imp 25115 89
imp 25116 89
imp 25111 25117
imp 25118 89
imp 25105 25119
imp 269 25120
all 25121
all 25122
imp 25098 89
imp 25123 25124
imp 25125 89
imp 25126 89
imp 25098 25127
imp 25128 89
imp 25129 89
all 25130
imp 25131 89
spec 318 51 2880
s 22230
= 250 25134
imp 25135 89
all 25136
imp 25137 89
* 1 25134
+ 25139 51
= 51 25140
imp 25141 89
all 25142
imp 25143 89
imp 25144 89
imp 25138 25145
imp 25146 89
* 183 51
s 25148
= 7 25149
imp 25150 89
all 25151
imp 25152 89
* 1 25149
+ 25154 5
= 51 25155
imp 25156 89
all 25157
imp 25158 89
imp 25159 89
imp 25153 25160
imp 25161 89
+ 24908 1
* 289 51
s 25164
= 25163 25165
imp 25166 89
all 25167
imp 25168 89
* 1 25165
+ 25170 7749
= 51 25171
imp 25172 89
all 25173
imp 25174 89
imp 25175 89
imp 25169 25176
imp 25177 89
imp 25162 25178
imp 269 25179
all 25180
all 25181
imp 25147 89
imp 25182 25183
imp 25184 89
imp 25185 89
imp 25147 25186
imp 25187 89
spec 25130 51 2880
+ 249 0
= 25190 25134
spec 25136 0 2880
= 25190 1
+ 51 51
= 1 25134
= 25134 1
= 1 25194
= 25194 1
+ 51 0
s 25199
= 25200 208
add0 51
law 25202
refl 25200
law 25204
subst 25201 25199 51 25203 25205
addS 51 0
law 25207
subst 25198 25200 249 25206 25208
refl 25194
law 25210
subst 25197 25194 249 25209 25211
= 25134 208
refl 25134
law 25214
subst 25213 22230 51 22245 25215
subst 25196 249 25194 25212 25216
subst 25195 25134 25194 25217 25215
+ 25194 0
add0 25194
law 25220
= 25190 5765
refl 25190
law 25223
subst 25222 249 25194 25212 25224
subst 25193 25219 25194 25221 25225
subst 25193 25194 25134 25218 25226
mp 25191 25192 25227
intro 25228
mp 25138 2880 25229
* 0 25134
+ 25231 51
= 51 25232
spec 25142 0 2880
= 1 25232
= 25232 1
+ 0 51
spec 3 51 2880
= 25232 16129
= 25231 1
* 0 25194
spec 49 25194 2880
= 25231 48
refl 25231
law 25244
subst 25243 25134 25194 25217 25245
subst 25240 25241 0 25242 25246
refl 25232
law 25248
subst 25239 25231 0 25247 25249
subst 25236 25237 51 25238 25250
subst 25235 25232 51 25251 25249
mp 25233 25234 25252
intro 25253
mp 25144 25230 25254
intro 25255
mp 25147 2880 25256
mp 25182 2880 18279
mp 25147 25258 25256
intro 25259
mp 25185 25257 25260
intro 25261
mp 25188 25189 25262
intro 25263
mp 25132 25133 25264
intro 25265
gen 25266
mp 321 25091 25267
intro 25268
+ 14523 1
= 25270 16132
imp 25271 89
all 25272
imp 25273 89
= 11384 18
imp 25275 89
all 25276
imp 25277 89
imp 25278 1409
all 25279
spec 181 5 2880
spec 25280 1 25281
spec 179 51 25282
= 184 16132
imp 25284 89
all 25285
imp 25286 89
= 25270 183
imp 25288 89
all 25289
imp 25290 89
+ 14525 1
= 25292 412
imp 25293 89
all 25294
imp 25295 89
= 25292 5
imp 25297 89
all 25298
imp 25299 89
imp 8969 25300
imp 25296 25301
+ 14561 1
= 25303 17
imp 25304 89
all 25305
imp 25306 89
= 25303 5
imp 25308 89
all 25309
imp 25310 89
imp 123 25311
imp 25307 25312
all 25313
spec 140 16132 2880
spec 25314 6 25315
spec 25302 16129 25316
= 16132 6
imp 22658 25300
spec 125 16132 2880
spec 25319 6 25320
subst 24406 6 20381 22669 24408
subst 22658 20381 6 25322 22656
mp 25318 25321 25323
mp 25291 25317 25324
= 7 16132
imp 25326 89
all 25327
imp 25328 89
imp 201 8969
imp 9719 25330
spec 15333 208 15334
spec 25331 16129 25332
mp 188 25333 2880
= 208 16129
spec 16124 16129 16125
subst 16133 16129 328 16131 16147
subst 16123 328 16129 25337 16156
mp 25335 25336 25338
mp 25329 25334 25339
mp 25287 25325 25340
mp 25274 25283 25341
intro 25342
gen 25343
gen 25344
mp 248 25269 25345
intro 25346
imp 132 89
= 236 235
= 235 13690
imp 25350 9005
imp 5827 25351
= 13690 236
imp 25353 1656
imp 1409 25354
all 25355
spec 241 5 2880
spec 25356 17 25357
spec 25352 1 25358
imp 24531 477
spec 221 17 2880
spec 25360 5 25361
mp 25348 25362 2880
mp 488 25359 25363
* 127 6
= 1 25365
refl 235
law 25367
subst 25366 235 236 2880 25368
mp 25349 25364 25369
subst 1668 5 17 25370 4892
mp 37 2880 25371
intro 25372
= 13690 235
imp 25374 6226
imp 147 25375
* 142 208
= 25377 236
imp 25378 5150
imp 3314 25379
all 25380
spec 241 17 2880
spec 25381 5 25382
spec 25376 1 25383
mp 132 25384 2880
mp 237 25385 2880
mp 37 2880 25386
intro 25387
mp 25348 25373 25388
intro 25389
dne 25390
intro 25391
gen 25392
gen 25393
gen 25394
mp 245 25347 25395
intro 25396
= 23836 0
= 142 143
= 1 20395
refl 9331
law 25401
subst 25400 9331 127 9333 25402
subst 25399 0 1 4813 25403
subst 3117 128 17 2880 25404
intro 25405
= 24402 0
= 20854 0
imp 25408 206
spec 233 64 2880
spec 25409 1 25410
+ 7775 5
= 25412 1
= 1 24540
mulS 1 5
law 25415
refl 23836
law 25417
subst 25414 23836 24402 25416 25418
subst 25413 23836 0 2880 25419
mp 25407 25411 25420
mp 206 25406 25421
intro 25422
+ 25365 23836
+ 25365 0
= 25424 25425
+ 1 24540
= 25427 5765
= 24540 0
imp 25428 25429
+ 1 24545
= 25431 13
= 24545 5
imp 25432 25433
all 25434
spec 46 23836 2880
spec 25435 0 25436
spec 25430 25365 25437
* 142 183
+ 25439 24540
= 25440 1
* 128 6
* 5190 183
= 25443 1
* 17 6
* 127 183
= 25446 1
+ 25439 0
= 1 25448
add0 25365
law 25450
refl 25425
law 25452
subst 25449 25425 25365 25451 25453
= 1 25439
refl 25365
law 25456
subst 25455 25365 25445 2880 25457
subst 25447 25365 25425 25454 25458
* 1 183
= 25443 25460
refl 25442
law 25462
subst 25461 128 17 2880 25463
subst 25444 25445 25425 25459 25464
+ 7749 127
+ 64 25466
+ 1 25467
= 1 25443
* 10905 20381
+ 5 142
* 25471 14503
= 25472 1
+ 1 64
+ 25474 25466
+ 22899 1
+ 5 20854
= 25476 25477
spec 22 64 20172
spec 25478 25466 25479
* 1 20381
* 127 20381
+ 25481 25482
* 5 14503
* 142 14503
+ 25484 25485
= 25486 1
+ 25474 25482
+ 22899 25485
= 25489 25476
= 25485 1
+ 127 7749
spec 10500 7749 10501
+ 21017 163
+ 8361 161
= 25495 1
+ 127 163
+ 142 161
= 25498 143
refl 25497
law 25500
subst 25499 163 7749 13719 25501
= 25495 23184
spec 53 127 2880
refl 25494
law 25505
subst 25503 21017 127 25504 25506
subst 25496 25497 25492 25502 25507
* 142 328
+ 8361 1006
= 25509 25510
spec 22969 51 22970
spec 25511 5 25512
subst 25491 25494 25492 25508 25513
subst 25491 25492 25466 25493 25514
refl 25488
law 25516
subst 25490 25482 25466 25515 25517
+ 1 25485
= 25486 25519
= 25484 1
+ 52 64
+ 20222 7775
+ 1 7775
= 25523 25524
refl 25522
law 25526
subst 25525 52 1 4826 25527
spec 20288 5 20289
subst 25521 25522 25474 25528 25529
refl 25483
law 25531
subst 25520 25481 25474 25530 25532
subst 25487 25488 25475 25518 25533
* 25471 1
+ 59 1006
= 25535 25536
spec 79 127 20299
spec 25537 20381 25538
subst 25473 25483 25475 25534 25539
subst 25473 25475 25468 25480 25540
* 10905 6
* 25471 183
= 25543 25535
refl 25542
law 25545
subst 25544 6 20381 22669 25546
spec 10500 1 10501
subst 25461 128 10905 25548 25463
subst 25444 25542 25470 25547 25549
subst 25444 25470 25468 25541 25550
subst 25469 25442 25468 25551 25463
+ 25466 25474
+ 2039 142
+ 25554 22899
= 25555 1
+ 64 127
+ 1 25557
+ 7749 25558
+ 7775 142
+ 5 25560
+ 2039 25561
= 25562 1
+ 7749 25557
+ 1 25564
+ 2039 25560
+ 5 25566
= 25567 8
+ 2039 20854
+ 7775 22111
= 25569 25570
spec 23076 64 23077
spec 25571 127 25572
refl 25565
law 25574
subst 25568 25564 25467 25573 25575
spec 23076 1 23077
spec 22113 25557 25577
subst 25563 25565 25468 25576 25578
+ 127 25474
+ 7749 25580
+ 142 22899
+ 2039 25582
= 25583 22111
= 25582 1
+ 127 64
+ 1 25586
+ 142 7775
+ 5 25588
= 25589 8
spec 10500 64 10501
refl 25587
law 25592
subst 25590 25586 25557 25591 25593
spec 14556 64 20628
subst 25585 25587 25558 25594 25595
refl 25581
law 25597
subst 25584 25580 25558 25596 25598
+ 25554 1
+ 2039 143
= 25600 25601
+ 901 5
+ 25603 1
= 25604 23072
all 25605
spec 23 7749 2880
spec 25606 127 25607
spec 25602 25474 25608
subst 25556 25581 25559 25599 25609
subst 25556 25559 25468 25579 25610
+ 25466 23836
+ 25554 24540
= 25613 25600
= 24540 1
= 24540 59
subst 25616 6 20381 22669 25418
subst 25615 25481 25474 25530 25617
refl 25612
law 25619
subst 25614 23836 25474 25618 25620
= 25440 25427
= 25439 1
= 25439 1006
subst 25624 6 20381 22669 25457
subst 25623 25482 25466 25515 25625
refl 25424
law 25627
subst 25622 25365 25466 25626 25628
subst 25441 25612 25553 25621 25629
subst 25441 25553 25468 25611 25630
subst 25441 25468 25442 25552 25631
subst 25441 25442 25425 25465 25632
mp 25426 25438 25633
mp 25398 25423 25634
mp 6226 2880 25635
intro 25636
gen 25637
mp 131 2880 25638
intro 25639
dne 25640
intro 25641
intro 25642
gen 25643
gen 25644
gen 25645
mp 242 25397 25646
intro 25647
+ 5 208
= 25649 0
= 208 0
imp 25650 25651
imp 232 25652
all 25653
= 5765 0
imp 25655 1514
ind 232
mp 25656 25657 6090
= 9 0
nz 8
law 25660
s 18
= 25662 1
+ 17 6
= 1 25664
addS 5 1
law 25666
refl 25649
law 25668
subst 25665 25649 9 25667 25669
subst 25663 25649 0 2880 25670
mp 25659 25661 25671
intro 25672
dne 25673
intro 25674
intro 25675
gen 25676
mp 25654 25658 25677
gen 25678
mp 234 25648 25679
intro 25680
spec 15333 1 15334
spec 8971 5 25682
spec 17192 1 17193
mp 123 25684 2880
mp 202 25685 2880
mp 201 25683 25686
mp 219 25687 2880
mp 18261 18262 25688
intro 25689
dne 25690
intro 25691
intro 25692
gen 25693
gen 25694
mp 230 25681 25695
intro 25696
mp 207 24151 2880
spec 325 1 2880
+ 322 5
= 25700 1
= 1 148
refl 150
law 25703
subst 25702 150 17 2880 25704
subst 1705 17 150 25705 4841
= 25700 143
+ 51 10905
+ 127 208
+ 142 6
= 1 25710
= 25710 1
+ 142 20381
= 25713 1
+ 51 5190
= 25715 328
refl 14552
law 25717
subst 25716 128 10905 25548 25718
+ 142 328
+ 51 143
= 25720 25721
spec 20620 51 20621
spec 25722 1 25723
subst 25714 14552 25708 25719 25724
= 25710 143
refl 25709
law 25727
subst 25726 208 328 16156 25728
subst 25712 14551 25708 25725 25729
subst 25711 25709 25708 25730 25728
+ 14505 1
+ 14549 5
= 25733 1
+ 14549 1
= 25735 25721
spec 22126 127 22127
spec 25736 1 25737
subst 25734 14552 25708 25719 25738
= 25700 13
refl 769
law 25741
subst 25740 412 14505 21177 25742
subst 25701 25732 25708 25739 25743
subst 25701 25708 25709 25731 25744
subst 25707 208 5 11859 25745
subst 25701 150 17 25706 25746
mp 8962 25699 25747
intro 25748
mp 327 2880 25749
intro 25750
gen 25751
mp 211 25698 25752
intro 25753
dne 25754
mp 8965 2880 25755
intro 25756
= 127 128
subst 25758 0 1 4813 14305
subst 2651 25 5 2880 25759
mp 37 2880 25760
intro 25761
dne 25762
mp 8965 2880 25763
intro 25764
mp 207 25757 25765
intro 25766
dne 25767
mp 8965 2880 25768
intro 25769
gen 25770
mp 122 2880 25771
intro 25772
dne 25773
intro 25774
intro 25775
gen 25776
gen 25777
mp 226 25697 25778
intro 25779
imp 201 89
= 8 183
imp 25782 89
all 25783
imp 25784 89
imp 25781 25785
all 25786
imp 221 25787
all 25788
imp 112 89
imp 25790 1678
all 25791
ind 221
mp 112 2880 4968
intro 25794
dne 25795
intro 25796
gen 25797
mp 25792 25793 25798
spec 190 1 2880
spec 189 17 25800
spec 25360 1 2880
imp 739 9683
spec 190 17 2880
spec 25803 1 25804
mp 136 25805 2880
subst 9659 208 5 11859 25806
mp 8965 2880 25807
intro 25808
mp 401 25802 25809
mp 393 25801 25810
subst 24527 208 5 11859 25811
mp 8873 2880 25812
intro 25813
gen 25814
mp 211 25698 25815
intro 25816
dne 25817
mp 25785 2880 25818
intro 25819
spec 112 6 2880
subst 24461 0 1 4813 25821
mp 25785 2880 25822
intro 25823
mp 207 25820 25824
intro 25825
dne 25826
intro 25827
gen 25828
intro 25829
gen 25830
mp 25789 25799 25831
mp 222 25780 25832
intro 25833
imp 25651 89
= 6 208
imp 25836 89
all 25837
imp 25838 89
imp 25835 25839
imp 213 25840
all 25841
= 0 208
imp 25843 89
all 25844
imp 25845 89
imp 1527 25846
ind 213
dne 12704
intro 25849
mp 25847 25848 25850
= 208 208
spec 25837 1 2880
refl 208
law 25854
mp 25852 25853 25855
intro 25856
intro 25857
intro 25858
gen 25859
mp 25842 25851 25860
mp 214 25834 25861
intro 25862
mp 201 25683 2880
spec 125 1 2880
spec 124 5 25865
subst 1668 5 1 2880 4892
mp 1047 25866 25867
mp 219 25864 25868
mp 18261 18262 25869
intro 25870
intro 25871
gen 25872
gen 25873
mp 205 25863 25874
intro 25875
nz 1
law 25877
= 25649 10416
+ 1 6
= 25880 5765
= 6 0
imp 25881 25882
+ 1 183
= 25884 13
= 183 5
imp 25885 25886
all 25887
spec 46 208 2880
spec 25888 0 25889
spec 25883 5 25890
= 25664 1
= 1 14299
refl 10416
law 25894
subst 25893 10416 5 10418 25895
subst 22640 5 10416 25896 2880
+ 17 20381
= 25898 1
+ 17 328
= 25900 22649
spec 20464 51 20465
spec 25901 1 25902
subst 25899 21628 22637 22647 25903
= 25664 25
subst 25905 208 328 16156 25669
subst 25892 21627 22637 25904 25906
subst 25892 22637 7 22674 25907
subst 25892 7 10416 25897 25908
mp 25879 25891 25909
mp 25651 25878 25910
mp 89 2880 25911
intro 25912
gen 25913
mp 194 2880 25914
intro 25915
dne 25916
intro 25917
gen 25918
mp 197 25876 25919
intro 25920
spec 9717 1 2880
+ 412 5
= 25923 208
= 1 150
refl 25
law 25926
subst 25925 25 5 2880 25927
subst 1668 5 25 25928 4892
= 25923 1
+ 51 42
s 25
s 150
= 1 25933
= 25933 1
+ 42 51
+ 10870 51
= 25937 1
+ 1 14503
spec 21629 17 21631
+ 1 14523
+ 5 14525
= 25942 8
refl 25941
law 25944
subst 25943 14523 14503 14524 25945
+ 10870 1
= 25947 20462
spec 22 17 20172
spec 25948 51 25949
subst 25938 25941 25939 25946 25950
subst 25938 25939 25931 25940 25951
s 42
= 1 25937
+ 42 0
s 25955
+ 10870 0
s 25957
= 25958 208
add0 42
law 25960
refl 25956
law 25962
subst 25959 25955 42 25961 25963
addS 42 0
law 25965
subst 25938 25956 25953 25964 25966
refl 25936
law 25968
subst 25954 25936 25953 25967 25969
= 25933 208
refl 25932
law 25972
subst 25971 25 42 10908 25973
subst 25935 25953 25936 25970 25974
subst 25935 25936 25931 25952 25975
subst 25934 25932 25931 25976 25973
+ 14505 5
= 25978 1
+ 51 150
= 25980 328
refl 22649
law 25982
subst 25981 25 42 10908 25983
= 25732 14552
spec 22126 17 22127
spec 25985 1 25986
subst 25979 22649 25931 25984 25987
= 25923 13
refl 184
law 25990
subst 25989 183 14503 14540 25991
subst 25930 22648 25931 25988 25992
subst 25930 25931 25932 25977 25993
subst 25924 25 5 25929 25994
mp 185 25922 25995
intro 25996
mp 9719 2880 25997
intro 25998
gen 25999
mp 122 2880 26000
intro 26001
dne 26002
intro 26003
gen 26004
gen 26005
mp 191 25921 26006
intro 26007
spec 145 1 2880
+ 128 5
= 26010 18
= 11384 128
= 5190 127
imp 26012 26013
= 5193 8
= 5185 5
imp 26015 26016
all 26017
spec 40 128 2880
spec 26018 17 26019
spec 26014 5 26020
+ 5190 17
= 26022 1
+ 1 10870
+ 148 5
= 1 26025
= 26025 1
+ 5156 5
= 26028 1
+ 5 10905
spec 32 127 20480
+ 17 5190
= 26032 25
refl 20462
law 26034
subst 26033 128 10905 25548 26035
+ 5156 1
+ 17 143
= 26037 26038
spec 20130 127 20131
spec 26039 1 26040
subst 26029 20462 26030 26036 26041
subst 26029 26030 26024 26031 26042
= 26025 13
refl 174
law 26045
subst 26044 150 10870 11194 26046
subst 26027 25947 26024 26043 26047
subst 26026 174 26024 26048 26046
+ 10905 5
+ 25471 17
= 26051 1
+ 1 150
+ 5 148
= 26054 8
refl 26053
law 26056
subst 26055 150 10870 11194 26057
+ 25471 1
= 26059 14555
spec 22 127 20172
spec 26060 5 26061
subst 26052 26053 26024 26058 26062
= 26022 42
refl 26010
law 26065
subst 26064 128 10905 25548 26066
subst 26023 26050 26024 26063 26067
subst 26023 26024 174 26049 26068
subst 26023 174 18 2880 26069
mp 26011 26021 26070
mp 129 26009 26071
intro 26072
mp 147 2880 26073
intro 26074
gen 26075
mp 177 2880 26076
intro 26077
dne 26078
intro 26079
gen 26080
gen 26081
gen 26082
mp 182 26008 26083
intro 26084
= 6246 161
imp 26086 89
all 26087
imp 26088 89
= 24989 1235
imp 26090 89
all 26091
imp 26092 89
+ 7749 1006
+ 1235 26094
= 26095 161
spec 26091 26094 2880
+ 2039 64
+ 14368 26098
= 26099 1171
= 1 6962
refl 584
law 26102
subst 26101 584 142 2880 26103
subst 5183 142 584 26104 9844
* 6962 5
+ 2039 26106
+ 14368 26107
* 6962 1
= 26108 26109
= 1 5190
refl 128
law 26112
subst 26111 128 17 2880 26113
subst 1705 17 128 26114 4841
= 26108 1
+ 7749 901
+ 5100 26117
+ 64 26118
* 584 128
* 6962 5190
= 1 26121
= 26121 1
+ 5 285
* 26124 10905
+ 17 621
* 26126 25471
= 26127 1
+ 64 7749
+ 5100 901
+ 26129 26130
+ 7775 2039
+ 1070 8487
+ 26132 26133
= 26134 1
+ 7749 26130
+ 64 26136
+ 2039 26133
+ 7775 26138
= 26139 20854
+ 2039 20100
+ 1070 22111
= 26141 26142
spec 23076 5100 23077
spec 26143 901 26144
refl 26137
law 26146
subst 26140 26136 26118 26145 26147
+ 26132 1
= 26149 25570
spec 20964 7749 20965
spec 26150 26130 26151
subst 26135 26137 26119 26148 26152
* 5 10905
* 285 10905
+ 26154 26155
* 17 25471
* 621 25471
+ 26157 26158
= 26159 1
+ 26129 26155
+ 26132 26158
= 26162 26149
= 26158 1
+ 1363 1235
+ 6265 14368
= 26166 1
+ 5100 1235
+ 1070 14368
= 26169 20100
spec 20689 127 20690
refl 26168
law 26172
subst 26170 1235 901 26171 26173
+ 1 14368
= 26166 26175
refl 26165
law 26177
subst 26176 1363 5100 20691 26178
subst 26167 26168 26130 26174 26179
* 621 8
+ 6265 1600
= 26181 26182
spec 11666 1 11667
spec 26183 127 26184
subst 26164 26165 26130 26180 26185
refl 26161
law 26187
subst 26163 26155 26130 26186 26188
+ 1 26158
= 26159 26190
= 26157 1
+ 59 7749
+ 69 2039
= 26194 22921
refl 26193
law 26196
subst 26195 59 64 7788 26197
spec 20238 1 20239
spec 72 127 26199
subst 26192 26193 26129 26198 26200
refl 26156
law 26202
subst 26191 26154 26129 26201 26203
subst 26160 26161 26131 26189 26204
* 26126 1
+ 70 1600
= 26206 26207
* 150 1
+ 370 59
= 26209 26210
all 26211
spec 80 5 2880
spec 26212 285 26213
spec 26208 10905 26214
subst 26128 26156 26131 26205 26215
subst 26128 26131 26119 26153 26216
* 26124 128
* 26126 5190
= 26219 26206
refl 26218
law 26221
subst 26220 128 10905 25548 26222
* 1 5190
= 26121 26224
spec 10977 5 10978
refl 26120
law 26227
subst 26225 584 26124 26226 26228
subst 26123 26218 26125 26223 26229
subst 26123 26125 26119 26217 26230
subst 26122 26120 26119 26231 26228
+ 5100 7749
+ 64 26233
+ 901 26234
+ 1070 2039
+ 7775 26236
+ 8487 26237
= 26238 1
+ 901 26233
+ 64 26240
+ 8487 26236
+ 7775 26242
= 26243 20854
= 26242 1
+ 901 7749
+ 5100 26246
+ 8487 2039
+ 1070 26248
= 26249 20100
+ 8487 1
+ 1 8487
= 26251 26252
spec 15 901 2880
spec 26253 7749 26254
refl 26247
law 26256
subst 26250 26246 26117 26255 26257
+ 8487 20100
+ 1070 26251
= 26259 26260
+ 8585 8
+ 8585 1
+ 5 26263
= 26262 26264
all 26265
spec 34 901 2880
spec 26266 5100 26267
spec 26261 7749 26268
subst 26245 26247 26118 26258 26269
refl 26241
law 26271
subst 26244 26240 26118 26270 26272
+ 8487 20854
+ 7775 26251
= 26274 26275
spec 26266 64 26267
spec 26276 26233 26277
subst 26239 26241 26119 26273 26278
* 584 1
+ 7749 26280
+ 901 26281
+ 8487 26107
= 26283 26251
= 26107 1
+ 64 5100
+ 7749 26286
+ 7775 1070
+ 2039 26288
= 26289 1
+ 7749 5100
+ 64 26291
+ 2039 1070
+ 7775 26293
= 26294 20854
spec 22922 5100 22923
refl 26292
law 26297
subst 26295 26291 26233 26296 26298
spec 25571 5100 25572
subst 26290 26292 26234 26299 26300
= 26107 22111
= 26106 1
* 26124 1
* 26126 5
= 26305 1
+ 59 1363
+ 69 6265
= 26308 1
+ 64 1363
+ 7775 6265
= 26311 20854
refl 26310
law 26313
subst 26312 1363 5100 20691 26314
= 26308 11635
refl 26307
law 26317
subst 26316 59 64 7788 26318
subst 26309 26310 26286 26315 26319
spec 26208 1 26214
subst 26306 26307 26286 26320 26321
= 26106 64
refl 26280
law 26324
subst 26323 584 26124 26226 26325
subst 26303 26304 26286 26322 26326
refl 26281
law 26328
subst 26302 26280 26286 26327 26329
subst 26285 26287 26234 26301 26330
refl 26282
law 26332
subst 26284 26281 26234 26331 26333
+ 1 26107
= 26108 26335
+ 1235 26281
refl 26337
law 26338
subst 26336 1235 901 26171 26339
subst 26116 26282 26235 26334 26340
subst 26116 26235 26119 26279 26341
subst 26116 26119 26120 26232 26342
subst 26110 128 17 26115 26343
subst 26100 584 142 26105 26344
mp 26096 26097 26345
intro 26346
mp 26093 2880 26347
intro 26348
gen 26349
mp 131 2880 26350
intro 26351
dne 26352
mp 26089 2880 26353
intro 26354
gen 26355
mp 146 2880 26356
intro 26357
dne 26358
intro 26359
intro 26360
gen 26361
gen 26362
gen 26363
gen 26364
mp 173 26085 26365
intro 26366
+ 14496 1
= 26368 148
imp 26369 89
all 26370
imp 26371 89
+ 1238 1
= 26373 14496
imp 26374 89
all 26375
imp 26376 89
+ 14496 8
= 26378 148
spec 26375 8 2880
+ 1238 18
= 26381 10905
+ 6962 1
= 26381 26383
= 26381 1
+ 5 5151
+ 1 26386
+ 584 128
+ 6962 5190
= 1 26389
= 26389 1
+ 26124 10905
+ 26126 25471
= 26393 1
+ 1 5151
+ 5 26395
spec 32 5151 20480
+ 285 10905
+ 5 26398
+ 621 25471
+ 17 26400
= 26401 25
= 26400 1
+ 1 14496
+ 5 1238
= 26405 8
spec 10977 127 10978
refl 26404
law 26408
subst 26406 14496 5151 26407 26409
+ 628 8
+ 5 2143
= 26411 26412
all 26413
spec 34 285 2880
spec 26414 1 26415
spec 10861 127 26416
subst 26403 26404 26395 26410 26417
refl 26399
law 26419
subst 26402 26398 26395 26418 26420
+ 26126 1
+ 17 1549
= 26422 26423
spec 20130 285 20131
spec 26424 10905 26425
subst 26394 26399 26396 26421 26426
subst 26394 26396 26387 26397 26427
+ 26124 128
+ 26126 5190
= 26430 26422
refl 26429
law 26432
subst 26431 128 10905 25548 26433
+ 1 5190
= 26389 26435
refl 26388
law 26437
subst 26436 584 26124 26226 26438
subst 26391 26429 26392 26434 26439
subst 26391 26392 26387 26428 26440
subst 26390 26388 26387 26441 26438
+ 5151 13
+ 5168 11321
= 26444 1
+ 1 26124
+ 127 26446
+ 5 26126
+ 142 26448
= 26449 1
+ 127 26124
+ 1 26451
+ 142 26126
+ 5 26453
= 26454 8
+ 142 25
= 26456 26038
spec 20620 5 20621
spec 26457 285 26458
refl 26452
law 26460
subst 26455 26451 26386 26459 26461
spec 14556 26124 20628
subst 26450 26452 26387 26462 26463
+ 285 13
+ 127 26465
+ 621 11321
+ 142 26467
= 26468 143
= 26467 1
+ 1 584
+ 5 6962
= 26472 8
refl 26471
law 26474
subst 26473 584 26124 26226 26475
spec 10861 5 26416
subst 26470 26471 26446 26476 26477
refl 26466
law 26479
subst 26469 26465 26446 26478 26480
+ 142 1549
= 5174 26482
= 11395 20617
all 26484
spec 23 127 2880
spec 26485 285 26486
spec 26483 13 26487
subst 26445 26466 26447 26481 26488
subst 26445 26447 26387 26464 26489
+ 5151 8
+ 5168 18
= 26492 5174
refl 26491
law 26494
subst 26493 8 13 11347 26495
+ 1 18
= 26381 26497
refl 26378
law 26499
subst 26498 14496 5151 26407 26500
subst 26385 26491 26443 26496 26501
subst 26385 26443 26387 26490 26502
subst 26385 26387 26388 26442 26503
subst 26384 128 17 26115 26504
subst 26382 584 142 26105 26505
mp 26379 26380 26506
intro 26507
mp 26377 2880 26508
intro 26509
gen 26510
mp 131 2880 26511
intro 26512
dne 26513
mp 26372 2880 26514
intro 26515
gen 26516
mp 146 2880 26517
intro 26518
dne 26519
intro 26520
intro 26521
gen 26522
gen 26523
gen 26524
gen 26525
mp 160 26367 26526
intro 26527
= 14554 17
spec 9701 8 2880
+ 285 18
= 26531 1
= 26531 13
= 1 5185
subst 26534 5190 127 2880 17850
subst 4564 127 5190 26535 16459
+ 1 25471
+ 5185 5
= 1 26538
= 26538 1
+ 18026 5
= 26541 1
+ 5 9830
spec 32 142 20480
+ 17 584
= 26545 25
spec 10618 1 10619
refl 14555
law 26548
subst 26546 143 9830 26547 26549
+ 18026 1
+ 17 1424
= 26551 26552
spec 20130 142 20131
spec 26553 1 26554
subst 26542 14555 26543 26550 26555
subst 26542 26543 26537 26544 26556
= 26538 13
spec 10618 5 10619
refl 11384
law 26560
subst 26558 5190 25471 26559 26561
subst 26540 26059 26537 26557 26562
subst 26539 11384 26537 26563 26561
+ 142 13
+ 285 11321
= 26566 1
+ 5 5185
= 26568 8
refl 26435
law 26570
subst 26569 5190 25471 26559 26571
spec 10862 1 10863
spec 20619 5 26573
subst 26567 26435 26537 26572 26574
= 26531 1424
refl 14554
law 26577
subst 26576 8 13 11347 26578
subst 26532 26565 26537 26575 26579
subst 26532 26537 11384 26564 26580
subst 26533 5190 127 26536 26581
subst 26532 128 17 26115 26582
mp 26529 26530 26583
intro 26584
mp 9703 2880 26585
intro 26586
gen 26587
mp 131 2880 26588
intro 26589
dne 26590
mp 1409 2880 26591
intro 26592
gen 26593
mp 131 2880 26594
intro 26595
dne 26596
intro 26597
intro 26598
gen 26599
gen 26600
gen 26601
mp 141 26528 26602
intro 26603
= 10416 1
spec 121 0 2880
= 14299 1
subst 26607 5 1 2880 10418
mp 26605 26606 26608
intro 26609
intro 26610
gen 26611
gen 26612
mp 126 26604 26613
intro 26614
= 16129 208
spec 115 51 2880
= 1 6
subst 26618 208 328 16156 25855
subst 16134 328 208 26619 16131
mp 26616 26617 26620
intro 26621
gen 26622
mp 118 26615 26623
intro 26624
spec 110 1 2880
mp 3 26626 9517
intro 26627
gen 26628
mp 113 26625 26629
intro 26630
= 5765 1
spec 105 0 2880
mp 26632 26633 16139
intro 26634
gen 26635
mp 108 26631 26636
intro 26637
* 1 0
= 26639 0
spec 100 0 2880
mul0 1
law 26642
mp 26640 26641 26643
intro 26644
gen 26645
mp 103 26638 26646
intro 26647
spec 95 1 2880
mp 56 26649 16070
intro 26650
gen 26651
mp 98 26648 26652
intro 26653
spec 90 51 2880
mp 53 26655 4826
intro 26656
gen 26657
mp 93 26654 26658
intro 26659
* 69 208
* 17 236
= 26661 26662
imp 84 26663
all 26664
* 59 0
* 5 26639
= 26666 26667
ind 84
* 69 0
= 26670 1
= 4985 70
= 1 6092
refl 26639
law 26674
subst 26673 26639 0 26643 26675
refl 6092
law 26677
subst 26672 0 26639 26676 26678
= 1 4985
subst 26680 6092 0 6107 26678
subst 4784 6092 26667 26679 26681
mul0 59
law 26683
subst 26671 0 26667 26682 26684
mp 26668 26669 26685
* 462 6
= 26687 1
+ 82 69
* 462 5
+ 26690 462
= 26691 1
+ 83 69
+ 23317 462
= 26694 1
+ 59 5
* 17 26696
+ 69 17
* 127 26698
= 26699 370
= 1 25445
mulS 5 1
law 26702
refl 236
law 26704
subst 26701 236 26696 26703 26705
refl 26697
law 26707
subst 26700 26696 236 26706 26708
= 1 26699
* 127 1691
+ 23317 370
= 26711 26712
spec 21029 59 21030
spec 26713 5 26714
subst 26710 26697 26693 26715 26708
subst 26695 26697 26662 26709 26716
= 26691 22453
refl 26689
law 26719
subst 26718 82 83 2880 26720
subst 26692 26693 26662 26717 26721
mulS 69 1
law 26723
subst 26688 26689 26662 26722 26724
intro 26725
gen 26726
mp 26665 26686 26727
gen 26728
gen 26729
mp 87 26660 26730
intro 26731
* 1031 5
= 26733 1
* 1 18
* 5 1031
= 26736 1
+ 1459 64
+ 7749 7775
= 26739 1
+ 70 64
+ 163 7775
= 26742 2418
spec 66 1 2880
spec 65 5 26744
refl 26741
law 26746
subst 26743 64 59 26745 26747
= 26739 25524
spec 65 17 26744
refl 26738
law 26751
subst 26749 1459 70 26750 26752
subst 26740 26741 77 26748 26753
* 5 128
+ 7749 59
= 26755 26756
spec 73 17 20274
spec 26757 5 26758
subst 26737 26738 77 26754 26759
* 1031 1
* 1 1031
= 26761 26762
spec 66 18 2880
spec 26763 1 26764
subst 26734 26735 77 26760 26765
gen 26766
gen 26767
gen 26768
mp 81 26732 26769
intro 26770
* 17 25649
+ 69 235
= 26772 26773
imp 72 26774
all 26775
* 5 5765
+ 59 6092
= 26777 26778
ind 72
* 17 10416
= 26781 1
= 69 1
+ 59 0
+ 69 0
= 26785 1691
refl 26784
law 26787
subst 26786 0 6092 26681 26788
= 1 26785
add0 59
law 26791
subst 26790 26784 59 26792 26788
subst 26783 26784 26778 26789 26793
= 26781 70
refl 26777
law 26796
subst 26795 5765 1 16139 26797
subst 26782 59 26778 26794 26798
mp 26779 26780 26799
* 127 25664
= 26801 1
* 17 9
* 127 25662
= 26804 1
+ 68 17
* 127 18
+ 26807 127
= 26808 1
+ 71 17
+ 462 163
+ 26811 127
= 26812 1
+ 70 17
+ 69 26814
+ 163 127
+ 462 26816
= 26817 1885
mulS 17 1
law 26819
subst 25366 235 26814 26820 25368
refl 26815
law 26822
subst 26818 26814 235 26821 26823
+ 26811 1
+ 462 2418
= 26825 26826
+ 6228 1
+ 1916 8
= 26828 26829
all 26830
spec 23 69 2880
spec 26831 70 26832
spec 26827 17 26833
subst 26813 26815 26773 26824 26834
= 26808 10905
refl 26806
law 26837
subst 26836 68 71 2880 26838
subst 26809 26810 26773 26835 26839
mulS 17 8
law 26841
subst 26805 26806 26773 26840 26842
= 26801 370
refl 26772
law 26845
subst 26844 25649 9 25667 26846
subst 26802 26803 26773 26843 26847
intro 26848
gen 26849
mp 26776 26800 26850
gen 26851
gen 26852
mp 75 26771 26853
intro 26854
= 236 24169
imp 65 26856
all 26857
= 26639 48
ind 65
= 6092 1
subst 6418 48 0 6416 6420
subst 26861 0 48 26862 26643
mp 26859 26860 26863
= 25445 1
= 26698 1
+ 64 5
* 6 17
= 1 26868
spec 62 1 2880
spec 61 5 26870
refl 24169
law 26872
subst 26869 24169 26867 26871 26873
= 26698 42
refl 26696
law 26876
subst 26875 59 64 2880 26877
subst 26866 26867 24169 26874 26878
subst 26865 26696 24169 26879 26703
intro 26880
gen 26881
mp 26858 26864 26882
gen 26883
mp 67 26855 26884
intro 26885
* 6 208
+ 236 208
= 26887 26888
imp 61 26889
all 26890
+ 26639 0
= 24287 26892
ind 61
= 24291 1
= 1 6093
add0 26639
law 26897
refl 26892
law 26899
subst 26896 26892 26639 26898 26900
subst 4784 26639 26892 26901 26676
subst 26895 0 26892 26902 24295
mp 26893 26894 26903
* 183 6
= 26905 1
+ 9732 183
= 26907 1
+ 60 6
+ 69 5
+ 26910 183
= 26911 1
+ 60 5
s 26913
+ 26910 17
s 26915
= 26916 1
+ 26696 1
s 26918
+ 26698 5
s 26920
= 26921 1
+ 26696 208
+ 26698 6
= 26924 25880
refl 26923
law 26926
subst 26925 26696 236 26706 26927
= 1 26924
addS 26696 1
law 26930
subst 26929 26923 26919 26931 26927
subst 26922 26923 26888 26928 26932
= 26916 208
+ 26910 1
+ 1691 5
= 26935 26936
+ 554 1
+ 1885 5
= 26938 26939
all 26940
spec 29 59 2880
spec 26941 1 26942
spec 26937 5 26943
refl 26914
law 26945
subst 26934 26913 26918 26944 26946
subst 26917 26919 26888 26933 26947
addS 60 5
law 26949
subst 26912 26914 26888 26948 26950
= 26907 25884
subst 26952 58 60 2880 24415
subst 26908 26909 26888 26951 26953
mulS 6 1
law 26955
subst 26906 24413 26888 26954 26956
intro 26957
gen 26958
mp 26891 26904 26959
gen 26960
mp 63 26886 26961
intro 26962
* 51 208
= 26964 208
imp 56 26965
all 26966
* 51 0
= 26968 0
ind 56
mul0 51
law 26971
mp 26969 26970 26972
* 51 6
= 26974 1
+ 55 51
+ 251 51
= 26977 1
+ 55 0
s 26979
+ 251 0
s 26981
= 26982 1
subst 16149 55 1 2880 16151
= 26982 208
add0 55
law 26986
refl 26980
law 26988
subst 26985 26979 55 26987 26989
subst 26983 16119 208 26984 26990
addS 55 0
law 26992
subst 26978 26980 208 26991 26993
mulS 51 1
law 26995
subst 26975 26976 208 26994 26996
intro 26997
gen 26998
mp 26967 26973 26999
mp 57 26963 27000
intro 27001
= 20222 1
+ 26639 1
+ 6092 5
= 27005 1
= 27005 13
refl 27004
law 27008
subst 27007 26639 0 26643 27009
subst 27006 2 1 9517 27010
mulS 1 0
law 27012
subst 27003 27004 1 27011 27013
gen 27014
mp 54 27002 27015
intro 27016
* 0 208
= 27018 0
imp 49 27019
all 27020
* 0 0
= 27022 0
ind 49
mul0 0
law 27025
mp 27023 27024 27026
* 0 6
= 27028 1
+ 48 0
+ 6417 0
= 27031 1
add0 48
law 27033
subst 27032 48 0 2880 27034
mulS 0 1
law 27036
subst 27029 27030 0 27035 27037
intro 27038
gen 27039
mp 27021 27027 27040
mp 50 27017 27041
intro 27042
= 128 25
imp 27044 6226
= 143 8
imp 27046 5150
all 27047
spec 40 17 2880
spec 27048 5 27049
spec 27045 1 27050
= 150 1
= 10870 1
spec 14 5 16130
subst 27053 13 8 27054 2880
subst 27052 42 8 27055 10908
mp 36 27051 27056
intro 27057
gen 27058
gen 27059
gen 27060
mp 47 27043 27061
intro 27062
+ 17 208
= 27064 25649
imp 27065 37
imp 38 27066
all 27067
= 10416 5765
imp 27069 119
ind 38
subst 26607 5765 1 16139 2880
subst 1931 10416 1 27072 25896
intro 27073
mp 27070 27071 27074
= 25932 9
inj 25 8
law 27077
+ 127 6
= 27079 1
subst 27080 25649 9 25667 2880
= 1 27079
addS 17 1
law 27083
refl 27064
law 27085
subst 27082 27064 25932 27084 27086
subst 25935 27064 9 27081 27087
mp 27076 27078 27088
mp 36 2880 27089
intro 27090
intro 27091
gen 27092
mp 27068 27075 27093
gen 27094
gen 27095
mp 41 27063 27096
intro 27097
+ 127 18
= 27099 1
+ 1031 5
= 27101 1
+ 11321 1
+ 11444 1
= 27104 20881
spec 20130 17 20131
spec 27105 1 27106
= 27101 13
spec 10906 5 10907
refl 19
law 27110
subst 27108 18 11321 27109 27111
subst 27102 27103 31 27107 27112
= 1 27101
= 1038 20880
spec 14573 5 14574
spec 27115 1 27116
subst 27114 19 20 27117 27111
subst 27100 19 31 27113 27118
gen 27119
gen 27120
gen 27121
mp 35 27098 27122
intro 27123
+ 17 13
+ 150 17
= 1 27126
spec 14573 1 14574
spec 20129 5 27128
refl 26
law 27130
subst 27127 26 27125 27129 27131
= 27099 128
refl 20
law 27134
subst 27133 8 13 11347 27135
subst 27100 27125 26 27132 27136
subst 27102 20 26 27137 27117
gen 27138
gen 27139
gen 27140
mp 30 27124 27141
intro 27142
+ 18 208
+ 17 25649
= 27144 27145
imp 21 27146
all 27147
+ 8 0
+ 5 5765
= 27149 27150
ind 21
+ 18 0
= 27153 1
= 18 25
= 1 10416
refl 5765
law 27157
subst 27156 5765 1 16139 27158
refl 8
law 27160
subst 27155 1 5765 27159 27161
add0 8
law 27163
subst 27154 8 27150 27162 27164
mp 27151 27152 27165
+ 1031 6
= 27167 1
s 19
s 27101
= 27170 1
s 20
s 27099
= 27173 1
+ 17 9
+ 127 25662
= 27176 128
refl 27175
law 27178
subst 27177 9 25649 25670 27179
= 1 27176
addS 17 8
law 27182
subst 27181 27175 27172 27183 27179
subst 27174 27175 27145 27180 27184
= 27170 208
refl 27169
law 27187
subst 27186 19 20 2880 27188
subst 27171 27172 27145 27185 27189
addS 18 1
law 27191
subst 27168 27169 27145 27190 27192
intro 27193
gen 27194
mp 27148 27166 27195
gen 27196
gen 27197
mp 24 27143 27198
intro 27199
= 25649 22632
imp 14 27201
all 27202
= 5765 2
ind 14
= 1 11385
refl 2
law 27207
subst 27206 2 1 9517 27208
subst 26605 1 2 27209 16139
mp 27204 27205 27210
s 13
= 1 22635
spec 11 1 2880
spec 10 5 27214
subst 27213 22632 27212 27215 22680
= 25662 208
refl 9
law 27218
subst 27217 8 13 2880 27219
subst 25663 27212 22632 27216 27220
subst 25892 9 22632 27221 25667
intro 27222
gen 27223
mp 27203 27211 27224
gen 27225
mp 16 27200 27226
intro 27227
+ 6 208
s 25649
= 27229 27230
imp 10 27231
all 27232
+ 208 0
= 27234 16135
ind 10
+ 6 0
= 27237 1
subst 25836 1 5765 27159 25855
add0 208
law 27240
subst 27238 208 16135 27239 27241
mp 27235 27236 27242
+ 183 6
= 27244 1
s 7
s 22638
= 27247 1
s 9
s 25662
= 27250 208
refl 27249
law 27252
subst 27251 9 25649 25670 27253
= 27247 208
refl 27246
law 27256
subst 27255 7 9 2880 27257
subst 27248 27249 27230 27254 27258
addS 6 1
law 27260
subst 27245 27246 27230 27259 27261
intro 27262
gen 27263
mp 27233 27243 27264
gen 27265
mp 12 27228 27266
intro 27267
+ 0 208
= 27269 208
imp 3 27270
all 27271
= 6102 0
ind 3
mp 27273 27274 6104
+ 0 6
= 27276 1
s 2
s 11385
= 27279 208
refl 27278
law 27281
subst 27280 2 1 2880 27282
addS 0 1
law 27284
subst 27277 27278 208 27283 27285
intro 27286
gen 27287
mp 27272 27275 27288
mp 4 27268 27289"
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
noncomputable def part16 := take Peanis.Theory.pa part15.rest 7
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
    (link Peanis.Theory.pa target part15.rest 7 result16 bodyOk)))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0)))) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False))) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n3) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n3 = 0) → (n4 = 0)) → ((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n3) → False)) → False) → ((∀ n8 : Nat, (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n3) → False)) → False) → ((((n3 * n4) + n8) = n2) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n8 : Nat, ((((((∀ n9 : Nat, (((n0 + n9) = (Nat.succ 0)) → False)) → False) → (n5 = 0)) → (((((n4 = 0) → (n5 = 0)) → (((((∀ n9 : Nat, (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n5) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 * n0)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n5) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n5) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n9 * n8) = n4) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = n0) → False)) → False) → (((n4 = 0) → False) → (((∀ n9 : Nat, (((n0 * n9) = n8) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, ((((((∀ n9 : Nat, (((n0 + n9) = (Nat.succ 0)) → False)) → False) → (n6 = 0)) → (((((n2 = 0) → (n6 = 0)) → (((((∀ n9 : Nat, (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n6) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 * n0)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n9 * n8) = n2) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = n0) → False)) → False) → (((n2 = 0) → False) → (((∀ n9 : Nat, (((n0 * n9) = n8) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n8 : Nat, (((n1 + n8) = n6) → False)) → False) → ((n1 + n7) = n6)) → ((((∀ n8 : Nat, (((n6 + n8) = n1) → False)) → False) → (n7 = 0)) → False)) → False) → (n5 = n7)))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0))))) → ((∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → (∃ n4 : Nat, ((n3 * n4) = n2)))) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n3) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n3)))))))) → ((((n3 = 0) → (n4 = 0)) ∧ ((∃ n8 : Nat, (((Nat.succ 0) + n8) = n3)) → (∃ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = n3)) ∧ (((n3 * n4) + n8) = n2))))) → ((∃ n8 : Nat, (((∃ n9 : Nat, ((n0 + n9) = (Nat.succ 0))) → (n5 = 0)) ∧ (((n4 = 0) → (n5 = 0)) ∧ ((∃ n9 : Nat, ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n5)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 * n0)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n0))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n5) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n5) * n11))) + n9)))))))) ∧ ((n9 * n8) = n4))) ∧ ((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = n0)) → (((n4 = 0) → False) → ((∃ n9 : Nat, ((n0 * n9) = n8)) → False))))))) → ((∃ n8 : Nat, (((∃ n9 : Nat, ((n0 + n9) = (Nat.succ 0))) → (n6 = 0)) ∧ (((n2 = 0) → (n6 = 0)) ∧ ((∃ n9 : Nat, ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n6)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 * n0)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n0))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)))))))) ∧ ((n9 * n8) = n2))) ∧ ((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = n0)) → (((n2 = 0) → False) → ((∃ n9 : Nat, ((n0 * n9) = n8)) → False))))))) → ((((∃ n8 : Nat, ((n1 + n8) = n6)) → ((n1 + n7) = n6)) ∧ ((∃ n8 : Nat, ((n6 + n8) = n1)) → (n7 = 0))) → (n5 = n7)))))))))))))))) :=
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
