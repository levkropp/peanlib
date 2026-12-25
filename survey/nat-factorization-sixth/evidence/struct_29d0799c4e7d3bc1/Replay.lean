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
v n4
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n5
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
v n3
= 4 27
imp 28 7
all 29
imp 30 7
= 12 5
imp 32 7
all 33
imp 34 7
= 3 27
imp 19 36
imp 35 37
all 38
imp 39 7
imp 31 40
imp 41 7
v n2
= 43 27
imp 44 7
* 1 11
s 46
= 4 47
imp 48 7
all 49
imp 50 7
* 3 47
+ 52 1
= 43 53
imp 54 7
all 55
imp 56 7
imp 57 7
imp 51 58
imp 59 7
s 43
+ 61 3
v n9
= 62 63
imp 64 7
all 65
imp 66 7
s 11
+ 68 3
* 61 27
s 70
= 69 71
imp 72 7
all 73
imp 74 7
* 3 71
+ 76 11
= 5 77
imp 78 7
all 79
imp 80 7
imp 81 7
imp 75 82
imp 83 7
v n11
* 11 85
s 86
+ 87 3
s 61
* 89 27
s 90
= 88 91
imp 92 7
all 93
imp 94 7
* 3 91
+ 96 86
= 5 97
imp 98 7
all 99
imp 100 7
imp 101 7
imp 95 102
imp 103 7
imp 84 104
imp 67 105
all 106
all 107
s 13
+ 109 3
v n7
s 111
* 112 11
s 113
= 110 114
imp 115 7
all 116
imp 117 7
* 3 114
+ 119 13
= 43 120
imp 121 7
all 122
imp 123 7
imp 124 7
imp 118 125
imp 126 7
imp 127 7
imp 108 128
imp 129 7
imp 130 7
imp 60 131
imp 132 7
imp 133 7
all 134
imp 135 7
imp 136 7
all 137
imp 138 7
v n8
= 62 140
imp 141 7
all 142
imp 143 7
v n10
* 11 145
s 146
+ 147 3
= 148 91
imp 149 7
all 150
imp 151 7
+ 96 146
= 5 153
imp 154 7
all 155
imp 156 7
imp 157 7
imp 152 158
imp 159 7
imp 84 160
imp 144 161
all 162
all 163
s 5
+ 165 3
v n6
s 167
* 168 11
s 169
= 166 170
imp 171 7
all 172
imp 173 7
* 3 170
+ 175 5
= 43 176
imp 177 7
all 178
imp 179 7
imp 180 7
imp 174 181
imp 182 7
imp 183 7
imp 164 184
imp 185 7
imp 186 7
imp 60 187
imp 188 7
imp 189 7
all 190
imp 191 7
imp 192 7
all 193
imp 194 7
+ 111 3
= 196 1
imp 197 7
all 198
imp 199 7
= 11 0
imp 200 201
* 27 43
= 203 0
imp 204 201
= 62 111
imp 206 7
all 207
imp 208 7
v n12
* 11 210
s 211
+ 212 3
= 213 91
imp 214 7
all 215
imp 216 7
+ 96 211
= 5 218
imp 219 7
all 220
imp 221 7
imp 222 7
imp 217 223
imp 224 7
imp 84 225
imp 209 226
all 227
all 228
s 27
+ 230 3
* 109 11
s 232
= 231 233
imp 234 7
all 235
imp 236 7
* 3 233
+ 238 27
= 43 239
imp 240 7
all 241
imp 242 7
imp 243 7
imp 237 244
imp 245 7
imp 246 7
imp 229 247
imp 248 7
imp 249 7
imp 60 250
imp 251 7
imp 252 7
all 253
imp 254 7
imp 255 7
all 256
imp 257 7
* 3 11
* 5 27
= 259 260
imp 261 7
imp 258 262
imp 263 7
imp 264 7
all 265
imp 266 7
= 4 111
imp 268 7
all 269
imp 270 7
imp 204 7
* 111 3
= 273 11
imp 274 7
all 275
imp 276 7
imp 277 7
imp 272 278
imp 271 279
imp 280 7
imp 267 281
imp 282 7
imp 283 7
imp 205 284
imp 285 7
imp 286 7
imp 202 287
imp 288 7
imp 289 7
all 290
imp 291 7
imp 292 36
imp 195 293
imp 139 294
all 295
all 296
all 297
imp 45 298
imp 42 299
imp 26 300
all 301
all 302
all 303
all 304"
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
imp 892 89
all 1031
imp 1032 89
all 1033
all 1034
= 70 5
imp 1036 89
all 1037
imp 1038 89
= 370 5
imp 1040 89
all 1041
imp 1042 89
imp 1039 1043
imp 374 1044
all 1045
all 1046
all 1047
* 5 621
s 1049
+ 1050 1
= 1051 291
imp 1052 89
all 1053
imp 1054 89
+ 296 1049
= 142 1056
imp 1057 89
all 1058
imp 1059 89
imp 1060 89
imp 1055 1061
imp 1062 89
imp 284 1063
imp 269 1064
all 1065
all 1066
= 769 252
imp 1068 89
all 1069
imp 1070 89
+ 257 127
= 17 1072
imp 1073 89
all 1074
imp 1075 89
imp 1076 89
imp 1071 1077
imp 1078 89
imp 1079 89
imp 1067 1080
imp 1081 89
imp 1082 89
imp 265 1083
imp 1084 89
imp 1085 89
all 1086
imp 1087 89
imp 1088 89
all 1089
imp 1090 89
= 1 51
imp 1091 1092
all 1093
all 1094
= 769 906
imp 1096 89
all 1097
imp 1098 89
+ 911 127
= 17 1100
imp 1101 89
all 1102
imp 1103 89
imp 1104 89
imp 1099 1105
imp 1106 89
imp 1107 89
imp 900 1108
imp 1109 89
imp 1110 89
imp 265 1111
imp 1112 89
imp 1113 89
all 1114
imp 1115 89
imp 1116 89
all 1117
imp 1118 89
* 5 794
s 1120
+ 1121 1
= 1122 291
imp 1123 89
all 1124
imp 1125 89
+ 296 1120
= 142 1127
imp 1128 89
all 1129
imp 1130 89
imp 1131 89
imp 1126 1132
imp 1133 89
imp 284 1134
imp 947 1135
all 1136
all 1137
imp 1138 982
imp 1139 89
imp 1140 89
imp 265 1141
imp 1142 89
imp 1143 89
all 1144
imp 1145 89
imp 1146 89
all 1147
imp 1148 89
* 1 127
= 5 1150
imp 1151 89
imp 1149 1152
imp 1153 89
imp 1154 89
all 1155
imp 1156 89
imp 1119 1157
all 1158
all 1159
all 1160
= 323 968
imp 1162 89
all 1163
imp 1164 89
+ 973 142
= 17 1166
imp 1167 89
all 1168
imp 1169 89
imp 1170 89
imp 1165 1171
imp 1172 89
imp 1173 89
imp 1138 1174
imp 1175 89
imp 1176 89
imp 265 1177
imp 1178 89
imp 1179 89
all 1180
imp 1181 89
imp 1182 89
all 1183
imp 1184 89
imp 1149 119
imp 1185 1186
all 1187
all 1188
all 1189
all 1190
imp 787 963
all 1192
all 1193
imp 1194 881
imp 1195 89
imp 1196 89
imp 265 1197
imp 1198 89
imp 1199 89
all 1200
imp 1201 89
imp 1202 89
all 1203
imp 1204 89
+ 794 621
= 184 1206
imp 1207 89
all 1208
imp 1209 89
imp 1210 963
all 1211
all 1212
* 285 127
s 1214
+ 1215 1
+ 621 142
s 1217
* 1218 5
s 1219
= 1216 1220
imp 1221 89
all 1222
imp 1223 89
* 1 1220
+ 1225 1214
= 17 1226
imp 1227 89
all 1228
imp 1229 89
imp 1230 89
imp 1224 1231
imp 1232 89
imp 1233 89
imp 1213 1234
imp 1235 89
imp 1236 89
imp 265 1237
imp 1238 89
imp 1239 89
all 1240
imp 1241 89
imp 1242 89
all 1243
imp 1244 89
imp 1205 1245
all 1246
all 1247
imp 892 1248
all 1249
all 1250
all 1251
= 184 794
imp 1253 89
all 1254
imp 1255 89
imp 1256 963
all 1257
all 1258
* 893 5
s 1260
= 323 1261
imp 1262 89
all 1263
imp 1264 89
* 1 1261
+ 1266 142
= 17 1267
imp 1268 89
all 1269
imp 1270 89
imp 1271 89
imp 1265 1272
imp 1273 89
imp 1274 89
imp 1259 1275
imp 1276 89
imp 1277 89
imp 265 1278
imp 1279 89
imp 1280 89
all 1281
imp 1282 89
imp 1283 89
all 1284
imp 1285 89
imp 993 1039
imp 1286 1287
imp 147 1288
all 1289
all 1290
all 1291
all 1292
all 1293
* 462 1
= 1295 163
imp 1296 89
all 1297
imp 1298 89
imp 1299 1039
imp 1005 1300
all 1301
all 1302
all 1303
= 250 285
imp 1305 89
all 1306
imp 1307 89
v n10
* 5 1309
s 1310
+ 1311 1
= 1312 291
imp 1313 89
all 1314
imp 1315 89
+ 296 1310
= 142 1317
imp 1318 89
all 1319
imp 1320 89
imp 1321 89
imp 1316 1322
imp 1323 89
imp 284 1324
imp 947 1325
all 1326
all 1327
imp 1328 982
imp 1329 89
imp 1330 89
imp 265 1331
imp 1332 89
imp 1333 89
all 1334
imp 1335 89
imp 1336 89
all 1337
imp 1338 89
imp 1339 994
all 1340
* 285 1
= 1342 5
imp 1343 89
all 1344
imp 1345 89
imp 1346 89
= 184 827
imp 1348 89
all 1349
imp 1350 89
imp 1351 1325
all 1352
all 1353
s 628
* 1355 5
s 1356
= 769 1357
imp 1358 89
all 1359
imp 1360 89
* 1 1357
+ 1362 127
= 17 1363
imp 1364 89
all 1365
imp 1366 89
imp 1367 89
imp 1361 1368
imp 1369 89
imp 1370 89
imp 1354 1371
imp 1372 89
imp 1373 89
imp 265 1374
imp 1375 89
imp 1376 89
all 1377
imp 1378 89
imp 1379 89
all 1380
imp 1381 89
imp 1382 606
all 1383
= 143 17
imp 1385 89
all 1386
imp 1387 89
imp 1384 1388
imp 1388 1384
imp 1390 89
imp 1389 1391
imp 1392 89
imp 1347 1393
imp 1341 1394
imp 1005 1395
imp 1308 1396
all 1397
all 1398
all 1399
all 1400
all 1401
+ 285 1
= 1403 51
imp 1404 89
all 1405
imp 1406 89
imp 1407 942
= 127 0
imp 1409 942
imp 1256 1325
all 1411
all 1412
= 769 1261
imp 1414 89
all 1415
imp 1416 89
+ 1266 127
= 17 1418
imp 1419 89
all 1420
imp 1421 89
imp 1422 89
imp 1417 1423
imp 1424 89
imp 1425 89
imp 1413 1426
imp 1427 89
imp 1428 89
imp 265 1429
imp 1430 89
imp 1431 89
all 1432
imp 1433 89
imp 1434 89
all 1435
imp 1436 89
* 1 17
= 1438 142
imp 1439 89
imp 1437 1440
imp 1441 89
imp 1442 89
all 1443
imp 1444 89
imp 1409 89
= 1342 17
imp 1447 89
all 1448
imp 1449 89
imp 1450 89
imp 1446 1451
imp 1308 1452
imp 1453 89
imp 1445 1454
imp 1455 89
imp 1456 89
imp 1410 1457
imp 1458 89
imp 1459 89
imp 1408 1460
imp 1461 89
imp 993 994
imp 1462 1463
all 1464
all 1465
all 1466
all 1467
all 1468
all 1463
imp 1022 1470
all 1471
all 1472
all 1473
all 1474
imp 1022 1013
all 1476
all 1477
all 1478
all 1479
imp 993 606
all 1481
imp 1022 1482
all 1483
all 1484
all 1485
all 1486
= 128 51
imp 1488 89
all 1489
imp 1490 89
imp 1491 940
= 0 0
imp 1493 940
= 64 0
imp 1495 89
imp 1149 1496
imp 1497 89
imp 1498 89
all 1499
imp 1500 89
= 250 127
imp 1502 89
all 1503
imp 1504 89
imp 1493 89
imp 1043 89
imp 1506 1507
imp 1505 1508
imp 1509 89
imp 1501 1510
imp 1511 89
imp 1512 89
imp 1494 1513
imp 1514 89
imp 1515 89
imp 1492 1516
imp 1517 89
imp 1518 940
all 1519
all 1520
all 1521
imp 1022 941
all 1523
all 1524
all 1525
all 1526
+ 621 1
= 1528 51
imp 1529 89
all 1530
imp 1531 89
imp 1532 1409
= 142 0
imp 1534 1409
v n11
* 5 1536
s 1537
+ 1538 1
= 1539 291
imp 1540 89
all 1541
imp 1542 89
+ 296 1537
= 142 1544
imp 1545 89
all 1546
imp 1547 89
imp 1548 89
imp 1543 1549
imp 1550 89
imp 284 1551
imp 1351 1552
all 1553
all 1554
imp 1555 1371
imp 1556 89
imp 1557 89
imp 265 1558
imp 1559 89
imp 1560 89
all 1561
imp 1562 89
imp 1563 89
all 1564
imp 1565 89
= 1150 285
imp 1567 89
imp 1566 1568
imp 1569 89
imp 1570 89
all 1571
imp 1572 89
= 250 621
imp 1574 89
all 1575
imp 1576 89
imp 1534 89
* 621 1
= 1579 127
imp 1580 89
all 1581
imp 1582 89
imp 1583 89
imp 1578 1584
imp 1577 1585
imp 1586 89
imp 1573 1587
imp 1588 89
imp 1589 89
imp 1535 1590
imp 1591 89
imp 1592 89
imp 1533 1593
imp 1594 89
imp 1532 940
imp 1534 940
imp 947 1552
all 1598
all 1599
imp 1600 982
imp 1601 89
imp 1602 89
imp 265 1603
imp 1604 89
imp 1605 89
all 1606
imp 1607 89
imp 1608 89
all 1609
imp 1610 89
= 64 285
imp 1612 89
imp 1611 1613
imp 1614 89
imp 1615 89
all 1616
imp 1617 89
= 1579 5
imp 1619 89
all 1620
imp 1621 89
imp 1622 89
imp 1578 1623
imp 1577 1624
imp 1625 89
imp 1618 1626
imp 1627 89
imp 1628 89
imp 1597 1629
imp 1630 89
imp 1631 89
imp 1596 1632
imp 1633 89
= 127 5
imp 1634 1635
imp 1595 1636
all 1637
all 1638
all 1639
all 1640
all 1641
all 1642
imp 1634 89
all 1644
imp 1645 89
= 1 17
imp 1646 1647
all 1648
imp 1022 1649
all 1650
all 1651
all 1652
all 1653
imp 231 89
all 1655
imp 1656 89
imp 1657 206
all 1658
imp 397 397
imp 102 1660
all 1661
imp 1662 89
imp 92 1663
imp 1664 89
imp 1665 89
imp 102 1666
imp 1667 89
all 1668
+ 69 1
= 1670 127
imp 1671 89
imp 532 1672
imp 1673 89
imp 1674 89
all 1675
imp 1676 89
imp 1677 89
all 1678
imp 1679 89
imp 361 1680
all 1681
all 1682
= 1 127
imp 942 1684
+ 370 5
= 1686 142
imp 1687 89
all 1688
imp 1689 89
imp 1690 89
imp 532 1691
imp 1692 89
imp 602 1693
imp 1694 89
imp 1685 1695
imp 1696 89
imp 1674 1697
all 1698
all 1699
all 1700
all 1701
imp 940 1647
+ 70 5
= 1704 127
imp 1705 89
all 1706
imp 1707 89
imp 1708 89
imp 349 1709
imp 1710 89
imp 332 1711
imp 1712 89
imp 1703 1713
imp 1714 89
imp 1715 89
all 1716
imp 1717 89
all 1718
all 1719
imp 525 397
imp 606 1721
all 1722
imp 1723 89
imp 397 1724
imp 1725 89
imp 1726 89
imp 525 1727
imp 1728 89
imp 606 397
imp 525 1730
all 1731
imp 1732 89
imp 525 1733
imp 1734 89
imp 1735 89
imp 397 1736
imp 1737 89
imp 1729 1738
all 1739
all 1740
all 1741
= 370 18
imp 1743 89
all 1744
imp 1745 89
imp 1746 1043
imp 374 1747
all 1748
all 1749
all 1750
imp 1746 374
imp 1043 1752
all 1753
all 1754
all 1755
+ 17 163
+ 0 370
= 1757 1758
imp 1759 89
all 1760
imp 1761 89
imp 1762 89
all 1763
imp 1764 89
imp 1765 1039
all 1766
all 1767
* 285 5
+ 142 1769
+ 127 1342
= 1770 1771
imp 1772 89
all 1773
imp 1774 89
imp 1775 89
all 1776
imp 1777 89
+ 127 1769
+ 17 1342
= 1779 1780
imp 1781 89
all 1782
imp 1783 89
imp 1784 89
all 1785
imp 1786 89
= 1770 1780
imp 1788 89
all 1789
imp 1790 89
imp 1791 89
all 1792
imp 1793 89
imp 1787 1794
imp 1778 1795
all 1796
all 1797
all 1798
all 1799
* 142 5
+ 127 1801
+ 17 1006
= 1802 1803
imp 1804 89
all 1805
imp 1806 89
imp 1807 89
all 1808
imp 1809 89
+ 17 1801
+ 127 1006
= 1811 1812
imp 1813 89
all 1814
imp 1815 89
imp 1816 89
all 1817
imp 1818 89
imp 1810 1819
all 1820
all 1821
all 1822
= 1006 127
imp 1824 89
all 1825
imp 1826 89
imp 1810 1787
imp 1827 1828
all 1829
all 1830
all 1831
all 1832
imp 1039 1765
all 1834
all 1835
imp 481 397
imp 606 1837
all 1838
imp 1839 89
imp 606 1840
imp 1841 89
imp 1842 89
imp 525 1843
imp 1844 89
imp 525 1837
all 1846
imp 1847 89
imp 606 1848
imp 1849 89
imp 1850 89
imp 397 1851
imp 1852 89
imp 1845 1853
imp 1778 1854
all 1855
all 1856
all 1857
all 1858
= 7 142
imp 1860 89
all 1861
imp 1862 89
+ 462 1
= 1864 142
imp 1865 89
imp 1863 1866
imp 1867 89
imp 1868 89
all 1869
imp 1870 89
imp 602 1871
imp 1872 89
imp 943 1873
imp 1874 89
imp 1674 1875
all 1876
all 1877
all 1878
all 1879
imp 940 206
imp 332 1677
imp 1882 89
imp 1881 1883
imp 1884 89
imp 1885 89
all 1886
imp 1887 89
all 1888
all 1889
= 769 285
imp 1891 89
all 1892
imp 1893 89
* 142 127
+ 1895 17
= 1896 285
imp 1897 89
imp 1894 1898
imp 1899 89
= 7 285
imp 1901 89
all 1902
imp 1903 89
+ 1801 1
= 1905 285
imp 1906 89
imp 1904 1907
imp 1908 89
= 17 1
imp 1910 89
imp 1635 1911
imp 1912 89
imp 1909 1913
imp 1900 1914
all 1915
all 1916
all 1917
all 1918
all 1919
all 1920
imp 1697 1674
imp 1875 1922
imp 602 1923
all 1924
all 1925
all 1926
all 1927
imp 1697 1671
imp 1875 1929
all 1930
all 1931
all 1932
all 1933
+ 142 370
= 1757 1935
imp 1936 89
all 1937
imp 1938 89
imp 1939 89
all 1940
imp 1941 89
imp 1715 1942
all 1943
all 1944
all 1945
= 5 17
imp 1409 1947
= 184 142
imp 1949 89
all 1950
imp 1951 89
+ 1006 17
= 1953 127
imp 1954 89
all 1955
imp 1956 89
imp 1957 89
imp 1952 1958
imp 1959 89
imp 473 1960
imp 1961 89
imp 1948 1962
imp 1963 89
imp 481 1730
all 1965
imp 1966 89
imp 525 1967
imp 1968 89
imp 1969 89
imp 606 1970
imp 1971 89
imp 1853 1972
imp 1964 1973
all 1974
all 1975
all 1976
all 1977
imp 1729 89
all 1979
imp 1980 89
imp 488 1981
all 1982
all 1983
all 1984
all 1981
all 1986
imp 1039 1299
all 1988
all 1989
all 1990
= 370 285
imp 1992 89
all 1993
imp 1994 89
= 370 142
imp 1996 89
all 1997
imp 1998 89
= 59 621
imp 2000 89
all 2001
imp 2002 89
imp 481 606
imp 2003 2004
all 2005
imp 2006 89
imp 1999 2007
imp 2008 89
imp 2009 89
imp 1995 2010
imp 2011 89
* 17 285
= 59 2013
imp 2014 89
all 2015
imp 2016 89
* 17 142
= 59 2018
imp 2019 89
all 2020
imp 2021 89
* 17 127
= 59 2023
imp 2024 89
all 2025
imp 2026 89
imp 2022 2027
imp 2017 2028
imp 2012 2029
all 2030
all 2031
all 2032
all 2033
all 2034
imp 119 1039
all 2036
all 2037
imp 397 1092
imp 525 2039
all 2040
= 55 17
imp 2042 89
all 2043
imp 2044 89
= 59 51
imp 2046 89
all 2047
imp 2048 89
imp 397 2049
imp 525 2050
all 2051
imp 2052 89
imp 97 2053
imp 2054 89
imp 2055 89
imp 2045 2056
imp 2057 89
imp 2041 2058
all 2059
all 2060
imp 525 1092
imp 397 2062
all 2063
= 59 462
imp 2065 89
all 2066
imp 2067 89
imp 2068 525
imp 525 2068
imp 2070 89
imp 2069 2071
imp 2072 89
imp 2064 2073
all 2074
all 2075
all 2076
imp 606 1092
imp 397 2078
all 2079
imp 2068 397
imp 397 2068
imp 2082 89
imp 2081 2083
imp 2084 89
imp 2080 2085
all 2086
all 2087
all 2088
imp 1092 89
imp 2090 1684
imp 606 2091
all 2092
imp 2093 89
imp 1505 2094
imp 2095 89
imp 374 89
imp 378 89
imp 1507 2098
imp 2097 2099
imp 2096 2100
all 2101
all 2102
all 2103
= 250 628
imp 2105 89
all 2106
imp 2107 89
= 59 794
imp 2109 89
all 2110
imp 2111 89
= 1 628
imp 2090 2113
imp 2112 2114
all 2115
imp 2116 89
imp 2108 2117
imp 2118 89
= 285 0
imp 2120 89
+ 628 1
= 2122 51
imp 2123 89
all 2124
imp 2125 89
imp 2126 1409
imp 2120 1409
v n12
* 5 2129
s 2130
+ 2131 1
= 2132 291
imp 2133 89
all 2134
imp 2135 89
+ 296 2130
= 142 2137
imp 2138 89
all 2139
imp 2140 89
imp 2141 89
imp 2136 2142
imp 2143 89
imp 284 2144
imp 1351 2145
all 2146
all 2147
imp 2148 1371
imp 2149 89
imp 2150 89
imp 265 2151
imp 2152 89
imp 2153 89
all 2154
imp 2155 89
imp 2156 89
all 2157
imp 2158 89
= 1438 621
imp 2160 89
imp 2159 2161
imp 2162 89
imp 2163 89
all 2164
imp 2165 89
* 628 1
= 2167 17
imp 2168 89
all 2169
imp 2170 89
imp 2171 89
imp 2121 2172
imp 2108 2173
imp 2174 89
imp 2166 2175
imp 2176 89
imp 2177 89
imp 2128 2178
imp 2179 89
imp 2180 89
imp 2127 2181
imp 2182 89
imp 2126 942
imp 1534 942
imp 1256 2145
all 2186
all 2187
imp 2188 1426
imp 2189 89
imp 2190 89
imp 265 2191
imp 2192 89
imp 2193 89
all 2194
imp 2195 89
imp 2196 89
all 2197
imp 2198 89
imp 2199 1613
imp 2200 89
imp 2201 89
all 2202
imp 2203 89
= 2167 5
imp 2205 89
all 2206
imp 2207 89
imp 2208 89
imp 1578 2209
imp 2108 2210
imp 2211 89
imp 2204 2212
imp 2213 89
imp 2214 89
imp 2185 2215
imp 2216 89
imp 2217 89
imp 2184 2218
imp 2219 89
+ 127 17
= 2221 0
imp 2126 2222
* 285 142
= 2224 0
imp 2225 2222
+ 827 794
= 184 2227
imp 2228 89
all 2229
imp 2230 89
imp 2231 2145
all 2232
all 2233
+ 628 621
s 2235
* 2236 5
s 2237
= 769 2238
imp 2239 89
all 2240
imp 2241 89
* 1 2238
+ 2243 127
= 17 2244
imp 2245 89
all 2246
imp 2247 89
imp 2248 89
imp 2242 2249
imp 2250 89
imp 2251 89
imp 2234 2252
imp 2253 89
imp 2254 89
imp 265 2255
imp 2256 89
imp 2257 89
all 2258
imp 2259 89
imp 2260 89
all 2261
imp 2262 89
* 1 69
* 621 285
= 2264 2265
imp 2266 89
imp 2263 2267
imp 2268 89
imp 2269 89
all 2270
imp 2271 89
imp 2225 89
= 2167 69
imp 2274 89
all 2275
imp 2276 89
imp 2277 89
imp 2273 2278
imp 2108 2279
imp 2280 89
imp 2272 2281
imp 2282 89
imp 2283 89
imp 2226 2284
imp 2285 89
imp 2286 89
imp 2223 2287
imp 2288 89
imp 2220 2289
imp 2183 2290
imp 1578 2291
imp 2121 2292
imp 2119 2293
all 2294
all 2295
all 2296
all 2297
all 2298
all 2299
all 2300
imp 940 89
imp 2225 1409
= 64 2265
imp 2304 89
imp 2159 2305
imp 2306 89
imp 2307 89
all 2308
imp 2309 89
imp 2273 2209
imp 2108 2311
imp 2312 89
imp 2310 2313
imp 2314 89
imp 2315 89
imp 2303 2316
imp 2317 89
imp 2318 89
imp 2127 2319
imp 2320 89
imp 2321 89
all 2322
imp 2323 89
imp 2120 942
= 64 621
imp 2326 89
imp 2199 2327
imp 2328 89
imp 2329 89
all 2330
imp 2331 89
imp 2121 2209
imp 2108 2333
imp 2334 89
imp 2332 2335
imp 2336 89
imp 2337 89
imp 2325 2338
imp 2339 89
imp 2340 89
imp 2184 2341
imp 2342 89
imp 2343 89
all 2344
imp 2345 89
imp 2126 940
imp 947 2145
all 2348
all 2349
imp 2350 982
imp 2351 89
imp 2352 89
imp 265 2353
imp 2354 89
imp 2355 89
all 2356
imp 2357 89
imp 2358 89
all 2359
imp 2360 89
imp 2361 1613
imp 2362 89
imp 2363 89
all 2364
imp 2365 89
imp 2366 2212
imp 2367 89
imp 2368 89
imp 1597 2369
imp 2370 89
imp 2371 89
imp 2347 2372
imp 2373 89
imp 2374 89
all 2375
imp 2376 89
= 17 8
imp 2377 2378
imp 2346 2379
imp 2324 2380
all 2381
all 2382
all 2383
imp 207 2384
imp 2302 2385
imp 2096 2386
all 2387
all 2388
all 2389
imp 892 361
all 2391
all 2392
imp 361 2393
all 2394
imp 1039 89
imp 1025 206
all 2397
imp 2396 2398
all 2399
all 2400
imp 207 123
imp 1039 2402
all 2403
all 2404
= 48 5
imp 2406 89
all 2407
imp 2408 89
imp 2409 206
all 2410
imp 397 119
imp 1039 2412
all 2413
all 2414
imp 2049 1092
all 2416
= 25 51
imp 2418 89
all 2419
imp 2420 89
imp 2421 2398
all 2422
all 2423
= 51 0
imp 2425 940
= 64 51
imp 2427 89
imp 1149 2428
imp 2429 89
imp 2430 89
all 2431
imp 2432 89
imp 2425 89
imp 2434 1507
imp 1505 2435
imp 2436 89
imp 2433 2437
imp 2438 89
imp 2439 89
imp 2426 2440
imp 2441 89
imp 2442 89
imp 1492 2443
imp 2444 89
imp 2445 89
all 2446
imp 2447 89
imp 2448 206
all 2449
all 2450
= 184 1355
imp 2452 89
all 2453
imp 2454 89
imp 2455 1135
all 2456
all 2457
s 667
* 2459 5
s 2460
= 769 2461
imp 2462 89
all 2463
imp 2464 89
* 1 2461
+ 2466 127
= 17 2467
imp 2468 89
all 2469
imp 2470 89
imp 2471 89
imp 2465 2472
imp 2473 89
imp 2474 89
imp 2458 2475
imp 2476 89
imp 2477 89
imp 265 2478
imp 2479 89
imp 2480 89
all 2481
imp 2482 89
imp 2483 89
all 2484
imp 2485 89
* 5 127
= 1 2487
imp 2486 2488
imp 1185 2489
all 2490
all 2491
all 2492
all 2493
imp 1518 89
all 2495
imp 2496 89
imp 2497 206
all 2498
all 2499
* 5 0
s 2501
+ 2502 1
= 2503 291
imp 2504 89
all 2505
imp 2506 89
+ 296 2501
= 142 2508
imp 2509 89
all 2510
imp 2511 89
imp 2512 89
imp 2507 2513
imp 2514 89
imp 284 2515
imp 897 2516
all 2517
all 2518
imp 2519 1108
imp 2520 89
imp 2521 89
imp 265 2522
imp 2523 89
imp 2524 89
all 2525
imp 2526 89
imp 2527 89
all 2528
imp 2529 89
imp 2530 206
all 2531
all 2532
imp 966 1174
imp 2534 89
imp 2535 89
imp 265 2536
imp 2537 89
imp 2538 89
all 2539
imp 2540 89
imp 2541 89
all 2542
imp 2543 89
imp 2361 995
imp 2545 89
imp 2546 89
all 2547
imp 2548 89
imp 1005 2209
imp 2108 2550
imp 2551 89
imp 2549 2552
imp 2553 89
imp 2554 89
imp 943 2555
imp 2556 89
imp 2557 89
imp 2347 2558
imp 2559 89
imp 2560 89
all 2561
imp 2562 89
= 1 2023
imp 2563 2564
imp 2544 2565
all 2566
all 2567
all 2568
imp 1025 2569
imp 2096 2570
all 2571
all 2572
all 2573
+ 667 1
= 2575 1261
imp 2576 89
all 2577
imp 2578 89
+ 1266 285
= 17 2580
imp 2581 89
all 2582
imp 2583 89
imp 2584 89
imp 2579 2585
imp 2586 89
imp 2587 89
imp 1259 2588
imp 2589 89
imp 2590 89
imp 265 2591
imp 2592 89
imp 2593 89
all 2594
imp 2595 89
imp 2596 89
all 2597
imp 2598 89
= 64 142
imp 2600 89
imp 2199 2601
imp 2602 89
imp 2603 89
all 2604
imp 2605 89
imp 1446 2209
imp 2108 2607
imp 2608 89
imp 2606 2609
imp 2610 89
imp 2611 89
imp 1410 2612
imp 2613 89
imp 2614 89
imp 2184 2615
imp 2616 89
imp 2617 89
all 2618
imp 2619 89
imp 2120 940
imp 2361 2327
imp 2622 89
imp 2623 89
all 2624
imp 2625 89
imp 2626 2335
imp 2627 89
imp 2628 89
imp 2621 2629
imp 2630 89
imp 2631 89
imp 2347 2632
imp 2633 89
imp 2634 89
all 2635
imp 2636 89
= 5 370
imp 2637 2638
imp 2620 2639
imp 2599 2640
all 2641
all 2642
all 2643
imp 2096 2644
all 2645
all 2646
all 2647
= 250 17
imp 2649 89
all 2650
imp 2651 89
imp 2090 1647
imp 525 2653
all 2654
imp 2655 89
imp 2652 2656
imp 2657 89
= 250 5
imp 2659 89
all 2660
imp 2661 89
= 1 5
imp 2090 2663
imp 397 2664
all 2665
imp 2666 89
imp 2662 2667
imp 2668 89
imp 1039 119
imp 2036 89
imp 2670 2671
imp 2672 89
imp 2669 2673
imp 2658 2674
all 2675
all 2676
imp 202 2398
imp 2669 2678
imp 2658 2679
all 2680
all 2681
imp 37 89
imp 1611 995
imp 2684 89
imp 2685 89
all 2686
imp 2687 89
imp 1005 1623
imp 1577 2689
imp 2690 89
imp 2688 2691
imp 2692 89
imp 2693 89
imp 943 2694
imp 2695 89
imp 2696 89
imp 1596 2697
imp 2698 89
imp 2699 89
all 2700
imp 2701 89
imp 2702 206
imp 1185 2703
all 2704
all 2705
imp 2683 2706
imp 2658 2707
imp 2096 2708
all 2709
all 2710
all 2711
imp 206 940
= 52 5
imp 2714 89
imp 1149 2715
imp 2716 89
imp 2717 89
all 2718
imp 2719 89
= 370 51
imp 2721 89
all 2722
imp 2723 89
imp 2724 89
imp 207 2725
imp 1505 2726
imp 2727 89
imp 2720 2728
imp 2729 89
imp 2730 89
imp 2713 2731
imp 2732 89
imp 2733 89
imp 1492 2734
imp 2735 89
imp 892 2736
imp 1505 2737
all 2738
all 2739
all 2740
imp 1407 940
imp 1339 995
imp 2743 89
imp 2744 89
all 2745
imp 2746 89
imp 1005 1347
imp 1308 2748
imp 2749 89
imp 2747 2750
imp 2751 89
imp 2752 89
imp 943 2753
imp 2754 89
imp 2755 89
imp 2742 2756
imp 2757 89
imp 2758 89
all 2759
imp 2760 89
imp 2761 1647
imp 1185 2762
all 2763
all 2764
imp 2652 2765
all 2766
all 2767
+ 794 1
= 2769 51
imp 2770 89
all 2771
imp 2772 89
imp 2773 940
v n13
* 5 2775
s 2776
+ 2777 1
= 2778 291
imp 2779 89
all 2780
imp 2781 89
+ 296 2776
= 142 2783
imp 2784 89
all 2785
imp 2786 89
imp 2787 89
imp 2782 2788
imp 2789 89
imp 284 2790
imp 947 2791
all 2792
all 2793
imp 2794 982
imp 2795 89
imp 2796 89
imp 265 2797
imp 2798 89
imp 2799 89
all 2800
imp 2801 89
imp 2802 89
all 2803
imp 2804 89
imp 2805 1613
imp 2806 89
imp 2807 89
all 2808
imp 2809 89
= 250 794
imp 2811 89
all 2812
imp 2813 89
* 794 1
= 2815 5
imp 2816 89
all 2817
imp 2818 89
imp 2819 89
imp 1578 2820
imp 2814 2821
imp 2822 89
imp 2810 2823
imp 2824 89
imp 2825 89
imp 1597 2826
imp 2827 89
imp 2828 89
imp 2774 2829
imp 2830 89
imp 2831 89
all 2832
imp 2833 89
imp 2834 89
all 2835
+ 827 1
= 2837 51
imp 2838 89
all 2839
imp 2840 89
imp 2841 940
v n14
* 5 2843
s 2844
+ 2845 1
= 2846 291
imp 2847 89
all 2848
imp 2849 89
+ 296 2844
= 142 2851
imp 2852 89
all 2853
imp 2854 89
imp 2855 89
imp 2850 2856
imp 2857 89
imp 284 2858
imp 947 2859
all 2860
all 2861
imp 2862 982
imp 2863 89
imp 2864 89
imp 265 2865
imp 2866 89
imp 2867 89
all 2868
imp 2869 89
imp 2870 89
all 2871
imp 2872 89
imp 2873 995
imp 2874 89
imp 2875 89
all 2876
imp 2877 89
= 250 827
imp 2879 89
all 2880
imp 2881 89
* 827 1
= 2883 5
imp 2884 89
all 2885
imp 2886 89
imp 2887 89
imp 1005 2888
imp 2882 2889
imp 2890 89
imp 2878 2891
imp 2892 89
imp 2893 89
imp 943 2894
imp 2895 89
imp 2896 89
imp 2842 2897
imp 2898 89
imp 2899 89
all 2900
imp 2901 89
imp 2902 89
all 2903
imp 2904 89
hyp
spec 1029 285 2906
spec 2905 17 2907
= 5 142
imp 2873 1613
imp 2910 89
imp 2911 89
all 2912
imp 2913 89
imp 1578 2888
imp 2882 2915
imp 2916 89
imp 2914 2917
imp 2918 89
imp 2919 89
imp 1597 2920
imp 2921 89
imp 2922 89
imp 2842 2923
imp 2924 89
imp 2925 89
all 2926
imp 2927 89
imp 2928 89
all 2929
+ 1309 1
= 2931 51
imp 2932 89
all 2933
imp 2934 89
imp 2935 940
v n15
* 5 2937
s 2938
+ 2939 1
= 2940 291
imp 2941 89
all 2942
imp 2943 89
+ 296 2938
= 142 2945
imp 2946 89
all 2947
imp 2948 89
imp 2949 89
imp 2944 2950
imp 2951 89
imp 284 2952
imp 947 2953
all 2954
all 2955
imp 2956 982
imp 2957 89
imp 2958 89
imp 265 2959
imp 2960 89
imp 2961 89
all 2962
imp 2963 89
imp 2964 89
all 2965
imp 2966 89
imp 2967 995
imp 2968 89
imp 2969 89
all 2970
imp 2971 89
= 250 1309
imp 2973 89
all 2974
imp 2975 89
* 1309 1
= 2977 5
imp 2978 89
all 2979
imp 2980 89
imp 2981 89
imp 1005 2982
imp 2976 2983
imp 2984 89
imp 2972 2985
imp 2986 89
imp 2987 89
imp 943 2988
imp 2989 89
imp 2990 89
imp 2936 2991
imp 2992 89
imp 2993 89
all 2994
imp 2995 89
imp 2996 89
all 2997
imp 2998 89
spec 1029 621 2906
spec 2999 17 3000
= 17 285
= 127 1
= 18 1
+ 0 5
= 3005 1
+ 0 285
spec 3 285 2906
= 3005 2
= 184 1309
imp 3010 89
all 3011
imp 3012 89
imp 3013 2145
all 3014
all 3015
+ 893 1
s 794
* 3018 5
s 3019
= 3017 3020
imp 3021 89
all 3022
imp 3023 89
* 1 3020
+ 3025 621
= 17 3026
imp 3027 89
all 3028
imp 3029 89
imp 3030 89
imp 3024 3031
imp 3032 89
imp 3033 89
imp 3016 3034
imp 3035 89
imp 3036 89
imp 265 3037
imp 3038 89
imp 3039 89
all 3040
imp 3041 89
imp 3042 89
all 3043
imp 3044 89
= 184 1536
imp 3046 89
all 3047
imp 3048 89
imp 3049 2791
all 3050
all 3051
+ 1355 1
s 827
* 3054 5
s 3055
= 3053 3056
imp 3057 89
all 3058
imp 3059 89
* 1 3056
+ 3061 628
= 17 3062
imp 3063 89
all 3064
imp 3065 89
imp 3066 89
imp 3060 3067
imp 3068 89
imp 3069 89
imp 3052 3070
imp 3071 89
imp 3072 89
imp 265 3073
imp 3074 89
imp 3075 89
all 3076
imp 3077 89
imp 3078 89
all 3079
imp 3080 89
imp 2967 2327
imp 3082 89
imp 3083 89
all 3084
imp 3085 89
imp 2121 2982
imp 2976 3087
imp 3088 89
imp 3086 3089
imp 3090 89
imp 3091 89
imp 2621 3092
imp 3093 89
imp 3094 89
imp 2936 3095
imp 3096 89
imp 3097 89
all 3098
imp 3099 89
= 1 621
imp 3100 3101
imp 3081 3102
= 184 2129
imp 3104 89
all 3105
imp 3106 89
imp 3107 2859
all 3108
all 3109
s 1309
* 3111 5
s 3112
= 323 3113
imp 3114 89
all 3115
imp 3116 89
* 1 3113
+ 3118 142
= 17 3119
imp 3120 89
all 3121
imp 3122 89
imp 3123 89
imp 3117 3124
imp 3125 89
imp 3126 89
imp 3110 3127
imp 3128 89
imp 3129 89
imp 265 3130
imp 3131 89
imp 3132 89
all 3133
imp 3134 89
imp 3135 89
all 3136
imp 3137 89
+ 1536 1
= 3139 51
imp 3140 89
all 3141
imp 3142 89
imp 3143 940
v n16
* 5 3145
s 3146
+ 3147 1
= 3148 291
imp 3149 89
all 3150
imp 3151 89
+ 296 3146
= 142 3153
imp 3154 89
all 3155
imp 3156 89
imp 3157 89
imp 3152 3158
imp 3159 89
imp 284 3160
imp 947 3161
all 3162
all 3163
imp 3164 982
imp 3165 89
imp 3166 89
imp 265 3167
imp 3168 89
imp 3169 89
all 3170
imp 3171 89
imp 3172 89
all 3173
imp 3174 89
imp 3175 995
imp 3176 89
imp 3177 89
all 3178
imp 3179 89
= 250 1536
imp 3181 89
all 3182
imp 3183 89
* 1536 1
= 3185 5
imp 3186 89
all 3187
imp 3188 89
imp 3189 89
imp 1005 3190
imp 3184 3191
imp 3192 89
imp 3180 3193
imp 3194 89
imp 3195 89
imp 943 3196
imp 3197 89
imp 3198 89
imp 3144 3199
imp 3200 89
imp 3201 89
all 3202
imp 3203 89
imp 3204 2113
imp 3138 3205
all 3206
imp 2956 1174
imp 3208 89
imp 3209 89
imp 265 3210
imp 3211 89
imp 3212 89
all 3213
imp 3214 89
imp 3215 89
all 3216
imp 3217 89
+ 2129 1
= 3219 51
imp 3220 89
all 3221
imp 3222 89
imp 3223 940
v n17
* 5 3225
s 3226
+ 3227 1
= 3228 291
imp 3229 89
all 3230
imp 3231 89
+ 296 3226
= 142 3233
imp 3234 89
all 3235
imp 3236 89
imp 3237 89
imp 3232 3238
imp 3239 89
imp 284 3240
imp 947 3241
all 3242
all 3243
imp 3244 982
imp 3245 89
imp 3246 89
imp 265 3247
imp 3248 89
imp 3249 89
all 3250
imp 3251 89
imp 3252 89
all 3253
imp 3254 89
imp 3255 995
imp 3256 89
imp 3257 89
all 3258
imp 3259 89
= 250 2129
imp 3261 89
all 3262
imp 3263 89
* 2129 1
= 3265 5
imp 3266 89
all 3267
imp 3268 89
imp 3269 89
imp 1005 3270
imp 3264 3271
imp 3272 89
imp 3260 3273
imp 3274 89
imp 3275 89
imp 943 3276
imp 3277 89
imp 3278 89
imp 3224 3279
imp 3280 89
imp 3281 89
all 3282
imp 3283 89
imp 3284 1647
imp 3218 3285
all 3286
all 3287
imp 2882 3288
spec 2767 628 2906
spec 3289 285 3290
= 59 827
imp 3292 89
all 3293
imp 3294 89
= 1 794
imp 2090 3296
imp 3295 3297
all 3298
imp 3299 89
imp 2814 3300
mp 2814 2906 2906
intro 3302
intro 3303
mp 3301 2906 3304
intro 3305
dne 3306
mp 2814 3291 3307
spec 3207 127 3308
spec 3103 1 3309
mp 3045 3310 2906
mp 2928 3311 2906
refl 2
law 3313
subst 3009 1 285 3312 3314
subst 3006 3007 285 3008 3315
= 18 13
imp 2841 942
imp 1256 2859
all 3319
all 3320
imp 3321 1426
imp 3322 89
imp 3323 89
imp 265 3324
imp 3325 89
imp 3326 89
all 3327
imp 3328 89
imp 3329 89
all 3330
imp 3331 89
imp 3332 2327
imp 3333 89
imp 3334 89
all 3335
imp 3336 89
imp 2121 2888
imp 2882 3338
imp 3339 89
imp 3337 3340
imp 3341 89
imp 3342 89
imp 2325 3343
imp 3344 89
imp 3345 89
imp 3318 3346
imp 3347 89
imp 3348 89
all 3349
imp 3350 89
+ 3018 1
= 3352 3113
imp 3353 89
all 3354
imp 3355 89
+ 3118 794
= 17 3357
imp 3358 89
all 3359
imp 3360 89
imp 3361 89
imp 3356 3362
imp 3363 89
imp 3364 89
imp 3110 3365
imp 3366 89
imp 3367 89
imp 265 3368
imp 3369 89
imp 3370 89
all 3371
imp 3372 89
imp 3373 89
all 3374
imp 3375 89
= 621 0
imp 3377 940
= 64 628
imp 3379 89
imp 2967 3380
imp 3381 89
imp 3382 89
all 3383
imp 3384 89
imp 3377 89
imp 3386 2982
imp 2976 3387
imp 3388 89
imp 3385 3389
imp 3390 89
imp 3391 89
imp 3378 3392
imp 3393 89
imp 3394 89
imp 2936 3395
imp 3396 89
imp 3397 89
all 3398
imp 3399 89
imp 3400 206
imp 3376 3401
= 184 2775
imp 3403 89
all 3404
imp 3405 89
imp 3406 2953
all 3407
all 3408
s 1536
* 3410 5
s 3411
= 323 3412
imp 3413 89
all 3414
imp 3415 89
* 1 3412
+ 3417 142
= 17 3418
imp 3419 89
all 3420
imp 3421 89
imp 3422 89
imp 3416 3423
imp 3424 89
imp 3425 89
imp 3409 3426
imp 3427 89
imp 3428 89
imp 265 3429
imp 3430 89
imp 3431 89
all 3432
imp 3433 89
imp 3434 89
all 3435
imp 3436 89
imp 3204 206
imp 3437 3438
all 3439
= 628 794
imp 3441 89
= 59 1309
imp 3443 89
all 3444
imp 3445 89
= 1 827
imp 2090 3447
imp 3446 3448
all 3449
imp 3450 89
imp 2882 3451
imp 3452 89
imp 3301 89
= 59 1536
imp 3455 89
all 3456
imp 3457 89
= 1 1309
imp 2090 3459
imp 3458 3460
all 3461
imp 3462 89
imp 2976 3463
imp 3464 89
= 794 827
imp 3466 89
imp 3164 1174
imp 3468 89
imp 3469 89
imp 265 3470
imp 3471 89
imp 3472 89
all 3473
imp 3474 89
imp 3475 89
all 3476
imp 3477 89
imp 3284 206
imp 3478 3479
all 3480
all 3481
imp 3467 3482
imp 3465 3483
imp 3453 3484
= 827 5
imp 3486 89
+ 2775 1
= 3488 51
imp 3489 89
all 3490
imp 3491 89
imp 3492 940
v n18
* 5 3494
s 3495
+ 3496 1
= 3497 291
imp 3498 89
all 3499
imp 3500 89
+ 296 3495
= 142 3502
imp 3503 89
all 3504
imp 3505 89
imp 3506 89
imp 3501 3507
imp 3508 89
imp 284 3509
imp 947 3510
all 3511
all 3512
imp 3513 982
imp 3514 89
imp 3515 89
imp 265 3516
imp 3517 89
imp 3518 89
all 3519
imp 3520 89
imp 3521 89
all 3522
imp 3523 89
imp 3524 995
imp 3525 89
imp 3526 89
all 3527
imp 3528 89
= 250 2775
imp 3530 89
all 3531
imp 3532 89
* 2775 1
= 3534 5
imp 3535 89
all 3536
imp 3537 89
imp 3538 89
imp 1005 3539
imp 3533 3540
imp 3541 89
imp 3529 3542
imp 3543 89
imp 3544 89
imp 943 3545
imp 3546 89
imp 3547 89
imp 3493 3548
imp 3549 89
imp 3550 89
all 3551
imp 3552 89
imp 3553 206
imp 1185 3554
all 3555
all 3556
imp 3487 3557
imp 2658 3558
imp 3465 3559
all 3560
spec 2711 628 2906
spec 3561 794 3562
spec 3485 621 3563
mp 3454 3564 2906
mp 3453 3565 2906
mp 3442 3566 2906
spec 3440 142 3567
spec 3402 5 3568
mp 3081 3569 2906
mp 3351 3570 2906
refl 8
law 3572
subst 3317 5 0 3571 3573
subst 3004 2 285 3316 3574
imp 2841 1409
imp 1351 2859
all 3577
all 3578
imp 3579 1371
imp 3580 89
imp 3581 89
imp 265 3582
imp 3583 89
imp 3584 89
all 3585
imp 3586 89
imp 3587 89
all 3588
imp 3589 89
imp 3590 2305
imp 3591 89
imp 3592 89
all 3593
imp 3594 89
imp 2273 2888
imp 2882 3596
imp 3597 89
imp 3595 3598
imp 3599 89
imp 3600 89
imp 2303 3601
imp 3602 89
imp 3603 89
imp 3576 3604
imp 3605 89
imp 3606 89
all 3607
imp 3608 89
imp 2935 1534
= 2265 0
imp 3611 1534
imp 3013 2953
all 3613
all 3614
= 769 3020
imp 3616 89
all 3617
imp 3618 89
+ 3025 127
= 17 3620
imp 3621 89
all 3622
imp 3623 89
imp 3624 89
imp 3619 3625
imp 3626 89
imp 3627 89
imp 3615 3628
imp 3629 89
imp 3630 89
imp 265 3631
imp 3632 89
imp 3633 89
all 3634
imp 3635 89
imp 3636 89
all 3637
imp 3638 89
* 628 621
= 64 3640
imp 3641 89
imp 3639 3642
imp 3643 89
imp 3644 89
all 3645
imp 3646 89
imp 3611 89
imp 3648 2982
imp 2976 3649
imp 3650 89
imp 3647 3651
imp 3652 89
imp 3653 89
imp 3612 3654
imp 3655 89
imp 3656 89
imp 3610 3657
imp 3658 89
imp 3659 89
all 3660
imp 3661 89
imp 2935 1409
imp 3377 1409
imp 1351 2953
all 3665
all 3666
imp 3667 1371
imp 3668 89
imp 3669 89
imp 265 3670
imp 3671 89
imp 3672 89
all 3673
imp 3674 89
imp 3675 89
all 3676
imp 3677 89
imp 3678 3380
imp 3679 89
imp 3680 89
all 3681
imp 3682 89
imp 3683 3389
imp 3684 89
imp 3685 89
imp 3664 3686
imp 3687 89
imp 3688 89
imp 3663 3689
imp 3690 89
imp 3691 89
all 3692
imp 3693 89
= 127 25
imp 3100 3695
imp 3694 3696
imp 3662 3697
imp 3143 2120
= 3640 0
imp 3700 2120
imp 3049 3161
all 3702
all 3703
= 769 3056
imp 3705 89
all 3706
imp 3707 89
+ 3061 127
= 17 3709
imp 3710 89
all 3711
imp 3712 89
imp 3713 89
imp 3708 3714
imp 3715 89
imp 3716 89
imp 3704 3717
imp 3718 89
imp 3719 89
imp 265 3720
imp 3721 89
imp 3722 89
all 3723
imp 3724 89
imp 3725 89
all 3726
imp 3727 89
* 794 628
= 64 3729
imp 3730 89
imp 3728 3731
imp 3732 89
imp 3733 89
all 3734
imp 3735 89
imp 3700 89
imp 3737 3190
imp 3184 3738
imp 3739 89
imp 3736 3740
imp 3741 89
imp 3742 89
imp 3701 3743
imp 3744 89
imp 3745 89
imp 3699 3746
imp 3747 89
imp 3748 89
all 3749
imp 3750 89
imp 3143 942
= 628 0
imp 3753 942
imp 1256 3161
all 3755
all 3756
imp 3757 1426
imp 3758 89
imp 3759 89
imp 265 3760
imp 3761 89
imp 3762 89
all 3763
imp 3764 89
imp 3765 89
all 3766
imp 3767 89
= 64 794
imp 3769 89
imp 3768 3770
imp 3771 89
imp 3772 89
all 3773
imp 3774 89
imp 3753 89
imp 3776 3190
imp 3184 3777
imp 3778 89
imp 3775 3779
imp 3780 89
imp 3781 89
imp 3754 3782
imp 3783 89
imp 3784 89
imp 3752 3785
imp 3786 89
imp 3787 89
all 3788
imp 3789 89
imp 3175 3380
imp 3791 89
imp 3792 89
all 3793
imp 3794 89
imp 3386 3190
imp 3184 3796
imp 3797 89
imp 3795 3798
imp 3799 89
imp 3800 89
imp 3378 3801
imp 3802 89
imp 3803 89
imp 3144 3804
imp 3805 89
imp 3806 89
all 3807
imp 3808 89
= 142 8
imp 3809 3810
imp 3790 3811
imp 3751 3812
all 3813
imp 3223 1409
= 3729 0
imp 3816 1409
imp 1351 3241
all 3818
all 3819
imp 3820 1371
imp 3821 89
imp 3822 89
imp 265 3823
imp 3824 89
imp 3825 89
all 3826
imp 3827 89
imp 3828 89
all 3829
imp 3830 89
* 827 794
= 64 3832
imp 3833 89
imp 3831 3834
imp 3835 89
imp 3836 89
all 3837
imp 3838 89
imp 3816 89
imp 3840 3270
imp 3264 3841
imp 3842 89
imp 3839 3843
imp 3844 89
imp 3845 89
imp 3817 3846
imp 3847 89
imp 3848 89
imp 3815 3849
imp 3850 89
imp 3851 89
all 3852
imp 3853 89
imp 3223 942
= 794 0
imp 3856 942
imp 1256 3241
all 3858
all 3859
imp 3860 1426
imp 3861 89
imp 3862 89
imp 265 3863
imp 3864 89
imp 3865 89
all 3866
imp 3867 89
imp 3868 89
all 3869
imp 3870 89
= 64 827
imp 3872 89
imp 3871 3873
imp 3874 89
imp 3875 89
all 3876
imp 3877 89
imp 3856 89
imp 3879 3270
imp 3264 3880
imp 3881 89
imp 3878 3882
imp 3883 89
imp 3884 89
imp 3857 3885
imp 3886 89
imp 3887 89
imp 3855 3888
imp 3889 89
imp 3890 89
all 3891
imp 3892 89
imp 3753 940
imp 3255 3770
imp 3895 89
imp 3896 89
all 3897
imp 3898 89
imp 3776 3270
imp 3264 3900
imp 3901 89
imp 3899 3902
imp 3903 89
imp 3904 89
imp 3894 3905
imp 3906 89
imp 3907 89
imp 3224 3908
imp 3909 89
imp 3910 89
all 3911
imp 3912 89
imp 3913 2378
imp 3893 3914
imp 3854 3915
all 3916
all 3917
imp 3492 1409
* 827 142
= 3920 0
imp 3921 1409
imp 1351 3510
all 3923
all 3924
imp 3925 1371
imp 3926 89
imp 3927 89
imp 265 3928
imp 3929 89
imp 3930 89
all 3931
imp 3932 89
imp 3933 89
all 3934
imp 3935 89
* 1309 285
= 64 3937
imp 3938 89
imp 3936 3939
imp 3940 89
imp 3941 89
all 3942
imp 3943 89
imp 3921 89
imp 3945 3539
imp 3533 3946
imp 3947 89
imp 3944 3948
imp 3949 89
imp 3950 89
imp 3922 3951
imp 3952 89
imp 3953 89
imp 3919 3954
imp 3955 89
imp 3956 89
all 3957
imp 3958 89
imp 3492 942
= 827 0
imp 3961 942
imp 1256 3510
all 3963
all 3964
imp 3965 1426
imp 3966 89
imp 3967 89
imp 265 3968
imp 3969 89
imp 3970 89
all 3971
imp 3972 89
imp 3973 89
all 3974
imp 3975 89
= 64 1309
imp 3977 89
imp 3976 3978
imp 3979 89
imp 3980 89
all 3981
imp 3982 89
imp 3961 89
imp 3984 3539
imp 3533 3985
imp 3986 89
imp 3983 3987
imp 3988 89
imp 3989 89
imp 3962 3990
imp 3991 89
imp 3992 89
imp 3960 3993
imp 3994 89
imp 3995 89
all 3996
imp 3997 89
imp 3524 1613
imp 3999 89
imp 4000 89
all 4001
imp 4002 89
imp 1578 3539
imp 3533 4004
imp 4005 89
imp 4003 4006
imp 4007 89
imp 4008 89
imp 1597 4009
imp 4010 89
imp 4011 89
imp 3493 4012
imp 4013 89
imp 4014 89
all 4015
imp 4016 89
imp 4017 2378
imp 3998 4018
imp 3959 4019
all 4020
all 4021
all 4022
imp 207 4023
imp 2121 4024
imp 3453 4025
+ 2843 1
= 4027 51
imp 4028 89
all 4029
imp 4030 89
imp 4031 1409
v n19
* 5 4033
s 4034
+ 4035 1
= 4036 291
imp 4037 89
all 4038
imp 4039 89
+ 296 4034
= 142 4041
imp 4042 89
all 4043
imp 4044 89
imp 4045 89
imp 4040 4046
imp 4047 89
imp 284 4048
imp 1351 4049
all 4050
all 4051
imp 4052 1371
imp 4053 89
imp 4054 89
imp 265 4055
imp 4056 89
imp 4057 89
all 4058
imp 4059 89
imp 4060 89
all 4061
imp 4062 89
imp 4063 2305
imp 4064 89
imp 4065 89
all 4066
imp 4067 89
= 250 2843
imp 4069 89
all 4070
imp 4071 89
* 2843 1
= 4073 5
imp 4074 89
all 4075
imp 4076 89
imp 4077 89
imp 2273 4078
imp 4072 4079
imp 4080 89
imp 4068 4081
imp 4082 89
imp 4083 89
imp 2303 4084
imp 4085 89
imp 4086 89
imp 4032 4087
imp 4088 89
imp 4089 89
all 4090
imp 4091 89
imp 4031 942
imp 1256 4049
all 4094
all 4095
imp 4096 1426
imp 4097 89
imp 4098 89
imp 265 4099
imp 4100 89
imp 4101 89
all 4102
imp 4103 89
imp 4104 89
all 4105
imp 4106 89
imp 4107 2327
imp 4108 89
imp 4109 89
all 4110
imp 4111 89
imp 2121 4078
imp 4072 4113
imp 4114 89
imp 4112 4115
imp 4116 89
imp 4117 89
imp 2325 4118
imp 4119 89
imp 4120 89
imp 4093 4121
imp 4122 89
imp 4123 89
all 4124
imp 4125 89
imp 4031 940
imp 947 4049
all 4128
all 4129
imp 4130 982
imp 4131 89
imp 4132 89
imp 265 4133
imp 4134 89
imp 4135 89
all 4136
imp 4137 89
imp 4138 89
all 4139
imp 4140 89
imp 4141 1613
imp 4142 89
imp 4143 89
all 4144
imp 4145 89
imp 1578 4078
imp 4072 4147
imp 4148 89
imp 4146 4149
imp 4150 89
imp 4151 89
imp 1597 4152
imp 4153 89
imp 4154 89
imp 4127 4155
imp 4156 89
imp 4157 89
all 4158
imp 4159 89
imp 4160 2378
imp 4126 4161
imp 4092 4162
all 4163
all 4164
all 4165
imp 207 4166
imp 2302 4167
imp 3465 4168
all 4169
spec 2389 628 2906
spec 4170 142 4171
spec 4026 127 4172
mp 3454 4173 2906
= 0 142
= 328 285
imp 4176 89
all 4177
imp 4178 89
= 0 1
imp 4180 89
imp 361 4181
spec 204 0 2906
spec 4182 142 4183
= 769 3113
imp 4185 89
all 4186
imp 4187 89
+ 3118 127
= 17 4189
imp 4190 89
all 4191
imp 4192 89
imp 4193 89
imp 4188 4194
imp 4195 89
imp 4196 89
imp 3110 4197
imp 4198 89
imp 4199 89
imp 265 4200
imp 4201 89
imp 4202 89
all 4203
imp 4204 89
imp 4205 89
all 4206
imp 4207 89
imp 4208 361
imp 787 2953
all 4210
all 4211
imp 4212 881
imp 4213 89
imp 4214 89
imp 265 4215
imp 4216 89
imp 4217 89
all 4218
imp 4219 89
imp 4220 89
all 4221
imp 4222 89
imp 4223 361
all 4224
= 328 827
imp 4226 89
all 4227
imp 4228 89
spec 2394 794 2906
= 328 249
imp 4231 89
all 4232
imp 4233 89
imp 2662 361
imp 4234 4235
imp 123 361
imp 332 4237
all 4238
spec 140 51 2906
spec 4239 249 4240
spec 4236 794 4241
spec 117 51 2906
mp 4234 4242 4243
mp 2882 2906 2906
intro 4245
intro 4246
mp 3452 2906 4247
intro 4248
dne 4249
mp 2882 4244 4250
mp 4229 4230 4251
spec 4225 621 4252
spec 4209 142 4253
mp 3081 4254 2906
mp 4179 4184 4255
= 1 285
refl 142
law 4258
subst 4257 142 0 2906 4259
mp 4175 4256 4260
intro 4261
mp 1578 4174 4262
= 0 127
spec 4182 127 4183
imp 3052 3717
imp 4266 89
imp 4267 89
imp 265 4268
imp 4269 89
imp 4270 89
all 4271
imp 4272 89
imp 4273 89
all 4274
imp 4275 89
imp 4276 361
imp 787 2859
all 4278
all 4279
imp 4280 881
imp 4281 89
imp 4282 89
imp 265 4283
imp 4284 89
imp 4285 89
all 4286
imp 4287 89
imp 4288 89
all 4289
imp 4290 89
imp 4291 361
all 4292
= 328 794
imp 4294 89
all 4295
imp 4296 89
spec 2394 628 2906
spec 4236 628 4241
mp 4234 4299 4243
mp 2814 4300 3307
mp 4297 4298 4301
spec 4293 285 4302
spec 4277 127 4303
mp 3045 4304 2906
mp 473 4265 4305
= 1 142
refl 127
law 4308
subst 4307 127 0 2906 4309
mp 4264 4306 4310
intro 4311
mp 1446 4263 4312
spec 3918 17 4313
spec 3814 5 4314
spec 3698 1 4315
mp 3609 4316 2906
mp 3351 4317 2906
mp 2928 4318 2906
subst 3003 8 285 3575 4319
mp 3002 2906 4320
intro 4321
gen 4322
mp 2930 3001 4323
intro 4324
dne 4325
mp 2909 2906 4326
intro 4327
gen 4328
mp 2836 2908 4329
intro 4330
dne 4331
intro 4332
intro 4333
intro 4334
gen 4335
gen 4336
gen 4337
intro 4338
intro 4339
intro 4340
gen 4341
gen 4342
gen 4343
gen 4344
intro 4345
imp 1409 940
imp 1611 2601
imp 4348 89
imp 4349 89
all 4350
imp 4351 89
imp 1446 1623
imp 1577 4353
imp 4354 89
imp 4352 4355
imp 4356 89
imp 4357 89
imp 4347 4358
imp 4359 89
imp 4360 89
imp 1596 4361
imp 4362 89
imp 4363 89
all 4364
imp 4365 89
imp 4366 1684
imp 939 942
imp 940 942
imp 1259 1426
imp 4370 89
imp 4371 89
imp 265 4372
imp 4373 89
imp 4374 89
all 4375
imp 4376 89
imp 4377 89
all 4378
imp 4379 89
= 52 17
imp 4381 89
imp 4380 4382
imp 4383 89
imp 4384 89
all 4385
imp 4386 89
= 1006 51
imp 4388 89
all 4389
imp 4390 89
imp 4391 89
imp 2302 4392
imp 1004 4393
imp 4394 89
imp 4387 4395
imp 4396 89
imp 4397 89
imp 4369 4398
imp 4399 89
imp 4400 89
imp 4368 4401
imp 4402 89
imp 1407 1409
imp 942 1409
imp 1382 995
imp 4406 89
imp 4407 89
all 4408
imp 4409 89
imp 4410 2750
imp 4411 89
imp 4412 89
imp 4405 4413
imp 4414 89
imp 4415 89
imp 4404 4416
imp 4417 89
imp 2377 4307
all 4419
imp 4418 4420
imp 2805 2327
imp 4422 89
imp 4423 89
all 4424
imp 4425 89
imp 2121 2820
imp 2814 4427
imp 4428 89
imp 4426 4429
imp 4430 89
imp 4431 89
imp 2621 4432
imp 4433 89
imp 4434 89
imp 2774 4435
imp 4436 89
imp 4437 89
all 4438
imp 4439 89
imp 4440 1647
all 4441
imp 4363 4442
all 4443
imp 2928 1647
all 4445
imp 2560 4446
all 4447
all 4448
spec 1653 127 2906
spec 4449 5 4450
spec 4444 17 4451
spec 4421 51 4452
imp 206 1409
imp 1382 2715
imp 4455 89
imp 4456 89
all 4457
imp 4458 89
= 1342 51
imp 4460 89
all 4461
imp 4462 89
imp 4463 89
imp 207 4464
imp 1308 4465
imp 4466 89
imp 4459 4467
imp 4468 89
imp 4469 89
imp 4454 4470
imp 4471 89
imp 4472 89
imp 4404 4473
imp 4474 89
imp 4380 4475
imp 1308 4476
imp 787 1325
all 4478
all 4479
imp 4480 881
imp 4481 89
imp 4482 89
imp 265 4483
imp 4484 89
imp 4485 89
all 4486
imp 4487 89
imp 4488 89
all 4489
imp 4490 89
imp 1611 2715
imp 4492 89
imp 4493 89
all 4494
imp 4495 89
= 1579 51
imp 4497 89
all 4498
imp 4499 89
imp 4500 89
imp 207 4501
imp 1577 4502
imp 4503 89
imp 4496 4504
imp 4505 89
imp 4506 89
imp 2713 4507
imp 4508 89
imp 4509 89
imp 1596 4510
imp 4511 89
imp 4491 4512
imp 1577 4513
all 4514
spec 2740 127 2906
spec 4515 17 4516
spec 4477 5 4517
mp 1004 4518 2906
mp 1185 4519 2906
mp 4403 4453 4520
spec 4367 1 4521
mp 2761 4522 2906
intro 4523
intro 4524
gen 4525
gen 4526
intro 4527
gen 4528
gen 4529
mp 2768 4346 4530
intro 4531
= 250 51
imp 4533 89
all 4534
imp 4535 89
spec 196 51 2906
imp 739 2662
imp 1004 4538
imp 123 2662
imp 2652 4540
all 4541
spec 140 249 2906
spec 4542 17 4543
spec 4539 51 4544
mp 1505 4545 2906
mp 1491 4546 2906
mp 4536 4537 4547
intro 4548
dne 4549
intro 4550
mp 1492 2906 4551
spec 4182 1 4183
imp 1149 361
imp 1205 361
all 4555
spec 2394 17 2906
spec 4236 17 4241
mp 4234 4558 4243
mp 1505 4559 2906
mp 602 4557 4560
spec 4556 5 4561
spec 4554 1 4562
mp 892 4563 2906
mp 361 4553 4564
refl 1
law 4566
subst 2663 1 0 2906 4567
mp 4180 4565 4568
intro 4569
mp 206 4570 2906
intro 4571
dne 4572
intro 4573
mp 2713 2906 4574
imp 53 89
imp 892 4576
imp 4577 89
spec 2718 1 2906
mp 892 2906 2906
spec 53 1 2906
mp 53 4580 4581
intro 4582
mp 4578 4579 4583
intro 4584
mp 2720 2906 4585
= 17 51
= 51 17
= 51 1
imp 4589 89
imp 2662 4590
spec 204 51 2906
spec 4591 17 4592
mp 1505 4593 2906
refl 17
law 4595
subst 1684 17 51 2906 4596
mp 4588 4594 4597
intro 4598
spec 2416 17 2906
mp 2724 4600 2906
mp 4587 4599 4601
intro 4602
intro 4603
intro 4604
mp 2727 4586 4605
intro 4606
mp 2730 4575 4607
intro 4608
mp 2733 4552 4609
intro 4610
intro 4611
intro 4612
gen 4613
gen 4614
gen 4615
mp 2741 4532 4616
intro 4617
imp 2637 89
all 4619
imp 2805 995
imp 4621 89
imp 4622 89
all 4623
imp 4624 89
imp 1005 2820
imp 2814 4626
imp 4627 89
imp 4625 4628
imp 4629 89
imp 4630 89
imp 943 4631
imp 4632 89
imp 4633 89
imp 2774 4634
imp 4635 89
imp 4636 89
all 4637
imp 4638 89
imp 4639 89
all 4640
imp 4641 89
spec 1029 142 2906
spec 4642 127 4643
= 1801 1
* 127 0
mul0 127
law 4647
= 1801 1006
imp 2805 3380
imp 4650 89
imp 4651 89
all 4652
imp 4653 89
imp 3386 2820
imp 2814 4655
imp 4656 89
imp 4654 4657
imp 4658 89
imp 4659 89
imp 3378 4660
imp 4661 89
imp 4662 89
imp 2774 4663
imp 4664 89
imp 4665 89
all 4666
imp 4667 89
imp 4668 206
= 285 142
imp 4670 89
imp 2090 4257
imp 2003 4672
all 4673
imp 4674 89
imp 1308 4675
imp 4676 89
= 59 628
imp 4678 89
all 4679
imp 4680 89
imp 2090 3101
imp 4681 4682
all 4683
imp 4684 89
imp 1577 4685
imp 4686 89
= 621 1
imp 4688 89
imp 2902 206
all 4690
imp 4689 4691
imp 2669 4692
imp 2119 4693
spec 2681 285 2906
spec 4694 142 4695
mp 4687 4696 2906
mp 4677 4697 2906
mp 4671 4698 2906
spec 4669 1 4699
mp 2637 4700 2906
refl 370
law 4702
subst 4649 1 0 4701 4703
subst 4645 4646 0 4648 4704
= 3017 1357
imp 4706 89
all 4707
imp 4708 89
+ 1362 621
= 17 4710
imp 4711 89
all 4712
imp 4713 89
imp 4714 89
imp 4709 4715
imp 4716 89
imp 4717 89
imp 1354 4718
imp 4719 89
imp 4720 89
imp 265 4721
imp 4722 89
imp 4723 89
all 4724
imp 4725 89
imp 4726 89
all 4727
imp 4728 89
imp 2773 1409
imp 1351 2791
all 4731
all 4732
imp 4733 1371
imp 4734 89
imp 4735 89
imp 265 4736
imp 4737 89
imp 4738 89
all 4739
imp 4740 89
imp 4741 89
all 4742
imp 4743 89
imp 4744 1613
imp 4745 89
imp 4746 89
all 4747
imp 4748 89
imp 4749 2823
imp 4750 89
imp 4751 89
imp 1535 4752
imp 4753 89
imp 4754 89
imp 4730 4755
imp 4756 89
imp 4757 89
all 4758
imp 4759 89
= 17 1006
imp 4668 4761
imp 4760 4762
imp 4729 4763
imp 3013 1552
all 4765
all 4766
= 3053 3020
imp 4768 89
all 4769
imp 4770 89
+ 3025 628
= 17 4772
imp 4773 89
all 4774
imp 4775 89
imp 4776 89
imp 4771 4777
imp 4778 89
imp 4779 89
imp 4767 4780
imp 4781 89
imp 4782 89
imp 265 4783
imp 4784 89
imp 4785 89
all 4786
imp 4787 89
imp 4788 89
all 4789
imp 4790 89
imp 2873 3770
imp 4792 89
imp 4793 89
all 4794
imp 4795 89
imp 3776 2888
imp 2882 4797
imp 4798 89
imp 4796 4799
imp 4800 89
imp 4801 89
imp 3894 4802
imp 4803 89
imp 4804 89
imp 2842 4805
imp 4806 89
imp 4807 89
all 4808
imp 4809 89
= 5 1342
imp 4810 4811
imp 3351 4812
imp 4791 4813
all 4814
imp 3049 2145
all 4816
all 4817
= 2575 3056
imp 4819 89
all 4820
imp 4821 89
+ 3061 285
= 17 4823
imp 4824 89
all 4825
imp 4826 89
imp 4827 89
imp 4822 4828
imp 4829 89
imp 4830 89
imp 4818 4831
imp 4832 89
imp 4833 89
imp 265 4834
imp 4835 89
imp 4836 89
all 4837
imp 4838 89
imp 4839 89
all 4840
imp 4841 89
imp 2935 942
imp 1256 2953
all 4844
all 4845
imp 4846 1426
imp 4847 89
imp 4848 89
imp 265 4849
imp 4850 89
imp 4851 89
all 4852
imp 4853 89
imp 4854 89
all 4855
imp 4856 89
imp 4857 2601
imp 4858 89
imp 4859 89
all 4860
imp 4861 89
imp 1446 2982
imp 2976 4863
imp 4864 89
imp 4862 4865
imp 4866 89
imp 4867 89
imp 1410 4868
imp 4869 89
imp 4870 89
imp 4843 4871
imp 4872 89
imp 4873 89
all 4874
imp 4875 89
imp 3856 940
imp 2967 3873
imp 4878 89
imp 4879 89
all 4880
imp 4881 89
imp 3879 2982
imp 2976 4883
imp 4884 89
imp 4882 4885
imp 4886 89
imp 4887 89
imp 4877 4888
imp 4889 89
imp 4890 89
imp 2936 4891
imp 4892 89
imp 4893 89
all 4894
imp 4895 89
= 5 1579
imp 4896 4897
imp 4876 4898
imp 4842 4899
all 4900
all 4901
imp 1256 2791
all 4903
all 4904
imp 4905 2588
imp 4906 89
imp 4907 89
imp 265 4908
imp 4909 89
imp 4910 89
all 4911
imp 4912 89
imp 4913 89
all 4914
imp 4915 89
imp 3768 2601
imp 4917 89
imp 4918 89
all 4919
imp 4920 89
imp 1446 3190
imp 3184 4922
imp 4923 89
imp 4921 4924
imp 4925 89
imp 4926 89
imp 1410 4927
imp 4928 89
imp 4929 89
imp 3752 4930
imp 4931 89
imp 4932 89
all 4933
imp 4934 89
imp 3961 940
imp 3175 3978
imp 4937 89
imp 4938 89
all 4939
imp 4940 89
imp 3984 3190
imp 3184 4942
imp 4943 89
imp 4941 4944
imp 4945 89
imp 4946 89
imp 4936 4947
imp 4948 89
imp 4949 89
imp 3144 4950
imp 4951 89
imp 4952 89
all 4953
imp 4954 89
imp 4955 2638
imp 4935 4956
imp 4916 4957
all 4958
all 4959
all 4960
imp 2119 4961
imp 3871 2601
imp 4963 89
imp 4964 89
all 4965
imp 4966 89
imp 1446 3270
imp 3264 4968
imp 4969 89
imp 4967 4970
imp 4971 89
imp 4972 89
imp 1410 4973
imp 4974 89
imp 4975 89
imp 3855 4976
imp 4977 89
imp 4978 89
all 4979
imp 4980 89
imp 3255 2327
imp 4982 89
imp 4983 89
all 4984
imp 4985 89
imp 2121 3270
imp 3264 4987
imp 4988 89
imp 4986 4989
imp 4990 89
imp 4991 89
imp 2621 4992
imp 4993 89
imp 4994 89
imp 3224 4995
imp 4996 89
imp 4997 89
all 4998
imp 4999 89
imp 5000 2638
imp 4981 5001
imp 2599 5002
all 5003
all 5004
all 5005
imp 3454 5006
all 5007
spec 2647 285 2906
spec 5008 142 5009
spec 4962 127 5010
mp 4687 5011 2906
spec 4902 17 5012
spec 4815 5 5013
spec 4764 1 5014
mp 2599 5015 2906
mp 2620 5016 2906
mp 2637 5017 2906
subst 1910 370 0 4705 5018
mp 940 2906 5019
intro 5020
gen 5021
mp 4620 4644 5022
intro 5023
dne 5024
intro 5025
intro 5026
gen 5027
gen 5028
intro 5029
intro 5030
intro 5031
gen 5032
gen 5033
gen 5034
mp 2712 4618 5035
intro 5036
imp 2761 206
all 5038
imp 1507 5039
spec 2400 5 2906
spec 5040 1 5041
imp 1043 1910
imp 1910 1043
imp 5044 89
imp 5043 5045
imp 5046 89
imp 2669 5047
imp 2096 5048
spec 2676 5 2906
spec 5049 1 5050
mp 2658 5051 2906
mp 2669 5052 2906
mp 2670 2906 2906
intro 5054
intro 5055
mp 2672 5053 5056
intro 5057
dne 5058
mp 1039 5059 2906
mp 119 2906 5060
intro 5061
mp 2396 5042 5062
intro 5063
intro 5064
intro 5065
gen 5066
gen 5067
mp 2682 5037 5068
intro 5069
= 5 51
imp 5071 89
mp 2666 2906 2906
intro 5073
intro 5074
mp 2668 2906 5075
intro 5076
dne 5077
spec 2665 5 5078
mp 1039 5079 2906
= 51 5
spec 4591 5 4592
mp 2652 2906 2906
intro 5083
intro 5084
mp 2657 2906 5085
intro 5086
dne 5087
mp 2652 5082 5088
refl 5
law 5090
subst 1647 5 51 2906 5091
mp 5081 5089 5092
intro 5093
mp 5072 5080 5094
intro 5095
mp 2670 2906 5096
spec 92 5 2906
subst 1043 5 1 2906 5098
intro 5099
mp 2036 5097 5100
intro 5101
intro 5102
intro 5103
gen 5104
gen 5105
mp 2677 5070 5106
intro 5107
= 1 1801
imp 2834 5109
imp 4729 5110
= 323 3020
imp 5112 89
all 5113
imp 5114 89
+ 3025 142
= 17 5116
imp 5117 89
all 5118
imp 5119 89
imp 5120 89
imp 5115 5121
imp 5122 89
imp 5123 89
imp 4767 5124
imp 5125 89
imp 5126 89
imp 265 5127
imp 5128 89
imp 5129 89
all 5130
imp 5131 89
imp 5132 89
all 5133
imp 5134 89
* 285 17
= 1 5136
imp 2902 5137
imp 5135 5138
all 5139
imp 2350 1174
imp 5141 89
imp 5142 89
imp 265 5143
imp 5144 89
imp 5145 89
all 5146
imp 5147 89
imp 5148 89
all 5149
imp 5150 89
imp 2996 2564
imp 5151 5152
all 5153
all 5154
imp 2794 1174
imp 5156 89
imp 5157 89
imp 265 5158
imp 5159 89
imp 5160 89
all 5161
imp 5162 89
imp 5163 89
all 5164
imp 5165 89
imp 3204 2564
imp 5166 5167
all 5168
all 5169
all 5170
imp 4668 5171
imp 2119 5172
imp 3284 2564
imp 2544 5174
all 5175
all 5176
all 5177
imp 2902 5178
imp 3454 5179
all 5180
spec 2573 285 2906
spec 5181 142 5182
spec 5173 1 5183
mp 4687 5184 2906
mp 2637 5185 2906
spec 5155 127 5186
spec 5140 17 5187
spec 5111 5 5188
mp 2599 5189 2906
mp 2620 5190 2906
intro 5191
intro 5192
intro 5193
gen 5194
gen 5195
gen 5196
intro 5197
gen 5198
gen 5199
gen 5200
mp 2648 5108 5201
intro 5202
imp 2455 963
all 5204
all 5205
= 323 2461
imp 5207 89
all 5208
imp 5209 89
+ 2466 142
= 17 5211
imp 5212 89
all 5213
imp 5214 89
imp 5215 89
imp 5210 5216
imp 5217 89
imp 5218 89
imp 5206 5219
imp 5220 89
imp 5221 89
imp 265 5222
imp 5223 89
imp 5224 89
all 5225
imp 5226 89
imp 5227 89
all 5228
imp 5229 89
= 1 270
imp 2563 5231
imp 5230 5232
all 5233
all 5234
imp 2568 5235
all 5236
imp 269 1135
all 5238
all 5239
= 323 252
imp 5241 89
all 5242
imp 5243 89
+ 257 142
= 17 5245
imp 5246 89
all 5247
imp 5248 89
imp 5249 89
imp 5244 5250
imp 5251 89
imp 5252 89
imp 5240 5253
imp 5254 89
imp 5255 89
imp 265 5256
imp 5257 89
imp 5258 89
all 5259
imp 5260 89
imp 5261 89
all 5262
imp 5263 89
* 0 17
= 1 5265
imp 2702 5266
imp 5264 5267
all 5268
all 5269
ind 2568
* 0 127
= 1 5272
spec 49 17 2906
refl 5265
law 5275
subst 5273 5265 0 5274 5276
imp 1611 2428
imp 5278 89
imp 5279 89
all 5280
imp 5281 89
imp 2434 1623
imp 1577 5283
imp 5284 89
imp 5282 5285
imp 5286 89
imp 5287 89
imp 2426 5288
imp 5289 89
imp 5290 89
imp 1596 5291
imp 5292 89
imp 5293 89
all 5294
imp 5295 89
imp 2361 2428
imp 5297 89
imp 5298 89
all 5299
imp 5300 89
imp 2434 2209
imp 2108 5302
imp 5303 89
imp 5301 5304
imp 5305 89
imp 5306 89
imp 2426 5307
imp 5308 89
imp 5309 89
imp 2347 5310
imp 5311 89
imp 5312 89
all 5313
imp 5314 89
imp 5315 206
spec 2450 142 2906
spec 5316 1 5317
= 64 17
imp 5319 89
imp 2199 5320
imp 5321 89
imp 5322 89
all 5323
imp 5324 89
imp 2302 2209
imp 2108 5326
imp 5327 89
imp 5325 5328
imp 5329 89
imp 5330 89
imp 4369 5331
imp 5332 89
imp 5333 89
imp 2184 5334
imp 5335 89
imp 5336 89
all 5337
imp 5338 89
imp 269 963
all 5340
all 5341
imp 5342 1080
imp 5343 89
imp 5344 89
imp 265 5345
imp 5346 89
imp 5347 89
all 5348
imp 5349 89
imp 5350 89
all 5351
imp 5352 89
imp 5353 1092
spec 1094 127 2906
spec 5354 5 5355
mp 5264 5356 2906
subst 5339 5 51 5357 2906
mp 5296 5318 5358
subst 119 0 5265 5277 5359
intro 5360
intro 5361
gen 5362
gen 5363
mp 5270 5271 5364
imp 1437 89
all 5366
imp 787 1552
all 5368
all 5369
imp 5370 881
imp 5371 89
imp 5372 89
imp 265 5373
imp 5374 89
imp 5375 89
all 5376
imp 5377 89
imp 5378 89
all 5379
imp 5380 89
imp 5381 89
all 5382
imp 5383 89
spec 1034 142 2906
spec 5384 17 5385
= 5 536
spec 2999 1 3000
* 322 285
= 17 5389
+ 1 285
+ 5 621
= 5392 1
* 142 285
+ 5394 285
* 667 621
= 1 5396
= 5396 1
+ 51 142
* 5399 285
+ 51 285
* 5401 621
= 5402 1
+ 285 5394
+ 1 621
= 1528 5405
spec 15 285 2906
spec 5406 5394 5407
* 51 285
+ 5409 5394
* 51 621
* 285 621
+ 5411 5412
+ 1 5412
= 5413 5414
spec 56 285 2906
refl 5410
law 5417
subst 5415 5409 285 5416 5418
* 5401 1
+ 55 1342
= 5420 5421
+ 51 5
* 5423 1
+ 55 59
= 5424 5425
all 5426
spec 80 51 2906
spec 5427 142 5428
spec 5422 285 5429
subst 5403 5410 5404 5419 5430
subst 5403 5404 5395 5408 5431
* 1 621
= 5396 5433
= 667 1
+ 142 51
= 1403 5391
spec 15 142 2906
spec 5437 51 5438
+ 285 51
= 1 5440
= 5440 1
+ 142 0
s 5443
+ 285 0
s 5445
= 5446 208
add0 142
law 5448
refl 5444
law 5450
subst 5447 5443 142 5449 5451
addS 142 0
law 5453
subst 5442 5444 322 5452 5454
refl 5436
law 5456
subst 5441 5436 322 5455 5457
subst 5435 5436 5399 5439 5458
refl 5389
law 5460
subst 5434 322 5399 5459 5461
subst 5398 5400 5395 5432 5462
subst 5397 5389 5395 5463 5461
= 5392 5405
= 323 1357
imp 5466 89
all 5467
imp 5468 89
+ 1362 142
= 17 5470
imp 5471 89
all 5472
imp 5473 89
imp 5474 89
imp 5469 5475
imp 5476 89
imp 5477 89
imp 1555 5478
imp 5479 89
imp 5480 89
imp 265 5481
imp 5482 89
imp 5483 89
all 5484
imp 5485 89
imp 5486 89
all 5487
imp 5488 89
= 2575 3020
imp 5490 89
all 5491
imp 5492 89
+ 3025 285
= 17 5494
imp 5495 89
all 5496
imp 5497 89
imp 5498 89
imp 5493 5499
imp 5500 89
imp 5501 89
imp 3016 5502
imp 5503 89
imp 5504 89
imp 265 5505
imp 5506 89
imp 5507 89
all 5508
imp 5509 89
imp 5510 89
all 5511
imp 5512 89
imp 2967 2601
imp 5514 89
imp 5515 89
all 5516
imp 5517 89
imp 5518 4865
imp 5519 89
imp 5520 89
imp 4347 5521
imp 5522 89
imp 5523 89
imp 2936 5524
imp 5525 89
imp 5526 89
all 5527
imp 5528 89
= 1 5412
imp 5529 5530
imp 5513 5531
= 323 3056
imp 5533 89
all 5534
imp 5535 89
+ 3061 142
= 17 5537
imp 5538 89
all 5539
imp 5540 89
imp 5541 89
imp 5536 5542
imp 5543 89
imp 5544 89
imp 3052 5545
imp 5546 89
imp 5547 89
imp 265 5548
imp 5549 89
imp 5550 89
all 5551
imp 5552 89
imp 5553 89
all 5554
imp 5555 89
* 621 628
= 1 5557
imp 3204 5558
imp 5556 5559
all 5560
spec 5561 5 2906
spec 5532 1 5562
mp 5489 5563 2906
mp 2902 5564 2906
refl 5391
law 5566
subst 5465 1 5394 5565 5567
subst 5393 5395 5389 5464 5568
imp 2841 3377
imp 3753 3377
imp 4208 3770
imp 5572 89
imp 5573 89
all 5574
imp 5575 89
imp 5576 4799
imp 5577 89
imp 5578 89
imp 5571 5579
imp 5580 89
imp 5581 89
imp 5570 5582
imp 5583 89
imp 5584 89
all 5585
imp 5586 89
* 17 628
= 5588 0
imp 5589 1409
* 127 794
= 64 5591
imp 5592 89
imp 3590 5593
imp 5594 89
imp 5595 89
all 5596
imp 5597 89
imp 5589 89
imp 5599 2888
imp 2882 5600
imp 5601 89
imp 5598 5602
imp 5603 89
imp 5604 89
imp 5590 5605
imp 5606 89
imp 5607 89
imp 3576 5608
imp 5609 89
imp 5610 89
all 5611
imp 5612 89
= 5591 0
imp 5614 1534
* 142 827
= 64 5616
imp 5617 89
imp 3639 5618
imp 5619 89
imp 5620 89
all 5621
imp 5622 89
imp 5614 89
imp 5624 2982
imp 2976 5625
imp 5626 89
imp 5623 5627
imp 5628 89
imp 5629 89
imp 5615 5630
imp 5631 89
imp 5632 89
imp 3610 5633
imp 5634 89
imp 5635 89
all 5636
imp 5637 89
= 127 8
imp 4896 5639
imp 4876 5640
imp 5638 5641
= 5616 0
imp 5643 2120
* 285 1309
= 64 5645
imp 5646 89
imp 3728 5647
imp 5648 89
imp 5649 89
all 5650
imp 5651 89
imp 5643 89
imp 5653 3190
imp 3184 5654
imp 5655 89
imp 5652 5656
imp 5657 89
imp 5658 89
imp 5644 5659
imp 5660 89
imp 5661 89
imp 3699 5662
imp 5663 89
imp 5664 89
all 5665
imp 5666 89
imp 3768 1613
imp 5668 89
imp 5669 89
all 5670
imp 5671 89
imp 1578 3190
imp 3184 5673
imp 5674 89
imp 5672 5675
imp 5676 89
imp 5677 89
imp 2185 5678
imp 5679 89
imp 5680 89
imp 3752 5681
imp 5682 89
imp 5683 89
all 5684
imp 5685 89
imp 4955 3810
imp 5686 5687
imp 5667 5688
all 5689
= 5645 0
imp 5691 1409
* 621 1536
= 64 5693
imp 5694 89
imp 3831 5695
imp 5696 89
imp 5697 89
all 5698
imp 5699 89
imp 5691 89
imp 5701 3270
imp 3264 5702
imp 5703 89
imp 5700 5704
imp 5705 89
imp 5706 89
imp 5692 5707
imp 5708 89
imp 5709 89
imp 3815 5710
imp 5711 89
imp 5712 89
all 5713
imp 5714 89
imp 3871 2327
imp 5716 89
imp 5717 89
all 5718
imp 5719 89
imp 5720 4989
imp 5721 89
imp 5722 89
imp 2325 5723
imp 5724 89
imp 5725 89
imp 3855 5726
imp 5727 89
imp 5728 89
all 5729
imp 5730 89
= 1309 0
imp 5732 940
= 64 1536
imp 5734 89
imp 3255 5735
imp 5736 89
imp 5737 89
all 5738
imp 5739 89
imp 5732 89
imp 5741 3270
imp 3264 5742
imp 5743 89
imp 5740 5744
imp 5745 89
imp 5746 89
imp 5733 5747
imp 5748 89
imp 5749 89
imp 3224 5750
imp 5751 89
imp 5752 89
all 5753
imp 5754 89
imp 5755 2378
imp 5731 5756
imp 5715 5757
all 5758
all 5759
* 621 142
= 5761 0
imp 5762 1409
* 628 285
= 64 5764
imp 5765 89
imp 3936 5766
imp 5767 89
imp 5768 89
all 5769
imp 5770 89
imp 5762 89
imp 5772 3539
imp 3533 5773
imp 5774 89
imp 5771 5775
imp 5776 89
imp 5777 89
imp 5763 5778
imp 5779 89
imp 5780 89
imp 3919 5781
imp 5782 89
imp 5783 89
all 5784
imp 5785 89
imp 3377 942
imp 3976 3380
imp 5788 89
imp 5789 89
all 5790
imp 5791 89
imp 3386 3539
imp 3533 5793
imp 5794 89
imp 5792 5795
imp 5796 89
imp 5797 89
imp 5787 5798
imp 5799 89
imp 5800 89
imp 3960 5801
imp 5802 89
imp 5803 89
all 5804
imp 5805 89
imp 5806 4018
imp 5786 5807
all 5808
all 5809
all 5810
imp 207 5811
imp 1005 5812
imp 3453 5813
spec 4170 5 4171
spec 5814 621 5815
mp 3454 5816 2906
= 0 5
spec 4182 5 4183
imp 3016 3628
imp 5820 89
imp 5821 89
imp 265 5822
imp 5823 89
imp 5824 89
all 5825
imp 5826 89
imp 5827 89
all 5828
imp 5829 89
imp 5830 361
imp 787 2791
all 5832
all 5833
imp 5834 881
imp 5835 89
imp 5836 89
imp 265 5837
imp 5838 89
imp 5839 89
all 5840
imp 5841 89
imp 5842 89
all 5843
imp 5844 89
imp 5845 361
all 5846
= 328 628
imp 5848 89
all 5849
imp 5850 89
spec 2394 621 2906
= 0 621
imp 5853 89
= 2 628
imp 5855 89
all 5856
imp 5857 89
imp 4181 361
imp 112 5859
spec 225 0 2906
spec 5860 621 5861
spec 112 621 2906
mp 5858 5862 5863
refl 0
law 5865
subst 206 0 621 2906 5866
mp 3377 2906 5867
intro 5868
mp 5854 5864 5869
mp 5851 5852 5870
spec 5847 142 5871
spec 5831 5 5872
mp 5489 5873 2906
mp 332 5819 5874
subst 1647 5 0 2906 5091
mp 5818 5875 5876
intro 5877
mp 2302 5817 5878
mp 3386 5879 2906
spec 5760 17 5880
spec 5690 1 5881
spec 5642 285 5882
imp 940 1534
imp 3639 5320
imp 5885 89
imp 5886 89
all 5887
imp 5888 89
imp 2302 2982
imp 2976 5890
imp 5891 89
imp 5889 5892
imp 5893 89
imp 5894 89
imp 5884 5895
imp 5896 89
imp 5897 89
imp 3610 5898
imp 5899 89
imp 5900 89
all 5901
imp 5902 89
= 184 3054
imp 5904 89
all 5905
imp 5906 89
imp 5907 1552
all 5908
all 5909
s 1355
* 5911 5
s 5912
= 3017 5913
imp 5914 89
all 5915
imp 5916 89
* 1 5913
+ 5918 621
= 17 5919
imp 5920 89
all 5921
imp 5922 89
imp 5923 89
imp 5917 5924
imp 5925 89
imp 5926 89
imp 5910 5927
imp 5928 89
imp 5929 89
imp 265 5930
imp 5931 89
imp 5932 89
all 5933
imp 5934 89
imp 5935 89
all 5936
imp 5937 89
= 184 3111
imp 5939 89
all 5940
imp 5941 89
imp 5942 2145
all 5943
all 5944
s 3018
* 5946 5
s 5947
= 769 5948
imp 5949 89
all 5950
imp 5951 89
* 1 5948
+ 5953 127
= 17 5954
imp 5955 89
all 5956
imp 5957 89
imp 5958 89
imp 5952 5959
imp 5960 89
imp 5961 89
imp 5945 5962
imp 5963 89
imp 5964 89
imp 265 5965
imp 5966 89
imp 5967 89
all 5968
imp 5969 89
imp 5970 89
all 5971
imp 5972 89
= 1 5588
imp 5973 5974
imp 5513 5975
= 184 3410
imp 5977 89
all 5978
imp 5979 89
imp 5980 2791
all 5981
all 5982
s 3054
* 5984 5
s 5985
= 769 5986
imp 5987 89
all 5988
imp 5989 89
* 1 5986
+ 5991 127
= 17 5992
imp 5993 89
all 5994
imp 5995 89
imp 5996 89
imp 5990 5997
imp 5998 89
imp 5999 89
imp 5983 6000
imp 6001 89
imp 6002 89
imp 265 6003
imp 6004 89
imp 6005 89
all 6006
imp 6007 89
imp 6008 89
all 6009
imp 6010 89
= 1 1120
imp 6011 6012
imp 5556 6013
all 6014
imp 2862 1174
imp 6016 89
imp 6017 89
imp 265 6018
imp 6019 89
imp 6020 89
all 6021
imp 6022 89
imp 6023 89
all 6024
imp 6025 89
imp 2455 2859
all 6027
all 6028
imp 6029 2475
imp 6030 89
imp 6031 89
imp 265 6032
imp 6033 89
imp 6034 89
all 6035
imp 6036 89
imp 6037 89
all 6038
imp 6039 89
= 1 948
imp 6040 6041
imp 6026 6042
all 6043
all 6044
spec 2493 621 2906
spec 6045 142 6046
spec 6015 5 6047
spec 5976 127 6048
mp 5489 6049 2906
mp 5938 6050 2906
subst 5903 127 1049 6051 2906
mp 5613 5883 6052
mp 2902 6053 2906
mp 5587 6054 2906
subst 3003 5391 5389 5569 6055
mp 5390 2906 6056
intro 6057
gen 6058
mp 2904 5388 6059
intro 6060
dne 6061
mp 5387 2906 6062
intro 6063
gen 6064
mp 5367 5386 6065
intro 6066
dne 6067
mp 5231 2906 6068
intro 6069
* 183 0
* 412 0
= 6072 417
imp 2126 1534
imp 1493 1534
imp 5830 1496
imp 6076 89
imp 6077 89
all 6078
imp 6079 89
imp 1506 2209
imp 2108 6081
imp 6082 89
imp 6080 6083
imp 6084 89
imp 6085 89
imp 6075 6086
imp 6087 89
imp 6088 89
imp 6074 6089
imp 6090 89
imp 6091 89
all 6092
imp 6093 89
imp 2805 1496
imp 6095 89
imp 6096 89
all 6097
imp 6098 89
imp 1506 2820
imp 2814 6100
imp 6101 89
imp 6099 6102
imp 6103 89
imp 6104 89
imp 1494 6105
imp 6106 89
imp 6107 89
imp 2774 6108
imp 6109 89
imp 6110 89
all 6111
imp 6112 89
imp 6113 206
spec 2499 285 2906
spec 6114 127 6115
imp 2773 2120
imp 940 2120
imp 4276 5320
imp 6119 89
imp 6120 89
all 6121
imp 6122 89
imp 2302 2820
imp 2814 6124
imp 6125 89
imp 6123 6126
imp 6127 89
imp 6128 89
imp 6118 6129
imp 6130 89
imp 6131 89
imp 6117 6132
imp 6133 89
imp 6134 89
all 6135
imp 6136 89
subst 6137 142 0 2906 2906
mp 6094 6116 6138
subst 4307 127 0 6139 4309
refl 6071
law 6141
subst 6073 0 127 6140 6142
= 1 6072
= 6072 1
+ 51 17
* 6146 0
mul0 6146
law 6148
* 1 0
= 6072 6150
= 412 1
+ 17 51
+ 1 127
= 128 6154
spec 15 17 2906
spec 6155 51 6156
+ 127 51
= 1 6158
= 6158 1
+ 17 0
s 6161
+ 127 0
s 6163
= 6164 208
add0 17
law 6166
refl 6162
law 6168
subst 6165 6161 17 6167 6169
addS 17 0
law 6171
subst 6160 6162 183 6170 6172
refl 6153
law 6174
subst 6159 6153 183 6173 6175
subst 6152 6153 6146 6157 6176
subst 6151 183 6146 6177 6142
subst 6145 6147 0 6149 6178
subst 6144 6071 0 6179 6142
subst 4180 6071 270 6143 6180
imp 2361 1496
imp 6182 89
imp 6183 89
all 6184
imp 6185 89
imp 6186 6083
imp 6187 89
imp 6188 89
imp 1494 6189
imp 6190 89
imp 6191 89
imp 2347 6192
imp 6193 89
imp 6194 89
all 6195
imp 6196 89
spec 6114 1 6115
imp 2773 942
imp 4905 1426
imp 6200 89
imp 6201 89
imp 265 6202
imp 6203 89
imp 6204 89
all 6205
imp 6206 89
imp 6207 89
all 6208
imp 6209 89
imp 6210 5320
imp 6211 89
imp 6212 89
all 6213
imp 6214 89
imp 6215 6126
imp 6216 89
imp 6217 89
imp 4369 6218
imp 6219 89
imp 6220 89
imp 6199 6221
imp 6222 89
imp 6223 89
all 6224
imp 6225 89
imp 2455 2516
all 6227
all 6228
imp 6229 5219
imp 6230 89
imp 6231 89
imp 265 6232
imp 6233 89
imp 6234 89
all 6235
imp 6236 89
imp 6237 89
all 6238
imp 6239 89
= 184 3018
imp 6241 89
all 6242
imp 6243 89
imp 6244 2516
all 6245
all 6246
s 893
* 6248 5
s 6249
= 769 6250
imp 6251 89
all 6252
imp 6253 89
* 1 6250
+ 6255 127
= 17 6256
imp 6257 89
all 6258
imp 6259 89
imp 6260 89
imp 6254 6261
imp 6262 89
imp 6263 89
imp 6247 6264
imp 6265 89
imp 6266 89
imp 265 6267
imp 6268 89
imp 6269 89
all 6270
imp 6271 89
imp 6272 89
all 6273
imp 6274 89
imp 6275 206
spec 2532 17 2906
spec 6276 5 6277
imp 6244 305
all 6279
all 6280
= 2575 6250
imp 6282 89
all 6283
imp 6284 89
+ 6255 285
= 17 6286
imp 6287 89
all 6288
imp 6289 89
imp 6290 89
imp 6285 6291
imp 6292 89
imp 6293 89
imp 6281 6294
imp 6295 89
imp 6296 89
imp 265 6297
imp 6298 89
imp 6299 89
all 6300
imp 6301 89
imp 6302 89
all 6303
imp 6304 89
subst 6305 142 0 2906 2906
mp 6240 6278 6306
subst 6226 5 0 6307 2906
mp 6197 6198 6308
subst 119 0 270 6181 6309
mp 5231 2906 6310
intro 6311
mp 1578 6070 6312
intro 6313
dne 6314
intro 6315
intro 6316
gen 6317
gen 6318
intro 6319
gen 6320
mp 5237 5365 6321
intro 6322
intro 6323
gen 6324
gen 6325
gen 6326
mp 2574 5203 6327
intro 6328
imp 947 2516
all 6330
all 6331
imp 6332 982
imp 6333 89
imp 6334 89
imp 265 6335
imp 6336 89
imp 6337 89
all 6338
imp 6339 89
imp 6340 89
all 6341
imp 6342 89
= 5 6150
imp 6344 89
imp 6343 6345
imp 6346 89
imp 6347 89
all 6348
imp 6229 2475
imp 6350 89
imp 6351 89
imp 265 6352
imp 6353 89
imp 6354 89
all 6355
imp 6356 89
imp 6357 89
all 6358
imp 6359 89
imp 1256 2516
all 6361
all 6362
imp 6363 1426
imp 6364 89
imp 6365 89
imp 265 6366
imp 6367 89
imp 6368 89
all 6369
imp 6370 89
imp 6371 89
all 6372
imp 6373 89
imp 6374 6345
imp 6375 89
imp 6376 89
all 6377
imp 6378 89
imp 6360 6379
imp 6349 89
imp 2530 6381
all 6382
spec 1160 0 2906
spec 6383 5 6384
spec 6380 1 6385
mp 2530 6386 2906
mul0 1
law 6388
subst 1910 6150 0 6389 2906
intro 6390
mp 6344 2906 2906
intro 6392
intro 6393
mp 6346 2906 6394
intro 6395
dne 6396
mp 6344 6391 6397
intro 6398
mp 6343 2906 2906
intro 6400
intro 6401
mp 6346 2906 6402
intro 6403
dne 6404
mp 6343 6399 6405
intro 6406
mp 6347 6407 2906
mp 940 2906 6408
intro 6409
gen 6410
mp 6349 6387 6411
intro 6412
dne 6413
intro 6414
gen 6415
gen 6416
mp 2533 6329 6417
intro 6418
imp 1493 942
imp 4380 1496
imp 6421 89
imp 6422 89
all 6423
imp 6424 89
imp 1506 1011
imp 1004 6426
imp 6427 89
imp 6425 6428
imp 6429 89
imp 6430 89
imp 6420 6431
imp 6432 89
imp 6433 89
imp 4368 6434
imp 6435 89
imp 6436 942
imp 1339 1496
imp 6438 89
imp 6439 89
all 6440
imp 6441 89
imp 1506 1347
imp 1308 6443
imp 6444 89
imp 6442 6445
imp 6446 89
imp 6447 89
imp 1494 6448
imp 6449 89
imp 6450 89
imp 2742 6451
imp 6452 89
imp 6453 940
all 6454
spec 1521 17 2906
spec 6455 5 6456
spec 6437 1 6457
mp 1518 6458 2906
mp 940 2906 6459
intro 6460
gen 6461
mp 2496 2906 6462
intro 6463
dne 6464
intro 6465
gen 6466
gen 6467
mp 2500 6419 6468
intro 6469
* 142 621
s 6471
+ 6472 1
= 6473 2461
imp 6474 89
all 6475
imp 6476 89
+ 2466 6471
= 17 6478
imp 6479 89
all 6480
imp 6481 89
imp 6482 89
imp 6477 6483
imp 6484 89
imp 6485 89
imp 2458 6486
imp 6487 89
imp 6488 89
imp 265 6489
imp 6490 89
imp 6491 89
all 6492
imp 6493 89
imp 6494 89
all 6495
imp 6496 89
imp 6244 963
all 6498
all 6499
= 323 6250
imp 6501 89
all 6502
imp 6503 89
+ 6255 142
= 17 6505
imp 6506 89
all 6507
imp 6508 89
imp 6509 89
imp 6504 6510
imp 6511 89
imp 6512 89
imp 6500 6513
imp 6514 89
imp 6515 89
imp 265 6516
imp 6517 89
imp 6518 89
all 6519
imp 6520 89
imp 6521 89
all 6522
imp 6523 89
imp 6500 6264
imp 6525 89
imp 6526 89
imp 265 6527
imp 6528 89
imp 6529 89
all 6530
imp 6531 89
imp 6532 89
all 6533
imp 6534 89
imp 6535 119
imp 6524 6536
imp 5907 1325
all 6538
all 6539
= 323 5913
imp 6541 89
all 6542
imp 6543 89
+ 5918 142
= 17 6545
imp 6546 89
all 6547
imp 6548 89
imp 6549 89
imp 6544 6550
imp 6551 89
imp 6552 89
imp 6540 6553
imp 6554 89
imp 6555 89
imp 265 6556
imp 6557 89
imp 6558 89
all 6559
imp 6560 89
imp 6561 89
all 6562
imp 6563 89
= 769 5913
imp 6565 89
all 6566
imp 6567 89
+ 5918 127
= 17 6569
imp 6570 89
all 6571
imp 6572 89
imp 6573 89
imp 6568 6574
imp 6575 89
imp 6576 89
imp 6540 6577
imp 6578 89
imp 6579 89
imp 265 6580
imp 6581 89
imp 6582 89
all 6583
imp 6584 89
imp 6585 89
all 6586
imp 6587 89
imp 6588 119
imp 6564 6589
all 6590
imp 1600 1174
imp 6592 89
imp 6593 89
imp 265 6594
imp 6595 89
imp 6596 89
all 6597
imp 6598 89
imp 6599 89
all 6600
imp 6601 89
imp 1611 119
imp 6602 6603
all 6604
all 6605
spec 1190 127 2906
spec 6606 183 6607
spec 6591 1 6608
spec 6537 2487 6609
mp 2486 6610 2906
* 127 628
s 6612
+ 6613 1
= 6614 6250
imp 6615 89
all 6616
imp 6617 89
+ 6255 6612
= 17 6619
imp 6620 89
all 6621
imp 6622 89
imp 6623 89
imp 6618 6624
imp 6625 89
imp 6626 89
imp 6500 6627
imp 6628 89
imp 6629 89
imp 265 6630
imp 6631 89
imp 6632 89
all 6633
imp 6634 89
imp 6635 89
all 6636
imp 6637 89
imp 4380 6638
imp 897 1325
all 6640
all 6641
s 5591
+ 6643 1
= 6644 906
imp 6645 89
all 6646
imp 6647 89
+ 911 5591
= 17 6649
imp 6650 89
all 6651
imp 6652 89
imp 6653 89
imp 6648 6654
imp 6655 89
imp 6656 89
imp 6642 6657
imp 6658 89
imp 6659 89
imp 265 6660
imp 6661 89
imp 6662 89
all 6663
imp 6664 89
imp 6665 89
all 6666
imp 6667 89
imp 4491 6668
all 6669
spec 934 127 2906
spec 6670 17 6671
spec 6639 5 6672
mp 1185 6673 2906
mp 6497 6611 6674
intro 6675
intro 6676
gen 6677
gen 6678
gen 6679
gen 6680
mp 2494 6470 6681
intro 6682
= 8 51
imp 6684 89
all 6685
imp 6686 89
imp 6687 89
imp 2049 89
spec 2400 1 2906
spec 2399 51 6690
spec 125 1 2906
spec 124 51 6692
spec 2416 1 2906
mp 2049 6694 2906
mp 1092 6693 6695
mp 6687 2906 6696
intro 6697
mp 6689 6691 6698
mp 2450 2906 6699
intro 6700
spec 2423 1 2906
spec 2422 51 6702
mp 6687 6703 2906
mp 2450 2906 6704
intro 6705
mp 6688 6701 6706
intro 6707
dne 6708
gen 6709
mp 2451 6683 6710
intro 6711
imp 1437 2601
imp 6713 89
imp 6714 89
all 6715
imp 6716 89
imp 1446 1347
imp 1308 6718
imp 6719 89
imp 6717 6720
imp 6721 89
imp 6722 89
imp 1410 6723
imp 6724 89
imp 6725 89
imp 1408 6726
imp 6727 89
imp 6728 1408
imp 1634 1596
all 6730
imp 2560 2347
all 6732
all 6733
spec 1526 127 2906
spec 6734 17 6735
spec 6731 5 6736
spec 6729 1 6737
mp 1022 6738 2906
mp 939 6739 2906
mp 940 2906 6740
intro 6741
gen 6742
mp 1024 2906 6743
intro 6744
dne 6745
intro 6746
gen 6747
intro 6748
gen 6749
gen 6750
mp 2424 6712 6751
intro 6752
spec 2414 1 2906
spec 2413 51 6754
mp 2049 6755 2906
spec 97 1 2906
mp 97 6756 6757
intro 6758
gen 6759
mp 2417 6753 6760
intro 6761
imp 393 1910
imp 136 6763
spec 229 5 2906
spec 6764 1 6765
imp 207 136
imp 1043 6767
spec 2404 5 2906
spec 6768 1 6769
mp 1039 6770 2906
mp 207 6771 2906
mp 123 6766 6772
spec 2404 1 2906
spec 2403 5 6774
mp 397 6775 2906
mp 2302 6776 2906
mp 219 6773 6777
mp 119 2906 6778
intro 6779
subst 119 0 5 5876 2906
intro 6781
= 48 17
imp 6783 89
all 6784
imp 6785 89
spec 2410 5 2906
subst 525 1 0 2906 2906
mp 6786 6787 6788
mp 940 6782 6789
subst 2663 1 5 6790 4567
mp 119 2906 6791
intro 6792
mp 207 6780 6793
intro 6794
dne 6795
mp 119 2906 6796
intro 6797
subst 1910 0 1 4568 2906
intro 6799
spec 2410 1 2906
subst 397 5 0 2906 2906
mp 2409 6801 6802
mp 206 6800 6803
mp 119 2906 6804
intro 6805
mp 2302 6798 6806
intro 6807
dne 6808
intro 6809
intro 6810
gen 6811
gen 6812
mp 2415 6762 6813
intro 6814
spec 49 1 2906
* 0 5
= 1 6817
refl 48
law 6819
subst 6818 48 5 2906 6820
subst 1910 48 0 6816 6821
mp 940 2906 6822
intro 6823
gen 6824
mp 2408 2906 6825
intro 6826
dne 6827
intro 6828
gen 6829
mp 2411 6815 6830
intro 6831
+ 163 1
= 6833 17
imp 6834 89
all 6835
imp 6836 89
= 128 163
imp 6838 89
all 6839
imp 6840 89
= 143 161
imp 6842 89
all 6843
imp 6844 89
= 162 5
imp 6846 89
all 6847
imp 6848 89
imp 6849 739
imp 6845 6850
= 1403 17
imp 6852 89
all 6853
imp 6854 89
= 1403 5
imp 6856 89
all 6857
imp 6858 89
imp 123 6859
imp 6855 6860
all 6861
spec 140 17 2906
spec 6862 70 6863
spec 6851 5 6864
= 143 1801
imp 6866 89
all 6867
imp 6868 89
imp 361 6869
spec 388 17 2906
spec 6870 1 6871
spec 5860 1 5861
spec 112 1 2906
mp 112 6873 6874
subst 206 0 1 2906 5866
mp 206 2906 6876
intro 6877
mp 4181 6875 6878
mp 361 6872 6879
mp 6841 6865 6880
= 163 1
imp 6882 6849
spec 125 70 2906
spec 6883 5 6884
mp 1036 6885 2906
mp 6837 6881 6886
intro 6887
* 17 0
mul0 17
law 6890
= 163 370
refl 70
law 6893
subst 6892 1 0 2906 6894
subst 6882 6889 0 6891 6895
= 1 163
subst 6897 70 5 2906 6894
subst 1910 70 0 6896 6898
mp 940 2906 6899
intro 6900
mp 207 6888 6901
mp 132 2906 6902
intro 6903
gen 6904
mp 1038 2906 6905
intro 6906
dne 6907
intro 6908
intro 6909
gen 6910
gen 6911
mp 2405 6832 6912
intro 6913
imp 939 1493
imp 942 1493
= 1150 127
imp 6917 89
imp 5353 6918
imp 6919 89
imp 6920 89
all 6921
imp 6922 89
imp 1827 89
imp 1005 6924
imp 1004 6925
imp 6926 89
imp 6923 6927
imp 6928 89
imp 6929 89
imp 6916 6930
imp 6931 89
imp 6932 89
imp 6915 6933
imp 6934 89
imp 1407 1493
imp 1409 1493
imp 269 1325
all 6938
all 6939
imp 6940 1080
imp 6941 89
imp 6942 89
imp 265 6943
imp 6944 89
imp 6945 89
all 6946
imp 6947 89
imp 6948 89
all 6949
imp 6950 89
imp 6951 2601
imp 6952 89
imp 6953 89
all 6954
imp 6955 89
imp 6956 6720
imp 6957 89
imp 6958 89
imp 6937 6959
imp 6960 89
imp 6961 89
imp 6936 6962
imp 6963 89
imp 6964 942
imp 1462 6965
imp 2120 1534
= 1150 621
imp 6968 89
imp 5830 6969
imp 6970 89
imp 6971 89
all 6972
imp 6973 89
= 2167 127
imp 6975 89
all 6976
imp 6977 89
imp 6978 89
imp 2121 6979
imp 2108 6980
imp 6981 89
imp 6974 6982
imp 6983 89
imp 6984 89
imp 6967 6985
imp 6986 89
imp 6987 89
imp 6074 6988
imp 6989 89
= 142 5
imp 2634 6991
imp 6990 6992
all 6993
all 6994
= 1150 628
imp 6996 89
imp 4744 6997
imp 6998 89
imp 6999 89
all 7000
imp 7001 89
= 2815 127
imp 7003 89
all 7004
imp 7005 89
imp 7006 89
imp 3386 7007
imp 2814 7008
imp 7009 89
imp 7002 7010
imp 7011 89
imp 7012 89
imp 3664 7013
imp 7014 89
imp 7015 89
imp 4730 7016
imp 7017 89
imp 4665 1635
imp 7018 7019
all 7020
all 7021
all 7022
imp 3590 1568
imp 7024 89
imp 7025 89
all 7026
imp 7027 89
= 2883 127
imp 7029 89
all 7030
imp 7031 89
imp 7032 89
imp 1578 7033
imp 2882 7034
imp 7035 89
imp 7028 7036
imp 7037 89
imp 7038 89
imp 1535 7039
imp 7040 89
imp 7041 89
imp 3576 7042
imp 7043 89
imp 2925 1635
imp 7044 7045
all 7046
all 7047
all 7048
all 7049
spec 1642 127 2906
spec 7050 17 7051
spec 7023 5 7052
spec 6995 1 7053
spec 1638 0 7054
spec 6966 17 7055
mp 1022 7056 2906
intro 5866
mp 6915 2906 7058
mp 6916 2906 7058
imp 5240 309
imp 7061 89
imp 7062 89
imp 265 7063
imp 7064 89
imp 7065 89
all 7066
imp 7067 89
imp 7068 89
all 7069
imp 7070 89
* 51 17
= 7072 17
imp 7073 89
imp 7071 7074
imp 7075 89
spec 6921 51 2906
spec 320 127 2906
mp 7071 2906 7078
spec 56 17 2906
mp 7073 7079 7080
intro 7081
mp 7076 7077 7082
intro 7083
mp 6923 2906 7084
intro 2906
intro 7086
mp 6926 7085 7087
intro 7088
mp 6929 7060 7089
intro 7090
mp 6932 7059 7091
intro 7092
mp 6935 7057 7093
mp 940 2906 7094
intro 7095
gen 7096
mp 1024 2906 7097
intro 7098
dne 7099
intro 7100
gen 7101
intro 7102
gen 7103
gen 7104
mp 2401 6914 7105
intro 7106
imp 1119 361
all 7108
imp 2392 7109
all 7110
imp 1091 361
all 7112
ind 2392
imp 269 877
all 7115
all 7116
imp 7117 1080
imp 7118 89
imp 7119 89
imp 265 7120
imp 7121 89
imp 7122 89
all 7123
imp 7124 89
imp 7125 89
all 7126
imp 7127 89
imp 7128 1092
spec 1094 5 2906
spec 7129 1 7130
mp 1091 7131 2906
subst 2663 1 51 7132 4567
spec 107 51 2906
subst 361 51 1 7133 7134
intro 7135
gen 7136
mp 7113 7114 7137
* 1 142
= 5 7139
imp 7140 89
imp 4380 7141
imp 7142 89
imp 7143 89
all 7144
imp 7145 89
imp 2486 7146
imp 897 963
all 7148
all 7149
imp 7150 1108
imp 7151 89
imp 7152 89
imp 265 7153
imp 7154 89
imp 7155 89
all 7156
imp 7157 89
imp 7158 89
all 7159
imp 7160 89
* 1 285
= 5 7162
imp 7163 89
imp 1339 7164
imp 7165 89
imp 7166 89
all 7167
imp 7168 89
imp 7161 7169
all 7170
spec 1160 17 2906
spec 7171 5 7172
spec 7147 1 7173
mp 1119 7174 2906
mp 1151 2906 2906
intro 7176
intro 7177
mp 1153 2906 7178
intro 7179
dne 7180
subst 1647 5 1150 7181 5091
spec 368 1 2906
spec 367 127 7183
imp 4380 361
spec 7185 1 2906
mp 1149 2906 2906
intro 7187
intro 7188
mp 1153 2906 7189
intro 7190
dne 7191
mp 1149 7186 7192
mp 361 7184 7193
mp 473 7194 2906
subst 361 1150 5 7182 7195
mp 332 2906 7196
intro 7197
gen 7198
mp 1156 7175 7199
intro 7200
dne 7201
intro 7202
gen 7203
intro 7204
gen 7205
mp 7111 7138 7206
intro 7207
gen 7208
mp 2395 7107 7209
intro 7210
= 127 18
imp 6210 2327
imp 7213 89
imp 7214 89
all 7215
imp 7216 89
imp 7217 4429
imp 7218 89
imp 7219 89
imp 2325 7220
imp 7221 89
imp 7222 89
imp 6199 7223
imp 7224 89
imp 7225 89
all 7226
= 142 2221
imp 2841 2120
imp 3049 2859
all 7230
all 7231
imp 7232 3717
imp 7233 89
imp 7234 89
imp 265 7235
imp 7236 89
imp 7237 89
all 7238
imp 7239 89
imp 7240 89
all 7241
imp 7242 89
imp 7243 3731
imp 7244 89
imp 7245 89
all 7246
imp 7247 89
imp 3737 2888
imp 2882 7249
imp 7250 89
imp 7248 7251
imp 7252 89
imp 7253 89
imp 3701 7254
imp 7255 89
imp 7256 89
imp 7229 7257
imp 7258 89
imp 7259 89
all 7260
imp 7261 89
imp 3816 940
imp 2967 3834
imp 7264 89
imp 7265 89
all 7266
imp 7267 89
imp 3840 2982
imp 2976 7269
imp 7270 89
imp 7268 7271
imp 7272 89
imp 7273 89
imp 7263 7274
imp 7275 89
imp 7276 89
imp 2936 7277
imp 7278 89
imp 7279 89
all 7280
imp 7281 89
+ 142 127
= 1 7283
imp 7282 7284
imp 2773 2222
imp 3611 2222
imp 2231 2791
all 7288
all 7289
imp 7290 2252
imp 7291 89
imp 7292 89
imp 265 7293
imp 7294 89
imp 7295 89
all 7296
imp 7297 89
imp 7298 89
all 7299
imp 7300 89
= 2264 3640
imp 7302 89
imp 7301 7303
imp 7304 89
imp 7305 89
all 7306
imp 7307 89
= 2815 69
imp 7309 89
all 7310
imp 7311 89
imp 7312 89
imp 3648 7313
imp 2814 7314
imp 7315 89
imp 7308 7316
imp 7317 89
imp 7318 89
imp 7287 7319
imp 7320 89
imp 7321 89
imp 7286 7322
imp 7323 89
= 7283 0
imp 2841 7325
imp 3700 7325
+ 1309 827
= 184 7328
imp 7329 89
all 7330
imp 7331 89
imp 7332 2859
all 7333
all 7334
+ 794 628
s 7336
* 7337 5
s 7338
= 769 7339
imp 7340 89
all 7341
imp 7342 89
* 1 7339
+ 7344 127
= 17 7345
imp 7346 89
all 7347
imp 7348 89
imp 7349 89
imp 7343 7350
imp 7351 89
imp 7352 89
imp 7335 7353
imp 7354 89
imp 7355 89
imp 265 7356
imp 7357 89
imp 7358 89
all 7359
imp 7360 89
imp 7361 89
all 7362
imp 7363 89
imp 7364 3731
imp 7365 89
imp 7366 89
all 7367
imp 7368 89
imp 7369 7251
imp 7370 89
imp 7371 89
imp 7327 7372
imp 7373 89
imp 7374 89
imp 7326 7375
imp 7376 89
= 3832 0
imp 7378 940
* 1309 827
= 64 7380
imp 7381 89
imp 3175 7382
imp 7383 89
imp 7384 89
all 7385
imp 7386 89
imp 7378 89
imp 7388 3190
imp 3184 7389
imp 7390 89
imp 7387 7391
imp 7392 89
imp 7393 89
imp 7379 7394
imp 7395 89
imp 7396 89
imp 3144 7397
imp 7398 89
imp 7399 89
all 7400
imp 7401 89
+ 285 142
= 1 7403
imp 7402 7404
all 7405
imp 7377 7406
= 7380 0
imp 7408 940
* 1536 1309
= 64 7410
imp 7411 89
imp 3255 7412
imp 7413 89
imp 7414 89
all 7415
imp 7416 89
imp 7408 89
imp 7418 3270
imp 3264 7419
imp 7420 89
imp 7417 7421
imp 7422 89
imp 7423 89
imp 7409 7424
imp 7425 89
imp 7426 89
imp 3224 7427
imp 7428 89
imp 7429 89
all 7430
imp 7431 89
imp 7432 1647
all 7433
imp 7279 7434
all 7435
imp 4017 1647
all 7437
imp 3201 7438
all 7439
all 7440
spec 1653 628 2906
spec 7441 2265 7442
spec 7436 2221 7443
spec 7407 59 7444
= 1438 628
imp 7446 89
imp 4744 7447
imp 7448 89
imp 7449 89
all 7450
imp 7451 89
= 2815 17
imp 7453 89
all 7454
imp 7455 89
imp 7456 89
imp 3386 7457
imp 2814 7458
imp 7459 89
imp 7452 7460
imp 7461 89
imp 7462 89
imp 3664 7463
imp 7464 89
imp 7465 89
imp 4730 7466
imp 7467 89
imp 2841 1534
imp 3753 1534
imp 3013 2859
all 7471
all 7472
imp 7473 3628
imp 7474 89
imp 7475 89
imp 265 7476
imp 7477 89
imp 7478 89
all 7479
imp 7480 89
imp 7481 89
all 7482
imp 7483 89
= 1150 794
imp 7485 89
imp 7484 7486
imp 7487 89
imp 7488 89
all 7489
imp 7490 89
imp 3776 7033
imp 2882 7492
imp 7493 89
imp 7491 7494
imp 7495 89
imp 7496 89
imp 7470 7497
imp 7498 89
imp 7499 89
imp 7469 7500
imp 7501 89
imp 3590 3380
imp 7503 89
imp 7504 89
all 7505
imp 7506 89
imp 3386 2888
imp 2882 7508
imp 7509 89
imp 7507 7510
imp 7511 89
imp 7512 89
imp 3664 7513
imp 7514 89
imp 7515 89
imp 3576 7516
imp 7517 89
* 1 163
= 7519 3729
imp 7520 89
imp 7364 7521
imp 7522 89
imp 7523 89
all 7524
imp 7525 89
= 2883 163
imp 7527 89
all 7528
imp 7529 89
imp 7530 89
imp 3737 7531
imp 2882 7532
imp 7533 89
imp 7526 7534
imp 7535 89
imp 7536 89
imp 7327 7537
imp 7538 89
imp 7539 89
imp 7326 7540
imp 7541 89
imp 7518 7542
imp 7502 7543
imp 3386 7544
imp 3776 7545
imp 3453 7546
imp 2935 2120
imp 3856 2120
imp 3049 2953
all 7550
all 7551
imp 7552 3717
imp 7553 89
imp 7554 89
imp 265 7555
imp 7556 89
imp 7557 89
all 7558
imp 7559 89
imp 7560 89
all 7561
imp 7562 89
= 1438 827
imp 7564 89
imp 7563 7565
imp 7566 89
imp 7567 89
all 7568
imp 7569 89
= 2977 17
imp 7571 89
all 7572
imp 7573 89
imp 7574 89
imp 3879 7575
imp 2976 7576
imp 7577 89
imp 7570 7578
imp 7579 89
imp 7580 89
imp 7549 7581
imp 7582 89
imp 7583 89
imp 7548 7584
imp 7585 89
imp 3639 3770
imp 7587 89
imp 7588 89
all 7589
imp 7590 89
imp 3776 2982
imp 2976 7592
imp 7593 89
imp 7591 7594
imp 7595 89
imp 7596 89
imp 7470 7597
imp 7598 89
imp 7599 89
imp 3610 7600
imp 7601 89
= 7403 0
imp 2935 7603
imp 3816 7603
+ 1536 1309
= 184 7606
imp 7607 89
all 7608
imp 7609 89
imp 7610 2953
all 7611
all 7612
s 2227
* 7614 5
s 7615
= 769 7616
imp 7617 89
all 7618
imp 7619 89
* 1 7616
+ 7621 127
= 17 7622
imp 7623 89
all 7624
imp 7625 89
imp 7626 89
imp 7620 7627
imp 7628 89
imp 7629 89
imp 7613 7630
imp 7631 89
imp 7632 89
imp 265 7633
imp 7634 89
imp 7635 89
all 7636
imp 7637 89
imp 7638 89
all 7639
imp 7640 89
= 2264 3832
imp 7642 89
imp 7641 7643
imp 7644 89
imp 7645 89
all 7646
imp 7647 89
= 2977 69
imp 7649 89
all 7650
imp 7651 89
imp 7652 89
imp 3840 7653
imp 2976 7654
imp 7655 89
imp 7648 7656
imp 7657 89
imp 7658 89
imp 7605 7659
imp 7660 89
imp 7661 89
imp 7604 7662
imp 7663 89
imp 7602 7664
imp 7586 7665
imp 3776 7666
imp 3879 7667
imp 3465 7668
all 7669
= 59 2129
imp 7671 89
all 7672
imp 7673 89
= 1 1536
imp 2090 7675
imp 7674 7676
all 7677
imp 7678 89
imp 3184 7679
imp 7680 89
imp 3143 3377
imp 3961 3377
imp 3107 3161
all 7684
all 7685
imp 7686 4197
imp 7687 89
imp 7688 89
imp 265 7689
imp 7690 89
imp 7691 89
all 7692
imp 7693 89
imp 7694 89
all 7695
imp 7696 89
= 1438 1309
imp 7698 89
imp 7697 7699
imp 7700 89
imp 7701 89
all 7702
imp 7703 89
= 3185 17
imp 7705 89
all 7706
imp 7707 89
imp 7708 89
imp 3984 7709
imp 3184 7710
imp 7711 89
imp 7704 7712
imp 7713 89
imp 7714 89
imp 7683 7715
imp 7716 89
imp 7717 89
imp 7682 7718
imp 7719 89
imp 3768 3873
imp 7721 89
imp 7722 89
all 7723
imp 7724 89
imp 3879 3190
imp 3184 7726
imp 7727 89
imp 7725 7728
imp 7729 89
imp 7730 89
imp 3857 7731
imp 7732 89
imp 7733 89
imp 3752 7734
imp 7735 89
+ 621 17
= 7737 0
imp 3143 7738
imp 7378 7738
+ 2129 794
= 184 7741
imp 7742 89
all 7743
imp 7744 89
imp 7745 3161
all 7746
all 7747
+ 1309 621
s 7749
* 7750 5
s 7751
= 769 7752
imp 7753 89
all 7754
imp 7755 89
* 1 7752
+ 7757 127
= 17 7758
imp 7759 89
all 7760
imp 7761 89
imp 7762 89
imp 7756 7763
imp 7764 89
imp 7765 89
imp 7748 7766
imp 7767 89
imp 7768 89
imp 265 7769
imp 7770 89
imp 7771 89
all 7772
imp 7773 89
imp 7774 89
all 7775
imp 7776 89
= 2264 7380
imp 7778 89
imp 7777 7779
imp 7780 89
imp 7781 89
all 7782
imp 7783 89
= 3185 69
imp 7785 89
all 7786
imp 7787 89
imp 7788 89
imp 7388 7789
imp 3184 7790
imp 7791 89
imp 7784 7792
imp 7793 89
imp 7794 89
imp 7740 7795
imp 7796 89
imp 7797 89
imp 7739 7798
imp 7799 89
imp 7736 7800
imp 7720 7801
imp 3879 7802
imp 3984 7803
imp 7681 7804
all 7805
all 7806
= 59 2775
imp 7808 89
all 7809
imp 7810 89
= 1 2129
imp 2090 7812
imp 7811 7813
all 7814
imp 7815 89
imp 3264 7816
imp 7817 89
imp 5732 1409
= 1438 1536
imp 7820 89
imp 3831 7821
imp 7822 89
imp 7823 89
all 7824
imp 7825 89
= 3265 17
imp 7827 89
all 7828
imp 7829 89
imp 7830 89
imp 5741 7831
imp 3264 7832
imp 7833 89
imp 7826 7834
imp 7835 89
imp 7836 89
imp 7819 7837
imp 7838 89
imp 7839 89
imp 3815 7840
imp 7841 89
imp 3871 3978
imp 7843 89
imp 7844 89
all 7845
imp 7846 89
imp 3984 3270
imp 3264 7848
imp 7849 89
imp 7847 7850
imp 7851 89
imp 7852 89
imp 3962 7853
imp 7854 89
imp 7855 89
imp 3855 7856
imp 7857 89
imp 3223 2222
imp 7408 2222
imp 2231 3241
all 7861
all 7862
imp 7863 2252
imp 7864 89
imp 7865 89
imp 265 7866
imp 7867 89
imp 7868 89
all 7869
imp 7870 89
imp 7871 89
all 7872
imp 7873 89
= 2264 7410
imp 7875 89
imp 7874 7876
imp 7877 89
imp 7878 89
all 7879
imp 7880 89
= 3265 69
imp 7882 89
all 7883
imp 7884 89
imp 7885 89
imp 7418 7886
imp 3264 7887
imp 7888 89
imp 7881 7889
imp 7890 89
imp 7891 89
imp 7860 7892
imp 7893 89
imp 7894 89
imp 7859 7895
imp 7896 89
imp 7858 7897
imp 7842 7898
imp 3984 7899
imp 5741 7900
imp 7818 7901
all 7902
all 7903
all 7904
= 59 2843
imp 7906 89
all 7907
imp 7908 89
= 1 2775
imp 2090 7910
imp 7909 7911
all 7912
imp 7913 89
imp 3533 7914
imp 7915 89
= 1536 0
imp 7917 89
imp 7917 1409
= 1438 2129
imp 7920 89
imp 3936 7921
imp 7922 89
imp 7923 89
all 7924
imp 7925 89
= 3534 17
imp 7927 89
all 7928
imp 7929 89
imp 7930 89
imp 7918 7931
imp 3533 7932
imp 7933 89
imp 7926 7934
imp 7935 89
imp 7936 89
imp 7919 7937
imp 7938 89
imp 7939 89
imp 3919 7940
imp 7941 89
imp 3976 1613
imp 7943 89
imp 7944 89
all 7945
imp 7946 89
imp 7947 4006
imp 7948 89
imp 7949 89
imp 2185 7950
imp 7951 89
imp 7952 89
imp 3960 7953
imp 7954 89
imp 3492 2222
* 1536 142
= 7957 0
imp 7958 2222
imp 2231 3510
all 7960
all 7961
imp 7962 2252
imp 7963 89
imp 7964 89
imp 265 7965
imp 7966 89
imp 7967 89
all 7968
imp 7969 89
imp 7970 89
all 7971
imp 7972 89
* 2129 285
= 2264 7974
imp 7975 89
imp 7973 7976
imp 7977 89
imp 7978 89
all 7979
imp 7980 89
imp 7958 89
= 3534 69
imp 7983 89
all 7984
imp 7985 89
imp 7986 89
imp 7982 7987
imp 3533 7988
imp 7989 89
imp 7981 7990
imp 7991 89
imp 7992 89
imp 7959 7993
imp 7994 89
imp 7995 89
imp 7956 7996
imp 7997 89
imp 7955 7998
imp 7942 7999
imp 1578 8000
imp 7918 8001
imp 7916 8002
all 8003
all 8004
all 8005
all 8006
= 59 2937
imp 8008 89
all 8009
imp 8010 89
= 1 2843
imp 2090 8012
imp 8011 8013
all 8014
imp 8015 89
imp 4072 8016
imp 8017 89
imp 4063 2161
imp 8019 89
imp 8020 89
all 8021
imp 8022 89
= 4073 17
imp 8024 89
all 8025
imp 8026 89
imp 8027 89
imp 2121 8028
imp 4072 8029
imp 8030 89
imp 8023 8031
imp 8032 89
imp 8033 89
imp 2128 8034
imp 8035 89
imp 8036 89
imp 4032 8037
imp 8038 89
imp 4107 1613
imp 8040 89
imp 8041 89
all 8042
imp 8043 89
imp 8044 4149
imp 8045 89
imp 8046 89
imp 2185 8047
imp 8048 89
imp 8049 89
imp 4093 8050
imp 8051 89
imp 4031 2222
imp 2231 4049
all 8054
all 8055
imp 8056 2252
imp 8057 89
imp 8058 89
imp 265 8059
imp 8060 89
imp 8061 89
all 8062
imp 8063 89
imp 8064 89
all 8065
imp 8066 89
imp 8067 2267
imp 8068 89
imp 8069 89
all 8070
imp 8071 89
= 4073 69
imp 8073 89
all 8074
imp 8075 89
imp 8076 89
imp 2273 8077
imp 4072 8078
imp 8079 89
imp 8072 8080
imp 8081 89
imp 8082 89
imp 2226 8083
imp 8084 89
imp 8085 89
imp 8053 8086
imp 8087 89
imp 8052 8088
imp 8039 8089
imp 1578 8090
imp 2121 8091
imp 8018 8092
all 8093
all 8094
all 8095
all 8096
all 8097
spec 2300 628 2906
spec 8098 621 8099
spec 8007 285 8100
spec 7905 127 8101
spec 7807 17 8102
spec 7670 5 8103
spec 7547 1 8104
mp 3454 8105 2906
mp 3386 8106 2906
mp 2121 8107 2906
mp 7468 8108 2906
mp 7225 8109 2906
mp 7324 7445 8110
spec 7285 142 8111
mp 7262 8112 2906
mp 7228 2906 8113
intro 8114
gen 8115
mp 7227 2906 8116
intro 8117
dne 8118
mp 7212 2906 8119
intro 8120
gen 8121
mp 2345 2906 8122
intro 8123
dne 8124
intro 8125
intro 8126
intro 8127
gen 8128
gen 8129
gen 8130
intro 8131
intro 8132
intro 8133
gen 8134
gen 8135
gen 8136
mp 2390 7211 8137
intro 8138
imp 2773 7325
imp 3611 7325
imp 7332 2791
all 8142
all 8143
imp 8144 7353
imp 8145 89
imp 8146 89
imp 265 8147
imp 8148 89
imp 8149 89
all 8150
imp 8151 89
imp 8152 89
all 8153
imp 8154 89
* 1 462
= 8156 3640
imp 8157 89
imp 8155 8158
imp 8159 89
imp 8160 89
all 8161
imp 8162 89
= 2815 462
imp 8164 89
all 8165
imp 8166 89
imp 8167 89
imp 3648 8168
imp 2814 8169
imp 8170 89
imp 8163 8171
imp 8172 89
imp 8173 89
imp 8141 8174
imp 8175 89
imp 8176 89
imp 8140 8177
imp 8178 89
imp 4744 2161
imp 8180 89
imp 8181 89
all 8182
imp 8183 89
imp 2121 7457
imp 2814 8185
imp 8186 89
imp 8184 8187
imp 8188 89
imp 8189 89
imp 2128 8190
imp 8191 89
imp 8192 89
imp 4730 8193
imp 8194 89
imp 2841 7603
imp 3700 7603
imp 7610 2859
all 8198
all 8199
imp 8200 7630
imp 8201 89
imp 8202 89
imp 265 8203
imp 8204 89
imp 8205 89
all 8206
imp 8207 89
imp 8208 89
all 8209
imp 8210 89
* 1 1895
= 8212 3729
imp 8213 89
imp 8211 8214
imp 8215 89
imp 8216 89
all 8217
imp 8218 89
= 2883 1895
imp 8220 89
all 8221
imp 8222 89
imp 8223 89
imp 3737 8224
imp 2882 8225
imp 8226 89
imp 8219 8227
imp 8228 89
imp 8229 89
imp 8197 8230
imp 8231 89
imp 8232 89
imp 8196 8233
imp 8234 89
= 2931 5
imp 8236 89
all 8237
imp 8238 89
imp 8239 2662
imp 2976 8240
spec 4542 794 4543
spec 8241 51 8242
mp 2882 8243 4250
mp 2841 8244 2906
mp 4536 4537 8245
intro 8246
dne 8247
intro 8248
mp 8196 2906 8249
= 0 3640
= 328 3729
imp 8252 89
all 8253
imp 8254 89
spec 4182 3640 4183
* 827 5
= 328 8257
imp 8258 89
all 8259
imp 8260 89
imp 361 8261
imp 4229 8262
spec 368 628 2906
spec 8263 621 8264
= 0 628
imp 8266 89
= 2 794
imp 8268 89
all 8269
imp 8270 89
spec 5860 628 5861
spec 112 628 2906
mp 8271 8272 8273
subst 206 0 628 2906 5866
mp 3753 2906 8275
intro 8276
mp 8267 8274 8277
mp 4297 8265 8278
mp 5851 8279 5870
mp 8255 8256 8280
= 1 3729
refl 3640
law 8283
subst 8282 3640 0 2906 8284
mp 8251 8281 8285
intro 8286
mp 3700 8287 2906
intro 8288
dne 8289
intro 8290
mp 8197 2906 8291
s 1895
+ 8293 1
= 8294 7339
imp 8295 89
all 8296
imp 8297 89
+ 7344 1895
= 17 8299
imp 8300 89
all 8301
imp 8302 89
imp 8303 89
imp 8298 8304
imp 8305 89
imp 8306 89
imp 8144 8307
imp 8308 89
imp 8309 89
imp 265 8310
imp 8311 89
imp 8312 89
all 8313
imp 8314 89
imp 8315 89
all 8316
imp 8317 89
* 59 462
= 8319 3640
imp 8320 89
imp 8318 8321
imp 8322 89
spec 8217 59 2906
= 1216 7616
imp 8325 89
all 8326
imp 8327 89
+ 7621 1214
= 17 8329
imp 8330 89
all 8331
imp 8332 89
imp 8333 89
imp 8328 8334
imp 8335 89
imp 8336 89
imp 8200 8337
imp 8338 89
imp 8339 89
imp 265 8340
imp 8341 89
imp 8342 89
all 8343
imp 8344 89
imp 8345 89
all 8346
imp 8347 89
imp 7484 8348
+ 2129 621
= 184 8350
imp 8351 89
all 8352
imp 8353 89
imp 8354 2953
all 8355
all 8356
* 621 127
s 8358
+ 8359 1
+ 1309 142
s 8361
* 8362 5
s 8363
= 8360 8364
imp 8365 89
all 8366
imp 8367 89
* 1 8364
+ 8369 8358
= 17 8370
imp 8371 89
all 8372
imp 8373 89
imp 8374 89
imp 8368 8375
imp 8376 89
imp 8377 89
imp 8357 8378
imp 8379 89
imp 8380 89
imp 265 8381
imp 8382 89
imp 8383 89
all 8384
imp 8385 89
imp 8386 89
all 8387
imp 8388 89
imp 4223 8389
all 8390
imp 3013 2791
all 8392
all 8393
imp 8394 5124
imp 8395 89
imp 8396 89
imp 265 8397
imp 8398 89
imp 8399 89
all 8400
imp 8401 89
imp 8402 89
all 8403
imp 8404 89
imp 787 3161
all 8406
all 8407
imp 8408 881
imp 8409 89
imp 8410 89
imp 265 8411
imp 8412 89
imp 8413 89
all 8414
imp 8415 89
imp 8416 89
all 8417
imp 8418 89
+ 2775 621
= 184 8420
imp 8421 89
all 8422
imp 8423 89
imp 8424 3161
all 8425
all 8426
+ 1536 142
s 8428
* 8429 5
s 8430
= 1216 8431
imp 8432 89
all 8433
imp 8434 89
* 1 8431
+ 8436 1214
= 17 8437
imp 8438 89
all 8439
imp 8440 89
imp 8441 89
imp 8435 8442
imp 8443 89
imp 8444 89
imp 8427 8445
imp 8446 89
imp 8447 89
imp 265 8448
imp 8449 89
imp 8450 89
all 8451
imp 8452 89
imp 8453 89
all 8454
imp 8455 89
imp 8419 8456
all 8457
all 8458
imp 7243 8459
imp 787 3241
all 8461
all 8462
imp 8463 881
imp 8464 89
imp 8465 89
imp 265 8466
imp 8467 89
imp 8468 89
all 8469
imp 8470 89
imp 8471 89
all 8472
imp 8473 89
imp 1210 3241
all 8475
all 8476
imp 8477 1234
imp 8478 89
imp 8479 89
imp 265 8480
imp 8481 89
imp 8482 89
all 8483
imp 8484 89
imp 8485 89
all 8486
imp 8487 89
imp 8474 8488
all 8489
all 8490
imp 4223 8491
all 8492
spec 1251 794 2906
spec 8493 285 8494
spec 8460 5 8495
mp 8405 8496 2906
spec 8391 142 8497
spec 8349 1 8498
mp 4744 8499 2906
mp 8318 2906 8500
* 69 1895
= 8502 1
* 2487 1438
* 2018 2487
= 8505 1
* 628 1438
* 794 2487
= 8508 2815
refl 8507
law 8510
subst 8509 1438 621 2906 8511
* 1 2487
= 8505 8513
refl 8504
law 8515
subst 8514 2487 628 2906 8516
subst 8506 8507 3640 8512 8517
* 5 2023
* 1 8519
= 1 8505
* 1 2023
* 5 8522
* 127 142
* 5 8524
* 17 8525
= 8526 1
* 64 2023
* 5 17
* 8529 1
* 5 70
= 8530 8531
spec 86 1 2906
spec 85 5 8533
spec 8532 2023 8534
* 59 2023
* 69 8524
* 1 8524
= 8537 8538
= 70 1438
spec 66 5 2906
spec 8540 1 8541
refl 8536
law 8543
subst 8539 59 64 8542 8544
= 1 8537
* 163 1
* 127 59
= 8547 8548
all 8549
spec 86 5 2906
spec 8550 1 8551
spec 84 2023 8552
subst 8546 8536 8523 8553 8544
subst 8527 8536 8528 8545 8554
subst 8527 8528 8520 8535 8555
* 127 1438
* 5 8557
* 142 2487
* 17 8559
= 8560 70
= 8559 1
* 5 1895
= 8563 59
= 1006 7139
spec 66 127 2906
spec 8565 17 8566
refl 8156
law 8568
subst 8564 462 2023 8567 8569
* 1150 17
* 5 142
* 8572 1
* 5 1006
= 8573 8574
spec 85 127 8533
spec 8575 17 8576
* 370 17
* 1801 127
= 8579 1150
spec 8565 1 8566
refl 8578
law 8582
subst 8580 370 1150 8581 8583
= 1 8579
* 1801 1
* 142 59
= 8586 8587
* 1769 1
* 285 59
= 8589 8590
all 8591
spec 86 127 2906
spec 8592 1 8593
spec 8588 17 8594
subst 8585 8578 8557 8595 8583
subst 8562 8578 8571 8584 8596
subst 8562 8571 8156 8577 8597
subst 8562 8156 8522 8570 8598
refl 8558
law 8600
subst 8561 8557 8522 8599 8601
* 2018 1
* 17 1006
= 8603 8604
spec 8550 127 8551
spec 8605 1438 8606
subst 8506 8558 8523 8602 8607
subst 8506 8523 8520 8556 8608
subst 8521 8504 8520 8609 8516
* 64 462
* 8529 1895
= 8612 8530
refl 8611
law 8614
subst 8613 462 2023 8567 8615
= 8502 8212
refl 8319
law 8618
subst 8617 59 64 8542 8619
subst 8503 8611 8528 8616 8620
subst 8503 8528 8520 8535 8621
subst 8503 8520 8504 8610 8622
subst 8503 8504 3640 8518 8623
mp 8320 8501 8624
intro 8625
mp 8323 8324 8626
intro 8627
mp 8219 2906 8628
= 2883 142
imp 8630 89
all 8631
imp 8632 89
imp 8633 89
= 2977 285
imp 8635 89
all 8636
imp 8637 89
imp 8638 89
= 2977 1769
imp 8640 89
all 8641
imp 8642 89
imp 8643 89
imp 2982 8644
imp 8639 8645
imp 3465 8646
imp 3190 7789
imp 7709 8648
imp 7681 8649
all 8650
spec 2103 794 2906
spec 8651 127 8652
spec 8647 17 8653
mp 3453 8654 2906
imp 3753 2120
= 7139 794
imp 8657 89
imp 7243 8658
imp 8659 89
imp 8660 89
all 8661
imp 8662 89
imp 3776 8634
imp 2882 8664
imp 8665 89
imp 8663 8666
imp 8667 89
imp 8668 89
imp 8656 8669
imp 8670 89
imp 8671 89
imp 7229 8672
imp 8673 89
imp 2935 3377
imp 3856 3377
imp 3107 2953
all 8677
all 8678
imp 8679 4197
imp 8680 89
imp 8681 89
imp 265 8682
imp 8683 89
imp 8684 89
all 8685
imp 8686 89
imp 8687 89
all 8688
imp 8689 89
imp 8690 3873
imp 8691 89
imp 8692 89
all 8693
imp 8694 89
imp 8695 4885
imp 8696 89
imp 8697 89
imp 8676 8698
imp 8699 89
imp 8700 89
imp 8675 8701
imp 8702 89
imp 8703 4884
imp 4952 4943
all 8705
imp 3281 3272
all 8707
all 8708
spec 1479 794 2906
spec 8709 628 8710
spec 8706 285 8711
spec 8704 127 8712
mp 8674 8713 2906
mp 2882 8714 4250
mp 3776 8715 2906
mp 8634 8655 8716
imp 3377 1534
imp 7484 6997
imp 8719 89
imp 8720 89
all 8721
imp 8722 89
imp 3386 7033
imp 2882 8724
imp 8725 89
imp 8723 8726
imp 8727 89
imp 8728 89
imp 8718 8729
imp 8730 89
imp 8731 89
imp 7469 8732
imp 8733 89
imp 7563 3770
imp 8735 89
imp 8736 89
all 8737
imp 8738 89
imp 8739 7594
imp 8740 89
imp 8741 89
imp 8656 8742
imp 8743 89
imp 8744 89
imp 7548 8745
imp 8746 89
imp 8747 7593
imp 3175 3873
imp 8749 89
imp 8750 89
all 8751
imp 8752 89
imp 8753 7728
imp 8754 89
imp 8755 89
imp 4877 8756
imp 8757 89
imp 8758 89
imp 3144 8759
imp 8760 89
imp 8761 7727
all 8762
spec 8709 621 8710
spec 8763 142 8764
spec 8748 17 8765
mp 8734 8766 2906
mp 2882 8767 4250
mp 3386 8768 2906
mp 7033 8717 8769
intro 8770
intro 8771
mp 8226 8629 8772
intro 8773
mp 8229 8292 8774
intro 8775
mp 8232 8250 8776
intro 8777
intro 8778
mp 2160 2906 2906
intro 8780
intro 8781
mp 8180 2906 8782
intro 8783
dne 8784
mp 2160 8779 8785
intro 8786
mp 4744 2906 2906
intro 8788
intro 8789
mp 8180 2906 8790
intro 8791
dne 8792
mp 4744 8787 8793
intro 8794
mp 8181 8795 2906
mp 8235 2906 8796
intro 8797
gen 8798
mp 8183 2906 8799
intro 8800
dne 8801
intro 8802
mp 8186 2906 2906
intro 8804
intro 8805
mp 8188 2906 8806
intro 8807
dne 8808
mp 8186 8803 8809
intro 8810
mp 8184 2906 2906
intro 8812
intro 8813
mp 8188 2906 8814
intro 8815
dne 8816
mp 8184 8811 8817
intro 8818
mp 8189 2906 2906
intro 8820
intro 8821
mp 8191 2906 8822
intro 8823
dne 8824
mp 8189 8819 8825
intro 8826
mp 2128 2906 2906
intro 8828
intro 8829
mp 8191 2906 8830
intro 8831
dne 8832
mp 2128 8827 8833
intro 8834
mp 8192 2906 2906
intro 8836
intro 8837
mp 8194 2906 8838
intro 8839
dne 8840
mp 8192 8835 8841
intro 8842
mp 4730 2906 2906
intro 8844
intro 8845
mp 8194 2906 8846
intro 8847
dne 8848
mp 4730 8843 8849
intro 8850
mp 8195 8851 2906
intro 8852
mp 2162 2906 8782
intro 8854
dne 8855
mp 2160 8853 8856
intro 8857
mp 2159 2906 2906
intro 8859
intro 8860
mp 2162 2906 8861
intro 8862
dne 8863
mp 2159 8858 8864
intro 8865
mp 2163 8866 2906
mp 8179 2906 8867
intro 8868
gen 8869
mp 2165 2906 8870
intro 8871
dne 8872
intro 8873
mp 2174 2906 2906
intro 8875
intro 8876
mp 2176 2906 8877
intro 8878
dne 8879
mp 2174 8874 8880
intro 8881
mp 2166 2906 2906
intro 8883
intro 8884
mp 2176 2906 8885
intro 8886
dne 8887
mp 2166 8882 8888
intro 8889
mp 2177 2906 2906
intro 8891
intro 8892
mp 2179 2906 8893
intro 8894
dne 8895
mp 2177 8890 8896
intro 8897
mp 2179 2906 8830
intro 8899
dne 8900
mp 2128 8898 8901
intro 8902
mp 2180 2906 2906
intro 8904
intro 8905
mp 2182 2906 8906
intro 8907
dne 8908
mp 2180 8903 8909
intro 8910
mp 2127 2906 2906
intro 8912
intro 8913
mp 2182 2906 8914
intro 8915
dne 8916
mp 2127 8911 8917
intro 8918
mp 2183 8919 2906
intro 8920
intro 8921
intro 8922
intro 8923
intro 8924
gen 8925
gen 8926
gen 8927
gen 8928
gen 8929
gen 8930
gen 8931
mp 2301 8139 8932
intro 8933
imp 378 1043
imp 1043 378
imp 8936 89
imp 8935 8937
imp 606 2062
all 8939
imp 481 1092
imp 397 8941
all 8942
= 59 161
imp 8944 89
all 8945
imp 8946 89
imp 8947 397
imp 397 8947
imp 8949 89
imp 8948 8950
imp 8951 89
imp 8943 8952
all 8953
spec 2088 5 2906
spec 8954 1 8955
spec 2086 17 8956
imp 2090 4307
imp 481 8958
all 8959
imp 8960 89
imp 1004 8961
mp 8960 2906 2906
intro 8963
intro 8964
mp 8962 2906 8965
intro 8966
dne 8967
spec 8959 1 8968
mp 606 8969 2906
mp 2090 8970 2906
subst 606 1 127 8971 2906
mp 1827 2906 8972
intro 8973
dne 8974
intro 8975
intro 8976
gen 8977
mp 8940 8957 8978
mp 8935 2906 2906
intro 8980
intro 8981
mp 8938 8979 8982
intro 8983
dne 8984
mp 378 8985 2906
mp 1043 2906 8986
intro 8987
intro 8988
intro 8989
intro 8990
gen 8991
gen 8992
gen 8993
mp 2104 8934 8994
intro 8995
imp 2027 397
imp 397 2027
imp 8998 89
imp 8997 8999
= 59 8524
imp 9001 89
all 9002
imp 9003 89
imp 9004 525
imp 525 9004
imp 9006 89
imp 9005 9007
imp 9008 89
imp 8943 9009
imp 8947 606
imp 606 8947
imp 9012 89
imp 9011 9013
imp 9014 89
imp 2064 9015
all 9016
spec 2076 5 2906
spec 9017 17 9018
spec 9010 1 9019
mp 2080 9020 2906
mp 8997 2906 2906
intro 9022
intro 9023
mp 9000 9021 9024
intro 9025
dne 9026
= 370 1150
spec 66 17 2906
spec 9028 5 9029
subst 1039 69 8529 9030 2906
mp 2027 9027 9031
intro 9032
mp 2081 2906 9033
= 1 462
refl 69
law 9036
subst 9035 69 8529 9030 9037
= 70 127
imp 9039 89
all 9040
imp 9041 89
= 70 163
imp 9043 89
all 9044
imp 9045 89
imp 9042 9046
spec 381 1 2906
spec 380 5 9048
spec 9047 17 9049
mp 397 9050 2906
subst 1039 8529 69 9038 9051
intro 9052
mp 2082 9034 9053
intro 9054
intro 9055
gen 9056
gen 9057
gen 9058
mp 2089 8996 9059
intro 9060
* 17 51
spec 53 17 2906
= 59 163
imp 9064 89
all 9065
imp 9066 89
imp 525 2049
imp 397 9068
all 9069
imp 9070 89
imp 2045 9071
imp 9072 89
imp 9073 89
imp 97 9074
imp 9075 89
= 55 127
imp 9077 89
all 9078
imp 9079 89
imp 606 2049
imp 525 9081
all 9082
imp 9083 89
imp 9080 9084
imp 9085 89
imp 9086 89
imp 2045 9087
imp 9088 89
= 59 1895
imp 9090 89
all 9091
imp 9092 89
* 142 51
= 59 9094
imp 9095 89
all 9096
imp 9097 89
imp 9093 9098
imp 8947 9099
imp 9089 9100
= 55 142
imp 9102 89
all 9103
imp 9104 89
imp 481 2049
imp 606 9106
all 9107
imp 9108 89
imp 9105 9109
imp 9110 89
imp 9111 89
imp 9080 9112
imp 9113 89
= 59 9062
imp 9115 89
all 9116
imp 9117 89
imp 2022 9118
imp 2027 9119
imp 9114 9120
all 9121
imp 2003 606
imp 481 9123
all 9124
imp 9125 89
imp 1995 9126
imp 9127 89
imp 9128 89
imp 1999 9129
imp 9130 89
imp 2017 2027
imp 2022 9132
imp 9131 9133
all 9134
all 9135
spec 2034 1 2906
spec 2033 5 9137
spec 9136 51 9138
spec 9122 17 9139
spec 9101 1 9140
spec 2060 1 2906
spec 2059 5 9142
mp 2064 9143 2906
mp 9076 9141 9144
= 1438 70
spec 9065 17 2906
spec 9028 1 9029
subst 6897 70 1438 9148 6894
mp 9146 9147 9149
intro 9150
mp 9067 9145 9151
mp 2068 9152 2906
subst 1039 9062 17 9063 9153
intro 9154
mp 2069 2906 9155
= 70 142
imp 9157 89
all 9158
imp 9159 89
= 70 1801
imp 9161 89
all 9162
imp 9163 89
imp 9160 9164
spec 380 17 9048
spec 9165 5 9166
mp 525 9167 2906
intro 9168
mp 2070 9156 9169
intro 9170
intro 9171
gen 9172
gen 9173
gen 9174
mp 2077 9061 9175
intro 9176
spec 97 5 2906
mp 2045 2906 9178
mp 97 2906 6757
spec 2037 1 2906
spec 2036 51 9181
spec 8939 1 2906
mp 525 9183 2906
mp 397 9184 2906
mp 1092 9182 9185
intro 9186
intro 9187
gen 9188
mp 2052 9180 9189
intro 9190
mp 2055 9179 9191
intro 9192
intro 9193
gen 9194
gen 9195
mp 2061 9177 9196
intro 9197
gen 5100
gen 9199
mp 2038 9198 9200
intro 9201
* 127 621
= 59 9203
imp 9204 89
all 9205
imp 9206 89
= 59 901
imp 9208 89
all 9209
imp 9210 89
* 142 628
= 59 9212
imp 9213 89
all 9214
imp 9215 89
= 59 6471
imp 9217 89
all 9218
imp 9219 89
imp 9220 397
imp 9216 9221
all 9222
imp 9223 89
imp 9211 9224
imp 9225 89
imp 9226 89
imp 9207 9227
imp 9228 89
imp 9229 89
all 9230
* 285 794
= 59 9232
imp 9233 89
all 9234
imp 9235 89
imp 9236 1721
all 9237
imp 9238 89
imp 397 9239
imp 9240 89
imp 9241 89
imp 9216 9242
imp 9243 89
imp 9244 89
all 9245
imp 9246 89
spec 1986 8572 2906
spec 9247 2487 9248
= 70 8524
imp 9250 89
all 9251
imp 9252 89
= 370 901
imp 9254 89
all 9255
imp 9256 89
= 370 9203
imp 9258 89
all 9259
imp 9260 89
mp 9226 2906 2906
intro 9262
intro 9263
mp 9228 2906 9264
intro 9265
dne 9266
mp 9223 2906 2906
intro 9268
intro 9269
mp 9225 9267 9270
intro 9271
dne 9272
spec 9222 17 9273
= 2013 2013
spec 9259 285 2906
refl 2013
law 9277
mp 9275 9276 9278
intro 9279
mp 9261 9274 9280
= 2018 2018
spec 9255 142 2906
refl 2018
law 9284
mp 9282 9283 9285
intro 9286
mp 9257 9281 9287
= 370 5394
imp 9289 89
all 9290
imp 9291 89
= 70 5394
imp 9293 89
all 9294
imp 9295 89
imp 1043 1010
imp 1827 9297
imp 1039 1346
imp 1450 9299
all 9300
spec 1047 17 2906
spec 9301 5 9302
spec 9298 8524 9303
= 370 6471
imp 9305 89
all 9306
imp 9307 89
= 370 9212
imp 9309 89
all 9310
imp 9311 89
* 285 628
= 59 9313
imp 9314 89
all 9315
imp 9316 89
imp 9317 525
imp 9236 9318
= 70 6471
imp 9320 89
all 9321
imp 9322 89
all 9319
imp 9324 89
imp 9323 9325
= 70 9212
imp 9327 89
all 9328
imp 9329 89
imp 9326 89
imp 9331 89
imp 9330 9332
mp 9331 2906 2906
intro 9334
intro 9335
mp 9333 2906 9336
intro 9337
dne 9338
mp 9324 2906 2906
intro 9340
intro 9341
mp 9326 9339 9342
intro 9343
dne 9344
spec 9319 17 9345
mp 9312 9346 2906
mp 9308 9347 2906
mp 374 9304 9348
= 59 5412
imp 9350 89
all 9351
imp 9352 89
* 5136 1
= 9354 1769
imp 9355 89
all 9356
imp 9357 89
imp 1039 9358
* 621 17
* 9360 1
* 621 5
= 9361 9362
imp 9363 89
all 9364
imp 9365 89
imp 1039 9366
all 9367
spec 1990 127 2906
spec 9368 1 9369
spec 9359 142 9370
imp 4681 2003
imp 2112 9372
= 1342 621
imp 9374 89
all 9375
imp 9376 89
all 9373
imp 9378 89
imp 9377 9379
= 1342 628
imp 9381 89
all 9382
imp 9383 89
imp 9380 89
imp 9385 89
imp 9384 9386
mp 9385 2906 2906
intro 9388
intro 9389
mp 9387 2906 9390
intro 9391
dne 9392
mp 9378 2906 2906
intro 9394
intro 9395
mp 9380 9393 9396
intro 9397
dne 9398
spec 9373 1 9399
= 8586 9212
imp 9401 89
all 9402
imp 9403 89
imp 9358 1039
imp 1578 9405
imp 9366 1039
imp 2121 9407
all 9408
spec 1303 127 2906
spec 9409 1 9410
spec 9406 621 9411
mp 1446 9412 2906
subst 5109 370 5 2906 4703
mp 9330 2906 2906
intro 9415
intro 9416
mp 9333 2906 9417
intro 9418
dne 9419
subst 9236 5 370 9414 9420
mp 9404 9413 9421
mp 4681 9400 9422
= 8586 6471
imp 9424 89
all 9425
imp 9426 89
spec 9406 285 9411
mp 1446 9428 2906
mp 9323 2906 2906
intro 9430
intro 9431
mp 9326 9339 9432
intro 9433
dne 9434
subst 9317 5 370 9414 9435
mp 9427 9429 9436
mp 2003 9423 9437
mp 481 9371 9438
subst 9353 370 5 2906 9439
mp 9296 9349 9440
mp 9292 2906 9441
intro 9442
gen 9443
mp 1042 9288 9444
intro 9445
dne 9446
mp 9253 2906 9447
intro 9448
gen 9449
mp 9231 9249 9450
intro 9451
dne 9452
mp 2027 2906 9453
intro 9454
= 1150 0
subst 9456 0 5 5876 5274
refl 8529
law 9458
subst 2564 8529 0 9457 9459
spec 102 1 2906
subst 1039 0 8529 9460 9461
mp 2027 2906 9462
intro 9463
mp 2302 9455 9464
intro 9465
dne 9466
intro 9467
intro 9468
intro 9469
gen 9470
gen 9471
gen 9472
gen 9473
gen 9474
mp 2035 9202 9475
intro 9476
* 1895 1
= 9478 161
imp 9479 89
all 9480
imp 9481 89
spec 9480 1 2906
* 1895 5
= 9484 1
* 127 70
* 142 163
= 9487 1006
refl 9486
law 9489
subst 9488 70 5 2906 9490
= 1 9487
= 9487 1
subst 9488 70 1438 9148 9490
subst 9493 8557 8522 8599 9494
subst 9492 9486 8522 9495 9490
* 2023 1
* 8524 5
= 9498 1
* 17 1150
* 127 8572
= 9501 1
* 1438 127
* 2487 1
* 5 370
= 9504 9505
spec 85 17 8533
spec 9506 127 9507
* 70 127
* 163 142
= 9510 7139
refl 9509
law 9512
subst 9511 70 1438 9148 9513
= 1 9510
all 8588
spec 86 17 2906
spec 9516 1 9517
spec 8549 127 9518
subst 9515 9509 9500 9519 9513
subst 9502 9509 9503 9514 9520
subst 9502 9503 8522 9508 9521
* 17 370
* 127 1801
= 9524 370
refl 9523
law 9526
subst 9525 370 1150 8581 9527
* 8524 1
* 127 1006
= 9529 9530
spec 9516 127 9517
spec 9531 1 9532
subst 9499 9523 9500 9528 9533
subst 9499 9500 8522 9522 9534
= 9484 64
refl 1295
law 9537
subst 9536 462 2023 8567 9538
subst 9485 9497 8522 9535 9539
subst 9485 8522 9486 9496 9540
subst 9485 9486 163 9491 9541
mp 1296 9483 9542
intro 9543
mp 9482 2906 9544
intro 9545
gen 9546
mp 1038 2906 9547
intro 9548
dne 9549
intro 9550
gen 9551
gen 9552
gen 9553
mp 1991 9477 9554
intro 9555
= 25 17
imp 9557 89
all 9558
imp 9559 89
= 128 127
imp 9561 89
all 9562
imp 9563 89
imp 481 1721
all 9565
imp 9566 89
imp 397 9567
imp 9568 89
imp 9569 89
imp 606 9570
imp 9571 89
imp 9572 89
all 9573
imp 9574 89
imp 9564 9575
= 25 142
imp 9577 89
all 9578
imp 9579 89
imp 9580 1981
all 9581
spec 1984 5 2906
spec 9582 5 9583
spec 9576 1 9584
spec 107 5 2906
mp 9560 9585 9586
gen 9587
gen 9588
mp 1987 9556 9589
intro 9590
= 25 412
imp 9592 89
all 9593
imp 9594 89
imp 9595 1981
all 9596
all 9597
imp 1984 9598
all 9599
= 25 0
imp 9601 89
all 9602
imp 9603 89
imp 9604 1981
all 9605
all 9606
ind 1984
imp 525 1660
all 9609
imp 9610 89
imp 92 9611
imp 9612 89
imp 9613 89
imp 397 9614
imp 9615 89
spec 1979 1 2906
= 70 17
imp 9618 89
all 9619
imp 9620 89
imp 525 525
imp 397 9622
all 9623
imp 9624 89
imp 9621 9625
imp 9626 89
imp 9627 89
imp 1039 9628
imp 9629 89
spec 1658 5 2906
mp 9604 9631 2906
subst 1647 5 0 9632 5091
spec 1668 1 2906
subst 9630 0 5 9633 9634
mp 9616 9617 9635
intro 9636
intro 9637
gen 9638
gen 9639
mp 9607 9608 9640
imp 942 2663
= 1686 17
imp 9643 89
all 9644
imp 9645 89
imp 9646 89
imp 532 9647
imp 9648 89
imp 602 9649
imp 9650 89
imp 9642 9651
imp 9652 89
imp 9653 89
all 9654
spec 1719 1 2906
spec 1718 5 9656
imp 1972 89
all 9658
imp 9659 89
imp 1853 89
all 9661
= 25 285
imp 9663 89
all 9664
imp 9665 89
imp 9666 1981
= 25 621
imp 9668 89
all 9669
imp 9670 89
imp 9671 1981
all 9672
spec 9673 1 2906
spec 9667 17 9674
= 7 322
imp 9676 89
all 9677
imp 9678 89
spec 247 1 2906
spec 246 127 9680
= 128 322
imp 9682 89
all 9683
imp 9684 89
imp 739 201
imp 1952 9686
= 769 17
imp 9688 89
all 9689
imp 9690 89
= 769 5
imp 9692 89
all 9693
imp 9694 89
imp 123 9695
imp 9691 9696
all 9697
spec 140 208 2906
spec 9698 17 9699
spec 9687 412 9700
mp 9650 2906 2906
intro 9702
intro 9703
mp 9652 2906 9704
intro 9705
dne 9706
= 0 17
imp 9708 89
= 2 127
imp 9710 89
all 9711
imp 9712 89
spec 5860 17 5861
spec 112 17 2906
mp 9713 9714 9715
subst 206 0 17 2906 5866
mp 942 2906 9717
intro 9718
mp 9709 9716 9719
mp 602 9707 9720
mp 532 2906 2906
intro 9722
intro 9723
mp 9648 9721 9724
intro 9725
dne 9726
mp 532 9701 9727
mp 9685 9728 2906
mp 9679 9681 9729
mp 477 9675 9730
imp 2003 1837
all 9732
imp 9733 89
imp 606 9734
imp 9735 89
imp 9736 89
imp 481 9737
imp 9738 89
imp 9739 89
all 9740
imp 9741 89
spec 9740 1 2906
= 17 127
imp 1534 9744
+ 1342 127
= 9746 142
imp 9747 89
all 9748
imp 9749 89
imp 9750 89
imp 1894 9751
imp 9752 89
imp 4179 9753
imp 9754 89
imp 9745 9755
imp 9756 89
imp 2003 397
imp 606 9758
all 9759
imp 9760 89
imp 481 9761
imp 9762 89
imp 9763 89
imp 525 9764
imp 9765 89
imp 9766 9739
imp 9757 9767
imp 2120 2909
= 328 621
imp 9770 89
all 9771
imp 9772 89
+ 1579 17
= 9774 285
imp 9775 89
all 9776
imp 9777 89
imp 9778 89
imp 787 9779
imp 9780 89
imp 9773 9781
imp 9782 89
imp 9769 9783
imp 9784 89
imp 4681 397
imp 525 9786
all 9787
imp 9788 89
imp 2003 9789
imp 9790 89
imp 9791 89
imp 397 9792
imp 9793 89
imp 4681 9758
all 9795
imp 9796 89
imp 481 9797
imp 9798 89
imp 9799 89
imp 2003 9800
imp 9801 89
imp 9794 9802
imp 9785 9803
all 9804
imp 3377 1947
+ 2167 17
= 9807 127
imp 9808 89
all 9809
imp 9810 89
imp 9811 89
imp 947 9812
imp 9813 89
imp 5851 9814
imp 9815 89
imp 9806 9816
imp 9817 89
imp 2112 397
imp 525 9819
all 9820
imp 9821 89
imp 4681 9822
imp 9823 89
imp 9824 89
imp 397 9825
imp 9826 89
imp 2112 1730
all 9828
imp 9829 89
imp 525 9830
imp 9831 89
imp 9832 89
imp 4681 9833
imp 9834 89
imp 9827 9835
imp 9818 9836
all 9837
all 9838
spec 1977 127 2906
spec 9839 17 9840
spec 9805 5 9841
spec 9768 1 9842
mp 1964 9843 2906
mp 1853 9844 2906
mp 1972 9743 9845
intro 9846
mp 9742 2906 9847
intro 9848
gen 9849
mp 9662 9731 9850
intro 9851
dne 9852
mp 9660 2906 9853
intro 9854
gen 9855
mp 9655 9657 9856
intro 9857
dne 9858
mp 1981 2906 9859
intro 9860
subst 9630 0 5 5876 9634
mp 9616 9617 9862
intro 9863
mp 1981 2906 9864
intro 9865
mp 2302 9861 9866
intro 9867
dne 9868
intro 9869
gen 9870
gen 9871
intro 9872
gen 9873
mp 9600 9641 9874
mp 1985 9591 9875
intro 9876
imp 481 9758
all 9878
imp 9879 89
imp 481 9880
imp 9881 89
imp 9882 89
imp 606 9883
imp 9884 89
imp 9885 9739
imp 2003 1721
all 9887
imp 9888 89
imp 397 9889
imp 9890 89
imp 9891 89
imp 481 9892
imp 9893 89
imp 525 9758
all 9895
imp 9896 89
imp 481 9897
imp 9898 89
imp 9899 89
imp 397 9900
imp 9901 89
imp 9894 9902
all 9903
spec 1741 17 2906
spec 9904 127 9905
spec 9886 1 9906
+ 142 1342
= 1779 9908
imp 9909 89
all 9910
imp 9911 89
imp 9912 89
all 9913
imp 9914 89
+ 142 9362
+ 285 1579
= 9916 9917
imp 9918 89
all 9919
imp 9920 89
imp 9921 89
all 9922
imp 9923 89
imp 9766 9885
imp 9924 9925
* 628 5
+ 285 9927
+ 127 2167
= 9928 9929
imp 9930 89
all 9931
imp 9932 89
imp 9933 89
all 9934
imp 9935 89
imp 481 9786
all 9937
imp 9938 89
imp 2003 9939
imp 9940 89
imp 9941 89
imp 606 9942
imp 9943 89
imp 9944 9794
imp 9936 9945
all 9946
* 794 5
+ 142 9948
+ 127 2815
= 9949 9950
imp 9951 89
all 9952
imp 9953 89
imp 9954 89
all 9955
imp 9956 89
imp 606 9819
all 9958
imp 9959 89
imp 4681 9960
imp 9961 89
imp 9962 89
imp 525 9963
imp 9964 89
imp 9965 9827
imp 9957 9966
all 9967
all 9968
spec 1858 127 2906
spec 9969 5 9970
spec 9947 17 9971
spec 9926 1 9972
imp 1534 1684
+ 1342 5
= 9975 142
imp 9976 89
all 9977
imp 9978 89
imp 9979 89
imp 1904 9980
imp 9981 89
imp 4179 9982
imp 9983 89
imp 9974 9984
imp 9985 89
+ 17 9362
= 9987 9917
imp 9988 89
all 9989
imp 9990 89
imp 9991 89
all 9992
imp 9993 89
imp 9986 9994
imp 940 4307
= 1704 285
imp 9997 89
all 9998
imp 9999 89
imp 10000 89
imp 349 10001
imp 10002 89
imp 332 10003
imp 10004 89
imp 9996 10005
imp 10006 89
+ 621 370
= 1757 10008
imp 10009 89
all 10010
imp 10011 89
imp 10012 89
all 10013
imp 10014 89
imp 10007 10015
all 10016
spec 1945 17 2906
spec 10017 127 10018
spec 9995 5 10019
mp 1964 10020 2906
mp 9915 9973 10021
mp 1853 10022 2906
mp 1845 9907 10023
intro 10024
intro 10025
gen 10026
gen 10027
gen 10028
gen 10029
mp 1978 9877 10030
intro 10031
imp 942 206
= 6833 142
imp 10034 89
imp 1863 10035
imp 10036 89
imp 10037 89
all 10038
imp 10039 89
imp 602 10040
imp 10041 89
imp 10033 10042
imp 10043 89
imp 10044 89
all 10045
= 1670 285
imp 10047 89
imp 532 10048
imp 10049 89
imp 10050 89
all 10051
imp 10052 89
imp 332 10053
imp 10054 89
imp 1881 10055
imp 10056 89
imp 10057 89
all 10058
imp 10059 89
spec 1889 17 2906
spec 10060 5 10061
+ 285 1006
= 1802 10063
imp 10064 89
all 10065
imp 10066 89
imp 10067 89
all 10068
imp 10069 89
spec 10068 1 2906
+ 5 70
+ 127 6889
= 10072 10073
spec 1937 0 2906
= 1757 1
+ 163 17
= 10077 1
+ 142 4646
= 1 10079
= 10079 1
add0 127
law 10082
= 10079 143
refl 10073
law 10085
subst 10084 6889 0 6891 10086
subst 10081 6163 127 10083 10087
subst 10080 10073 127 10088 10086
= 5 127
imp 942 10090
+ 370 17
= 10092 142
imp 10093 89
all 10094
imp 10095 89
imp 10096 89
imp 844 10097
imp 10098 89
imp 602 10099
imp 10100 89
imp 10091 10101
imp 10102 89
= 162 285
imp 10104 89
imp 1904 10105
imp 10106 89
imp 10107 89
all 10108
imp 10109 89
imp 473 10110
imp 10111 89
imp 4347 10112
imp 10113 89
imp 1409 4307
+ 1006 5
= 10116 285
imp 10117 89
all 10118
imp 10119 89
imp 10120 89
imp 1863 10121
imp 10122 89
imp 473 10123
imp 10124 89
imp 10115 10125
imp 10126 89
imp 10127 10034
imp 10114 10128
= 7 621
imp 10130 89
all 10131
imp 10132 89
+ 5136 1
= 10134 621
imp 10135 89
imp 10133 10136
imp 10137 89
imp 10138 89
all 10139
imp 10140 89
imp 4179 10141
imp 10142 89
imp 1597 10143
imp 10144 89
imp 1534 4257
= 9975 621
imp 10147 89
all 10148
imp 10149 89
imp 10150 89
imp 1904 10151
imp 10152 89
imp 4179 10153
imp 10154 89
imp 10146 10155
imp 10156 89
imp 10157 1906
imp 10145 10158
all 10159
= 1864 628
imp 10161 89
imp 1863 10162
imp 10163 89
imp 10164 89
all 10165
imp 10166 89
imp 602 10167
imp 10168 89
imp 943 10169
imp 10170 89
imp 942 3101
= 1686 628
imp 10173 89
all 10174
imp 10175 89
imp 10176 89
imp 532 10177
imp 10178 89
imp 602 10179
imp 10180 89
imp 10172 10181
imp 10182 89
= 1670 621
imp 10183 10184
imp 10171 10185
all 10186
all 10187
spec 1933 127 2906
spec 10188 17 10189
spec 10160 1 10190
spec 10129 5 10191
mp 10044 10192 2906
mp 10103 10193 2906
subst 10078 127 10073 10089 10194
+ 1438 5
= 1 10077
= 10077 42
refl 1704
law 10199
subst 10198 70 1438 9148 10200
subst 10197 1704 10196 10201 10200
+ 5 1438
= 25 42
spec 15 5 2906
spec 10204 1438 10205
= 1757 25
refl 10072
law 10208
subst 10207 70 1438 9148 10209
subst 10076 10203 10196 10206 10210
subst 10076 10196 1704 10202 10211
subst 10076 1704 10073 10195 10212
mp 10074 10075 10213
intro 10214
mp 1939 10071 10215
intro 10216
mp 10070 2906 10217
intro 10218
gen 10219
mp 10046 10062 10220
intro 10221
dne 10222
intro 10223
gen 10224
gen 10225
gen 10226
mp 1946 10032 10227
intro 10228
+ 1895 1
= 10230 285
imp 10231 89
imp 1904 10232
imp 10233 89
imp 10234 89
all 10235
imp 10236 89
imp 473 10237
imp 10238 89
imp 1410 10239
imp 10240 89
imp 10127 1868
imp 10241 10242
imp 473 10243
imp 10157 1909
imp 10145 10245
imp 4179 10246
all 10247
imp 10184 89
imp 532 10249
imp 10250 89
imp 10183 10251
imp 10171 10252
imp 602 10253
all 10254
all 10255
spec 1927 127 2906
spec 10256 17 10257
spec 10248 5 10258
spec 10244 1 10259
mp 602 10260 9720
mp 1875 10261 2906
mp 1697 10262 2906
mp 1671 2906 2906
intro 10264
intro 10265
mp 1673 10263 10266
intro 10267
dne 10268
mp 1671 2906 10269
intro 10270
= 554 1
mp 1685 2906 2906
intro 10273
intro 10274
mp 1696 2906 10275
intro 10276
dne 10277
mp 942 10278 2906
spec 3 1 2906
= 554 13
= 462 1
spec 49 5 2906
= 462 1438
subst 10284 17 0 2906 9037
subst 10282 6817 0 10283 10285
refl 1670
law 10287
subst 10281 69 0 10286 10288
subst 10272 2 1 10280 10289
subst 10272 1 127 10279 10290
mp 1671 2906 10291
intro 10292
mp 1005 10271 10293
intro 10294
dne 10295
intro 10296
intro 10297
gen 10298
gen 10299
gen 10300
gen 10301
mp 1934 10229 10302
intro 10303
mp 1872 2906 2906
intro 10305
intro 10306
mp 1874 2906 10307
intro 10308
dne 10309
mp 602 10310 2906
= 554 142
imp 10312 89
imp 1952 10313
imp 10314 89
= 1953 285
imp 10316 89
all 10317
imp 10318 89
imp 10319 89
imp 1952 10320
imp 10321 89
imp 1894 10317
imp 10323 89
+ 2224 1
= 10325 621
imp 10326 89
imp 10133 10327
imp 10328 89
imp 1947 89
imp 3003 10330
+ 1895 5
= 10332 285
imp 10333 89
imp 620 10334
imp 10335 89
= 769 621
imp 10337 89
all 10338
imp 10339 89
+ 2224 17
= 10341 621
imp 10342 89
imp 10340 10343
imp 10344 89
+ 1769 1
= 10346 621
imp 10347 89
imp 10133 10348
imp 10349 89
imp 6991 1911
imp 10351 89
imp 10350 10352
imp 10345 10353
= 323 628
imp 10355 89
all 10356
imp 10357 89
+ 2265 127
= 10359 628
imp 10360 89
imp 10358 10361
imp 10362 89
= 7 628
imp 10364 89
all 10365
imp 10366 89
+ 9362 1
= 10368 628
imp 10369 89
imp 10367 10370
imp 10371 89
= 285 5
imp 3003 89
imp 10373 10374
imp 10375 89
imp 10372 10376
imp 10363 10377
all 10378
= 769 794
imp 10380 89
all 10381
imp 10382 89
+ 3640 17
= 10384 794
imp 10385 89
imp 10383 10386
imp 10387 89
= 7 794
imp 10389 89
all 10390
imp 10391 89
+ 9927 1
= 10393 794
imp 10394 89
imp 10392 10395
imp 10396 89
= 621 5
imp 10398 1911
imp 10399 89
imp 10397 10400
imp 10388 10401
all 10402
all 10403
= 769 827
imp 10405 89
all 10406
imp 10407 89
* 794 127
+ 10409 17
= 10410 827
imp 10411 89
imp 10408 10412
imp 10413 89
= 7 827
imp 10415 89
all 10416
imp 10417 89
+ 9948 1
= 10419 827
imp 10420 89
imp 10418 10421
imp 10422 89
imp 10423 1913
imp 10414 10424
all 10425
all 10426
all 10427
= 1896 1309
imp 10429 89
imp 1894 10430
imp 10431 89
= 1905 1309
imp 10433 89
imp 1904 10434
imp 10435 89
imp 10436 1913
imp 10432 10437
all 10438
all 10439
all 10440
all 10441
spec 1920 285 2906
spec 10442 142 10443
spec 10428 127 10444
spec 10404 5 10445
spec 10379 1 10446
spec 10354 17 10447
mp 10336 10448 2906
mp 10324 10449 2906
mp 1947 2906 2906
intro 10451
intro 10452
mp 10331 10450 10453
intro 10454
dne 10455
subst 10329 5 17 10456 2906
intro 10457
mp 1894 2906 2906
mp 10316 10459 2906
intro 10460
mp 10324 10458 10461
mp 1900 2906 10462
intro 10463
gen 10464
mp 10318 2906 10465
intro 10466
dne 10467
intro 10468
mp 10319 2906 2906
intro 10470
intro 10471
mp 10321 2906 10472
intro 10473
dne 10474
mp 10319 10469 10475
intro 10476
mp 1952 2906 2906
intro 10478
intro 10479
mp 10321 2906 10480
intro 10481
dne 10482
mp 1952 10477 10483
intro 10484
imp 1409 2909
imp 473 10322
imp 10487 89
imp 10486 10488
mp 10487 2906 2906
intro 10490
intro 10491
mp 10489 2906 10492
intro 10493
dne 10494
mp 473 10495 2906
mp 10322 10485 10496
intro 10497
mp 1865 2906 2906
intro 10499
intro 10500
mp 1867 2906 10501
intro 10502
dne 10503
mp 1865 10498 10504
intro 10505
mp 1863 2906 2906
intro 10507
intro 10508
mp 1867 2906 10509
intro 10510
dne 10511
mp 1863 10506 10512
intro 10513
mp 1868 10514 2906
mp 10315 2906 10515
intro 10516
gen 10517
mp 1870 10311 10518
intro 10519
dne 10520
intro 10521
intro 10522
intro 10523
gen 10524
gen 10525
gen 10526
gen 10527
mp 1928 10304 10528
intro 10529
= 285 208
imp 10531 89
all 10532
spec 451 142 2906
= 328 412
imp 10535 89
all 10536
imp 10537 89
= 328 322
imp 10539 89
all 10540
imp 10541 89
= 323 5
imp 10543 89
all 10544
imp 10545 89
imp 10546 361
imp 10542 10547
spec 4239 183 4240
spec 10548 142 10549
imp 112 356
spec 190 0 2906
spec 10551 17 10552
mp 9713 10553 9715
mp 10538 10550 10554
intro 10459
intro 10556
mp 1899 2906 10557
intro 10558
dne 10559
mp 1894 10555 10560
mp 4179 10534 10561
= 142 17
imp 1635 89
imp 10563 10564
imp 10565 89
= 323 6
imp 10567 89
all 10568
imp 10569 89
* 208 142
+ 10571 127
= 10572 621
imp 10573 89
imp 10570 10574
imp 10575 89
* 208 17
+ 10577 5
= 10578 621
imp 10579 89
imp 188 10580
imp 10581 89
= 128 285
imp 10583 89
all 10584
imp 10585 89
= 1403 127
imp 10587 89
all 10588
imp 10589 89
= 1528 5
imp 10591 89
all 10592
imp 10593 89
= 8 621
imp 10595 89
all 10596
imp 10597 89
= 285 1
imp 10598 10599
imp 10594 10600
spec 229 142 2906
spec 10601 17 10602
= 769 183
imp 10604 89
all 10605
imp 10606 89
* 6 127
+ 10608 17
= 10609 628
+ 58 142
= 10611 628
imp 10612 477
imp 10610 10613
imp 10607 10614
= 323 412
imp 10616 89
all 10617
imp 10618 89
* 183 5
+ 10620 127
= 10621 794
* 183 1
+ 10623 285
= 10624 794
imp 10625 219
imp 10622 10626
imp 10619 10627
all 10628
= 2575 322
imp 10630 89
all 10631
imp 10632 89
* 412 5
+ 10634 142
= 10635 827
= 691 827
imp 10637 219
imp 10636 10638
imp 10633 10639
all 10640
all 10641
= 673 1309
= 676 1309
imp 10644 219
imp 10643 10645
imp 671 10646
all 10647
all 10648
all 10649
= 673 1536
= 676 1536
imp 10652 219
imp 10651 10653
imp 671 10654
all 10655
all 10656
all 10657
all 10658
spec 685 621 2906
spec 10659 1 10660
spec 10650 5 10661
spec 10642 127 10662
spec 10629 17 10663
spec 10615 142 10664
mp 188 10665 2906
mp 10579 10666 2906
mp 10573 10667 2906
mp 10590 10603 10668
= 2575 183
imp 10670 89
all 10671
imp 10672 89
* 6 285
+ 10674 142
= 10675 628
+ 58 17
= 10677 628
imp 10678 10598
imp 10676 10679
imp 10673 10680
= 3017 412
imp 10682 89
all 10683
imp 10684 89
+ 10620 285
= 10686 794
+ 10623 127
= 10688 794
imp 10689 219
imp 10687 10690
imp 10685 10691
all 10692
= 3053 322
imp 10694 89
all 10695
imp 10696 89
+ 10634 621
= 10698 827
imp 10699 10638
imp 10697 10700
all 10701
all 10702
spec 10650 127 10661
spec 10703 5 10704
spec 10693 142 10705
spec 10681 17 10706
mp 10570 10707 2906
mp 10573 10708 2906
mp 10579 10709 2906
mp 10586 10669 10710
mp 10563 2906 10711
+ 10571 5
= 10572 10713
+ 1 142
= 10715 42
imp 10716 10563
= 5391 13
imp 10718 10373
all 10719
spec 46 127 2906
spec 10720 5 10721
spec 10717 10571 10722
= 10675 1
= 628 1
= 10609 10677
subst 4257 142 17 10711 4259
refl 10578
law 10728
subst 10726 17 142 10727 10729
= 1 10609
subst 10731 10578 621 2906 10729
subst 10725 10578 10713 10730 10732
subst 10724 621 10713 10733 2906
mp 10714 10723 10734
mp 1635 10712 10735
intro 10736
intro 10737
mp 10579 2906 2906
intro 10739
intro 10740
mp 10581 2906 10741
intro 10742
dne 10743
mp 10579 10738 10744
intro 10745
mp 188 2906 2906
intro 10747
intro 10748
mp 10581 2906 10749
intro 10750
dne 10751
mp 188 10746 10752
intro 10753
+ 1150 17
= 10755 628
imp 10756 89
imp 9695 10757
imp 10758 89
subst 10759 285 208 2906 2906
mp 10582 10754 10760
intro 10761
mp 10573 2906 2906
intro 10763
intro 10764
mp 10575 2906 10765
intro 10766
dne 10767
mp 10573 10762 10768
intro 10769
mp 10570 2906 2906
intro 10771
intro 10772
mp 10575 2906 10773
intro 10774
dne 10775
mp 10570 10770 10776
intro 10777
= 2575 5
imp 10779 89
all 10780
imp 10781 89
+ 7162 142
= 10783 628
imp 10784 89
imp 10782 10785
imp 10786 89
subst 10787 285 208 2906 2906
mp 10576 10778 10788
mp 10566 2906 10789
intro 10790
gen 10791
mp 10533 10562 10792
intro 10793
dne 10794
intro 10795
intro 10796
gen 10797
gen 10798
gen 10799
gen 10800
gen 10801
gen 10802
mp 1921 10530 10803
intro 10804
= 1670 142
imp 10806 89
imp 532 10807
imp 10808 89
imp 10809 89
all 10810
imp 10811 89
imp 10812 89
all 10813
imp 10814 89
imp 361 10815
spec 1682 5 2906
spec 10816 1 10817
mp 361 10818 6879
imp 10046 89
imp 1409 206
imp 1909 89
all 10822
imp 10823 89
imp 473 10824
imp 10825 89
imp 10821 10826
imp 10827 89
imp 10828 89
all 10829
imp 10830 89
spec 10829 5 2906
imp 1868 10241
imp 1909 10145
all 10834
imp 10251 10171
all 10836
all 10837
spec 1879 127 2906
spec 10838 17 10839
spec 10835 5 10840
spec 10833 1 10841
mp 1674 10842 2906
mp 1875 10832 10843
intro 10844
mp 10831 2906 10845
intro 10846
gen 10847
mp 1676 2906 10848
intro 10849
dne 10850
mp 10820 2906 10851
intro 10852
gen 10853
mp 1679 10819 10854
intro 10855
dne 10856
mp 1888 2906 10857
intro 10858
imp 206 1493
+ 2501 1
= 10861 17
imp 10862 89
imp 349 10863
imp 10864 89
imp 10865 89
all 10866
imp 10867 89
imp 361 10868
imp 10869 89
imp 10860 10870
imp 10871 89
spec 1886 0 2906
mp 10860 2906 7058
mp 361 4553 2906
mp 4180 10875 4568
intro 10876
dne 10877
intro 10878
mp 10869 10874 10879
intro 10880
mp 10872 10873 10881
intro 10882
mp 1888 2906 10883
intro 10884
mp 207 10859 10885
intro 10886
dne 10887
gen 10888
gen 10889
mp 1890 10805 10890
intro 10891
spec 4182 17 4183
= 328 183
imp 10894 89
all 10895
imp 10896 89
imp 201 361
imp 10897 10898
spec 4239 208 4240
spec 10899 17 10900
spec 10551 1 10552
mp 112 10902 6874
mp 356 10901 10903
mp 1673 2906 9724
intro 10905
dne 10906
mp 532 10904 10907
mp 602 10893 10908
subst 1684 17 0 2906 4596
mp 9708 10909 10910
intro 10911
dne 10912
intro 10913
mp 943 2906 10914
spec 1869 1 2906
mp 1674 10916 2906
intro 10917
intro 10918
mp 1872 10915 10919
intro 10920
intro 10921
gen 10922
gen 10923
gen 10924
gen 10925
mp 1880 10892 10926
intro 10927
+ 127 69
+ 0 70
= 10929 10930
imp 10931 89
all 10932
imp 10933 89
imp 10934 89
all 10935
imp 10936 89
spec 1767 1 2906
spec 1766 5 10938
+ 142 69
= 10940 10930
imp 10941 89
all 10942
imp 10943 89
imp 10944 89
all 10945
imp 10946 89
+ 142 70
= 10929 10948
imp 10949 89
all 10950
imp 10951 89
imp 10952 89
all 10953
imp 10954 89
+ 142 163
+ 285 370
= 10956 10957
imp 10958 89
all 10959
imp 10960 89
imp 10961 89
all 10962
imp 10963 89
+ 285 163
+ 17 370
= 10965 10966
imp 10967 89
all 10968
imp 10969 89
imp 10970 89
all 10971
imp 10972 89
= 10956 10966
imp 10974 89
all 10975
imp 10976 89
imp 10977 89
all 10978
imp 10979 89
imp 10973 10980
imp 10964 10981
+ 285 1801
= 10983 1812
imp 10984 89
all 10985
imp 10986 89
imp 10987 89
all 10988
imp 10989 89
= 10983 1803
imp 10991 89
all 10992
imp 10993 89
imp 10994 89
all 10995
imp 10996 89
imp 1810 10997
imp 10990 10998
all 10999
spec 1799 1 2906
spec 1798 5 11001
spec 11000 17 11002
spec 10982 0 11003
+ 127 70
= 10940 11005
imp 11006 89
all 11007
imp 11008 89
imp 11009 89
all 11010
imp 11011 89
= 1757 10957
imp 11013 89
all 11014
imp 11015 89
imp 11016 89
all 11017
imp 11018 89
imp 10973 11019
spec 1822 1 2906
spec 1821 17 11021
spec 11020 5 11022
= 70 285
imp 11024 89
all 11025
imp 11026 89
+ 285 9362
+ 17 1579
= 11028 11029
imp 11030 89
all 11031
imp 11032 89
imp 11033 89
all 11034
imp 11035 89
imp 11036 10973
imp 11027 11037
= 370 621
imp 11039 89
all 11040
imp 11041 89
+ 127 9927
+ 17 2167
= 11043 11044
imp 11045 89
all 11046
imp 11047 89
imp 11048 89
all 11049
imp 11050 89
imp 11051 1810
imp 11042 11052
all 11053
spec 1832 1 2906
spec 1831 127 11055
spec 11054 17 11056
spec 11038 5 11057
mp 1842 2906 2906
intro 11059
intro 11060
mp 1844 2906 11061
intro 11062
dne 11063
mp 606 2906 2906
intro 11065
intro 11066
mp 1841 11064 11067
intro 11068
dne 11069
mp 606 11058 11070
mp 1778 11071 2906
mp 11012 11023 11072
mp 10955 11004 11073
spec 1835 1 2906
spec 1834 17 11075
mp 525 2906 2906
intro 11077
intro 11078
mp 1844 2906 11079
intro 11080
dne 11081
mp 525 11076 11082
mp 10947 11074 11083
mp 10937 10939 11084
mp 397 2906 11085
mp 606 2906 11070
imp 2003 525
imp 481 11088
all 11089
imp 11090 89
imp 11027 11091
imp 11092 89
imp 11093 89
imp 9160 11094
mp 11093 2906 2906
intro 11096
intro 11097
mp 11095 2906 11098
intro 11099
dne 11100
mp 11090 2906 2906
intro 11102
intro 11103
mp 11092 11101 11104
intro 11105
dne 11106
spec 11089 1 11107
+ 285 69
= 11109 10930
imp 11110 89
all 11111
imp 11112 89
imp 11113 89
all 11114
imp 11115 89
spec 1766 127 10938
= 11109 10948
imp 11118 89
all 11119
imp 11120 89
imp 11121 89
all 11122
imp 11123 89
+ 621 163
= 11125 10957
imp 11126 89
all 11127
imp 11128 89
imp 11129 89
all 11130
imp 11131 89
= 11125 10966
imp 11133 89
all 11134
imp 11135 89
imp 11136 89
all 11137
imp 11138 89
imp 10973 11139
imp 11132 11140
+ 628 1801
= 11142 1812
imp 11143 89
all 11144
imp 11145 89
imp 11146 89
all 11147
imp 11148 89
= 11142 1803
imp 11150 89
all 11151
imp 11152 89
imp 11153 89
all 11154
imp 11155 89
imp 1810 11156
imp 11149 11157
all 11158
spec 1798 127 11001
spec 11159 17 11160
spec 11141 0 11161
+ 285 70
= 10940 11163
imp 11164 89
all 11165
imp 11166 89
imp 11167 89
all 11168
imp 11169 89
spec 11020 127 11022
= 70 621
imp 11172 89
all 11173
imp 11174 89
= 9928 11044
imp 11176 89
all 11177
imp 11178 89
imp 11179 89
all 11180
imp 11181 89
imp 11182 10973
imp 11175 11183
= 370 628
imp 11185 89
all 11186
imp 11187 89
+ 127 9948
+ 17 2815
= 11189 11190
imp 11191 89
all 11192
imp 11193 89
imp 11194 89
all 11195
imp 11196 89
imp 11197 1810
imp 11188 11198
all 11199
spec 1831 142 11055
spec 11200 17 11201
spec 11184 127 11202
mp 481 11203 2906
+ 142 1579
= 11028 11205
imp 11206 89
all 11207
imp 11208 89
imp 11209 89
all 11210
imp 11211 89
+ 621 9927
= 11213 11044
imp 11214 89
all 11215
imp 11216 89
imp 11217 89
all 11218
imp 11219 89
+ 17 9927
+ 621 2167
= 11221 11222
imp 11223 89
all 11224
imp 11225 89
imp 11226 89
all 11227
imp 11228 89
imp 11220 11229
+ 17 9948
= 11231 9950
imp 11232 89
all 11233
imp 11234 89
imp 11235 89
all 11236
imp 11237 89
imp 11197 11238
all 11239
spec 1822 142 2906
spec 11240 127 11241
spec 11230 17 11242
mp 11212 11243 2906
mp 9924 11204 11244
mp 11170 11171 11245
mp 11124 11162 11246
mp 525 11076 2906
mp 10947 11247 11248
mp 11116 11117 11249
mp 606 11108 11250
mp 481 11251 2906
intro 11252
intro 11253
gen 11254
mp 1847 11087 11255
intro 11256
mp 1850 11086 11257
intro 11258
intro 11259
intro 11260
gen 11261
gen 11262
gen 11263
gen 11264
mp 1859 10928 11265
intro 11266
+ 0 1006
= 1802 11268
imp 11269 89
all 11270
imp 11271 89
imp 11272 89
all 11273
imp 11274 89
+ 17 4646
= 11276 1758
imp 11277 89
all 11278
imp 11279 89
spec 11273 0 2906
+ 5 6889
= 11282 10930
spec 11278 1 2906
= 11276 1
+ 0 163
= 1 11286
= 11286 1
+ 0 1438
spec 3 1438 2906
= 11286 2
refl 10930
law 11292
subst 11291 70 1438 9148 11293
subst 11288 11289 1438 11290 11294
subst 11287 10930 1438 11295 11293
subst 6882 1438 10930 11296 9148
subst 1910 70 10930 11297 6898
+ 5 0
add0 5
law 11300
= 11276 25
refl 11282
law 11303
subst 11302 6889 0 6891 11304
subst 11285 11299 5 11301 11305
subst 11285 5 10930 11298 11306
mp 11283 11284 11307
intro 11308
mp 11280 11281 11309
intro 11310
mp 11275 2906 11311
intro 11312
gen 11313
mp 1038 2906 11314
intro 11315
dne 11316
intro 11317
gen 11318
gen 11319
mp 1836 11267 11320
intro 11321
+ 127 1579
= 9916 11323
imp 11324 89
all 11325
imp 11326 89
imp 11327 89
all 11328
imp 11329 89
+ 142 2167
= 9928 11331
imp 11332 89
all 11333
imp 11334 89
imp 11335 89
all 11336
imp 11337 89
+ 621 9948
+ 285 2815
= 11339 11340
imp 11341 89
all 11342
imp 11343 89
imp 11344 89
all 11345
imp 11346 89
* 628 462
+ 285 11348
= 11349 11331
imp 11350 89
all 11351
imp 11352 89
spec 11345 69 2906
* 621 69
+ 142 11355
* 621 70
+ 127 11357
= 11356 11358
spec 11351 70 2906
= 11349 1
* 9360 5
+ 142 11362
* 628 127
* 11364 17
+ 285 11365
= 11366 1
+ 285 9360
= 11368 1
= 9916 1
+ 127 9361
* 11364 5
+ 142 11372
= 11373 1
* 17 621
* 1 11375
+ 11376 127
* 628 163
+ 142 11378
= 1 11379
= 11379 1
+ 127 11376
= 143 10715
spec 15 127 2906
spec 11383 11376 11384
= 11379 143
= 11378 1
* 621 1438
* 628 2487
= 11389 1
* 1 9360
* 5 11364
= 11392 59
* 1 628
= 2167 11394
spec 66 621 2906
spec 11395 17 11396
refl 11391
law 11398
subst 11393 9360 11375 11397 11399
* 5433 17
* 862 1
* 5 2167
= 11402 11403
spec 85 621 8533
spec 11404 17 11405
* 1579 17
* 9927 127
= 11408 1150
spec 11395 1 11396
refl 11407
law 11411
subst 11409 1579 5433 11410 11412
= 1 11408
* 9927 1
* 628 59
= 11415 11416
* 9948 1
* 794 59
= 11418 11419
all 11420
spec 86 621 2906
spec 11421 1 11422
spec 11417 17 11423
subst 11414 11407 11388 11424 11412
subst 11390 11407 11401 11413 11425
subst 11390 11401 11391 11406 11426
subst 11390 11391 11376 11400 11427
= 11378 2167
refl 11357
law 11430
subst 11429 70 1438 9148 11431
subst 11387 11388 11376 11428 11432
refl 11358
law 11434
subst 11386 11357 11376 11433 11435
subst 11381 11382 11377 11385 11436
subst 11380 11358 11377 11437 11435
= 11373 143
= 11372 1
* 11375 1
* 6612 5
= 11442 1
* 17 5433
* 127 862
= 11445 1
* 1438 621
spec 9506 621 9507
* 70 621
* 163 628
= 11450 11394
refl 11449
law 11452
subst 11451 70 1438 9148 11453
= 1 11450
spec 8549 621 9518
subst 11455 11449 11444 11456 11453
subst 11446 11449 11447 11454 11457
subst 11446 11447 11376 11448 11458
* 17 1579
* 127 9927
= 11461 370
refl 11460
law 11463
subst 11462 1579 5433 11410 11464
* 6612 1
* 127 2167
= 11466 11467
spec 9516 621 9517
spec 11468 1 11469
subst 11443 11460 11444 11465 11470
subst 11443 11444 11376 11459 11471
= 11372 64
refl 9361
law 11474
subst 11473 9360 11375 11397 11475
subst 11440 11441 11376 11472 11476
refl 11371
law 11478
subst 11439 9361 11376 11477 11479
subst 11374 11382 11377 11385 11480
subst 11374 11377 11358 11438 11481
+ 142 64
= 9916 11483
= 1 11364
refl 9360
law 11486
subst 11485 9360 285 2906 11487
refl 1771
law 11489
subst 11484 285 9360 11488 11490
subst 11370 11371 11358 11482 11491
subst 11369 1771 11358 11492 2906
+ 285 1438
= 11366 11494
refl 11363
law 11496
subst 11495 9360 285 2906 11497
subst 11367 1770 11358 11493 11498
* 5 11375
+ 11500 142
= 1 11366
+ 142 11500
spec 5437 11500 5438
= 11366 1403
= 11365 1
* 11375 5
* 6612 17
= 11508 1
* 17 1049
* 127 5588
= 11511 1
* 8529 621
= 9497 9523
spec 8550 17 8551
spec 11514 621 11515
* 69 621
* 462 628
= 11518 11394
refl 11517
law 11520
subst 11519 69 8529 9030 11521
= 1 11518
= 1295 9486
spec 9516 5 9517
spec 11524 621 11525
subst 11523 11517 11510 11526 11521
subst 11512 11517 11513 11522 11527
subst 11512 11513 11500 11516 11528
* 17 9362
* 628 17
* 127 11531
= 11532 370
spec 11395 5 11396
refl 11530
law 11535
subst 11533 9362 1049 11534 11536
spec 11468 5 11469
subst 11509 11530 11510 11537 11538
subst 11509 11510 11500 11529 11539
= 11365 1438
refl 11362
law 11542
subst 11541 9360 11375 11397 11543
subst 11506 11507 11500 11540 11544
subst 11505 11362 11500 11545 11497
subst 11367 11503 11501 11504 11546
subst 11502 11363 11501 11547 11497
= 11349 1403
= 11348 1
* 621 8529
* 628 2023
= 11552 1
* 5 9360
* 17 11364
= 11555 70
refl 11554
law 11557
subst 11556 9360 11375 11397 11558
* 1049 17
* 5588 1
* 17 2167
= 11561 11562
spec 8550 621 8551
spec 11563 17 11564
* 9362 17
* 11531 127
= 11567 1150
refl 11566
law 11569
subst 11568 9362 1049 11534 11570
= 1 11567
* 11531 1
* 628 70
= 11573 11574
spec 11421 5 11422
spec 11575 17 11576
subst 11572 11566 11551 11577 11570
subst 11553 11566 11560 11571 11578
subst 11553 11560 11554 11565 11579
subst 11553 11554 11500 11559 11580
= 11348 2167
refl 11355
law 11583
subst 11582 69 8529 9030 11584
subst 11550 11551 11500 11581 11585
refl 11356
law 11587
subst 11549 11355 11500 11586 11588
subst 11361 11503 11501 11504 11589
subst 11361 11501 11363 11548 11590
subst 11361 11363 11358 11499 11591
mp 11359 11360 11592
intro 11593
mp 11353 11354 11594
intro 11595
mp 11347 2906 11596
intro 11597
gen 11598
mp 1774 2906 11599
intro 11600
dne 11601
mp 11338 2906 11602
intro 11603
gen 11604
mp 1777 2906 11605
intro 11606
dne 11607
mp 11330 2906 11608
intro 11609
gen 11610
mp 1826 2906 11611
intro 11612
dne 11613
intro 11614
intro 11615
gen 11616
gen 11617
gen 11618
gen 11619
mp 1833 11322 11620
intro 11621
spec 9922 1 2906
= 1803 1802
spec 9910 5 2906
+ 142 5136
= 1 11626
refl 1802
law 11628
subst 11627 1802 1803 2906 11629
mp 11624 11625 11630
intro 11631
mp 9912 11623 11632
intro 11633
mp 9924 2906 11634
intro 11635
gen 11636
mp 1806 2906 11637
intro 11638
dne 11639
mp 9915 2906 11640
intro 11641
gen 11642
mp 1809 2906 11643
intro 11644
dne 11645
intro 11646
gen 11647
gen 11648
gen 11649
mp 1823 11622 11650
intro 11651
= 11028 11323
imp 11653 89
all 11654
imp 11655 89
imp 11656 89
all 11657
imp 11658 89
= 11213 11331
imp 11660 89
all 11661
imp 11662 89
imp 11663 89
all 11664
imp 11665 89
+ 628 9948
= 11667 11340
imp 11668 89
all 11669
imp 11670 89
imp 11671 89
all 11672
imp 11673 89
+ 794 8257
+ 621 2883
= 11675 11676
imp 11677 89
all 11678
imp 11679 89
imp 11680 89
all 11681
imp 11682 89
* 794 148
+ 628 11684
= 11685 11340
imp 11686 89
all 11687
imp 11688 89
spec 11681 150 2906
* 628 150
+ 621 11691
* 628 25
+ 142 11693
= 11692 11694
spec 11687 25 2906
= 11685 1
+ 621 11364
+ 11698 9927
* 794 142
+ 628 11700
* 794 17
+ 11701 11702
= 11703 1
+ 285 11531
+ 11705 9927
+ 621 10409
+ 11707 11702
= 11708 1
+ 9928 11531
+ 621 11702
+ 11711 10409
= 11712 1
+ 11331 11531
+ 285 9948
+ 11715 10409
= 11716 1
+ 5588 142
+ 11394 11718
* 794 150
+ 285 11720
= 1 11721
= 11721 1
+ 11394 5588
+ 142 11724
+ 1120 5591
+ 285 11726
= 11727 1
+ 142 5588
+ 11394 11729
+ 285 5591
+ 1120 11731
+ 1120 1
= 11732 11733
spec 5437 5588 5438
refl 11730
law 11736
subst 11734 11729 11718 11735 11737
+ 285 11733
+ 1120 1403
= 11739 11740
+ 621 8
+ 5 1528
= 11742 11743
all 11744
spec 34 142 2906
spec 11745 11394 11746
spec 11741 5588 11747
subst 11728 11730 11719 11738 11748
= 11721 1403
= 11720 1
* 628 42
+ 5 127
* 794 11753
= 11754 1
+ 2167 11531
+ 9948 10409
= 11757 1
+ 11394 11531
+ 1120 10409
= 11760 11733
* 1 794
= 2815 11762
spec 66 628 2906
spec 11763 17 11764
refl 11759
law 11766
subst 11761 11531 5588 11765 11767
+ 1 10409
= 11757 11769
spec 11763 1 11764
refl 11756
law 11772
subst 11770 2167 11394 11771 11773
subst 11758 11759 11724 11768 11774
* 794 8
+ 9948 2815
= 11776 11777
* 827 8
+ 8257 2883
= 11779 11780
all 11781
spec 74 628 2906
spec 11782 1 11783
spec 11778 17 11784
subst 11755 11756 11724 11775 11785
= 11720 2815
spec 6155 1 6156
refl 11693
law 11789
subst 11787 25 42 11788 11790
subst 11751 11752 11724 11786 11791
refl 11694
law 11793
subst 11750 11693 11724 11792 11794
subst 11723 11725 11719 11749 11795
subst 11722 11694 11719 11796 11794
+ 11394 142
+ 11798 5588
+ 1120 285
+ 11800 5591
= 11801 1
+ 11800 1
= 11803 11740
* 17 827
+ 11805 5
+ 11806 1
+ 11805 8
= 11807 11808
all 11809
spec 23 11394 2906
spec 11810 142 11811
spec 11804 5588 11812
subst 11802 11730 11719 11738 11813
+ 11798 11531
+ 11800 10409
= 11816 11803
refl 11815
law 11818
subst 11817 11531 5588 11765 11819
= 11716 11769
= 11715 1
+ 142 11394
spec 5437 11394 5438
= 11715 1403
refl 11331
law 11826
subst 11825 2167 11394 11771 11827
subst 11822 11823 11798 11824 11828
refl 11714
law 11830
subst 11821 11331 11798 11829 11831
subst 11717 11815 11799 11820 11832
subst 11717 11799 11719 11814 11833
subst 11717 11719 11694 11797 11834
= 11712 11769
refl 11710
law 11837
subst 11836 9928 11331 2906 11838
subst 11713 11714 11694 11835 11839
+ 5588 285
+ 862 11841
= 1 11712
+ 862 285
+ 11844 5588
* 17 794
+ 11846 621
+ 11847 5591
= 11848 1
+ 285 5588
+ 862 11850
+ 621 5591
+ 11846 11852
+ 11846 1
= 11853 11854
spec 5406 5588 5407
refl 11851
law 11857
subst 11855 11850 11841 11856 11858
+ 11847 1
+ 11846 1528
= 11860 11861
* 127 827
+ 11863 5
+ 11864 1
+ 11863 8
= 11865 11866
all 11867
spec 23 862 2906
spec 11868 285 11869
spec 11862 5588 11870
subst 11849 11851 11842 11859 11871
+ 11844 11531
+ 11847 10409
= 11874 11860
refl 11873
law 11876
subst 11875 11531 5588 11765 11877
= 11711 1
+ 285 862
spec 5406 862 5407
= 11711 1528
spec 11763 5 11764
refl 9928
law 11884
subst 11882 9927 862 11883 11885
subst 11879 11880 11844 11881 11886
subst 11836 9928 11844 11887 11838
subst 11713 11873 11845 11878 11888
subst 11713 11845 11842 11872 11889
subst 11843 11710 11842 11890 11838
+ 11841 862
+ 5591 621
+ 11893 11846
= 11894 1
+ 5588 11844
+ 5591 11854
+ 5591 1
+ 11846 11898
= 11897 11899
+ 5616 8
+ 5616 1
+ 5 11902
= 11901 11903
all 11904
spec 34 5588 2906
spec 11905 862 11906
spec 11900 285 11907
+ 5588 11880
+ 621 11846
+ 5591 11910
= 11911 11898
refl 11909
law 11913
subst 11912 11880 11844 11881 11914
+ 11893 1
+ 5591 1528
= 11916 11917
+ 5616 5
+ 11919 1
= 11920 11901
all 11921
spec 23 5588 2906
spec 11922 285 11923
spec 11918 862 11924
subst 11895 11909 11896 11915 11925
subst 11895 11896 11842 11908 11926
+ 11841 9927
+ 11893 11702
= 11929 11916
refl 11928
law 11931
subst 11930 9927 862 11883 11932
+ 1 11702
= 11708 11934
= 11707 1
= 11707 1528
refl 11705
law 11938
subst 11937 11531 5588 11765 11939
subst 11936 11850 11841 11856 11940
refl 11706
law 11942
subst 11935 11705 11841 11941 11943
subst 11709 11928 11892 11933 11944
subst 11709 11892 11842 11927 11945
subst 11709 11842 11710 11891 11946
subst 11709 11710 11694 11840 11947
= 11703 11934
refl 11699
law 11950
subst 11949 11698 11705 2906 11951
subst 11704 11706 11694 11948 11952
+ 6612 621
+ 862 11954
= 1 11703
+ 11954 862
* 142 794
+ 11958 628
+ 11959 11846
= 11960 1
+ 862 621
+ 6612 11962
+ 11958 11854
+ 11958 1
+ 11846 11965
= 11964 11966
* 285 827
+ 11968 8
+ 11968 1
+ 5 11970
= 11969 11971
all 11972
spec 34 6612 2906
spec 11973 862 11974
spec 11967 621 11975
+ 621 862
+ 6612 11977
+ 628 11846
+ 11958 11979
= 11980 11965
+ 1 628
= 2122 11982
spec 15 621 2906
spec 11983 862 11984
refl 11978
law 11986
subst 11981 11977 11962 11985 11987
+ 11959 1
+ 11958 2122
= 11989 11990
+ 11968 5
+ 11992 1
= 11993 11969
all 11994
spec 23 6612 2906
spec 11995 621 11996
spec 11991 862 11997
subst 11961 11978 11963 11988 11998
subst 11961 11963 11955 11976 11999
+ 11954 9927
+ 11959 11702
= 12002 11989
refl 12001
law 12004
subst 12003 9927 862 11883 12005
= 11701 1
+ 621 6612
spec 11983 6612 11984
= 11701 2122
spec 11763 127 11764
refl 11698
law 12012
subst 12010 11364 6612 12011 12013
subst 12007 12008 11954 12009 12014
subst 11949 11698 11954 12015 11951
subst 11704 12001 11957 12006 12016
subst 11704 11957 11955 12000 12017
subst 11956 11699 11955 12018 11951
+ 862 6612
+ 621 12020
+ 11846 11958
+ 628 12022
= 12023 1
+ 862 12008
+ 628 11958
+ 11846 12026
= 12027 11854
refl 12025
law 12029
subst 12028 12008 11954 12009 12030
+ 628 11854
+ 11846 2122
= 12032 12033
+ 794 8
+ 5 2769
= 12035 12036
all 12037
spec 34 621 2906
spec 12038 862 12039
spec 12034 6612 12040
subst 12024 12025 11955 12031 12041
= 11685 2122
= 11684 1
* 628 11753
+ 17 142
* 794 12046
= 12047 1
+ 9927 11364
+ 11702 11700
= 12050 1
+ 862 11364
+ 11846 11700
= 12053 11854
refl 12052
law 12055
subst 12054 11364 6612 12011 12056
+ 1 11700
= 12050 12058
refl 12049
law 12060
subst 12059 9927 862 11883 12061
subst 12051 12052 12020 12057 12062
* 794 25
+ 11702 2815
= 12064 12065
spec 11782 5 11783
spec 12066 127 12067
subst 12048 12049 12020 12063 12068
= 11684 2815
spec 11383 5 11384
refl 11691
law 12072
subst 12070 150 11753 12071 12073
subst 12044 12045 12020 12069 12074
refl 11692
law 12076
subst 12043 11691 12020 12075 12077
subst 11697 12021 11955 12042 12078
subst 11697 11955 11699 12019 12079
subst 11697 11699 11694 11953 12080
mp 11695 11696 12081
intro 12082
mp 11689 11690 12083
intro 12084
mp 11683 2906 12085
intro 12086
gen 12087
mp 11334 2906 12088
intro 12089
dne 12090
mp 11674 2906 12091
intro 12092
gen 12093
mp 11337 2906 12094
intro 12095
dne 12096
mp 11666 2906 12097
intro 12098
gen 12099
mp 1774 2906 12100
intro 12101
dne 12102
mp 11659 2906 12103
intro 12104
gen 12105
mp 1777 2906 12106
intro 12107
dne 12108
intro 12109
intro 12110
gen 12111
gen 12112
gen 12113
gen 12114
mp 1800 11652 12115
intro 12116
+ 127 161
= 1006 12118
imp 12119 89
all 12120
imp 12121 89
= 1006 161
imp 12123 89
all 12124
imp 12125 89
+ 142 5
= 1342 12127
imp 12128 89
all 12129
imp 12130 89
= 1342 142
imp 12132 89
all 12133
imp 12134 89
imp 12131 12135
imp 1346 12136
= 1579 18
imp 12138 89
all 12139
imp 12140 89
= 1579 17
imp 12142 89
all 12143
imp 12144 89
imp 12141 12145
imp 1622 12146
all 12147
spec 1755 127 2906
spec 12148 17 12149
spec 12137 163 12150
= 163 163
spec 12124 5 2906
refl 163
law 12154
mp 12152 12153 12155
intro 12156
mp 12126 12151 12157
= 370 1757
spec 12120 1 2906
= 1 12118
refl 1757
law 12162
subst 12161 1757 1758 2906 12163
+ 0 1801
= 1 12165
= 12165 1
+ 0 1150
spec 3 1150 2906
= 12165 2
refl 1758
law 12171
subst 12170 370 1150 8581 12172
subst 12167 12168 1150 12169 12173
subst 12166 1758 1150 12174 12172
subst 4645 1150 1758 12175 8581
subst 4645 1758 1757 12164 12176
mp 12159 12160 12177
intro 12178
mp 12122 12158 12179
mp 1827 2906 12180
intro 12181
gen 12182
mp 1761 2906 12183
intro 12184
dne 12185
mp 374 2906 12186
intro 12187
gen 12188
mp 1764 2906 12189
intro 12190
dne 12191
intro 12192
gen 12193
gen 12194
mp 1768 12117 12195
intro 12196
+ 5 17
= 370 12198
imp 12199 89
all 12200
imp 12201 89
= 1006 17
imp 12203 89
all 12204
imp 12205 89
= 1006 18
imp 12207 89
all 12208
imp 12209 89
imp 12210 1010
imp 12206 12211
= 1342 18
imp 12213 89
all 12214
imp 12215 89
imp 12216 1346
imp 1450 12217
all 12218
spec 1750 17 2906
spec 12219 1 12220
spec 12212 5 12221
mp 1043 12222 2906
spec 10204 1 10205
subst 1010 8 13 12224 2906
mp 12202 12223 12225
intro 12226
intro 12227
gen 12228
gen 12229
gen 12230
mp 1756 12197 12231
intro 12232
= 1006 2221
imp 12234 89
all 12235
= 1342 127
imp 12237 89
all 12238
imp 12239 89
+ 7283 1
= 12241 142
imp 12242 89
all 12243
imp 12244 89
spec 102 142 2906
subst 1622 0 17 10910 12246
intro 12247
= 128 0
imp 12249 89
all 12250
imp 12251 89
spec 1658 17 2906
+ 127 142
+ 12254 1
+ 0 142
= 12255 12256
imp 12257 89
all 12258
imp 12259 89
+ 12127 1
= 12261 3005
imp 12262 89
all 12263
imp 12264 89
= 143 0
imp 12266 89
all 12267
imp 12268 89
imp 12265 12269
+ 584 1
= 12271 18
imp 12272 89
all 12273
imp 12274 89
imp 12275 6855
all 12276
spec 181 17 2906
spec 12277 0 12278
spec 12270 127 12279
= 12241 12256
imp 12281 89
all 12282
imp 12283 89
= 12255 7283
imp 12285 89
all 12286
imp 12287 89
+ 142 285
+ 12289 1
= 12290 7403
imp 12291 89
all 12292
imp 12293 89
+ 7403 1
= 12295 5
imp 12296 89
all 12297
imp 12298 89
= 12290 5
imp 12300 89
all 12301
imp 12302 89
imp 12299 12303
imp 12294 12304
+ 0 127
+ 285 621
+ 12307 1
= 12308 17
imp 12309 89
all 12310
imp 12311 89
= 12308 5
imp 12313 89
all 12314
imp 12315 89
imp 123 12316
imp 12312 12317
all 12318
+ 17 127
spec 140 12320 2906
spec 12319 2221 12321
spec 12305 12306 12322
= 12320 2221
= 12254 1
imp 12325 12303
spec 125 12320 2906
spec 12326 2221 12327
spec 11383 17 11384
refl 2221
law 12330
subst 7284 2221 12320 12329 12331
mp 12324 12328 12332
mp 12288 12323 12333
= 143 12256
imp 12335 89
all 12336
imp 12337 89
= 12295 285
imp 12339 89
all 12340
imp 12341 89
imp 6859 12299
imp 12342 12343
+ 621 285
+ 12345 1
= 12346 17
imp 12347 89
all 12348
imp 12349 89
= 12346 5
imp 12351 89
all 12352
imp 12353 89
imp 123 12354
imp 12350 12355
all 12356
spec 140 2221 2906
spec 12357 127 12358
spec 12344 12306 12359
mp 12245 12360 2906
= 127 12306
= 142 1
imp 12363 6859
spec 125 127 2906
spec 12364 12306 12365
= 1 12256
spec 3 127 2906
refl 12306
law 12369
subst 12367 12306 127 12368 12370
mp 12362 12366 12371
mp 12338 12361 12372
mp 12284 12334 12373
mp 12260 12280 12374
mp 12252 12253 12375
mp 942 12248 12376
intro 12377
= 10346 142
imp 12379 89
all 12380
imp 12381 89
= 12241 1769
imp 12383 89
all 12384
imp 12385 89
= 12295 9360
imp 12387 89
all 12388
imp 12389 89
+ 9360 1
= 12391 5
imp 12392 89
all 12393
imp 12394 89
imp 12395 12299
imp 12390 12396
spec 12357 1006 12358
spec 12397 127 12398
= 2221 1006
= 7283 1
imp 12401 12299
spec 125 2221 2906
spec 12402 1006 12403
= 1 1769
refl 1006
law 12406
subst 12405 1006 2221 2906 12407
mp 12400 12404 12408
mp 12386 12399 12409
= 10134 142
imp 12411 89
all 12412
imp 12413 89
= 10346 5136
imp 12415 89
all 12416
imp 12417 89
= 12391 8358
imp 12419 89
all 12420
imp 12421 89
+ 8358 1
= 12423 5
imp 12424 89
all 12425
imp 12426 89
imp 12427 12395
imp 12422 12428
+ 11364 1
= 12430 17
imp 12431 89
all 12432
imp 12433 89
= 12430 5
imp 12435 89
all 12436
imp 12437 89
imp 123 12438
imp 12434 12439
all 12440
spec 140 1006 2906
spec 12441 1801 12442
spec 12429 127 12443
= 1403 285
imp 12445 89
all 12446
imp 12447 89
= 1528 621
imp 12449 89
all 12450
imp 12451 89
= 12391 9362
imp 12453 89
all 12454
imp 12455 89
imp 123 12456
imp 12452 12457
= 2122 628
imp 12459 89
all 12460
imp 12461 89
+ 11531 1
= 12463 9927
imp 12464 89
all 12465
imp 12466 89
imp 123 12467
imp 12462 12468
all 12469
= 2769 127
imp 12471 89
all 12472
imp 12473 89
+ 11702 1
= 12475 163
imp 12476 89
all 12477
imp 12478 89
imp 123 12479
imp 12474 12480
all 12481
all 12482
spec 172 142 2906
spec 12483 142 12484
spec 12470 1 12485
spec 12458 5 12486
spec 107 142 2906
mp 12448 12487 12488
imp 401 393
spec 221 5 2906
spec 12490 1 12491
mp 215 12492 2906
mp 219 12489 12493
mp 12418 12444 12494
= 1801 127
= 5136 1
imp 12497 12427
spec 125 1801 2906
spec 12498 127 12499
mp 12496 12500 2906
mp 12414 12495 12501
mp 12382 12410 12502
mp 12245 12378 12503
mp 12240 2906 12504
intro 12505
= 1579 142
imp 12507 89
all 12508
imp 12509 89
spec 12508 1 2906
= 9908 7283
+ 1 9362
= 12513 10715
= 9362 142
imp 12514 12515
+ 1 11531
= 12517 13
= 11531 5
imp 12518 12519
all 12520
spec 46 1342 2906
spec 12521 127 12522
spec 12516 142 12523
= 11028 1
+ 5136 1342
+ 8358 9362
= 12527 1
* 285 25
* 621 150
= 12530 1
= 12530 1579
refl 12529
law 12533
subst 12532 25 5 2906 12534
subst 12531 1769 7283 2906 12535
= 1 12530
* 621 128
+ 8358 1579
= 12538 12539
* 628 8
+ 9927 2167
= 12541 12542
all 12543
spec 74 285 2906
spec 12544 17 12545
spec 12540 1 12546
subst 12537 12529 12526 12547 12534
subst 12528 12529 7283 12536 12548
= 11028 12513
= 1 8358
refl 5136
law 12552
subst 12551 5136 142 2906 12553
refl 9908
law 12555
subst 12550 142 5136 12554 12556
subst 12525 12526 7283 12549 12557
mp 12512 12524 12558
mp 12237 12511 12559
intro 12560
mp 12510 2906 12561
intro 12562
gen 12563
mp 122 2906 12564
intro 12565
dne 12566
mp 12240 2906 12567
intro 12568
mp 215 12506 12569
intro 12570
dne 12571
mp 12240 2906 12572
intro 12573
gen 12574
mp 12236 2906 12575
intro 12576
dne 12577
mp 12206 2906 12578
intro 12579
gen 12580
mp 373 2906 12581
intro 12582
dne 12583
intro 12584
intro 12585
gen 12586
gen 12587
gen 12588
mp 1751 12233 12589
intro 12590
mp 1726 2906 2906
intro 12592
intro 12593
mp 1728 2906 12594
intro 12595
dne 12596
mp 397 2906 2906
intro 12598
intro 12599
mp 1725 12597 12600
intro 12601
dne 12602
mp 397 2906 12603
mp 1728 2906 11079
intro 12605
dne 12606
mp 525 2906 12607
imp 606 525
imp 481 12609
all 12610
imp 12611 89
imp 9042 12612
imp 12613 89
imp 12614 89
imp 9160 12615
mp 12614 2906 2906
intro 12617
intro 12618
mp 12616 2906 12619
intro 12620
dne 12621
mp 12611 2906 2906
intro 12623
intro 12624
mp 12613 12622 12625
intro 12626
dne 12627
spec 12610 1 12628
mp 606 12629 2906
mp 525 12630 2906
intro 12631
intro 12632
gen 12633
mp 1732 12608 12634
intro 12635
mp 1735 12604 12636
intro 12637
intro 12638
gen 12639
gen 12640
gen 12641
mp 1742 12591 12642
intro 12643
imp 1697 89
all 12645
imp 12646 89
imp 10127 89
all 12648
imp 12649 89
spec 12648 1 2906
imp 1868 10127
imp 1909 10157
all 12653
imp 10251 10183
all 12655
all 12656
spec 1701 127 2906
spec 12657 17 12658
spec 12654 5 12659
spec 12652 1 12660
mp 1674 12661 2906
mp 1697 12651 12662
intro 12663
mp 12650 2906 12664
intro 12665
gen 12666
mp 1676 2906 12667
intro 12668
dne 12669
mp 12647 2906 12670
intro 12671
gen 12672
mp 1679 10819 12673
intro 12674
dne 12675
mp 1718 2906 12676
intro 12677
= 5 5
imp 206 12679
+ 59 17
= 12681 17
imp 12682 89
all 12683
imp 12684 89
imp 12685 89
imp 201 12686
imp 12687 89
imp 361 12688
imp 12689 89
imp 12680 12690
imp 12691 89
spec 1716 5 2906
intro 5091
mp 12680 2906 12694
mp 12689 12695 10879
intro 12696
mp 12692 12693 12697
intro 12698
mp 1718 2906 12699
intro 12700
mp 207 12678 12701
intro 12702
dne 12703
gen 12704
gen 12705
mp 1720 12644 12706
intro 12707
mp 1685 2906 10914
mp 532 2906 10907
spec 1688 5 2906
mp 1673 2906 10266
intro 12712
dne 12713
mp 1671 12711 12714
intro 12715
mp 1690 12710 12716
intro 12717
intro 12718
mp 1694 12709 12719
intro 12720
intro 12721
gen 12722
gen 12723
gen 12724
gen 12725
mp 1702 12708 12726
intro 12727
spec 451 1 2906
mp 361 12729 2906
imp 10040 89
all 12731
imp 12732 89
imp 10053 89
all 12734
imp 12735 89
subst 1647 5 208 2906 5091
= 7 183
imp 12738 89
all 12739
imp 12740 89
+ 10623 5
= 12742 142
imp 12743 89
all 12744
imp 12745 89
imp 12746 89
imp 12741 12747
imp 12748 89
imp 12749 89
all 12750
spec 429 1 2906
spec 428 17 12752
+ 10634 1
= 12754 285
imp 12755 89
imp 9679 12756
imp 12757 89
imp 12758 89
all 12759
imp 12760 89
imp 12761 89
all 12762
imp 12763 89
= 7 667
imp 12765 89
all 12766
imp 12767 89
+ 672 1
= 12769 621
imp 12770 89
imp 12768 12771
imp 12772 89
imp 12773 89
all 12774
imp 12775 89
imp 12776 89
all 12777
imp 12778 89
spec 12777 1 2906
imp 690 12744
imp 12781 89
spec 12759 5 2906
mp 690 2906 2906
mp 12743 12784 2906
intro 12785
mp 12782 12783 12786
intro 12787
mp 12761 12780 12788
intro 12789
mp 12779 2906 12790
intro 12791
gen 12792
mp 12745 2906 12793
intro 12794
dne 12795
intro 12796
mp 12746 2906 2906
intro 12798
intro 12799
mp 12748 2906 12800
intro 12801
dne 12802
mp 12746 12797 12803
intro 12804
mp 12741 2906 2906
intro 12806
intro 12807
mp 12748 2906 12808
intro 12809
dne 12810
mp 12741 12805 12811
intro 12812
mp 12749 12813 2906
mp 12764 2906 12814
intro 12815
gen 12816
mp 12751 12753 12817
intro 12818
dne 12819
subst 12736 208 5 12737 12820
mp 12733 2906 12821
intro 12822
gen 12823
mp 211 12730 12824
intro 12825
dne 12826
intro 12827
gen 12828
gen 12829
mp 1683 12728 12830
intro 12831
mp 102 2906 9461
spec 92 1 2906
mp 92 2906 12834
gen 7087
mp 1662 12835 12836
intro 12837
mp 1665 12833 12838
intro 12839
gen 12840
mp 1669 12832 12841
intro 12842
spec 229 1 2906
spec 228 0 12844
mp 1657 12845 2906
mp 112 12846 6874
intro 12847
gen 12848
mp 1659 12843 12849
intro 12850
imp 2199 2161
imp 12852 89
imp 12853 89
all 12854
imp 12855 89
imp 12856 2175
imp 12857 89
imp 12858 89
imp 2325 12859
imp 12860 89
imp 12861 89
imp 2184 12862
imp 12863 89
imp 5830 2327
imp 12865 89
imp 12866 89
all 12867
imp 12868 89
imp 12869 2335
imp 12870 89
imp 12871 89
imp 6967 12872
imp 12873 89
imp 12874 89
imp 6074 12875
imp 12876 89
= 17 142
imp 12877 12878
imp 12864 12879
imp 4807 6991
imp 7502 12881
all 12882
all 12883
imp 3856 1409
= 1150 827
imp 12886 89
imp 3678 12887
imp 12888 89
imp 12889 89
all 12890
imp 12891 89
= 2977 127
imp 12893 89
all 12894
imp 12895 89
imp 12896 89
imp 3879 12897
imp 2976 12898
imp 12899 89
imp 12892 12900
imp 12901 89
imp 12902 89
imp 12885 12903
imp 12904 89
imp 12905 89
imp 3663 12906
imp 12907 89
imp 4893 1635
imp 12908 12909
all 12910
all 12911
all 12912
imp 3143 1409
imp 1351 3161
all 12915
all 12916
imp 12917 1371
imp 12918 89
imp 12919 89
imp 265 12920
imp 12921 89
imp 12922 89
all 12923
imp 12924 89
imp 12925 89
all 12926
imp 12927 89
imp 12928 1568
imp 12929 89
imp 12930 89
all 12931
imp 12932 89
= 3185 127
imp 12934 89
all 12935
imp 12936 89
imp 12937 89
imp 1578 12938
imp 3184 12939
imp 12940 89
imp 12933 12941
imp 12942 89
imp 12943 89
imp 1535 12944
imp 12945 89
imp 12946 89
imp 12914 12947
imp 12948 89
imp 3175 1613
imp 12950 89
imp 12951 89
all 12952
imp 12953 89
imp 12954 5675
imp 12955 89
imp 12956 89
imp 1597 12957
imp 12958 89
imp 12959 89
imp 3144 12960
imp 12961 89
imp 12962 1635
imp 12949 12963
all 12964
all 12965
all 12966
all 12967
spec 1642 285 2906
spec 12968 142 12969
spec 12913 5 12970
spec 12884 1 12971
spec 7021 127 12972
spec 12880 17 12973
mp 1634 12974 2906
mp 1595 12975 2906
mp 10090 2906 12976
intro 12977
gen 12978
mp 1645 2906 12979
intro 12980
dne 12981
intro 12982
gen 12983
intro 12984
gen 12985
gen 12986
gen 12987
gen 12988
mp 1654 12851 12989
intro 12990
imp 1532 89
= 8 285
imp 12993 89
all 12994
imp 12995 89
imp 12996 12363
imp 6859 12997
spec 229 127 2906
spec 12998 5 12999
imp 1566 2003
all 13001
imp 13002 1388
imp 1388 13002
imp 13004 89
imp 13003 13005
imp 1611 1612
all 13007
imp 2199 2326
all 13009
imp 5830 4681
all 13011
imp 13012 10590
imp 10590 13012
imp 13014 89
imp 13013 13015
imp 13016 89
imp 2209 13017
imp 13010 13018
imp 2121 13019
imp 2108 13020
imp 2805 3379
all 13022
imp 4276 2112
all 13024
= 1528 17
imp 13026 89
all 13027
imp 13028 89
imp 13025 13029
imp 13029 13025
imp 13031 89
imp 13030 13032
imp 13033 89
imp 2820 13034
imp 13023 13035
imp 3386 13036
imp 2814 13037
all 13038
imp 2873 994
all 13040
imp 4208 606
all 13042
= 2122 17
imp 13044 89
all 13045
imp 13046 89
imp 13043 13047
imp 13047 13043
imp 13049 89
imp 13048 13050
imp 13051 89
imp 2888 13052
imp 13041 13053
imp 1005 13054
imp 2882 13055
all 13056
all 13057
imp 2967 994
all 13059
imp 3678 606
all 13061
imp 13062 1388
imp 1388 13062
imp 13064 89
imp 13063 13065
imp 13066 89
imp 2982 13067
imp 13060 13068
imp 1005 13069
imp 2976 13070
all 13071
all 13072
all 13073
spec 1401 285 2906
spec 13074 127 13075
spec 13058 142 13076
spec 13039 5 13077
spec 13021 1 13078
= 2122 5
imp 13080 89
all 13081
imp 13082 89
imp 13083 89
imp 13084 10367
spec 351 285 2906
spec 13085 51 13086
mp 12992 13087 2906
mp 1577 13079 13088
mp 1578 13089 2906
imp 2343 13010
imp 4665 13023
all 13092
imp 2899 13041
all 13094
all 13095
spec 1474 285 2906
spec 13096 142 13097
spec 13093 5 13098
spec 13091 1 13099
mp 1634 13100 2906
mp 13008 13090 13101
imp 2343 2334
imp 4665 4656
all 13104
imp 2899 2890
all 13106
all 13107
spec 1479 285 2906
spec 13108 142 13109
spec 13105 5 13110
spec 13103 1 13111
mp 1634 13112 2906
mp 1577 13113 13088
mp 1578 13114 2906
mp 1623 13102 13115
mp 13003 2906 2906
intro 13117
intro 13118
mp 13006 13116 13119
intro 13120
dne 13121
imp 12877 13012
imp 2805 2112
all 13124
imp 4665 13125
all 13126
imp 2873 606
all 13128
imp 2899 13129
all 13130
all 13131
spec 1486 285 2906
spec 13132 142 13133
spec 13127 127 13134
spec 13123 17 13135
mp 1595 13136 2906
mp 13002 13122 13137
mp 1388 13000 13138
imp 1611 2003
all 13140
imp 13141 9580
imp 9580 13141
imp 13143 89
imp 13142 13144
imp 1566 1567
all 13146
imp 5830 2326
all 13148
imp 2199 4681
all 13150
imp 13151 10586
imp 10586 13151
imp 13153 89
imp 13152 13154
imp 13155 89
imp 2209 13156
imp 13149 13157
imp 2121 13158
imp 2108 13159
imp 4744 2112
all 13161
imp 13162 1388
imp 1388 13162
imp 13164 89
imp 13163 13165
imp 13166 89
imp 2820 13167
imp 13023 13168
imp 3386 13169
imp 2814 13170
all 13171
imp 7484 606
all 13173
imp 13174 6855
imp 6855 13174
imp 13176 89
imp 13175 13177
imp 13178 89
imp 2888 13179
imp 13041 13180
imp 1005 13181
imp 2882 13182
all 13183
all 13184
spec 13074 5 13075
spec 13185 142 13186
spec 13172 127 13187
spec 13160 17 13188
mp 1577 13189 13088
mp 1578 13190 2906
imp 12877 13149
spec 13093 127 13098
spec 13192 17 13193
mp 1595 13194 2906
mp 13147 13191 13195
imp 12877 2334
spec 13105 127 13110
spec 13197 17 13198
mp 1595 13199 2906
mp 1577 13200 13088
mp 1578 13201 2906
mp 1584 13196 13202
mp 13142 2906 2906
intro 13204
intro 13205
mp 13145 13203 13206
intro 13207
dne 13208
imp 2343 13151
spec 13127 5 13134
spec 13210 1 13211
mp 1634 13212 2906
mp 13141 13209 13213
mp 9580 13139 13214
mp 1635 2906 13215
intro 13216
imp 1611 1496
imp 13218 89
imp 13219 89
all 13220
imp 13221 89
imp 1506 1623
imp 1577 13223
imp 13224 89
imp 13222 13225
imp 13226 89
imp 13227 89
imp 1494 13228
imp 13229 89
imp 13230 89
imp 1596 13231
imp 13232 89
imp 2199 1496
imp 13234 89
imp 13235 89
all 13236
imp 13237 89
imp 13238 6083
imp 13239 89
imp 13240 89
imp 6420 13241
imp 13242 89
imp 13243 89
imp 2184 13244
imp 13245 89
imp 13246 942
imp 6110 940
all 13248
spec 1521 285 2906
spec 13249 5 13250
spec 13247 1 13251
imp 206 942
= 1438 5
imp 13254 89
imp 2199 13255
imp 13256 89
imp 13257 89
all 13258
imp 13259 89
imp 207 2172
imp 2108 13261
imp 13262 89
imp 13260 13263
imp 13264 89
imp 13265 89
imp 13253 13266
imp 13267 89
imp 13268 89
imp 2184 13269
imp 13270 89
subst 13271 142 0 2906 2906
mp 13233 13252 13272
subst 1647 5 0 13273 5091
imp 1493 1409
imp 9456 89
imp 1566 13276
imp 13277 89
imp 13278 89
all 13279
imp 13280 89
imp 1506 1584
imp 1577 13282
imp 13283 89
imp 13281 13284
imp 13285 89
imp 13286 89
imp 13275 13287
imp 13288 89
imp 13289 89
imp 1533 13290
imp 13291 89
imp 6091 1534
spec 13249 127 13250
spec 13293 17 13294
imp 206 1534
= 7139 5
imp 13297 89
imp 5830 13298
imp 13299 89
imp 13300 89
all 13301
imp 13302 89
= 2167 142
imp 13304 89
all 13305
imp 13306 89
imp 13307 89
imp 207 13308
imp 2108 13309
imp 13310 89
imp 13303 13311
imp 13312 89
imp 13313 89
imp 13296 13314
imp 13315 89
imp 13316 89
imp 6074 13317
imp 13318 89
subst 13319 142 0 2906 2906
mp 13292 13295 13320
subst 12363 0 5 13274 13321
mp 1635 2906 13322
intro 13323
mp 1578 13217 13324
intro 13325
dne 13326
mp 1635 2906 13327
intro 13328
imp 2343 2184
imp 4665 2774
all 13331
imp 2899 2842
all 13333
all 13334
spec 1526 285 2906
spec 13335 142 13336
spec 13332 5 13337
spec 13330 1 13338
mp 1634 13339 2906
mp 1532 13340 2906
subst 1647 5 0 13341 5091
imp 12877 6074
spec 13332 127 13337
spec 13343 17 13344
mp 1595 13345 2906
mp 1532 13346 2906
subst 12363 0 5 13342 13347
mp 1635 2906 13348
intro 13349
mp 12992 13329 13350
intro 13351
dne 13352
intro 13353
intro 13354
gen 13355
gen 13356
gen 13357
gen 13358
gen 13359
gen 13360
mp 1643 12991 13361
intro 13362
mp 939 2906 2906
intro 13364
mp 1013 2906 2906
intro 13366
intro 13367
mp 1015 2906 13368
intro 13369
dne 13370
mp 1013 13365 13371
intro 13372
mp 1000 2906 2906
intro 13374
intro 13375
mp 1015 2906 13376
intro 13377
dne 13378
mp 1000 13373 13379
intro 13380
mp 1016 2906 2906
intro 13382
intro 13383
mp 1018 2906 13384
intro 13385
dne 13386
mp 1016 13381 13387
intro 13388
mp 943 2906 2906
intro 13390
intro 13391
mp 1018 2906 13392
intro 13393
dne 13394
mp 943 13389 13395
intro 13396
mp 1019 2906 2906
intro 13398
intro 13399
mp 1021 2906 13400
intro 13401
dne 13402
mp 1019 13397 13403
intro 13404
mp 941 2906 2906
intro 13406
intro 13407
mp 1021 2906 13408
intro 13409
dne 13410
mp 941 13405 13411
intro 13412
mp 1022 13413 2906
intro 13414
intro 13415
gen 13416
gen 13417
gen 13418
gen 13419
mp 1527 13363 13420
intro 13421
mp 1493 2906 5866
intro 13423
mp 1509 2906 2906
intro 13425
intro 13426
mp 1511 2906 13427
intro 13428
dne 13429
mp 1509 13424 13430
intro 13431
mp 1501 2906 2906
intro 13433
intro 13434
mp 1511 2906 13435
intro 13436
dne 13437
mp 1501 13432 13438
intro 13439
mp 1512 2906 2906
intro 13441
intro 13442
mp 1514 2906 13443
intro 13444
dne 13445
mp 1512 13440 13446
intro 13447
mp 1494 2906 2906
intro 13449
intro 13450
mp 1514 2906 13451
intro 13452
dne 13453
mp 1494 13448 13454
intro 13455
mp 1515 2906 2906
intro 13457
intro 13458
mp 1517 2906 13459
intro 13460
dne 13461
mp 1515 13456 13462
intro 13463
mp 1492 2906 2906
intro 13465
intro 13466
mp 1517 2906 13467
intro 13468
dne 13469
mp 1492 13464 13470
intro 13471
mp 1518 13472 2906
intro 13473
gen 13474
gen 13475
gen 13476
mp 1522 13422 13477
intro 13478
spec 604 5 2906
imp 1437 1439
imp 1595 13481
imp 5830 2161
imp 13483 89
imp 13484 89
all 13485
imp 13486 89
imp 13487 2175
imp 13488 89
imp 13489 89
imp 6967 13490
imp 13491 89
imp 13492 89
imp 6074 13493
imp 13494 89
imp 1566 1612
imp 13495 13496
all 13497
imp 6210 7447
imp 13499 89
imp 13500 89
all 13501
imp 13502 89
imp 13503 7460
imp 13504 89
imp 13505 89
imp 5787 13506
imp 13507 89
imp 13508 89
imp 6199 13509
imp 13510 89
imp 2361 2326
imp 13511 13512
all 13513
all 13514
imp 3332 1440
imp 13516 89
imp 13517 89
all 13518
imp 13519 89
= 2883 17
imp 13521 89
all 13522
imp 13523 89
imp 13524 89
imp 1446 13525
imp 2882 13526
imp 13527 89
imp 13520 13528
imp 13529 89
imp 13530 89
imp 1410 13531
imp 13532 89
imp 13533 89
imp 3318 13534
imp 13535 89
imp 2805 994
imp 13536 13537
all 13538
all 13539
all 13540
spec 1468 142 2906
spec 13541 127 13542
spec 13515 17 13543
spec 13498 5 13544
spec 13482 1 13545
mp 1462 13546 2906
mp 993 13547 2906
mp 994 13480 13548
intro 13549
intro 13550
gen 13551
intro 13552
gen 13553
gen 13554
gen 13555
gen 13556
mp 1487 13479 13557
intro 13558
mp 1004 2906 2906
mp 1005 13560 2906
intro 13561
mp 1013 13562 13371
intro 13563
mp 1000 13564 13379
intro 13565
mp 1016 13566 13387
intro 13567
mp 943 13568 13395
intro 13569
mp 1019 13570 13403
intro 13571
mp 941 13572 13411
intro 13573
mp 1022 13574 2906
intro 13575
intro 13576
intro 13577
gen 13578
gen 13579
gen 13580
gen 13581
mp 1480 13559 13582
intro 13583
intro 13548
gen 13585
intro 13586
gen 13587
gen 13588
gen 13589
gen 13590
mp 1475 13584 13591
intro 13592
= 8529 142
imp 1413 1275
imp 13595 89
imp 13596 89
imp 265 13597
imp 13598 89
imp 13599 89
all 13600
imp 13601 89
imp 13602 89
all 13603
imp 13604 89
imp 1566 119
imp 5489 13606
imp 3016 5124
imp 13608 89
imp 13609 89
imp 265 13610
imp 13611 89
imp 13612 89
all 13613
imp 13614 89
imp 13615 89
all 13616
imp 13617 89
imp 5830 119
imp 13618 13619
all 13620
imp 2805 119
imp 5166 13622
all 13623
all 13624
spec 1190 285 2906
spec 13625 127 13626
spec 13621 1 13627
spec 13607 5 13628
mp 1437 13629 2906
mp 13605 13630 2906
subst 1567 1 5 13631 2906
intro 13632
mp 1439 2906 2906
intro 13634
intro 13635
mp 1441 2906 13636
intro 13637
dne 13638
mp 1439 13633 13639
intro 13640
mp 1437 2906 2906
intro 13642
intro 13643
mp 1441 2906 13644
intro 13645
dne 13646
mp 1437 13641 13647
intro 13648
mp 1442 13649 2906
mp 13594 2906 13650
intro 13651
gen 13652
mp 1444 2906 13653
intro 13654
dne 13655
intro 13656
mp 1453 2906 2906
intro 13658
intro 13659
mp 1455 2906 13660
intro 13661
dne 13662
mp 1453 13657 13663
intro 13664
mp 1445 2906 2906
intro 13666
intro 13667
mp 1455 2906 13668
intro 13669
dne 13670
mp 1445 13665 13671
intro 13672
mp 1456 2906 2906
intro 13674
intro 13675
mp 1458 2906 13676
intro 13677
dne 13678
mp 1456 13673 13679
intro 13680
mp 1410 2906 2906
intro 13682
intro 13683
mp 1458 2906 13684
intro 13685
dne 13686
mp 1410 13681 13687
intro 13688
mp 1459 2906 2906
intro 13690
intro 13691
mp 1461 2906 13692
intro 13693
dne 13694
mp 1459 13689 13695
intro 13696
mp 1408 2906 2906
intro 13698
intro 13699
mp 1461 2906 13700
intro 13701
dne 13702
mp 1408 13697 13703
intro 13704
mp 1462 13705 2906
intro 13706
intro 13707
gen 13708
gen 13709
gen 13710
gen 13711
gen 13712
mp 1469 13593 13713
intro 13714
imp 1339 89
all 13716
spec 5384 5 5385
imp 4767 3628
imp 13719 89
imp 13720 89
imp 265 13721
imp 13722 89
imp 13723 89
all 13724
imp 13725 89
imp 13726 89
all 13727
imp 13728 89
imp 13729 89
all 13730
imp 787 2145
all 13732
all 13733
imp 13734 881
imp 13735 89
imp 13736 89
imp 265 13737
imp 13738 89
imp 13739 89
all 13740
imp 13741 89
imp 13742 89
all 13743
imp 13744 89
imp 13745 89
all 13746
imp 13747 89
spec 1034 285 2906
spec 13748 142 13749
= 11561 285
imp 13751 89
all 13752
imp 13753 89
= 11561 2023
imp 13755 89
all 13756
imp 13757 89
* 5591 1
= 13759 163
imp 13760 89
all 13761
imp 13762 89
imp 13763 2819
imp 1005 13764
* 161 1
= 13766 1801
imp 13767 89
all 13768
imp 13769 89
imp 13770 1039
imp 1446 13771
all 13772
spec 1303 5 2906
spec 13773 621 13774
spec 13765 17 13775
subst 2564 8529 142 2906 9459
subst 10599 8529 0 9457 13777
mp 1534 2906 13778
intro 13779
mp 2302 13776 13780
= 13759 5
imp 13782 89
all 13783
imp 13784 89
subst 13785 142 8529 13777 2906
mp 13758 13781 13786
mp 6978 2906 13787
intro 13788
= 11561 5
imp 13790 89
all 13791
imp 13792 89
= 13759 17
imp 13794 89
all 13795
imp 13796 89
imp 1039 13785
imp 13797 13798
* 5616 1
= 13800 17
imp 13801 89
all 13802
imp 13803 89
= 13800 5
imp 13805 89
all 13806
imp 13807 89
imp 1039 13808
imp 13804 13809
all 13810
spec 1047 1049 2906
spec 13811 1 13812
spec 13799 142 13813
imp 6244 1552
all 13815
all 13816
s 5616
+ 13818 1
= 13819 6250
imp 13820 89
all 13821
imp 13822 89
+ 6255 5616
= 17 13824
imp 13825 89
all 13826
imp 13827 89
imp 13828 89
imp 13823 13829
imp 13830 89
imp 13831 89
imp 13817 13832
imp 13833 89
imp 13834 89
imp 265 13835
imp 13836 89
imp 13837 89
all 13838
imp 13839 89
imp 13840 89
all 13841
imp 13842 89
= 323 621
imp 13844 89
all 13845
imp 13846 89
= 2575 628
imp 13848 89
all 13849
imp 13850 89
imp 5907 2145
all 13852
all 13853
s 5645
+ 13855 1
= 13856 5913
imp 13857 89
all 13858
imp 13859 89
+ 5918 5645
= 17 13861
imp 13862 89
all 13863
imp 13864 89
imp 13865 89
imp 13860 13866
imp 13867 89
imp 13868 89
imp 13854 13869
imp 13870 89
imp 13871 89
imp 265 13872
imp 13873 89
imp 13874 89
all 13875
imp 13876 89
imp 13877 89
all 13878
imp 13879 89
imp 4818 3717
imp 13881 89
imp 13882 89
imp 265 13883
imp 13884 89
imp 13885 89
all 13886
imp 13887 89
imp 13888 89
all 13889
imp 13890 89
imp 13891 13785
imp 13880 13892
imp 13851 13893
= 3017 794
imp 13895 89
all 13896
imp 13897 89
imp 5942 2791
all 13899
all 13900
= 323 5948
imp 13902 89
all 13903
imp 13904 89
+ 5953 142
= 17 13906
imp 13907 89
all 13908
imp 13909 89
imp 13910 89
imp 13905 13911
imp 13912 89
imp 13913 89
imp 13901 13914
imp 13915 89
imp 13916 89
imp 265 13917
imp 13918 89
imp 13919 89
all 13920
imp 13921 89
imp 13922 89
all 13923
imp 13924 89
imp 3107 2791
all 13926
all 13927
imp 13928 4197
imp 13929 89
imp 13930 89
imp 265 13931
imp 13932 89
imp 13933 89
all 13934
imp 13935 89
imp 13936 89
all 13937
imp 13938 89
imp 13939 1039
imp 13925 13940
imp 13898 13941
all 13942
= 3053 127
imp 13944 89
all 13945
imp 13946 89
imp 5980 2859
all 13948
all 13949
= 323 5986
imp 13951 89
all 13952
imp 13953 89
+ 5991 142
= 17 13955
imp 13956 89
all 13957
imp 13958 89
imp 13959 89
imp 13954 13960
imp 13961 89
imp 13962 89
imp 13950 13963
imp 13964 89
imp 13965 89
imp 265 13966
imp 13967 89
imp 13968 89
all 13969
imp 13970 89
imp 13971 89
all 13972
imp 13973 89
imp 2873 1039
imp 13974 13975
imp 13947 13976
all 13977
all 13978
imp 4846 1275
imp 13980 89
imp 13981 89
imp 265 13982
imp 13983 89
imp 13984 89
all 13985
imp 13986 89
imp 13987 89
all 13988
imp 13989 89
imp 2967 1039
imp 13990 13991
imp 147 13992
all 13993
all 13994
all 13995
spec 1293 621 2906
spec 13996 412 13997
spec 13979 285 13998
spec 13943 1049 13999
spec 13894 1 14000
= 1528 142
imp 14002 89
all 14003
imp 14004 89
imp 14005 89
spec 13085 127 13086
mp 14006 14007 2906
mp 13847 14001 14008
imp 1256 1552
all 14010
all 14011
imp 14012 1275
imp 14013 89
imp 14014 89
imp 265 14015
imp 14016 89
imp 14017 89
all 14018
imp 14019 89
imp 14020 89
all 14021
imp 14022 89
* 127 1309
s 14024
+ 14025 1
= 14026 5913
imp 14027 89
all 14028
imp 14029 89
+ 5918 14024
= 17 14031
imp 14032 89
all 14033
imp 14034 89
imp 14035 89
imp 14030 14036
imp 14037 89
imp 14038 89
imp 13854 14039
imp 14040 89
imp 14041 89
imp 265 14042
imp 14043 89
imp 14044 89
all 14045
imp 14046 89
imp 14047 89
all 14048
imp 14049 89
imp 2159 14050
imp 897 2791
all 14052
all 14053
* 127 1536
s 14055
+ 14056 1
= 14057 906
imp 14058 89
all 14059
imp 14060 89
+ 911 14055
= 17 14062
imp 14063 89
all 14064
imp 14065 89
imp 14066 89
imp 14061 14067
imp 14068 89
imp 14069 89
imp 14054 14070
imp 14071 89
imp 14072 89
imp 265 14073
imp 14074 89
imp 14075 89
all 14076
imp 14077 89
imp 14078 89
all 14079
imp 14080 89
imp 5845 14081
all 14082
spec 934 621 2906
spec 14083 127 14084
spec 14051 5 14085
mp 14023 14086 2906
mp 13843 14009 14087
mp 13729 14088 2906
mp 13793 13814 14089
imp 13891 2003
spec 14091 1 2906
mp 13729 14092 2906
mp 481 14090 14093
mp 13754 13789 14094
intro 14095
imp 2159 1567
spec 14097 5 2906
mp 14023 14098 2906
mp 13594 14096 14099
mp 89 2906 14100
intro 14101
gen 14102
mp 13731 13750 14103
intro 14104
dne 14105
mp 89 2906 14106
intro 14107
gen 14108
mp 13717 13718 14109
intro 14110
dne 14111
intro 14112
dne 14113
intro 14114
mp 1389 2906 14115
imp 14012 1426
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
imp 14127 89
all 14128
spec 13748 17 13749
imp 1039 1010
imp 12206 14131
all 14132
spec 1047 5 2906
spec 14133 1 14134
spec 1045 142 14135
= 2122 285
imp 14137 89
all 14138
imp 14139 89
imp 2159 1043
imp 4842 14141
imp 14140 14142
= 2769 621
imp 14144 89
all 14145
imp 14146 89
imp 13928 3127
imp 14148 89
imp 14149 89
imp 265 14150
imp 14151 89
imp 14152 89
all 14153
imp 14154 89
imp 14155 89
all 14156
imp 14157 89
imp 8394 3628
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
imp 14169 1039
imp 14158 14170
imp 14147 14171
all 14172
= 2837 127
imp 14174 89
all 14175
imp 14176 89
imp 3406 2859
all 14178
all 14179
imp 14180 3426
imp 14181 89
imp 14182 89
imp 265 14183
imp 14184 89
imp 14185 89
all 14186
imp 14187 89
imp 14188 89
all 14189
imp 14190 89
imp 14191 13975
imp 14177 14192
all 14193
all 14194
spec 13996 285 13997
spec 14195 127 14196
spec 14173 5 14197
spec 14143 1 14198
mp 14005 14199 2906
mp 5135 14200 2906
mp 14127 14201 2906
mp 1039 14136 14202
spec 479 17 2906
spec 14097 1 2906
mp 14127 14205 2906
mp 1439 14204 14206
intro 14207
mp 481 14203 14208
mp 11027 2906 14209
intro 14210
gen 14211
mp 14129 14130 14212
intro 14213
dne 14214
intro 14215
gen 14216
intro 14217
mp 1390 14116 14218
intro 14219
intro 14220
intro 14221
intro 14222
intro 14223
gen 14224
gen 14225
gen 14226
gen 14227
gen 14228
mp 1402 13715 14229
intro 14230
spec 372 1 2906
= 142 208
imp 14233 89
all 14234
spec 213 127 2906
mp 1446 14236 2906
= 163 17
* 163 208
= 14239 235
* 161 208
* 127 208
= 14241 14242
= 161 127
imp 14243 14244
* 1214 208
= 14246 236
= 1214 5
imp 14247 14248
all 14249
spec 244 163 2906
spec 14250 17 14251
spec 14245 1 14252
= 13766 370
* 161 285
= 14255 1
* 2224 17
= 14257 1
= 1342 7162
spec 66 142 2906
spec 14259 17 14260
subst 14258 161 2018 14261 2906
= 1 14257
* 5394 17
= 14264 1
* 142 2013
= 14266 1
* 2487 142
spec 8605 142 8606
= 14255 7162
spec 8565 5 8566
refl 9510
law 14272
subst 14270 163 2487 14271 14273
= 1 14255
* 142 70
= 13766 14276
spec 8592 5 8593
spec 14277 142 14278
subst 14275 9510 9501 14279 14273
subst 14267 9510 14268 14274 14280
subst 14267 14268 8525 14269 14281
* 142 5136
= 14283 1006
spec 14259 5 14260
refl 9524
law 14286
subst 14284 1801 8572 14285 14287
* 5394 1
* 142 1342
= 14289 14290
spec 8592 142 8593
spec 14291 5 14292
subst 14265 9524 9501 14288 14293
subst 14265 9501 8525 14282 14294
= 14257 1438
spec 14259 127 14260
refl 9484
law 14298
subst 14296 1895 8524 14297 14299
subst 14258 9498 8525 14295 14300
subst 14263 9484 8525 14301 14299
subst 14256 14268 8525 14269 14274
subst 14256 8525 9484 14302 14303
subst 14256 9484 2018 14262 14304
subst 14254 142 208 2906 14305
mp 14240 14253 14306
mp 14238 2906 14307
intro 14308
gen 14309
mp 14235 14237 14310
intro 14311
dne 14312
mp 1036 14232 14313
intro 14314
mp 374 2906 14315
intro 14316
gen 14317
mp 1298 2906 14318
intro 14319
dne 14320
intro 14321
intro 14322
gen 14323
gen 14324
gen 14325
mp 1304 14231 14326
intro 14327
spec 13748 1 13749
= 2575 1357
imp 14330 89
all 14331
imp 14332 89
+ 1362 285
= 17 14334
imp 14335 89
all 14336
imp 14337 89
imp 14338 89
imp 14333 14339
imp 14340 89
imp 14341 89
imp 1555 14342
imp 14343 89
imp 14344 89
imp 265 14345
imp 14346 89
imp 14347 89
all 14348
imp 14349 89
imp 14350 89
all 14351
imp 14352 89
= 8360 1357
imp 14354 89
all 14355
imp 14356 89
+ 1362 8358
= 17 14358
imp 14359 89
all 14360
imp 14361 89
imp 14362 89
imp 14357 14363
imp 14364 89
imp 14365 89
imp 1555 14366
imp 14367 89
imp 14368 89
imp 265 14369
imp 14370 89
imp 14371 89
all 14372
imp 14373 89
imp 14374 89
all 14375
imp 14376 89
* 628 142
s 14378
+ 14379 1
= 14380 3020
imp 14381 89
all 14382
imp 14383 89
+ 3025 14378
= 17 14385
imp 14386 89
all 14387
imp 14388 89
imp 14389 89
imp 14384 14390
imp 14391 89
imp 14392 89
imp 3016 14393
imp 14394 89
imp 14395 89
imp 265 14396
imp 14397 89
imp 14398 89
all 14399
imp 14400 89
imp 14401 89
all 14402
imp 14403 89
imp 5830 4645
imp 14404 14405
imp 4276 119
imp 5556 14407
all 14408
imp 2873 119
imp 6026 14410
all 14411
all 14412
spec 1190 621 2906
spec 14413 142 14414
spec 14409 370 14415
spec 14406 17 14416
imp 620 2145
all 14418
all 14419
s 10634
= 14380 14421
imp 14422 89
all 14423
imp 14424 89
* 1 14421
+ 14426 14378
= 17 14427
imp 14428 89
all 14429
imp 14430 89
imp 14431 89
imp 14425 14432
imp 14433 89
imp 14434 89
imp 14420 14435
imp 14436 89
imp 14437 89
imp 265 14438
imp 14439 89
imp 14440 89
all 14441
imp 14442 89
imp 14443 89
all 14444
imp 14445 89
+ 1536 628
= 184 14447
imp 14448 89
all 14449
imp 14450 89
imp 14451 2145
all 14452
all 14453
s 11364
+ 14455 1
+ 827 285
s 14457
* 14458 5
s 14459
= 14456 14460
imp 14461 89
all 14462
imp 14463 89
* 1 14460
+ 14465 11364
= 17 14466
imp 14467 89
all 14468
imp 14469 89
imp 14470 89
imp 14464 14471
imp 14472 89
imp 14473 89
imp 14454 14474
imp 14475 89
imp 14476 89
imp 265 14477
imp 14478 89
imp 14479 89
all 14480
imp 14481 89
imp 14482 89
all 14483
imp 14484 89
imp 2361 14485
imp 8354 2791
all 14487
all 14488
s 10409
+ 14490 1
= 14491 8364
imp 14492 89
all 14493
imp 14494 89
+ 8369 10409
= 17 14496
imp 14497 89
all 14498
imp 14499 89
imp 14500 89
imp 14495 14501
imp 14502 89
imp 14503 89
imp 14489 14504
imp 14505 89
imp 14506 89
imp 265 14507
imp 14508 89
imp 14509 89
all 14510
imp 14511 89
imp 14512 89
all 14513
imp 14514 89
imp 5845 14515
all 14516
imp 4767 3034
imp 14518 89
imp 14519 89
imp 265 14520
imp 14521 89
imp 14522 89
all 14523
imp 14524 89
imp 14525 89
all 14526
imp 14527 89
imp 8424 2859
all 14529
all 14530
imp 14531 8445
imp 14532 89
imp 14533 89
imp 265 14534
imp 14535 89
imp 14536 89
all 14537
imp 14538 89
imp 14539 89
all 14540
imp 14541 89
imp 4291 14542
all 14543
all 14544
imp 13891 14545
imp 1210 2953
all 14547
all 14548
imp 14549 1234
imp 14550 89
imp 14551 89
imp 265 14552
imp 14553 89
imp 14554 89
all 14555
imp 14556 89
imp 14557 89
all 14558
imp 14559 89
imp 4223 14560
all 14561
all 14562
imp 5845 14563
all 14564
spec 1251 621 2906
spec 14565 285 14566
spec 14546 127 14567
mp 14528 14568 2906
spec 14517 5 14569
spec 14486 1 14570
mp 5381 14571 2906
subst 14446 584 142 2906 14572
mp 14377 14417 14573
mp 14353 14574 2906
= 370 370
= 1006 1801
imp 14577 89
spec 14578 1 2906
mp 14576 14579 4703
intro 14580
subst 1346 370 17 14575 14581
mp 1827 2906 14582
intro 14583
gen 14584
mp 5383 14329 14585
intro 14586
dne 14587
mp 374 2906 14588
intro 14589
gen 14590
mp 146 2906 14591
intro 14592
dne 14593
intro 14594
intro 14595
intro 14596
gen 14597
gen 14598
gen 14599
gen 14600
gen 14601
mp 1294 14328 14602
intro 14603
+ 794 893
= 184 14605
imp 14606 89
all 14607
imp 14608 89
imp 14609 963
all 14610
all 14611
+ 621 322
s 14613
* 14614 5
s 14615
= 1216 14616
imp 14617 89
all 14618
imp 14619 89
* 1 14616
+ 14621 1214
= 17 14622
imp 14623 89
all 14624
imp 14625 89
imp 14626 89
imp 14620 14627
imp 14628 89
imp 14629 89
imp 14612 14630
imp 14631 89
imp 14632 89
imp 265 14633
imp 14634 89
imp 14635 89
all 14636
imp 14637 89
imp 14638 89
all 14639
imp 14640 89
imp 7161 14641
all 14642
imp 1247 14643
all 14644
imp 5240 1080
imp 14646 89
imp 14647 89
imp 265 14648
imp 14649 89
imp 14650 89
all 14651
imp 14652 89
imp 14653 89
all 14654
imp 14655 89
+ 628 0
= 184 14657
imp 14658 89
all 14659
imp 14660 89
imp 14661 1135
all 14662
all 14663
* 5446 5
s 14665
= 8294 14666
imp 14667 89
all 14668
imp 14669 89
* 1 14666
+ 14671 1895
= 17 14672
imp 14673 89
all 14674
imp 14675 89
imp 14676 89
imp 14670 14677
imp 14678 89
imp 14679 89
imp 14664 14680
imp 14681 89
imp 14682 89
imp 265 14683
imp 14684 89
imp 14685 89
all 14686
imp 14687 89
imp 14688 89
all 14689
imp 14690 89
imp 14656 14691
all 14692
ind 1247
+ 794 0
= 184 14695
imp 14696 89
all 14697
imp 14698 89
imp 14699 963
all 14700
all 14701
+ 621 0
s 14703
* 14704 5
s 14705
= 769 14706
imp 14707 89
all 14708
imp 14709 89
* 1 14706
+ 14711 127
= 17 14712
imp 14713 89
all 14714
imp 14715 89
imp 14716 89
imp 14710 14717
imp 14718 89
imp 14719 89
imp 14702 14720
imp 14721 89
imp 14722 89
imp 265 14723
imp 14724 89
imp 14725 89
all 14726
imp 14727 89
imp 14728 89
all 14729
imp 14730 89
= 1 69
spec 5354 1 5355
mp 14656 14733 2906
subst 2663 1 51 14734 4567
spec 53 5 2906
subst 9618 51 1 14735 14736
refl 59
law 14738
subst 14732 59 5 14737 14739
imp 620 963
all 14741
all 14742
= 2575 14421
imp 14744 89
all 14745
imp 14746 89
+ 14426 285
= 17 14748
imp 14749 89
all 14750
imp 14751 89
imp 14752 89
imp 14747 14753
imp 14754 89
imp 14755 89
imp 14743 14756
imp 14757 89
imp 14758 89
imp 265 14759
imp 14760 89
imp 14761 89
all 14762
imp 14763 89
imp 14764 89
all 14765
imp 14766 89
= 1 6163
refl 6161
law 14769
subst 14768 6161 17 6167 14770
subst 14767 17 6161 14771 2906
subst 14731 5 59 14740 14772
intro 14773
gen 14774
mp 14693 14694 14775
imp 2455 1325
all 14777
all 14778
imp 14779 2475
imp 14780 89
imp 14781 89
imp 265 14782
imp 14783 89
imp 14784 89
all 14785
imp 14786 89
imp 14787 89
all 14788
imp 14789 89
= 5 5433
imp 14791 89
imp 14127 14792
imp 14793 89
imp 14794 89
all 14795
imp 14796 89
imp 14790 14797
imp 897 1552
all 14799
all 14800
imp 14801 1108
imp 14802 89
imp 14803 89
imp 265 14804
imp 14805 89
imp 14806 89
all 14807
imp 14808 89
imp 14809 89
all 14810
imp 14811 89
= 5 11394
imp 14813 89
imp 2361 14814
imp 14815 89
imp 14816 89
all 14817
imp 14818 89
imp 14812 14819
all 14820
spec 1160 142 2906
spec 14821 5 14822
spec 14798 1 14823
mp 7161 14824 2906
+ 827 1355
= 184 14826
imp 14827 89
all 14828
imp 14829 89
imp 14830 1325
all 14831
all 14832
s 5761
+ 14834 1
+ 628 667
s 14836
* 14837 5
s 14838
= 14835 14839
imp 14840 89
all 14841
imp 14842 89
* 1 14839
+ 14844 5761
= 17 14845
imp 14846 89
all 14847
imp 14848 89
imp 14849 89
imp 14843 14850
imp 14851 89
imp 14852 89
imp 14833 14853
imp 14854 89
imp 14855 89
imp 265 14856
imp 14857 89
imp 14858 89
all 14859
imp 14860 89
imp 14861 89
all 14862
imp 14863 89
+ 1309 3018
= 184 14865
imp 14866 89
all 14867
imp 14868 89
imp 14869 1552
all 14870
all 14871
s 14605
* 14873 5
s 14874
= 769 14875
imp 14876 89
all 14877
imp 14878 89
* 1 14875
+ 14880 127
= 17 14881
imp 14882 89
all 14883
imp 14884 89
imp 14885 89
imp 14879 14886
imp 14887 89
imp 14888 89
imp 14872 14889
imp 14890 89
imp 14891 89
imp 265 14892
imp 14893 89
imp 14894 89
all 14895
imp 14896 89
imp 14897 89
all 14898
imp 14899 89
* 370 285
* 1801 621
= 14902 1
* 127 7162
* 142 1049
= 14905 1006
subst 1647 5 7162 2906 5091
refl 14904
law 14908
subst 14906 7162 5 14907 14909
* 1 901
= 1 14905
= 14905 1
* 1150 285
spec 8575 285 8576
= 14902 5433
refl 14901
law 14917
subst 14916 370 1150 8581 14918
= 1 14902
spec 8588 285 8594
subst 14920 14901 14904 14921 14918
subst 14913 14901 14914 14919 14922
subst 14913 14914 14911 14915 14923
subst 14912 14904 14911 14924 14909
subst 14903 14914 14911 14915 14919
subst 14903 14911 14904 14925 14926
subst 14903 14904 163 14910 14927
imp 620 1552
all 14929
all 14930
* 14378 827
s 14932
+ 14933 1
= 14934 14421
imp 14935 89
all 14936
imp 14937 89
+ 14426 14932
= 17 14939
imp 14940 89
all 14941
imp 14942 89
imp 14943 89
imp 14938 14944
imp 14945 89
imp 14946 89
imp 14931 14947
imp 14948 89
imp 14949 89
imp 265 14950
imp 14951 89
imp 14952 89
all 14953
imp 14954 89
imp 14955 89
all 14956
imp 14957 89
s 148
+ 142 183
+ 285 127
s 14961
= 14962 1
+ 51 12046
+ 285 412
= 1 14965
= 14965 1
+ 142 6146
+ 51 127
+ 285 14969
= 14970 1
+ 51 148
+ 51 14961
= 14973 328
spec 5437 17 5438
refl 14972
law 14976
subst 14974 148 12046 14975 14977
+ 285 328
+ 51 1403
= 14979 14980
spec 11745 51 11746
spec 14981 17 14982
subst 14971 14972 14964 14978 14983
= 14965 1403
refl 14960
law 14986
subst 14985 183 6146 6177 14987
subst 14967 14968 14964 14984 14988
subst 14966 14960 14964 14989 14987
+ 12046 51
+ 127 285
+ 14992 51
= 14993 1
+ 17 5399
+ 127 328
+ 51 128
= 14996 14997
+ 142 8
+ 5 143
= 14999 15000
all 15001
spec 34 17 2906
spec 15002 51 15003
spec 14998 142 15004
+ 17 5436
+ 127 5440
= 15007 128
refl 15006
law 15009
subst 15008 5436 5399 5439 15010
+ 14992 1
+ 127 1403
= 15012 15013
= 12261 14999
all 15015
spec 23 17 2906
spec 15016 142 15017
spec 15014 51 15018
subst 14994 15006 14995 15011 15019
subst 14994 14995 14964 15005 15020
s 12046
= 1 14993
+ 12046 0
s 15024
+ 14992 0
s 15026
= 15027 208
add0 12046
law 15029
refl 15025
law 15031
subst 15028 15024 12046 15030 15032
addS 12046 0
law 15034
subst 14994 15025 15022 15033 15035
refl 14991
law 15037
subst 15023 14991 15022 15036 15038
= 14962 208
refl 14959
law 15041
subst 15040 148 12046 14975 15042
subst 14963 15022 14991 15039 15043
subst 14963 14991 14964 15021 15044
subst 14963 14964 14960 14990 15045
+ 827 628
= 184 15047
imp 15048 89
all 15049
imp 15050 89
imp 15051 1325
all 15052
all 15053
+ 628 285
s 15055
* 15056 5
s 15057
= 8360 15058
imp 15059 89
all 15060
imp 15061 89
* 1 15058
+ 15063 8358
= 17 15064
imp 15065 89
all 15066
imp 15067 89
imp 15068 89
imp 15062 15069
imp 15070 89
imp 15071 89
imp 15054 15072
imp 15073 89
imp 15074 89
imp 265 15075
imp 15076 89
imp 15077 89
all 15078
imp 15079 89
imp 15080 89
all 15081
imp 15082 89
+ 1309 794
= 184 15084
imp 15085 89
all 15086
imp 15087 89
imp 15088 1552
all 15089
all 15090
s 1206
* 15092 5
s 15093
= 769 15094
imp 15095 89
all 15096
imp 15097 89
* 1 15094
+ 15099 127
= 17 15100
imp 15101 89
all 15102
imp 15103 89
imp 15104 89
imp 15098 15105
imp 15106 89
imp 15107 89
imp 15091 15108
imp 15109 89
imp 15110 89
imp 265 15111
imp 15112 89
imp 15113 89
all 15114
imp 15115 89
imp 15116 89
all 15117
imp 15118 89
s 15084
= 184 15120
imp 15121 89
all 15122
imp 15123 89
imp 15124 1552
all 15125
all 15126
s 11863
+ 15128 1
s 15092
* 15130 5
s 15131
= 15129 15132
imp 15133 89
all 15134
imp 15135 89
* 1 15132
+ 15137 11863
= 17 15138
imp 15139 89
all 15140
imp 15141 89
imp 15142 89
imp 15136 15143
imp 15144 89
imp 15145 89
imp 15127 15146
imp 15147 89
imp 15148 89
imp 265 15149
imp 15150 89
imp 15151 89
all 15152
imp 15153 89
imp 15154 89
all 15155
imp 15156 89
imp 15119 15157
imp 897 2145
all 15159
all 15160
= 14026 906
imp 15162 89
all 15163
imp 15164 89
+ 911 14024
= 17 15166
imp 15167 89
all 15168
imp 15169 89
imp 15170 89
imp 15165 15171
imp 15172 89
imp 15173 89
imp 15161 15174
imp 15175 89
imp 15176 89
imp 265 15177
imp 15178 89
imp 15179 89
all 15180
imp 15181 89
imp 15182 89
all 15183
imp 15184 89
imp 13745 15185
all 15186
spec 934 285 2906
spec 15187 148 15188
spec 15158 370 15189
= 14456 15094
imp 15191 89
all 15192
imp 15193 89
+ 15099 11364
= 17 15195
imp 15196 89
all 15197
imp 15198 89
imp 15199 89
imp 15194 15200
imp 15201 89
imp 15202 89
imp 15091 15203
imp 15204 89
imp 15205 89
imp 265 15206
imp 15207 89
imp 15208 89
all 15209
imp 15210 89
imp 15211 89
all 15212
imp 15213 89
imp 14127 15214
spec 15215 1 2906
mp 1339 15216 2906
mp 15083 15190 15217
subst 14958 14959 14960 15046 15218
subst 14900 14901 163 14928 15219
intro 15220
mp 7163 2906 2906
intro 15222
intro 15223
mp 7165 2906 15224
intro 15225
dne 15226
mp 7163 15221 15227
intro 15228
mp 1339 2906 2906
intro 15230
intro 15231
mp 7165 2906 15232
intro 15233
dne 15234
mp 1339 15229 15235
intro 15236
mp 7166 15237 2906
mp 14864 2906 15238
intro 15239
gen 15240
mp 7168 14825 15241
intro 15242
dne 15243
intro 15244
gen 15245
intro 15246
gen 15247
mp 14645 14776 15248
intro 15249
gen 15250
gen 15251
gen 15252
mp 1252 14604 15253
intro 15254
imp 2458 5219
imp 15256 89
imp 15257 89
imp 265 15258
imp 15259 89
imp 15260 89
all 15261
imp 15262 89
imp 15263 89
all 15264
imp 15265 89
imp 2486 119
imp 15266 15267
all 15268
all 15269
imp 1189 15270
all 15271
imp 7117 5253
imp 15273 89
imp 15274 89
imp 265 15275
imp 15276 89
imp 15277 89
all 15278
imp 15279 89
imp 15280 89
all 15281
imp 15282 89
imp 7128 119
imp 15283 15284
all 15285
all 15286
ind 1189
imp 14656 1092
spec 1094 17 2906
spec 15289 1 15290
mp 7128 15291 2906
subst 2663 1 51 15292 4567
spec 15289 5 15290
mp 15283 15294 2906
subst 1910 51 1 15293 15295
intro 15296
intro 15297
gen 15298
gen 15299
mp 15287 15288 15300
= 17 7139
imp 15302 89
imp 4380 15303
imp 15304 89
imp 15305 89
all 15306
imp 1382 7164
imp 15308 89
imp 15309 89
all 15310
imp 15311 89
imp 6535 15312
imp 6642 1108
imp 15314 89
imp 15315 89
imp 265 15316
imp 15317 89
imp 15318 89
all 15319
imp 15320 89
imp 15321 89
all 15322
imp 15323 89
imp 1611 14792
imp 15325 89
imp 15326 89
all 15327
imp 15328 89
imp 15324 15329
all 15330
spec 1160 127 2906
spec 15331 17 15332
spec 15313 5 15333
mp 15266 15334 2906
= 17 7162
imp 15336 89
imp 1382 15337
imp 15338 89
imp 15339 89
all 15340
imp 13729 14792
imp 15342 89
imp 15343 89
all 15344
imp 15345 89
imp 6588 15346
spec 14821 127 14822
spec 15347 5 15348
mp 6524 15349 2906
= 127 17
= 11375 1
mp 15336 2906 2906
intro 15353
intro 15354
mp 15338 2906 15355
intro 15356
dne 15357
subst 1684 17 7162 15358 4596
= 11375 5433
imp 1354 5478
imp 15361 89
imp 15362 89
imp 265 15363
imp 15364 89
imp 15365 89
all 15366
imp 15367 89
imp 15368 89
all 15369
imp 15370 89
imp 4767 5502
imp 15372 89
imp 15373 89
imp 265 15374
imp 15375 89
imp 15376 89
all 15377
imp 15378 89
imp 15379 89
all 15380
imp 15381 89
imp 13729 1910
imp 15382 15383
imp 4818 5545
imp 15385 89
imp 15386 89
imp 265 15387
imp 15388 89
imp 15389 89
all 15390
imp 15391 89
imp 15392 89
all 15393
imp 15394 89
imp 13891 119
imp 15395 15396
all 15397
spec 15398 5 2906
spec 15384 1 15399
= 127 286
imp 15401 89
imp 15371 15402
mp 15371 2906 2906
intro 15404
intro 15405
mp 15403 2906 15406
intro 15407
dne 15408
mp 15371 15400 15409
mp 1382 2906 2906
intro 15411
intro 15412
mp 15338 2906 15413
intro 15414
dne 15415
mp 1382 15410 15416
refl 286
law 15418
subst 15360 5 1 15417 15419
subst 15352 7162 17 15359 15420
mp 15401 2906 2906
intro 15422
intro 15423
mp 15403 2906 15424
intro 15425
dne 15426
subst 12363 286 17 15421 15427
mp 15351 2906 15428
intro 15429
gen 15430
mp 15341 15350 15431
intro 15432
dne 15433
mp 37 2906 15434
intro 15435
gen 15436
mp 15307 15335 15437
intro 15438
dne 15439
intro 15440
intro 15441
gen 15442
gen 15443
intro 15444
gen 15445
mp 15272 15301 15446
gen 15447
mp 1191 15255 15448
intro 15449
imp 15307 89
= 127 7162
imp 15452 89
imp 1382 15453
imp 15454 89
imp 15455 89
all 15456
imp 15457 89
* 667 17
s 15459
= 7 15460
imp 15461 89
all 15462
imp 15463 89
* 1 15460
+ 15465 5
= 127 15466
imp 15467 89
all 15468
imp 15469 89
imp 15470 89
imp 15464 15471
imp 15472 89
imp 15473 89
all 15474
= 285 277
imp 15476 89
all 15477
imp 15478 89
imp 15479 89
imp 275 15480
imp 15481 89
imp 15482 89
all 15483
imp 15484 89
all 15485
spec 449 5 2906
spec 15486 1 15487
spec 447 127 15488
= 142 5433
imp 15490 89
imp 13729 15491
imp 15492 89
imp 15493 89
all 15494
imp 15495 89
spec 15494 1 2906
= 142 258
imp 15498 89
all 15499
imp 15500 89
imp 15501 89
imp 256 15502
imp 15503 89
= 621 277
imp 15505 89
all 15506
imp 15507 89
imp 15508 89
imp 275 15509
imp 15510 89
= 621 955
imp 15512 89
all 15513
imp 15514 89
imp 15515 89
imp 954 15516
imp 15517 89
imp 15511 15518
imp 1256 15519
all 15520
all 15521
= 184 1261
imp 15523 89
all 15524
imp 15525 89
+ 1266 17
= 142 15527
imp 15528 89
all 15529
imp 15530 89
imp 15531 89
imp 15526 15532
imp 15533 89
imp 15534 89
imp 15522 15535
imp 15536 89
imp 15537 89
imp 15504 15538
imp 15539 89
imp 15540 89
all 15541
imp 15542 89
spec 1380 17 2906
s 7072
= 250 15545
imp 15546 89
all 15547
imp 15548 89
* 1 15545
+ 15550 51
= 127 15551
imp 15552 89
all 15553
imp 15554 89
imp 15555 89
imp 15549 15556
imp 15557 89
* 289 142
s 15559
= 1122 15560
imp 15561 89
all 15562
imp 15563 89
* 1 15560
+ 15565 1120
= 285 15566
imp 15567 89
all 15568
imp 15569 89
imp 15570 89
imp 15564 15571
imp 15572 89
imp 851 15573
imp 947 15574
all 15575
all 15576
imp 15577 15474
imp 15578 89
imp 15579 89
imp 15558 15580
imp 15581 89
spec 15541 5 2906
mp 15558 2906 2906
= 769 3018
imp 15585 89
all 15586
imp 15587 89
= 7 493
imp 15589 89
all 15590
imp 15591 89
* 1 493
+ 15593 5
= 621 15594
imp 15595 89
all 15596
imp 15597 89
imp 15598 89
imp 15592 15599
imp 15600 89
s 412
* 15602 285
s 15603
= 950 15604
imp 15605 89
all 15606
imp 15607 89
* 1 15604
+ 15609 948
= 621 15610
imp 15611 89
all 15612
imp 15613 89
imp 15614 89
imp 15608 15615
imp 15616 89
imp 15601 15617
imp 15588 15618
* 289 621
s 15620
= 1312 15621
imp 15622 89
all 15623
imp 15624 89
* 1 15621
+ 15626 1310
= 628 15627
imp 15628 89
all 15629
imp 15630 89
imp 15631 89
imp 15625 15632
imp 15633 89
imp 637 15634
imp 5907 15635
all 15636
spec 15637 5 2906
spec 15619 1 15638
= 2122 1355
imp 15640 89
all 15641
imp 15642 89
= 2769 5
imp 15644 89
all 15645
imp 15646 89
imp 15647 9695
imp 10383 15648
= 323 17
imp 15650 89
all 15651
imp 15652 89
imp 123 10546
imp 15653 15654
all 15655
spec 140 6 2906
spec 15656 621 15657
spec 15649 893 15658
mp 947 15659 2906
spec 117 621 2906
mp 15643 15660 15661
mp 2455 15639 15662
mp 851 15663 2906
intro 15664
intro 15665
gen 15666
gen 15667
mp 15577 2906 15668
mp 15473 15669 2906
intro 15670
mp 15579 15584 15671
intro 15672
mp 15582 15583 15673
intro 15674
mp 15543 15544 15675
intro 15676
mp 1382 2906 15677
* 2459 17
s 15679
= 1051 15680
imp 15681 89
all 15682
imp 15683 89
* 1 15680
+ 15685 1049
= 127 15686
imp 15687 89
all 15688
imp 15689 89
imp 15690 89
imp 15684 15691
imp 15692 89
= 323 15680
imp 15694 89
all 15695
imp 15696 89
+ 15685 142
= 127 15698
imp 15699 89
all 15700
imp 15701 89
imp 15702 89
imp 15697 15703
imp 15704 89
* 6248 127
s 15706
= 2575 15707
imp 15708 89
all 15709
imp 15710 89
* 1 15707
+ 15712 285
= 142 15713
imp 15714 89
all 15715
imp 15716 89
imp 15717 89
imp 15711 15718
imp 15719 89
= 7 15707
imp 15721 89
all 15722
imp 15723 89
+ 15712 5
= 142 15725
imp 15726 89
all 15727
imp 15728 89
imp 15729 89
imp 15724 15730
imp 15731 89
imp 15732 12363
imp 15720 15733
* 5911 142
s 15735
= 184 15736
imp 15737 89
all 15738
imp 15739 89
* 1 15736
+ 15741 17
= 285 15742
imp 15743 89
all 15744
imp 15745 89
imp 15746 89
imp 15740 15747
imp 15748 89
= 7 15736
imp 15750 89
all 15751
imp 15752 89
+ 15741 5
= 285 15754
imp 15755 89
all 15756
imp 15757 89
imp 15758 89
imp 15753 15759
imp 15760 89
imp 15761 119
imp 15749 15762
all 15763
= 184 493
imp 15765 89
all 15766
imp 15767 89
+ 15593 17
= 621 15769
imp 15770 89
all 15771
imp 15772 89
imp 15773 89
imp 15768 15774
imp 15775 89
imp 15601 119
imp 15776 15777
all 15778
all 15779
= 628 571
imp 15781 89
all 15782
imp 15783 89
imp 15784 89
imp 569 15785
imp 15786 89
= 628 721
imp 15788 89
all 15789
imp 15790 89
imp 15791 89
imp 720 15792
imp 15793 89
imp 15794 119
imp 15787 15795
all 15796
all 15797
all 15798
spec 734 17 2906
spec 15799 5 15800
spec 15780 322 15801
spec 15764 127 15802
spec 15734 7162 15803
mp 15705 15804 2906
= 2575 667
imp 15806 89
all 15807
imp 15808 89
= 3017 893
imp 15810 89
all 15811
imp 15812 89
* 893 127
s 15814
= 7 15815
imp 15816 89
all 15817
imp 15818 89
* 1 15815
+ 15820 5
= 142 15821
imp 15822 89
all 15823
imp 15824 89
imp 15825 89
imp 15819 15826
imp 15827 89
= 864 15707
imp 15829 89
all 15830
imp 15831 89
+ 15712 862
= 142 15833
imp 15834 89
all 15835
imp 15836 89
imp 15837 89
imp 15832 15838
imp 15839 89
imp 15828 15840
imp 15813 15841
imp 2455 15574
all 15843
spec 15844 142 2906
spec 15842 1 15845
spec 107 322 2906
mp 15809 15846 15847
mp 15473 15848 2906
mp 15693 15805 15849
mp 15452 15678 15850
intro 15851
mp 15455 15497 15852
intro 15853
mp 15496 2906 15854
intro 15855
gen 15856
mp 15475 15489 15857
intro 15858
dne 15859
intro 15860
mp 1107 2906 2906
intro 15862
intro 15863
mp 1109 2906 15864
intro 15865
dne 15866
mp 1107 15861 15867
intro 15868
mp 900 2906 2906
intro 15870
intro 15871
mp 1109 2906 15872
intro 15873
dne 15874
mp 900 15869 15875
intro 15876
mp 1110 2906 2906
intro 15878
intro 15879
mp 1112 2906 15880
intro 15881
dne 15882
mp 1110 15877 15883
intro 15884
mp 265 2906 2906
intro 15886
intro 15887
mp 1112 2906 15888
intro 15889
dne 15890
mp 265 15885 15891
intro 15892
mp 1113 15893 2906
mp 15458 2906 15894
intro 15895
gen 15896
mp 1115 2906 15897
intro 15898
dne 15899
mp 15451 2906 15900
intro 15901
gen 15902
mp 1118 2906 15903
intro 15904
dne 15905
intro 15906
gen 15907
gen 15908
gen 15909
mp 1161 15450 15910
intro 15911
= 323 15545
imp 15913 89
all 15914
imp 15915 89
+ 15550 142
= 127 15917
imp 15918 89
all 15919
imp 15920 89
imp 15921 89
imp 15916 15922
imp 15923 89
= 7 15545
imp 15925 89
all 15926
imp 15927 89
+ 15550 5
= 127 15929
imp 15930 89
all 15931
imp 15932 89
imp 15933 89
imp 15928 15934
imp 15935 89
imp 15936 3003
imp 15924 15937
* 51 127
s 15939
= 184 15940
imp 15941 89
all 15942
imp 15943 89
* 1 15940
+ 15945 17
= 142 15946
imp 15947 89
all 15948
imp 15949 89
imp 15950 89
imp 15944 15951
imp 15952 89
= 7 15940
imp 15954 89
all 15955
imp 15956 89
+ 15945 5
= 142 15958
imp 15959 89
all 15960
imp 15961 89
imp 15962 89
imp 15957 15963
imp 15964 89
imp 15965 119
imp 15953 15966
all 15967
= 621 571
imp 15969 89
all 15970
imp 15971 89
imp 15972 89
imp 569 15973
imp 15974 89
= 621 721
imp 15976 89
all 15977
imp 15978 89
imp 15979 89
imp 720 15980
imp 15981 89
imp 15982 119
imp 15975 15983
all 15984
all 15985
all 15986
spec 734 5 2906
spec 15987 1 15988
spec 732 0 15989
spec 15968 17 15990
spec 15938 51 15991
mp 1079 15992 2906
mp 265 15993 2906
intro 15994
mp 1079 2906 2906
intro 15996
intro 15997
mp 1081 2906 15998
intro 15999
dne 16000
mp 1079 15995 16001
intro 16002
mp 1067 2906 2906
intro 16004
intro 16005
mp 1081 2906 16006
intro 16007
dne 16008
mp 1067 16003 16009
intro 16010
mp 1082 2906 2906
intro 16012
intro 16013
mp 1084 2906 16014
intro 16015
dne 16016
mp 1082 16011 16017
intro 16018
mp 1084 2906 15888
intro 16020
dne 16021
mp 265 16019 16022
intro 16023
mp 1085 16024 2906
mp 4587 2906 16025
intro 16026
gen 16027
mp 1087 2906 16028
intro 16029
dne 16030
mp 5071 2906 16031
intro 16032
gen 16033
mp 1090 2906 16034
intro 16035
dne 16036
intro 16037
gen 16038
gen 16039
mp 1095 15912 16040
intro 16041
= 8587 17
spec 12238 59 2906
* 285 69
= 16045 1
* 5136 5
= 16047 1
= 16047 64
refl 8586
law 16050
subst 16049 1801 127 2906 16051
subst 16048 370 17 2906 16052
= 1 16047
* 285 70
= 9354 16055
* 9362 1
* 621 59
= 16057 16058
all 16059
spec 86 142 2906
spec 16060 5 16061
spec 16056 1 16062
subst 16054 8586 8587 16063 16051
subst 16046 8586 17 16053 16064
mp 16043 16044 16065
intro 16066
mp 12240 2906 16067
intro 16068
gen 16069
mp 373 2906 16070
intro 16071
dne 16072
mp 12206 2906 16073
intro 16074
gen 16075
mp 373 2906 16076
intro 16077
dne 16078
intro 16079
intro 16080
gen 16081
gen 16082
gen 16083
mp 1048 16042 16084
intro 16085
imp 1119 89
all 16087
imp 16088 89
imp 1033 16089
all 16090
imp 1091 89
all 16092
imp 16093 89
ind 1033
spec 16092 51 2906
spec 320 1 2906
mp 320 16096 16097
intro 16098
mp 16094 16095 16099
imp 2486 89
all 16101
imp 16102 89
spec 16101 1438 2906
s 9203
+ 16105 1
= 16106 2461
imp 16107 89
all 16108
imp 16109 89
+ 2466 9203
= 17 16111
imp 16112 89
all 16113
imp 16114 89
imp 16115 89
imp 16110 16116
imp 16117 89
imp 16118 89
imp 2458 16119
imp 16120 89
imp 16121 89
imp 265 16122
imp 16123 89
imp 16124 89
all 16125
imp 16126 89
imp 16127 89
all 16128
imp 16129 89
imp 1149 16130
= 6614 906
imp 16132 89
all 16133
imp 16134 89
+ 911 6612
= 17 16136
imp 16137 89
all 16138
imp 16139 89
imp 16140 89
imp 16135 16141
imp 16142 89
imp 16143 89
imp 7150 16144
imp 16145 89
imp 16146 89
imp 265 16147
imp 16148 89
imp 16149 89
all 16150
imp 16151 89
imp 16152 89
all 16153
imp 16154 89
imp 1205 16155
all 16156
spec 934 17 2906
spec 16157 5 16158
spec 16131 1 16159
mp 892 16160 2906
mp 931 16104 16161
intro 16162
mp 16103 2906 16163
intro 16164
gen 16165
mp 1032 2906 16166
intro 16167
dne 16168
intro 16169
gen 16170
mp 16091 16100 16171
gen 16172
mp 1035 16086 16173
intro 16174
imp 2761 89
all 16176
imp 16177 89
spec 1029 5 2906
spec 16178 1 16179
imp 1339 2601
imp 16181 89
imp 16182 89
all 16183
imp 16184 89
imp 16185 6720
imp 16186 89
imp 16187 89
imp 4347 16188
imp 16189 89
imp 16190 89
imp 2742 16191
imp 16192 89
imp 16193 89
all 16194
imp 16195 89
imp 16196 89
all 16197
imp 16198 89
imp 1646 89
all 16200
imp 16201 89
imp 6728 89
all 16203
imp 16204 89
spec 16200 5 2906
spec 16203 1 2906
mp 1022 16207 2906
intro 16208
mp 16205 16206 16209
intro 16210
mp 16202 2906 16211
intro 16212
gen 16213
mp 1024 2906 16214
intro 16215
dne 16216
mp 16199 2906 16217
intro 16218
gen 16219
mp 1027 16180 16220
intro 16221
dne 16222
gen 16223
gen 16224
mp 1030 16175 16225
intro 16226
imp 349 16178
all 16228
all 16229
= 7 6
imp 16231 89
all 16232
imp 16233 89
imp 12741 16178
imp 2702 89
all 16236
imp 16237 89
imp 349 16238
all 16239
spec 16240 208 2906
spec 16235 1 16241
spec 107 208 2906
mp 16234 16242 16243
gen 16244
intro 16245
all 16235
imp 16229 16247
all 16248
= 7 0
imp 16250 89
all 16251
imp 16252 89
imp 16253 1028
all 16254
ind 16229
spec 196 1 2906
imp 112 201
imp 269 16258
spec 9698 0 9699
spec 16259 1 16260
mp 16253 16261 2906
mp 112 16262 6874
mp 195 16257 16263
intro 16264
dne 16265
intro 16266
gen 16267
mp 16255 16256 16268
imp 1491 89
imp 940 1493
imp 5353 5320
imp 16272 89
imp 16273 89
all 16274
imp 16275 89
imp 2302 1011
imp 1004 16277
imp 16278 89
imp 16276 16279
imp 16280 89
imp 16281 89
imp 16271 16282
imp 16283 89
imp 16284 89
imp 6915 16285
imp 16286 89
imp 16287 89
all 16288
imp 16289 89
spec 16176 0 2906
imp 1491 1493
= 64 5
imp 16293 89
imp 14656 16294
imp 16295 89
imp 16296 89
all 16297
imp 16298 89
imp 207 1507
imp 1505 16300
imp 16301 89
imp 16299 16302
imp 16303 89
imp 16304 89
imp 10860 16305
imp 16306 89
imp 16307 89
imp 16292 16308
imp 16309 89
spec 16288 1 2906
mp 16292 2906 7058
imp 7117 309
imp 16313 89
imp 16314 89
imp 265 16315
imp 16316 89
imp 16317 89
all 16318
imp 16319 89
imp 16320 89
all 16321
imp 16322 89
imp 56 89
imp 16323 16324
imp 16325 89
spec 16297 51 2906
spec 320 17 2906
mp 16323 2906 16328
spec 56 1 2906
mp 56 16329 16330
intro 16331
mp 16326 16327 16332
intro 16333
mp 16299 2906 16334
mp 16301 16335 7087
intro 16336
mp 16304 10874 16337
intro 16338
mp 16307 16312 16339
intro 16340
mp 16310 16311 16341
intro 16342
mp 16290 16291 16343
intro 16344
mp 16178 2906 16345
intro 16346
imp 4366 89
all 16348
imp 16349 89
imp 2563 89
all 16351
imp 16352 89
imp 532 16353
spec 16354 1 2906
+ 252 1
= 16356 17
imp 16357 89
all 16358
imp 16359 89
= 7 252
imp 16361 89
all 16362
imp 16363 89
= 184 15545
imp 16365 89
all 16366
imp 16367 89
+ 15545 1
= 16369 5
imp 16370 89
all 16371
imp 16372 89
imp 16373 201
imp 16368 16374
s 55
spec 9698 16376 9699
spec 16375 5 16377
= 208 16376
= 6 1
imp 16380 201
spec 125 208 2906
spec 16381 16376 16382
= 1 252
= 252 1
+ 1 51
spec 15 1 2906
spec 14 51 16387
+ 5 51
= 1 16389
= 16389 1
+ 1 0
s 16392
s 11299
= 16394 208
add0 1
law 16396
refl 16393
law 16398
subst 16395 16392 1 16397 16399
addS 1 0
law 16401
subst 16391 16393 208 16400 16402
refl 16386
law 16404
subst 16390 16386 208 16403 16405
= 252 208
refl 16376
law 16408
subst 16407 55 1 16330 16409
subst 16385 208 16386 16406 16410
subst 16385 16386 328 16388 16411
subst 16384 16376 328 16412 16409
subst 16380 16386 328 16388 16406
subst 16380 328 16376 16413 16414
mp 16379 16383 16415
mp 16364 16378 16416
= 1905 17
imp 16418 89
all 16419
imp 16420 89
= 16356 1801
imp 16422 89
all 16423
imp 16424 89
= 16369 5136
imp 16426 89
all 16427
imp 16428 89
= 10134 5
imp 16430 89
all 16431
imp 16432 89
imp 16433 16373
imp 16429 16434
+ 15940 1
= 16436 17
imp 16437 89
all 16438
imp 16439 89
= 16436 5
imp 16441 89
all 16442
imp 16443 89
imp 123 16444
imp 16440 16445
all 16446
spec 140 16376 2906
spec 16447 370 16448
spec 16435 5 16449
= 16369 1769
imp 16451 89
all 16452
imp 16453 89
imp 123 16454
imp 332 16455
imp 1308 16456
= 16369 9362
imp 16458 89
all 16459
imp 16460 89
imp 123 16461
imp 332 16462
imp 1577 16463
all 16464
= 16369 163
imp 16466 89
all 16467
imp 16468 89
imp 123 16469
imp 332 16470
imp 1505 16471
all 16472
all 16473
spec 344 51 2906
spec 16474 127 16475
spec 16465 1 16476
spec 16457 1 16477
imp 939 89
imp 6859 89
imp 16480 1904
spec 351 127 2906
spec 16481 51 16482
mp 16479 16483 2906
mp 1004 16478 16484
= 1006 0
subst 16486 0 1 4568 4648
subst 1910 370 0 16487 9414
mp 940 2906 16488
intro 16489
mp 206 16490 6876
intro 16491
mp 4181 6875 16492
mp 361 16485 16493
spec 107 1 2906
mp 107 16494 16495
mp 16425 16450 16496
imp 4645 16433
spec 125 370 2906
spec 16498 5 16499
mp 1040 16500 2906
mp 16421 16497 16501
mp 16360 16417 16502
mp 349 16355 16503
imp 2377 89
all 16505
imp 16506 89
imp 4440 89
all 16508
imp 16509 89
imp 2873 3380
imp 16511 89
imp 16512 89
all 16513
imp 16514 89
imp 16515 7510
imp 16516 89
imp 16517 89
imp 3378 16518
imp 16519 89
imp 16520 89
imp 2842 16521
imp 16522 89
imp 16523 89
all 16524
imp 16525 89
imp 16526 89
all 16527
imp 16528 89
= 412 0
imp 2773 16530
imp 2120 16530
imp 5907 2791
all 16533
all 16534
imp 16535 6577
imp 16536 89
imp 16537 89
imp 265 16538
imp 16539 89
imp 16540 89
all 16541
imp 16542 89
imp 16543 89
all 16544
imp 16545 89
imp 16546 2327
imp 16547 89
imp 16548 89
all 16549
imp 16550 89
imp 16551 4429
imp 16552 89
imp 16553 89
imp 16532 16554
imp 16555 89
imp 16556 89
imp 16531 16557
imp 16558 89
imp 16559 89
all 16560
imp 16561 89
spec 16527 183 2906
= 183 0
imp 2126 16564
imp 1534 16564
imp 6244 2145
all 16567
all 16568
imp 16569 6264
imp 16570 89
imp 16571 89
imp 265 16572
imp 16573 89
imp 16574 89
all 16575
imp 16576 89
imp 16577 89
all 16578
imp 16579 89
= 1438 285
imp 16581 89
imp 16580 16582
imp 16583 89
imp 16584 89
all 16585
imp 16586 89
imp 1578 2172
imp 2108 16588
imp 16589 89
imp 16587 16590
imp 16591 89
imp 16592 89
imp 16566 16593
imp 16594 89
imp 16595 89
imp 16565 16596
imp 16597 89
spec 16560 5 2906
mp 2126 2906 2906
intro 16600
dne 16601
intro 16602
mp 16565 2906 16603
mp 1534 2906 2906
intro 16605
dne 16606
intro 16607
mp 16566 2906 16608
imp 2455 1552
all 16610
all 16611
= 15129 2461
imp 16613 89
all 16614
imp 16615 89
+ 2466 11863
= 17 16617
imp 16618 89
all 16619
imp 16620 89
imp 16621 89
imp 16616 16622
imp 16623 89
imp 16624 89
imp 16612 16625
imp 16626 89
imp 16627 89
imp 265 16628
imp 16629 89
imp 16630 89
all 16631
imp 16632 89
imp 16633 89
all 16634
imp 16635 89
* 5433 5
= 16637 142
imp 16638 89
imp 16636 16639
imp 16640 89
spec 16585 5433 2906
= 14026 6250
imp 16643 89
all 16644
imp 16645 89
+ 6255 14024
= 17 16647
imp 16648 89
all 16649
imp 16650 89
imp 16651 89
imp 16646 16652
imp 16653 89
imp 16654 89
imp 16569 16655
imp 16656 89
imp 16657 89
imp 265 16658
imp 16659 89
imp 16660 89
all 16661
imp 16662 89
imp 16663 89
all 16664
imp 16665 89
imp 2199 16666
spec 14083 17 14084
spec 16667 1 16668
mp 1611 16669 2906
mp 16636 2906 16670
* 862 17
= 16672 1
* 621 64
* 628 8529
= 16675 1
= 16675 2167
refl 16674
law 16678
subst 16677 64 127 2906 16679
subst 16676 8358 142 2906 16680
* 1 1049
= 1 16675
* 1 9362
* 5 11531
= 16685 59
refl 16684
law 16687
subst 16686 9362 1049 11534 16688
spec 11404 5 11405
* 1579 5
* 9927 17
= 16692 1438
refl 16691
law 16694
subst 16693 1579 5433 11410 16695
= 1 16692
spec 11417 5 11423
subst 16697 16691 16674 16698 16695
subst 16676 16691 16637 16696 16699
subst 16676 16637 16684 16690 16700
subst 16676 16684 16682 16689 16701
subst 16683 16674 16682 16702 16679
subst 16673 16684 16682 16689 16690
subst 16673 16682 16674 16703 16704
subst 16673 16674 142 16681 16705
mp 16638 16671 16706
intro 16707
mp 16641 16642 16708
intro 16709
mp 16587 2906 16710
mp 2108 2906 2906
= 2167 0
mul0 621
law 16714
subst 16713 0 127 4310 16715
= 1 14378
refl 8358
law 16718
subst 16717 8358 142 2906 16719
subst 10599 8358 0 16716 16720
mp 1534 2906 16721
intro 16722
mp 1446 16712 16723
intro 16724
intro 16725
mp 16589 16711 16726
intro 16727
mp 16592 16609 16728
intro 16729
mp 16595 16604 16730
intro 16731
mp 16598 16599 16732
intro 16733
mp 16562 16563 16734
intro 16735
intro 16736
mp 994 2906 2906
intro 16738
intro 16739
mp 2684 2906 16740
intro 16741
dne 16742
mp 994 16737 16743
intro 16744
mp 1611 2906 2906
intro 16746
intro 16747
mp 2684 2906 16748
intro 16749
dne 16750
mp 1611 16745 16751
intro 16752
mp 2685 16753 2906
mp 16529 2906 16754
intro 16755
gen 16756
mp 2687 2906 16757
intro 16758
dne 16759
intro 16760
mp 2690 2906 2906
intro 16762
intro 16763
mp 2692 2906 16764
intro 16765
dne 16766
mp 2690 16761 16767
intro 16768
mp 2688 2906 2906
intro 16770
intro 16771
mp 2692 2906 16772
intro 16773
dne 16774
mp 2688 16769 16775
intro 16776
mp 2693 2906 2906
intro 16778
intro 16779
mp 2695 2906 16780
intro 16781
dne 16782
mp 2693 16777 16783
intro 16784
mp 2695 2906 13392
intro 16786
dne 16787
mp 943 16785 16788
intro 16789
mp 2696 2906 2906
intro 16791
intro 16792
mp 2698 2906 16793
intro 16794
dne 16795
mp 2696 16790 16796
intro 16797
mp 1596 2906 2906
intro 16799
intro 16800
mp 2698 2906 16801
intro 16802
dne 16803
mp 1596 16798 16804
intro 16805
mp 2699 16806 2906
mp 16510 2906 16807
intro 16808
gen 16809
mp 2701 2906 16810
intro 16811
dne 16812
mp 16507 2906 16813
intro 16814
gen 16815
mp 16237 16504 16816
intro 16817
dne 16818
mp 16350 2906 16819
intro 16820
gen 16821
mp 1042 2906 16822
intro 16823
dne 16824
mp 16178 2906 16825
intro 16826
mp 1507 16347 16827
intro 16828
dne 16829
mp 16178 2906 16830
intro 16831
mp 206 2906 2906
intro 16833
dne 16834
intro 16835
intro 16836
mp 16301 16335 16837
intro 16838
mp 16304 10874 16839
intro 16840
mp 16307 16312 16841
intro 16842
mp 16310 16311 16843
intro 16844
mp 16290 16291 16845
intro 16846
mp 16178 2906 16847
intro 16848
mp 207 16832 16849
intro 16850
dne 16851
mp 16178 2906 16852
intro 16853
intro 4551
mp 16301 16335 16855
intro 16856
mp 16304 10874 16857
intro 16858
mp 16307 16312 16859
intro 16860
mp 16310 16311 16861
intro 16862
mp 16290 16291 16863
intro 16864
mp 16178 2906 16865
intro 16866
mp 16270 16854 16867
intro 16868
dne 16869
intro 16870
imp 1863 16353
spec 16872 1 2906
imp 136 201
imp 844 16874
spec 9698 5 9699
spec 16875 17 16876
mp 349 16877 2906
= 769 6
imp 16879 89
all 16880
imp 16881 89
imp 16882 136
spec 247 5 2906
spec 16883 17 16884
mp 690 16885 2906
mp 488 16878 16886
mp 532 16873 16887
intro 16888
gen 16889
mp 16240 16871 16890
intro 16891
gen 16892
intro 16893
gen 16894
mp 16249 16269 16895
mp 16230 16246 16896
gen 16897
mp 1030 16227 16898
intro 16899
s 9313
+ 16901 1
= 16902 6250
imp 16903 89
all 16904
imp 16905 89
+ 6255 9313
= 17 16907
imp 16908 89
all 16909
imp 16910 89
imp 16911 89
imp 16906 16912
imp 16913 89
imp 16914 89
imp 6500 16915
imp 16916 89
imp 16917 89
imp 265 16918
imp 16919 89
imp 16920 89
all 16921
imp 16922 89
imp 16923 89
all 16924
imp 16925 89
= 7 490
imp 16927 89
all 16928
imp 16929 89
* 1 490
+ 16931 5
= 621 16932
imp 16933 89
all 16934
imp 16935 89
imp 16936 89
imp 16930 16937
imp 16938 89
imp 16939 284
imp 6244 16940
all 16941
all 16942
imp 16943 89
imp 16914 16944
imp 16945 89
imp 16946 89
all 16947
imp 16948 89
imp 16949 89
all 16950
imp 637 284
imp 5907 16952
all 16953
all 16954
imp 16955 89
imp 6576 16956
imp 16957 89
imp 16958 89
all 16959
imp 16960 89
imp 16961 89
all 16962
imp 16963 89
= 827 796
imp 16965 89
all 16966
imp 16967 89
imp 16968 89
imp 793 16969
imp 16970 89
imp 16971 284
imp 787 16972
all 16973
all 16974
imp 16975 89
imp 783 16976
imp 16977 89
imp 16978 89
all 16979
imp 16980 89
imp 16981 89
all 16982
imp 16983 89
all 16984
all 16985
spec 819 5 2906
spec 16986 1 16987
spec 817 412 16988
spec 16964 2018 16989
* 621 794
s 16991
+ 16992 1
= 16993 5913
imp 16994 89
all 16995
imp 16996 89
+ 5918 16991
= 17 16998
imp 16999 89
all 17000
imp 17001 89
imp 17002 89
imp 16997 17003
imp 17004 89
imp 17005 89
imp 6540 17006
imp 17007 89
imp 17008 89
imp 265 17009
imp 17010 89
imp 17011 89
all 17012
imp 17013 89
imp 17014 89
all 17015
imp 17016 89
imp 5942 1552
all 17018
all 17019
* 628 827
s 17021
+ 17022 1
= 17023 5948
imp 17024 89
all 17025
imp 17026 89
+ 5953 17021
= 17 17028
imp 17029 89
all 17030
imp 17031 89
imp 17032 89
imp 17027 17033
imp 17034 89
imp 17035 89
imp 17020 17036
imp 17037 89
imp 17038 89
imp 265 17039
imp 17040 89
imp 17041 89
all 17042
imp 17043 89
imp 17044 89
all 17045
imp 17046 89
= 127 258
imp 17048 89
all 17049
imp 17050 89
imp 17051 89
imp 256 17052
imp 17053 89
= 285 1317
imp 17055 89
all 17056
imp 17057 89
imp 17058 89
imp 1316 17059
imp 17060 89
imp 15482 17061
imp 5907 17062
all 17063
all 17064
= 127 16998
imp 17066 89
all 17067
imp 17068 89
imp 17069 89
imp 16997 17070
imp 17071 89
imp 17072 89
imp 17065 17073
imp 17074 89
imp 17075 89
imp 17054 17076
imp 17077 89
imp 17078 89
all 17079
imp 17080 89
spec 17045 5 2906
spec 17079 1 2906
= 250 15940
imp 17084 89
all 17085
imp 17086 89
+ 15945 51
= 142 17088
imp 17089 89
all 17090
imp 17091 89
imp 17092 89
imp 17087 17093
imp 17094 89
= 328 893
imp 17096 89
all 17097
imp 17098 89
= 328 1355
imp 17100 89
all 17101
imp 17102 89
* 51 142
s 17104
= 7 17105
imp 17106 89
all 17107
imp 17108 89
* 1 17105
+ 17110 5
= 285 17111
imp 17112 89
all 17113
imp 17114 89
imp 17115 89
imp 17109 17116
imp 17117 89
imp 17118 15936
imp 17103 17119
spec 16942 0 2906
spec 17120 51 17121
spec 356 285 2906
mp 17099 17122 17123
mp 17095 17124 2906
mp 265 2906 17125
= 5 628
imp 17127 89
* 289 285
s 17129
= 950 17130
imp 17131 89
all 17132
imp 17133 89
* 1 17130
+ 17135 948
= 621 17136
imp 17137 89
all 17138
imp 17139 89
imp 17140 89
imp 17134 17141
imp 17142 89
+ 289 1
= 17144 3018
imp 17145 89
all 17146
imp 17147 89
+ 15602 1
= 17149 3054
imp 17150 89
all 17151
imp 17152 89
* 15602 621
s 17154
= 7 17155
imp 17156 89
all 17157
imp 17158 89
* 1 17155
+ 17160 5
= 628 17161
imp 17162 89
all 17163
imp 17164 89
imp 17165 89
imp 17159 17166
imp 17167 89
* 15602 142
s 17169
= 7 17170
imp 17171 89
all 17172
imp 17173 89
* 1 17170
+ 17175 5
= 285 17176
imp 17177 89
all 17178
imp 17179 89
imp 17180 89
imp 17174 17181
imp 17182 89
imp 17168 17183
imp 17153 17184
imp 803 16939
imp 5942 17186
all 17187
spec 17188 6 2906
spec 17185 11762 17189
= 17149 6
imp 17191 89
all 17192
imp 17193 89
imp 9695 17194
spec 190 6 2906
spec 17195 628 17196
mp 1256 17197 2906
mp 17148 17190 17198
* 412 621
s 17200
= 7 17201
imp 17202 89
all 17203
imp 17204 89
* 1 17201
+ 17206 5
= 628 17207
imp 17208 89
all 17209
imp 17210 89
imp 17211 89
imp 17205 17212
imp 17213 89
= 1312 17155
imp 17215 89
all 17216
imp 17217 89
+ 17160 1310
= 628 17219
imp 17220 89
all 17221
imp 17222 89
imp 17223 89
imp 17218 17224
imp 17225 89
imp 17214 17226
imp 10408 17227
* 289 628
s 17229
= 1539 17230
imp 17231 89
all 17232
imp 17233 89
* 1 17230
+ 17235 1537
= 794 17236
imp 17237 89
all 17238
imp 17239 89
imp 17240 89
imp 17234 17241
imp 17242 89
imp 803 17243
imp 3013 17244
all 17245
spec 17246 5 2906
spec 17228 1 17247
mp 1256 17248 2906
all 17188
imp 5980 837
all 17251
all 17252
= 769 3054
imp 17254 89
all 17255
imp 17256 89
imp 728 17214
imp 17257 17258
imp 17253 17259
s 2129
= 184 17261
imp 17262 89
all 17263
imp 17264 89
* 183 827
s 17266
= 7 17267
imp 17268 89
all 17269
imp 17270 89
* 1 17267
+ 17272 5
= 1309 17273
imp 17274 89
all 17275
imp 17276 89
imp 17277 89
imp 17271 17278
imp 17279 89
imp 17280 803
imp 17265 17281
all 17282
all 17283
imp 16939 803
imp 5942 17285
imp 17284 17286
all 17287
* 183 1309
s 17289
= 7 17290
imp 17291 89
all 17292
imp 17293 89
* 1 17290
+ 17295 5
= 1536 17296
imp 17297 89
all 17298
imp 17299 89
imp 17300 89
imp 17294 17301
imp 17302 89
imp 17303 836
imp 620 17304
all 17305
all 17306
imp 637 836
imp 844 17308
imp 17307 17309
all 17310
all 17311
* 183 1536
s 17313
= 7 17314
imp 17315 89
all 17316
imp 17317 89
* 1 17314
+ 17319 5
= 2129 17320
imp 17321 89
all 17322
imp 17323 89
imp 17324 89
imp 17318 17325
imp 17326 89
= 1309 630
imp 17328 89
all 17329
imp 17330 89
imp 17331 89
imp 627 17332
imp 17333 89
imp 17327 17334
imp 620 17335
all 17336
all 17337
= 794 747
imp 17339 89
all 17340
imp 17341 89
imp 17342 89
imp 745 17343
imp 17344 89
imp 17345 17280
imp 844 17346
imp 17338 17347
all 17348
all 17349
all 17350
* 183 2129
s 17352
= 7 17353
imp 17354 89
all 17355
imp 17356 89
* 1 17353
+ 17358 5
= 2775 17359
imp 17360 89
all 17361
imp 17362 89
imp 17363 89
imp 17357 17364
imp 17365 89
imp 17366 637
imp 620 17367
all 17368
all 17369
imp 851 17303
imp 844 17371
imp 17370 17372
all 17373
all 17374
all 17375
all 17376
= 2843 829
imp 17378 89
all 17379
imp 17380 89
imp 17381 89
imp 826 17382
imp 17383 89
imp 17384 637
imp 620 17385
all 17386
all 17387
= 2129 630
imp 17389 89
all 17390
imp 17391 89
imp 17392 89
imp 627 17393
imp 17394 89
imp 851 17395
imp 844 17396
imp 17388 17397
all 17398
all 17399
all 17400
all 17401
all 17402
spec 860 285 2906
spec 17403 142 17404
spec 17377 127 17405
spec 17351 17 17406
spec 17312 1355 17407
spec 17288 5 17408
spec 17260 1 17409
mp 17250 17410 2906
mp 6244 17411 2906
mp 284 17412 2906
mp 16939 17249 17413
mp 17143 17199 17414
intro 17415
= 25 794
imp 17417 89
all 17418
imp 17419 89
imp 1911 9695
imp 136 17421
spec 225 5 2906
spec 17422 628 17423
spec 16883 628 16884
mp 6244 17425 2906
mp 17420 17424 17426
mp 17128 17427 2906
mp 1256 17416 17428
mp 962 2906 17429
intro 17430
* 17 1309
s 17432
+ 17433 1
s 6
* 17435 142
s 17436
= 17434 17437
imp 17438 89
all 17439
imp 17440 89
* 1 17437
+ 17442 17432
= 285 17443
imp 17444 89
all 17445
imp 17446 89
imp 17447 89
imp 17441 17448
imp 17449 89
subst 1647 5 628 2906 5091
* 5984 142
s 17452
= 1312 17453
imp 17454 89
all 17455
imp 17456 89
* 1 17453
+ 17458 1310
= 285 17459
imp 17460 89
all 17461
imp 17462 89
imp 17463 89
imp 17457 17464
imp 17465 89
* 3018 127
s 17467
= 7 17468
imp 17469 89
all 17470
imp 17471 89
* 1 17468
+ 17473 5
= 142 17474
imp 17475 89
all 17476
imp 17477 89
imp 17478 89
imp 17472 17479
imp 17480 89
= 3053 17468
imp 17482 89
all 17483
imp 17484 89
+ 17473 628
= 142 17486
imp 17487 89
all 17488
imp 17489 89
imp 17490 89
imp 17485 17491
imp 17492 89
* 3054 142
s 17494
= 3352 17495
imp 17496 89
all 17497
imp 17498 89
* 1 17495
+ 17500 794
= 285 17501
imp 17502 89
all 17503
imp 17504 89
imp 17505 89
imp 17499 17506
imp 17507 89
= 7 17495
imp 17509 89
all 17510
imp 17511 89
+ 17500 5
= 285 17513
imp 17514 89
all 17515
imp 17516 89
imp 17517 89
imp 17512 17518
imp 17519 89
imp 17520 10725
imp 17508 17521
* 3111 285
s 17523
= 184 17524
imp 17525 89
all 17526
imp 17527 89
* 1 17524
+ 17529 17
= 621 17530
imp 17531 89
all 17532
imp 17533 89
imp 17534 89
imp 17528 17535
imp 17536 89
= 7 17524
imp 17538 89
all 17539
imp 17540 89
+ 17529 5
= 621 17542
imp 17543 89
all 17544
imp 17545 89
imp 17546 89
imp 17541 17547
imp 17548 89
imp 17549 119
imp 17537 17550
all 17551
= 184 17201
imp 17553 89
all 17554
imp 17555 89
+ 17206 17
= 628 17557
imp 17558 89
all 17559
imp 17560 89
imp 17561 89
imp 17556 17562
imp 17563 89
imp 17214 119
imp 17564 17565
all 17566
all 17567
= 794 571
imp 17569 89
all 17570
imp 17571 89
imp 17572 89
imp 569 17573
imp 17574 89
= 794 721
imp 17576 89
all 17577
imp 17578 89
imp 17579 89
imp 720 17580
imp 17581 89
imp 17582 119
imp 17575 17583
all 17584
all 17585
all 17586
spec 734 127 2906
spec 17587 17 17588
spec 17568 628 17589
spec 17552 621 17590
spec 17522 1 17591
* 3018 285
s 17593
= 3053 17594
imp 17595 89
all 17596
imp 17597 89
* 1 17594
+ 17599 628
= 621 17600
imp 17601 89
all 17602
imp 17603 89
imp 17604 89
imp 17598 17605
imp 17606 89
= 3352 3018
imp 17608 89
all 17609
imp 17610 89
+ 3054 1
= 17612 3054
imp 17613 89
all 17614
imp 17615 89
* 3054 621
s 17617
= 7 17618
imp 17619 89
all 17620
imp 17621 89
* 1 17618
+ 17623 5
= 628 17624
imp 17625 89
all 17626
imp 17627 89
imp 17628 89
imp 17622 17629
imp 17630 89
imp 17631 17520
imp 17616 17632
spec 17188 628 2906
spec 17633 621 17634
spec 107 1355 2906
mp 17611 17635 17636
mp 17607 17637 2906
mp 17493 17592 17638
= 184 534
imp 17640 89
all 17641
imp 17642 89
* 1 534
+ 17644 17
= 285 17645
imp 17646 89
all 17647
imp 17648 89
imp 17649 89
imp 17643 17650
imp 17651 89
subst 17652 5 628 2906 2906
mp 17481 17639 17653
subst 17466 621 1 17654 2906
subst 17450 628 5 17451 17655
mp 962 2906 17656
intro 17657
mp 17128 17431 17658
intro 17659
dne 17660
intro 17661
intro 17662
gen 17663
gen 17664
mp 6500 2906 17665
mp 16914 17666 2906
intro 17667
mp 16917 17126 17668
intro 17669
mp 16920 17083 17670
intro 17671
mp 17081 17082 17672
intro 17673
intro 17674
mp 16943 2906 2906
intro 17676
intro 17677
mp 16945 2906 17678
intro 17679
dne 17680
mp 16943 17675 17681
intro 17682
mp 16914 2906 2906
intro 17684
intro 17685
mp 16945 2906 17686
intro 17687
dne 17688
mp 16914 17683 17689
intro 17690
mp 16946 17691 2906
mp 17047 2906 17692
intro 17693
gen 17694
mp 16948 2906 17695
intro 17696
dne 17697
mp 17017 2906 17698
intro 17699
gen 17700
mp 16951 16990 17701
intro 17702
dne 17703
intro 17704
mp 783 2906 2906
intro 17706
intro 17707
mp 882 2906 17708
intro 17709
dne 17710
mp 783 17705 17711
intro 17712
mp 880 2906 2906
intro 17714
intro 17715
mp 882 2906 17716
intro 17717
dne 17718
mp 880 17713 17719
intro 17720
mp 883 2906 2906
intro 17722
intro 17723
mp 885 2906 17724
intro 17725
dne 17726
mp 883 17721 17727
intro 17728
mp 885 2906 15888
intro 17730
dne 17731
mp 265 17729 17732
intro 17733
mp 886 17734 2906
mp 16926 2906 17735
intro 17736
gen 17737
mp 888 2906 17738
intro 17739
dne 17740
mp 6497 2906 17741
intro 17742
gen 17743
mp 891 2906 17744
intro 17745
dne 17746
intro 17747
gen 17748
gen 17749
gen 17750
mp 935 16900 17751
intro 17752
* 412 628
s 17754
= 7 17755
imp 17756 89
all 17757
imp 17758 89
* 1 17755
+ 17760 5
= 794 17761
imp 17762 89
all 17763
imp 17764 89
imp 17765 89
imp 17759 17766
imp 17767 89
imp 17768 89
all 17769
imp 836 89
all 17771
imp 17772 89
= 1309 277
imp 17774 89
all 17775
imp 17776 89
imp 17777 89
imp 275 17778
imp 17779 89
imp 17780 89
all 17781
imp 17782 89
all 17783
spec 449 621 2906
spec 17784 285 17785
spec 17773 5 17786
= 184 17755
imp 17788 89
all 17789
imp 17790 89
+ 17760 17
= 794 17792
imp 17793 89
all 17794
imp 17795 89
imp 17796 89
imp 17791 17797
imp 17798 89
* 322 794
s 17800
= 7 17801
imp 17802 89
all 17803
imp 17804 89
* 1 17801
+ 17806 5
= 827 17807
imp 17808 89
all 17809
imp 17810 89
imp 17811 89
imp 17805 17812
imp 17813 89
* 322 621
s 17815
= 184 17816
imp 17817 89
all 17818
imp 17819 89
* 1 17816
+ 17821 17
= 628 17822
imp 17823 89
all 17824
imp 17825 89
imp 17826 89
imp 17820 17827
imp 17828 89
= 7 17816
imp 17830 89
all 17831
imp 17832 89
+ 17821 5
= 628 17834
imp 17835 89
all 17836
imp 17837 89
imp 17838 89
imp 17833 17839
imp 17840 89
imp 17841 119
imp 17829 17842
* 667 628
s 17844
= 184 17845
imp 17846 89
all 17847
imp 17848 89
* 1 17845
+ 17850 17
= 794 17851
imp 17852 89
all 17853
imp 17854 89
imp 17855 89
imp 17849 17856
imp 17857 89
= 7 17845
imp 17859 89
all 17860
imp 17861 89
+ 17850 5
= 794 17863
imp 17864 89
all 17865
imp 17866 89
imp 17867 89
imp 17862 17868
imp 17869 89
imp 17870 119
imp 17858 17871
all 17872
* 412 794
s 17874
= 184 17875
imp 17876 89
all 17877
imp 17878 89
* 1 17875
+ 17880 17
= 827 17881
imp 17882 89
all 17883
imp 17884 89
imp 17885 89
imp 17879 17886
imp 17887 89
= 7 17875
imp 17889 89
all 17890
imp 17891 89
+ 17880 5
= 827 17893
imp 17894 89
all 17895
imp 17896 89
imp 17897 89
imp 17892 17898
imp 17899 89
imp 17900 119
imp 17888 17901
all 17902
all 17903
= 1309 571
imp 17905 89
all 17906
imp 17907 89
imp 17908 89
imp 569 17909
imp 17910 89
= 1309 721
imp 17912 89
all 17913
imp 17914 89
imp 17915 89
imp 720 17916
imp 17917 89
imp 17918 119
imp 17911 17919
all 17920
all 17921
all 17922
spec 734 285 2906
spec 17923 142 17924
spec 17904 17 17925
spec 17873 1 17926
spec 17843 5 17927
= 769 142
imp 17929 89
all 17930
imp 17931 89
= 323 285
imp 17933 89
all 17934
imp 17935 89
imp 17814 17841
imp 17936 17937
imp 787 17281
all 17939
spec 17940 17 2906
spec 17938 1 17941
mp 17932 17942 2906
mp 17768 17943 2906
mp 15601 17928 17944
mp 15776 17945 2906
subst 17814 1 5 17946 2906
mp 17799 2906 17947
intro 17948
gen 17949
mp 17770 17787 17950
intro 17951
dne 17952
intro 17953
intro 17954
intro 17955
gen 17956
gen 17957
gen 17958
gen 17959
gen 17960
gen 17961
gen 17962
mp 861 17753 17963
intro 17964
imp 477 397
imp 361 17966
all 17967
+ 285 17
+ 17969 1
= 17970 5
imp 17971 89
all 17972
imp 17973 89
imp 17974 89
imp 17968 17975
imp 17976 89
imp 17977 89
imp 361 17978
imp 17979 89
imp 17980 89
all 17981
+ 621 127
+ 17983 1
= 17984 5
imp 17985 89
all 17986
imp 17987 89
imp 17988 89
imp 400 17989
imp 17990 89
imp 17991 89
imp 361 17992
imp 17993 89
imp 17994 89
all 17995
imp 17996 89
spec 410 128 2906
spec 17997 5 17998
imp 836 284
imp 947 18000
all 18001
all 18002
imp 18003 89
imp 1173 18004
imp 18005 89
imp 18006 89
all 18007
imp 18008 89
imp 18009 89
all 18010
imp 18011 89
imp 803 754
imp 787 18013
all 18014
all 18015
imp 18016 89
all 18017
imp 12996 397
imp 361 18019
all 18020
imp 836 754
imp 947 18022
all 18023
all 18024
imp 18025 89
all 18026
imp 18027 89
imp 10594 18028
imp 18021 18029
imp 361 18030
imp 17280 754
imp 620 18032
all 18033
all 18034
imp 18035 89
all 18036
imp 18037 89
imp 13083 18038
imp 400 18039
imp 361 18040
all 18041
= 1536 630
imp 18043 89
all 18044
imp 18045 89
imp 18046 89
imp 627 18047
imp 18048 89
imp 18049 754
imp 620 18050
all 18051
all 18052
imp 18053 89
all 18054
imp 18055 89
imp 15647 18056
imp 400 18057
imp 361 18058
all 18059
all 18060
spec 767 142 2906
spec 18061 127 18062
spec 18042 17 18063
spec 18031 1 18064
mp 361 18065 2906
mp 17968 18066 2906
= 1403 17969
imp 18068 89
all 18069
imp 18070 89
= 1528 17983
imp 18072 89
all 18073
imp 18074 89
imp 17988 10594
imp 18075 18076
imp 123 13083
imp 13047 18078
all 18079
spec 140 142 2906
spec 18080 12127 18081
spec 18077 1 18082
= 12127 12127
spec 18069 5 2906
refl 12127
law 18086
mp 18084 18085 18087
intro 18088
mp 18071 18083 18089
mp 17974 18090 2906
mp 6859 18067 18091
imp 17280 284
imp 1256 18093
all 18094
all 18095
imp 18096 89
imp 2587 18097
imp 18098 89
imp 18099 89
all 18100
imp 18101 89
imp 18102 89
all 18103
imp 18104 89
* 667 127
s 18106
= 323 18107
imp 18108 89
all 18109
imp 18110 89
* 1 18107
+ 18112 142
= 5 18113
imp 18114 89
all 18115
imp 18116 89
imp 18117 89
imp 18111 18118
imp 18119 89
= 142 16932
imp 18121 89
all 18122
imp 18123 89
imp 18124 89
imp 16930 18125
imp 18126 89
= 127 16932
imp 18128 89
all 18129
imp 18130 89
imp 18131 89
imp 16930 18132
imp 18133 89
imp 18127 18134
imp 947 18135
all 18136
all 18137
imp 18138 89
imp 18120 18139
imp 18140 89
imp 18141 89
all 18142
imp 12996 525
imp 361 18144
all 18145
imp 10598 606
imp 361 18147
all 18148
* 893 142
s 18150
= 184 18151
imp 18152 89
all 18153
imp 18154 89
* 1 18151
+ 18156 17
= 5 18157
imp 18158 89
all 18159
imp 18160 89
imp 18161 89
imp 18155 18162
imp 18163 89
= 285 630
imp 18165 89
all 18166
imp 18167 89
imp 18168 89
imp 627 18169
imp 18170 89
imp 18171 644
imp 1256 18172
all 18173
all 18174
imp 18175 89
imp 18164 18176
imp 18177 89
imp 18178 89
all 18179
imp 18180 89
imp 393 18181
imp 18149 18182
imp 602 18183
imp 393 481
imp 361 18185
all 18186
= 5 15769
imp 18188 89
all 18189
imp 18190 89
imp 18191 89
imp 15768 18192
imp 18193 89
= 621 796
imp 18195 89
all 18196
imp 18197 89
imp 18198 89
imp 793 18199
imp 18200 89
= 127 796
imp 18202 89
all 18203
imp 18204 89
imp 18205 89
imp 793 18206
imp 18207 89
imp 18201 18208
imp 620 18209
all 18210
all 18211
imp 18212 89
imp 18194 18213
imp 18214 89
imp 18215 89
all 18216
imp 18217 89
imp 477 18218
imp 18187 18219
imp 473 18220
all 18221
spec 660 1 2906
spec 659 5 18223
spec 18222 127 18224
spec 18184 17 18225
mp 332 18226 2906
mp 18146 18227 2906
= 17984 17
imp 18229 89
all 18230
imp 18231 89
= 128 17983
imp 18233 89
all 18234
imp 18235 89
+ 628 142
= 143 18237
imp 18238 89
all 18239
imp 18240 89
+ 18237 1
= 18242 5
imp 18243 89
all 18244
imp 18245 89
imp 18246 739
imp 18241 18247
spec 6862 17969 6863
spec 18248 5 18249
+ 17 285
= 18251 17969
spec 18234 285 2906
spec 6155 285 6156
mp 18252 18253 18254
intro 18255
mp 18236 18250 18256
mp 18232 18257 2906
mp 132 18228 18258
imp 17303 284
imp 1351 18260
all 18261
all 18262
imp 18263 89
imp 4717 18264
imp 18265 89
imp 18266 89
all 18267
imp 18268 89
imp 18269 89
all 18270
imp 18271 89
spec 18270 1 2906
imp 836 18134
imp 947 18274
all 18275
all 18276
imp 18277 89
imp 18120 18278
imp 18279 89
spec 18100 17 2906
mp 18120 2906 2906
= 285 17207
imp 18283 89
all 18284
imp 18285 89
imp 18286 89
imp 17205 18287
imp 18288 89
= 142 17207
imp 18290 89
all 18291
imp 18292 89
imp 18293 89
imp 17205 18294
imp 18295 89
imp 18289 18296
imp 10383 18297
= 285 796
imp 18299 89
all 18300
imp 18301 89
imp 18302 89
imp 793 18303
imp 18304 89
imp 18201 18305
imp 1351 18306
all 18307
spec 18308 5 2906
spec 18298 1 18309
mp 947 18310 2906
* 412 827
s 18312
= 7 18313
imp 18314 89
all 18315
imp 18316 89
* 1 18313
+ 18318 5
= 1309 18319
imp 18320 89
all 18321
imp 18322 89
imp 18323 89
imp 18317 18324
imp 18325 89
imp 18326 18289
imp 10383 18327
imp 17303 18201
imp 1351 18329
all 18330
spec 18331 5 2906
spec 18328 1 18332
mp 947 18333 2906
mp 836 18334 2906
mp 18127 18311 18335
intro 18336
intro 18337
gen 18338
gen 18339
mp 18277 18282 18340
intro 18341
mp 18280 18281 18342
intro 18343
mp 18102 18273 18344
intro 18345
intro 18346
mp 18138 2906 2906
intro 18348
intro 18349
mp 18140 2906 18350
intro 18351
dne 18352
mp 18138 18347 18353
intro 18354
intro 18282
intro 18356
mp 18140 2906 18357
intro 18358
dne 18359
mp 18120 18355 18360
intro 18361
mp 18141 18362 2906
mp 18272 2906 18363
intro 18364
gen 18365
mp 18143 18259 18366
intro 18367
dne 18368
mp 18105 2906 18369
intro 18370
gen 18371
mp 18018 18092 18372
intro 18373
dne 18374
intro 18375
mp 17974 2906 2906
intro 18377
intro 18378
mp 17976 2906 18379
intro 18380
dne 18381
mp 17974 18376 18382
intro 18383
mp 17968 2906 2906
intro 18385
intro 18386
mp 17976 2906 18387
intro 18388
dne 18389
mp 17968 18384 18390
intro 18391
mp 17977 2906 2906
intro 18393
intro 18394
mp 17979 2906 18395
intro 18396
dne 18397
mp 17977 18392 18398
intro 18399
mp 361 2906 2906
intro 18401
intro 18402
mp 17979 2906 18403
intro 18404
dne 18405
mp 361 18400 18406
intro 18407
mp 17980 18408 2906
mp 18012 2906 18409
intro 18410
gen 18411
mp 17982 17999 18412
intro 18413
dne 18414
gen 18415
gen 18416
gen 18417
gen 18418
mp 820 17965 18419
intro 18420
imp 803 18134
imp 1952 18422
all 18423
all 18424
imp 18425 89
all 18426
imp 18427 89
imp 393 18428
all 18429
spec 18429 5 2906
mp 9560 18431 9586
intro 18432
= 184 322
imp 18434 89
all 18435
imp 18436 89
imp 18437 18422
all 18438
all 18439
imp 18440 89
all 18441
imp 18442 89
imp 532 18443
imp 18429 18444
all 18445
= 2 17
imp 18447 89
all 18448
imp 18449 89
imp 269 755
all 18451
all 18452
imp 18453 89
all 18454
imp 18455 89
imp 18450 18456
ind 18429
= 0 277
imp 18459 89
all 18460
imp 18461 89
imp 18462 89
imp 275 18463
imp 18464 89
imp 16939 18465
imp 269 18466
all 18467
all 18468
spec 18454 0 2906
= 184 17
imp 18471 89
all 18472
imp 18473 89
spec 196 5 2906
= 769 0
imp 18476 89
all 18477
imp 18478 89
imp 112 9695
imp 18479 18480
spec 15656 0 15657
spec 18481 5 18482
mp 269 18483 2906
spec 112 5 2906
mp 18450 18484 18485
mp 18474 18475 18486
intro 18487
dne 18488
intro 18489
intro 18490
gen 18491
gen 18492
mp 18469 18470 18493
intro 18494
intro 18495
mp 18457 18458 18496
mp 393 2906 2906
= 184 667
imp 18499 89
all 18500
imp 18501 89
imp 836 644
imp 18502 18503
all 18504
all 18505
imp 18506 89
all 18507
imp 18508 89
imp 17214 89
all 18510
imp 803 89
all 18512
imp 18513 89
= 827 277
imp 18515 89
all 18516
imp 18517 89
imp 18518 89
imp 275 18519
imp 18520 89
imp 18521 89
all 18522
imp 18523 89
all 18524
spec 449 285 2906
spec 18525 142 18526
spec 18514 5 18527
imp 17280 18208
imp 897 18529
all 18530
all 18531
imp 18532 89
all 18533
imp 18534 89
s 5389
= 184 18536
imp 18537 89
all 18538
imp 18539 89
* 1 18536
+ 18541 17
= 5 18542
imp 18543 89
all 18544
imp 18545 89
imp 18546 89
imp 18540 18547
imp 18548 89
imp 18305 18208
imp 787 18550
all 18551
all 18552
imp 18553 89
imp 18549 18554
imp 18555 89
imp 18556 89
all 18557
imp 12996 2003
imp 361 18559
all 18560
s 5396
= 184 18562
imp 18563 89
all 18564
imp 18565 89
* 1 18562
+ 18567 17
= 5 18568
imp 18569 89
all 18570
imp 18571 89
imp 18572 89
imp 18566 18573
imp 18574 89
= 621 829
imp 18576 89
all 18577
imp 18578 89
imp 18579 89
imp 826 18580
imp 18581 89
= 127 829
imp 18583 89
all 18584
imp 18585 89
imp 18586 89
imp 826 18587
imp 18588 89
imp 18582 18589
imp 947 18590
all 18591
all 18592
imp 18593 89
imp 18575 18594
imp 18595 89
imp 18596 89
all 18597
imp 18598 89
imp 12996 18599
imp 18561 18600
imp 4179 18601
imp 393 4681
imp 361 18603
all 18604
= 5 17792
imp 18606 89
all 18607
imp 18608 89
imp 18609 89
imp 17791 18610
imp 18611 89
= 628 17273
imp 18613 89
all 18614
imp 18615 89
imp 18616 89
imp 17271 18617
imp 18618 89
= 127 17273
imp 18620 89
all 18621
imp 18622 89
imp 18623 89
imp 17271 18624
imp 18625 89
imp 18619 18626
imp 620 18627
all 18628
all 18629
imp 18630 89
imp 18612 18631
imp 18632 89
imp 18633 89
all 18634
imp 18635 89
imp 10598 18636
imp 18605 18637
imp 9773 18638
all 18639
= 794 630
imp 18641 89
all 18642
imp 18643 89
imp 18644 89
imp 627 18645
imp 18646 89
imp 18647 644
imp 620 18648
all 18649
all 18650
imp 18651 89
imp 616 18652
imp 18653 89
imp 18654 89
all 18655
imp 18656 89
imp 393 18657
imp 609 18658
imp 602 18659
all 18660
all 18661
spec 660 5 2906
spec 18662 127 18663
spec 18640 17 18664
spec 18602 1 18665
mp 473 18666 2906
= 8 628
imp 18668 89
all 18669
imp 18670 89
imp 18671 2003
imp 361 18672
spec 18673 1 2906
mp 361 18674 2906
= 143 621
imp 18676 89
all 18677
imp 18678 89
imp 6859 123
imp 9666 18680
spec 140 1 2906
spec 139 127 18682
spec 18681 285 18683
mp 477 18684 2906
mp 18679 18685 2906
mp 10598 18675 18686
intro 18687
intro 18688
gen 18689
mp 484 18667 18690
= 2122 142
imp 18692 89
all 18693
imp 18694 89
imp 15647 123
imp 17420 18696
spec 139 621 18682
spec 18697 127 18698
* 322 628
s 18700
= 7 18701
imp 18702 89
all 18703
imp 18704 89
* 1 18701
+ 18706 5
= 794 18707
imp 18708 89
all 18709
imp 18710 89
imp 18711 89
imp 18705 18712
imp 18713 89
= 8 794
imp 18715 89
all 18716
imp 18717 89
imp 18714 18718
= 8 827
imp 18720 89
all 18721
imp 18722 89
imp 836 18723
all 18724
= 8 1309
imp 18726 89
all 18727
imp 18728 89
imp 17780 18729
all 18730
all 18731
spec 665 621 2906
spec 18732 285 18733
spec 18725 17 18734
spec 18719 1 18735
mp 17214 18736 2906
mp 18671 18699 18737
mp 18695 18738 2906
mp 477 18691 18739
imp 17303 18589
imp 2455 18741
all 18742
all 18743
imp 18744 89
all 18745
imp 18746 89
spec 18745 1 2906
= 5 285
imp 18749 89
= 769 628
imp 18751 89
all 18752
imp 18753 89
= 621 17893
imp 18755 89
all 18756
imp 18757 89
imp 18758 89
imp 17892 18759
imp 18760 89
= 142 17893
imp 18762 89
all 18763
imp 18764 89
imp 18765 89
imp 17892 18766
imp 18767 89
imp 18761 18768
imp 18754 18769
= 285 17273
imp 18771 89
all 18772
imp 18773 89
imp 18774 89
imp 17271 18775
imp 18776 89
imp 18619 18777
imp 1256 18778
all 18779
spec 18780 5 2906
spec 18770 1 18781
mp 787 18782 2906
* 412 1309
s 18784
= 7 18785
imp 18786 89
all 18787
imp 18788 89
* 1 18785
+ 18790 5
= 1536 18791
imp 18792 89
all 18793
imp 18794 89
imp 18795 89
imp 18789 18796
imp 18797 89
imp 18798 18761
imp 18754 18799
imp 17327 18619
imp 1256 18801
all 18802
spec 18803 5 2906
spec 18800 1 18804
mp 787 18805 2906
mp 17280 18806 2906
mp 18305 18783 18807
intro 18808
spec 17422 285 17423
spec 16883 285 16884
mp 897 18811 2906
mp 9671 18810 18812
mp 18750 18813 2906
mp 787 18809 18814
mp 18208 2906 18815
intro 18816
* 6 794
s 18818
= 184 18819
imp 18820 89
all 18821
imp 18822 89
* 1 18819
+ 18824 17
= 142 18825
imp 18826 89
all 18827
imp 18828 89
imp 18829 89
imp 18823 18830
imp 18831 89
subst 1647 5 285 2906 5091
* 893 827
s 18834
= 7 18835
imp 18836 89
all 18837
imp 18838 89
* 1 18835
+ 18840 5
= 1309 18841
imp 18842 89
all 18843
imp 18844 89
imp 18845 89
imp 18839 18846
imp 18847 89
* 1355 794
s 18849
= 7 18850
imp 18851 89
all 18852
imp 18853 89
* 1 18850
+ 18855 5
= 142 18856
imp 18857 89
all 18858
imp 18859 89
imp 18860 89
imp 18854 18861
imp 18862 89
= 323 18835
imp 18864 89
all 18865
imp 18866 89
+ 18840 142
= 1309 18868
imp 18869 89
all 18870
imp 18871 89
imp 18872 89
imp 18867 18873
imp 18874 89
* 1355 1309
s 18876
= 2575 18877
imp 18878 89
all 18879
imp 18880 89
* 1 18877
+ 18882 285
= 1536 18883
imp 18884 89
all 18885
imp 18886 89
imp 18887 89
imp 18881 18888
imp 18889 89
= 7 18877
imp 18891 89
all 18892
imp 18893 89
+ 18882 5
= 1536 18895
imp 18896 89
all 18897
imp 18898 89
imp 18899 89
imp 18894 18900
imp 18901 89
imp 18902 12363
imp 18890 18903
* 3018 1536
s 18905
= 184 18906
imp 18907 89
all 18908
imp 18909 89
* 1 18906
+ 18911 17
= 2129 18912
imp 18913 89
all 18914
imp 18915 89
imp 18916 89
imp 18910 18917
imp 18918 89
= 7 18906
imp 18920 89
all 18921
imp 18922 89
+ 18911 5
= 2129 18924
imp 18925 89
all 18926
imp 18927 89
imp 18928 89
imp 18923 18929
imp 18930 89
imp 18931 119
imp 18919 18932
all 18933
* 412 2129
s 18935
= 184 18936
imp 18937 89
all 18938
imp 18939 89
* 1 18936
+ 18941 17
= 2775 18942
imp 18943 89
all 18944
imp 18945 89
imp 18946 89
imp 18940 18947
imp 18948 89
= 7 18936
imp 18950 89
all 18951
imp 18952 89
+ 18941 5
= 2775 18954
imp 18955 89
all 18956
imp 18957 89
imp 18958 89
imp 18953 18959
imp 18960 89
imp 18961 119
imp 18949 18962
all 18963
all 18964
= 2843 571
imp 18966 89
all 18967
imp 18968 89
imp 18969 89
imp 569 18970
imp 18971 89
= 2843 721
imp 18973 89
all 18974
imp 18975 89
imp 18976 89
imp 720 18977
imp 18978 89
imp 18979 119
imp 18972 18980
all 18981
all 18982
all 18983
spec 734 827 2906
spec 18984 794 18985
spec 18965 285 18986
spec 18934 127 18987
spec 18904 1 18988
mp 18875 18989 2906
mp 18848 18990 2906
subst 18863 127 1 18991 2906
intro 18992
* 6 1309
s 18994
= 184 18995
imp 18996 89
all 18997
imp 18998 89
* 1 18995
+ 19000 17
= 1536 19001
imp 19002 89
all 19003
imp 19004 89
imp 19005 89
imp 18999 19006
imp 19007 89
refl 285
law 19009
subst 3101 285 5 18833 19010
subst 19008 5 285 19011 2906
mp 18848 18993 19012
subst 18832 285 5 18833 19013
mp 18208 2906 19014
intro 19015
mp 18750 18817 19016
intro 19017
dne 19018
intro 19019
intro 19020
gen 19021
gen 19022
mp 18532 18748 19023
intro 19024
intro 19025
mp 18553 2906 2906
intro 19027
intro 19028
mp 18555 2906 19029
intro 19030
dne 19031
mp 18553 19026 19032
intro 19033
mp 18549 2906 2906
intro 19035
intro 19036
mp 18555 2906 19037
intro 19038
dne 19039
mp 18549 19034 19040
intro 19041
mp 18556 19042 2906
mp 18747 2906 19043
intro 19044
gen 19045
mp 18558 18740 19046
intro 19047
dne 19048
mp 18535 2906 19049
intro 19050
gen 19051
mp 18511 18528 19052
intro 19053
dne 19054
mp 18509 2906 19055
intro 19056
gen 19057
mp 18427 18498 19058
intro 19059
dne 19060
intro 19061
= 25 183
imp 19063 89
all 19064
imp 19065 89
imp 201 123
imp 19066 19067
spec 139 208 18682
spec 19068 17 19069
spec 117 1 2906
mp 117 19070 19071
mp 532 19072 2906
mp 393 19062 19073
intro 19074
intro 19075
gen 19076
mp 18446 18497 19077
mp 18430 18433 19078
intro 19079
intro 19080
intro 19081
gen 19082
gen 19083
gen 19084
gen 19085
mp 768 18421 19086
intro 19087
+ 579 5
= 19089 285
imp 19090 89
all 19091
imp 19092 89
imp 19093 89
imp 720 19094
imp 19095 89
+ 579 17
= 19097 285
imp 19098 89
all 19099
imp 19100 89
imp 19101 89
imp 569 19102
imp 19103 89
= 769 18536
imp 19105 89
all 19106
imp 19107 89
* 18536 1
+ 19109 127
= 19110 621
imp 19111 89
all 19112
imp 19113 89
imp 19114 89
imp 19108 19115
imp 19116 89
= 7 18536
imp 19118 89
all 19119
imp 19120 89
+ 19109 5
= 19122 621
imp 19123 89
all 19124
imp 19125 89
imp 19126 89
imp 19121 19127
imp 19128 89
imp 19129 1910
imp 19117 19130
* 18562 1
+ 19132 17
= 19133 628
imp 19134 89
all 19135
imp 19136 89
imp 19137 89
imp 18566 19138
imp 19139 89
= 7 18562
imp 19141 89
all 19142
imp 19143 89
+ 19132 5
= 19145 628
imp 19146 89
all 19147
imp 19148 89
imp 19149 89
imp 19144 19150
imp 19151 89
imp 19152 119
imp 19140 19153
all 19154
= 691 794
imp 19156 89
all 19157
imp 19158 89
imp 19159 89
imp 690 19160
imp 19161 89
= 418 794
imp 19163 89
all 19164
imp 19165 89
imp 19166 89
imp 416 19167
imp 19168 89
imp 19169 119
imp 19162 19170
all 19171
all 19172
spec 710 142 2906
spec 19173 270 19174
spec 19155 5 19175
spec 19131 1 19176
+ 18541 5
= 621 19178
imp 19179 89
all 19180
imp 19181 89
imp 19182 89
imp 19121 19183
imp 19184 89
imp 19185 19129
* 623 1
+ 19187 5
= 19188 628
imp 19189 89
all 19190
imp 19191 89
imp 19192 89
imp 627 19193
imp 19194 89
imp 637 19195
all 19196
= 794 277
imp 19198 89
all 19199
imp 19200 89
imp 19201 89
imp 275 19202
imp 19203 89
= 432 794
imp 19205 89
all 19206
imp 19207 89
imp 19208 89
imp 275 19209
imp 19210 89
imp 19204 19211
all 19212
all 19213
spec 715 142 2906
spec 19214 127 19215
spec 19197 17 19216
spec 19186 5 19217
mp 578 19218 2906
mp 19104 19177 19219
spec 19186 1 19217
mp 728 19221 2906
mp 19096 19220 19222
intro 19223
intro 19224
gen 19225
gen 19226
gen 19227
gen 19228
gen 19229
mp 735 19088 19230
intro 19231
mp 275 2906 2906
intro 19233
intro 19234
mp 283 2906 19235
intro 19236
dne 19237
mp 275 2906 19238
mp 281 2906 2906
intro 19240
intro 19241
mp 283 2906 19242
intro 19243
dne 19244
spec 19099 1 2906
* 537 5
+ 19247 17
= 19248 1
subst 4257 142 277 2906 4259
= 19248 42
= 579 570
spec 66 271 2906
spec 19252 1 19253
refl 432
law 19255
subst 19251 431 276 19254 19256
subst 19249 277 142 19250 19257
mp 433 19246 19258
intro 19259
mp 19101 2906 19260
intro 19261
gen 19262
mp 280 19245 19263
intro 19264
dne 19265
mp 436 19239 19266
intro 19267
intro 19268
gen 19269
gen 19270
gen 19271
gen 19272
mp 716 19232 19273
intro 19274
imp 677 89
all 19276
+ 672 17
= 673 19278
= 10715 6154
= 142 127
imp 19280 19281
spec 10720 17 10721
spec 19282 672 19283
+ 15459 142
= 19285 1
* 667 1
+ 19287 127
+ 15459 127
= 19288 19289
= 769 667
imp 19291 89
all 19292
imp 19293 89
= 323 893
imp 19295 89
all 19296
imp 19297 89
+ 967 127
= 19299 621
+ 19287 142
= 19301 621
imp 19302 219
imp 19300 19303
imp 19298 19304
= 2575 1355
imp 19306 89
all 19307
imp 19308 89
+ 1260 142
= 19310 628
* 893 1
+ 19312 285
= 19313 628
imp 19314 219
imp 19311 19315
imp 19309 19316
all 19317
= 3017 3018
imp 19319 89
all 19320
imp 19321 89
+ 1356 285
= 19323 794
* 1355 1
+ 19325 17
= 19326 794
imp 19327 219
imp 19324 19328
imp 19322 19329
all 19330
all 19331
= 323 3054
imp 19333 89
all 19334
imp 19335 89
+ 3019 127
= 19337 827
* 3018 1
+ 19339 17
= 19340 827
imp 19341 219
imp 19338 19342
imp 19336 19343
all 19344
all 19345
all 19346
all 10650
spec 685 285 2906
spec 19348 142 19349
spec 19347 17 19350
spec 19332 127 19351
spec 19318 1 19352
spec 19305 5 19353
mp 19294 19354 2906
mp 677 19355 2906
mp 674 19356 2906
mp 123 6766 19357
= 2575 893
imp 19359 89
all 19360
imp 19361 89
= 19285 621
= 19288 621
imp 19364 393
imp 19363 19365
imp 19362 19366
= 3017 1355
imp 19368 89
all 19369
imp 19370 89
+ 1260 285
= 19372 628
+ 19312 142
= 19374 628
imp 19375 219
imp 19373 19376
imp 19371 19377
all 19378
= 3053 3018
imp 19380 89
all 19381
imp 19382 89
+ 1356 621
= 19384 794
imp 19385 19328
imp 19383 19386
all 19387
all 19388
spec 19347 127 19350
spec 19389 17 19390
spec 19379 5 19391
spec 19367 1 19392
mp 671 19393 2906
mp 674 19394 2906
mp 677 19395 2906
mp 219 19358 19396
subst 1647 5 1 19397 5091
subst 2663 1 5 19398 4567
refl 19278
law 19400
subst 19290 5 1 19399 19401
= 1 19299
refl 676
law 19404
subst 19403 676 285 2906 19405
subst 4688 676 19278 19402 19406
subst 19286 285 19278 19407 2906
mp 19279 19284 19408
mp 15351 2906 19409
intro 19410
gen 19411
mp 19277 2906 19412
intro 19413
dne 19414
mp 37 2906 19415
intro 19416
gen 19417
mp 694 2906 19418
intro 19419
dne 19420
intro 19421
mp 702 2906 2906
intro 19423
intro 19424
mp 704 2906 19425
intro 19426
dne 19427
mp 702 19422 19428
intro 19429
mp 416 2906 2906
intro 19431
intro 19432
mp 704 2906 19433
intro 19434
dne 19435
mp 416 19430 19436
intro 19437
mp 705 19438 2906
intro 19439
mp 695 2906 2906
intro 19441
intro 19442
mp 697 2906 19443
intro 19444
dne 19445
mp 695 19440 19446
intro 19447
intro 12784
intro 19449
mp 697 2906 19450
intro 19451
dne 19452
mp 690 19448 19453
intro 19454
mp 698 19455 2906
intro 19456
intro 19457
gen 19458
gen 19459
gen 19460
gen 19461
mp 711 19275 19462
intro 19463
s 19285
+ 19465 1
= 19466 19285
imp 19467 89
all 19468
imp 19469 89
spec 196 673 2906
+ 19299 1
= 19472 19285
imp 19473 89
all 19474
imp 19475 89
= 19466 19299
imp 19477 89
all 19478
imp 19479 89
+ 15814 285
s 19481
+ 19482 1
* 893 17
+ 19484 142
= 19483 19485
imp 19486 89
all 19487
imp 19488 89
+ 19485 1
= 19490 5
imp 19491 89
all 19492
imp 19493 89
= 19483 5
imp 19495 89
all 19496
imp 19497 89
imp 19494 19498
imp 19489 19499
* 1355 142
+ 19501 621
s 19502
+ 19503 1
= 19504 17
imp 19505 89
all 19506
imp 19507 89
= 19504 5
imp 19509 89
all 19510
imp 19511 89
imp 123 19512
imp 19508 19513
all 19514
s 673
spec 140 19516 2906
spec 19515 676 19517
spec 19500 673 19518
+ 15459 667
+ 19520 1
= 19521 19299
imp 19522 89
all 19523
imp 19524 89
= 19466 19520
imp 19526 89
all 19527
imp 19528 89
+ 15814 893
= 19483 19530
imp 19531 89
all 19532
imp 19533 89
+ 19530 1
= 19535 5
imp 19536 89
all 19537
imp 19538 89
imp 19539 19498
imp 19534 19540
+ 672 322
spec 19515 19542 19517
spec 19541 676 19543
+ 15459 322
+ 19545 1
= 19546 19520
imp 19547 89
all 19548
imp 19549 89
= 19466 19545
imp 19551 89
all 19552
imp 19553 89
+ 15814 667
= 19483 19555
imp 19556 89
all 19557
imp 19558 89
+ 19555 1
= 19560 5
imp 19561 89
all 19562
imp 19563 89
imp 19564 19498
imp 19559 19565
+ 672 412
spec 19515 19567 19517
spec 19566 19542 19568
= 19516 19567
= 19465 1
imp 19571 19498
spec 125 19516 2906
spec 19572 19567 19573
= 1 19545
addS 672 127
law 19576
refl 19567
law 19578
subst 19575 19567 19516 19577 19579
mp 19570 19574 19580
mp 19554 19569 19581
+ 15459 1
= 19583 15459
imp 19584 89
all 19585
imp 19586 89
+ 15814 1
= 19588 15814
imp 19589 89
all 19590
imp 19591 89
+ 15814 5
= 19560 19593
imp 19594 89
all 19595
imp 19596 89
imp 10782 19597
imp 19592 19598
+ 19501 1
= 19600 19501
imp 19601 89
all 19602
imp 19603 89
+ 19501 17
+ 19605 1
+ 19501 5
= 19606 19607
imp 19608 89
all 19609
imp 19610 89
imp 123 19611
imp 19604 19612
all 19613
+ 17593 1
= 19615 127
imp 19616 89
all 19617
imp 19618 89
+ 17593 17
+ 19620 1
= 19621 150
imp 19622 89
all 19623
imp 19624 89
imp 123 19625
imp 19619 19626
all 19627
all 19628
spec 159 672 2906
spec 19629 672 19630
spec 19614 412 19631
spec 19599 322 19632
spec 107 672 2906
mp 19587 19633 19634
mp 671 19635 2906
mp 19550 19582 19636
mp 19529 19544 19637
+ 967 1
= 19639 19299
imp 19640 89
all 19641
imp 19642 89
= 19521 967
imp 19644 89
all 19645
imp 19646 89
= 19535 19484
imp 19648 89
all 19649
imp 19650 89
+ 19484 1
= 19652 5
imp 19653 89
all 19654
imp 19655 89
imp 19656 19539
imp 19651 19657
+ 19501 1355
+ 19659 1
= 19660 17
imp 19661 89
all 19662
imp 19663 89
= 19660 5
imp 19665 89
all 19666
imp 19667 89
imp 123 19668
imp 19664 19669
all 19670
spec 140 19542 2906
spec 19671 675 19672
spec 19658 676 19673
* 667 183
+ 19675 1
= 19676 967
imp 19677 89
all 19678
imp 19679 89
= 19521 19675
imp 19681 89
all 19682
imp 19683 89
* 893 412
= 19535 19685
imp 19686 89
all 19687
imp 19688 89
+ 19685 1
= 19690 5
imp 19691 89
all 19692
imp 19693 89
imp 19694 19539
imp 19689 19695
* 322 6
spec 19671 19697 19672
spec 19696 675 19698
= 19542 19697
= 19520 1
imp 19701 19539
spec 125 19542 2906
spec 19702 19697 19703
= 1 19675
mulS 322 5
law 19706
refl 19697
law 19708
subst 19705 19697 19542 19707 19709
mp 19700 19704 19710
mp 19684 19699 19711
= 19690 1260
imp 19713 89
all 19714
imp 19715 89
imp 9695 19716
imp 15813 19717
= 3053 1355
imp 19719 89
all 19720
imp 19721 89
* 1355 17
+ 19723 1
= 19724 1356
imp 19725 89
all 19726
imp 19727 89
imp 123 19728
imp 19722 19729
all 19730
= 3352 127
imp 19732 89
all 19733
imp 19734 89
* 3018 17
+ 19736 1
= 19737 163
imp 19738 89
all 19739
imp 19740 89
imp 123 19741
imp 19735 19742
all 19743
all 19744
spec 172 322 2906
spec 19745 322 19746
spec 19731 6 19747
spec 19718 1 19748
mp 15809 19749 15847
mp 201 19750 2906
mp 19680 19712 19751
mp 19647 19674 19752
= 676 676
spec 19641 17 2906
mp 19754 19755 19405
intro 19756
mp 19643 19753 19757
mp 19525 19638 19758
mp 19480 19519 19759
= 676 673
= 19299 1
imp 19762 19494
spec 125 676 2906
spec 19763 673 19764
= 1 19285
refl 673
law 19767
subst 19766 673 285 2906 19768
subst 19762 285 673 19769 2906
mp 19761 19765 19770
mp 19476 19760 19771
mp 19470 19471 19772
intro 19773
imp 219 89
spec 351 1 2906
spec 350 5 19776
mp 19775 19777 2906
mp 201 19774 19778
intro 19779
dne 19780
intro 19781
intro 19782
intro 19783
gen 19784
gen 19785
gen 19786
gen 19787
gen 19788
gen 19789
mp 686 19464 19790
intro 19791
+ 5 276
= 19793 142
spec 9664 276 2906
* 5 537
+ 17 19796
= 19797 1
spec 10204 276 10205
subst 19798 277 142 19250 19799
mp 19794 19795 19800
intro 19801
mp 9666 2906 19802
intro 19803
gen 19804
mp 280 19245 19805
intro 19806
dne 19807
intro 19808
gen 19809
gen 19810
gen 19811
gen 19812
mp 666 19792 19813
intro 19814
s 10674
* 19816 1
* 18536 17
s 19818
= 19817 19819
imp 19820 89
all 19821
imp 19822 89
imp 1863 19823
all 19824
imp 19825 89
all 19826
imp 219 481
imp 361 19828
all 19829
* 6 621
s 19831
* 19832 1
* 17201 17
s 19834
= 19833 19835
imp 19836 89
all 19837
imp 19838 89
imp 532 19839
all 19840
imp 19841 89
all 19842
imp 19843 89
imp 19830 19844
imp 473 19845
spec 551 17 2906
spec 19846 5 19847
mp 602 19848 2906
mp 609 19849 2906
+ 18541 127
= 5 19851
imp 19852 89
all 19853
imp 19854 89
imp 19855 89
imp 19108 19856
imp 19857 89
imp 803 18208
imp 787 19859
all 19860
all 19861
imp 19862 89
imp 19858 19863
imp 19864 89
imp 19865 89
all 19866
imp 19867 89
s 19247
* 536 285
+ 19870 17
* 19869 19871
+ 285 19872
= 19873 571
imp 19874 89
all 19875
imp 19876 89
imp 19877 89
imp 569 19878
imp 19879 89
* 18562 127
s 19881
* 5396 628
+ 19883 142
* 19882 19884
+ 628 19885
= 19886 630
imp 19887 89
all 19888
imp 19889 89
imp 19890 89
imp 627 19891
imp 19892 89
imp 637 19893
imp 620 19894
all 19895
all 19896
imp 19897 89
imp 19880 19898
imp 19899 89
s 431
* 270 142
+ 19902 5
* 19901 19903
+ 142 19904
spec 19866 19905 2906
= 25 536
imp 19907 89
all 19908
imp 19909 89
imp 136 16882
spec 190 5 2906
spec 19911 270 19912
= 143 536
imp 19914 89
all 19915
imp 19916 89
imp 6859 136
imp 10586 19918
imp 123 739
imp 1388 19920
all 19921
spec 140 5 2906
spec 19922 127 19923
spec 19919 270 19924
mp 9580 19925 2906
+ 17104 1
= 19927 536
imp 19928 89
all 19929
imp 19930 89
= 143 17104
imp 19932 89
all 19933
imp 19934 89
= 1403 5409
imp 19936 89
all 19937
imp 19938 89
+ 5409 1
= 19940 5
imp 19941 89
all 19942
imp 19943 89
imp 19944 6859
imp 19939 19945
imp 123 10594
imp 13029 19947
all 19948
spec 140 127 2906
spec 19949 15939 19950
spec 19946 270 19951
= 127 15939
spec 12364 15939 12365
= 1 17104
spec 56 127 2906
refl 15939
law 19957
subst 19955 15939 127 19956 19958
mp 19953 19954 19959
mp 19935 19952 19960
= 143 142
imp 19962 89
all 19963
imp 19964 89
= 19940 672
imp 19966 89
all 19967
imp 19968 89
imp 6859 19969
imp 10542 19970
= 328 667
imp 19972 89
all 19973
imp 19974 89
+ 7072 1
= 19976 967
imp 19977 89
all 19978
imp 19979 89
imp 123 19980
imp 19975 19981
all 19982
= 19976 163
imp 19984 89
all 19985
imp 19986 89
imp 123 19987
imp 602 19988
all 19989
all 19990
spec 172 51 2906
spec 19991 183 19992
spec 19983 127 19993
spec 19971 127 19994
spec 356 17 2906
mp 10538 19995 19996
spec 107 127 2906
mp 19965 19997 19998
mp 19931 19961 19999
mp 19917 19926 20000
mp 19910 19913 20001
mp 569 2906 20002
* 1 19903
+ 20004 142
* 20005 271
+ 20006 5
= 19905 20007
spec 19875 20005 2906
s 579
* 20010 19871
+ 285 20011
* 1 19871
+ 20013 285
* 20014 537
+ 20015 17
= 20012 20016
s 19109
* 5389 621
+ 20019 5
* 20018 20020
+ 621 20021
* 1 20020
+ 20023 621
* 20024 18536
+ 20025 5
= 20022 20026
all 20027
s 19132
* 5396 17
+ 20030 5
* 20029 20031
+ 17 20032
* 1 20031
+ 20034 17
* 20035 18562
+ 20036 5
= 20033 20037
all 20038
all 20039
spec 564 270 2906
spec 20040 142 20041
spec 20028 5 20042
spec 20017 1 20043
mp 20008 20009 20044
intro 20045
mp 19877 20003 20046
intro 20047
mp 19880 2906 20048
= 19187 19885
imp 20050 89
all 20051
imp 20052 89
* 17755 1
= 20054 5
imp 20055 89
all 20056
imp 20057 89
+ 794 5
= 20059 17792
imp 20060 89
all 20061
imp 20062 89
imp 20063 89
imp 17791 20064
imp 20065 89
imp 20058 20066
imp 17799 20067
+ 20019 127
* 19819 20069
= 184 17801
imp 20071 89
all 20072
imp 20073 89
+ 17806 17
= 827 20075
imp 20076 89
all 20077
imp 20078 89
imp 20079 89
imp 20074 20080
imp 20081 89
* 17801 1
= 20083 5
imp 20084 89
all 20085
imp 20086 89
+ 827 5
= 20088 20075
imp 20089 89
all 20090
imp 20091 89
imp 20092 89
imp 20074 20093
imp 20094 89
imp 20087 20095
imp 20082 20096
all 20097
= 184 18313
imp 20099 89
all 20100
imp 20101 89
+ 18318 17
= 1309 20103
imp 20104 89
all 20105
imp 20106 89
imp 20107 89
imp 20102 20108
imp 20109 89
* 18313 1
= 20111 5
imp 20112 89
all 20113
imp 20114 89
+ 1309 5
= 20116 20103
imp 20117 89
all 20118
imp 20119 89
imp 20120 89
imp 20102 20121
imp 20122 89
imp 20115 20123
imp 20110 20124
all 20125
all 20126
= 1536 571
imp 20128 89
all 20129
imp 20130 89
imp 20131 89
imp 569 20132
imp 20133 89
+ 1536 5
= 20135 571
imp 20136 89
all 20137
imp 20138 89
imp 20139 89
imp 569 20140
imp 20141 89
imp 583 20142
imp 20134 20143
all 20144
all 20145
all 20146
spec 597 621 2906
spec 20147 285 20148
spec 20127 5 20149
spec 20098 1 20150
spec 20068 20070 20151
mp 637 20152 2906
= 19187 19882
imp 20154 89
all 20155
imp 20156 89
* 893 628
s 20158
* 20159 142
s 20160
= 20054 20161
imp 20162 89
all 20163
imp 20164 89
* 20161 5
= 20054 20166
imp 20167 89
all 20168
imp 20169 89
imp 20165 20170
= 20083 17
imp 20172 89
all 20173
imp 20174 89
= 20083 69
imp 20176 89
all 20177
imp 20178 89
imp 20175 20179
all 20180
spec 381 19816 2906
spec 20181 19819 20182
spec 20171 20069 20183
* 6 628
s 20185
* 20186 1
= 20187 20161
imp 20188 89
all 20189
imp 20190 89
imp 10133 20191
spec 20192 5 2906
mp 620 20193 2906
mp 20157 20184 20194
mp 20053 20153 20195
intro 20196
intro 20197
gen 20198
gen 20199
mp 19897 20049 20200
intro 20201
mp 19900 19906 20202
intro 20203
mp 19868 2906 20204
intro 20205
gen 20206
mp 19827 19850 20207
intro 20208
dne 20209
intro 20210
intro 20211
intro 20212
gen 20213
gen 20214
gen 20215
gen 20216
mp 661 19815 20217
intro 20218
mp 569 2906 2906
intro 20220
intro 20221
mp 577 2906 20222
intro 20223
dne 20224
mp 569 2906 20225
mp 575 2906 2906
intro 20227
intro 20228
mp 577 2906 20229
intro 20230
dne 20231
= 7737 19851
imp 20233 89
all 20234
imp 20235 89
= 19109 17
imp 20237 89
all 20238
+ 628 127
+ 18567 142
= 20240 20241
imp 20242 89
all 20243
imp 20244 89
* 8 18536
+ 20246 127
= 7737 20247
spec 20243 8 2906
* 18 18562
+ 20250 142
= 6154 20251
* 5 18536
+ 20253 127
refl 621
law 20255
subst 2113 621 20254 2906 20256
* 17 18562
+ 20258 142
+ 20259 1
= 20260 20251
* 18562 5
= 1 20262
refl 19109
law 20264
subst 20263 19109 17 2906 20265
subst 1684 17 19109 20266 4596
+ 20259 20262
= 20268 1
* 1 5394
* 5 5394
+ 286 127
+ 20271 20272
+ 5 20273
+ 7162 20274
+ 20270 20275
+ 1 20276
= 1 20251
= 20251 1
+ 20271 286
+ 5 20280
+ 7162 20281
+ 20270 20282
+ 1 20283
+ 20284 127
* 5 5412
* 17 5412
+ 20287 11375
+ 17 20288
+ 1049 20289
+ 20286 20290
+ 5 20291
+ 20292 142
= 20293 1
+ 20283 127
+ 1 20295
+ 20291 142
+ 5 20297
= 20298 8
= 20297 1
+ 20282 127
+ 20270 20301
+ 20290 142
+ 20286 20303
+ 20286 1
= 20304 20305
= 20303 1
+ 20281 127
+ 7162 20308
+ 20289 142
+ 1049 20310
+ 1049 1
= 20311 20312
= 20310 1
+ 20280 127
+ 5 20315
+ 20288 142
+ 17 20317
= 20318 25
+ 20288 1
+ 11375 1
+ 20287 20321
= 20320 20322
* 127 5557
+ 20324 5
+ 20325 1
+ 20324 8
= 20326 20327
all 20328
spec 23 20271 2906
spec 20329 286 20330
spec 20323 127 20331
refl 20316
law 20333
subst 20319 20315 20273 20332 20334
+ 20289 1
+ 17 20320
= 20336 20337
+ 127 8
= 174 20339
all 20340
spec 23 5 2906
spec 20341 20280 20342
spec 20338 127 20343
subst 20314 20316 20274 20335 20344
refl 20309
law 20346
subst 20313 20308 20274 20345 20347
+ 20290 1
+ 1049 20336
= 20349 20350
+ 5588 5
+ 20352 1
+ 5588 8
= 20353 20354
all 20355
spec 23 7162 2906
spec 20356 20281 20357
spec 20351 127 20358
subst 20307 20309 20275 20348 20359
refl 20302
law 20361
subst 20306 20301 20275 20360 20362
+ 20291 1
+ 20286 20349
= 20364 20365
* 17 5557
+ 20367 5
+ 20368 1
+ 20367 8
= 20369 20370
all 20371
spec 23 20270 2906
spec 20372 20282 20373
spec 20366 127 20374
subst 20300 20302 20276 20363 20375
refl 20296
law 20377
subst 20299 20295 20276 20376 20378
+ 20292 1
+ 5 20364
= 20380 20381
spec 23 1 2906
spec 22 20283 20383
spec 20382 127 20384
subst 20294 20296 20277 20379 20385
= 20251 10715
= 20250 1
+ 51 5395
* 13 20389
+ 5412 621
+ 51 20391
* 12198 20392
= 20393 1
+ 20270 7162
+ 1 20395
+ 20396 20281
+ 20286 1049
+ 5 20398
+ 20399 20289
= 20400 1
+ 20395 20281
+ 1 20402
+ 20398 20289
+ 5 20404
= 20405 8
+ 20398 1
+ 20286 20312
= 20407 20408
spec 20372 7162 20373
spec 20409 20281 20410
refl 20403
law 20412
subst 20406 20402 20283 20411 20413
+ 20399 1
+ 5 20407
= 20415 20416
spec 22 20395 20383
spec 20417 20281 20418
subst 20401 20403 20284 20414 20419
* 1 20389
* 5 20389
+ 20421 20422
* 5 20392
* 17 20392
+ 20424 20425
= 20426 1
+ 20396 20422
+ 20399 20425
= 20429 20415
= 20425 1
* 5 51
* 5 5395
+ 20432 20433
* 17 20391
+ 9062 20435
= 20436 1
+ 5 20433
+ 17 20435
= 20439 25
+ 5412 1
* 17 20441
+ 20287 70
= 20442 20443
* 127 8
+ 163 370
= 20445 20446
all 20447
spec 74 5 2906
spec 20448 5394 20449
spec 20444 285 20450
refl 20438
law 20452
subst 20440 20433 20280 20451 20453
+ 1 20435
= 20436 20455
refl 20434
law 20457
subst 20456 20432 5 14736 20458
subst 20437 20438 20281 20454 20459
* 17 328
+ 9062 70
= 20461 20462
spec 20448 51 20449
spec 20463 5395 20464
subst 20431 20434 20281 20460 20465
refl 20428
law 20467
subst 20430 20422 20281 20466 20468
+ 1 20425
= 20426 20470
= 20424 1
* 1 5395
+ 52 20473
* 5 20391
+ 20432 20475
= 20476 1
+ 1 20473
+ 5 20475
= 20479 8
* 5 20441
+ 20286 59
= 20481 20482
spec 74 1 2906
spec 73 5394 20484
spec 20483 285 20485
refl 20478
law 20487
subst 20480 20473 20395 20486 20488
+ 1 20475
= 20476 20490
refl 20474
law 20492
subst 20491 52 1 4581 20493
subst 20477 20478 20396 20489 20494
* 5 328
+ 20432 59
= 20496 20497
spec 73 51 20484
spec 20498 5395 20499
subst 20472 20474 20396 20495 20500
refl 20423
law 20502
subst 20471 20421 20396 20501 20503
subst 20427 20428 20397 20469 20504
* 12198 1
+ 59 70
= 20506 20507
spec 80 1 2906
spec 79 5 20509
spec 20508 20389 20510
subst 20394 20423 20397 20505 20511
subst 20394 20397 20284 20420 20512
* 13 18536
* 12198 18562
= 20515 20506
= 18562 1
+ 5395 51
+ 20391 51
= 20519 1
+ 5394 5401
+ 5412 328
+ 51 20441
= 20522 20523
+ 5557 8
+ 5557 1
+ 5 20526
= 20525 20527
all 20528
spec 34 5394 2906
spec 20529 51 20530
spec 20524 285 20531
+ 5394 5440
+ 621 51
+ 5412 20534
= 20535 20441
spec 5406 51 5407
refl 20533
law 20538
subst 20536 5440 5401 20537 20539
+ 20391 1
+ 5412 1528
= 20541 20542
+ 5557 5
+ 20544 1
= 20545 20525
all 20546
spec 23 5394 2906
spec 20547 285 20548
spec 20543 51 20549
subst 20520 20533 20521 20540 20550
subst 20520 20521 20389 20532 20551
s 5395
= 1 20519
+ 5395 0
s 20555
+ 20391 0
s 20557
= 20558 208
add0 5395
law 20560
refl 20556
law 20562
subst 20559 20555 5395 20561 20563
addS 5395 0
law 20565
subst 20520 20556 20553 20564 20566
refl 20518
law 20568
subst 20554 20518 20553 20567 20569
= 18562 208
refl 18536
law 20572
subst 20571 5389 5395 5463 20573
subst 20517 20553 20518 20570 20574
subst 20517 20518 20389 20552 20575
refl 20514
law 20577
subst 20516 18536 20389 20576 20578
= 20250 18567
refl 20246
law 20581
subst 20580 8 13 12224 20582
subst 20388 20514 20390 20579 20583
subst 20388 20390 20284 20513 20584
refl 20247
law 20586
subst 20387 20246 20284 20585 20587
subst 20279 20285 20277 20386 20588
subst 20278 20247 20277 20589 20587
+ 20274 20396
+ 11375 142
+ 20287 20592
+ 17 20593
+ 20594 20399
= 20595 1
+ 7162 20273
+ 20270 20597
+ 1 20598
+ 5 20599
+ 1049 20593
+ 20286 20601
+ 5 20602
+ 17 20603
= 20604 1
+ 5 20598
+ 1 20606
+ 17 20602
+ 5 20608
= 20609 8
= 20608 1
+ 5 20597
+ 20270 20612
+ 17 20601
+ 20286 20614
= 20615 20305
+ 17 20312
+ 1049 25
= 20617 20618
+ 5 128
= 20339 20620
all 20621
spec 34 5 2906
spec 20622 7162 20623
spec 20619 20273 20624
refl 20613
law 20626
subst 20616 20612 20275 20625 20627
+ 17 20305
+ 20286 25
= 20629 20630
spec 20622 20270 20623
spec 20631 20597 20632
subst 20611 20613 20276 20628 20633
refl 20607
law 20635
subst 20610 20606 20276 20634 20636
spec 20622 1 20623
spec 32 20598 20638
subst 20605 20607 20277 20637 20639
+ 20273 20396
+ 5 20641
+ 20593 20399
+ 17 20643
= 20644 25
= 20643 1
+ 7162 20272
+ 20270 20647
+ 1 20648
+ 20271 20649
+ 1049 20592
+ 20286 20651
+ 5 20652
+ 20287 20653
= 20654 1
+ 20271 20648
+ 1 20656
+ 20287 20652
+ 5 20658
= 20659 8
= 20658 1
+ 20271 20647
+ 20270 20662
+ 20287 20651
+ 20286 20664
= 20665 20305
+ 20287 20312
+ 20287 1
+ 1049 20668
= 20667 20669
+ 20324 1
+ 5 20671
= 20327 20672
all 20673
spec 34 20271 2906
spec 20674 7162 20675
spec 20670 20272 20676
refl 20663
law 20678
subst 20666 20662 20597 20677 20679
+ 20287 20305
+ 20286 20668
= 20681 20682
spec 20674 20270 20675
spec 20683 20647 20684
subst 20661 20663 20598 20680 20685
refl 20657
law 20687
subst 20660 20656 20598 20686 20688
+ 20287 8
+ 5 20668
= 20690 20691
spec 20674 1 20675
spec 20692 20648 20693
subst 20655 20657 20599 20689 20694
+ 20272 20396
+ 20271 20696
+ 20592 20399
+ 20287 20698
= 20699 20668
= 20698 1
+ 7162 127
+ 20270 20702
+ 1 20703
+ 286 20704
+ 1049 142
+ 20286 20706
+ 5 20707
+ 11375 20708
= 20709 1
+ 286 20703
+ 1 20711
+ 11375 20707
+ 5 20713
= 20714 8
= 20713 1
+ 286 20702
+ 20270 20717
+ 11375 20706
+ 20286 20719
= 20720 20305
+ 11375 20312
+ 1049 20321
= 20722 20723
+ 6612 8
+ 6612 1
+ 5 20726
= 20725 20727
all 20728
spec 34 286 2906
spec 20729 7162 20730
spec 20724 127 20731
refl 20718
law 20733
subst 20721 20717 20647 20732 20734
+ 11375 20305
+ 20286 20321
= 20736 20737
spec 20729 20270 20730
spec 20738 20702 20739
subst 20716 20718 20648 20735 20740
refl 20712
law 20742
subst 20715 20711 20648 20741 20743
+ 11375 8
+ 5 20321
= 20745 20746
spec 20729 1 20730
spec 20747 20703 20748
subst 20710 20712 20649 20744 20749
+ 127 20396
+ 286 20751
+ 142 20399
+ 11375 20753
= 20754 20321
= 20753 1
+ 127 20395
+ 1 20757
+ 142 20398
+ 5 20759
= 20760 8
= 20759 1
+ 127 7162
+ 20270 20763
+ 142 1049
+ 20286 20765
= 20766 20305
spec 11383 7162 11384
refl 20764
law 20769
subst 20767 20763 20702 20768 20770
+ 142 20305
+ 20286 143
= 20772 20773
+ 285 8
+ 5 1403
= 20775 20776
all 20777
spec 34 127 2906
spec 20778 20270 20779
spec 20774 7162 20780
subst 20762 20764 20703 20771 20781
refl 20758
law 20783
subst 20761 20757 20703 20782 20784
spec 20778 1 20779
spec 15001 20395 20786
subst 20756 20758 20704 20785 20787
refl 20752
law 20789
subst 20755 20751 20704 20788 20790
+ 20592 1
+ 11375 143
= 20792 20793
+ 6612 5
+ 20795 1
= 20796 20725
all 20797
spec 23 286 2906
spec 20798 127 20799
spec 20794 20396 20800
subst 20701 20752 20705 20791 20801
subst 20701 20705 20649 20750 20802
refl 20697
law 20804
subst 20700 20696 20649 20803 20805
+ 20593 1
+ 20287 20792
= 20807 20808
spec 20329 20272 20330
spec 20809 20396 20810
subst 20646 20697 20650 20806 20811
subst 20646 20650 20599 20695 20812
refl 20642
law 20814
subst 20645 20641 20599 20813 20815
+ 20594 1
+ 17 20807
= 20817 20818
spec 20341 20273 20342
spec 20819 20396 20820
subst 20596 20642 20600 20816 20821
subst 20596 20600 20277 20640 20822
+ 20274 19109
+ 20594 20262
= 20825 20817
= 20262 1
* 20389 1
* 20392 5
= 20829 1
* 5395 1
+ 55 20831
* 20391 5
+ 251 20833
= 20834 1
+ 1 20831
+ 5 20833
= 20837 8
= 20833 1
+ 14289 1342
* 5412 5
+ 20841 9362
= 20842 1
+ 20270 1342
+ 20286 9362
= 20845 20305
= 1579 5433
spec 66 285 2906
spec 20847 1 20848
refl 20844
law 20850
subst 20846 1342 7162 20849 20851
= 20842 12513
= 20841 1
* 142 7162
* 285 1049
= 20856 1
* 7139 285
* 286 1
* 5 1342
= 20859 20860
spec 85 142 8533
spec 20861 285 20862
* 1006 285
* 1769 621
= 20865 5433
spec 14259 1 14260
refl 20864
law 20868
subst 20866 1006 7139 20867 20869
= 1 20865
spec 16060 1 16061
spec 8591 285 20872
subst 20871 20864 20855 20873 20869
subst 20857 20864 20858 20870 20874
subst 20857 20858 20270 20863 20875
* 285 9362
= 20877 1342
refl 14290
law 20879
subst 20878 1342 7162 20849 20880
* 5412 1
* 285 1579
= 20882 20883
spec 16060 285 16061
spec 20884 1 20885
subst 20854 14290 20855 20881 20886
subst 20854 20855 20270 20876 20887
refl 20840
law 20889
subst 20853 14289 20270 20888 20890
subst 20843 20844 20395 20852 20891
* 20391 1
+ 20882 1579
= 20893 20894
* 20544 1
* 5557 1
+ 20897 59
= 20896 20898
all 20899
spec 80 5394 2906
spec 20900 285 20901
spec 20895 1 20902
subst 20839 20840 20395 20892 20903
refl 20836
law 20905
subst 20838 20831 20395 20904 20906
+ 1 20833
= 20834 20908
refl 20832
law 20910
subst 20909 55 1 16330 20911
subst 20835 20836 20396 20907 20912
* 20392 1
+ 55 20893
= 20914 20915
spec 5427 5395 5428
spec 20916 1 20917
subst 20830 20832 20396 20913 20918
= 20262 64
subst 20920 18536 20389 20576 20265
subst 20827 20828 20396 20919 20921
refl 20824
law 20923
subst 20826 19109 20396 20922 20924
+ 1 20262
= 20268 20926
= 20259 1
= 20259 10715
= 20258 1
= 20258 70
refl 20253
law 20932
subst 20931 18536 20389 20576 20933
subst 20930 20422 20281 20466 20934
refl 20254
law 20936
subst 20929 20253 20281 20935 20937
subst 20928 20308 20274 20345 20938
+ 20254 19109
refl 20940
law 20941
subst 20927 20254 20274 20939 20942
subst 20269 20824 20591 20925 20943
subst 20269 20591 20277 20823 20944
subst 20269 20277 20247 20590 20945
subst 20261 19109 17 20267 20946
subst 20252 20254 621 20257 20947
mp 20248 20249 20948
intro 20949
mp 20245 2906 20950
intro 20951
gen 20952
mp 20239 2906 20953
intro 20954
dne 20955
mp 20236 2906 20956
intro 20957
gen 20958
mp 574 20232 20959
intro 20960
dne 20961
mp 588 20226 20962
intro 20963
intro 20964
intro 20965
gen 20966
gen 20967
gen 20968
gen 20969
gen 20970
mp 598 20219 20971
intro 20972
* 770 1896
+ 127 20974
= 20975 1
* 127 127
* 17 20977
* 1 20978
+ 17 2023
+ 5 20980
+ 20979 20981
+ 8522 20982
+ 8513 20983
+ 64 20984
* 5 1896
+ 20986 127
* 20987 322
+ 20988 17
= 1 20989
= 20989 1
+ 20979 20980
+ 8522 20992
+ 8513 20993
+ 64 20994
+ 20995 5
* 5 2018
* 142 142
* 127 20998
* 5 20999
+ 127 8524
+ 21000 21001
+ 8525 21002
+ 20997 21003
+ 8529 21004
+ 21005 17
= 21006 1
+ 20994 5
+ 64 21008
+ 21004 17
+ 8529 21010
+ 8529 1
= 21011 21012
= 21010 1
+ 20993 5
+ 8513 21015
+ 21003 17
+ 20997 21017
+ 20997 1
= 21018 21019
= 21017 1
+ 20992 5
+ 8522 21022
+ 21002 17
+ 8525 21024
+ 8525 1
= 21025 21026
= 21024 1
+ 20980 5
+ 20979 21029
+ 21001 17
+ 21000 21031
+ 21000 1
= 21032 21033
= 21031 1
+ 5 2023
+ 17 21036
+ 127 25
+ 17 128
= 21038 21039
spec 15002 5 15003
spec 21040 2023 21041
+ 2023 5
+ 17 21043
+ 8524 17
+ 127 21045
= 21046 128
+ 8524 1
+ 1 8524
= 21048 21049
spec 15 2023 2906
spec 21050 5 21051
refl 21044
law 21053
subst 21047 21043 21036 21052 21054
+ 21001 1
+ 127 21048
= 21056 21057
spec 15016 2023 15017
spec 21058 5 21059
subst 21035 21044 21037 21055 21060
subst 21035 21037 20981 21042 21061
refl 21030
law 21063
subst 21034 21029 20981 21062 21064
+ 21002 1
+ 21000 21056
= 21066 21067
* 285 285
* 142 21069
* 17 21070
+ 21071 5
+ 21072 1
+ 21071 8
= 21073 21074
all 21075
spec 23 20979 2906
spec 21076 20980 21077
spec 21068 5 21078
subst 21028 21030 20982 21065 21079
refl 21023
law 21081
subst 21027 21022 20982 21080 21082
+ 21003 1
+ 8525 21066
= 21084 21085
* 17 5394
+ 21087 5
+ 21088 1
+ 21087 8
= 21089 21090
all 21091
spec 23 8522 2906
spec 21092 20992 21093
spec 21086 5 21094
subst 21021 21023 20983 21083 21095
refl 21016
law 21097
subst 21020 21015 20983 21096 21098
+ 21004 1
+ 20997 21084
= 21100 21101
* 17 901
+ 21103 5
+ 21104 1
+ 21103 8
= 21105 21106
all 21107
spec 23 8513 2906
spec 21108 20993 21109
spec 21102 5 21110
subst 21014 21016 20984 21099 21111
refl 21009
law 21113
subst 21013 21008 20984 21112 21114
+ 21005 1
+ 8529 21100
= 21116 21117
+ 21043 1
+ 2023 8
= 21119 21120
all 21121
spec 23 64 2906
spec 21122 20994 21123
spec 21118 5 21124
subst 21007 21009 20985 21115 21125
= 20989 42
= 20988 1
+ 8522 17
+ 64 21129
* 21130 14969
+ 8525 127
+ 8529 21132
* 21133 5399
= 21134 1
+ 64 8513
+ 21136 20993
+ 8529 20997
+ 21138 1
+ 8529 21019
= 21139 21140
spec 21122 8513 21123
spec 21141 20993 21142
* 64 14969
* 21129 14969
+ 21144 21145
* 8529 5399
* 21132 5399
+ 21147 21148
= 21149 1
+ 21136 21145
+ 21138 21148
= 21152 21139
= 21148 1
+ 8522 20979
+ 21155 20980
+ 8525 21000
+ 21157 1
+ 8525 21033
= 21158 21159
spec 21092 20979 21093
spec 21160 20980 21161
* 8522 14969
* 17 14969
+ 21163 21164
* 8525 5399
* 127 5399
+ 21166 21167
= 21168 1
+ 21155 21164
+ 21157 21167
= 21171 21158
= 21167 1
+ 9062 2023
* 127 51
+ 21175 8524
= 21176 21049
refl 21174
law 21178
subst 21177 9062 17 9063 21179
* 127 328
+ 21175 370
= 21181 21182
* 142 8
+ 1801 1006
= 21184 21185
all 21186
spec 74 17 2906
spec 21187 51 21188
spec 21183 127 21189
subst 21173 21174 20980 21180 21190
refl 21170
law 21192
subst 21172 21164 20980 21191 21193
+ 1 21167
= 21168 21195
= 21166 1
* 8522 51
* 8522 127
+ 21198 21199
* 8525 51
* 8525 142
+ 21201 21202
= 21203 1
+ 8522 21199
+ 8525 21202
= 21206 21026
= 21202 1
* 2023 127
* 1 21209
* 8524 142
* 5 21211
= 21212 59
spec 9531 127 9532
refl 21210
law 21215
subst 21213 21209 20978 21214 21216
* 8525 1
* 5 9529
= 21218 21219
spec 85 2023 8533
spec 21220 127 21221
subst 21208 21210 20979 21217 21222
refl 21205
law 21224
subst 21207 21199 20979 21223 21225
+ 1 21202
= 21203 21227
spec 53 8522 2906
refl 21200
law 21230
subst 21228 21198 8522 21229 21231
subst 21204 21205 21155 21226 21232
* 8525 328
+ 21201 21218
= 21234 21235
* 21087 8
* 21087 5
* 21087 1
+ 21238 21239
= 21237 21240
all 21241
spec 74 8522 2906
spec 21242 51 21243
spec 21236 127 21244
subst 21197 21200 21155 21233 21245
refl 21165
law 21247
subst 21196 21163 21155 21246 21248
subst 21169 21170 21156 21194 21249
* 21132 1
+ 21218 370
= 21251 21252
* 21088 1
+ 21239 59
= 21254 21255
all 21256
spec 80 8522 2906
spec 21257 17 21258
spec 21253 14969 21259
subst 21154 21165 21156 21250 21260
subst 21154 21156 20993 21162 21261
refl 21151
law 21263
subst 21153 21145 20993 21262 21264
+ 1 21148
= 21149 21266
= 21147 1
* 64 51
* 64 127
+ 21269 21270
* 8529 51
* 8529 142
+ 21272 21273
= 21274 1
+ 64 21270
+ 8529 21273
= 21277 21012
spec 8532 127 8534
refl 21276
law 21280
subst 21278 21270 8513 21279 21281
+ 1 21273
= 21274 21283
spec 53 64 2906
refl 21271
law 21286
subst 21284 21269 64 21285 21287
subst 21275 21276 21136 21282 21288
* 8529 328
+ 21272 8530
= 21290 21291
* 2023 8
* 2023 5
+ 21294 9497
= 21293 21295
all 21296
spec 74 64 2906
spec 21297 51 21298
spec 21292 127 21299
subst 21268 21271 21136 21289 21300
refl 21146
law 21302
subst 21267 21144 21136 21301 21303
subst 21150 21151 21137 21265 21304
* 21133 1
+ 8530 21251
= 21306 21307
* 21043 1
+ 9497 59
= 21309 21310
all 21311
spec 80 64 2906
spec 21312 21129 21313
spec 21308 14969 21314
subst 21135 21146 21137 21305 21315
subst 21135 21137 20995 21143 21316
* 21130 412
* 21133 322
= 21319 21306
= 322 1
spec 11383 51 11384
= 1 5436
= 5436 1
= 5444 208
refl 6164
law 21326
subst 21325 6163 127 10083 21327
addS 127 0
law 21329
subst 21324 6164 412 21328 21330
refl 6158
law 21332
subst 21323 6158 412 21331 21333
subst 21321 6158 14969 21322 21334
refl 21318
law 21336
subst 21320 412 14969 21335 21337
* 1 322
= 20988 21339
= 20987 1
+ 64 8522
+ 21342 17
+ 8529 8525
+ 21344 1
+ 8529 21026
= 21345 21346
spec 21122 8522 21123
spec 21347 17 21348
= 20987 6154
= 20986 1
* 1 21036
* 5 25
+ 8529 59
= 21353 21354
spec 73 5 20484
spec 21355 2023 21356
= 20986 59
= 1896 1
= 1896 42
refl 554
law 21361
subst 21360 462 2023 8567 21362
subst 21359 21043 21036 21052 21363
refl 557
law 21365
subst 21358 554 21036 21364 21366
subst 21351 21352 21342 21357 21367
refl 558
law 21369
subst 21350 557 21342 21368 21370
subst 21341 21343 21130 21349 21371
refl 559
law 21373
subst 21340 558 21130 21372 21374
subst 21128 21318 21131 21338 21375
subst 21128 21131 20995 21317 21376
refl 560
law 21378
subst 21127 559 20995 21377 21379
subst 20991 20996 20985 21126 21380
subst 20990 560 20985 21381 21379
+ 20979 21036
+ 8522 21383
+ 8513 21384
+ 64 21385
+ 17 21386
+ 17 8524
+ 21000 21388
+ 8525 21389
+ 20997 21390
+ 8529 21391
+ 127 21392
= 21393 1
+ 17 21385
+ 64 21395
+ 127 21391
+ 8529 21397
= 21398 21012
= 21397 1
+ 17 21384
+ 8513 21401
+ 127 21390
+ 20997 21403
= 21404 21019
= 21403 1
+ 17 21383
+ 8522 21407
+ 127 21389
+ 8525 21409
= 21410 21026
= 21409 1
+ 20979 21037
+ 127 21388
+ 21000 21414
= 21415 21033
refl 21413
law 21417
subst 21416 21037 20981 21042 21418
+ 127 21033
+ 21000 128
= 21420 21421
spec 15002 20979 15003
spec 21422 21036 21423
subst 21412 21413 20982 21419 21424
refl 21408
law 21426
subst 21411 21407 20982 21425 21427
+ 127 21026
+ 8525 128
= 21429 21430
spec 15002 8522 15003
spec 21431 21383 21432
subst 21406 21408 20983 21428 21433
refl 21402
law 21435
subst 21405 21401 20983 21434 21436
+ 127 21019
+ 20997 128
= 21438 21439
spec 15002 8513 15003
spec 21440 21384 21441
subst 21400 21402 20984 21437 21442
refl 21396
law 21444
subst 21399 21395 20984 21443 21445
+ 127 21012
+ 8529 128
= 21447 21448
spec 15002 64 15003
spec 21449 21385 21450
subst 21394 21396 20985 21446 21451
= 20975 128
= 20974 1
+ 1 1150
+ 51 21455
* 21456 21036
+ 5 8572
+ 51 21458
* 21459 21388
= 21460 1
+ 8513 21155
+ 64 21462
+ 21036 21463
+ 20997 21157
+ 8529 21465
+ 21388 21466
= 21467 1
+ 20979 2023
+ 8522 21469
+ 8513 21470
+ 64 21471
+ 5 21472
+ 21000 8524
+ 8525 21474
+ 20997 21475
+ 8529 21476
+ 17 21477
= 21478 1
+ 5 21471
+ 64 21480
+ 17 21476
+ 8529 21482
= 21483 21012
= 21482 1
+ 5 21470
+ 8513 21486
+ 17 21475
+ 20997 21488
= 21489 21019
= 21488 1
+ 5 21469
+ 8522 21492
+ 17 21474
+ 8525 21494
= 21495 21026
+ 17 21033
+ 21000 25
= 21497 21498
spec 20622 20979 20623
spec 21499 2023 21500
refl 21493
law 21502
subst 21496 21492 21383 21501 21503
+ 17 21026
+ 8525 25
= 21505 21506
spec 20622 8522 20623
spec 21507 21469 21508
subst 21491 21493 21384 21504 21509
refl 21487
law 21511
subst 21490 21486 21384 21510 21512
+ 17 21019
+ 20997 25
= 21514 21515
spec 20622 8513 20623
spec 21516 21470 21517
subst 21485 21487 21385 21513 21518
refl 21481
law 21520
subst 21484 21480 21385 21519 21521
+ 17 21012
+ 8529 25
= 21523 21524
spec 20622 64 20623
spec 21525 21471 21526
subst 21479 21481 21386 21522 21527
+ 2023 21463
+ 5 21529
+ 8524 21466
+ 17 21531
= 21532 25
= 21531 1
+ 2023 21462
+ 64 21535
+ 8524 21465
+ 8529 21537
= 21538 21012
= 21537 1
+ 2023 21155
+ 8513 21541
+ 8524 21157
+ 20997 21543
= 21544 21019
= 21543 1
+ 2023 20979
+ 8522 21547
+ 8524 21000
+ 8525 21549
= 21550 21026
spec 21050 20979 21051
refl 21548
law 21553
subst 21551 21547 21469 21552 21554
+ 8524 21026
+ 8525 21048
= 21556 21557
+ 5394 8
+ 5394 1
+ 5 21560
= 21559 21561
all 21562
spec 34 2023 2906
spec 21563 8522 21564
spec 21558 20979 21565
subst 21546 21548 21470 21555 21566
refl 21542
law 21568
subst 21545 21541 21470 21567 21569
+ 8524 21019
+ 20997 21048
= 21571 21572
spec 21563 8513 21564
spec 21573 21155 21574
subst 21540 21542 21471 21570 21575
refl 21536
law 21577
subst 21539 21535 21471 21576 21578
+ 8524 21012
+ 8529 21048
= 21580 21581
spec 21563 64 21564
spec 21582 21462 21583
subst 21534 21536 21472 21579 21584
refl 21530
law 21586
subst 21533 21529 21472 21585 21587
+ 21388 1
+ 17 21048
= 21589 21590
spec 20341 2023 20342
spec 21591 21463 21592
subst 21468 21530 21473 21588 21593
subst 21468 21473 21386 21528 21594
* 51 21036
* 21455 21036
+ 21596 21597
* 51 21388
* 21458 21388
+ 21599 21600
= 21601 1
+ 21036 21597
+ 21388 21600
= 21604 21589
= 21600 1
+ 8513 20979
+ 21342 21607
+ 20997 21000
+ 21344 21609
= 21610 1
+ 8522 21607
+ 64 21612
+ 8525 21609
+ 8529 21614
= 21615 21012
+ 8525 21019
+ 20997 21026
= 21617 21618
+ 21087 1
+ 5 21620
= 21090 21621
all 21622
spec 34 8522 2906
spec 21623 8513 21624
spec 21619 20979 21625
refl 21613
law 21627
subst 21616 21612 21462 21626 21628
spec 21347 21607 21348
subst 21611 21613 21463 21629 21630
* 1150 21036
+ 21352 21632
* 5 21388
* 8572 21388
+ 21634 21635
= 21636 1
+ 21342 21632
+ 21344 21635
= 21639 21345
= 21635 1
* 1150 5
* 1150 2023
+ 21642 21643
* 8572 17
* 8572 8524
+ 21645 21646
= 21647 1
+ 8513 21643
+ 20997 21646
= 21650 21019
= 21646 1
* 127 2023
* 1 21653
* 142 8524
* 5 21655
= 21656 59
= 21655 1
* 462 127
* 1895 142
= 21660 7139
refl 21659
law 21662
subst 21661 462 2023 8567 21663
= 1 21660
* 142 370
= 9478 21666
spec 8592 17 8593
spec 21667 127 21668
subst 21665 21659 21653 21669 21663
subst 21658 21659 21209 21664 21670
subst 21658 21209 20978 21214 21671
refl 21654
law 21673
subst 21657 21653 20978 21672 21674
spec 8575 2023 8576
subst 21652 21654 20979 21675 21676
refl 21649
law 21678
subst 21651 21643 20979 21677 21679
+ 1 21646
= 21647 21681
= 21645 1
* 5 161
= 21684 59
refl 7519
law 21686
subst 21685 163 2487 14271 21687
spec 8575 5 8576
subst 21683 7519 8513 21688 21689
refl 21644
law 21691
subst 21682 21642 8513 21690 21692
subst 21648 21649 21607 21680 21693
* 8572 25
+ 21645 8573
= 21695 21696
* 2013 8
* 2013 5
* 2013 1
+ 21699 21700
= 21698 21701
all 21702
spec 74 1150 2906
spec 21703 5 21704
spec 21697 2023 21705
subst 21641 21644 21607 21694 21706
refl 21638
law 21708
subst 21640 21632 21607 21707 21709
+ 1 21635
= 21636 21711
refl 21633
law 21713
subst 21712 21352 21342 21357 21714
subst 21637 21638 21608 21710 21715
* 21458 1
+ 59 8573
= 21717 21718
spec 79 1150 20509
spec 21719 21036 21720
subst 21606 21633 21608 21716 21721
subst 21606 21608 21463 21631 21722
refl 21603
law 21724
subst 21605 21597 21463 21723 21725
+ 1 21600
= 21601 21727
= 21599 1
* 51 2023
+ 251 21730
* 51 8524
+ 7072 21732
= 21733 1
+ 5 21730
+ 17 21732
= 21736 25
spec 56 2023 2906
refl 21735
law 21739
subst 21737 21730 2023 21738 21740
+ 1 21732
= 21733 21742
spec 56 5 2906
refl 21731
law 21745
subst 21743 251 5 21744 21746
subst 21734 21735 21036 21741 21747
* 51 25
+ 7072 55
= 21749 21750
* 51 8
+ 251 55
= 21752 21753
all 21754
spec 74 51 2906
spec 21755 5 21756
spec 21751 2023 21757
subst 21729 21731 21036 21748 21758
refl 21598
law 21760
subst 21728 21596 21036 21759 21761
subst 21602 21603 21464 21726 21762
* 21459 1
+ 55 21717
= 21764 21765
spec 5427 21455 5428
spec 21766 21036 21767
subst 21461 21598 21464 21763 21768
subst 21461 21464 21386 21595 21769
* 21456 554
* 21459 1896
= 21772 21764
refl 21771
law 21774
subst 21773 554 21036 21364 21775
* 1 1896
= 20974 21777
= 770 1
+ 21455 51
+ 21458 51
= 21781 1
+ 51 1150
+ 1 21783
+ 5 328
+ 51 8
= 21785 21786
spec 34 1 2906
spec 33 51 21788
spec 21787 1150 21789
+ 1150 51
+ 1 21791
+ 8572 51
+ 5 21793
= 21794 8
+ 8572 1
+ 1 8572
= 21796 21797
spec 15 1150 2906
spec 21798 51 21799
refl 21792
law 21801
subst 21795 21791 21783 21800 21802
+ 21458 1
+ 5 21796
= 21804 21805
spec 22 1150 20383
spec 21806 51 21807
subst 21782 21792 21784 21803 21808
subst 21782 21784 21456 21790 21809
s 21455
= 1 21781
+ 21455 0
s 21813
+ 21458 0
s 21815
= 21816 208
add0 21455
law 21818
refl 21814
law 21820
subst 21817 21813 21455 21819 21821
addS 21455 0
law 21823
subst 21782 21814 21811 21822 21824
refl 21780
law 21826
subst 21812 21780 21811 21825 21827
= 770 208
= 672 1
* 14969 1
* 5399 5
= 21832 1
+ 55 370
+ 251 1801
= 21835 1
+ 1 370
+ 5 1801
= 21838 8
refl 21837
law 21840
subst 21839 370 1150 8581 21841
+ 1 1801
= 21835 21843
refl 21834
law 21845
subst 21844 55 1 16330 21846
subst 21836 21837 21455 21842 21847
* 5399 1
+ 55 1006
= 21849 21850
spec 5427 127 5428
spec 21851 1 21852
subst 21833 21834 21455 21848 21853
= 672 64
refl 417
law 21856
subst 21855 412 14969 21335 21857
subst 21830 21831 21455 21854 21858
refl 553
law 21860
subst 21829 417 21455 21859 21861
subst 21779 21811 21780 21828 21862
subst 21779 21780 21456 21810 21863
refl 555
law 21865
subst 21778 553 21456 21864 21866
subst 21454 21771 21457 21776 21867
subst 21454 21457 21386 21770 21868
refl 556
law 21870
subst 21453 555 21386 21869 21871
subst 20976 21387 20985 21452 21872
subst 20976 20985 560 21382 21873
gen 21874
gen 21875
gen 21876
gen 21877
mp 565 20973 21878
intro 21879
imp 532 19823
all 21881
imp 21882 89
all 21883
imp 21884 89
imp 219 21885
all 21886
spec 21886 1 2906
mp 107 21888 16495
intro 21889
imp 416 19823
all 21891
imp 21892 89
all 21893
imp 21894 89
imp 349 21895
imp 21886 21896
all 21897
imp 16253 543
all 21899
imp 21900 89
all 21901
imp 21902 89
imp 112 21903
ind 21886
s 10608
* 21906 1
* 271 0
s 21908
= 21907 21909
imp 21910 89
all 21911
imp 21912 89
imp 16253 21913
all 21914
spec 21901 0 2906
mp 21915 21916 16268
intro 21917
intro 21918
mp 21904 21905 21919
spec 19068 5 19069
mp 117 21921 19071
mp 349 21922 2906
mp 219 2906 21923
* 18562 17
s 21925
= 19833 21926
imp 21927 89
all 21928
imp 21929 89
imp 9679 21930
all 21931
imp 21932 89
all 21933
imp 21934 89
* 493 5
= 21936 20018
imp 21937 89
all 21938
imp 21939 89
imp 21940 89
all 21941
* 623 5
= 21943 20029
imp 21944 89
all 21945
imp 21946 89
imp 21947 89
all 21948
imp 21949 89
imp 1863 21950
imp 19965 21951
imp 18561 21952
imp 4179 21953
imp 10598 4681
imp 361 21955
all 21956
* 789 5
s 20054
= 21958 21959
imp 21960 89
all 21961
imp 21962 89
imp 21963 89
all 21964
imp 21965 89
imp 349 21966
imp 9666 21967
imp 21957 21968
imp 9773 21969
all 21970
imp 477 2112
imp 361 21972
all 21973
* 822 5
* 17875 1
s 21976
= 21975 21977
imp 21978 89
all 21979
imp 21980 89
imp 21981 89
all 21982
imp 21983 89
imp 349 21984
imp 488 21985
imp 21974 21986
imp 5851 21987
all 21988
all 21989
spec 509 127 2906
spec 21990 17 21991
spec 21971 17 21992
spec 21954 5 21993
mp 473 21994 2906
mp 484 21995 2906
spec 107 17 2906
mp 9564 21996 21997
mp 844 21998 2906
* 20159 17
s 22000
= 20187 22001
imp 22002 89
all 22003
imp 22004 89
imp 12768 22005
all 22006
imp 22007 89
all 22008
imp 22009 89
= 7 893
imp 22011 89
all 22012
imp 22013 89
* 18819 1
* 18850 17
s 22016
= 22015 22017
imp 22018 89
all 22019
imp 22020 89
imp 22014 22021
all 22022
imp 22023 89
all 22024
imp 22025 89
* 142 22001
+ 22027 17
* 20159 22028
s 22029
= 20187 22030
imp 22031 89
all 22032
imp 22033 89
imp 12768 22034
all 22035
* 17 20018
+ 22037 1
spec 22024 22038 2906
* 822 1
= 22040 5
imp 22041 89
all 22042
imp 22043 89
s 20262
* 19882 22045
* 127 22045
+ 22047 5
* 18562 22048
s 22049
= 1 22030
* 20159 1
s 22052
* 142 22053
+ 22054 1
* 20159 22055
s 22056
* 20161 22053
= 22057 22058
* 18850 1
s 22060
* 5 22061
+ 22062 1
* 18850 22063
s 22064
* 18850 5
s 22066
* 22067 22061
= 22065 22068
all 22069
spec 520 18562 2906
spec 22070 127 22071
spec 22059 5 22072
refl 22050
law 22074
subst 22051 22050 22046 22073 22075
imp 4307 89
* 20161 22001
= 20187 22078
imp 22079 89
all 22080
imp 22081 89
* 18850 285
s 22083
= 22040 22084
imp 22085 89
all 22086
imp 22087 89
* 22084 5
= 22040 22089
imp 22090 89
all 22091
imp 22092 89
imp 22088 22093
= 20111 17
imp 22095 89
all 22096
imp 22097 89
= 20111 69
imp 22099 89
all 22100
imp 22101 89
imp 22098 22102
all 22103
* 208 621
s 22105
spec 381 22106 2906
spec 22104 19882 22107
spec 22094 22045 22108
= 22015 22084
imp 22110 89
all 22111
imp 22112 89
imp 10133 22113
spec 22114 1 2906
spec 225 1 2906
spec 224 142 22116
spec 246 142 9680
mp 12768 22118 2906
mp 12996 22117 22119
mp 22077 22120 2906
mp 1904 22115 22121
mp 20191 22109 22122
mp 22082 2906 22123
intro 22124
* 18850 127
s 22126
* 22084 22127
= 22015 22128
imp 22129 89
all 22130
imp 22131 89
subst 2663 1 142 2906 4567
* 893 794
s 22134
* 22135 1
= 22136 5
imp 22137 89
all 22138
imp 22139 89
* 22045 19882
= 1 22078
* 20161 1
* 1 20161
= 22143 22144
spec 66 19882 2906
spec 22145 22045 22146
refl 22046
law 22148
subst 22142 22046 22141 22147 22149
* 17845 1
= 22151 22001
imp 22152 89
all 22153
imp 22154 89
= 22136 22127
imp 22156 89
all 22157
imp 22158 89
* 22127 5
= 22136 22160
imp 22161 89
all 22162
imp 22163 89
imp 22159 22164
* 1355 827
s 22166
* 22167 1
= 22168 17
imp 22169 89
all 22170
imp 22171 89
= 22168 69
imp 22173 89
all 22174
imp 22175 89
imp 22172 22176
all 22177
spec 381 17816 2906
spec 22178 22045 22179
spec 22165 19882 22180
* 17816 17
= 22182 22045
spec 22153 17 2906
mp 22183 22184 2906
intro 22185
mp 22155 22181 22186
subst 22140 22141 22046 22150 22187
subst 22132 142 1 22133 22188
mp 22082 2906 22189
intro 22190
mp 22077 22125 22191
intro 22192
dne 22193
subst 22044 22046 22050 22076 22194
intro 22195
gen 22196
mp 22036 22039 22197
intro 22198
mp 22026 2906 22199
intro 22200
gen 22201
mp 21939 2906 22202
intro 22203
dne 22204
mp 22010 2906 22205
intro 22206
gen 22207
mp 21942 21999 22208
intro 22209
dne 22210
mp 21935 2906 22211
intro 22212
gen 22213
mp 21884 21924 22214
intro 22215
dne 22216
intro 22217
intro 22218
gen 22219
mp 21898 21920 22220
mp 21887 21890 22221
intro 22222
intro 22223
gen 22224
gen 22225
mp 552 21880 22226
intro 22227
s 163
* 17 22229
+ 22230 5
* 127 22231
s 22232
= 22233 1
* 17 17
* 5 22235
* 1 22236
+ 1438 8529
+ 22237 22238
+ 51 22239
s 462
* 22241 22229
= 1 22242
= 22242 1
+ 51 8529
+ 51 1438
* 22245 22246
+ 51 2023
+ 51 2487
* 22248 22249
= 22250 1
+ 22237 8529
+ 22246 22252
* 5 20978
+ 22254 2023
+ 22249 22255
= 22256 1
+ 1438 22252
+ 51 22258
+ 2487 22255
+ 51 22260
= 22261 328
+ 22254 1
+ 2487 22263
+ 2487 1
+ 22254 22265
= 22264 22266
+ 2018 8
+ 2018 1
+ 5 22269
= 22268 22270
all 22271
spec 34 1438 2906
spec 22272 22237 22273
spec 22267 8529 22274
refl 22259
law 22276
subst 22262 22258 22239 22275 22277
+ 22249 1
+ 51 22265
= 22279 22280
+ 5423 1
= 22282 21786
all 22283
spec 23 51 2906
spec 22284 1438 22285
spec 22281 22252 22286
subst 22257 22259 22240 22278 22287
* 51 22246
* 8529 22246
+ 22289 22290
* 51 22249
* 2023 22249
+ 22292 22293
= 22294 1
+ 22246 22290
+ 22249 22293
= 22297 22279
= 22293 1
+ 8529 22237
+ 2023 1
+ 1 2023
= 22301 22302
spec 15 8529 2906
spec 22303 22237 22304
* 8529 1438
+ 21272 22306
* 2023 51
* 2023 2487
+ 22308 22309
= 22310 1
+ 8529 22306
+ 2023 22309
= 22313 22301
= 22309 1
* 1 22235
* 5 22316
* 5 20977
* 17 22318
= 22319 1
* 64 22235
spec 8532 22235 8534
* 59 22235
* 69 20977
* 1 20977
= 22324 22325
refl 22323
law 22327
subst 22326 59 64 8542 22328
= 1 22324
spec 84 22235 8552
subst 22330 22323 22317 22331 22328
subst 22320 22323 22321 22329 22332
subst 22320 22321 22237 22322 22333
* 17 1438
* 5 22335
* 127 2487
* 17 22337
= 22338 70
= 22337 1
* 1438 17
spec 9506 17 9507
* 70 17
* 163 127
= 22344 1150
refl 22343
law 22346
subst 22345 70 1438 9148 22347
= 1 22344
spec 8549 17 9518
subst 22349 22343 22335 22350 22347
subst 22340 22343 22341 22348 22351
subst 22340 22341 22316 22342 22352
refl 22336
law 22354
subst 22339 22335 22316 22353 22355
spec 11514 1438 11515
subst 22315 22336 22317 22356 22357
subst 22315 22317 22237 22334 22358
refl 22312
law 22360
subst 22314 22306 22237 22359 22361
+ 1 22309
= 22310 22363
spec 53 8529 2906
refl 22307
law 22366
subst 22364 21272 8529 22365 22367
subst 22311 22312 22300 22362 22368
* 2023 328
+ 22308 9497
= 22370 22371
* 8524 8
+ 9498 9529
= 22373 22374
all 22375
spec 74 8529 2906
spec 22376 51 22377
spec 22372 1438 22378
subst 22299 22307 22300 22369 22379
subst 22299 22300 22252 22305 22380
refl 22296
law 22382
subst 22298 22290 22252 22381 22383
+ 1 22293
= 22294 22385
= 22292 1
* 51 51
* 51 1438
+ 22388 22389
* 51 2487
+ 22388 22391
= 22392 1
+ 51 22389
+ 51 22391
= 22395 328
spec 56 1438 2906
refl 22394
law 22398
subst 22396 22389 1438 22397 22399
+ 1 22391
= 22392 22401
spec 56 51 2906
refl 22390
law 22404
subst 22402 22388 51 22403 22405
subst 22393 22394 22246 22400 22406
* 51 328
+ 22388 55
= 22408 22409
spec 21755 51 21756
spec 22410 1438 22411
subst 22387 22390 22246 22407 22412
refl 22291
law 22414
subst 22386 22289 22246 22413 22415
subst 22295 22296 22253 22384 22416
* 22248 1
+ 55 9497
= 22418 22419
spec 5427 8529 5428
spec 22420 22246 22421
subst 22251 22291 22253 22417 22422
subst 22251 22253 22240 22288 22423
* 22245 511
* 22248 22229
= 22426 22418
= 22229 1
+ 1438 51
+ 1 2487
= 22265 22430
spec 15 1438 2906
spec 22431 51 22432
s 1438
+ 2487 51
= 1 22435
= 22435 1
+ 1438 0
s 22438
+ 2487 0
s 22440
= 22441 208
add0 1438
law 22443
refl 22439
law 22445
subst 22442 22438 1438 22444 22446
addS 1438 0
law 22448
subst 22437 22439 22434 22447 22449
refl 22429
law 22451
subst 22436 22429 22434 22450 22452
= 22229 208
refl 511
law 22455
subst 22454 70 1438 9148 22456
subst 22428 22434 22429 22453 22457
subst 22428 22429 22246 22433 22458
refl 22425
law 22460
subst 22427 511 22246 22459 22461
* 1 22229
= 22242 22463
= 22241 1
+ 8529 51
spec 22303 51 22304
s 8529
+ 2023 51
= 1 22469
= 22469 1
+ 8529 0
s 22472
+ 2023 0
s 22474
= 22475 208
add0 8529
law 22477
refl 22473
law 22479
subst 22476 22472 8529 22478 22480
addS 8529 0
law 22482
subst 22471 22473 22468 22481 22483
refl 22466
law 22485
subst 22470 22466 22468 22484 22486
= 22241 208
refl 516
law 22489
subst 22488 69 8529 9030 22490
subst 22465 22468 22466 22487 22491
subst 22465 22466 22245 22467 22492
refl 517
law 22494
subst 22464 516 22245 22493 22495
subst 22244 22425 22247 22462 22496
subst 22244 22247 22240 22424 22497
subst 22243 517 22240 22498 22495
+ 22239 51
+ 2487 2023
+ 22254 22501
+ 22502 51
= 22503 1
+ 51 22238
+ 22237 22505
+ 22254 328
+ 51 22263
= 22507 22508
* 17 20999
+ 22510 8
+ 22510 1
+ 5 22512
= 22511 22513
all 22514
spec 34 22237 2906
spec 22515 51 22516
spec 22509 22238 22517
+ 22238 51
+ 22237 22519
+ 22501 51
+ 22254 22521
= 22522 22263
= 22521 1
+ 1438 22245
+ 2487 328
= 22526 22280
spec 22272 51 22273
spec 22527 8529 22528
+ 1438 22466
+ 2487 22469
= 22531 22265
refl 22530
law 22533
subst 22532 22466 22245 22467 22534
+ 22501 1
+ 2487 22301
= 22536 22537
+ 2018 5
+ 22539 1
= 22540 22268
all 22541
spec 23 1438 2906
spec 22542 8529 22543
spec 22538 51 22544
subst 22524 22530 22525 22535 22545
subst 22524 22525 22505 22529 22546
refl 22520
law 22548
subst 22523 22519 22505 22547 22549
+ 22502 1
+ 22254 22536
= 22551 22552
+ 22510 5
+ 22554 1
= 22555 22511
all 22556
spec 23 22237 2906
spec 22557 22238 22558
spec 22553 51 22559
subst 22504 22520 22506 22550 22560
subst 22504 22506 22240 22518 22561
s 22239
= 1 22503
+ 22239 0
s 22565
+ 22502 0
s 22567
= 22568 208
add0 22239
law 22570
refl 22566
law 22572
subst 22569 22565 22239 22571 22573
addS 22239 0
law 22575
subst 22504 22566 22563 22574 22576
refl 22500
law 22578
subst 22564 22500 22563 22577 22579
= 22233 208
= 22232 1
* 1 8529
+ 22583 5
+ 1 22584
* 17 22585
+ 8519 17
+ 5 22587
* 127 22588
= 22589 1
* 17 22584
+ 70 22591
* 127 22587
+ 163 22593
= 22594 1
+ 1438 22591
+ 2487 22593
= 22597 22265
= 22593 1
* 17 22583
+ 22600 69
* 127 8519
+ 22602 462
= 22603 1
+ 22237 69
+ 22254 462
= 22606 22263
refl 22605
law 22608
subst 22607 69 8529 9030 22609
+ 1 462
= 22603 22611
= 22602 1
* 17 8529
* 1 22614
* 5 21653
= 22616 59
= 21653 1
* 8529 17
spec 11514 17 11515
* 69 17
= 21659 1150
refl 22621
law 22623
subst 22622 69 8529 9030 22624
= 1 21659
spec 11524 17 11525
subst 22626 22621 22614 22627 22624
subst 22618 22621 22619 22625 22628
subst 22618 22619 22236 22620 22629
refl 22615
law 22631
subst 22617 22614 22236 22630 22632
* 1438 8529
spec 9506 8529 9507
* 70 8529
* 163 2023
= 22637 8522
refl 22636
law 22639
subst 22638 70 1438 9148 22640
= 1 22637
spec 8549 8529 9518
subst 22642 22636 22600 22643 22640
subst 22613 22636 22634 22641 22644
subst 22613 22634 22615 22635 22645
subst 22613 22615 22237 22633 22646
refl 22601
law 22648
subst 22612 22600 22237 22647 22649
subst 22604 22605 22252 22610 22650
+ 8519 1
* 127 22652
+ 22602 370
= 22653 22654
spec 21187 22583 21188
spec 22655 5 22656
subst 22599 22601 22252 22651 22657
refl 22596
law 22659
subst 22598 22591 22252 22658 22660
+ 1 22593
= 22594 22662
refl 22592
law 22664
subst 22663 70 1438 9148 22665
subst 22595 22596 22258 22661 22666
spec 21187 1 21188
spec 20447 22584 22668
subst 22590 22592 22258 22667 22669
subst 22590 22258 22239 22275 22670
= 22232 370
= 22231 1
+ 22584 1
+ 22587 5
= 22675 1
+ 22583 13
+ 8519 8
+ 5 22652
= 22678 22679
* 17 8524
+ 22681 8
+ 22681 1
+ 5 22683
= 22682 22684
all 22685
spec 34 22583 2906
spec 22686 1 22687
spec 22680 5 22688
+ 22583 8
+ 8519 18
= 22691 22652
refl 22690
law 22693
subst 22692 8 13 12224 22694
+ 22587 1
+ 8519 25
= 22696 22697
+ 22681 5
+ 22699 1
= 22700 22682
all 22701
spec 23 22583 2906
spec 22702 5 22703
spec 22698 1 22704
subst 22676 22690 22677 22695 22705
subst 22676 22677 22585 22689 22706
= 22231 13
= 22230 1
* 5 22246
* 17 22249
= 22711 1
+ 5 22583
spec 10204 22583 10205
* 5 1438
+ 20432 22715
* 17 2487
+ 9062 22717
= 22718 1
+ 5 22715
+ 17 22717
= 22721 25
= 22717 1
* 64 17
spec 8532 17 8534
* 59 17
* 69 127
= 22727 1150
refl 22726
law 22729
subst 22728 59 64 8542 22730
= 1 22727
spec 84 17 8552
subst 22732 22726 22715 22733 22730
subst 22723 22726 22724 22731 22734
subst 22723 22724 22583 22725 22735
refl 22720
law 22737
subst 22722 22715 22583 22736 22738
+ 1 22717
= 22718 22740
refl 22716
law 22742
subst 22741 20432 5 14736 22743
subst 22719 22720 22713 22739 22744
spec 20463 1438 20464
subst 22712 22716 22713 22745 22746
subst 22712 22713 22584 22714 22747
= 22230 70
refl 512
law 22750
subst 22749 511 22246 22459 22751
subst 22709 22710 22584 22748 22752
refl 513
law 22754
subst 22708 512 22584 22753 22755
subst 22673 22674 22585 22707 22756
refl 514
law 22758
subst 22672 513 22585 22757 22759
subst 22582 22586 22239 22671 22760
refl 515
law 22762
subst 22581 514 22239 22761 22763
subst 22234 22563 22500 22580 22764
subst 22234 22500 22240 22562 22765
subst 22234 22240 517 22499 22766
gen 22767
gen 22768
gen 22769
mp 521 22228 22770
intro 22771
* 17201 5
* 17816 1
s 22774
= 22773 22775
imp 22776 89
all 22777
imp 22778 89
imp 22779 89
all 22780
imp 22781 89
= 58 285
imp 22783 89
all 22784
spec 18560 208 2906
spec 356 1 2906
mp 356 22786 22787
= 128 142
imp 22789 89
all 22790
imp 22791 89
spec 9687 127 9700
+ 208 5
= 22794 17
spec 530 5 2906
+ 6 17
= 22797 1
+ 51 13
+ 183 5
= 1 22800
= 22800 1
+ 6146 5
= 22803 1
+ 51 18
= 22805 328
refl 21786
law 22807
subst 22806 8 13 12224 22808
+ 6146 1
+ 51 25
= 22810 22811
spec 22284 5 22285
spec 22812 1 22813
subst 22804 21786 22799 22809 22814
= 22800 13
= 183 1
spec 10204 51 10205
= 1 6153
= 6153 1
= 6162 208
refl 16394
law 22822
subst 22821 11299 5 11301 22823
addS 5 0
law 22825
subst 22820 16394 6 22824 22826
refl 16389
law 22828
subst 22819 16389 6 22827 22829
subst 22817 16389 5423 22818 22830
refl 7
law 22832
subst 22816 6 5423 22831 22833
subst 22802 22282 22799 22815 22834
subst 22801 7 22799 22835 22833
+ 328 5
spec 22284 1 22285
spec 22283 5 22838
= 22797 42
refl 22794
law 22841
subst 22840 208 328 16414 22842
subst 22798 22837 22799 22839 22843
subst 22798 22799 7 22836 22844
subst 22798 7 17 2906 22845
mp 22795 22796 22846
intro 22847
mp 532 22793 22848
mp 22792 22849 2906
mp 1863 22788 22850
* 18701 5
s 22151
= 22852 22853
imp 22854 89
all 22855
imp 22856 89
imp 22857 89
all 22858
imp 22859 89
* 17201 1
* 17200 17200
* 17200 22862
s 22863
= 22861 22864
imp 22865 89
all 22866
= 328 17200
imp 22868 89
all 22869
imp 22870 89
spec 460 489 2906
= 328 672
imp 22873 89
all 22874
imp 22875 89
imp 361 22876
imp 10542 22877
spec 368 183 2906
spec 22878 285 22879
mp 10538 22880 19996
mp 9773 22881 2906
mp 22871 22872 22882
* 667 794
s 22884
* 22885 5
s 22136
= 22886 22887
imp 22888 89
all 22889
imp 22890 89
imp 22891 89
all 22892
imp 22893 89
* 322 17
* 322 18700
* 22895 22896
+ 22897 5
* 18701 22898
= 22899 22853
imp 22900 89
all 22901
imp 22902 89
* 412 17200
* 10634 22904
+ 22905 1
spec 22892 22906 2906
* 17201 22906
* 17816 22905
s 22909
= 22908 22910
spec 22901 22905 2906
= 22899 1
* 17201 22905
+ 22914 22861
* 18701 22897
+ 22916 22852
= 22917 1
+ 22914 22864
* 18700 18700
* 18700 22920
s 22921
+ 22916 22922
= 22923 1
* 622 22905
s 22925
+ 22914 22926
* 17754 22897
s 22928
+ 22916 22929
= 22930 1
+ 17201 622
* 22932 22905
s 22933
+ 18701 17754
* 22935 22897
s 22936
* 1 22897
s 22938
= 22937 22939
= 1 17845
= 17845 1
+ 412 183
* 22943 621
s 22944
+ 322 412
* 22946 628
s 22947
= 22948 1
+ 17200 622
s 22950
= 1 22935
+ 18701 1
+ 18700 1
s 22954
= 22953 22955
spec 11 17200 2906
spec 22956 622 22957
refl 22932
law 22959
subst 22952 22932 22951 22958 22960
= 22948 208
* 22946 1
+ 675 417
= 22963 22964
+ 667 5
* 22966 1
+ 19287 59
= 22967 22968
all 22969
spec 80 412 2906
spec 22970 183 22971
spec 22965 621 22972
refl 22945
law 22974
subst 22962 22944 22950 22973 22975
subst 22949 22951 22932 22961 22976
s 11394
= 17845 22978
+ 412 17
s 22980
= 1 22946
addS 412 17
law 22983
refl 22943
law 22985
subst 22982 22943 22981 22984 22986
= 667 208
+ 322 127
= 1 22989
refl 22980
law 22991
subst 22990 22980 142 2906 22992
refl 322
law 22994
subst 22988 142 22980 22993 22995
subst 5435 22981 22943 22987 22996
refl 17816
law 22998
subst 22979 322 22943 22997 22999
subst 22942 22945 22932 22977 23000
subst 22941 17816 22932 23001 22999
refl 22934
law 23003
subst 22940 22932 17816 23002 23004
+ 22914 22925
s 23006
+ 22916 22928
s 23008
= 23009 208
= 1 22936
* 22935 1
* 18701 1
* 17754 1
+ 23013 23014
= 23012 23015
+ 22885 5
* 23017 1
* 22885 1
+ 23019 59
= 23018 23020
all 23021
spec 80 17201 2906
spec 23022 622 23023
spec 23016 22905 23024
refl 22933
law 23026
subst 23011 22933 23006 23025 23027
refl 23007
law 23029
subst 23010 23006 22933 23028 23030
addS 22914 22925
law 23032
subst 22931 23007 22934 23031 23033
subst 22931 22934 22910 23005 23034
+ 22916 208
= 22923 23036
= 1 22928
= 22928 1
* 183 10634
* 621 22904
* 23040 23041
* 628 22896
* 1 23043
= 23044 22921
* 412 22895
= 1 23046
= 23046 1
* 412 10620
* 412 17
* 322 23050
= 23051 675
refl 23049
law 23053
subst 23052 10620 621 2906 23054
+ 8519 2487
+ 8529 23056
+ 5 23057
= 1 23051
= 23051 1
+ 5 8529
* 14969 23061
* 5399 20980
= 23063 1
+ 23061 23056
+ 20980 1
+ 17 22301
= 23066 23067
spec 20341 8529 20342
spec 23068 23056 23069
* 51 23061
* 127 23061
+ 23071 23072
* 51 20980
* 142 20980
+ 23074 23075
= 23076 1
+ 23061 23072
+ 20980 23075
= 23079 23066
= 23075 1
+ 2487 8519
+ 1 2018
= 22269 23083
spec 15 2487 2906
spec 23084 8519 23085
* 127 8529
+ 163 23087
* 142 2023
+ 161 23089
= 23090 1
+ 2487 23087
+ 2018 23089
= 23093 22269
= 23089 1
* 5 462
* 17 1895
= 23097 70
refl 23096
law 23099
subst 23098 462 2023 8567 23100
* 2487 17
spec 8605 17 8606
* 163 17
* 161 127
= 23105 1150
refl 23104
law 23107
subst 23106 163 2487 14271 23108
= 1 23105
spec 14277 17 14278
subst 23110 23104 23087 23111 23108
subst 23095 23104 23102 23109 23112
subst 23095 23102 23096 23103 23113
subst 23095 23096 8519 23101 23114
refl 23092
law 23116
subst 23094 23087 8519 23115 23117
+ 1 23089
= 23090 23119
refl 23088
law 23121
subst 23120 163 2487 14271 23122
subst 23091 23092 23082 23118 23123
* 142 25
+ 161 1006
= 23125 23126
* 285 8
+ 1769 1342
= 23128 23129
all 23130
spec 74 127 2906
spec 23131 5 23132
spec 23127 8529 23133
subst 23081 23088 23082 23124 23134
subst 23081 23082 23056 23086 23135
refl 23078
law 23137
subst 23080 23072 23056 23136 23138
+ 1 23075
= 23076 23140
= 23074 1
* 51 8529
+ 251 23143
+ 7072 21730
= 23145 1
+ 5 23143
+ 17 21730
= 23148 25
spec 56 8529 2906
refl 23147
law 23151
subst 23149 23143 8529 23150 23152
+ 1 21730
= 23145 23154
refl 23144
law 23156
subst 23155 251 5 21744 23157
subst 23146 23147 23061 23153 23158
spec 21751 8529 21757
subst 23142 23144 23061 23159 23160
refl 23073
law 23162
subst 23141 23071 23061 23161 23163
subst 23077 23078 23065 23139 23164
spec 21851 23061 21852
subst 23064 23073 23065 23165 23166
subst 23064 23065 23058 23070 23167
* 14969 10620
* 5399 23050
= 23170 21849
= 23050 1
* 6146 5
* 14969 17
= 23174 1
+ 251 69
+ 7072 462
= 23177 1
+ 5 69
+ 17 462
= 23180 25
refl 23179
law 23182
subst 23181 69 8529 9030 23183
= 23177 22611
refl 23176
law 23186
subst 23185 251 5 21744 23187
subst 23178 23179 23061 23184 23188
= 21831 21834
spec 5427 17 5428
spec 23190 5 23191
subst 23175 23176 23061 23189 23192
= 23050 1438
refl 10620
law 23195
subst 23194 183 6146 6177 23196
subst 23172 23173 23061 23193 23197
refl 23169
law 23199
subst 23171 10620 23061 23198 23200
* 1 23050
= 23051 23202
subst 23203 412 14969 21335 23054
subst 23060 23169 23062 23201 23204
subst 23060 23062 23058 23168 23205
subst 23059 23049 23058 23206 23054
+ 5 2487
* 6146 23208
+ 17 2018
* 14969 23210
= 23211 1
+ 8529 8519
+ 23208 23213
+ 2023 22681
+ 23210 23215
= 23216 1
+ 2487 23213
+ 5 23218
+ 2018 23215
+ 17 23220
= 23221 25
= 23220 1
+ 8529 23082
+ 2018 22681
+ 2023 23225
= 23226 22301
refl 23224
law 23228
subst 23227 23082 23056 23086 23229
+ 2018 22301
+ 2023 22269
= 23231 23232
+ 901 8
+ 901 1
+ 5 23235
= 23234 23236
all 23237
spec 34 2487 2906
spec 23238 8529 23239
spec 23233 8519 23240
subst 23223 23224 23057 23230 23241
refl 23219
law 23243
subst 23222 23218 23057 23242 23244
+ 23210 1
+ 17 22269
= 23246 23247
spec 20341 2487 20342
spec 23248 23213 23249
subst 23217 23219 23058 23245 23250
* 51 23208
* 17 23208
+ 23252 23253
* 51 23210
* 127 23210
+ 23255 23256
= 23257 1
+ 23208 23253
+ 23210 23256
= 23260 23246
= 23256 1
+ 69 22717
* 127 2018
+ 462 23264
= 23265 1
+ 8529 22717
+ 2023 23264
= 23268 22301
= 23264 1
* 8529 127
spec 11514 127 11515
* 462 142
= 23273 7139
refl 22727
law 23275
subst 23274 69 8529 9030 23276
= 1 23273
spec 11524 127 11525
subst 23278 22727 22717 23279 23276
subst 23270 22727 23271 23277 23280
subst 23270 23271 8519 23272 23281
refl 23267
law 23283
subst 23269 22717 8519 23282 23284
+ 1 23264
= 23265 23286
refl 23263
law 23288
subst 23287 69 8529 9030 23289
subst 23266 23267 23213 23285 23290
* 127 25
+ 462 370
= 23292 23293
spec 21187 5 21188
spec 23294 2487 23295
subst 23262 23263 23213 23291 23296
refl 23259
law 23298
subst 23261 23253 23213 23297 23299
+ 1 23256
= 23257 23301
= 23255 1
+ 251 22391
* 51 2018
+ 7072 23305
= 23306 1
+ 5 22391
+ 17 23305
= 23309 25
spec 56 2487 2906
refl 23308
law 23312
subst 23310 22391 2487 23311 23313
+ 1 23305
= 23306 23315
refl 23304
law 23317
subst 23316 251 5 21744 23318
subst 23307 23308 23208 23314 23319
spec 21751 2487 21757
subst 23303 23304 23208 23320 23321
refl 23254
law 23323
subst 23302 23252 23208 23322 23324
subst 23258 23259 23214 23300 23325
spec 23190 23208 23191
subst 23212 23254 23214 23326 23327
subst 23212 23214 23058 23251 23328
* 6146 10634
* 14969 22895
= 23331 21831
= 22895 1
* 14969 5
* 5399 17
= 23335 1
+ 251 163
+ 7072 161
= 23338 1
+ 5 163
+ 17 161
= 23341 25
refl 23340
law 23343
subst 23342 163 2487 14271 23344
+ 1 161
= 23338 23346
refl 23337
law 23348
subst 23347 251 5 21744 23349
subst 23339 23340 23208 23345 23350
spec 21851 5 21852
subst 23336 23337 23208 23351 23352
= 22895 1438
refl 10634
law 23355
subst 23354 412 14969 21335 23356
subst 23333 23334 23208 23353 23357
refl 23330
law 23359
subst 23332 10634 23208 23358 23360
* 1 22895
= 23046 23362
refl 23040
law 23364
subst 23363 183 6146 6177 23365
subst 23048 23330 23209 23361 23366
subst 23048 23209 23058 23329 23367
subst 23048 23058 23049 23207 23368
subst 23048 23049 17200 23055 23369
subst 23047 23040 17200 23370 23365
* 18700 1
= 23372 22921
= 1 23043
= 23043 1
* 621 412
* 23376 17200
* 628 322
* 23378 18700
* 1 18700
= 23379 23380
spec 11395 412 11396
refl 23377
law 23383
subst 23381 23376 17200 23382 23384
= 1 23379
* 23378 1
* 628 675
= 23387 23388
spec 11421 412 11422
spec 23389 17200 23390
subst 23386 23377 23041 23391 23384
subst 23375 23377 22862 23385 23392
refl 23041
law 23394
subst 23374 23041 22862 23393 23395
refl 22863
law 23397
subst 23373 22862 23041 23396 23398
subst 23045 17200 23040 23371 23399
* 22895 1
* 17754 23401
* 23046 2167
= 23402 23403
* 17800 59
* 672 2815
= 23405 23406
all 23407
* 15459 59
* 967 70
= 23409 23410
all 23411
all 23412
spec 468 183 2906
spec 23413 621 23414
spec 23408 10634 23415
spec 23404 22904 23416
subst 23039 23042 22863 23400 23417
refl 22925
law 23419
subst 23038 22925 22863 23418 23420
refl 22919
law 23422
subst 23037 22863 22925 23421 23423
subst 22924 22927 22910 23035 23424
+ 22916 1
= 22917 23426
refl 22915
law 23428
subst 23427 22861 22864 2906 23429
subst 22918 22919 22910 23425 23430
+ 22897 1
* 18701 23432
+ 22916 23013
= 23433 23434
* 22885 8
+ 22886 23019
= 23436 23437
all 23438
spec 74 17201 2906
spec 23439 22905 23440
spec 23435 1 23441
subst 22913 22915 22910 23431 23442
mp 22911 22912 23443
intro 23444
mp 22903 22907 23445
intro 23446
mp 22894 2906 23447
intro 23448
gen 23449
mp 22867 22883 23450
intro 23451
dne 23452
mp 22860 2906 23453
intro 23454
gen 23455
mp 22785 22851 23456
intro 23457
dne 23458
mp 22782 2906 23459
intro 23460
gen 23461
mp 348 2906 23462
intro 23463
dne 23464
intro 23465
intro 23466
intro 23467
intro 23468
gen 23469
gen 23470
gen 23471
gen 23472
mp 510 22772 23473
intro 23474
* 1895 69
= 23476 1
* 127 83
* 127 69
* 142 23479
= 23480 1
* 127 8531
* 161 163
= 1 23483
spec 14277 70 14278
refl 464
law 23486
subst 23484 464 23482 23485 23487
= 23480 1006
= 23479 1
* 17 163
= 1 23491
= 23491 1
= 23491 70
refl 8531
law 23495
subst 23494 70 1438 9148 23496
subst 23493 22715 22583 22736 23497
subst 23492 8531 22583 23498 23496
* 17 64
= 23087 1
= 23096 59
refl 2264
law 23503
subst 23502 69 8529 9030 23504
* 1438 5
spec 9506 5 9507
* 70 5
= 23104 1438
refl 23508
law 23510
subst 23509 70 1438 9148 23511
= 1 23104
spec 8549 5 9518
subst 23513 23508 23500 23514 23511
subst 23501 23508 23506 23512 23515
subst 23501 23506 2264 23507 23516
subst 23501 2264 22583 23505 23517
= 23479 370
refl 83
law 23520
subst 23519 59 64 8542 23521
subst 23490 23500 22583 23518 23522
subst 23490 22583 8531 23499 23523
refl 23478
law 23525
subst 23489 83 8531 23524 23526
subst 23481 23482 464 23488 23527
spec 21667 59 21668
subst 23477 23478 464 23528 23529
gen 23530
gen 23531
gen 23532
gen 23533
mp 469 23475 23534
intro 23535
* 17 22235
s 23537
= 10623 23538
imp 23539 89
all 23540
imp 23541 89
s 59
* 6 23543
= 23544 455
spec 23540 23543 2906
s 64
* 208 23547
* 1 1
* 1 23549
s 23550
= 23548 23551
* 6 5
s 23553
* 17435 23554
= 23555 1
+ 23549 23550
+ 23549 23557
+ 23549 23558
+ 1 23559
+ 1 23560
+ 1 23561
+ 51 23562
+ 51 23563
* 208 208
* 208 23565
s 23566
* 6 6
* 6 23568
s 23569
= 1 23570
= 23570 1
+ 23563 51
+ 453 454
+ 453 23574
+ 453 23575
+ 5 23576
+ 5 23577
+ 5 23578
+ 51 23579
+ 23580 51
= 23581 1
+ 23562 51
+ 51 23583
+ 23579 51
+ 51 23585
= 23586 328
= 23585 1
+ 51 23561
+ 1 23589
spec 21787 23561 21789
+ 23561 51
+ 1 23592
+ 23578 51
+ 5 23594
= 23595 8
= 23594 1
+ 51 23560
+ 1 23598
spec 21787 23560 21789
+ 23560 51
+ 1 23601
+ 23577 51
+ 5 23603
= 23604 8
= 23603 1
+ 51 23559
+ 1 23607
spec 21787 23559 21789
+ 23559 51
+ 1 23610
+ 23576 51
+ 5 23612
= 23613 8
= 23612 1
+ 51 23558
+ 23549 23616
+ 453 328
+ 453 1
+ 51 23619
= 23618 23620
+ 22235 8
+ 22235 1
+ 5 23623
= 23622 23624
all 23625
spec 34 23549 2906
spec 23626 51 23627
spec 23621 23558 23628
+ 23558 51
+ 23549 23630
+ 23575 51
+ 453 23632
= 23633 23619
= 23632 1
+ 51 23557
+ 23549 23636
spec 23621 23557 23628
+ 23557 51
+ 23549 23639
+ 23574 51
+ 453 23641
= 23642 23619
= 23641 1
+ 51 23550
+ 23549 23645
spec 23621 23550 23628
+ 23550 51
+ 23549 23648
+ 454 51
+ 453 23650
= 23651 23619
+ 454 1
+ 1 454
= 23653 23654
spec 15 23550 2906
spec 23655 51 23656
refl 23649
law 23658
subst 23652 23648 23645 23657 23659
+ 23574 1
+ 453 23653
= 23661 23662
+ 22235 5
+ 23664 1
= 23665 23622
all 23666
spec 23 23549 2906
spec 23667 23550 23668
spec 23663 51 23669
subst 23644 23649 23646 23660 23670
subst 23644 23646 23636 23647 23671
refl 23640
law 23673
subst 23643 23639 23636 23672 23674
+ 23575 1
+ 453 23661
= 23676 23677
spec 23667 23557 23668
spec 23678 51 23679
subst 23635 23640 23637 23675 23680
subst 23635 23637 23616 23638 23681
refl 23631
law 23683
subst 23634 23630 23616 23682 23684
+ 23576 1
+ 453 23676
= 23686 23687
spec 23667 23558 23668
spec 23688 51 23689
subst 23615 23631 23617 23685 23690
subst 23615 23617 23607 23629 23691
refl 23611
law 23693
subst 23614 23610 23607 23692 23694
+ 23577 1
+ 5 23686
= 23696 23697
spec 22 23559 20383
spec 23698 51 23699
subst 23606 23611 23608 23695 23700
subst 23606 23608 23598 23609 23701
refl 23602
law 23703
subst 23605 23601 23598 23702 23704
+ 23578 1
+ 5 23696
= 23706 23707
spec 22 23560 20383
spec 23708 51 23709
subst 23597 23602 23599 23705 23710
subst 23597 23599 23589 23600 23711
refl 23593
law 23713
subst 23596 23592 23589 23712 23714
+ 23579 1
+ 5 23706
= 23716 23717
spec 22 23561 20383
spec 23718 51 23719
subst 23588 23593 23590 23715 23720
subst 23588 23590 23563 23591 23721
refl 23584
law 23723
subst 23587 23583 23563 23722 23724
+ 23580 1
+ 51 23716
= 23726 23727
spec 22284 23562 22285
spec 23728 51 23729
subst 23582 23584 23564 23725 23730
s 23563
= 1 23581
+ 23563 0
s 23734
+ 23580 0
s 23736
= 23737 208
add0 23563
law 23739
refl 23735
law 23741
subst 23738 23734 23563 23740 23742
addS 23563 0
law 23744
subst 23582 23735 23732 23743 23745
refl 23573
law 23747
subst 23733 23573 23732 23746 23748
= 23570 208
= 23569 1
+ 1 23549
+ 1 23752
+ 51 23753
* 328 23754
+ 5 453
+ 5 23756
+ 51 23757
* 5423 23758
= 23759 1
+ 1 23558
+ 23754 23761
+ 5 23575
+ 23758 23763
= 23764 1
+ 23753 23761
+ 51 23766
+ 23757 23763
+ 51 23768
= 23769 328
= 23768 1
+ 23752 23761
+ 1 23772
+ 23756 23763
+ 5 23774
= 23775 8
= 23774 1
+ 23549 23761
+ 1 23778
+ 453 23763
+ 5 23780
= 23781 8
+ 453 8
+ 5 23619
= 23783 23784
spec 23626 1 23627
spec 23785 23558 23786
refl 23779
law 23788
subst 23782 23778 23560 23787 23789
+ 23756 1
= 23791 23784
spec 22 23549 20383
spec 23792 23761 23793
subst 23777 23779 23561 23790 23794
refl 23773
law 23796
subst 23776 23772 23561 23795 23797
+ 23757 1
+ 5 23791
= 23799 23800
spec 22 23752 20383
spec 23801 23761 23802
subst 23771 23773 23562 23798 23803
refl 23767
law 23805
subst 23770 23766 23562 23804 23806
+ 23758 1
+ 51 23799
= 23808 23809
spec 22284 23753 22285
spec 23810 23761 23811
subst 23765 23767 23563 23807 23812
* 51 23754
* 1 23754
+ 23814 23815
* 51 23758
* 5 23758
+ 23817 23818
= 23819 1
+ 23754 23815
+ 23758 23818
= 23822 23808
= 23818 1
* 1 23753
+ 52 23825
* 5 23757
+ 20432 23827
= 23828 1
+ 1 23825
+ 5 23827
= 23831 8
= 23827 1
* 1 23752
+ 23549 23834
* 5 23756
+ 453 23836
= 23837 23619
* 5 8
+ 453 59
= 23839 23840
spec 73 1 20484
spec 23841 23549 23842
refl 23835
law 23844
subst 23838 23834 23557 23843 23845
spec 23841 23752 23842
subst 23833 23835 23558 23846 23847
refl 23830
law 23849
subst 23832 23825 23558 23848 23850
+ 1 23827
= 23828 23852
refl 23826
law 23854
subst 23853 52 1 4581 23855
subst 23829 23830 23761 23851 23856
spec 20498 23753 20499
subst 23824 23826 23761 23857 23858
refl 23821
law 23860
subst 23823 23815 23761 23859 23861
+ 1 23818
= 23819 23863
= 23817 1
* 51 23753
+ 22388 23866
* 51 23757
+ 22388 23868
= 23869 1
+ 51 23866
+ 51 23868
= 23872 328
= 23868 1
* 51 23752
+ 55 23875
* 51 23756
+ 251 23877
= 23878 1
+ 1 23875
+ 5 23877
= 23881 8
= 23877 1
* 51 23549
+ 55 23884
* 51 453
+ 251 23886
= 23887 1
+ 1 23884
+ 5 23886
= 23890 8
spec 56 23549 2906
refl 23889
law 23893
subst 23891 23884 23549 23892 23894
+ 1 23886
= 23887 23896
refl 23885
law 23898
subst 23897 55 1 16330 23899
subst 23888 23889 23752 23895 23900
spec 21755 1 21756
spec 21754 23549 23902
subst 23883 23885 23752 23901 23903
refl 23880
law 23905
subst 23882 23875 23752 23904 23906
+ 1 23877
= 23878 23908
refl 23876
law 23910
subst 23909 55 1 16330 23911
subst 23879 23880 23753 23907 23912
spec 21754 23752 23902
subst 23874 23876 23753 23913 23914
refl 23871
law 23916
subst 23873 23866 23753 23915 23917
+ 1 23868
= 23869 23919
refl 23867
law 23921
subst 23920 22388 51 22403 23922
subst 23870 23871 23754 23918 23923
spec 22410 23753 22411
subst 23865 23867 23754 23924 23925
refl 23816
law 23927
subst 23864 23814 23754 23926 23928
subst 23820 23821 23762 23862 23929
spec 5427 1 5428
spec 5426 23754 23931
subst 23760 23816 23762 23930 23932
subst 23760 23762 23563 23813 23933
* 328 23565
* 5423 23568
= 23936 5424
= 23568 1
* 328 328
* 5423 5423
= 23940 1
+ 328 23752
spec 22283 23752 22838
* 1 328
+ 22408 23944
* 51 5423
* 5 5423
+ 23946 23947
= 23948 1
+ 328 23944
+ 5423 23947
= 23951 22282
= 23947 1
+ 52 23549
+ 20432 453
+ 1 453
= 23955 23956
refl 23954
law 23958
subst 23957 52 1 4581 23959
spec 20498 1 20499
subst 23953 23954 23752 23960 23961
refl 23950
law 23963
subst 23952 23944 23752 23962 23964
+ 1 23947
= 23948 23966
= 23946 1
+ 22388 251
= 23969 1
+ 51 55
+ 51 251
= 23972 328
refl 23971
law 23974
subst 23973 55 1 16330 23975
+ 1 251
= 23969 23977
refl 22409
law 23979
subst 23978 22388 51 22403 23980
subst 23970 23971 328 23976 23981
spec 22410 1 22411
subst 23968 22409 328 23982 23983
refl 23945
law 23985
subst 23967 22408 328 23984 23986
subst 23949 23950 23942 23965 23987
spec 5426 328 23931
subst 23941 23945 23942 23988 23989
subst 23941 23942 23754 23943 23990
* 328 208
* 5423 6
= 23993 5424
refl 23992
law 23995
subst 23994 208 328 16414 23996
* 1 6
= 23568 23998
refl 23565
law 24000
subst 23999 208 328 16414 24001
subst 23938 23992 23939 23997 24002
subst 23938 23939 23754 23991 24003
refl 23935
law 24005
subst 23937 23565 23754 24004 24006
* 1 23568
= 23569 24008
refl 23566
law 24010
subst 24009 208 328 16414 24011
subst 23751 23935 23755 24007 24012
subst 23751 23755 23563 23934 24013
refl 23567
law 24015
subst 23750 23566 23563 24014 24016
subst 23572 23732 23573 23749 24017
subst 23572 23573 23564 23731 24018
subst 23571 23567 23564 24019 24016
+ 51 328
+ 51 23752
* 24021 24022
+ 51 5423
+ 51 23756
* 24024 24025
= 24026 1
+ 1 23761
+ 51 24028
+ 24022 24029
+ 5 23763
+ 51 24031
+ 24025 24032
= 24033 1
+ 23752 24029
+ 51 24035
+ 23756 24032
+ 51 24037
= 24038 328
= 24037 1
+ 23549 24029
+ 1 24041
+ 453 24032
+ 5 24043
= 24044 8
= 24043 1
+ 23549 24028
+ 51 24047
+ 453 24031
+ 51 24049
= 24050 328
= 24049 1
spec 23785 23761 23786
subst 24052 23779 23561 23790 24053
refl 24048
law 24055
subst 24051 24047 23561 24054 24056
spec 23621 24028 23628
subst 24046 24048 23589 24057 24058
refl 24042
law 24060
subst 24045 24041 23589 24059 24061
spec 23792 24029 23793
subst 24040 24042 23590 24062 24063
subst 24040 23590 23563 23591 24064
refl 24036
law 24066
subst 24039 24035 23563 24065 24067
+ 24025 1
+ 51 23791
= 24069 24070
spec 22284 23752 22285
spec 24071 24029 24072
subst 24034 24036 23564 24068 24073
* 51 24022
* 328 24022
+ 24075 24076
* 51 24025
* 5423 24025
+ 24078 24079
= 24080 1
+ 24022 24076
+ 24025 24079
= 24083 24069
= 24079 1
+ 1 23557
+ 24022 24086
+ 5 23574
+ 24025 24088
= 24089 1
+ 23752 24086
+ 51 24091
+ 23756 24088
+ 51 24093
= 24094 328
= 24093 1
+ 23549 24086
+ 1 24097
+ 453 24088
+ 5 24099
= 24100 8
spec 23785 23557 23786
refl 24098
law 24103
subst 24101 24097 23761 24102 24104
spec 23792 24086 23793
subst 24096 24098 24028 24105 24106
refl 24092
law 24108
subst 24095 24091 24028 24107 24109
spec 24071 24086 24072
subst 24090 24092 24029 24110 24111
* 1 24022
+ 24075 24113
* 5 24025
+ 24078 24115
= 24116 1
+ 24022 24113
+ 24025 24115
= 24119 24069
= 24115 1
+ 52 23834
+ 20432 23836
= 24123 1
+ 1 23834
+ 5 23836
= 24126 8
refl 24125
law 24128
subst 24127 23834 23557 23843 24129
+ 1 23836
= 24123 24131
refl 24122
law 24133
subst 24132 52 1 4581 24134
subst 24124 24125 24086 24130 24135
spec 20498 23752 20499
subst 24121 24122 24086 24136 24137
refl 24118
law 24139
subst 24120 24113 24086 24138 24140
+ 1 24115
= 24116 24142
= 24078 1
+ 22388 23875
+ 22388 23877
= 24146 1
+ 51 23875
+ 51 23877
= 24149 328
refl 24148
law 24151
subst 24150 23875 23752 23904 24152
= 24146 23908
refl 24145
law 24155
subst 24154 22388 51 22403 24156
subst 24147 24148 24022 24153 24157
spec 22410 23752 22411
subst 24144 24145 24022 24158 24159
refl 24114
law 24161
subst 24143 24075 24022 24160 24162
subst 24117 24118 24087 24141 24163
spec 5426 24022 23931
subst 24085 24114 24087 24164 24165
subst 24085 24087 24029 24112 24166
refl 24082
law 24168
subst 24084 24076 24029 24167 24169
+ 1 24079
= 24080 24171
refl 24077
law 24173
subst 24172 24075 24022 24160 24174
subst 24081 24082 24030 24170 24175
* 24024 1
+ 55 5424
= 24177 24178
spec 5427 328 5428
spec 24179 24022 24180
subst 24027 24077 24030 24176 24181
subst 24027 24030 23564 24074 24182
* 208 1
s 24184
* 24021 24185
* 24024 23554
= 24187 24177
= 23554 1
+ 23752 51
+ 23756 51
= 24191 1
+ 51 23549
+ 1 24193
spec 21787 23549 21789
+ 23549 51
+ 1 24196
+ 453 51
+ 5 24198
= 24199 8
= 23619 23956
spec 15 23549 2906
spec 24201 51 24202
refl 24197
law 24204
subst 24200 24196 24193 24203 24205
spec 23792 51 23793
subst 24192 24197 24194 24206 24207
subst 24192 24194 24022 24195 24208
s 23752
= 1 24191
+ 23752 0
s 24212
+ 23756 0
s 24214
= 24215 208
add0 23752
law 24217
refl 24213
law 24219
subst 24216 24212 23752 24218 24220
addS 23752 0
law 24222
subst 24192 24213 24210 24221 24223
refl 24190
law 24225
subst 24211 24190 24210 24224 24226
= 23554 208
= 23553 1
* 328 1
* 5423 5
= 24231 1
+ 55 23549
+ 251 453
= 24234 23956
refl 24233
law 24236
subst 24235 55 1 16330 24237
spec 5426 1 23931
subst 24232 24233 23752 24238 24239
= 23553 64
refl 24184
law 24242
subst 24241 208 328 16414 24243
subst 24229 24230 23752 24240 24244
refl 24185
law 24246
subst 24228 24184 23752 24245 24247
subst 24189 24210 24190 24227 24248
subst 24189 24190 24022 24209 24249
refl 24186
law 24251
subst 24188 24185 24022 24250 24252
* 1 23554
= 23555 24254
s 208
= 17435 1
+ 328 51
+ 5423 51
= 24259 1
+ 51 16386
+ 51 16389
= 24262 328
refl 24261
law 24264
subst 24263 16386 328 16388 24265
spec 22283 51 22838
subst 24260 24261 24021 24266 24267
s 328
= 1 24259
+ 328 0
s 24271
+ 5423 0
s 24273
= 24274 208
add0 328
law 24276
refl 24272
law 24278
subst 24275 24271 328 24277 24279
addS 328 0
law 24281
subst 24260 24272 24269 24280 24282
refl 24258
law 24284
subst 24270 24258 24269 24283 24285
= 17435 208
refl 24256
law 24288
subst 24287 208 328 16414 24289
subst 24257 24269 24258 24286 24290
subst 24257 24258 24021 24268 24291
* 24256 24185
refl 24293
law 24294
subst 24255 24256 24021 24292 24295
subst 23556 24186 24023 24253 24296
subst 23556 24023 23564 24183 24297
subst 23556 23564 23567 24020 24298
subst 23552 208 5 12737 24299
mp 23545 23546 24300
intro 24301
mp 23542 2906 24302
intro 24303
gen 24304
mp 211 12730 24305
intro 24306
dne 24307
intro 24308
gen 24309
mp 461 23536 24310
intro 24311
spec 213 1 2906
mp 207 24313 10877
intro 24314
gen 24315
mp 452 24312 24316
intro 24317
imp 439 89
all 24319
= 19089 17
imp 24321 89
all 24322
imp 24323 89
imp 24324 89
imp 720 24325
imp 24326 89
imp 24327 89
all 24328
imp 24329 89
* 208 5
spec 429 24331 2906
spec 24330 17 24332
imp 728 89
all 24334
imp 24335 89
spec 24334 1 2906
imp 19096 728
* 490 1
+ 24339 5
= 24340 621
imp 24341 89
all 24342
imp 24343 89
imp 24344 89
imp 16930 24345
imp 24346 89
imp 24347 16939
all 24348
= 432 628
imp 24350 89
all 24351
imp 24352 89
imp 24353 89
imp 275 24354
imp 24355 89
= 628 277
imp 24357 89
all 24358
imp 24359 89
imp 24360 89
imp 275 24361
imp 24362 89
imp 24356 24363
all 24364
all 24365
spec 443 127 2906
spec 24366 17 24367
spec 24349 5 24368
spec 24338 1 24369
mp 439 24370 2906
mp 284 24337 24371
intro 24372
mp 24336 2906 24373
intro 24374
gen 24375
mp 24320 24333 24376
intro 24377
dne 24378
gen 24379
gen 24380
gen 24381
mp 450 24318 24382
intro 24383
mp 438 2906 19235
intro 24385
dne 24386
mp 275 2906 24387
mp 436 2906 2906
intro 24389
intro 24390
mp 438 2906 24391
intro 24392
dne 24393
spec 573 1 2906
= 1 19248
subst 24396 432 142 2906 19256
subst 10599 432 277 19257 24397
mp 278 24395 24398
intro 24399
mp 575 2906 24400
intro 24401
gen 24402
mp 435 24394 24403
intro 24404
dne 24405
mp 281 24388 24406
intro 24407
intro 24408
gen 24409
gen 24410
gen 24411
gen 24412
mp 444 24384 24413
intro 24414
= 418 183
imp 24416 89
all 24417
imp 24418 89
imp 24419 89
imp 416 24420
imp 24421 89
imp 24422 89
all 24423
imp 24424 89
imp 428 24425
all 24426
= 12742 0
imp 24428 89
all 24429
imp 24430 89
imp 24431 89
imp 12741 24432
imp 24433 89
imp 24434 89
all 24435
imp 24436 89
ind 428
+ 58 0
= 24439 0
imp 24440 89
all 24441
imp 24442 89
imp 24443 89
imp 356 24444
imp 24445 89
spec 24435 0 2906
mp 356 2906 22787
* 208 0
+ 24449 0
= 24450 0
spec 24441 0 2906
* 6 0
+ 24453 0
= 24454 1
mul0 208
law 24456
add0 24449
law 24458
subst 24455 24449 0 24457 24459
mp 24451 24452 24460
intro 24461
mp 24443 24448 24462
intro 24463
mp 24446 24447 24464
intro 24465
mp 24437 24438 24466
+ 675 5
= 24468 412
imp 24469 89
all 24470
imp 24471 89
imp 24472 89
imp 9679 24473
imp 24474 89
imp 24475 89
all 24476
imp 24477 89
mp 422 2906 2906
intro 24479
intro 24480
mp 424 2906 24481
intro 24482
dne 24483
+ 19287 5
= 24485 322
imp 24486 89
all 24487
imp 24488 89
imp 24489 89
imp 12768 24490
imp 24491 89
imp 24492 89
all 24493
imp 24494 89
= 6 412
imp 24496 89
= 17144 322
imp 24498 89
all 24499
imp 24500 89
+ 675 183
= 24502 412
imp 24503 89
all 24504
imp 24505 89
imp 24506 89
imp 24501 24507
imp 24508 89
spec 24493 6 2906
imp 22817 89
= 17149 5
imp 24512 89
all 24513
imp 24514 89
imp 24511 24515
imp 9695 24516
spec 225 6 2906
spec 24517 412 24518
mp 18437 24519 2906
mp 24497 24520 2906
mp 24501 2906 24521
+ 417 6
= 24523 183
spec 24504 1 2906
+ 672 183
= 24526 1
s 418
s 19278
= 24529 208
refl 24528
law 24531
subst 24530 418 17 2906 24532
addS 417 5
law 24534
subst 24527 24528 183 24533 24535
mp 24524 24525 24536
intro 24537
mp 24506 24522 24538
intro 24539
mp 24509 24510 24540
intro 24541
mp 24495 2906 24542
intro 24543
+ 675 0
= 24545 412
imp 24546 89
all 24547
imp 24548 89
imp 24549 89
imp 10542 24550
imp 24551 89
spec 24493 0 2906
spec 356 127 2906
mp 10542 2906 24554
* 412 208
+ 24556 0
= 24557 183
spec 24547 208 2906
+ 19697 0
= 24560 1
+ 417 412
= 19542 1
+ 64 1
+ 64 183
= 24564 24565
= 1 322
= 1 183
refl 6
law 24569
subst 24568 6 412 2906 24570
refl 412
law 24572
subst 24567 412 6 24571 24573
+ 58 6
refl 24575
law 24576
subst 24566 6 412 24574 24577
subst 24563 24523 183 24536 24578
mulS 412 1
law 24580
add0 24556
law 24582
subst 24561 24556 24562 24581 24583
subst 24561 24562 183 24579 24584
mp 24558 24559 24585
intro 24586
mp 24549 24555 24587
intro 24588
mp 24552 24553 24589
intro 24590
mp 24495 2906 24591
intro 24592
mp 24497 24544 24593
intro 24594
dne 24595
mp 24495 2906 24596
intro 24597
gen 24598
mp 421 24484 24599
intro 24600
dne 24601
intro 24602
mp 424 2906 19433
intro 24604
dne 24605
mp 416 24603 24606
mp 24478 2906 24607
intro 24608
gen 24609
mp 427 2906 24610
intro 24611
dne 24612
intro 24613
gen 24614
mp 24427 24467 24615
gen 24616
mp 430 24415 24617
intro 24618
= 8 412
imp 24620 89
all 24621
imp 24622 89
imp 24623 397
imp 361 24624
all 24625
imp 24626 401
imp 24627 89
imp 24628 89
imp 361 24629
imp 24630 89
imp 24631 89
all 24632
imp 24633 89
imp 409 24634
all 24635
imp 1657 397
imp 361 24637
all 24638
imp 24639 215
imp 24640 89
imp 24641 89
imp 361 24642
imp 24643 89
imp 24644 89
all 24645
imp 24646 89
ind 409
= 59 183
imp 24649 89
all 24650
imp 24651 89
imp 1657 24652
imp 361 24653
all 24654
imp 117 89
imp 24655 24656
imp 24657 89
imp 24658 89
imp 356 24659
imp 24660 89
spec 24645 208 2906
= 328 0
imp 24663 89
all 24664
imp 24665 89
spec 196 0 2906
spec 4239 1 4240
spec 4238 0 24668
mp 361 24669 2906
mp 1657 24670 2906
mp 24666 24667 24671
intro 24672
dne 24673
intro 24674
intro 24675
gen 24676
mp 24655 2906 24677
mp 117 24678 19071
intro 24679
mp 24658 24448 24680
intro 24681
mp 24661 24662 24682
intro 24683
mp 24647 24648 24684
= 8 322
imp 24686 89
all 24687
imp 24688 89
imp 24689 397
imp 361 24690
all 24691
imp 739 89
imp 24692 24693
imp 24694 89
imp 24695 89
imp 361 24696
imp 24697 89
imp 24698 89
all 24699
imp 24700 89
* 5 183
= 328 24702
imp 24703 89
all 24704
imp 24705 89
* 17 412
= 59 24707
imp 24708 89
all 24709
imp 24710 89
imp 24623 24711
imp 361 24712
all 24713
= 128 24702
imp 24715 89
all 24716
imp 24717 89
imp 24718 89
imp 24714 24719
imp 24720 89
imp 24721 89
imp 24706 24722
imp 24723 89
spec 24699 23998 2906
spec 367 6 7183
mp 361 24726 2906
spec 356 5 2906
mp 10897 24727 24728
mp 24706 2906 24729
imp 24568 89
spec 9047 183 9049
imp 477 525
imp 361 24733
spec 24734 1 2906
mp 361 24735 2906
spec 246 17 9680
spec 224 183 22116
mp 24623 24738 2906
mp 24731 24739 2906
mp 416 24737 24740
mp 393 24736 24741
mp 397 24732 24742
mp 24711 2906 24743
intro 24744
= 64 24702
spec 24709 5 2906
= 1438 24707
subst 2663 1 183 2906 4567
* 1 412
= 417 24750
spec 66 183 2906
spec 24751 5 24752
subst 24748 183 1 24749 24753
mp 24746 24747 24754
intro 24755
mp 24711 2906 24756
intro 24757
mp 24731 24745 24758
intro 24759
dne 24760
intro 24761
intro 24762
gen 24763
mp 24714 2906 24764
= 8 24702
imp 24766 89
all 24767
imp 24768 89
spec 6862 1 6863
spec 19921 23998 24770
mp 136 24771 2906
spec 388 1 2906
spec 387 6 24773
mp 10897 24774 24728
mp 24769 24772 24775
mp 24718 24765 24776
intro 24777
mp 24721 24730 24778
intro 24779
mp 24724 24725 24780
intro 24781
intro 24782
mp 136 2906 2906
intro 24784
intro 24785
mp 402 2906 24786
intro 24787
dne 24788
mp 136 24783 24789
intro 24790
mp 400 2906 2906
intro 24792
intro 24793
mp 402 2906 24794
intro 24795
dne 24796
mp 400 24791 24797
intro 24798
mp 403 2906 2906
intro 24800
intro 24801
mp 405 2906 24802
intro 24803
dne 24804
mp 403 24799 24805
intro 24806
mp 405 2906 18403
intro 24808
dne 24809
mp 361 24807 24810
intro 24811
mp 406 24812 2906
mp 24701 2906 24813
intro 24814
gen 24815
mp 408 2906 24816
intro 24817
dne 24818
intro 24819
gen 24820
mp 24636 24685 24821
gen 24822
mp 411 24619 24823
intro 24824
+ 9062 1
= 24826 69
imp 24827 89
all 24828
imp 24829 89
= 25 9062
imp 24831 89
all 24832
imp 24833 89
= 128 21175
imp 24835 89
all 24836
imp 24837 89
+ 21175 1
= 24839 5
imp 24840 89
all 24841
imp 24842 89
imp 24843 136
imp 24838 24844
spec 19922 20432 19923
spec 24845 59 24846
= 5 20432
imp 1910 136
spec 125 5 2906
spec 24849 20432 24850
= 1 9062
refl 20432
law 24853
subst 24852 20432 5 14736 24854
mp 24848 24851 24855
mp 24834 24847 24856
= 24839 163
imp 24858 89
all 24859
imp 24860 89
imp 361 24861
imp 9564 24862
= 162 1801
imp 24864 89
all 24865
imp 24866 89
imp 123 24867
imp 19965 24868
all 24869
= 10134 163
imp 24871 89
all 24872
imp 24873 89
imp 123 24874
imp 10590 24875
all 24876
all 24877
spec 172 5 2906
spec 24878 5 24879
spec 24870 51 24880
spec 24863 1 24881
mp 9560 24882 9586
mp 361 24883 2906
mp 24830 24857 24884
intro 24885
gen 24886
gen 24887
mp 389 24825 24888
intro 24889
= 1006 462
imp 24891 89
all 24892
imp 24893 89
* 127 64
= 24895 69
spec 24892 64 2906
* 142 8529
= 24898 1
* 370 5
* 1801 17
= 24901 1438
refl 24900
law 24903
subst 24902 370 17 2906 24904
= 1 24901
spec 8588 5 8594
subst 24906 24900 24895 24907 24904
subst 24899 24900 69 24905 24908
mp 24896 24897 24909
intro 24910
mp 24894 2906 24911
intro 24912
gen 24913
mp 373 2906 24914
intro 24915
dne 24916
intro 24917
gen 24918
gen 24919
gen 24920
mp 382 24890 24921
intro 24922
+ 22388 1
= 24924 69
imp 24925 89
all 24926
imp 24927 89
= 328 22388
imp 24929 89
all 24930
imp 24931 89
= 24924 5
imp 24933 89
all 24934
imp 24935 89
imp 24936 361
imp 24932 24937
spec 4239 22388 4240
spec 24938 59 24939
= 51 22388
imp 4589 361
spec 125 51 2906
spec 24942 22388 24943
= 1 22388
refl 22388
law 24946
subst 24945 22388 51 22403 24947
mp 24941 24944 24948
mp 24932 24940 24949
= 24924 163
imp 24951 89
all 24952
imp 24953 89
imp 361 24954
imp 602 24955
= 19976 1801
imp 24957 89
all 24958
imp 24959 89
imp 123 24960
imp 473 24961
all 24962
spec 19991 5 19992
spec 24963 51 24964
spec 24956 1 24965
mp 332 24966 2906
mp 361 24967 2906
mp 24928 24950 24968
intro 24969
intro 24970
gen 24971
gen 24972
mp 369 24923 24973
intro 24974
gen 10903
mp 357 24975 24976
intro 24977
imp 2663 89
spec 224 5 22116
mp 219 24980 12493
spec 24849 1 24850
subst 2663 1 5 2906 4567
mp 119 24982 24983
mp 123 2906 24984
intro 24985
mp 24979 24981 24986
intro 24987
gen 24988
gen 24989
mp 352 24978 24990
intro 24991
+ 22895 1
= 24993 163
imp 24994 89
all 24995
imp 24996 89
= 334 22895
imp 24998 89
all 24999
imp 25000 89
= 1216 18106
imp 25002 89
all 25003
imp 25004 89
+ 18106 1
= 25006 5
imp 25007 89
all 25008
imp 25009 89
= 1216 5
imp 25011 89
all 25012
imp 25013 89
imp 25010 25014
imp 25005 25015
= 14835 17
imp 25017 89
all 25018
imp 25019 89
= 14835 5
imp 25021 89
all 25022
imp 25023 89
imp 123 25024
imp 25020 25025
all 25026
spec 140 22229 2906
spec 25027 10634 25028
spec 25016 70 25029
+ 161 51
+ 25031 1
= 25032 22895
imp 25033 89
all 25034
imp 25035 89
= 334 25031
imp 25037 89
all 25038
imp 25039 89
+ 1214 51
= 1216 25041
imp 25042 89
all 25043
imp 25044 89
+ 25041 1
= 25046 5
imp 25047 89
all 25048
imp 25049 89
imp 25050 25014
imp 25045 25051
+ 163 51
spec 25027 25053 25028
spec 25052 10634 25054
= 22229 25053
= 333 1
imp 25057 25014
spec 125 22229 2906
spec 25058 25053 25059
= 1 25031
= 25031 1
spec 23084 51 23085
= 25031 16386
refl 25053
law 25065
subst 25064 163 2487 14271 25066
subst 25062 22435 22249 25063 25067
subst 25061 25053 22249 25068 25066
s 2487
+ 2018 51
= 1 25071
= 25071 1
+ 2018 0
s 25074
= 25075 208
add0 2487
law 25077
refl 22441
law 25079
subst 25076 22440 2487 25078 25080
addS 2487 0
law 25082
subst 25073 22441 25070 25081 25083
refl 22435
law 25085
subst 25072 22435 25070 25084 25086
= 333 208
refl 22229
law 25089
subst 25088 163 2487 14271 25090
subst 25057 25070 22435 25087 25091
subst 25057 22435 22249 25063 25092
subst 25057 22249 25053 25069 25093
mp 25056 25060 25094
mp 25040 25055 25095
+ 161 17
+ 25097 1
= 25098 22895
imp 25099 89
all 25100
imp 25101 89
= 25032 25097
imp 25103 89
all 25104
imp 25105 89
+ 1214 127
= 25046 25107
imp 25108 89
all 25109
imp 25110 89
+ 25107 1
= 25112 5
imp 25113 89
all 25114
imp 25115 89
imp 25116 25050
imp 25111 25117
+ 5761 51
+ 25119 1
= 25120 17
imp 25121 89
all 25122
imp 25123 89
= 25120 5
imp 25125 89
all 25126
imp 25127 89
imp 123 25128
imp 25124 25129
all 25130
+ 163 5
spec 140 25053 2906
spec 25131 25132 25133
spec 25118 10634 25134
= 162 161
imp 25136 89
all 25137
imp 25138 89
+ 1214 1
= 25140 1214
imp 25141 89
all 25142
imp 25143 89
+ 1214 5
= 25046 25145
imp 25146 89
all 25147
imp 25148 89
imp 361 25149
imp 25144 25150
+ 5761 1
= 25152 5761
imp 25153 89
all 25154
imp 25155 89
+ 5761 17
+ 25157 1
+ 5761 5
= 25158 25159
imp 25160 89
all 25161
imp 25162 89
imp 123 25163
imp 25156 25164
all 25165
+ 5764 1
= 25167 127
imp 25168 89
all 25169
imp 25170 89
+ 5764 17
+ 25172 1
= 25173 150
imp 25174 89
all 25175
imp 25176 89
imp 123 25177
imp 25171 25178
all 25179
all 25180
spec 159 163 2906
spec 25181 163 25182
spec 25166 51 25183
spec 25151 5 25184
spec 107 163 2906
mp 25139 25185 25186
mp 332 25187 2906
mp 25106 25135 25188
= 25132 10634
= 25097 1
imp 25191 25116
spec 125 25132 2906
spec 25192 10634 25193
= 1 22895
subst 25195 10634 23208 23358 23356
+ 2487 5
spec 23084 5 23085
= 25097 42
refl 25132
law 25200
subst 25199 163 2487 14271 25201
subst 25191 25197 23208 25198 25202
subst 25191 23208 10634 25196 25203
mp 25190 25194 25204
mp 25102 25189 25205
mp 25036 25096 25206
mp 25001 25030 25207
= 2575 142
imp 25209 89
all 25210
imp 25211 89
= 25006 1801
imp 25213 89
all 25214
imp 25215 89
imp 136 25216
imp 25212 25217
= 3017 285
imp 25219 89
all 25220
imp 25221 89
= 19652 1769
imp 25223 89
all 25224
imp 25225 89
imp 123 25226
imp 25222 25227
all 25228
= 19724 163
imp 25230 89
all 25231
imp 25232 89
imp 123 25233
imp 13947 25234
all 25235
all 25236
spec 172 412 2906
spec 25237 17 25238
spec 25229 5 25239
spec 25218 1 25240
mp 327 25241 2906
mp 123 25242 2906
mp 24997 25208 25243
intro 25244
intro 25245
intro 25246
gen 25247
gen 25248
gen 25249
gen 25250
mp 345 24992 25251
intro 25252
= 51 258
imp 25254 89
all 25255
imp 25256 89
imp 25257 89
imp 256 25258
imp 25259 89
= 51 277
imp 25261 89
all 25262
imp 25263 89
imp 25264 89
imp 275 25265
imp 25266 89
s 8572
+ 25268 1
= 25269 291
imp 25270 89
all 25271
imp 25272 89
+ 296 8572
= 51 25274
imp 25275 89
all 25276
imp 25277 89
imp 25278 89
imp 25273 25279
imp 25280 89
imp 25267 25281
imp 269 25282
all 25283
all 25284
imp 25260 89
imp 25285 25286
imp 25287 89
imp 25288 89
imp 25260 25289
imp 25290 89
imp 25291 89
all 25292
imp 25293 89
spec 318 51 2906
s 22388
= 250 25296
imp 25297 89
all 25298
imp 25299 89
* 1 25296
+ 25301 51
= 51 25302
imp 25303 89
all 25304
imp 25305 89
imp 25306 89
imp 25300 25307
imp 25308 89
* 183 51
s 25310
= 7 25311
imp 25312 89
all 25313
imp 25314 89
* 1 25311
+ 25316 5
= 51 25317
imp 25318 89
all 25319
imp 25320 89
imp 25321 89
imp 25315 25322
imp 25323 89
+ 25070 1
* 289 51
s 25326
= 25325 25327
imp 25328 89
all 25329
imp 25330 89
* 1 25327
+ 25332 2487
= 51 25333
imp 25334 89
all 25335
imp 25336 89
imp 25337 89
imp 25331 25338
imp 25339 89
imp 25324 25340
imp 269 25341
all 25342
all 25343
imp 25309 89
imp 25344 25345
imp 25346 89
imp 25347 89
imp 25309 25348
imp 25349 89
spec 25292 51 2906
+ 249 0
= 25352 25296
spec 25298 0 2906
= 25352 1
+ 51 51
= 1 25296
= 25296 1
= 1 25356
= 25356 1
+ 51 0
s 25361
= 25362 208
add0 51
law 25364
refl 25362
law 25366
subst 25363 25361 51 25365 25367
addS 51 0
law 25369
subst 25360 25362 249 25368 25370
refl 25356
law 25372
subst 25359 25356 249 25371 25373
= 25296 208
refl 25296
law 25376
subst 25375 22388 51 22403 25377
subst 25358 249 25356 25374 25378
subst 25357 25296 25356 25379 25377
+ 25356 0
add0 25356
law 25382
= 25352 16392
refl 25352
law 25385
subst 25384 249 25356 25374 25386
subst 25355 25381 25356 25383 25387
subst 25355 25356 25296 25380 25388
mp 25353 25354 25389
intro 25390
mp 25300 2906 25391
* 0 25296
+ 25393 51
= 51 25394
spec 25304 0 2906
= 1 25394
= 25394 1
+ 0 51
spec 3 51 2906
= 25394 16386
= 25393 1
* 0 25356
spec 49 25356 2906
= 25393 48
refl 25393
law 25406
subst 25405 25296 25356 25379 25407
subst 25402 25403 0 25404 25408
refl 25394
law 25410
subst 25401 25393 0 25409 25411
subst 25398 25399 51 25400 25412
subst 25397 25394 51 25413 25411
mp 25395 25396 25414
intro 25415
mp 25306 25392 25416
intro 25417
mp 25309 2906 25418
mp 25344 2906 18493
mp 25309 25420 25418
intro 25421
mp 25347 25419 25422
intro 25423
mp 25350 25351 25424
intro 25425
mp 25294 25295 25426
intro 25427
gen 25428
mp 321 25253 25429
intro 25430
+ 6153 1
= 25432 16389
imp 25433 89
all 25434
imp 25435 89
= 12261 18
imp 25437 89
all 25438
imp 25439 89
imp 25440 1388
all 25441
spec 181 5 2906
spec 25442 1 25443
spec 179 51 25444
= 184 16389
imp 25446 89
all 25447
imp 25448 89
= 25432 183
imp 25450 89
all 25451
imp 25452 89
+ 6158 1
= 25454 412
imp 25455 89
all 25456
imp 25457 89
= 25454 5
imp 25459 89
all 25460
imp 25461 89
imp 9695 25462
imp 25458 25463
+ 5436 1
= 25465 17
imp 25466 89
all 25467
imp 25468 89
= 25465 5
imp 25470 89
all 25471
imp 25472 89
imp 123 25473
imp 25469 25474
all 25475
spec 140 16389 2906
spec 25476 6 25477
spec 25464 16386 25478
= 16389 6
imp 22820 25462
spec 125 16389 2906
spec 25481 6 25482
subst 24568 6 5423 22831 24570
subst 22820 5423 6 25484 22818
mp 25480 25483 25485
mp 25453 25479 25486
= 7 16389
imp 25488 89
all 25489
imp 25490 89
imp 201 9695
imp 10607 25492
spec 15656 208 15657
spec 25493 16386 25494
mp 188 25495 2906
= 208 16386
spec 16381 16386 16382
subst 16390 16386 328 16388 16405
subst 16380 328 16386 25499 16414
mp 25497 25498 25500
mp 25491 25496 25501
mp 25449 25487 25502
mp 25436 25445 25503
intro 25504
gen 25505
gen 25506
mp 248 25431 25507
intro 25508
imp 132 89
= 236 235
= 235 14242
imp 25512 9744
imp 22792 25513
= 14242 236
imp 25515 1635
imp 1388 25516
all 25517
spec 241 5 2906
spec 25518 17 25519
spec 25514 1 25520
imp 24693 477
spec 221 17 2906
spec 25522 5 25523
mp 25510 25524 2906
mp 488 25521 25525
* 127 6
= 1 25527
refl 235
law 25529
subst 25528 235 236 2906 25530
mp 25511 25526 25531
subst 1647 5 17 25532 5091
mp 37 2906 25533
intro 25534
= 14242 235
imp 25536 15351
imp 147 25537
* 142 208
= 25539 236
imp 25540 6991
imp 6855 25541
all 25542
spec 241 17 2906
spec 25543 5 25544
spec 25538 1 25545
mp 132 25546 2906
mp 237 25547 2906
mp 37 2906 25548
intro 25549
mp 25510 25535 25550
intro 25551
dne 25552
intro 25553
gen 25554
gen 25555
gen 25556
mp 245 25509 25557
intro 25558
= 23998 0
= 142 143
= 1 5443
refl 6163
law 25563
subst 25562 6163 127 10083 25564
subst 25561 0 1 4568 25565
subst 12363 128 17 2906 25566
intro 25567
= 24564 0
= 21012 0
imp 25570 206
spec 233 64 2906
spec 25571 1 25572
+ 8529 5
= 25574 1
= 1 24702
mulS 1 5
law 25577
refl 23998
law 25579
subst 25576 23998 24564 25578 25580
subst 25575 23998 0 2906 25581
mp 25569 25573 25582
mp 206 25568 25583
intro 25584
+ 25527 23998
+ 25527 0
= 25586 25587
+ 1 24702
= 25589 16392
= 24702 0
imp 25590 25591
+ 1 24707
= 25593 13
= 24707 5
imp 25594 25595
all 25596
spec 46 23998 2906
spec 25597 0 25598
spec 25592 25527 25599
* 142 183
+ 25601 24702
= 25602 1
* 128 6
* 12127 183
= 25605 1
* 17 6
* 127 183
= 25608 1
+ 25601 0
= 1 25610
add0 25527
law 25612
refl 25587
law 25614
subst 25611 25587 25527 25613 25615
= 1 25601
refl 25527
law 25618
subst 25617 25527 25607 2906 25619
subst 25609 25527 25587 25616 25620
* 1 183
= 25605 25622
refl 25604
law 25624
subst 25623 128 17 2906 25625
subst 25606 25607 25587 25621 25626
+ 2487 127
+ 64 25628
+ 1 25629
= 1 25605
* 6154 5423
+ 5 142
* 25633 6146
= 25634 1
+ 1 64
+ 25636 25628
+ 23061 1
+ 5 21012
= 25638 25639
spec 22 64 20383
spec 25640 25628 25641
* 1 5423
* 127 5423
+ 25643 25644
* 5 6146
* 142 6146
+ 25646 25647
= 25648 1
+ 25636 25644
+ 23061 25647
= 25651 25638
= 25647 1
+ 127 2487
spec 11383 2487 11384
+ 21175 163
+ 9094 161
= 25657 1
+ 127 163
+ 142 161
= 25660 143
refl 25659
law 25662
subst 25661 163 2487 14271 25663
= 25657 23346
spec 53 127 2906
refl 25656
law 25667
subst 25665 21175 127 25666 25668
subst 25658 25659 25654 25664 25669
* 142 328
+ 9094 1006
= 25671 25672
spec 23131 51 23132
spec 25673 5 25674
subst 25653 25656 25654 25670 25675
subst 25653 25654 25628 25655 25676
refl 25650
law 25678
subst 25652 25644 25628 25677 25679
+ 1 25647
= 25648 25681
= 25646 1
+ 52 64
+ 20432 8529
+ 1 8529
= 25685 25686
refl 25684
law 25688
subst 25687 52 1 4581 25689
spec 20498 5 20499
subst 25683 25684 25636 25690 25691
refl 25645
law 25693
subst 25682 25643 25636 25692 25694
subst 25649 25650 25637 25680 25695
* 25633 1
+ 59 1006
= 25697 25698
spec 79 127 20509
spec 25699 5423 25700
subst 25635 25645 25637 25696 25701
subst 25635 25637 25630 25642 25702
* 6154 6
* 25633 183
= 25705 25697
refl 25704
law 25707
subst 25706 6 5423 22831 25708
spec 11383 1 11384
subst 25623 128 6154 25710 25625
subst 25606 25704 25632 25709 25711
subst 25606 25632 25630 25703 25712
subst 25631 25604 25630 25713 25625
+ 25628 25636
+ 2018 142
+ 25716 23061
= 25717 1
+ 64 127
+ 1 25719
+ 2487 25720
+ 8529 142
+ 5 25722
+ 2018 25723
= 25724 1
+ 2487 25719
+ 1 25726
+ 2018 25722
+ 5 25728
= 25729 8
+ 2018 21012
+ 8529 22269
= 25731 25732
spec 23238 64 23239
spec 25733 127 25734
refl 25727
law 25736
subst 25730 25726 25629 25735 25737
spec 23238 1 23239
spec 22271 25719 25739
subst 25725 25727 25630 25738 25740
+ 127 25636
+ 2487 25742
+ 142 23061
+ 2018 25744
= 25745 22269
= 25744 1
+ 127 64
+ 1 25748
+ 142 8529
+ 5 25750
= 25751 8
spec 11383 64 11384
refl 25749
law 25754
subst 25752 25748 25719 25753 25755
spec 15001 64 20786
subst 25747 25749 25720 25756 25757
refl 25743
law 25759
subst 25746 25742 25720 25758 25760
+ 25716 1
+ 2018 143
= 25762 25763
+ 901 5
+ 25765 1
= 25766 23234
all 25767
spec 23 2487 2906
spec 25768 127 25769
spec 25764 25636 25770
subst 25718 25743 25721 25761 25771
subst 25718 25721 25630 25741 25772
+ 25628 23998
+ 25716 24702
= 25775 25762
= 24702 1
= 24702 59
subst 25778 6 5423 22831 25580
subst 25777 25643 25636 25692 25779
refl 25774
law 25781
subst 25776 23998 25636 25780 25782
= 25602 25589
= 25601 1
= 25601 1006
subst 25786 6 5423 22831 25619
subst 25785 25644 25628 25677 25787
refl 25586
law 25789
subst 25784 25527 25628 25788 25790
subst 25603 25774 25715 25783 25791
subst 25603 25715 25630 25773 25792
subst 25603 25630 25604 25714 25793
subst 25603 25604 25587 25627 25794
mp 25588 25600 25795
mp 25560 25585 25796
mp 15351 2906 25797
intro 25798
gen 25799
mp 131 2906 25800
intro 25801
dne 25802
intro 25803
intro 25804
gen 25805
gen 25806
gen 25807
mp 242 25559 25808
intro 25809
+ 5 208
= 25811 0
= 208 0
imp 25812 25813
imp 232 25814
all 25815
= 16392 0
imp 25817 1493
ind 232
mp 25818 25819 7058
= 9 0
nz 8
law 25822
s 18
= 25824 1
+ 17 6
= 1 25826
addS 5 1
law 25828
refl 25811
law 25830
subst 25827 25811 9 25829 25831
subst 25825 25811 0 2906 25832
mp 25821 25823 25833
intro 25834
dne 25835
intro 25836
intro 25837
gen 25838
mp 25816 25820 25839
gen 25840
mp 234 25810 25841
intro 25842
spec 15656 1 15657
spec 9697 5 25844
spec 17422 1 17423
mp 123 25846 2906
mp 202 25847 2906
mp 201 25845 25848
mp 219 25849 2906
mp 18474 18475 25850
intro 25851
dne 25852
intro 25853
intro 25854
gen 25855
gen 25856
mp 230 25843 25857
intro 25858
mp 207 24313 2906
spec 325 1 2906
+ 322 5
= 25862 1
= 1 148
refl 150
law 25865
subst 25864 150 17 2906 25866
subst 1684 17 150 25867 4596
= 25862 143
+ 51 6154
+ 127 208
+ 142 6
= 1 25872
= 25872 1
+ 142 5423
= 25875 1
+ 51 12127
= 25877 328
refl 14997
law 25879
subst 25878 128 6154 25710 25880
+ 142 328
+ 51 143
= 25882 25883
spec 20778 51 20779
spec 25884 1 25885
subst 25876 14997 25870 25881 25886
= 25872 143
refl 25871
law 25889
subst 25888 208 328 16414 25890
subst 25874 14996 25870 25887 25891
subst 25873 25871 25870 25892 25890
+ 14969 1
+ 5399 5
= 25895 1
+ 5399 1
= 25897 25883
spec 22284 127 22285
spec 25898 1 25899
subst 25896 14997 25870 25881 25900
= 25862 13
refl 769
law 25903
subst 25902 412 14969 21335 25904
subst 25863 25894 25870 25901 25905
subst 25863 25870 25871 25893 25906
subst 25869 208 5 12737 25907
subst 25863 150 17 25868 25908
mp 9688 25861 25909
intro 25910
mp 327 2906 25911
intro 25912
gen 25913
mp 211 25860 25914
intro 25915
dne 25916
mp 9691 2906 25917
intro 25918
= 127 128
subst 25920 0 1 4568 14771
subst 3003 25 5 2906 25921
mp 37 2906 25922
intro 25923
dne 25924
mp 9691 2906 25925
intro 25926
mp 207 25919 25927
intro 25928
dne 25929
mp 9691 2906 25930
intro 25931
gen 25932
mp 122 2906 25933
intro 25934
dne 25935
intro 25936
intro 25937
gen 25938
gen 25939
mp 226 25859 25940
intro 25941
imp 201 89
= 8 183
imp 25944 89
all 25945
imp 25946 89
imp 25943 25947
all 25948
imp 221 25949
all 25950
imp 112 89
imp 25952 1657
all 25953
ind 221
mp 112 2906 6874
intro 25956
dne 25957
intro 25958
gen 25959
mp 25954 25955 25960
spec 190 1 2906
spec 189 17 25962
spec 25522 1 2906
imp 739 10570
spec 190 17 2906
spec 25965 1 25966
mp 136 25967 2906
subst 10546 208 5 12737 25968
mp 9691 2906 25969
intro 25970
mp 401 25964 25971
mp 393 25963 25972
subst 24689 208 5 12737 25973
mp 9595 2906 25974
intro 25975
gen 25976
mp 211 25860 25977
intro 25978
dne 25979
mp 25947 2906 25980
intro 25981
spec 112 6 2906
subst 24623 0 1 4568 25983
mp 25947 2906 25984
intro 25985
mp 207 25982 25986
intro 25987
dne 25988
intro 25989
gen 25990
intro 25991
gen 25992
mp 25951 25961 25993
mp 222 25942 25994
intro 25995
imp 25813 89
= 6 208
imp 25998 89
all 25999
imp 26000 89
imp 25997 26001
imp 213 26002
all 26003
= 0 208
imp 26005 89
all 26006
imp 26007 89
imp 1506 26008
ind 213
dne 13424
intro 26011
mp 26009 26010 26012
= 208 208
spec 25999 1 2906
refl 208
law 26016
mp 26014 26015 26017
intro 26018
intro 26019
intro 26020
gen 26021
mp 26004 26013 26022
mp 214 25996 26023
intro 26024
mp 201 25845 2906
spec 124 5 6692
subst 1647 5 1 2906 5091
mp 2663 26027 26028
mp 219 26026 26029
mp 18474 18475 26030
intro 26031
intro 26032
gen 26033
gen 26034
mp 205 26025 26035
intro 26036
nz 1
law 26038
= 25811 11299
+ 1 6
= 26041 16392
= 6 0
imp 26042 26043
+ 1 183
= 26045 13
= 183 5
imp 26046 26047
all 26048
spec 46 208 2906
spec 26049 0 26050
spec 26044 5 26051
= 25826 1
= 1 6161
refl 11299
law 26055
subst 26054 11299 5 11301 26056
subst 22802 5 11299 26057 2906
+ 17 5423
= 26059 1
+ 17 328
= 26061 22811
spec 20622 51 20623
spec 26062 1 26063
subst 26060 21786 22799 22809 26064
= 25826 25
subst 26066 208 328 16414 25831
subst 26053 21785 22799 26065 26067
subst 26053 22799 7 22836 26068
subst 26053 7 11299 26058 26069
mp 26040 26052 26070
mp 25813 26039 26071
mp 89 2906 26072
intro 26073
gen 26074
mp 194 2906 26075
intro 26076
dne 26077
intro 26078
gen 26079
mp 197 26037 26080
intro 26081
spec 10605 1 2906
+ 412 5
= 26084 208
= 1 150
refl 25
law 26087
subst 26086 25 5 2906 26088
subst 1647 5 25 26089 5091
= 26084 1
+ 51 42
s 25
s 150
= 1 26094
= 26094 1
+ 42 51
+ 11753 51
= 26098 1
+ 1 6146
spec 21787 17 21789
+ 1 6153
+ 5 6158
= 26103 8
refl 26102
law 26105
subst 26104 6153 6146 6157 26106
+ 11753 1
= 26108 20620
spec 22 17 20383
spec 26109 51 26110
subst 26099 26102 26100 26107 26111
subst 26099 26100 26092 26101 26112
s 42
= 1 26098
+ 42 0
s 26116
+ 11753 0
s 26118
= 26119 208
add0 42
law 26121
refl 26117
law 26123
subst 26120 26116 42 26122 26124
addS 42 0
law 26126
subst 26099 26117 26114 26125 26127
refl 26097
law 26129
subst 26115 26097 26114 26128 26130
= 26094 208
refl 26093
law 26133
subst 26132 25 42 11788 26134
subst 26096 26114 26097 26131 26135
subst 26096 26097 26092 26113 26136
subst 26095 26093 26092 26137 26134
+ 14969 5
= 26139 1
+ 51 150
= 26141 328
refl 22811
law 26143
subst 26142 25 42 11788 26144
= 25894 14997
spec 22284 17 22285
spec 26146 1 26147
subst 26140 22811 26092 26145 26148
= 26084 13
refl 184
law 26151
subst 26150 183 6146 6177 26152
subst 26091 22810 26092 26149 26153
subst 26091 26092 26093 26138 26154
subst 26085 25 5 26090 26155
mp 185 26083 26156
intro 26157
mp 10607 2906 26158
intro 26159
gen 26160
mp 122 2906 26161
intro 26162
dne 26163
intro 26164
gen 26165
gen 26166
mp 191 26082 26167
intro 26168
spec 145 1 2906
+ 128 5
= 26171 18
= 12261 128
= 12127 127
imp 26173 26174
= 17970 8
= 17969 5
imp 26176 26177
all 26178
spec 40 128 2906
spec 26179 17 26180
spec 26175 5 26181
+ 12127 17
= 26183 1
+ 1 11753
+ 148 5
= 1 26186
= 26186 1
+ 12046 5
= 26189 1
+ 5 6154
spec 32 127 20638
+ 17 12127
= 26193 25
refl 20620
law 26195
subst 26194 128 6154 25710 26196
+ 12046 1
+ 17 143
= 26198 26199
spec 20341 127 20342
spec 26200 1 26201
subst 26190 20620 26191 26197 26202
subst 26190 26191 26185 26192 26203
= 26186 13
refl 174
law 26206
subst 26205 150 11753 12071 26207
subst 26188 26108 26185 26204 26208
subst 26187 174 26185 26209 26207
+ 6154 5
+ 25633 17
= 26212 1
+ 1 150
+ 5 148
= 26215 8
refl 26214
law 26217
subst 26216 150 11753 12071 26218
+ 25633 1
= 26220 15000
spec 22 127 20383
spec 26221 5 26222
subst 26213 26214 26185 26219 26223
= 26183 42
refl 26171
law 26226
subst 26225 128 6154 25710 26227
subst 26184 26211 26185 26224 26228
subst 26184 26185 174 26210 26229
subst 26184 174 18 2906 26230
mp 26172 26182 26231
mp 129 26170 26232
intro 26233
mp 147 2906 26234
intro 26235
gen 26236
mp 177 2906 26237
intro 26238
dne 26239
intro 26240
gen 26241
gen 26242
gen 26243
mp 182 26169 26244
intro 26245
= 25140 161
imp 26247 89
all 26248
imp 26249 89
= 25152 1214
imp 26251 89
all 26252
imp 26253 89
+ 2487 1006
+ 1214 26255
= 26256 161
spec 26252 26255 2906
+ 2018 64
+ 5761 26259
= 26260 1150
= 1 7737
refl 584
law 26263
subst 26262 584 142 2906 26264
subst 4257 142 584 26265 4259
* 7737 5
+ 2018 26267
+ 5761 26268
* 7737 1
= 26269 26270
= 1 12127
refl 128
law 26273
subst 26272 128 17 2906 26274
subst 1684 17 128 26275 4596
= 26269 1
+ 2487 901
+ 7162 26278
+ 64 26279
* 584 128
* 7737 12127
= 1 26282
= 26282 1
+ 5 285
* 26285 6154
+ 17 621
* 26287 25633
= 26288 1
+ 64 2487
+ 7162 901
+ 26290 26291
+ 8529 2018
+ 1049 6471
+ 26293 26294
= 26295 1
+ 2487 26291
+ 64 26297
+ 2018 26294
+ 8529 26299
= 26300 21012
+ 2018 20312
+ 1049 22269
= 26302 26303
spec 23238 7162 23239
spec 26304 901 26305
refl 26298
law 26307
subst 26301 26297 26279 26306 26308
+ 26293 1
= 26310 25732
spec 21122 2487 21123
spec 26311 26291 26312
subst 26296 26298 26280 26309 26313
* 5 6154
* 285 6154
+ 26315 26316
* 17 25633
* 621 25633
+ 26318 26319
= 26320 1
+ 26290 26316
+ 26293 26319
= 26323 26310
= 26319 1
+ 1342 1214
+ 9362 5761
= 26327 1
+ 7162 1214
+ 1049 5761
= 26330 20312
spec 20847 127 20848
refl 26329
law 26333
subst 26331 1214 901 26332 26334
+ 1 5761
= 26327 26336
refl 26326
law 26338
subst 26337 1342 7162 20849 26339
subst 26328 26329 26291 26335 26340
* 621 8
+ 9362 1579
= 26342 26343
spec 12544 1 12545
spec 26344 127 26345
subst 26325 26326 26291 26341 26346
refl 26322
law 26348
subst 26324 26316 26291 26347 26349
+ 1 26319
= 26320 26351
= 26318 1
+ 59 2487
+ 69 2018
= 26355 23083
refl 26354
law 26357
subst 26356 59 64 8542 26358
spec 20448 1 20449
spec 72 127 26360
subst 26353 26354 26290 26359 26361
refl 26317
law 26363
subst 26352 26315 26290 26362 26364
subst 26321 26322 26292 26350 26365
* 26287 1
+ 70 1579
= 26367 26368
* 150 1
+ 370 59
= 26370 26371
all 26372
spec 80 5 2906
spec 26373 285 26374
spec 26369 6154 26375
subst 26289 26317 26292 26366 26376
subst 26289 26292 26280 26314 26377
* 26285 128
* 26287 12127
= 26380 26367
refl 26379
law 26382
subst 26381 128 6154 25710 26383
* 1 12127
= 26282 26385
spec 5406 5 5407
refl 26281
law 26388
subst 26386 584 26285 26387 26389
subst 26284 26379 26286 26384 26390
subst 26284 26286 26280 26378 26391
subst 26283 26281 26280 26392 26389
+ 7162 2487
+ 64 26394
+ 901 26395
+ 1049 2018
+ 8529 26397
+ 6471 26398
= 26399 1
+ 901 26394
+ 64 26401
+ 6471 26397
+ 8529 26403
= 26404 21012
= 26403 1
+ 901 2487
+ 7162 26407
+ 6471 2018
+ 1049 26409
= 26410 20312
+ 6471 1
+ 1 6471
= 26412 26413
spec 15 901 2906
spec 26414 2487 26415
refl 26408
law 26417
subst 26411 26407 26278 26416 26418
+ 6471 20312
+ 1049 26412
= 26420 26421
+ 9313 8
+ 9313 1
+ 5 26424
= 26423 26425
all 26426
spec 34 901 2906
spec 26427 7162 26428
spec 26422 2487 26429
subst 26406 26408 26279 26419 26430
refl 26402
law 26432
subst 26405 26401 26279 26431 26433
+ 6471 21012
+ 8529 26412
= 26435 26436
spec 26427 64 26428
spec 26437 26394 26438
subst 26400 26402 26280 26434 26439
* 584 1
+ 2487 26441
+ 901 26442
+ 6471 26268
= 26444 26412
= 26268 1
+ 64 7162
+ 2487 26447
+ 8529 1049
+ 2018 26449
= 26450 1
+ 2487 7162
+ 64 26452
+ 2018 1049
+ 8529 26454
= 26455 21012
spec 23084 7162 23085
refl 26453
law 26458
subst 26456 26452 26394 26457 26459
spec 25733 7162 25734
subst 26451 26453 26395 26460 26461
= 26268 22269
= 26267 1
* 26285 1
* 26287 5
= 26466 1
+ 59 1342
+ 69 9362
= 26469 1
+ 64 1342
+ 8529 9362
= 26472 21012
refl 26471
law 26474
subst 26473 1342 7162 20849 26475
= 26469 12513
refl 26468
law 26478
subst 26477 59 64 8542 26479
subst 26470 26471 26447 26476 26480
spec 26369 1 26375
subst 26467 26468 26447 26481 26482
= 26267 64
refl 26441
law 26485
subst 26484 584 26285 26387 26486
subst 26464 26465 26447 26483 26487
refl 26442
law 26489
subst 26463 26441 26447 26488 26490
subst 26446 26448 26395 26462 26491
refl 26443
law 26493
subst 26445 26442 26395 26492 26494
+ 1 26268
= 26269 26496
+ 1214 26442
refl 26498
law 26499
subst 26497 1214 901 26332 26500
subst 26277 26443 26396 26495 26501
subst 26277 26396 26280 26440 26502
subst 26277 26280 26281 26393 26503
subst 26271 128 17 26276 26504
subst 26261 584 142 26266 26505
mp 26257 26258 26506
intro 26507
mp 26254 2906 26508
intro 26509
gen 26510
mp 131 2906 26511
intro 26512
dne 26513
mp 26250 2906 26514
intro 26515
gen 26516
mp 146 2906 26517
intro 26518
dne 26519
intro 26520
intro 26521
gen 26522
gen 26523
gen 26524
gen 26525
mp 173 26246 26526
intro 26527
+ 14961 1
= 26529 148
imp 26530 89
all 26531
imp 26532 89
+ 1217 1
= 26534 14961
imp 26535 89
all 26536
imp 26537 89
+ 14961 8
= 26539 148
spec 26536 8 2906
+ 1217 18
= 26542 6154
+ 7737 1
= 26542 26544
= 26542 1
+ 5 14992
+ 1 26547
+ 584 128
+ 7737 12127
= 1 26550
= 26550 1
+ 26285 6154
+ 26287 25633
= 26554 1
+ 1 14992
+ 5 26556
spec 32 14992 20638
+ 285 6154
+ 5 26559
+ 621 25633
+ 17 26561
= 26562 25
= 26561 1
+ 1 14961
+ 5 1217
= 26566 8
spec 5406 127 5407
refl 26565
law 26569
subst 26567 14961 14992 26568 26570
+ 628 8
+ 5 2122
= 26572 26573
all 26574
spec 34 285 2906
spec 26575 1 26576
spec 11744 127 26577
subst 26564 26565 26556 26571 26578
refl 26560
law 26580
subst 26563 26559 26556 26579 26581
+ 26287 1
+ 17 1528
= 26583 26584
spec 20341 285 20342
spec 26585 6154 26586
subst 26555 26560 26557 26582 26587
subst 26555 26557 26548 26558 26588
+ 26285 128
+ 26287 12127
= 26591 26583
refl 26590
law 26593
subst 26592 128 6154 25710 26594
+ 1 12127
= 26550 26596
refl 26549
law 26598
subst 26597 584 26285 26387 26599
subst 26552 26590 26553 26595 26600
subst 26552 26553 26548 26589 26601
subst 26551 26549 26548 26602 26599
+ 14992 13
+ 142 621
+ 26605 12198
= 26606 1
+ 1 26285
+ 127 26608
+ 5 26287
+ 142 26610
= 26611 1
+ 127 26285
+ 1 26613
+ 142 26287
+ 5 26615
= 26616 8
+ 142 25
= 26618 26199
spec 20778 5 20779
spec 26619 285 26620
refl 26614
law 26622
subst 26617 26613 26547 26621 26623
spec 15001 26285 20786
subst 26612 26614 26548 26624 26625
+ 285 13
+ 127 26627
+ 621 12198
+ 142 26629
= 26630 143
= 26629 1
+ 1 584
+ 5 7737
= 26634 8
refl 26633
law 26636
subst 26635 584 26285 26387 26637
spec 11744 5 26577
subst 26632 26633 26608 26638 26639
refl 26628
law 26641
subst 26631 26627 26608 26640 26642
+ 26605 1
+ 142 1528
= 26644 26645
= 12271 20775
all 26647
spec 23 127 2906
spec 26648 285 26649
spec 26646 13 26650
subst 26607 26628 26609 26643 26651
subst 26607 26609 26548 26626 26652
+ 14992 8
+ 26605 18
= 26655 26644
refl 26654
law 26657
subst 26656 8 13 12224 26658
+ 1 18
= 26542 26660
refl 26539
law 26662
subst 26661 14961 14992 26568 26663
subst 26546 26654 26604 26659 26664
subst 26546 26604 26548 26653 26665
subst 26546 26548 26549 26603 26666
subst 26545 128 17 26276 26667
subst 26543 584 142 26266 26668
mp 26540 26541 26669
intro 26670
mp 26538 2906 26671
intro 26672
gen 26673
mp 131 2906 26674
intro 26675
dne 26676
mp 26533 2906 26677
intro 26678
gen 26679
mp 146 2906 26680
intro 26681
dne 26682
intro 26683
intro 26684
gen 26685
gen 26686
gen 26687
gen 26688
mp 160 26528 26689
intro 26690
= 14999 17
spec 10588 8 2906
+ 285 18
= 26694 1
= 26694 13
= 1 17969
subst 26697 12127 127 2906 18087
subst 4307 127 12127 26698 4309
+ 1 25633
+ 17969 5
= 1 26701
= 26701 1
+ 18251 5
= 26704 1
+ 5 10715
spec 32 142 20638
+ 17 584
= 26708 25
spec 5437 1 5438
refl 15000
law 26711
subst 26709 143 10715 26710 26712
+ 18251 1
+ 17 1403
= 26714 26715
spec 20341 142 20342
spec 26716 1 26717
subst 26705 15000 26706 26713 26718
subst 26705 26706 26700 26707 26719
= 26701 13
spec 5437 5 5438
refl 12261
law 26723
subst 26721 12127 25633 26722 26724
subst 26703 26220 26700 26720 26725
subst 26702 12261 26700 26726 26724
+ 142 13
+ 285 12198
= 26729 1
+ 5 17969
= 26731 8
refl 26596
law 26733
subst 26732 12127 25633 26722 26734
spec 11745 1 11746
spec 20777 5 26736
subst 26730 26596 26700 26735 26737
= 26694 1403
refl 14999
law 26740
subst 26739 8 13 12224 26741
subst 26695 26728 26700 26738 26742
subst 26695 26700 12261 26727 26743
subst 26696 12127 127 26699 26744
subst 26695 128 17 26276 26745
mp 26692 26693 26746
intro 26747
mp 10590 2906 26748
intro 26749
gen 26750
mp 131 2906 26751
intro 26752
dne 26753
mp 1388 2906 26754
intro 26755
gen 26756
mp 131 2906 26757
intro 26758
dne 26759
intro 26760
intro 26761
gen 26762
gen 26763
gen 26764
mp 141 26691 26765
intro 26766
= 11299 1
spec 121 0 2906
= 6161 1
subst 26770 5 1 2906 11301
mp 26768 26769 26771
intro 26772
intro 26773
gen 26774
gen 26775
mp 126 26767 26776
intro 26777
= 16386 208
spec 115 51 2906
= 1 6
subst 26781 208 328 16414 26017
subst 16391 328 208 26782 16388
mp 26779 26780 26783
intro 26784
gen 26785
mp 118 26778 26786
intro 26787
spec 110 1 2906
mp 3 26789 10280
intro 26790
gen 26791
mp 113 26788 26792
intro 26793
= 16392 1
spec 105 0 2906
mp 26795 26796 16397
intro 26797
gen 26798
mp 108 26794 26799
intro 26800
= 6150 0
spec 100 0 2906
mp 26802 26803 6389
intro 26804
gen 26805
mp 103 26801 26806
intro 26807
spec 95 1 2906
mp 56 26809 16330
intro 26810
gen 26811
mp 98 26808 26812
intro 26813
spec 90 51 2906
mp 53 26815 4581
intro 26816
gen 26817
mp 93 26814 26818
intro 26819
* 69 208
* 17 236
= 26821 26822
imp 84 26823
all 26824
* 59 0
* 5 6150
= 26826 26827
ind 84
* 69 0
= 26830 1
= 6889 70
= 1 2501
refl 6150
law 26834
subst 26833 6150 0 6389 26835
refl 2501
law 26837
subst 26832 0 6150 26836 26838
= 1 6889
mul0 5
law 26841
subst 26840 2501 0 26842 26838
subst 4180 2501 26827 26839 26843
mul0 59
law 26845
subst 26831 0 26827 26844 26846
mp 26828 26829 26847
* 462 6
= 26849 1
+ 82 69
* 462 5
+ 26852 462
= 26853 1
+ 83 69
+ 23479 462
= 26856 1
+ 59 5
* 17 26858
+ 69 17
* 127 26860
= 26861 370
= 1 25607
mulS 5 1
law 26864
refl 236
law 26866
subst 26863 236 26858 26865 26867
refl 26859
law 26869
subst 26862 26858 236 26868 26870
= 1 26861
* 127 1670
+ 23479 370
= 26873 26874
spec 21187 59 21188
spec 26875 5 26876
subst 26872 26859 26855 26877 26870
subst 26857 26859 26822 26871 26878
= 26853 22611
refl 26851
law 26881
subst 26880 82 83 2906 26882
subst 26854 26855 26822 26879 26883
mulS 69 1
law 26885
subst 26850 26851 26822 26884 26886
intro 26887
gen 26888
mp 26825 26848 26889
gen 26890
gen 26891
mp 87 26820 26892
intro 26893
* 2221 5
= 26895 1
* 1 18
* 5 2221
= 26898 1
+ 1438 64
+ 2487 8529
= 26901 1
+ 70 64
+ 163 8529
= 26904 6833
spec 66 1 2906
spec 65 5 26906
refl 26903
law 26908
subst 26905 64 59 26907 26909
= 26901 25686
spec 65 17 26906
refl 26900
law 26913
subst 26911 1438 70 26912 26914
subst 26902 26903 77 26910 26915
* 5 128
+ 2487 59
= 26917 26918
spec 73 17 20484
spec 26919 5 26920
subst 26899 26900 77 26916 26921
* 2221 1
* 1 2221
= 26923 26924
spec 66 18 2906
spec 26925 1 26926
subst 26896 26897 77 26922 26927
gen 26928
gen 26929
gen 26930
mp 81 26894 26931
intro 26932
* 17 25811
+ 69 235
= 26934 26935
imp 72 26936
all 26937
* 5 16392
+ 59 2501
= 26939 26940
ind 72
* 17 11299
= 26943 1
= 69 1
+ 59 0
+ 69 0
= 26947 1670
refl 26946
law 26949
subst 26948 0 2501 26843 26950
= 1 26947
add0 59
law 26953
subst 26952 26946 59 26954 26950
subst 26945 26946 26940 26951 26955
= 26943 70
refl 26939
law 26958
subst 26957 16392 1 16397 26959
subst 26944 59 26940 26956 26960
mp 26941 26942 26961
* 127 25826
= 26963 1
* 17 9
* 127 25824
= 26966 1
+ 68 17
* 127 18
+ 26969 127
= 26970 1
+ 71 17
+ 462 163
+ 26973 127
= 26974 1
+ 70 17
+ 69 26976
+ 163 127
+ 462 26978
= 26979 1864
mulS 17 1
law 26981
subst 25528 235 26976 26982 25530
refl 26977
law 26984
subst 26980 26976 235 26983 26985
+ 26973 1
+ 462 6833
= 26987 26988
+ 10332 1
+ 1895 8
= 26990 26991
all 26992
spec 23 69 2906
spec 26993 70 26994
spec 26989 17 26995
subst 26975 26977 26935 26986 26996
= 26970 6154
refl 26968
law 26999
subst 26998 68 71 2906 27000
subst 26971 26972 26935 26997 27001
mulS 17 8
law 27003
subst 26967 26968 26935 27002 27004
= 26963 370
refl 26934
law 27007
subst 27006 25811 9 25829 27008
subst 26964 26965 26935 27005 27009
intro 27010
gen 27011
mp 26938 26962 27012
gen 27013
gen 27014
mp 75 26933 27015
intro 27016
= 236 24331
imp 65 27018
all 27019
= 6150 48
ind 65
= 2501 1
subst 6818 48 0 6816 6820
subst 27023 0 48 27024 6389
mp 27021 27022 27025
= 25607 1
= 26860 1
+ 64 5
* 6 17
= 1 27030
spec 62 1 2906
spec 61 5 27032
refl 24331
law 27034
subst 27031 24331 27029 27033 27035
= 26860 42
refl 26858
law 27038
subst 27037 59 64 2906 27039
subst 27028 27029 24331 27036 27040
subst 27027 26858 24331 27041 26865
intro 27042
gen 27043
mp 27020 27026 27044
gen 27045
mp 67 27017 27046
intro 27047
* 6 208
+ 236 208
= 27049 27050
imp 61 27051
all 27052
+ 6150 0
= 24449 27054
ind 61
= 24453 1
+ 2501 0
= 1 27058
add0 6150
law 27060
refl 27054
law 27062
subst 27059 27054 6150 27061 27063
subst 4180 6150 27054 27064 26836
subst 27057 0 27054 27065 24457
mp 27055 27056 27066
* 183 6
= 27068 1
+ 10620 183
= 27070 1
+ 60 6
+ 69 5
+ 27073 183
= 27074 1
+ 60 5
s 27076
+ 27073 17
s 27078
= 27079 1
+ 26858 1
s 27081
+ 26860 5
s 27083
= 27084 1
+ 26858 208
+ 26860 6
= 27087 26041
refl 27086
law 27089
subst 27088 26858 236 26868 27090
= 1 27087
addS 26858 1
law 27093
subst 27092 27086 27082 27094 27090
subst 27085 27086 27050 27091 27095
= 27079 208
+ 27073 1
+ 1670 5
= 27098 27099
+ 554 1
+ 1864 5
= 27101 27102
all 27103
spec 29 59 2906
spec 27104 1 27105
spec 27100 5 27106
refl 27077
law 27108
subst 27097 27076 27081 27107 27109
subst 27080 27082 27050 27096 27110
addS 60 5
law 27112
subst 27075 27077 27050 27111 27113
= 27070 26045
subst 27115 58 60 2906 24577
subst 27071 27072 27050 27114 27116
mulS 6 1
law 27118
subst 27069 24575 27050 27117 27119
intro 27120
gen 27121
mp 27053 27067 27122
gen 27123
mp 63 27048 27124
intro 27125
* 51 208
= 27127 208
imp 56 27128
all 27129
* 51 0
= 27131 0
ind 56
mul0 51
law 27134
mp 27132 27133 27135
* 51 6
= 27137 1
+ 55 51
+ 251 51
= 27140 1
+ 55 0
s 27142
+ 251 0
s 27144
= 27145 1
subst 16407 55 1 2906 16409
= 27145 208
add0 55
law 27149
refl 27143
law 27151
subst 27148 27142 55 27150 27152
subst 27146 16376 208 27147 27153
addS 55 0
law 27155
subst 27141 27143 208 27154 27156
mulS 51 1
law 27158
subst 27138 27139 208 27157 27159
intro 27160
gen 27161
mp 27130 27136 27162
mp 57 27126 27163
intro 27164
= 20432 1
+ 6150 1
+ 2501 5
= 27168 1
= 27168 13
refl 27167
law 27171
subst 27170 6150 0 6389 27172
subst 27169 2 1 10280 27173
mulS 1 0
law 27175
subst 27166 27167 1 27174 27176
gen 27177
mp 54 27165 27178
intro 27179
* 0 208
= 27181 0
imp 49 27182
all 27183
* 0 0
= 27185 0
ind 49
mul0 0
law 27188
mp 27186 27187 27189
* 0 6
= 27191 1
+ 48 0
+ 6817 0
= 27194 1
add0 48
law 27196
subst 27195 48 0 2906 27197
mulS 0 1
law 27199
subst 27192 27193 0 27198 27200
intro 27201
gen 27202
mp 27184 27190 27203
mp 50 27180 27204
intro 27205
= 128 25
imp 27207 15351
= 143 8
imp 27209 6991
all 27210
spec 40 17 2906
spec 27211 5 27212
spec 27208 1 27213
= 150 1
= 11753 1
spec 14 5 16387
subst 27216 13 8 27217 2906
subst 27215 42 8 27218 11788
mp 36 27214 27219
intro 27220
gen 27221
gen 27222
gen 27223
mp 47 27206 27224
intro 27225
+ 17 208
= 27227 25811
imp 27228 37
imp 38 27229
all 27230
= 11299 16392
imp 27232 119
ind 38
subst 26770 16392 1 16397 2906
subst 1910 11299 1 27235 26057
intro 27236
mp 27233 27234 27237
= 26093 9
inj 25 8
law 27240
+ 127 6
= 27242 1
subst 27243 25811 9 25829 2906
= 1 27242
addS 17 1
law 27246
refl 27227
law 27248
subst 27245 27227 26093 27247 27249
subst 26096 27227 9 27244 27250
mp 27239 27241 27251
mp 36 2906 27252
intro 27253
intro 27254
gen 27255
mp 27231 27238 27256
gen 27257
gen 27258
mp 41 27226 27259
intro 27260
+ 127 18
= 27262 1
+ 2221 5
= 27264 1
+ 12198 1
+ 12320 1
= 27267 21039
spec 20341 17 20342
spec 27268 1 27269
= 27264 13
spec 6155 5 6156
refl 19
law 27273
subst 27271 18 12198 27272 27274
subst 27265 27266 31 27270 27275
= 1 27264
+ 2221 1
= 27278 21038
spec 15016 5 15017
spec 27279 1 27280
subst 27277 19 20 27281 27274
subst 27263 19 31 27276 27282
gen 27283
gen 27284
gen 27285
mp 35 27261 27286
intro 27287
+ 17 13
+ 150 17
= 1 27290
spec 15016 1 15017
spec 20340 5 27292
refl 26
law 27294
subst 27291 26 27289 27293 27295
= 27262 128
refl 20
law 27298
subst 27297 8 13 12224 27299
subst 27263 27289 26 27296 27300
subst 27265 20 26 27301 27281
gen 27302
gen 27303
gen 27304
mp 30 27288 27305
intro 27306
+ 18 208
+ 17 25811
= 27308 27309
imp 21 27310
all 27311
+ 8 0
+ 5 16392
= 27313 27314
ind 21
+ 18 0
= 27317 1
= 18 25
= 1 11299
refl 16392
law 27321
subst 27320 16392 1 16397 27322
subst 27319 1 16392 27323 3573
add0 8
law 27325
subst 27318 8 27314 27324 27326
mp 27315 27316 27327
+ 2221 6
= 27329 1
s 19
s 27264
= 27332 1
s 20
s 27262
= 27335 1
+ 17 9
+ 127 25824
= 27338 128
refl 27337
law 27340
subst 27339 9 25811 25832 27341
= 1 27338
addS 17 8
law 27344
subst 27343 27337 27334 27345 27341
subst 27336 27337 27309 27342 27346
= 27332 208
refl 27331
law 27349
subst 27348 19 20 2906 27350
subst 27333 27334 27309 27347 27351
addS 18 1
law 27353
subst 27330 27331 27309 27352 27354
intro 27355
gen 27356
mp 27312 27328 27357
gen 27358
gen 27359
mp 24 27307 27360
intro 27361
= 25811 22794
imp 14 27363
all 27364
= 16392 2
ind 14
= 1 3005
subst 27368 2 1 10280 3314
subst 26768 1 2 27369 16397
mp 27366 27367 27370
s 13
= 1 22797
spec 11 1 2906
spec 10 5 27374
subst 27373 22794 27372 27375 22842
= 25824 208
refl 9
law 27378
subst 27377 8 13 2906 27379
subst 25825 27372 22794 27376 27380
subst 26053 9 22794 27381 25829
intro 27382
gen 27383
mp 27365 27371 27384
gen 27385
mp 16 27362 27386
intro 27387
+ 6 208
s 25811
= 27389 27390
imp 10 27391
all 27392
+ 208 0
= 27394 16393
ind 10
+ 6 0
= 27397 1
subst 25998 1 16392 27323 26017
add0 208
law 27400
subst 27398 208 16393 27399 27401
mp 27395 27396 27402
+ 183 6
= 27404 1
s 7
s 22800
= 27407 1
s 9
s 25824
= 27410 208
refl 27409
law 27412
subst 27411 9 25811 25832 27413
= 27407 208
refl 27406
law 27416
subst 27415 7 9 2906 27417
subst 27408 27409 27390 27414 27418
addS 6 1
law 27420
subst 27405 27406 27390 27419 27421
intro 27422
gen 27423
mp 27393 27403 27424
gen 27425
mp 12 27388 27426
intro 27427
+ 0 208
= 27429 208
imp 3 27430
all 27431
+ 0 0
= 27433 0
ind 3
add0 0
law 27436
mp 27434 27435 27437
+ 0 6
= 27439 1
s 2
s 3005
= 27442 208
refl 27441
law 27444
subst 27443 2 1 2906 27445
addS 0 1
law 27447
subst 27440 27441 208 27446 27448
intro 27449
gen 27450
mp 27432 27438 27451
mp 4 27428 27452"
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
noncomputable def part10 := take Peanis.Theory.pa part9.rest 8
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
noncomputable def part16 := take Peanis.Theory.pa part15.rest 13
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
    (link Peanis.Theory.pa target part9.rest 8 result10
    (link Peanis.Theory.pa target part10.rest 11 result11
    (link Peanis.Theory.pa target part11.rest 9 result12
    (link Peanis.Theory.pa target part12.rest 6 result13
    (link Peanis.Theory.pa target part13.rest 12 result14
    (link Peanis.Theory.pa target part14.rest 8 result15
    (link Peanis.Theory.pa target part15.rest 13 result16 bodyOk)))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n0)))) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1)))) → False)) → False) → (((n1 = n0) → False) → (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n2) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n3) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, ((((((∀ n8 : Nat, (((n1 + n8) = (Nat.succ 0)) → False)) → False) → (n6 = 0)) → ((((((n4 * n5) = 0) → (n6 = 0)) → (((((∀ n8 : Nat, (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n6) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 * n1)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n6) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n6) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n8 * n7) = (n4 * n5)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n1) → False)) → False) → ((((n4 * n5) = 0) → False) → (((∀ n8 : Nat, (((n1 * n8) = n7) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n6 = n3)))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n0))))) → (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n1)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1))))) → (((n1 = n0) → False) → (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n2)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4)))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n3)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n5)))))))) → ((∃ n7 : Nat, (((∃ n8 : Nat, ((n1 + n8) = (Nat.succ 0))) → (n6 = 0)) ∧ ((((n4 * n5) = 0) → (n6 = 0)) ∧ ((∃ n8 : Nat, ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n6)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 * n1)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n1))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n6) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n6) * n10))) + n8)))))))) ∧ ((n8 * n7) = (n4 * n5)))) ∧ ((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n1)) → ((((n4 * n5) = 0) → False) → ((∃ n8 : Nat, ((n1 * n8) = n7)) → False))))))) → (n6 = n3)))))))))))))) :=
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
