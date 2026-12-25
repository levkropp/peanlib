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
= 27 43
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
+ 140 3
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
v n13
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
= 4 140
imp 268 7
all 269
imp 270 7
imp 204 7
* 140 3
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
imp 292 20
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
imp 207 123
imp 1039 2396
all 2397
all 2398
= 48 5
imp 2400 89
all 2401
imp 2402 89
imp 2403 206
all 2404
imp 397 119
imp 1039 2406
all 2407
all 2408
imp 2049 1092
all 2410
imp 206 940
= 52 5
imp 2413 89
imp 1149 2414
imp 2415 89
imp 2416 89
all 2417
imp 2418 89
= 370 51
imp 2420 89
all 2421
imp 2422 89
imp 2423 89
imp 207 2424
imp 1505 2425
imp 2426 89
imp 2419 2427
imp 2428 89
imp 2429 89
imp 2412 2430
imp 2431 89
imp 2432 89
imp 1492 2433
imp 2434 89
imp 892 2435
imp 1505 2436
all 2437
all 2438
all 2439
= 250 17
imp 2441 89
all 2442
imp 2443 89
imp 1407 940
imp 1339 995
imp 2446 89
imp 2447 89
all 2448
imp 2449 89
imp 1005 1347
imp 1308 2451
imp 2452 89
imp 2450 2453
imp 2454 89
imp 2455 89
imp 943 2456
imp 2457 89
imp 2458 89
imp 2445 2459
imp 2460 89
imp 2461 89
all 2462
imp 2463 89
imp 2464 1647
imp 1185 2465
all 2466
all 2467
imp 2444 2468
all 2469
all 2470
imp 1039 89
imp 1025 206
all 2473
imp 2472 2474
all 2475
all 2476
= 25 51
imp 2478 89
all 2479
imp 2480 89
imp 2481 2474
all 2482
all 2483
= 51 0
imp 2485 940
= 64 51
imp 2487 89
imp 1149 2488
imp 2489 89
imp 2490 89
all 2491
imp 2492 89
imp 2485 89
imp 2494 1507
imp 1505 2495
imp 2496 89
imp 2493 2497
imp 2498 89
imp 2499 89
imp 2486 2500
imp 2501 89
imp 2502 89
imp 1492 2503
imp 2504 89
imp 2505 89
all 2506
imp 2507 89
imp 2508 206
all 2509
all 2510
= 184 1355
imp 2512 89
all 2513
imp 2514 89
imp 2515 1135
all 2516
all 2517
s 667
* 2519 5
s 2520
= 769 2521
imp 2522 89
all 2523
imp 2524 89
* 1 2521
+ 2526 127
= 17 2527
imp 2528 89
all 2529
imp 2530 89
imp 2531 89
imp 2525 2532
imp 2533 89
imp 2534 89
imp 2518 2535
imp 2536 89
imp 2537 89
imp 265 2538
imp 2539 89
imp 2540 89
all 2541
imp 2542 89
imp 2543 89
all 2544
imp 2545 89
* 5 127
= 1 2547
imp 2546 2548
imp 1185 2549
all 2550
all 2551
all 2552
all 2553
imp 1518 89
all 2555
imp 2556 89
imp 2557 206
all 2558
all 2559
* 5 0
s 2561
+ 2562 1
= 2563 291
imp 2564 89
all 2565
imp 2566 89
+ 296 2561
= 142 2568
imp 2569 89
all 2570
imp 2571 89
imp 2572 89
imp 2567 2573
imp 2574 89
imp 284 2575
imp 897 2576
all 2577
all 2578
imp 2579 1108
imp 2580 89
imp 2581 89
imp 265 2582
imp 2583 89
imp 2584 89
all 2585
imp 2586 89
imp 2587 89
all 2588
imp 2589 89
imp 2590 206
all 2591
all 2592
imp 966 1174
imp 2594 89
imp 2595 89
imp 265 2596
imp 2597 89
imp 2598 89
all 2599
imp 2600 89
imp 2601 89
all 2602
imp 2603 89
imp 2361 995
imp 2605 89
imp 2606 89
all 2607
imp 2608 89
imp 1005 2209
imp 2108 2610
imp 2611 89
imp 2609 2612
imp 2613 89
imp 2614 89
imp 943 2615
imp 2616 89
imp 2617 89
imp 2347 2618
imp 2619 89
imp 2620 89
all 2621
imp 2622 89
= 1 2023
imp 2623 2624
imp 2604 2625
all 2626
all 2627
all 2628
imp 1025 2629
imp 2096 2630
all 2631
all 2632
all 2633
+ 667 1
= 2635 1261
imp 2636 89
all 2637
imp 2638 89
+ 1266 285
= 17 2640
imp 2641 89
all 2642
imp 2643 89
imp 2644 89
imp 2639 2645
imp 2646 89
imp 2647 89
imp 1259 2648
imp 2649 89
imp 2650 89
imp 265 2651
imp 2652 89
imp 2653 89
all 2654
imp 2655 89
imp 2656 89
all 2657
imp 2658 89
= 64 142
imp 2660 89
imp 2199 2661
imp 2662 89
imp 2663 89
all 2664
imp 2665 89
imp 1446 2209
imp 2108 2667
imp 2668 89
imp 2666 2669
imp 2670 89
imp 2671 89
imp 1410 2672
imp 2673 89
imp 2674 89
imp 2184 2675
imp 2676 89
imp 2677 89
all 2678
imp 2679 89
imp 2120 940
imp 2361 2327
imp 2682 89
imp 2683 89
all 2684
imp 2685 89
imp 2686 2335
imp 2687 89
imp 2688 89
imp 2681 2689
imp 2690 89
imp 2691 89
imp 2347 2692
imp 2693 89
imp 2694 89
all 2695
imp 2696 89
= 5 370
imp 2697 2698
imp 2680 2699
imp 2659 2700
all 2701
all 2702
all 2703
imp 2096 2704
all 2705
all 2706
all 2707
imp 2090 1647
imp 525 2709
all 2710
imp 2711 89
imp 2444 2712
imp 2713 89
= 250 5
imp 2715 89
all 2716
imp 2717 89
= 1 5
imp 2090 2719
imp 397 2720
all 2721
imp 2722 89
imp 2718 2723
imp 2724 89
imp 1039 119
imp 2036 89
imp 2726 2727
imp 2728 89
imp 2725 2729
imp 2714 2730
all 2731
all 2732
imp 202 2474
imp 2725 2734
imp 2714 2735
all 2736
all 2737
imp 37 89
imp 1611 995
imp 2740 89
imp 2741 89
all 2742
imp 2743 89
imp 1005 1623
imp 1577 2745
imp 2746 89
imp 2744 2747
imp 2748 89
imp 2749 89
imp 943 2750
imp 2751 89
imp 2752 89
imp 1596 2753
imp 2754 89
imp 2755 89
all 2756
imp 2757 89
imp 2758 206
imp 1185 2759
all 2760
all 2761
imp 2739 2762
imp 2714 2763
imp 2096 2764
all 2765
all 2766
all 2767
+ 827 1
= 2769 51
imp 2770 89
all 2771
imp 2772 89
imp 2773 940
v n14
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
= 250 827
imp 2811 89
all 2812
imp 2813 89
* 827 1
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
+ 1309 1
= 2837 51
imp 2838 89
all 2839
imp 2840 89
imp 2841 940
v n15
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
= 250 1309
imp 2879 89
all 2880
imp 2881 89
* 1309 1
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
spec 1029 621 2906
spec 2905 17 2907
= 5 285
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
+ 1536 1
= 2931 51
imp 2932 89
all 2933
imp 2934 89
imp 2935 940
v n16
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
= 250 1536
imp 2973 89
all 2974
imp 2975 89
* 1536 1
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
spec 1029 628 2906
spec 2999 17 3000
= 17 621
= 127 1
= 18 1
+ 628 5
= 3005 1
+ 621 0
add0 621
law 3008
= 3005 2122
= 184 1309
imp 3011 89
all 3012
imp 3013 89
imp 3014 2145
all 3015
all 3016
+ 893 1
s 794
* 3019 5
s 3020
= 3018 3021
imp 3022 89
all 3023
imp 3024 89
* 1 3021
+ 3026 621
= 17 3027
imp 3028 89
all 3029
imp 3030 89
imp 3031 89
imp 3025 3032
imp 3033 89
imp 3034 89
imp 3017 3035
imp 3036 89
imp 3037 89
imp 265 3038
imp 3039 89
imp 3040 89
all 3041
imp 3042 89
imp 3043 89
all 3044
imp 3045 89
= 184 1536
imp 3047 89
all 3048
imp 3049 89
v n13
* 5 3051
s 3052
+ 3053 1
= 3054 291
imp 3055 89
all 3056
imp 3057 89
+ 296 3052
= 142 3059
imp 3060 89
all 3061
imp 3062 89
imp 3063 89
imp 3058 3064
imp 3065 89
imp 284 3066
imp 3050 3067
all 3068
all 3069
+ 1355 1
s 827
* 3072 5
s 3073
= 3071 3074
imp 3075 89
all 3076
imp 3077 89
* 1 3074
+ 3079 628
= 17 3080
imp 3081 89
all 3082
imp 3083 89
imp 3084 89
imp 3078 3085
imp 3086 89
imp 3087 89
imp 3070 3088
imp 3089 89
imp 3090 89
imp 265 3091
imp 3092 89
imp 3093 89
all 3094
imp 3095 89
imp 3096 89
all 3097
imp 3098 89
imp 2967 2327
imp 3100 89
imp 3101 89
all 3102
imp 3103 89
imp 2121 2982
imp 2976 3105
imp 3106 89
imp 3104 3107
imp 3108 89
imp 3109 89
imp 2681 3110
imp 3111 89
imp 3112 89
imp 2936 3113
imp 3114 89
imp 3115 89
all 3116
imp 3117 89
imp 3118 206
imp 3099 3119
= 184 2129
imp 3121 89
all 3122
imp 3123 89
imp 3124 2791
all 3125
all 3126
s 1309
* 3128 5
s 3129
= 323 3130
imp 3131 89
all 3132
imp 3133 89
* 1 3130
+ 3135 142
= 17 3136
imp 3137 89
all 3138
imp 3139 89
imp 3140 89
imp 3134 3141
imp 3142 89
imp 3143 89
imp 3127 3144
imp 3145 89
imp 3146 89
imp 265 3147
imp 3148 89
imp 3149 89
all 3150
imp 3151 89
imp 3152 89
all 3153
imp 3154 89
+ 2129 1
= 3156 51
imp 3157 89
all 3158
imp 3159 89
imp 3160 940
v n17
* 5 3162
s 3163
+ 3164 1
= 3165 291
imp 3166 89
all 3167
imp 3168 89
+ 296 3163
= 142 3170
imp 3171 89
all 3172
imp 3173 89
imp 3174 89
imp 3169 3175
imp 3176 89
imp 284 3177
imp 947 3178
all 3179
all 3180
imp 3181 982
imp 3182 89
imp 3183 89
imp 265 3184
imp 3185 89
imp 3186 89
all 3187
imp 3188 89
imp 3189 89
all 3190
imp 3191 89
imp 3192 995
imp 3193 89
imp 3194 89
all 3195
imp 3196 89
= 250 2129
imp 3198 89
all 3199
imp 3200 89
* 2129 1
= 3202 5
imp 3203 89
all 3204
imp 3205 89
imp 3206 89
imp 1005 3207
imp 3201 3208
imp 3209 89
imp 3197 3210
imp 3211 89
imp 3212 89
imp 943 3213
imp 3214 89
imp 3215 89
imp 3161 3216
imp 3217 89
imp 3218 89
all 3219
imp 3220 89
imp 3221 206
imp 3155 3222
all 3223
= 794 628
imp 3225 89
= 250 794
imp 3227 89
all 3228
imp 3229 89
= 59 827
imp 3231 89
all 3232
imp 3233 89
= 1 794
imp 2090 3235
imp 3234 3236
all 3237
imp 3238 89
imp 3230 3239
imp 3240 89
= 59 1309
imp 3242 89
all 3243
imp 3244 89
= 1 827
imp 2090 3246
imp 3245 3247
all 3248
imp 3249 89
imp 2814 3250
imp 3251 89
= 59 1536
imp 3253 89
all 3254
imp 3255 89
= 1 1309
imp 2090 3257
imp 3256 3258
all 3259
imp 3260 89
imp 2882 3261
imp 3262 89
= 827 794
imp 3264 89
imp 2862 1174
imp 3266 89
imp 3267 89
imp 265 3268
imp 3269 89
imp 3270 89
all 3271
imp 3272 89
imp 3273 89
all 3274
imp 3275 89
+ 3051 1
= 3277 51
imp 3278 89
all 3279
imp 3280 89
imp 3281 940
v n18
* 5 3283
s 3284
+ 3285 1
= 3286 291
imp 3287 89
all 3288
imp 3289 89
+ 296 3284
= 142 3291
imp 3292 89
all 3293
imp 3294 89
imp 3295 89
imp 3290 3296
imp 3297 89
imp 284 3298
imp 947 3299
all 3300
all 3301
imp 3302 982
imp 3303 89
imp 3304 89
imp 265 3305
imp 3306 89
imp 3307 89
all 3308
imp 3309 89
imp 3310 89
all 3311
imp 3312 89
imp 3313 995
imp 3314 89
imp 3315 89
all 3316
imp 3317 89
= 250 3051
imp 3319 89
all 3320
imp 3321 89
* 3051 1
= 3323 5
imp 3324 89
all 3325
imp 3326 89
imp 3327 89
imp 1005 3328
imp 3322 3329
imp 3330 89
imp 3318 3331
imp 3332 89
imp 3333 89
imp 943 3334
imp 3335 89
imp 3336 89
imp 3282 3337
imp 3338 89
imp 3339 89
all 3340
imp 3341 89
imp 3342 206
imp 3276 3343
all 3344
all 3345
imp 3265 3346
imp 3252 3347
imp 3263 3348
= 59 2129
imp 3350 89
all 3351
imp 3352 89
= 1 1536
imp 2090 3354
imp 3353 3355
all 3356
imp 3357 89
imp 2976 3358
imp 3359 89
= 1309 5
imp 3361 89
+ 2775 1
= 3363 51
imp 3364 89
all 3365
imp 3366 89
imp 3367 940
v n19
* 5 3369
s 3370
+ 3371 1
= 3372 291
imp 3373 89
all 3374
imp 3375 89
+ 296 3370
= 142 3377
imp 3378 89
all 3379
imp 3380 89
imp 3381 89
imp 3376 3382
imp 3383 89
imp 284 3384
imp 947 3385
all 3386
all 3387
imp 3388 982
imp 3389 89
imp 3390 89
imp 265 3391
imp 3392 89
imp 3393 89
all 3394
imp 3395 89
imp 3396 89
all 3397
imp 3398 89
imp 3399 995
imp 3400 89
imp 3401 89
all 3402
imp 3403 89
= 250 2775
imp 3405 89
all 3406
imp 3407 89
* 2775 1
= 3409 5
imp 3410 89
all 3411
imp 3412 89
imp 3413 89
imp 1005 3414
imp 3408 3415
imp 3416 89
imp 3404 3417
imp 3418 89
imp 3419 89
imp 943 3420
imp 3421 89
imp 3422 89
imp 3368 3423
imp 3424 89
imp 3425 89
all 3426
imp 3427 89
imp 3428 206
imp 1185 3429
all 3430
all 3431
imp 3362 3432
imp 2714 3433
imp 3360 3434
all 3435
spec 2767 794 2906
spec 3436 628 3437
spec 3349 285 3438
mp 3252 3439 2906
mp 3241 3440 2906
mp 3226 3441 2906
spec 3224 127 3442
spec 3120 1 3443
mp 3046 3444 2906
mp 2928 3445 2906
refl 1528
law 3447
subst 3010 1 0 3446 3448
subst 3006 3007 621 3009 3449
= 18 13
imp 2841 942
imp 1256 2859
all 3453
all 3454
imp 3455 1426
imp 3456 89
imp 3457 89
imp 265 3458
imp 3459 89
imp 3460 89
all 3461
imp 3462 89
imp 3463 89
all 3464
imp 3465 89
imp 3466 2327
imp 3467 89
imp 3468 89
all 3469
imp 3470 89
imp 2121 2888
imp 2882 3472
imp 3473 89
imp 3471 3474
imp 3475 89
imp 3476 89
imp 2325 3477
imp 3478 89
imp 3479 89
imp 3452 3480
imp 3481 89
imp 3482 89
all 3483
imp 3484 89
+ 3019 1
= 3486 3130
imp 3487 89
all 3488
imp 3489 89
+ 3135 794
= 17 3491
imp 3492 89
all 3493
imp 3494 89
imp 3495 89
imp 3490 3496
imp 3497 89
imp 3498 89
imp 3127 3499
imp 3500 89
imp 3501 89
imp 265 3502
imp 3503 89
imp 3504 89
all 3505
imp 3506 89
imp 3507 89
all 3508
imp 3509 89
= 621 0
imp 3511 940
= 64 628
imp 3513 89
imp 2967 3514
imp 3515 89
imp 3516 89
all 3517
imp 3518 89
imp 3511 89
imp 3520 2982
imp 2976 3521
imp 3522 89
imp 3519 3523
imp 3524 89
imp 3525 89
imp 3512 3526
imp 3527 89
imp 3528 89
imp 2936 3529
imp 3530 89
imp 3531 89
all 3532
imp 3533 89
imp 3534 2113
imp 3510 3535
= 184 3051
imp 3537 89
all 3538
imp 3539 89
imp 3540 2859
all 3541
all 3542
s 1536
* 3544 5
s 3545
= 323 3546
imp 3547 89
all 3548
imp 3549 89
* 1 3546
+ 3551 142
= 17 3552
imp 3553 89
all 3554
imp 3555 89
imp 3556 89
imp 3550 3557
imp 3558 89
imp 3559 89
imp 3543 3560
imp 3561 89
imp 3562 89
imp 265 3563
imp 3564 89
imp 3565 89
all 3566
imp 3567 89
imp 3568 89
all 3569
imp 3570 89
imp 3221 3235
imp 3571 3572
all 3573
imp 2956 1174
imp 3575 89
imp 3576 89
imp 265 3577
imp 3578 89
imp 3579 89
all 3580
imp 3581 89
imp 3582 89
all 3583
imp 3584 89
imp 3342 1647
imp 3585 3586
all 3587
all 3588
imp 2882 3589
spec 2470 794 2906
spec 3590 621 3591
mp 2814 2906 2906
intro 3593
intro 3594
mp 3251 2906 3595
intro 3596
dne 3597
mp 2814 3592 3598
spec 3574 142 3599
spec 3536 5 3600
mp 3099 3601 2906
mp 3485 3602 2906
refl 8
law 3604
subst 3451 5 621 3603 3605
subst 3004 1528 621 3450 3606
imp 2841 1409
imp 1351 2859
all 3609
all 3610
imp 3611 1371
imp 3612 89
imp 3613 89
imp 265 3614
imp 3615 89
imp 3616 89
all 3617
imp 3618 89
imp 3619 89
all 3620
imp 3621 89
imp 3622 2305
imp 3623 89
imp 3624 89
all 3625
imp 3626 89
imp 2273 2888
imp 2882 3628
imp 3629 89
imp 3627 3630
imp 3631 89
imp 3632 89
imp 2303 3633
imp 3634 89
imp 3635 89
imp 3608 3636
imp 3637 89
imp 3638 89
all 3639
imp 3640 89
imp 2935 1534
= 2265 0
imp 3643 1534
imp 3014 2953
all 3645
all 3646
= 769 3021
imp 3648 89
all 3649
imp 3650 89
+ 3026 127
= 17 3652
imp 3653 89
all 3654
imp 3655 89
imp 3656 89
imp 3651 3657
imp 3658 89
imp 3659 89
imp 3647 3660
imp 3661 89
imp 3662 89
imp 265 3663
imp 3664 89
imp 3665 89
all 3666
imp 3667 89
imp 3668 89
all 3669
imp 3670 89
* 628 621
= 64 3672
imp 3673 89
imp 3671 3674
imp 3675 89
imp 3676 89
all 3677
imp 3678 89
imp 3643 89
imp 3680 2982
imp 2976 3681
imp 3682 89
imp 3679 3683
imp 3684 89
imp 3685 89
imp 3644 3686
imp 3687 89
imp 3688 89
imp 3642 3689
imp 3690 89
imp 3691 89
all 3692
imp 3693 89
imp 2935 1409
imp 3511 1409
imp 1351 2953
all 3697
all 3698
imp 3699 1371
imp 3700 89
imp 3701 89
imp 265 3702
imp 3703 89
imp 3704 89
all 3705
imp 3706 89
imp 3707 89
all 3708
imp 3709 89
imp 3710 3514
imp 3711 89
imp 3712 89
all 3713
imp 3714 89
imp 3715 3523
imp 3716 89
imp 3717 89
imp 3696 3718
imp 3719 89
imp 3720 89
imp 3695 3721
imp 3722 89
imp 3723 89
all 3724
imp 3725 89
= 127 25
imp 3118 3727
imp 3726 3728
imp 3694 3729
imp 3160 2120
= 3672 0
imp 3732 2120
imp 3050 3178
all 3734
all 3735
= 769 3074
imp 3737 89
all 3738
imp 3739 89
+ 3079 127
= 17 3741
imp 3742 89
all 3743
imp 3744 89
imp 3745 89
imp 3740 3746
imp 3747 89
imp 3748 89
imp 3736 3749
imp 3750 89
imp 3751 89
imp 265 3752
imp 3753 89
imp 3754 89
all 3755
imp 3756 89
imp 3757 89
all 3758
imp 3759 89
* 794 628
= 64 3761
imp 3762 89
imp 3760 3763
imp 3764 89
imp 3765 89
all 3766
imp 3767 89
imp 3732 89
imp 3769 3207
imp 3201 3770
imp 3771 89
imp 3768 3772
imp 3773 89
imp 3774 89
imp 3733 3775
imp 3776 89
imp 3777 89
imp 3731 3778
imp 3779 89
imp 3780 89
all 3781
imp 3782 89
imp 3160 942
= 628 0
imp 3785 942
imp 1256 3178
all 3787
all 3788
imp 3789 1426
imp 3790 89
imp 3791 89
imp 265 3792
imp 3793 89
imp 3794 89
all 3795
imp 3796 89
imp 3797 89
all 3798
imp 3799 89
= 64 794
imp 3801 89
imp 3800 3802
imp 3803 89
imp 3804 89
all 3805
imp 3806 89
imp 3785 89
imp 3808 3207
imp 3201 3809
imp 3810 89
imp 3807 3811
imp 3812 89
imp 3813 89
imp 3786 3814
imp 3815 89
imp 3816 89
imp 3784 3817
imp 3818 89
imp 3819 89
all 3820
imp 3821 89
imp 3192 3514
imp 3823 89
imp 3824 89
all 3825
imp 3826 89
imp 3520 3207
imp 3201 3828
imp 3829 89
imp 3827 3830
imp 3831 89
imp 3832 89
imp 3512 3833
imp 3834 89
imp 3835 89
imp 3161 3836
imp 3837 89
imp 3838 89
all 3839
imp 3840 89
= 142 8
imp 3841 3842
imp 3822 3843
imp 3783 3844
all 3845
imp 3281 1409
= 3761 0
imp 3848 1409
imp 1351 3299
all 3850
all 3851
imp 3852 1371
imp 3853 89
imp 3854 89
imp 265 3855
imp 3856 89
imp 3857 89
all 3858
imp 3859 89
imp 3860 89
all 3861
imp 3862 89
* 827 794
= 64 3864
imp 3865 89
imp 3863 3866
imp 3867 89
imp 3868 89
all 3869
imp 3870 89
imp 3848 89
imp 3872 3328
imp 3322 3873
imp 3874 89
imp 3871 3875
imp 3876 89
imp 3877 89
imp 3849 3878
imp 3879 89
imp 3880 89
imp 3847 3881
imp 3882 89
imp 3883 89
all 3884
imp 3885 89
imp 3281 942
= 794 0
imp 3888 942
imp 1256 3299
all 3890
all 3891
imp 3892 1426
imp 3893 89
imp 3894 89
imp 265 3895
imp 3896 89
imp 3897 89
all 3898
imp 3899 89
imp 3900 89
all 3901
imp 3902 89
= 64 827
imp 3904 89
imp 3903 3905
imp 3906 89
imp 3907 89
all 3908
imp 3909 89
imp 3888 89
imp 3911 3328
imp 3322 3912
imp 3913 89
imp 3910 3914
imp 3915 89
imp 3916 89
imp 3889 3917
imp 3918 89
imp 3919 89
imp 3887 3920
imp 3921 89
imp 3922 89
all 3923
imp 3924 89
imp 3785 940
imp 3313 3802
imp 3927 89
imp 3928 89
all 3929
imp 3930 89
imp 3808 3328
imp 3322 3932
imp 3933 89
imp 3931 3934
imp 3935 89
imp 3936 89
imp 3926 3937
imp 3938 89
imp 3939 89
imp 3282 3940
imp 3941 89
imp 3942 89
all 3943
imp 3944 89
imp 3945 2378
imp 3925 3946
imp 3886 3947
all 3948
all 3949
imp 3367 1409
* 827 142
= 3952 0
imp 3953 1409
imp 1351 3385
all 3955
all 3956
imp 3957 1371
imp 3958 89
imp 3959 89
imp 265 3960
imp 3961 89
imp 3962 89
all 3963
imp 3964 89
imp 3965 89
all 3966
imp 3967 89
* 1309 285
= 64 3969
imp 3970 89
imp 3968 3971
imp 3972 89
imp 3973 89
all 3974
imp 3975 89
imp 3953 89
imp 3977 3414
imp 3408 3978
imp 3979 89
imp 3976 3980
imp 3981 89
imp 3982 89
imp 3954 3983
imp 3984 89
imp 3985 89
imp 3951 3986
imp 3987 89
imp 3988 89
all 3989
imp 3990 89
imp 3367 942
= 827 0
imp 3993 942
imp 1256 3385
all 3995
all 3996
imp 3997 1426
imp 3998 89
imp 3999 89
imp 265 4000
imp 4001 89
imp 4002 89
all 4003
imp 4004 89
imp 4005 89
all 4006
imp 4007 89
= 64 1309
imp 4009 89
imp 4008 4010
imp 4011 89
imp 4012 89
all 4013
imp 4014 89
imp 3993 89
imp 4016 3414
imp 3408 4017
imp 4018 89
imp 4015 4019
imp 4020 89
imp 4021 89
imp 3994 4022
imp 4023 89
imp 4024 89
imp 3992 4025
imp 4026 89
imp 4027 89
all 4028
imp 4029 89
imp 3399 1613
imp 4031 89
imp 4032 89
all 4033
imp 4034 89
imp 1578 3414
imp 3408 4036
imp 4037 89
imp 4035 4038
imp 4039 89
imp 4040 89
imp 1597 4041
imp 4042 89
imp 4043 89
imp 3368 4044
imp 4045 89
imp 4046 89
all 4047
imp 4048 89
imp 4049 2378
imp 4030 4050
imp 3991 4051
all 4052
all 4053
all 4054
imp 207 4055
imp 2121 4056
imp 3263 4057
+ 2843 1
= 4059 51
imp 4060 89
all 4061
imp 4062 89
imp 4063 1409
v n20
* 5 4065
s 4066
+ 4067 1
= 4068 291
imp 4069 89
all 4070
imp 4071 89
+ 296 4066
= 142 4073
imp 4074 89
all 4075
imp 4076 89
imp 4077 89
imp 4072 4078
imp 4079 89
imp 284 4080
imp 1351 4081
all 4082
all 4083
imp 4084 1371
imp 4085 89
imp 4086 89
imp 265 4087
imp 4088 89
imp 4089 89
all 4090
imp 4091 89
imp 4092 89
all 4093
imp 4094 89
imp 4095 2305
imp 4096 89
imp 4097 89
all 4098
imp 4099 89
= 250 2843
imp 4101 89
all 4102
imp 4103 89
* 2843 1
= 4105 5
imp 4106 89
all 4107
imp 4108 89
imp 4109 89
imp 2273 4110
imp 4104 4111
imp 4112 89
imp 4100 4113
imp 4114 89
imp 4115 89
imp 2303 4116
imp 4117 89
imp 4118 89
imp 4064 4119
imp 4120 89
imp 4121 89
all 4122
imp 4123 89
imp 4063 942
imp 1256 4081
all 4126
all 4127
imp 4128 1426
imp 4129 89
imp 4130 89
imp 265 4131
imp 4132 89
imp 4133 89
all 4134
imp 4135 89
imp 4136 89
all 4137
imp 4138 89
imp 4139 2327
imp 4140 89
imp 4141 89
all 4142
imp 4143 89
imp 2121 4110
imp 4104 4145
imp 4146 89
imp 4144 4147
imp 4148 89
imp 4149 89
imp 2325 4150
imp 4151 89
imp 4152 89
imp 4125 4153
imp 4154 89
imp 4155 89
all 4156
imp 4157 89
imp 4063 940
imp 947 4081
all 4160
all 4161
imp 4162 982
imp 4163 89
imp 4164 89
imp 265 4165
imp 4166 89
imp 4167 89
all 4168
imp 4169 89
imp 4170 89
all 4171
imp 4172 89
imp 4173 1613
imp 4174 89
imp 4175 89
all 4176
imp 4177 89
imp 1578 4110
imp 4104 4179
imp 4180 89
imp 4178 4181
imp 4182 89
imp 4183 89
imp 1597 4184
imp 4185 89
imp 4186 89
imp 4159 4187
imp 4188 89
imp 4189 89
all 4190
imp 4191 89
imp 4192 2378
imp 4158 4193
imp 4124 4194
all 4195
all 4196
all 4197
imp 207 4198
imp 2302 4199
imp 3360 4200
all 4201
spec 2389 794 2906
spec 4202 142 4203
spec 4058 127 4204
mp 3252 4205 2906
= 0 142
= 328 285
imp 4208 89
all 4209
imp 4210 89
= 0 1
imp 4212 89
imp 361 4213
spec 204 0 2906
spec 4214 142 4215
= 769 3130
imp 4217 89
all 4218
imp 4219 89
+ 3135 127
= 17 4221
imp 4222 89
all 4223
imp 4224 89
imp 4225 89
imp 4220 4226
imp 4227 89
imp 4228 89
imp 3127 4229
imp 4230 89
imp 4231 89
imp 265 4232
imp 4233 89
imp 4234 89
all 4235
imp 4236 89
imp 4237 89
all 4238
imp 4239 89
imp 4240 361
imp 787 2859
all 4242
all 4243
imp 4244 881
imp 4245 89
imp 4246 89
imp 265 4247
imp 4248 89
imp 4249 89
all 4250
imp 4251 89
imp 4252 89
all 4253
imp 4254 89
imp 4255 361
all 4256
= 328 827
imp 4258 89
all 4259
imp 4260 89
spec 2394 794 2906
= 328 249
imp 4263 89
all 4264
imp 4265 89
imp 2718 361
imp 4266 4267
imp 123 361
imp 332 4269
all 4270
spec 140 51 2906
spec 4271 249 4272
spec 4268 794 4273
spec 117 51 2906
mp 4266 4274 4275
mp 2814 4276 3598
mp 4261 4262 4277
spec 4257 621 4278
spec 4241 142 4279
mp 3099 4280 2906
mp 4211 4216 4281
= 1 285
refl 142
law 4284
subst 4283 142 0 2906 4285
mp 4207 4282 4286
intro 4287
mp 1578 4206 4288
= 0 127
spec 4214 127 4215
imp 3070 3749
imp 4292 89
imp 4293 89
imp 265 4294
imp 4295 89
imp 4296 89
all 4297
imp 4298 89
imp 4299 89
all 4300
imp 4301 89
imp 4302 361
imp 787 2791
all 4304
all 4305
imp 4306 881
imp 4307 89
imp 4308 89
imp 265 4309
imp 4310 89
imp 4311 89
all 4312
imp 4313 89
imp 4314 89
all 4315
imp 4316 89
imp 4317 361
all 4318
= 328 794
imp 4320 89
all 4321
imp 4322 89
spec 2394 628 2906
spec 4268 628 4273
mp 4266 4325 4275
mp 3230 2906 2906
intro 4327
intro 4328
mp 3240 2906 4329
intro 4330
dne 4331
mp 3230 4326 4332
mp 4323 4324 4333
spec 4319 285 4334
spec 4303 127 4335
mp 3046 4336 2906
mp 473 4291 4337
= 1 142
refl 127
law 4340
subst 4339 127 0 2906 4341
mp 4290 4338 4342
intro 4343
mp 1446 4289 4344
spec 3950 17 4345
spec 3846 5 4346
spec 3730 1 4347
mp 3641 4348 2906
mp 3485 4349 2906
mp 2928 4350 2906
subst 3003 8 621 3607 4351
mp 3002 2906 4352
intro 4353
gen 4354
mp 2930 3001 4355
intro 4356
dne 4357
mp 2909 2906 4358
intro 4359
gen 4360
mp 2836 2908 4361
intro 4362
dne 4363
intro 4364
intro 4365
intro 4366
gen 4367
gen 4368
gen 4369
intro 4370
intro 4371
intro 4372
gen 4373
gen 4374
gen 4375
gen 4376
intro 4377
imp 2697 89
all 4379
+ 794 1
= 4381 51
imp 4382 89
all 4383
imp 4384 89
imp 4385 940
imp 947 3067
all 4387
all 4388
imp 4389 982
imp 4390 89
imp 4391 89
imp 265 4392
imp 4393 89
imp 4394 89
all 4395
imp 4396 89
imp 4397 89
all 4398
imp 4399 89
imp 4400 995
imp 4401 89
imp 4402 89
all 4403
imp 4404 89
* 794 1
= 4406 5
imp 4407 89
all 4408
imp 4409 89
imp 4410 89
imp 1005 4411
imp 3230 4412
imp 4413 89
imp 4405 4414
imp 4415 89
imp 4416 89
imp 943 4417
imp 4418 89
imp 4419 89
imp 4386 4420
imp 4421 89
imp 4422 89
all 4423
imp 4424 89
imp 4425 89
all 4426
imp 4427 89
spec 1029 142 2906
spec 4428 127 4429
= 1801 1
* 127 0
mul0 127
law 4433
= 1801 1006
imp 4400 3514
imp 4436 89
imp 4437 89
all 4438
imp 4439 89
imp 3520 4411
imp 3230 4441
imp 4442 89
imp 4440 4443
imp 4444 89
imp 4445 89
imp 3512 4446
imp 4447 89
imp 4448 89
imp 4386 4449
imp 4450 89
imp 4451 89
all 4452
imp 4453 89
imp 4454 206
= 285 142
imp 4456 89
imp 2090 4283
imp 2003 4458
all 4459
imp 4460 89
imp 1308 4461
imp 4462 89
= 59 628
imp 4464 89
all 4465
imp 4466 89
= 1 621
imp 2090 4468
imp 4467 4469
all 4470
imp 4471 89
imp 1577 4472
imp 4473 89
= 621 1
imp 4475 89
imp 2805 995
imp 4477 89
imp 4478 89
all 4479
imp 4480 89
imp 1005 2820
imp 2814 4482
imp 4483 89
imp 4481 4484
imp 4485 89
imp 4486 89
imp 943 4487
imp 4488 89
imp 4489 89
imp 2774 4490
imp 4491 89
imp 4492 89
all 4493
imp 4494 89
imp 4495 206
all 4496
imp 4476 4497
imp 2725 4498
imp 2119 4499
spec 2737 285 2906
spec 4500 142 4501
mp 4474 4502 2906
mp 4463 4503 2906
mp 4457 4504 2906
spec 4455 1 4505
mp 2697 4506 2906
refl 370
law 4508
subst 4435 1 0 4507 4509
subst 4431 4432 0 4434 4510
= 3018 1357
imp 4512 89
all 4513
imp 4514 89
+ 1362 621
= 17 4516
imp 4517 89
all 4518
imp 4519 89
imp 4520 89
imp 4515 4521
imp 4522 89
imp 4523 89
imp 1354 4524
imp 4525 89
imp 4526 89
imp 265 4527
imp 4528 89
imp 4529 89
all 4530
imp 4531 89
imp 4532 89
all 4533
imp 4534 89
imp 4385 1409
imp 1351 3067
all 4537
all 4538
imp 4539 1371
imp 4540 89
imp 4541 89
imp 265 4542
imp 4543 89
imp 4544 89
all 4545
imp 4546 89
imp 4547 89
all 4548
imp 4549 89
imp 4550 1613
imp 4551 89
imp 4552 89
all 4553
imp 4554 89
imp 1578 4411
imp 3230 4556
imp 4557 89
imp 4555 4558
imp 4559 89
imp 4560 89
imp 1535 4561
imp 4562 89
imp 4563 89
imp 4536 4564
imp 4565 89
imp 4566 89
all 4567
imp 4568 89
= 17 1006
imp 4454 4570
imp 4569 4571
imp 4535 4572
imp 3014 1552
all 4574
all 4575
= 3071 3021
imp 4577 89
all 4578
imp 4579 89
+ 3026 628
= 17 4581
imp 4582 89
all 4583
imp 4584 89
imp 4585 89
imp 4580 4586
imp 4587 89
imp 4588 89
imp 4576 4589
imp 4590 89
imp 4591 89
imp 265 4592
imp 4593 89
imp 4594 89
all 4595
imp 4596 89
imp 4597 89
all 4598
imp 4599 89
imp 2773 942
imp 1256 2791
all 4602
all 4603
imp 4604 1426
imp 4605 89
imp 4606 89
imp 265 4607
imp 4608 89
imp 4609 89
all 4610
imp 4611 89
imp 4612 89
all 4613
imp 4614 89
imp 4615 2327
imp 4616 89
imp 4617 89
all 4618
imp 4619 89
imp 2121 2820
imp 2814 4621
imp 4622 89
imp 4620 4623
imp 4624 89
imp 4625 89
imp 2325 4626
imp 4627 89
imp 4628 89
imp 4601 4629
imp 4630 89
imp 4631 89
all 4632
imp 4633 89
imp 2805 3802
imp 4635 89
imp 4636 89
all 4637
imp 4638 89
imp 3808 2820
imp 2814 4640
imp 4641 89
imp 4639 4642
imp 4643 89
imp 4644 89
imp 3926 4645
imp 4646 89
imp 4647 89
imp 2774 4648
imp 4649 89
imp 4650 89
all 4651
imp 4652 89
= 5 1342
imp 4653 4654
imp 4634 4655
imp 4600 4656
all 4657
imp 3050 2145
all 4659
all 4660
= 2635 3074
imp 4662 89
all 4663
imp 4664 89
+ 3079 285
= 17 4666
imp 4667 89
all 4668
imp 4669 89
imp 4670 89
imp 4665 4671
imp 4672 89
imp 4673 89
imp 4661 4674
imp 4675 89
imp 4676 89
imp 265 4677
imp 4678 89
imp 4679 89
all 4680
imp 4681 89
imp 4682 89
all 4683
imp 4684 89
imp 3466 2661
imp 4686 89
imp 4687 89
all 4688
imp 4689 89
imp 1446 2888
imp 2882 4691
imp 4692 89
imp 4690 4693
imp 4694 89
imp 4695 89
imp 1410 4696
imp 4697 89
imp 4698 89
imp 3452 4699
imp 4700 89
imp 4701 89
all 4702
imp 4703 89
imp 3888 940
imp 2873 3905
imp 4706 89
imp 4707 89
all 4708
imp 4709 89
imp 3911 2888
imp 2882 4711
imp 4712 89
imp 4710 4713
imp 4714 89
imp 4715 89
imp 4705 4716
imp 4717 89
imp 4718 89
imp 2842 4719
imp 4720 89
imp 4721 89
all 4722
imp 4723 89
= 5 1579
imp 4724 4725
imp 4704 4726
imp 4685 4727
all 4728
all 4729
imp 1256 3067
all 4731
all 4732
imp 4733 2648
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
imp 2935 942
imp 1256 2953
all 4746
all 4747
imp 4748 1426
imp 4749 89
imp 4750 89
imp 265 4751
imp 4752 89
imp 4753 89
all 4754
imp 4755 89
imp 4756 89
all 4757
imp 4758 89
imp 4759 2661
imp 4760 89
imp 4761 89
all 4762
imp 4763 89
imp 1446 2982
imp 2976 4765
imp 4766 89
imp 4764 4767
imp 4768 89
imp 4769 89
imp 1410 4770
imp 4771 89
imp 4772 89
imp 4745 4773
imp 4774 89
imp 4775 89
all 4776
imp 4777 89
imp 3993 940
imp 2967 4010
imp 4780 89
imp 4781 89
all 4782
imp 4783 89
imp 4016 2982
imp 2976 4785
imp 4786 89
imp 4784 4787
imp 4788 89
imp 4789 89
imp 4779 4790
imp 4791 89
imp 4792 89
imp 2936 4793
imp 4794 89
imp 4795 89
all 4796
imp 4797 89
imp 4798 2698
imp 4778 4799
imp 4744 4800
all 4801
all 4802
all 4803
imp 2119 4804
imp 3800 2661
imp 4806 89
imp 4807 89
all 4808
imp 4809 89
imp 1446 3207
imp 3201 4811
imp 4812 89
imp 4810 4813
imp 4814 89
imp 4815 89
imp 1410 4816
imp 4817 89
imp 4818 89
imp 3784 4819
imp 4820 89
imp 4821 89
all 4822
imp 4823 89
imp 3192 2327
imp 4825 89
imp 4826 89
all 4827
imp 4828 89
imp 2121 3207
imp 3201 4830
imp 4831 89
imp 4829 4832
imp 4833 89
imp 4834 89
imp 2681 4835
imp 4836 89
imp 4837 89
imp 3161 4838
imp 4839 89
imp 4840 89
all 4841
imp 4842 89
imp 4843 2698
imp 4824 4844
imp 2659 4845
all 4846
all 4847
all 4848
imp 3241 4849
all 4850
spec 2707 285 2906
spec 4851 142 4852
spec 4805 127 4853
mp 4474 4854 2906
spec 4730 17 4855
spec 4658 5 4856
spec 4573 1 4857
mp 2659 4858 2906
mp 2680 4859 2906
mp 2697 4860 2906
subst 1910 370 0 4511 4861
mp 940 2906 4862
intro 4863
gen 4864
mp 4380 4430 4865
intro 4866
dne 4867
intro 4868
intro 4869
gen 4870
gen 4871
intro 4872
intro 4873
intro 4874
gen 4875
gen 4876
gen 4877
mp 2768 4378 4878
intro 4879
imp 2464 206
all 4881
imp 1507 4882
spec 2476 5 2906
spec 4883 1 4884
imp 1043 1910
imp 1910 1043
imp 4887 89
imp 4886 4888
imp 4889 89
imp 2725 4890
imp 2096 4891
spec 2732 5 2906
spec 4892 1 4893
mp 2714 4894 2906
mp 2725 4895 2906
mp 2726 2906 2906
intro 4897
intro 4898
mp 2728 4896 4899
intro 4900
dne 4901
mp 1039 4902 2906
mp 119 2906 4903
intro 4904
mp 2472 4885 4905
intro 4906
intro 4907
intro 4908
gen 4909
gen 4910
mp 2738 4880 4911
intro 4912
= 5 51
imp 4914 89
mp 2722 2906 2906
intro 4916
intro 4917
mp 2724 2906 4918
intro 4919
dne 4920
spec 2721 5 4921
mp 1039 4922 2906
= 51 5
= 51 1
imp 4925 89
imp 2718 4926
spec 204 51 2906
spec 4927 5 4928
mp 2444 2906 2906
intro 4930
intro 4931
mp 2713 2906 4932
intro 4933
dne 4934
mp 2444 4929 4935
refl 5
law 4937
subst 1647 5 51 2906 4938
mp 4924 4936 4939
intro 4940
mp 4915 4923 4941
intro 4942
mp 2726 2906 4943
spec 92 5 2906
subst 1043 5 1 2906 4945
intro 4946
mp 2036 4944 4947
intro 4948
intro 4949
intro 4950
gen 4951
gen 4952
mp 2733 4913 4953
intro 4954
imp 4400 1613
imp 4956 89
imp 4957 89
all 4958
imp 4959 89
imp 4960 4558
imp 4961 89
imp 4962 89
imp 1597 4963
imp 4964 89
imp 4965 89
imp 4386 4966
imp 4967 89
imp 4968 89
all 4969
imp 4970 89
= 1 1801
imp 4971 4972
imp 4535 4973
= 323 3021
imp 4975 89
all 4976
imp 4977 89
+ 3026 142
= 17 4979
imp 4980 89
all 4981
imp 4982 89
imp 4983 89
imp 4978 4984
imp 4985 89
imp 4986 89
imp 4576 4987
imp 4988 89
imp 4989 89
imp 265 4990
imp 4991 89
imp 4992 89
all 4993
imp 4994 89
imp 4995 89
all 4996
imp 4997 89
* 285 17
= 1 4999
imp 4495 5000
imp 4998 5001
all 5002
imp 2350 1174
imp 5004 89
imp 5005 89
imp 265 5006
imp 5007 89
imp 5008 89
all 5009
imp 5010 89
imp 5011 89
all 5012
imp 5013 89
imp 2902 2624
imp 5014 5015
all 5016
all 5017
imp 4389 1174
imp 5019 89
imp 5020 89
imp 265 5021
imp 5022 89
imp 5023 89
all 5024
imp 5025 89
imp 5026 89
all 5027
imp 5028 89
imp 2996 2624
imp 5029 5030
all 5031
all 5032
all 5033
imp 4454 5034
imp 2119 5035
imp 3221 2624
imp 2604 5037
all 5038
all 5039
all 5040
imp 4495 5041
imp 3241 5042
all 5043
spec 2633 285 2906
spec 5044 142 5045
spec 5036 1 5046
mp 4474 5047 2906
mp 2697 5048 2906
spec 5018 127 5049
spec 5003 17 5050
spec 4974 5 5051
mp 2659 5052 2906
mp 2680 5053 2906
intro 5054
intro 5055
intro 5056
gen 5057
gen 5058
gen 5059
intro 5060
gen 5061
gen 5062
gen 5063
mp 2708 4955 5064
intro 5065
imp 2515 963
all 5067
all 5068
= 323 2521
imp 5070 89
all 5071
imp 5072 89
+ 2526 142
= 17 5074
imp 5075 89
all 5076
imp 5077 89
imp 5078 89
imp 5073 5079
imp 5080 89
imp 5081 89
imp 5069 5082
imp 5083 89
imp 5084 89
imp 265 5085
imp 5086 89
imp 5087 89
all 5088
imp 5089 89
imp 5090 89
all 5091
imp 5092 89
= 1 270
imp 2623 5094
imp 5093 5095
all 5096
all 5097
imp 2628 5098
all 5099
imp 269 1135
all 5101
all 5102
= 323 252
imp 5104 89
all 5105
imp 5106 89
+ 257 142
= 17 5108
imp 5109 89
all 5110
imp 5111 89
imp 5112 89
imp 5107 5113
imp 5114 89
imp 5115 89
imp 5103 5116
imp 5117 89
imp 5118 89
imp 265 5119
imp 5120 89
imp 5121 89
all 5122
imp 5123 89
imp 5124 89
all 5125
imp 5126 89
* 0 17
= 1 5128
imp 2758 5129
imp 5127 5130
all 5131
all 5132
ind 2628
* 0 127
= 1 5135
spec 49 17 2906
refl 5128
law 5138
subst 5136 5128 0 5137 5139
imp 1611 2488
imp 5141 89
imp 5142 89
all 5143
imp 5144 89
imp 2494 1623
imp 1577 5146
imp 5147 89
imp 5145 5148
imp 5149 89
imp 5150 89
imp 2486 5151
imp 5152 89
imp 5153 89
imp 1596 5154
imp 5155 89
imp 5156 89
all 5157
imp 5158 89
imp 2361 2488
imp 5160 89
imp 5161 89
all 5162
imp 5163 89
imp 2494 2209
imp 2108 5165
imp 5166 89
imp 5164 5167
imp 5168 89
imp 5169 89
imp 2486 5170
imp 5171 89
imp 5172 89
imp 2347 5173
imp 5174 89
imp 5175 89
all 5176
imp 5177 89
imp 5178 206
spec 2510 142 2906
spec 5179 1 5180
imp 940 942
= 64 17
imp 5183 89
imp 2199 5184
imp 5185 89
imp 5186 89
all 5187
imp 5188 89
imp 2302 2209
imp 2108 5190
imp 5191 89
imp 5189 5192
imp 5193 89
imp 5194 89
imp 5182 5195
imp 5196 89
imp 5197 89
imp 2184 5198
imp 5199 89
imp 5200 89
all 5201
imp 5202 89
imp 269 963
all 5204
all 5205
imp 5206 1080
imp 5207 89
imp 5208 89
imp 265 5209
imp 5210 89
imp 5211 89
all 5212
imp 5213 89
imp 5214 89
all 5215
imp 5216 89
imp 5217 1092
spec 1094 127 2906
spec 5218 5 5219
mp 5127 5220 2906
subst 5203 5 51 5221 2906
mp 5159 5181 5222
subst 119 0 5128 5140 5223
intro 5224
intro 5225
gen 5226
gen 5227
mp 5133 5134 5228
imp 1437 89
all 5230
imp 787 1552
all 5232
all 5233
imp 5234 881
imp 5235 89
imp 5236 89
imp 265 5237
imp 5238 89
imp 5239 89
all 5240
imp 5241 89
imp 5242 89
all 5243
imp 5244 89
imp 5245 89
all 5246
imp 5247 89
spec 1034 142 2906
spec 5248 17 5249
= 5 536
imp 4495 89
all 5252
spec 2905 1 2907
* 322 285
= 17 5255
+ 1 285
+ 5 621
= 5258 1
* 142 285
+ 5260 285
* 667 621
= 1 5262
= 5262 1
+ 51 142
* 5265 285
+ 51 285
* 5267 621
= 5268 1
+ 285 5260
+ 1 621
= 1528 5271
spec 15 285 2906
spec 5272 5260 5273
* 51 285
+ 5275 5260
* 51 621
* 285 621
+ 5277 5278
+ 1 5278
= 5279 5280
spec 56 285 2906
refl 5276
law 5283
subst 5281 5275 285 5282 5284
* 5267 1
+ 55 1342
= 5286 5287
+ 51 5
* 5289 1
+ 55 59
= 5290 5291
all 5292
spec 80 51 2906
spec 5293 142 5294
spec 5288 285 5295
subst 5269 5276 5270 5285 5296
subst 5269 5270 5261 5274 5297
* 1 621
= 5262 5299
= 667 1
+ 142 51
= 1403 5257
spec 15 142 2906
spec 5303 51 5304
+ 285 51
= 1 5306
= 5306 1
+ 142 0
s 5309
+ 285 0
s 5311
= 5312 208
add0 142
law 5314
refl 5310
law 5316
subst 5313 5309 142 5315 5317
addS 142 0
law 5319
subst 5308 5310 322 5318 5320
refl 5302
law 5322
subst 5307 5302 322 5321 5323
subst 5301 5302 5265 5305 5324
refl 5255
law 5326
subst 5300 322 5265 5325 5327
subst 5264 5266 5261 5298 5328
subst 5263 5255 5261 5329 5327
= 5258 5271
= 323 1357
imp 5332 89
all 5333
imp 5334 89
+ 1362 142
= 17 5336
imp 5337 89
all 5338
imp 5339 89
imp 5340 89
imp 5335 5341
imp 5342 89
imp 5343 89
imp 1555 5344
imp 5345 89
imp 5346 89
imp 265 5347
imp 5348 89
imp 5349 89
all 5350
imp 5351 89
imp 5352 89
all 5353
imp 5354 89
= 2635 3021
imp 5356 89
all 5357
imp 5358 89
+ 3026 285
= 17 5360
imp 5361 89
all 5362
imp 5363 89
imp 5364 89
imp 5359 5365
imp 5366 89
imp 5367 89
imp 3017 5368
imp 5369 89
imp 5370 89
imp 265 5371
imp 5372 89
imp 5373 89
all 5374
imp 5375 89
imp 5376 89
all 5377
imp 5378 89
imp 1409 940
imp 2873 2661
imp 5381 89
imp 5382 89
all 5383
imp 5384 89
imp 5385 4693
imp 5386 89
imp 5387 89
imp 5380 5388
imp 5389 89
imp 5390 89
imp 2842 5391
imp 5392 89
imp 5393 89
all 5394
imp 5395 89
= 1 5278
imp 5396 5397
imp 5379 5398
= 323 3074
imp 5400 89
all 5401
imp 5402 89
+ 3079 142
= 17 5404
imp 5405 89
all 5406
imp 5407 89
imp 5408 89
imp 5403 5409
imp 5410 89
imp 5411 89
imp 3070 5412
imp 5413 89
imp 5414 89
imp 265 5415
imp 5416 89
imp 5417 89
all 5418
imp 5419 89
imp 5420 89
all 5421
imp 5422 89
* 621 628
= 1 5424
imp 2996 5425
imp 5423 5426
all 5427
spec 5428 5 2906
spec 5399 1 5429
mp 5355 5430 2906
mp 4495 5431 2906
refl 5257
law 5433
subst 5331 1 5260 5432 5434
subst 5259 5261 5255 5330 5435
imp 2773 3511
imp 3785 3511
imp 4240 3802
imp 5439 89
imp 5440 89
all 5441
imp 5442 89
imp 5443 4642
imp 5444 89
imp 5445 89
imp 5438 5446
imp 5447 89
imp 5448 89
imp 5437 5449
imp 5450 89
imp 5451 89
all 5452
imp 5453 89
imp 2773 1409
* 17 628
= 5456 0
imp 5457 1409
imp 1351 2791
all 5459
all 5460
imp 5461 1371
imp 5462 89
imp 5463 89
imp 265 5464
imp 5465 89
imp 5466 89
all 5467
imp 5468 89
imp 5469 89
all 5470
imp 5471 89
* 127 794
= 64 5473
imp 5474 89
imp 5472 5475
imp 5476 89
imp 5477 89
all 5478
imp 5479 89
imp 5457 89
imp 5481 2820
imp 2814 5482
imp 5483 89
imp 5480 5484
imp 5485 89
imp 5486 89
imp 5458 5487
imp 5488 89
imp 5489 89
imp 5455 5490
imp 5491 89
imp 5492 89
all 5493
imp 5494 89
imp 2841 1534
= 5473 0
imp 5497 1534
imp 3014 2859
all 5499
all 5500
imp 5501 3660
imp 5502 89
imp 5503 89
imp 265 5504
imp 5505 89
imp 5506 89
all 5507
imp 5508 89
imp 5509 89
all 5510
imp 5511 89
* 142 827
= 64 5513
imp 5514 89
imp 5512 5515
imp 5516 89
imp 5517 89
all 5518
imp 5519 89
imp 5497 89
imp 5521 2888
imp 2882 5522
imp 5523 89
imp 5520 5524
imp 5525 89
imp 5526 89
imp 5498 5527
imp 5528 89
imp 5529 89
imp 5496 5530
imp 5531 89
imp 5532 89
all 5533
imp 5534 89
= 127 8
imp 4724 5536
imp 4704 5537
imp 5535 5538
imp 2935 2120
= 5513 0
imp 5541 2120
imp 3050 2953
all 5543
all 5544
imp 5545 3749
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
* 285 1309
= 64 5557
imp 5558 89
imp 5556 5559
imp 5560 89
imp 5561 89
all 5562
imp 5563 89
imp 5541 89
imp 5565 2982
imp 2976 5566
imp 5567 89
imp 5564 5568
imp 5569 89
imp 5570 89
imp 5542 5571
imp 5572 89
imp 5573 89
imp 5540 5574
imp 5575 89
imp 5576 89
all 5577
imp 5578 89
imp 4759 1613
imp 5580 89
imp 5581 89
all 5582
imp 5583 89
imp 1578 2982
imp 2976 5585
imp 5586 89
imp 5584 5587
imp 5588 89
imp 5589 89
imp 2185 5590
imp 5591 89
imp 5592 89
imp 4745 5593
imp 5594 89
imp 5595 89
all 5596
imp 5597 89
imp 4798 3842
imp 5598 5599
imp 5579 5600
all 5601
imp 3160 1409
= 5557 0
imp 5604 1409
imp 1351 3178
all 5606
all 5607
imp 5608 1371
imp 5609 89
imp 5610 89
imp 265 5611
imp 5612 89
imp 5613 89
all 5614
imp 5615 89
imp 5616 89
all 5617
imp 5618 89
* 621 1536
= 64 5620
imp 5621 89
imp 5619 5622
imp 5623 89
imp 5624 89
all 5625
imp 5626 89
imp 5604 89
imp 5628 3207
imp 3201 5629
imp 5630 89
imp 5627 5631
imp 5632 89
imp 5633 89
imp 5605 5634
imp 5635 89
imp 5636 89
imp 5603 5637
imp 5638 89
imp 5639 89
all 5640
imp 5641 89
imp 3800 2327
imp 5643 89
imp 5644 89
all 5645
imp 5646 89
imp 5647 4832
imp 5648 89
imp 5649 89
imp 2325 5650
imp 5651 89
imp 5652 89
imp 3784 5653
imp 5654 89
imp 5655 89
all 5656
imp 5657 89
= 1309 0
imp 5659 940
= 64 1536
imp 5661 89
imp 3192 5662
imp 5663 89
imp 5664 89
all 5665
imp 5666 89
imp 5659 89
imp 5668 3207
imp 3201 5669
imp 5670 89
imp 5667 5671
imp 5672 89
imp 5673 89
imp 5660 5674
imp 5675 89
imp 5676 89
imp 3161 5677
imp 5678 89
imp 5679 89
all 5680
imp 5681 89
imp 5682 2378
imp 5658 5683
imp 5642 5684
all 5685
all 5686
* 621 142
= 5688 0
imp 5689 1409
* 628 285
= 64 5691
imp 5692 89
imp 3863 5693
imp 5694 89
imp 5695 89
all 5696
imp 5697 89
imp 5689 89
imp 5699 3328
imp 3322 5700
imp 5701 89
imp 5698 5702
imp 5703 89
imp 5704 89
imp 5690 5705
imp 5706 89
imp 5707 89
imp 3847 5708
imp 5709 89
imp 5710 89
all 5711
imp 5712 89
imp 3511 942
imp 3903 3514
imp 5715 89
imp 5716 89
all 5717
imp 5718 89
imp 3520 3328
imp 3322 5720
imp 5721 89
imp 5719 5722
imp 5723 89
imp 5724 89
imp 5714 5725
imp 5726 89
imp 5727 89
imp 3887 5728
imp 5729 89
imp 5730 89
all 5731
imp 5732 89
imp 3313 1613
imp 5734 89
imp 5735 89
all 5736
imp 5737 89
imp 1578 3328
imp 3322 5739
imp 5740 89
imp 5738 5741
imp 5742 89
imp 5743 89
imp 1597 5744
imp 5745 89
imp 5746 89
imp 3282 5747
imp 5748 89
imp 5749 89
all 5750
imp 5751 89
imp 5752 2378
imp 5733 5753
imp 5713 5754
all 5755
all 5756
all 5757
imp 207 5758
imp 1005 5759
imp 3252 5760
imp 3968 2305
imp 5762 89
imp 5763 89
all 5764
imp 5765 89
imp 2273 3414
imp 3408 5767
imp 5768 89
imp 5766 5769
imp 5770 89
imp 5771 89
imp 2303 5772
imp 5773 89
imp 5774 89
imp 3951 5775
imp 5776 89
imp 5777 89
all 5778
imp 5779 89
imp 4008 2327
imp 5781 89
imp 5782 89
all 5783
imp 5784 89
imp 2121 3414
imp 3408 5786
imp 5787 89
imp 5785 5788
imp 5789 89
imp 5790 89
imp 2325 5791
imp 5792 89
imp 5793 89
imp 3992 5794
imp 5795 89
imp 5796 89
all 5797
imp 5798 89
imp 5799 4050
imp 5780 5800
all 5801
all 5802
all 5803
imp 207 5804
imp 2302 5805
imp 3263 5806
all 5807
spec 2389 628 2906
spec 5808 5 5809
spec 5761 621 5810
mp 3241 5811 2906
= 0 5
spec 4214 5 4215
imp 3017 3660
imp 5815 89
imp 5816 89
imp 265 5817
imp 5818 89
imp 5819 89
all 5820
imp 5821 89
imp 5822 89
all 5823
imp 5824 89
imp 5825 361
imp 787 3067
all 5827
all 5828
imp 5829 881
imp 5830 89
imp 5831 89
imp 265 5832
imp 5833 89
imp 5834 89
all 5835
imp 5836 89
imp 5837 89
all 5838
imp 5839 89
imp 5840 361
all 5841
= 328 628
imp 5843 89
all 5844
imp 5845 89
spec 2394 621 2906
= 0 621
imp 5848 89
= 2 628
imp 5850 89
all 5851
imp 5852 89
imp 4213 361
imp 112 5854
spec 225 0 2906
spec 5855 621 5856
spec 112 621 2906
mp 5853 5857 5858
refl 0
law 5860
subst 206 0 621 2906 5861
mp 3511 2906 5862
intro 5863
mp 5849 5859 5864
mp 5846 5847 5865
spec 5842 142 5866
spec 5826 5 5867
mp 5355 5868 2906
mp 332 5814 5869
subst 1647 5 0 2906 4938
mp 5813 5870 5871
intro 5872
mp 2302 5812 5873
mp 3520 5874 2906
spec 5687 17 5875
spec 5602 1 5876
spec 5539 285 5877
imp 940 1534
imp 5512 5184
imp 5880 89
imp 5881 89
all 5882
imp 5883 89
imp 2302 2888
imp 2882 5885
imp 5886 89
imp 5884 5887
imp 5888 89
imp 5889 89
imp 5879 5890
imp 5891 89
imp 5892 89
imp 5496 5893
imp 5894 89
imp 5895 89
all 5896
imp 5897 89
= 184 3072
imp 5899 89
all 5900
imp 5901 89
imp 5902 1552
all 5903
all 5904
s 1355
* 5906 5
s 5907
= 3018 5908
imp 5909 89
all 5910
imp 5911 89
* 1 5908
+ 5913 621
= 17 5914
imp 5915 89
all 5916
imp 5917 89
imp 5918 89
imp 5912 5919
imp 5920 89
imp 5921 89
imp 5905 5922
imp 5923 89
imp 5924 89
imp 265 5925
imp 5926 89
imp 5927 89
all 5928
imp 5929 89
imp 5930 89
all 5931
imp 5932 89
= 184 3128
imp 5934 89
all 5935
imp 5936 89
imp 5937 2145
all 5938
all 5939
s 3019
* 5941 5
s 5942
= 769 5943
imp 5944 89
all 5945
imp 5946 89
* 1 5943
+ 5948 127
= 17 5949
imp 5950 89
all 5951
imp 5952 89
imp 5953 89
imp 5947 5954
imp 5955 89
imp 5956 89
imp 5940 5957
imp 5958 89
imp 5959 89
imp 265 5960
imp 5961 89
imp 5962 89
all 5963
imp 5964 89
imp 5965 89
all 5966
imp 5967 89
= 1 5456
imp 5968 5969
imp 5379 5970
= 184 3544
imp 5972 89
all 5973
imp 5974 89
imp 5975 3067
all 5976
all 5977
s 3072
* 5979 5
s 5980
= 769 5981
imp 5982 89
all 5983
imp 5984 89
* 1 5981
+ 5986 127
= 17 5987
imp 5988 89
all 5989
imp 5990 89
imp 5991 89
imp 5985 5992
imp 5993 89
imp 5994 89
imp 5978 5995
imp 5996 89
imp 5997 89
imp 265 5998
imp 5999 89
imp 6000 89
all 6001
imp 6002 89
imp 6003 89
all 6004
imp 6005 89
= 1 1120
imp 6006 6007
imp 5423 6008
all 6009
imp 2794 1174
imp 6011 89
imp 6012 89
imp 265 6013
imp 6014 89
imp 6015 89
all 6016
imp 6017 89
imp 6018 89
all 6019
imp 6020 89
imp 2515 2791
all 6022
all 6023
imp 6024 2535
imp 6025 89
imp 6026 89
imp 265 6027
imp 6028 89
imp 6029 89
all 6030
imp 6031 89
imp 6032 89
all 6033
imp 6034 89
= 1 948
imp 6035 6036
imp 6021 6037
all 6038
all 6039
spec 2553 621 2906
spec 6040 142 6041
spec 6010 5 6042
spec 5971 127 6043
mp 5355 6044 2906
mp 5933 6045 2906
subst 5898 127 1049 6046 2906
mp 5495 5878 6047
mp 4495 6048 2906
mp 5454 6049 2906
subst 3003 5257 5255 5436 6050
mp 5256 2906 6051
intro 6052
gen 6053
mp 5253 5254 6054
intro 6055
dne 6056
mp 5251 2906 6057
intro 6058
gen 6059
mp 5231 5250 6060
intro 6061
dne 6062
mp 5094 2906 6063
intro 6064
* 183 0
* 412 0
= 6067 417
imp 2126 1534
imp 1493 1534
imp 5825 1496
imp 6071 89
imp 6072 89
all 6073
imp 6074 89
imp 1506 2209
imp 2108 6076
imp 6077 89
imp 6075 6078
imp 6079 89
imp 6080 89
imp 6070 6081
imp 6082 89
imp 6083 89
imp 6069 6084
imp 6085 89
imp 6086 89
all 6087
imp 6088 89
imp 4400 1496
imp 6090 89
imp 6091 89
all 6092
imp 6093 89
imp 1506 4411
imp 3230 6095
imp 6096 89
imp 6094 6097
imp 6098 89
imp 6099 89
imp 1494 6100
imp 6101 89
imp 6102 89
imp 4386 6103
imp 6104 89
imp 6105 89
all 6106
imp 6107 89
imp 6108 206
spec 2559 285 2906
spec 6109 127 6110
imp 4385 2120
imp 940 2120
imp 4302 5184
imp 6114 89
imp 6115 89
all 6116
imp 6117 89
imp 2302 4411
imp 3230 6119
imp 6120 89
imp 6118 6121
imp 6122 89
imp 6123 89
imp 6113 6124
imp 6125 89
imp 6126 89
imp 6112 6127
imp 6128 89
imp 6129 89
all 6130
imp 6131 89
subst 6132 142 0 2906 2906
mp 6089 6111 6133
subst 4339 127 0 6134 4341
refl 6066
law 6136
subst 6068 0 127 6135 6137
= 1 6067
= 6067 1
+ 51 17
* 6141 0
mul0 6141
law 6143
* 1 0
= 6067 6145
= 412 1
+ 17 51
+ 1 127
= 128 6149
spec 15 17 2906
spec 6150 51 6151
+ 127 51
= 1 6153
= 6153 1
+ 17 0
s 6156
+ 127 0
s 6158
= 6159 208
add0 17
law 6161
refl 6157
law 6163
subst 6160 6156 17 6162 6164
addS 17 0
law 6166
subst 6155 6157 183 6165 6167
refl 6148
law 6169
subst 6154 6148 183 6168 6170
subst 6147 6148 6141 6152 6171
subst 6146 183 6141 6172 6137
subst 6140 6142 0 6144 6173
subst 6139 6066 0 6174 6137
subst 4212 6066 270 6138 6175
imp 2361 1496
imp 6177 89
imp 6178 89
all 6179
imp 6180 89
imp 6181 6078
imp 6182 89
imp 6183 89
imp 1494 6184
imp 6185 89
imp 6186 89
imp 2347 6187
imp 6188 89
imp 6189 89
all 6190
imp 6191 89
spec 6109 1 6110
imp 4385 942
imp 4733 1426
imp 6195 89
imp 6196 89
imp 265 6197
imp 6198 89
imp 6199 89
all 6200
imp 6201 89
imp 6202 89
all 6203
imp 6204 89
imp 6205 5184
imp 6206 89
imp 6207 89
all 6208
imp 6209 89
imp 6210 6121
imp 6211 89
imp 6212 89
imp 5182 6213
imp 6214 89
imp 6215 89
imp 6194 6216
imp 6217 89
imp 6218 89
all 6219
imp 6220 89
imp 2515 2576
all 6222
all 6223
imp 6224 5082
imp 6225 89
imp 6226 89
imp 265 6227
imp 6228 89
imp 6229 89
all 6230
imp 6231 89
imp 6232 89
all 6233
imp 6234 89
= 184 3019
imp 6236 89
all 6237
imp 6238 89
imp 6239 2576
all 6240
all 6241
s 893
* 6243 5
s 6244
= 769 6245
imp 6246 89
all 6247
imp 6248 89
* 1 6245
+ 6250 127
= 17 6251
imp 6252 89
all 6253
imp 6254 89
imp 6255 89
imp 6249 6256
imp 6257 89
imp 6258 89
imp 6242 6259
imp 6260 89
imp 6261 89
imp 265 6262
imp 6263 89
imp 6264 89
all 6265
imp 6266 89
imp 6267 89
all 6268
imp 6269 89
imp 6270 206
spec 2592 17 2906
spec 6271 5 6272
imp 6239 305
all 6274
all 6275
= 2635 6245
imp 6277 89
all 6278
imp 6279 89
+ 6250 285
= 17 6281
imp 6282 89
all 6283
imp 6284 89
imp 6285 89
imp 6280 6286
imp 6287 89
imp 6288 89
imp 6276 6289
imp 6290 89
imp 6291 89
imp 265 6292
imp 6293 89
imp 6294 89
all 6295
imp 6296 89
imp 6297 89
all 6298
imp 6299 89
subst 6300 142 0 2906 2906
mp 6235 6273 6301
subst 6221 5 0 6302 2906
mp 6192 6193 6303
subst 119 0 270 6176 6304
mp 5094 2906 6305
intro 6306
mp 1578 6065 6307
intro 6308
dne 6309
intro 6310
intro 6311
gen 6312
gen 6313
intro 6314
gen 6315
mp 5100 5229 6316
intro 6317
intro 6318
gen 6319
gen 6320
gen 6321
mp 2634 5066 6322
intro 6323
imp 947 2576
all 6325
all 6326
imp 6327 982
imp 6328 89
imp 6329 89
imp 265 6330
imp 6331 89
imp 6332 89
all 6333
imp 6334 89
imp 6335 89
all 6336
imp 6337 89
= 5 6145
imp 6339 89
imp 6338 6340
imp 6341 89
imp 6342 89
all 6343
imp 6224 2535
imp 6345 89
imp 6346 89
imp 265 6347
imp 6348 89
imp 6349 89
all 6350
imp 6351 89
imp 6352 89
all 6353
imp 6354 89
imp 1256 2576
all 6356
all 6357
imp 6358 1426
imp 6359 89
imp 6360 89
imp 265 6361
imp 6362 89
imp 6363 89
all 6364
imp 6365 89
imp 6366 89
all 6367
imp 6368 89
imp 6369 6340
imp 6370 89
imp 6371 89
all 6372
imp 6373 89
imp 6355 6374
imp 6344 89
imp 2590 6376
all 6377
spec 1160 0 2906
spec 6378 5 6379
spec 6375 1 6380
mp 2590 6381 2906
mul0 1
law 6383
subst 1910 6145 0 6384 2906
intro 6385
mp 6339 2906 2906
intro 6387
intro 6388
mp 6341 2906 6389
intro 6390
dne 6391
mp 6339 6386 6392
intro 6393
mp 6338 2906 2906
intro 6395
intro 6396
mp 6341 2906 6397
intro 6398
dne 6399
mp 6338 6394 6400
intro 6401
mp 6342 6402 2906
mp 940 2906 6403
intro 6404
gen 6405
mp 6344 6382 6406
intro 6407
dne 6408
intro 6409
gen 6410
gen 6411
mp 2593 6324 6412
intro 6413
imp 939 942
imp 1493 942
imp 1259 1426
imp 6417 89
imp 6418 89
imp 265 6419
imp 6420 89
imp 6421 89
all 6422
imp 6423 89
imp 6424 89
all 6425
imp 6426 89
imp 6427 1496
imp 6428 89
imp 6429 89
all 6430
imp 6431 89
imp 1506 1011
imp 1004 6433
imp 6434 89
imp 6432 6435
imp 6436 89
imp 6437 89
imp 6416 6438
imp 6439 89
imp 6440 89
imp 6415 6441
imp 6442 89
imp 6443 942
imp 1339 1496
imp 6445 89
imp 6446 89
all 6447
imp 6448 89
imp 1506 1347
imp 1308 6450
imp 6451 89
imp 6449 6452
imp 6453 89
imp 6454 89
imp 1494 6455
imp 6456 89
imp 6457 89
imp 2445 6458
imp 6459 89
imp 6460 940
all 6461
spec 1521 17 2906
spec 6462 5 6463
spec 6444 1 6464
mp 1518 6465 2906
mp 940 2906 6466
intro 6467
gen 6468
mp 2556 2906 6469
intro 6470
dne 6471
intro 6472
gen 6473
gen 6474
mp 2560 6414 6475
intro 6476
* 142 621
s 6478
+ 6479 1
= 6480 2521
imp 6481 89
all 6482
imp 6483 89
+ 2526 6478
= 17 6485
imp 6486 89
all 6487
imp 6488 89
imp 6489 89
imp 6484 6490
imp 6491 89
imp 6492 89
imp 2518 6493
imp 6494 89
imp 6495 89
imp 265 6496
imp 6497 89
imp 6498 89
all 6499
imp 6500 89
imp 6501 89
all 6502
imp 6503 89
imp 6239 963
all 6505
all 6506
= 323 6245
imp 6508 89
all 6509
imp 6510 89
+ 6250 142
= 17 6512
imp 6513 89
all 6514
imp 6515 89
imp 6516 89
imp 6511 6517
imp 6518 89
imp 6519 89
imp 6507 6520
imp 6521 89
imp 6522 89
imp 265 6523
imp 6524 89
imp 6525 89
all 6526
imp 6527 89
imp 6528 89
all 6529
imp 6530 89
imp 6507 6259
imp 6532 89
imp 6533 89
imp 265 6534
imp 6535 89
imp 6536 89
all 6537
imp 6538 89
imp 6539 89
all 6540
imp 6541 89
imp 6542 119
imp 6531 6543
imp 5902 1325
all 6545
all 6546
= 323 5908
imp 6548 89
all 6549
imp 6550 89
+ 5913 142
= 17 6552
imp 6553 89
all 6554
imp 6555 89
imp 6556 89
imp 6551 6557
imp 6558 89
imp 6559 89
imp 6547 6560
imp 6561 89
imp 6562 89
imp 265 6563
imp 6564 89
imp 6565 89
all 6566
imp 6567 89
imp 6568 89
all 6569
imp 6570 89
= 769 5908
imp 6572 89
all 6573
imp 6574 89
+ 5913 127
= 17 6576
imp 6577 89
all 6578
imp 6579 89
imp 6580 89
imp 6575 6581
imp 6582 89
imp 6583 89
imp 6547 6584
imp 6585 89
imp 6586 89
imp 265 6587
imp 6588 89
imp 6589 89
all 6590
imp 6591 89
imp 6592 89
all 6593
imp 6594 89
imp 6595 119
imp 6571 6596
all 6597
imp 1600 1174
imp 6599 89
imp 6600 89
imp 265 6601
imp 6602 89
imp 6603 89
all 6604
imp 6605 89
imp 6606 89
all 6607
imp 6608 89
imp 1611 119
imp 6609 6610
all 6611
all 6612
spec 1190 127 2906
spec 6613 183 6614
spec 6598 1 6615
spec 6544 2547 6616
mp 2546 6617 2906
* 127 628
s 6619
+ 6620 1
= 6621 6245
imp 6622 89
all 6623
imp 6624 89
+ 6250 6619
= 17 6626
imp 6627 89
all 6628
imp 6629 89
imp 6630 89
imp 6625 6631
imp 6632 89
imp 6633 89
imp 6507 6634
imp 6635 89
imp 6636 89
imp 265 6637
imp 6638 89
imp 6639 89
all 6640
imp 6641 89
imp 6642 89
all 6643
imp 6644 89
imp 6427 6645
imp 787 1325
all 6647
all 6648
imp 6649 881
imp 6650 89
imp 6651 89
imp 265 6652
imp 6653 89
imp 6654 89
all 6655
imp 6656 89
imp 6657 89
all 6658
imp 6659 89
imp 897 1325
all 6661
all 6662
s 5473
+ 6664 1
= 6665 906
imp 6666 89
all 6667
imp 6668 89
+ 911 5473
= 17 6670
imp 6671 89
all 6672
imp 6673 89
imp 6674 89
imp 6669 6675
imp 6676 89
imp 6677 89
imp 6663 6678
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
imp 6660 6689
all 6690
spec 934 127 2906
spec 6691 17 6692
spec 6646 5 6693
mp 1185 6694 2906
mp 6504 6618 6695
intro 6696
intro 6697
gen 6698
gen 6699
gen 6700
gen 6701
mp 2554 6477 6702
intro 6703
= 8 51
imp 6705 89
all 6706
imp 6707 89
imp 6708 89
imp 2049 89
spec 2476 1 2906
spec 2475 51 6711
spec 125 1 2906
spec 124 51 6713
spec 2410 1 2906
mp 2049 6715 2906
mp 1092 6714 6716
mp 6708 2906 6717
intro 6718
mp 6710 6712 6719
mp 2510 2906 6720
intro 6721
spec 2483 1 2906
spec 2482 51 6723
mp 6708 6724 2906
mp 2510 2906 6725
intro 6726
mp 6709 6722 6727
intro 6728
dne 6729
gen 6730
mp 2511 6704 6731
intro 6732
imp 1437 2661
imp 6734 89
imp 6735 89
all 6736
imp 6737 89
imp 1446 1347
imp 1308 6739
imp 6740 89
imp 6738 6741
imp 6742 89
imp 6743 89
imp 1410 6744
imp 6745 89
imp 6746 89
imp 1408 6747
imp 6748 89
imp 6749 1408
imp 1634 1596
all 6751
imp 2620 2347
all 6753
all 6754
spec 1526 127 2906
spec 6755 17 6756
spec 6752 5 6757
spec 6750 1 6758
mp 1022 6759 2906
mp 939 6760 2906
mp 940 2906 6761
intro 6762
gen 6763
mp 1024 2906 6764
intro 6765
dne 6766
intro 6767
gen 6768
intro 6769
gen 6770
gen 6771
mp 2484 6733 6772
intro 6773
imp 939 1493
imp 942 1493
= 1150 127
imp 6777 89
imp 5217 6778
imp 6779 89
imp 6780 89
all 6781
imp 6782 89
imp 1827 89
imp 1005 6784
imp 1004 6785
imp 6786 89
imp 6783 6787
imp 6788 89
imp 6789 89
imp 6776 6790
imp 6791 89
imp 6792 89
imp 6775 6793
imp 6794 89
imp 1407 1493
imp 1409 1493
imp 269 1325
all 6798
all 6799
imp 6800 1080
imp 6801 89
imp 6802 89
imp 265 6803
imp 6804 89
imp 6805 89
all 6806
imp 6807 89
imp 6808 89
all 6809
imp 6810 89
imp 6811 2661
imp 6812 89
imp 6813 89
all 6814
imp 6815 89
imp 6816 6741
imp 6817 89
imp 6818 89
imp 6797 6819
imp 6820 89
imp 6821 89
imp 6796 6822
imp 6823 89
imp 6824 942
imp 1462 6825
imp 2120 1534
= 1150 621
imp 6828 89
imp 5825 6829
imp 6830 89
imp 6831 89
all 6832
imp 6833 89
= 2167 127
imp 6835 89
all 6836
imp 6837 89
imp 6838 89
imp 2121 6839
imp 2108 6840
imp 6841 89
imp 6834 6842
imp 6843 89
imp 6844 89
imp 6827 6845
imp 6846 89
imp 6847 89
imp 6069 6848
imp 6849 89
= 142 5
imp 2694 6851
imp 6850 6852
all 6853
all 6854
= 1150 628
imp 6856 89
imp 4550 6857
imp 6858 89
imp 6859 89
all 6860
imp 6861 89
= 4406 127
imp 6863 89
all 6864
imp 6865 89
imp 6866 89
imp 3520 6867
imp 3230 6868
imp 6869 89
imp 6862 6870
imp 6871 89
imp 6872 89
imp 3696 6873
imp 6874 89
imp 6875 89
imp 4536 6876
imp 6877 89
imp 4451 1635
imp 6878 6879
all 6880
all 6881
all 6882
imp 5472 1568
imp 6884 89
imp 6885 89
all 6886
imp 6887 89
= 2815 127
imp 6889 89
all 6890
imp 6891 89
imp 6892 89
imp 1578 6893
imp 2814 6894
imp 6895 89
imp 6888 6896
imp 6897 89
imp 6898 89
imp 1535 6899
imp 6900 89
imp 6901 89
imp 5455 6902
imp 6903 89
imp 2831 1635
imp 6904 6905
all 6906
all 6907
all 6908
all 6909
spec 1642 127 2906
spec 6910 17 6911
spec 6883 5 6912
spec 6855 1 6913
spec 1638 0 6914
spec 6826 17 6915
mp 1022 6916 2906
intro 5861
mp 6775 2906 6918
mp 6776 2906 6918
imp 5103 309
imp 6921 89
imp 6922 89
imp 265 6923
imp 6924 89
imp 6925 89
all 6926
imp 6927 89
imp 6928 89
all 6929
imp 6930 89
* 51 17
= 6932 17
imp 6933 89
imp 6931 6934
imp 6935 89
spec 6781 51 2906
spec 320 127 2906
mp 6931 2906 6938
spec 56 17 2906
mp 6933 6939 6940
intro 6941
mp 6936 6937 6942
intro 6943
mp 6783 2906 6944
intro 2906
intro 6946
mp 6786 6945 6947
intro 6948
mp 6789 6920 6949
intro 6950
mp 6792 6919 6951
intro 6952
mp 6795 6917 6953
mp 940 2906 6954
intro 6955
gen 6956
mp 1024 2906 6957
intro 6958
dne 6959
intro 6960
gen 6961
intro 6962
gen 6963
gen 6964
mp 2477 6774 6965
intro 6966
imp 1611 2661
imp 6968 89
imp 6969 89
all 6970
imp 6971 89
imp 1446 1623
imp 1577 6973
imp 6974 89
imp 6972 6975
imp 6976 89
imp 6977 89
imp 5380 6978
imp 6979 89
imp 6980 89
imp 1596 6981
imp 6982 89
imp 6983 89
all 6984
imp 6985 89
imp 6986 1684
= 52 17
imp 6988 89
imp 6427 6989
imp 6990 89
imp 6991 89
all 6992
imp 6993 89
= 1006 51
imp 6995 89
all 6996
imp 6997 89
imp 6998 89
imp 2302 6999
imp 1004 7000
imp 7001 89
imp 6994 7002
imp 7003 89
imp 7004 89
imp 5182 7005
imp 7006 89
imp 7007 89
imp 6415 7008
imp 7009 89
imp 1407 1409
imp 942 1409
imp 1382 995
imp 7013 89
imp 7014 89
all 7015
imp 7016 89
imp 7017 2453
imp 7018 89
imp 7019 89
imp 7012 7020
imp 7021 89
imp 7022 89
imp 7011 7023
imp 7024 89
imp 2377 4339
all 7026
imp 7025 7027
imp 4400 2327
imp 7029 89
imp 7030 89
all 7031
imp 7032 89
imp 2121 4411
imp 3230 7034
imp 7035 89
imp 7033 7036
imp 7037 89
imp 7038 89
imp 2681 7039
imp 7040 89
imp 7041 89
imp 4386 7042
imp 7043 89
imp 7044 89
all 7045
imp 7046 89
imp 7047 1647
all 7048
imp 6983 7049
all 7050
imp 2834 1647
all 7052
imp 2620 7053
all 7054
all 7055
spec 1653 127 2906
spec 7056 5 7057
spec 7051 17 7058
spec 7028 51 7059
imp 206 1409
imp 1382 2414
imp 7062 89
imp 7063 89
all 7064
imp 7065 89
= 1342 51
imp 7067 89
all 7068
imp 7069 89
imp 7070 89
imp 207 7071
imp 1308 7072
imp 7073 89
imp 7066 7074
imp 7075 89
imp 7076 89
imp 7061 7077
imp 7078 89
imp 7079 89
imp 7011 7080
imp 7081 89
imp 6427 7082
imp 1308 7083
imp 1611 2414
imp 7085 89
imp 7086 89
all 7087
imp 7088 89
= 1579 51
imp 7090 89
all 7091
imp 7092 89
imp 7093 89
imp 207 7094
imp 1577 7095
imp 7096 89
imp 7089 7097
imp 7098 89
imp 7099 89
imp 2412 7100
imp 7101 89
imp 7102 89
imp 1596 7103
imp 7104 89
imp 6660 7105
imp 1577 7106
all 7107
spec 2439 127 2906
spec 7108 17 7109
spec 7084 5 7110
mp 1004 7111 2906
mp 1185 7112 2906
mp 7010 7060 7113
spec 6987 1 7114
mp 2464 7115 2906
intro 7116
intro 7117
gen 7118
gen 7119
intro 7120
gen 7121
gen 7122
mp 2471 6967 7123
intro 7124
= 250 51
imp 7126 89
all 7127
imp 7128 89
spec 196 51 2906
imp 739 2718
imp 1004 7131
imp 123 2718
imp 2444 7133
all 7134
spec 140 249 2906
spec 7135 17 7136
spec 7132 51 7137
mp 1505 7138 2906
mp 1491 7139 2906
mp 7129 7130 7140
intro 7141
dne 7142
intro 7143
mp 1492 2906 7144
spec 4214 1 4215
imp 1149 361
imp 1205 361
all 7148
spec 2394 17 2906
spec 4268 17 4273
mp 4266 7151 4275
mp 1505 7152 2906
mp 602 7150 7153
spec 7149 5 7154
spec 7147 1 7155
mp 892 7156 2906
mp 361 7146 7157
refl 1
law 7159
subst 2719 1 0 2906 7160
mp 4212 7158 7161
intro 7162
mp 206 7163 2906
intro 7164
dne 7165
intro 7166
mp 2412 2906 7167
imp 53 89
imp 892 7169
imp 7170 89
spec 2417 1 2906
mp 892 2906 2906
spec 53 1 2906
mp 53 7173 7174
intro 7175
mp 7171 7172 7176
intro 7177
mp 2419 2906 7178
= 17 51
= 51 17
spec 4927 17 4928
mp 1505 7182 2906
refl 17
law 7184
subst 1684 17 51 2906 7185
mp 7181 7183 7186
intro 7187
spec 2410 17 2906
mp 2423 7189 2906
mp 7180 7188 7190
intro 7191
intro 7192
intro 7193
mp 2426 7179 7194
intro 7195
mp 2429 7168 7196
intro 7197
mp 2432 7145 7198
intro 7199
intro 7200
intro 7201
gen 7202
gen 7203
gen 7204
mp 2440 7125 7205
intro 7206
spec 2408 1 2906
spec 2407 51 7208
mp 2049 7209 2906
spec 97 1 2906
mp 97 7210 7211
intro 7212
gen 7213
mp 2411 7207 7214
intro 7215
imp 393 1910
imp 136 7217
spec 229 5 2906
spec 7218 1 7219
imp 207 136
imp 1043 7221
spec 2398 5 2906
spec 7222 1 7223
mp 1039 7224 2906
mp 207 7225 2906
mp 123 7220 7226
spec 2398 1 2906
spec 2397 5 7228
mp 397 7229 2906
mp 2302 7230 2906
mp 219 7227 7231
mp 119 2906 7232
intro 7233
subst 119 0 5 5871 2906
intro 7235
= 48 17
imp 7237 89
all 7238
imp 7239 89
spec 2404 5 2906
subst 525 1 0 2906 2906
mp 7240 7241 7242
mp 940 7236 7243
subst 2719 1 5 7244 7160
mp 119 2906 7245
intro 7246
mp 207 7234 7247
intro 7248
dne 7249
mp 119 2906 7250
intro 7251
subst 1910 0 1 7161 2906
intro 7253
spec 2404 1 2906
subst 397 5 0 2906 2906
mp 2403 7255 7256
mp 206 7254 7257
mp 119 2906 7258
intro 7259
mp 2302 7252 7260
intro 7261
dne 7262
intro 7263
intro 7264
gen 7265
gen 7266
mp 2409 7216 7267
intro 7268
spec 49 1 2906
* 0 5
= 1 7271
refl 48
law 7273
subst 7272 48 5 2906 7274
subst 1910 48 0 7270 7275
mp 940 2906 7276
intro 7277
gen 7278
mp 2402 2906 7279
intro 7280
dne 7281
intro 7282
gen 7283
mp 2405 7269 7284
intro 7285
+ 163 1
= 7287 17
imp 7288 89
all 7289
imp 7290 89
= 128 163
imp 7292 89
all 7293
imp 7294 89
= 143 161
imp 7296 89
all 7297
imp 7298 89
= 162 5
imp 7300 89
all 7301
imp 7302 89
imp 7303 739
imp 7299 7304
= 1403 17
imp 7306 89
all 7307
imp 7308 89
= 1403 5
imp 7310 89
all 7311
imp 7312 89
imp 123 7313
imp 7309 7314
all 7315
spec 140 17 2906
spec 7316 70 7317
spec 7305 5 7318
= 143 1801
imp 7320 89
all 7321
imp 7322 89
imp 361 7323
spec 388 17 2906
spec 7324 1 7325
spec 5855 1 5856
spec 112 1 2906
mp 112 7327 7328
subst 206 0 1 2906 5861
mp 206 2906 7330
intro 7331
mp 4213 7329 7332
mp 361 7326 7333
mp 7295 7319 7334
= 163 1
imp 7336 7303
spec 125 70 2906
spec 7337 5 7338
mp 1036 7339 2906
mp 7291 7335 7340
intro 7341
* 17 0
mul0 17
law 7344
= 163 370
refl 70
law 7347
subst 7346 1 0 2906 7348
subst 7336 7343 0 7345 7349
= 1 163
subst 7351 70 5 2906 7348
subst 1910 70 0 7350 7352
mp 940 2906 7353
intro 7354
mp 207 7342 7355
mp 132 2906 7356
intro 7357
gen 7358
mp 1038 2906 7359
intro 7360
dne 7361
intro 7362
intro 7363
gen 7364
gen 7365
mp 2399 7286 7366
intro 7367
imp 1119 361
all 7369
imp 2392 7370
all 7371
imp 1091 361
all 7373
ind 2392
imp 269 877
all 7376
all 7377
imp 7378 1080
imp 7379 89
imp 7380 89
imp 265 7381
imp 7382 89
imp 7383 89
all 7384
imp 7385 89
imp 7386 89
all 7387
imp 7388 89
imp 7389 1092
spec 1094 5 2906
spec 7390 1 7391
mp 1091 7392 2906
subst 2719 1 51 7393 7160
spec 107 51 2906
subst 361 51 1 7394 7395
intro 7396
gen 7397
mp 7374 7375 7398
* 1 142
= 5 7400
imp 7401 89
imp 6427 7402
imp 7403 89
imp 7404 89
all 7405
imp 7406 89
imp 2546 7407
imp 897 963
all 7409
all 7410
imp 7411 1108
imp 7412 89
imp 7413 89
imp 265 7414
imp 7415 89
imp 7416 89
all 7417
imp 7418 89
imp 7419 89
all 7420
imp 7421 89
* 1 285
= 5 7423
imp 7424 89
imp 1339 7425
imp 7426 89
imp 7427 89
all 7428
imp 7429 89
imp 7422 7430
all 7431
spec 1160 17 2906
spec 7432 5 7433
spec 7408 1 7434
mp 1119 7435 2906
mp 1151 2906 2906
intro 7437
intro 7438
mp 1153 2906 7439
intro 7440
dne 7441
subst 1647 5 1150 7442 4938
spec 368 1 2906
spec 367 127 7444
imp 6427 361
spec 7446 1 2906
mp 1149 2906 2906
intro 7448
intro 7449
mp 1153 2906 7450
intro 7451
dne 7452
mp 1149 7447 7453
mp 361 7445 7454
mp 473 7455 2906
subst 361 1150 5 7443 7456
mp 332 2906 7457
intro 7458
gen 7459
mp 1156 7436 7460
intro 7461
dne 7462
intro 7463
gen 7464
intro 7465
gen 7466
mp 7372 7399 7467
intro 7468
gen 7469
mp 2395 7368 7470
intro 7471
= 127 18
imp 6205 2327
imp 7474 89
imp 7475 89
all 7476
imp 7477 89
imp 7478 7036
imp 7479 89
imp 7480 89
imp 2325 7481
imp 7482 89
imp 7483 89
imp 6194 7484
imp 7485 89
imp 7486 89
all 7487
= 142 2221
imp 2773 2120
imp 3050 2791
all 7491
all 7492
imp 7493 3749
imp 7494 89
imp 7495 89
imp 265 7496
imp 7497 89
imp 7498 89
all 7499
imp 7500 89
imp 7501 89
all 7502
imp 7503 89
imp 7504 3763
imp 7505 89
imp 7506 89
all 7507
imp 7508 89
imp 3769 2820
imp 2814 7510
imp 7511 89
imp 7509 7512
imp 7513 89
imp 7514 89
imp 3733 7515
imp 7516 89
imp 7517 89
imp 7490 7518
imp 7519 89
imp 7520 89
all 7521
imp 7522 89
imp 3848 940
imp 2873 3866
imp 7525 89
imp 7526 89
all 7527
imp 7528 89
imp 3872 2888
imp 2882 7530
imp 7531 89
imp 7529 7532
imp 7533 89
imp 7534 89
imp 7524 7535
imp 7536 89
imp 7537 89
imp 2842 7538
imp 7539 89
imp 7540 89
all 7541
imp 7542 89
+ 142 127
= 1 7544
imp 7543 7545
imp 4385 2222
imp 3643 2222
imp 2231 3067
all 7549
all 7550
imp 7551 2252
imp 7552 89
imp 7553 89
imp 265 7554
imp 7555 89
imp 7556 89
all 7557
imp 7558 89
imp 7559 89
all 7560
imp 7561 89
= 2264 3672
imp 7563 89
imp 7562 7564
imp 7565 89
imp 7566 89
all 7567
imp 7568 89
= 4406 69
imp 7570 89
all 7571
imp 7572 89
imp 7573 89
imp 3680 7574
imp 3230 7575
imp 7576 89
imp 7569 7577
imp 7578 89
imp 7579 89
imp 7548 7580
imp 7581 89
imp 7582 89
imp 7547 7583
imp 7584 89
= 7544 0
imp 2773 7586
imp 3732 7586
+ 1309 827
= 184 7589
imp 7590 89
all 7591
imp 7592 89
imp 7593 2791
all 7594
all 7595
+ 794 628
s 7597
* 7598 5
s 7599
= 769 7600
imp 7601 89
all 7602
imp 7603 89
* 1 7600
+ 7605 127
= 17 7606
imp 7607 89
all 7608
imp 7609 89
imp 7610 89
imp 7604 7611
imp 7612 89
imp 7613 89
imp 7596 7614
imp 7615 89
imp 7616 89
imp 265 7617
imp 7618 89
imp 7619 89
all 7620
imp 7621 89
imp 7622 89
all 7623
imp 7624 89
imp 7625 3763
imp 7626 89
imp 7627 89
all 7628
imp 7629 89
imp 7630 7512
imp 7631 89
imp 7632 89
imp 7588 7633
imp 7634 89
imp 7635 89
imp 7587 7636
imp 7637 89
= 3864 0
imp 7639 940
* 1309 827
= 64 7641
imp 7642 89
imp 2967 7643
imp 7644 89
imp 7645 89
all 7646
imp 7647 89
imp 7639 89
imp 7649 2982
imp 2976 7650
imp 7651 89
imp 7648 7652
imp 7653 89
imp 7654 89
imp 7640 7655
imp 7656 89
imp 7657 89
imp 2936 7658
imp 7659 89
imp 7660 89
all 7661
imp 7662 89
+ 285 142
= 1 7664
imp 7663 7665
all 7666
imp 7638 7667
= 7641 0
imp 7669 940
* 1536 1309
= 64 7671
imp 7672 89
imp 3192 7673
imp 7674 89
imp 7675 89
all 7676
imp 7677 89
imp 7669 89
imp 7679 3207
imp 3201 7680
imp 7681 89
imp 7678 7682
imp 7683 89
imp 7684 89
imp 7670 7685
imp 7686 89
imp 7687 89
imp 3161 7688
imp 7689 89
imp 7690 89
all 7691
imp 7692 89
imp 7693 1647
all 7694
imp 7540 7695
all 7696
imp 5752 1647
all 7698
imp 2993 7699
all 7700
all 7701
spec 1653 628 2906
spec 7702 2265 7703
spec 7697 2221 7704
spec 7668 59 7705
= 1438 628
imp 7707 89
imp 4550 7708
imp 7709 89
imp 7710 89
all 7711
imp 7712 89
= 4406 17
imp 7714 89
all 7715
imp 7716 89
imp 7717 89
imp 3520 7718
imp 3230 7719
imp 7720 89
imp 7713 7721
imp 7722 89
imp 7723 89
imp 3696 7724
imp 7725 89
imp 7726 89
imp 4536 7727
imp 7728 89
imp 2773 1534
imp 3785 1534
imp 3014 2791
all 7732
all 7733
imp 7734 3660
imp 7735 89
imp 7736 89
imp 265 7737
imp 7738 89
imp 7739 89
all 7740
imp 7741 89
imp 7742 89
all 7743
imp 7744 89
= 1150 794
imp 7746 89
imp 7745 7747
imp 7748 89
imp 7749 89
all 7750
imp 7751 89
imp 3808 6893
imp 2814 7753
imp 7754 89
imp 7752 7755
imp 7756 89
imp 7757 89
imp 7731 7758
imp 7759 89
imp 7760 89
imp 7730 7761
imp 7762 89
imp 5472 3514
imp 7764 89
imp 7765 89
all 7766
imp 7767 89
imp 3520 2820
imp 2814 7769
imp 7770 89
imp 7768 7771
imp 7772 89
imp 7773 89
imp 3696 7774
imp 7775 89
imp 7776 89
imp 5455 7777
imp 7778 89
* 1 163
= 7780 3761
imp 7781 89
imp 7625 7782
imp 7783 89
imp 7784 89
all 7785
imp 7786 89
= 2815 163
imp 7788 89
all 7789
imp 7790 89
imp 7791 89
imp 3769 7792
imp 2814 7793
imp 7794 89
imp 7787 7795
imp 7796 89
imp 7797 89
imp 7588 7798
imp 7799 89
imp 7800 89
imp 7587 7801
imp 7802 89
imp 7779 7803
imp 7763 7804
imp 3520 7805
imp 3808 7806
imp 3252 7807
imp 2841 2120
imp 3888 2120
imp 3050 2859
all 7811
all 7812
imp 7813 3749
imp 7814 89
imp 7815 89
imp 265 7816
imp 7817 89
imp 7818 89
all 7819
imp 7820 89
imp 7821 89
all 7822
imp 7823 89
= 1438 827
imp 7825 89
imp 7824 7826
imp 7827 89
imp 7828 89
all 7829
imp 7830 89
= 2883 17
imp 7832 89
all 7833
imp 7834 89
imp 7835 89
imp 3911 7836
imp 2882 7837
imp 7838 89
imp 7831 7839
imp 7840 89
imp 7841 89
imp 7810 7842
imp 7843 89
imp 7844 89
imp 7809 7845
imp 7846 89
imp 5512 3802
imp 7848 89
imp 7849 89
all 7850
imp 7851 89
imp 3808 2888
imp 2882 7853
imp 7854 89
imp 7852 7855
imp 7856 89
imp 7857 89
imp 7731 7858
imp 7859 89
imp 7860 89
imp 5496 7861
imp 7862 89
= 7664 0
imp 2841 7864
imp 3848 7864
+ 1536 1309
= 184 7867
imp 7868 89
all 7869
imp 7870 89
imp 7871 2859
all 7872
all 7873
s 2227
* 7875 5
s 7876
= 769 7877
imp 7878 89
all 7879
imp 7880 89
* 1 7877
+ 7882 127
= 17 7883
imp 7884 89
all 7885
imp 7886 89
imp 7887 89
imp 7881 7888
imp 7889 89
imp 7890 89
imp 7874 7891
imp 7892 89
imp 7893 89
imp 265 7894
imp 7895 89
imp 7896 89
all 7897
imp 7898 89
imp 7899 89
all 7900
imp 7901 89
= 2264 3864
imp 7903 89
imp 7902 7904
imp 7905 89
imp 7906 89
all 7907
imp 7908 89
= 2883 69
imp 7910 89
all 7911
imp 7912 89
imp 7913 89
imp 3872 7914
imp 2882 7915
imp 7916 89
imp 7909 7917
imp 7918 89
imp 7919 89
imp 7866 7920
imp 7921 89
imp 7922 89
imp 7865 7923
imp 7924 89
imp 7863 7925
imp 7847 7926
imp 3808 7927
imp 3911 7928
imp 3263 7929
all 7930
imp 2935 3511
imp 3993 3511
imp 3124 2953
all 7934
all 7935
imp 7936 4229
imp 7937 89
imp 7938 89
imp 265 7939
imp 7940 89
imp 7941 89
all 7942
imp 7943 89
imp 7944 89
all 7945
imp 7946 89
= 1438 1309
imp 7948 89
imp 7947 7949
imp 7950 89
imp 7951 89
all 7952
imp 7953 89
= 2977 17
imp 7955 89
all 7956
imp 7957 89
imp 7958 89
imp 4016 7959
imp 2976 7960
imp 7961 89
imp 7954 7962
imp 7963 89
imp 7964 89
imp 7933 7965
imp 7966 89
imp 7967 89
imp 7932 7968
imp 7969 89
imp 4759 3905
imp 7971 89
imp 7972 89
all 7973
imp 7974 89
imp 3911 2982
imp 2976 7976
imp 7977 89
imp 7975 7978
imp 7979 89
imp 7980 89
imp 3889 7981
imp 7982 89
imp 7983 89
imp 4745 7984
imp 7985 89
+ 621 17
= 7987 0
imp 2935 7988
imp 7639 7988
+ 2129 794
= 184 7991
imp 7992 89
all 7993
imp 7994 89
imp 7995 2953
all 7996
all 7997
+ 1309 621
s 7999
* 8000 5
s 8001
= 769 8002
imp 8003 89
all 8004
imp 8005 89
* 1 8002
+ 8007 127
= 17 8008
imp 8009 89
all 8010
imp 8011 89
imp 8012 89
imp 8006 8013
imp 8014 89
imp 8015 89
imp 7998 8016
imp 8017 89
imp 8018 89
imp 265 8019
imp 8020 89
imp 8021 89
all 8022
imp 8023 89
imp 8024 89
all 8025
imp 8026 89
= 2264 7641
imp 8028 89
imp 8027 8029
imp 8030 89
imp 8031 89
all 8032
imp 8033 89
= 2977 69
imp 8035 89
all 8036
imp 8037 89
imp 8038 89
imp 7649 8039
imp 2976 8040
imp 8041 89
imp 8034 8042
imp 8043 89
imp 8044 89
imp 7990 8045
imp 8046 89
imp 8047 89
imp 7989 8048
imp 8049 89
imp 7986 8050
imp 7970 8051
imp 3911 8052
imp 4016 8053
imp 3360 8054
all 8055
all 8056
= 59 3051
imp 8058 89
all 8059
imp 8060 89
= 1 2129
imp 2090 8062
imp 8061 8063
all 8064
imp 8065 89
imp 3201 8066
imp 8067 89
imp 5659 1409
= 1438 1536
imp 8070 89
imp 5619 8071
imp 8072 89
imp 8073 89
all 8074
imp 8075 89
= 3202 17
imp 8077 89
all 8078
imp 8079 89
imp 8080 89
imp 5668 8081
imp 3201 8082
imp 8083 89
imp 8076 8084
imp 8085 89
imp 8086 89
imp 8069 8087
imp 8088 89
imp 8089 89
imp 5603 8090
imp 8091 89
imp 3800 4010
imp 8093 89
imp 8094 89
all 8095
imp 8096 89
imp 4016 3207
imp 3201 8098
imp 8099 89
imp 8097 8100
imp 8101 89
imp 8102 89
imp 3994 8103
imp 8104 89
imp 8105 89
imp 3784 8106
imp 8107 89
imp 3160 2222
imp 7669 2222
imp 2231 3178
all 8111
all 8112
imp 8113 2252
imp 8114 89
imp 8115 89
imp 265 8116
imp 8117 89
imp 8118 89
all 8119
imp 8120 89
imp 8121 89
all 8122
imp 8123 89
= 2264 7671
imp 8125 89
imp 8124 8126
imp 8127 89
imp 8128 89
all 8129
imp 8130 89
= 3202 69
imp 8132 89
all 8133
imp 8134 89
imp 8135 89
imp 7679 8136
imp 3201 8137
imp 8138 89
imp 8131 8139
imp 8140 89
imp 8141 89
imp 8110 8142
imp 8143 89
imp 8144 89
imp 8109 8145
imp 8146 89
imp 8108 8147
imp 8092 8148
imp 4016 8149
imp 5668 8150
imp 8068 8151
all 8152
all 8153
all 8154
= 59 2775
imp 8156 89
all 8157
imp 8158 89
= 1 3051
imp 2090 8160
imp 8159 8161
all 8162
imp 8163 89
imp 3322 8164
imp 8165 89
= 1536 0
imp 8167 89
imp 8167 1409
= 1438 2129
imp 8170 89
imp 3863 8171
imp 8172 89
imp 8173 89
all 8174
imp 8175 89
= 3323 17
imp 8177 89
all 8178
imp 8179 89
imp 8180 89
imp 8168 8181
imp 3322 8182
imp 8183 89
imp 8176 8184
imp 8185 89
imp 8186 89
imp 8169 8187
imp 8188 89
imp 8189 89
imp 3847 8190
imp 8191 89
imp 3903 1613
imp 8193 89
imp 8194 89
all 8195
imp 8196 89
imp 8197 5741
imp 8198 89
imp 8199 89
imp 2185 8200
imp 8201 89
imp 8202 89
imp 3887 8203
imp 8204 89
imp 3281 2222
* 1536 142
= 8207 0
imp 8208 2222
imp 2231 3299
all 8210
all 8211
imp 8212 2252
imp 8213 89
imp 8214 89
imp 265 8215
imp 8216 89
imp 8217 89
all 8218
imp 8219 89
imp 8220 89
all 8221
imp 8222 89
* 2129 285
= 2264 8224
imp 8225 89
imp 8223 8226
imp 8227 89
imp 8228 89
all 8229
imp 8230 89
imp 8208 89
= 3323 69
imp 8233 89
all 8234
imp 8235 89
imp 8236 89
imp 8232 8237
imp 3322 8238
imp 8239 89
imp 8231 8240
imp 8241 89
imp 8242 89
imp 8209 8243
imp 8244 89
imp 8245 89
imp 8206 8246
imp 8247 89
imp 8205 8248
imp 8192 8249
imp 1578 8250
imp 8168 8251
imp 8166 8252
all 8253
all 8254
all 8255
all 8256
= 59 2843
imp 8258 89
all 8259
imp 8260 89
= 1 2775
imp 2090 8262
imp 8261 8263
all 8264
imp 8265 89
imp 3408 8266
imp 8267 89
imp 3968 2161
imp 8269 89
imp 8270 89
all 8271
imp 8272 89
= 3409 17
imp 8274 89
all 8275
imp 8276 89
imp 8277 89
imp 2121 8278
imp 3408 8279
imp 8280 89
imp 8273 8281
imp 8282 89
imp 8283 89
imp 2128 8284
imp 8285 89
imp 8286 89
imp 3951 8287
imp 8288 89
imp 4008 1613
imp 8290 89
imp 8291 89
all 8292
imp 8293 89
imp 8294 4038
imp 8295 89
imp 8296 89
imp 2185 8297
imp 8298 89
imp 8299 89
imp 3992 8300
imp 8301 89
imp 3367 2222
imp 2231 3385
all 8304
all 8305
imp 8306 2252
imp 8307 89
imp 8308 89
imp 265 8309
imp 8310 89
imp 8311 89
all 8312
imp 8313 89
imp 8314 89
all 8315
imp 8316 89
imp 8317 2267
imp 8318 89
imp 8319 89
all 8320
imp 8321 89
= 3409 69
imp 8323 89
all 8324
imp 8325 89
imp 8326 89
imp 2273 8327
imp 3408 8328
imp 8329 89
imp 8322 8330
imp 8331 89
imp 8332 89
imp 2226 8333
imp 8334 89
imp 8335 89
imp 8303 8336
imp 8337 89
imp 8302 8338
imp 8289 8339
imp 1578 8340
imp 2121 8341
imp 8268 8342
all 8343
all 8344
all 8345
all 8346
all 8347
spec 2300 628 2906
spec 8348 621 8349
spec 8257 285 8350
spec 8155 127 8351
spec 8057 17 8352
spec 7931 5 8353
spec 7808 1 8354
mp 3241 8355 2906
mp 3520 8356 2906
mp 2121 8357 2906
mp 7729 8358 2906
mp 7486 8359 2906
mp 7585 7706 8360
spec 7546 142 8361
mp 7523 8362 2906
mp 7489 2906 8363
intro 8364
gen 8365
mp 7488 2906 8366
intro 8367
dne 8368
mp 7473 2906 8369
intro 8370
gen 8371
mp 2345 2906 8372
intro 8373
dne 8374
intro 8375
intro 8376
intro 8377
gen 8378
gen 8379
gen 8380
intro 8381
intro 8382
intro 8383
gen 8384
gen 8385
gen 8386
mp 2390 7472 8387
intro 8388
imp 4385 7586
imp 3643 7586
imp 7593 3067
all 8392
all 8393
imp 8394 7614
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
* 1 462
= 8406 3672
imp 8407 89
imp 8405 8408
imp 8409 89
imp 8410 89
all 8411
imp 8412 89
= 4406 462
imp 8414 89
all 8415
imp 8416 89
imp 8417 89
imp 3680 8418
imp 3230 8419
imp 8420 89
imp 8413 8421
imp 8422 89
imp 8423 89
imp 8391 8424
imp 8425 89
imp 8426 89
imp 8390 8427
imp 8428 89
imp 4550 2161
imp 8430 89
imp 8431 89
all 8432
imp 8433 89
imp 2121 7718
imp 3230 8435
imp 8436 89
imp 8434 8437
imp 8438 89
imp 8439 89
imp 2128 8440
imp 8441 89
imp 8442 89
imp 4536 8443
imp 8444 89
imp 2773 7864
imp 3732 7864
imp 7871 2791
all 8448
all 8449
imp 8450 7891
imp 8451 89
imp 8452 89
imp 265 8453
imp 8454 89
imp 8455 89
all 8456
imp 8457 89
imp 8458 89
all 8459
imp 8460 89
* 1 1895
= 8462 3761
imp 8463 89
imp 8461 8464
imp 8465 89
imp 8466 89
all 8467
imp 8468 89
= 2815 1895
imp 8470 89
all 8471
imp 8472 89
imp 8473 89
imp 3769 8474
imp 2814 8475
imp 8476 89
imp 8469 8477
imp 8478 89
imp 8479 89
imp 8447 8480
imp 8481 89
imp 8482 89
imp 8446 8483
imp 8484 89
= 2837 5
imp 8486 89
all 8487
imp 8488 89
imp 8489 2718
imp 2882 8490
spec 7135 794 7136
spec 8491 51 8492
mp 2814 8493 3598
mp 2773 8494 2906
mp 7129 7130 8495
intro 8496
dne 8497
intro 8498
mp 8446 2906 8499
= 0 3672
= 328 3761
imp 8502 89
all 8503
imp 8504 89
spec 4214 3672 4215
* 827 5
= 328 8507
imp 8508 89
all 8509
imp 8510 89
imp 361 8511
imp 4261 8512
spec 368 628 2906
spec 8513 621 8514
= 0 628
imp 8516 89
= 2 794
imp 8518 89
all 8519
imp 8520 89
spec 5855 628 5856
spec 112 628 2906
mp 8521 8522 8523
subst 206 0 628 2906 5861
mp 3785 2906 8525
intro 8526
mp 8517 8524 8527
mp 4323 8515 8528
mp 5846 8529 5865
mp 8505 8506 8530
= 1 3761
refl 3672
law 8533
subst 8532 3672 0 2906 8534
mp 8501 8531 8535
intro 8536
mp 3732 8537 2906
intro 8538
dne 8539
intro 8540
mp 8447 2906 8541
s 1895
+ 8543 1
= 8544 7600
imp 8545 89
all 8546
imp 8547 89
+ 7605 1895
= 17 8549
imp 8550 89
all 8551
imp 8552 89
imp 8553 89
imp 8548 8554
imp 8555 89
imp 8556 89
imp 8394 8557
imp 8558 89
imp 8559 89
imp 265 8560
imp 8561 89
imp 8562 89
all 8563
imp 8564 89
imp 8565 89
all 8566
imp 8567 89
* 59 462
= 8569 3672
imp 8570 89
imp 8568 8571
imp 8572 89
spec 8467 59 2906
= 1216 7877
imp 8575 89
all 8576
imp 8577 89
+ 7882 1214
= 17 8579
imp 8580 89
all 8581
imp 8582 89
imp 8583 89
imp 8578 8584
imp 8585 89
imp 8586 89
imp 8450 8587
imp 8588 89
imp 8589 89
imp 265 8590
imp 8591 89
imp 8592 89
all 8593
imp 8594 89
imp 8595 89
all 8596
imp 8597 89
imp 7745 8598
+ 2129 621
= 184 8600
imp 8601 89
all 8602
imp 8603 89
imp 8604 2859
all 8605
all 8606
* 621 127
s 8608
+ 8609 1
+ 1309 142
s 8611
* 8612 5
s 8613
= 8610 8614
imp 8615 89
all 8616
imp 8617 89
* 1 8614
+ 8619 8608
= 17 8620
imp 8621 89
all 8622
imp 8623 89
imp 8624 89
imp 8618 8625
imp 8626 89
imp 8627 89
imp 8607 8628
imp 8629 89
imp 8630 89
imp 265 8631
imp 8632 89
imp 8633 89
all 8634
imp 8635 89
imp 8636 89
all 8637
imp 8638 89
imp 4255 8639
all 8640
imp 3014 3067
all 8642
all 8643
imp 8644 4987
imp 8645 89
imp 8646 89
imp 265 8647
imp 8648 89
imp 8649 89
all 8650
imp 8651 89
imp 8652 89
all 8653
imp 8654 89
imp 787 2953
all 8656
all 8657
imp 8658 881
imp 8659 89
imp 8660 89
imp 265 8661
imp 8662 89
imp 8663 89
all 8664
imp 8665 89
imp 8666 89
all 8667
imp 8668 89
+ 3051 621
= 184 8670
imp 8671 89
all 8672
imp 8673 89
imp 8674 2953
all 8675
all 8676
+ 1536 142
s 8678
* 8679 5
s 8680
= 1216 8681
imp 8682 89
all 8683
imp 8684 89
* 1 8681
+ 8686 1214
= 17 8687
imp 8688 89
all 8689
imp 8690 89
imp 8691 89
imp 8685 8692
imp 8693 89
imp 8694 89
imp 8677 8695
imp 8696 89
imp 8697 89
imp 265 8698
imp 8699 89
imp 8700 89
all 8701
imp 8702 89
imp 8703 89
all 8704
imp 8705 89
imp 8669 8706
all 8707
all 8708
imp 7504 8709
imp 787 3178
all 8711
all 8712
imp 8713 881
imp 8714 89
imp 8715 89
imp 265 8716
imp 8717 89
imp 8718 89
all 8719
imp 8720 89
imp 8721 89
all 8722
imp 8723 89
imp 1210 3178
all 8725
all 8726
imp 8727 1234
imp 8728 89
imp 8729 89
imp 265 8730
imp 8731 89
imp 8732 89
all 8733
imp 8734 89
imp 8735 89
all 8736
imp 8737 89
imp 8724 8738
all 8739
all 8740
imp 4255 8741
all 8742
spec 1251 794 2906
spec 8743 285 8744
spec 8710 5 8745
mp 8655 8746 2906
spec 8641 142 8747
spec 8599 1 8748
mp 4550 8749 2906
mp 8568 2906 8750
* 69 1895
= 8752 1
* 2547 1438
* 2018 2547
= 8755 1
* 628 1438
* 794 2547
= 8758 4406
refl 8757
law 8760
subst 8759 1438 621 2906 8761
* 1 2547
= 8755 8763
refl 8754
law 8765
subst 8764 2547 628 2906 8766
subst 8756 8757 3672 8762 8767
* 5 2023
* 1 8769
= 1 8755
* 1 2023
* 5 8772
* 127 142
* 5 8774
* 17 8775
= 8776 1
* 64 2023
* 5 17
* 8779 1
* 5 70
= 8780 8781
spec 86 1 2906
spec 85 5 8783
spec 8782 2023 8784
* 59 2023
* 69 8774
* 1 8774
= 8787 8788
= 70 1438
spec 66 5 2906
spec 8790 1 8791
refl 8786
law 8793
subst 8789 59 64 8792 8794
= 1 8787
* 163 1
* 127 59
= 8797 8798
all 8799
spec 86 5 2906
spec 8800 1 8801
spec 84 2023 8802
subst 8796 8786 8773 8803 8794
subst 8777 8786 8778 8795 8804
subst 8777 8778 8770 8785 8805
* 127 1438
* 5 8807
* 142 2547
* 17 8809
= 8810 70
= 8809 1
* 5 1895
= 8813 59
= 1006 7400
spec 66 127 2906
spec 8815 17 8816
refl 8406
law 8818
subst 8814 462 2023 8817 8819
* 1150 17
* 5 142
* 8822 1
* 5 1006
= 8823 8824
spec 85 127 8783
spec 8825 17 8826
* 370 17
* 1801 127
= 8829 1150
spec 8815 1 8816
refl 8828
law 8832
subst 8830 370 1150 8831 8833
= 1 8829
* 1801 1
* 142 59
= 8836 8837
* 1769 1
* 285 59
= 8839 8840
all 8841
spec 86 127 2906
spec 8842 1 8843
spec 8838 17 8844
subst 8835 8828 8807 8845 8833
subst 8812 8828 8821 8834 8846
subst 8812 8821 8406 8827 8847
subst 8812 8406 8772 8820 8848
refl 8808
law 8850
subst 8811 8807 8772 8849 8851
* 2018 1
* 17 1006
= 8853 8854
spec 8800 127 8801
spec 8855 1438 8856
subst 8756 8808 8773 8852 8857
subst 8756 8773 8770 8806 8858
subst 8771 8754 8770 8859 8766
* 64 462
* 8779 1895
= 8862 8780
refl 8861
law 8864
subst 8863 462 2023 8817 8865
= 8752 8462
refl 8569
law 8868
subst 8867 59 64 8792 8869
subst 8753 8861 8778 8866 8870
subst 8753 8778 8770 8785 8871
subst 8753 8770 8754 8860 8872
subst 8753 8754 3672 8768 8873
mp 8570 8751 8874
intro 8875
mp 8573 8574 8876
intro 8877
mp 8469 2906 8878
= 2815 142
imp 8880 89
all 8881
imp 8882 89
imp 8883 89
= 2883 285
imp 8885 89
all 8886
imp 8887 89
imp 8888 89
= 2883 1769
imp 8890 89
all 8891
imp 8892 89
imp 8893 89
imp 2888 8894
imp 8889 8895
imp 3263 8896
imp 2982 8039
imp 7959 8898
imp 3360 8899
all 8900
spec 2103 794 2906
spec 8901 127 8902
spec 8897 17 8903
mp 3252 8904 2906
imp 3785 2120
= 7400 794
imp 8907 89
imp 7504 8908
imp 8909 89
imp 8910 89
all 8911
imp 8912 89
imp 3808 8884
imp 2814 8914
imp 8915 89
imp 8913 8916
imp 8917 89
imp 8918 89
imp 8906 8919
imp 8920 89
imp 8921 89
imp 7490 8922
imp 8923 89
imp 2841 3511
imp 3888 3511
imp 3124 2859
all 8927
all 8928
imp 8929 4229
imp 8930 89
imp 8931 89
imp 265 8932
imp 8933 89
imp 8934 89
all 8935
imp 8936 89
imp 8937 89
all 8938
imp 8939 89
imp 8940 3905
imp 8941 89
imp 8942 89
all 8943
imp 8944 89
imp 8945 4713
imp 8946 89
imp 8947 89
imp 8926 8948
imp 8949 89
imp 8950 89
imp 8925 8951
imp 8952 89
imp 8953 4712
imp 4795 4786
all 8955
imp 3218 3209
all 8957
all 8958
spec 1479 794 2906
spec 8959 628 8960
spec 8956 285 8961
spec 8954 127 8962
mp 8924 8963 2906
mp 2814 8964 3598
mp 3808 8965 2906
mp 8884 8905 8966
imp 3511 1534
imp 7745 6857
imp 8969 89
imp 8970 89
all 8971
imp 8972 89
imp 3520 6893
imp 2814 8974
imp 8975 89
imp 8973 8976
imp 8977 89
imp 8978 89
imp 8968 8979
imp 8980 89
imp 8981 89
imp 7730 8982
imp 8983 89
imp 7824 3802
imp 8985 89
imp 8986 89
all 8987
imp 8988 89
imp 8989 7855
imp 8990 89
imp 8991 89
imp 8906 8992
imp 8993 89
imp 8994 89
imp 7809 8995
imp 8996 89
imp 8997 7854
imp 2967 3905
imp 8999 89
imp 9000 89
all 9001
imp 9002 89
imp 9003 7978
imp 9004 89
imp 9005 89
imp 4705 9006
imp 9007 89
imp 9008 89
imp 2936 9009
imp 9010 89
imp 9011 7977
all 9012
spec 8959 621 8960
spec 9013 142 9014
spec 8998 17 9015
mp 8984 9016 2906
mp 2814 9017 3598
mp 3520 9018 2906
mp 6893 8967 9019
intro 9020
intro 9021
mp 8476 8879 9022
intro 9023
mp 8479 8542 9024
intro 9025
mp 8482 8500 9026
intro 9027
intro 9028
mp 2160 2906 2906
intro 9030
intro 9031
mp 8430 2906 9032
intro 9033
dne 9034
mp 2160 9029 9035
intro 9036
mp 4550 2906 2906
intro 9038
intro 9039
mp 8430 2906 9040
intro 9041
dne 9042
mp 4550 9037 9043
intro 9044
mp 8431 9045 2906
mp 8485 2906 9046
intro 9047
gen 9048
mp 8433 2906 9049
intro 9050
dne 9051
intro 9052
mp 8436 2906 2906
intro 9054
intro 9055
mp 8438 2906 9056
intro 9057
dne 9058
mp 8436 9053 9059
intro 9060
mp 8434 2906 2906
intro 9062
intro 9063
mp 8438 2906 9064
intro 9065
dne 9066
mp 8434 9061 9067
intro 9068
mp 8439 2906 2906
intro 9070
intro 9071
mp 8441 2906 9072
intro 9073
dne 9074
mp 8439 9069 9075
intro 9076
mp 2128 2906 2906
intro 9078
intro 9079
mp 8441 2906 9080
intro 9081
dne 9082
mp 2128 9077 9083
intro 9084
mp 8442 2906 2906
intro 9086
intro 9087
mp 8444 2906 9088
intro 9089
dne 9090
mp 8442 9085 9091
intro 9092
mp 4536 2906 2906
intro 9094
intro 9095
mp 8444 2906 9096
intro 9097
dne 9098
mp 4536 9093 9099
intro 9100
mp 8445 9101 2906
intro 9102
mp 2162 2906 9032
intro 9104
dne 9105
mp 2160 9103 9106
intro 9107
mp 2159 2906 2906
intro 9109
intro 9110
mp 2162 2906 9111
intro 9112
dne 9113
mp 2159 9108 9114
intro 9115
mp 2163 9116 2906
mp 8429 2906 9117
intro 9118
gen 9119
mp 2165 2906 9120
intro 9121
dne 9122
intro 9123
mp 2174 2906 2906
intro 9125
intro 9126
mp 2176 2906 9127
intro 9128
dne 9129
mp 2174 9124 9130
intro 9131
mp 2166 2906 2906
intro 9133
intro 9134
mp 2176 2906 9135
intro 9136
dne 9137
mp 2166 9132 9138
intro 9139
mp 2177 2906 2906
intro 9141
intro 9142
mp 2179 2906 9143
intro 9144
dne 9145
mp 2177 9140 9146
intro 9147
mp 2179 2906 9080
intro 9149
dne 9150
mp 2128 9148 9151
intro 9152
mp 2180 2906 2906
intro 9154
intro 9155
mp 2182 2906 9156
intro 9157
dne 9158
mp 2180 9153 9159
intro 9160
mp 2127 2906 2906
intro 9162
intro 9163
mp 2182 2906 9164
intro 9165
dne 9166
mp 2127 9161 9167
intro 9168
mp 2183 9169 2906
intro 9170
intro 9171
intro 9172
intro 9173
intro 9174
gen 9175
gen 9176
gen 9177
gen 9178
gen 9179
gen 9180
gen 9181
mp 2301 8389 9182
intro 9183
imp 378 1043
imp 1043 378
imp 9186 89
imp 9185 9187
imp 606 2062
all 9189
imp 481 1092
imp 397 9191
all 9192
= 59 161
imp 9194 89
all 9195
imp 9196 89
imp 9197 397
imp 397 9197
imp 9199 89
imp 9198 9200
imp 9201 89
imp 9193 9202
all 9203
spec 2088 5 2906
spec 9204 1 9205
spec 2086 17 9206
imp 2090 4339
imp 481 9208
all 9209
imp 9210 89
imp 1004 9211
mp 9210 2906 2906
intro 9213
intro 9214
mp 9212 2906 9215
intro 9216
dne 9217
spec 9209 1 9218
mp 606 9219 2906
mp 2090 9220 2906
subst 606 1 127 9221 2906
mp 1827 2906 9222
intro 9223
dne 9224
intro 9225
intro 9226
gen 9227
mp 9190 9207 9228
mp 9185 2906 2906
intro 9230
intro 9231
mp 9188 9229 9232
intro 9233
dne 9234
mp 378 9235 2906
mp 1043 2906 9236
intro 9237
intro 9238
intro 9239
intro 9240
gen 9241
gen 9242
gen 9243
mp 2104 9184 9244
intro 9245
imp 2027 397
imp 397 2027
imp 9248 89
imp 9247 9249
= 59 8774
imp 9251 89
all 9252
imp 9253 89
imp 9254 525
imp 525 9254
imp 9256 89
imp 9255 9257
imp 9258 89
imp 9193 9259
imp 9197 606
imp 606 9197
imp 9262 89
imp 9261 9263
imp 9264 89
imp 2064 9265
all 9266
spec 2076 5 2906
spec 9267 17 9268
spec 9260 1 9269
mp 2080 9270 2906
mp 9247 2906 2906
intro 9272
intro 9273
mp 9250 9271 9274
intro 9275
dne 9276
= 370 1150
spec 66 17 2906
spec 9278 5 9279
subst 1039 69 8779 9280 2906
mp 2027 9277 9281
intro 9282
mp 2081 2906 9283
= 1 462
refl 69
law 9286
subst 9285 69 8779 9280 9287
= 70 127
imp 9289 89
all 9290
imp 9291 89
= 70 163
imp 9293 89
all 9294
imp 9295 89
imp 9292 9296
spec 381 1 2906
spec 380 5 9298
spec 9297 17 9299
mp 397 9300 2906
subst 1039 8779 69 9288 9301
intro 9302
mp 2082 9284 9303
intro 9304
intro 9305
gen 9306
gen 9307
gen 9308
mp 2089 9246 9309
intro 9310
* 17 51
spec 53 17 2906
= 59 163
imp 9314 89
all 9315
imp 9316 89
imp 525 2049
imp 397 9318
all 9319
imp 9320 89
imp 2045 9321
imp 9322 89
imp 9323 89
imp 97 9324
imp 9325 89
= 55 127
imp 9327 89
all 9328
imp 9329 89
imp 606 2049
imp 525 9331
all 9332
imp 9333 89
imp 9330 9334
imp 9335 89
imp 9336 89
imp 2045 9337
imp 9338 89
= 59 1895
imp 9340 89
all 9341
imp 9342 89
* 142 51
= 59 9344
imp 9345 89
all 9346
imp 9347 89
imp 9343 9348
imp 9197 9349
imp 9339 9350
= 55 142
imp 9352 89
all 9353
imp 9354 89
imp 481 2049
imp 606 9356
all 9357
imp 9358 89
imp 9355 9359
imp 9360 89
imp 9361 89
imp 9330 9362
imp 9363 89
= 59 9312
imp 9365 89
all 9366
imp 9367 89
imp 2022 9368
imp 2027 9369
imp 9364 9370
all 9371
imp 2003 606
imp 481 9373
all 9374
imp 9375 89
imp 1995 9376
imp 9377 89
imp 9378 89
imp 1999 9379
imp 9380 89
imp 2017 2027
imp 2022 9382
imp 9381 9383
all 9384
all 9385
spec 2034 1 2906
spec 2033 5 9387
spec 9386 51 9388
spec 9372 17 9389
spec 9351 1 9390
spec 2060 1 2906
spec 2059 5 9392
mp 2064 9393 2906
mp 9326 9391 9394
= 1438 70
spec 9315 17 2906
spec 9278 1 9279
subst 7351 70 1438 9398 7348
mp 9396 9397 9399
intro 9400
mp 9317 9395 9401
mp 2068 9402 2906
subst 1039 9312 17 9313 9403
intro 9404
mp 2069 2906 9405
= 70 142
imp 9407 89
all 9408
imp 9409 89
= 70 1801
imp 9411 89
all 9412
imp 9413 89
imp 9410 9414
spec 380 17 9298
spec 9415 5 9416
mp 525 9417 2906
intro 9418
mp 2070 9406 9419
intro 9420
intro 9421
gen 9422
gen 9423
gen 9424
mp 2077 9311 9425
intro 9426
spec 97 5 2906
mp 2045 2906 9428
mp 97 2906 7211
spec 2037 1 2906
spec 2036 51 9431
spec 9189 1 2906
mp 525 9433 2906
mp 397 9434 2906
mp 1092 9432 9435
intro 9436
intro 9437
gen 9438
mp 2052 9430 9439
intro 9440
mp 2055 9429 9441
intro 9442
intro 9443
gen 9444
gen 9445
mp 2061 9427 9446
intro 9447
gen 4947
gen 9449
mp 2038 9448 9450
intro 9451
* 127 621
= 59 9453
imp 9454 89
all 9455
imp 9456 89
= 59 901
imp 9458 89
all 9459
imp 9460 89
* 142 628
= 59 9462
imp 9463 89
all 9464
imp 9465 89
= 59 6478
imp 9467 89
all 9468
imp 9469 89
imp 9470 397
imp 9466 9471
all 9472
imp 9473 89
imp 9461 9474
imp 9475 89
imp 9476 89
imp 9457 9477
imp 9478 89
imp 9479 89
all 9480
* 285 794
= 59 9482
imp 9483 89
all 9484
imp 9485 89
imp 9486 1721
all 9487
imp 9488 89
imp 397 9489
imp 9490 89
imp 9491 89
imp 9466 9492
imp 9493 89
imp 9494 89
all 9495
imp 9496 89
spec 1986 8822 2906
spec 9497 2547 9498
= 70 8774
imp 9500 89
all 9501
imp 9502 89
= 370 901
imp 9504 89
all 9505
imp 9506 89
= 370 9453
imp 9508 89
all 9509
imp 9510 89
mp 9476 2906 2906
intro 9512
intro 9513
mp 9478 2906 9514
intro 9515
dne 9516
mp 9473 2906 2906
intro 9518
intro 9519
mp 9475 9517 9520
intro 9521
dne 9522
spec 9472 17 9523
= 2013 2013
spec 9509 285 2906
refl 2013
law 9527
mp 9525 9526 9528
intro 9529
mp 9511 9524 9530
= 2018 2018
spec 9505 142 2906
refl 2018
law 9534
mp 9532 9533 9535
intro 9536
mp 9507 9531 9537
= 370 5260
imp 9539 89
all 9540
imp 9541 89
= 70 5260
imp 9543 89
all 9544
imp 9545 89
imp 1043 1010
imp 1827 9547
imp 1039 1346
imp 1450 9549
all 9550
spec 1047 17 2906
spec 9551 5 9552
spec 9548 8774 9553
= 370 6478
imp 9555 89
all 9556
imp 9557 89
= 370 9462
imp 9559 89
all 9560
imp 9561 89
* 285 628
= 59 9563
imp 9564 89
all 9565
imp 9566 89
imp 9567 525
imp 9486 9568
= 70 6478
imp 9570 89
all 9571
imp 9572 89
all 9569
imp 9574 89
imp 9573 9575
= 70 9462
imp 9577 89
all 9578
imp 9579 89
imp 9576 89
imp 9581 89
imp 9580 9582
mp 9581 2906 2906
intro 9584
intro 9585
mp 9583 2906 9586
intro 9587
dne 9588
mp 9574 2906 2906
intro 9590
intro 9591
mp 9576 9589 9592
intro 9593
dne 9594
spec 9569 17 9595
mp 9562 9596 2906
mp 9558 9597 2906
mp 374 9554 9598
= 59 5278
imp 9600 89
all 9601
imp 9602 89
* 4999 1
= 9604 1769
imp 9605 89
all 9606
imp 9607 89
imp 1039 9608
* 621 17
* 9610 1
* 621 5
= 9611 9612
imp 9613 89
all 9614
imp 9615 89
imp 1039 9616
all 9617
spec 1990 127 2906
spec 9618 1 9619
spec 9609 142 9620
imp 4467 2003
imp 2112 9622
= 1342 621
imp 9624 89
all 9625
imp 9626 89
all 9623
imp 9628 89
imp 9627 9629
= 1342 628
imp 9631 89
all 9632
imp 9633 89
imp 9630 89
imp 9635 89
imp 9634 9636
mp 9635 2906 2906
intro 9638
intro 9639
mp 9637 2906 9640
intro 9641
dne 9642
mp 9628 2906 2906
intro 9644
intro 9645
mp 9630 9643 9646
intro 9647
dne 9648
spec 9623 1 9649
= 8836 9462
imp 9651 89
all 9652
imp 9653 89
imp 9608 1039
imp 1578 9655
imp 9616 1039
imp 2121 9657
all 9658
spec 1303 127 2906
spec 9659 1 9660
spec 9656 621 9661
mp 1446 9662 2906
subst 4972 370 5 2906 4509
mp 9580 2906 2906
intro 9665
intro 9666
mp 9583 2906 9667
intro 9668
dne 9669
subst 9486 5 370 9664 9670
mp 9654 9663 9671
mp 4467 9650 9672
= 8836 6478
imp 9674 89
all 9675
imp 9676 89
spec 9656 285 9661
mp 1446 9678 2906
mp 9573 2906 2906
intro 9680
intro 9681
mp 9576 9589 9682
intro 9683
dne 9684
subst 9567 5 370 9664 9685
mp 9677 9679 9686
mp 2003 9673 9687
mp 481 9621 9688
subst 9603 370 5 2906 9689
mp 9546 9599 9690
mp 9542 2906 9691
intro 9692
gen 9693
mp 1042 9538 9694
intro 9695
dne 9696
mp 9503 2906 9697
intro 9698
gen 9699
mp 9481 9499 9700
intro 9701
dne 9702
mp 2027 2906 9703
intro 9704
= 1150 0
subst 9706 0 5 5871 5137
refl 8779
law 9708
subst 2624 8779 0 9707 9709
spec 102 1 2906
subst 1039 0 8779 9710 9711
mp 2027 2906 9712
intro 9713
mp 2302 9705 9714
intro 9715
dne 9716
intro 9717
intro 9718
intro 9719
gen 9720
gen 9721
gen 9722
gen 9723
gen 9724
mp 2035 9452 9725
intro 9726
* 1895 1
= 9728 161
imp 9729 89
all 9730
imp 9731 89
spec 9730 1 2906
* 1895 5
= 9734 1
* 127 70
* 142 163
= 9737 1006
refl 9736
law 9739
subst 9738 70 5 2906 9740
= 1 9737
= 9737 1
subst 9738 70 1438 9398 9740
subst 9743 8807 8772 8849 9744
subst 9742 9736 8772 9745 9740
* 2023 1
* 8774 5
= 9748 1
* 17 1150
* 127 8822
= 9751 1
* 1438 127
* 2547 1
* 5 370
= 9754 9755
spec 85 17 8783
spec 9756 127 9757
* 70 127
* 163 142
= 9760 7400
refl 9759
law 9762
subst 9761 70 1438 9398 9763
= 1 9760
all 8838
spec 86 17 2906
spec 9766 1 9767
spec 8799 127 9768
subst 9765 9759 9750 9769 9763
subst 9752 9759 9753 9764 9770
subst 9752 9753 8772 9758 9771
* 17 370
* 127 1801
= 9774 370
refl 9773
law 9776
subst 9775 370 1150 8831 9777
* 8774 1
* 127 1006
= 9779 9780
spec 9766 127 9767
spec 9781 1 9782
subst 9749 9773 9750 9778 9783
subst 9749 9750 8772 9772 9784
= 9734 64
refl 1295
law 9787
subst 9786 462 2023 8817 9788
subst 9735 9747 8772 9785 9789
subst 9735 8772 9736 9746 9790
subst 9735 9736 163 9741 9791
mp 1296 9733 9792
intro 9793
mp 9732 2906 9794
intro 9795
gen 9796
mp 1038 2906 9797
intro 9798
dne 9799
intro 9800
gen 9801
gen 9802
gen 9803
mp 1991 9727 9804
intro 9805
= 25 17
imp 9807 89
all 9808
imp 9809 89
= 128 127
imp 9811 89
all 9812
imp 9813 89
imp 481 1721
all 9815
imp 9816 89
imp 397 9817
imp 9818 89
imp 9819 89
imp 606 9820
imp 9821 89
imp 9822 89
all 9823
imp 9824 89
imp 9814 9825
= 25 142
imp 9827 89
all 9828
imp 9829 89
imp 9830 1981
all 9831
spec 1984 5 2906
spec 9832 5 9833
spec 9826 1 9834
spec 107 5 2906
mp 9810 9835 9836
gen 9837
gen 9838
mp 1987 9806 9839
intro 9840
= 25 412
imp 9842 89
all 9843
imp 9844 89
imp 9845 1981
all 9846
all 9847
imp 1984 9848
all 9849
= 25 0
imp 9851 89
all 9852
imp 9853 89
imp 9854 1981
all 9855
all 9856
ind 1984
imp 525 1660
all 9859
imp 9860 89
imp 92 9861
imp 9862 89
imp 9863 89
imp 397 9864
imp 9865 89
spec 1979 1 2906
= 70 17
imp 9868 89
all 9869
imp 9870 89
imp 525 525
imp 397 9872
all 9873
imp 9874 89
imp 9871 9875
imp 9876 89
imp 9877 89
imp 1039 9878
imp 9879 89
spec 1658 5 2906
mp 9854 9881 2906
subst 1647 5 0 9882 4938
spec 1668 1 2906
subst 9880 0 5 9883 9884
mp 9866 9867 9885
intro 9886
intro 9887
gen 9888
gen 9889
mp 9857 9858 9890
imp 942 2719
= 1686 17
imp 9893 89
all 9894
imp 9895 89
imp 9896 89
imp 532 9897
imp 9898 89
imp 602 9899
imp 9900 89
imp 9892 9901
imp 9902 89
imp 9903 89
all 9904
spec 1719 1 2906
spec 1718 5 9906
imp 1972 89
all 9908
imp 9909 89
imp 1853 89
all 9911
= 25 285
imp 9913 89
all 9914
imp 9915 89
imp 9916 1981
= 25 621
imp 9918 89
all 9919
imp 9920 89
imp 9921 1981
all 9922
spec 9923 1 2906
spec 9917 17 9924
= 7 322
imp 9926 89
all 9927
imp 9928 89
spec 247 1 2906
spec 246 127 9930
= 128 322
imp 9932 89
all 9933
imp 9934 89
imp 739 201
imp 1952 9936
= 769 17
imp 9938 89
all 9939
imp 9940 89
= 769 5
imp 9942 89
all 9943
imp 9944 89
imp 123 9945
imp 9941 9946
all 9947
spec 140 208 2906
spec 9948 17 9949
spec 9937 412 9950
mp 9900 2906 2906
intro 9952
intro 9953
mp 9902 2906 9954
intro 9955
dne 9956
= 0 17
imp 9958 89
= 2 127
imp 9960 89
all 9961
imp 9962 89
spec 5855 17 5856
spec 112 17 2906
mp 9963 9964 9965
subst 206 0 17 2906 5861
mp 942 2906 9967
intro 9968
mp 9959 9966 9969
mp 602 9957 9970
mp 532 2906 2906
intro 9972
intro 9973
mp 9898 9971 9974
intro 9975
dne 9976
mp 532 9951 9977
mp 9935 9978 2906
mp 9929 9931 9979
mp 477 9925 9980
imp 2003 1837
all 9982
imp 9983 89
imp 606 9984
imp 9985 89
imp 9986 89
imp 481 9987
imp 9988 89
imp 9989 89
all 9990
imp 9991 89
spec 9990 1 2906
= 17 127
imp 1534 9994
+ 1342 127
= 9996 142
imp 9997 89
all 9998
imp 9999 89
imp 10000 89
imp 1894 10001
imp 10002 89
imp 4211 10003
imp 10004 89
imp 9995 10005
imp 10006 89
imp 2003 397
imp 606 10008
all 10009
imp 10010 89
imp 481 10011
imp 10012 89
imp 10013 89
imp 525 10014
imp 10015 89
imp 10016 9989
imp 10007 10017
= 5 142
imp 2120 10019
= 328 621
imp 10021 89
all 10022
imp 10023 89
+ 1579 17
= 10025 285
imp 10026 89
all 10027
imp 10028 89
imp 10029 89
imp 787 10030
imp 10031 89
imp 10024 10032
imp 10033 89
imp 10020 10034
imp 10035 89
imp 4467 397
imp 525 10037
all 10038
imp 10039 89
imp 2003 10040
imp 10041 89
imp 10042 89
imp 397 10043
imp 10044 89
imp 4467 10008
all 10046
imp 10047 89
imp 481 10048
imp 10049 89
imp 10050 89
imp 2003 10051
imp 10052 89
imp 10045 10053
imp 10036 10054
all 10055
imp 3511 1947
+ 2167 17
= 10058 127
imp 10059 89
all 10060
imp 10061 89
imp 10062 89
imp 947 10063
imp 10064 89
imp 5846 10065
imp 10066 89
imp 10057 10067
imp 10068 89
imp 2112 397
imp 525 10070
all 10071
imp 10072 89
imp 4467 10073
imp 10074 89
imp 10075 89
imp 397 10076
imp 10077 89
imp 2112 1730
all 10079
imp 10080 89
imp 525 10081
imp 10082 89
imp 10083 89
imp 4467 10084
imp 10085 89
imp 10078 10086
imp 10069 10087
all 10088
all 10089
spec 1977 127 2906
spec 10090 17 10091
spec 10056 5 10092
spec 10018 1 10093
mp 1964 10094 2906
mp 1853 10095 2906
mp 1972 9993 10096
intro 10097
mp 9992 2906 10098
intro 10099
gen 10100
mp 9912 9981 10101
intro 10102
dne 10103
mp 9910 2906 10104
intro 10105
gen 10106
mp 9905 9907 10107
intro 10108
dne 10109
mp 1981 2906 10110
intro 10111
subst 9880 0 5 5871 9884
mp 9866 9867 10113
intro 10114
mp 1981 2906 10115
intro 10116
mp 2302 10112 10117
intro 10118
dne 10119
intro 10120
gen 10121
gen 10122
intro 10123
gen 10124
mp 9850 9891 10125
mp 1985 9841 10126
intro 10127
imp 481 10008
all 10129
imp 10130 89
imp 481 10131
imp 10132 89
imp 10133 89
imp 606 10134
imp 10135 89
imp 10136 9989
imp 2003 1721
all 10138
imp 10139 89
imp 397 10140
imp 10141 89
imp 10142 89
imp 481 10143
imp 10144 89
imp 525 10008
all 10146
imp 10147 89
imp 481 10148
imp 10149 89
imp 10150 89
imp 397 10151
imp 10152 89
imp 10145 10153
all 10154
spec 1741 17 2906
spec 10155 127 10156
spec 10137 1 10157
+ 142 1342
= 1779 10159
imp 10160 89
all 10161
imp 10162 89
imp 10163 89
all 10164
imp 10165 89
+ 142 9612
+ 285 1579
= 10167 10168
imp 10169 89
all 10170
imp 10171 89
imp 10172 89
all 10173
imp 10174 89
imp 10016 10136
imp 10175 10176
* 628 5
+ 285 10178
+ 127 2167
= 10179 10180
imp 10181 89
all 10182
imp 10183 89
imp 10184 89
all 10185
imp 10186 89
imp 481 10037
all 10188
imp 10189 89
imp 2003 10190
imp 10191 89
imp 10192 89
imp 606 10193
imp 10194 89
imp 10195 10045
imp 10187 10196
all 10197
* 794 5
+ 142 10199
+ 127 4406
= 10200 10201
imp 10202 89
all 10203
imp 10204 89
imp 10205 89
all 10206
imp 10207 89
imp 606 10070
all 10209
imp 10210 89
imp 4467 10211
imp 10212 89
imp 10213 89
imp 525 10214
imp 10215 89
imp 10216 10078
imp 10208 10217
all 10218
all 10219
spec 1858 127 2906
spec 10220 5 10221
spec 10198 17 10222
spec 10177 1 10223
imp 1534 1684
+ 1342 5
= 10226 142
imp 10227 89
all 10228
imp 10229 89
imp 10230 89
imp 1904 10231
imp 10232 89
imp 4211 10233
imp 10234 89
imp 10225 10235
imp 10236 89
+ 17 9612
= 10238 10168
imp 10239 89
all 10240
imp 10241 89
imp 10242 89
all 10243
imp 10244 89
imp 10237 10245
imp 940 4339
= 1704 285
imp 10248 89
all 10249
imp 10250 89
imp 10251 89
imp 349 10252
imp 10253 89
imp 332 10254
imp 10255 89
imp 10247 10256
imp 10257 89
+ 621 370
= 1757 10259
imp 10260 89
all 10261
imp 10262 89
imp 10263 89
all 10264
imp 10265 89
imp 10258 10266
all 10267
spec 1945 17 2906
spec 10268 127 10269
spec 10246 5 10270
mp 1964 10271 2906
mp 10166 10224 10272
mp 1853 10273 2906
mp 1845 10158 10274
intro 10275
intro 10276
gen 10277
gen 10278
gen 10279
gen 10280
mp 1978 10128 10281
intro 10282
imp 942 206
= 7287 142
imp 10285 89
imp 1863 10286
imp 10287 89
imp 10288 89
all 10289
imp 10290 89
imp 602 10291
imp 10292 89
imp 10284 10293
imp 10294 89
imp 10295 89
all 10296
= 1670 285
imp 10298 89
imp 532 10299
imp 10300 89
imp 10301 89
all 10302
imp 10303 89
imp 332 10304
imp 10305 89
imp 1881 10306
imp 10307 89
imp 10308 89
all 10309
imp 10310 89
spec 1889 17 2906
spec 10311 5 10312
+ 285 1006
= 1802 10314
imp 10315 89
all 10316
imp 10317 89
imp 10318 89
all 10319
imp 10320 89
spec 10319 1 2906
+ 5 70
+ 127 7343
= 10323 10324
spec 1937 0 2906
= 1757 1
+ 163 17
= 10328 1
+ 142 4432
= 1 10330
= 10330 1
add0 127
law 10333
= 10330 143
refl 10324
law 10336
subst 10335 7343 0 7345 10337
subst 10332 6158 127 10334 10338
subst 10331 10324 127 10339 10337
= 5 127
imp 942 10341
+ 370 17
= 10343 142
imp 10344 89
all 10345
imp 10346 89
imp 10347 89
imp 844 10348
imp 10349 89
imp 602 10350
imp 10351 89
imp 10342 10352
imp 10353 89
= 162 285
imp 10355 89
imp 1904 10356
imp 10357 89
imp 10358 89
all 10359
imp 10360 89
imp 473 10361
imp 10362 89
imp 5380 10363
imp 10364 89
imp 1409 4339
+ 1006 5
= 10367 285
imp 10368 89
all 10369
imp 10370 89
imp 10371 89
imp 1863 10372
imp 10373 89
imp 473 10374
imp 10375 89
imp 10366 10376
imp 10377 89
imp 10378 10285
imp 10365 10379
= 7 621
imp 10381 89
all 10382
imp 10383 89
+ 4999 1
= 10385 621
imp 10386 89
imp 10384 10387
imp 10388 89
imp 10389 89
all 10390
imp 10391 89
imp 4211 10392
imp 10393 89
imp 1597 10394
imp 10395 89
imp 1534 4283
= 10226 621
imp 10398 89
all 10399
imp 10400 89
imp 10401 89
imp 1904 10402
imp 10403 89
imp 4211 10404
imp 10405 89
imp 10397 10406
imp 10407 89
imp 10408 1906
imp 10396 10409
all 10410
= 1864 628
imp 10412 89
imp 1863 10413
imp 10414 89
imp 10415 89
all 10416
imp 10417 89
imp 602 10418
imp 10419 89
imp 943 10420
imp 10421 89
imp 942 4468
= 1686 628
imp 10424 89
all 10425
imp 10426 89
imp 10427 89
imp 532 10428
imp 10429 89
imp 602 10430
imp 10431 89
imp 10423 10432
imp 10433 89
= 1670 621
imp 10434 10435
imp 10422 10436
all 10437
all 10438
spec 1933 127 2906
spec 10439 17 10440
spec 10411 1 10441
spec 10380 5 10442
mp 10295 10443 2906
mp 10354 10444 2906
subst 10329 127 10324 10340 10445
+ 1438 5
= 1 10328
= 10328 42
refl 1704
law 10450
subst 10449 70 1438 9398 10451
subst 10448 1704 10447 10452 10451
+ 5 1438
= 25 42
spec 15 5 2906
spec 10455 1438 10456
= 1757 25
refl 10323
law 10459
subst 10458 70 1438 9398 10460
subst 10327 10454 10447 10457 10461
subst 10327 10447 1704 10453 10462
subst 10327 1704 10324 10446 10463
mp 10325 10326 10464
intro 10465
mp 1939 10322 10466
intro 10467
mp 10321 2906 10468
intro 10469
gen 10470
mp 10297 10313 10471
intro 10472
dne 10473
intro 10474
gen 10475
gen 10476
gen 10477
mp 1946 10283 10478
intro 10479
+ 1895 1
= 10481 285
imp 10482 89
imp 1904 10483
imp 10484 89
imp 10485 89
all 10486
imp 10487 89
imp 473 10488
imp 10489 89
imp 1410 10490
imp 10491 89
imp 10378 1868
imp 10492 10493
imp 473 10494
imp 10408 1909
imp 10396 10496
imp 4211 10497
all 10498
imp 10435 89
imp 532 10500
imp 10501 89
imp 10434 10502
imp 10422 10503
imp 602 10504
all 10505
all 10506
spec 1927 127 2906
spec 10507 17 10508
spec 10499 5 10509
spec 10495 1 10510
mp 602 10511 9970
mp 1875 10512 2906
mp 1697 10513 2906
mp 1671 2906 2906
intro 10515
intro 10516
mp 1673 10514 10517
intro 10518
dne 10519
mp 1671 2906 10520
intro 10521
= 554 1
mp 1685 2906 2906
intro 10524
intro 10525
mp 1696 2906 10526
intro 10527
dne 10528
mp 942 10529 2906
spec 3 1 2906
= 554 13
= 462 1
spec 49 5 2906
= 462 1438
subst 10535 17 0 2906 9287
subst 10533 7271 0 10534 10536
refl 1670
law 10538
subst 10532 69 0 10537 10539
subst 10523 2 1 10531 10540
subst 10523 1 127 10530 10541
mp 1671 2906 10542
intro 10543
mp 1005 10522 10544
intro 10545
dne 10546
intro 10547
intro 10548
gen 10549
gen 10550
gen 10551
gen 10552
mp 1934 10480 10553
intro 10554
mp 1872 2906 2906
intro 10556
intro 10557
mp 1874 2906 10558
intro 10559
dne 10560
mp 602 10561 2906
= 554 142
imp 10563 89
imp 1952 10564
imp 10565 89
= 1953 285
imp 10567 89
all 10568
imp 10569 89
imp 10570 89
imp 1952 10571
imp 10572 89
imp 1894 10568
imp 10574 89
+ 2224 1
= 10576 621
imp 10577 89
imp 10384 10578
imp 10579 89
imp 1947 89
imp 3003 10581
+ 1895 5
= 10583 285
imp 10584 89
imp 620 10585
imp 10586 89
= 769 621
imp 10588 89
all 10589
imp 10590 89
+ 2224 17
= 10592 621
imp 10593 89
imp 10591 10594
imp 10595 89
+ 1769 1
= 10597 621
imp 10598 89
imp 10384 10599
imp 10600 89
imp 6851 1911
imp 10602 89
imp 10601 10603
imp 10596 10604
= 323 628
imp 10606 89
all 10607
imp 10608 89
+ 2265 127
= 10610 628
imp 10611 89
imp 10609 10612
imp 10613 89
= 7 628
imp 10615 89
all 10616
imp 10617 89
+ 9612 1
= 10619 628
imp 10620 89
imp 10618 10621
imp 10622 89
= 285 5
imp 3003 89
imp 10624 10625
imp 10626 89
imp 10623 10627
imp 10614 10628
all 10629
= 769 794
imp 10631 89
all 10632
imp 10633 89
+ 3672 17
= 10635 794
imp 10636 89
imp 10634 10637
imp 10638 89
= 7 794
imp 10640 89
all 10641
imp 10642 89
+ 10178 1
= 10644 794
imp 10645 89
imp 10643 10646
imp 10647 89
= 621 5
imp 10649 1911
imp 10650 89
imp 10648 10651
imp 10639 10652
all 10653
all 10654
= 769 827
imp 10656 89
all 10657
imp 10658 89
* 794 127
+ 10660 17
= 10661 827
imp 10662 89
imp 10659 10663
imp 10664 89
= 7 827
imp 10666 89
all 10667
imp 10668 89
+ 10199 1
= 10670 827
imp 10671 89
imp 10669 10672
imp 10673 89
imp 10674 1913
imp 10665 10675
all 10676
all 10677
all 10678
= 1896 1309
imp 10680 89
imp 1894 10681
imp 10682 89
= 1905 1309
imp 10684 89
imp 1904 10685
imp 10686 89
imp 10687 1913
imp 10683 10688
all 10689
all 10690
all 10691
all 10692
spec 1920 285 2906
spec 10693 142 10694
spec 10679 127 10695
spec 10655 5 10696
spec 10630 1 10697
spec 10605 17 10698
mp 10587 10699 2906
mp 10575 10700 2906
mp 1947 2906 2906
intro 10702
intro 10703
mp 10582 10701 10704
intro 10705
dne 10706
subst 10580 5 17 10707 2906
intro 10708
mp 1894 2906 2906
mp 10567 10710 2906
intro 10711
mp 10575 10709 10712
mp 1900 2906 10713
intro 10714
gen 10715
mp 10569 2906 10716
intro 10717
dne 10718
intro 10719
mp 10570 2906 2906
intro 10721
intro 10722
mp 10572 2906 10723
intro 10724
dne 10725
mp 10570 10720 10726
intro 10727
mp 1952 2906 2906
intro 10729
intro 10730
mp 10572 2906 10731
intro 10732
dne 10733
mp 1952 10728 10734
intro 10735
imp 1409 10019
imp 473 10573
imp 10738 89
imp 10737 10739
mp 10738 2906 2906
intro 10741
intro 10742
mp 10740 2906 10743
intro 10744
dne 10745
mp 473 10746 2906
mp 10573 10736 10747
intro 10748
mp 1865 2906 2906
intro 10750
intro 10751
mp 1867 2906 10752
intro 10753
dne 10754
mp 1865 10749 10755
intro 10756
mp 1863 2906 2906
intro 10758
intro 10759
mp 1867 2906 10760
intro 10761
dne 10762
mp 1863 10757 10763
intro 10764
mp 1868 10765 2906
mp 10566 2906 10766
intro 10767
gen 10768
mp 1870 10562 10769
intro 10770
dne 10771
intro 10772
intro 10773
intro 10774
gen 10775
gen 10776
gen 10777
gen 10778
mp 1928 10555 10779
intro 10780
= 285 208
imp 10782 89
all 10783
spec 451 142 2906
= 328 412
imp 10786 89
all 10787
imp 10788 89
= 328 322
imp 10790 89
all 10791
imp 10792 89
= 323 5
imp 10794 89
all 10795
imp 10796 89
imp 10797 361
imp 10793 10798
spec 4271 183 4272
spec 10799 142 10800
imp 112 356
spec 190 0 2906
spec 10802 17 10803
mp 9963 10804 9965
mp 10789 10801 10805
intro 10710
intro 10807
mp 1899 2906 10808
intro 10809
dne 10810
mp 1894 10806 10811
mp 4211 10785 10812
= 142 17
imp 1635 89
imp 10814 10815
imp 10816 89
= 323 6
imp 10818 89
all 10819
imp 10820 89
* 208 142
+ 10822 127
= 10823 621
imp 10824 89
imp 10821 10825
imp 10826 89
* 208 17
+ 10828 5
= 10829 621
imp 10830 89
imp 188 10831
imp 10832 89
= 128 285
imp 10834 89
all 10835
imp 10836 89
= 1403 127
imp 10838 89
all 10839
imp 10840 89
= 1528 5
imp 10842 89
all 10843
imp 10844 89
= 8 621
imp 10846 89
all 10847
imp 10848 89
= 285 1
imp 10849 10850
imp 10845 10851
spec 229 142 2906
spec 10852 17 10853
= 769 183
imp 10855 89
all 10856
imp 10857 89
* 6 127
+ 10859 17
= 10860 628
+ 58 142
= 10862 628
imp 10863 477
imp 10861 10864
imp 10858 10865
= 323 412
imp 10867 89
all 10868
imp 10869 89
* 183 5
+ 10871 127
= 10872 794
* 183 1
+ 10874 285
= 10875 794
imp 10876 219
imp 10873 10877
imp 10870 10878
all 10879
= 2635 322
imp 10881 89
all 10882
imp 10883 89
* 412 5
+ 10885 142
= 10886 827
= 691 827
imp 10888 219
imp 10887 10889
imp 10884 10890
all 10891
all 10892
= 673 1309
= 676 1309
imp 10895 219
imp 10894 10896
imp 671 10897
all 10898
all 10899
all 10900
= 673 1536
= 676 1536
imp 10903 219
imp 10902 10904
imp 671 10905
all 10906
all 10907
all 10908
all 10909
spec 685 621 2906
spec 10910 1 10911
spec 10901 5 10912
spec 10893 127 10913
spec 10880 17 10914
spec 10866 142 10915
mp 188 10916 2906
mp 10830 10917 2906
mp 10824 10918 2906
mp 10841 10854 10919
= 2635 183
imp 10921 89
all 10922
imp 10923 89
* 6 285
+ 10925 142
= 10926 628
+ 58 17
= 10928 628
imp 10929 10849
imp 10927 10930
imp 10924 10931
= 3018 412
imp 10933 89
all 10934
imp 10935 89
+ 10871 285
= 10937 794
+ 10874 127
= 10939 794
imp 10940 219
imp 10938 10941
imp 10936 10942
all 10943
= 3071 322
imp 10945 89
all 10946
imp 10947 89
+ 10885 621
= 10949 827
imp 10950 10889
imp 10948 10951
all 10952
all 10953
spec 10901 127 10912
spec 10954 5 10955
spec 10944 142 10956
spec 10932 17 10957
mp 10821 10958 2906
mp 10824 10959 2906
mp 10830 10960 2906
mp 10837 10920 10961
mp 10814 2906 10962
+ 10822 5
= 10823 10964
+ 1 142
= 10966 42
imp 10967 10814
= 5257 13
imp 10969 10624
all 10970
spec 46 127 2906
spec 10971 5 10972
spec 10968 10822 10973
= 10926 1
= 628 1
= 10860 10928
subst 4283 142 17 10962 4285
refl 10829
law 10979
subst 10977 17 142 10978 10980
= 1 10860
subst 10982 10829 621 2906 10980
subst 10976 10829 10964 10981 10983
subst 10975 621 10964 10984 2906
mp 10965 10974 10985
mp 1635 10963 10986
intro 10987
intro 10988
mp 10830 2906 2906
intro 10990
intro 10991
mp 10832 2906 10992
intro 10993
dne 10994
mp 10830 10989 10995
intro 10996
mp 188 2906 2906
intro 10998
intro 10999
mp 10832 2906 11000
intro 11001
dne 11002
mp 188 10997 11003
intro 11004
+ 1150 17
= 11006 628
imp 11007 89
imp 9945 11008
imp 11009 89
subst 11010 285 208 2906 2906
mp 10833 11005 11011
intro 11012
mp 10824 2906 2906
intro 11014
intro 11015
mp 10826 2906 11016
intro 11017
dne 11018
mp 10824 11013 11019
intro 11020
mp 10821 2906 2906
intro 11022
intro 11023
mp 10826 2906 11024
intro 11025
dne 11026
mp 10821 11021 11027
intro 11028
= 2635 5
imp 11030 89
all 11031
imp 11032 89
+ 7423 142
= 11034 628
imp 11035 89
imp 11033 11036
imp 11037 89
subst 11038 285 208 2906 2906
mp 10827 11029 11039
mp 10817 2906 11040
intro 11041
gen 11042
mp 10784 10813 11043
intro 11044
dne 11045
intro 11046
intro 11047
gen 11048
gen 11049
gen 11050
gen 11051
gen 11052
gen 11053
mp 1921 10781 11054
intro 11055
= 1670 142
imp 11057 89
imp 532 11058
imp 11059 89
imp 11060 89
all 11061
imp 11062 89
imp 11063 89
all 11064
imp 11065 89
imp 361 11066
spec 1682 5 2906
spec 11067 1 11068
mp 361 11069 7333
imp 10297 89
imp 1409 206
imp 1909 89
all 11073
imp 11074 89
imp 473 11075
imp 11076 89
imp 11072 11077
imp 11078 89
imp 11079 89
all 11080
imp 11081 89
spec 11080 5 2906
imp 1868 10492
imp 1909 10396
all 11085
imp 10502 10422
all 11087
all 11088
spec 1879 127 2906
spec 11089 17 11090
spec 11086 5 11091
spec 11084 1 11092
mp 1674 11093 2906
mp 1875 11083 11094
intro 11095
mp 11082 2906 11096
intro 11097
gen 11098
mp 1676 2906 11099
intro 11100
dne 11101
mp 11071 2906 11102
intro 11103
gen 11104
mp 1679 11070 11105
intro 11106
dne 11107
mp 1888 2906 11108
intro 11109
imp 206 1493
+ 2561 1
= 11112 17
imp 11113 89
imp 349 11114
imp 11115 89
imp 11116 89
all 11117
imp 11118 89
imp 361 11119
imp 11120 89
imp 11111 11121
imp 11122 89
spec 1886 0 2906
mp 11111 2906 6918
mp 361 7146 2906
mp 4212 11126 7161
intro 11127
dne 11128
intro 11129
mp 11120 11125 11130
intro 11131
mp 11123 11124 11132
intro 11133
mp 1888 2906 11134
intro 11135
mp 207 11110 11136
intro 11137
dne 11138
gen 11139
gen 11140
mp 1890 11056 11141
intro 11142
spec 4214 17 4215
= 328 183
imp 11145 89
all 11146
imp 11147 89
imp 201 361
imp 11148 11149
spec 4271 208 4272
spec 11150 17 11151
spec 10802 1 10803
mp 112 11153 7328
mp 356 11152 11154
mp 1673 2906 9974
intro 11156
dne 11157
mp 532 11155 11158
mp 602 11144 11159
subst 1684 17 0 2906 7185
mp 9958 11160 11161
intro 11162
dne 11163
intro 11164
mp 943 2906 11165
spec 1869 1 2906
mp 1674 11167 2906
intro 11168
intro 11169
mp 1872 11166 11170
intro 11171
intro 11172
gen 11173
gen 11174
gen 11175
gen 11176
mp 1880 11143 11177
intro 11178
+ 127 69
+ 0 70
= 11180 11181
imp 11182 89
all 11183
imp 11184 89
imp 11185 89
all 11186
imp 11187 89
spec 1767 1 2906
spec 1766 5 11189
+ 142 69
= 11191 11181
imp 11192 89
all 11193
imp 11194 89
imp 11195 89
all 11196
imp 11197 89
+ 142 70
= 11180 11199
imp 11200 89
all 11201
imp 11202 89
imp 11203 89
all 11204
imp 11205 89
+ 142 163
+ 285 370
= 11207 11208
imp 11209 89
all 11210
imp 11211 89
imp 11212 89
all 11213
imp 11214 89
+ 285 163
+ 17 370
= 11216 11217
imp 11218 89
all 11219
imp 11220 89
imp 11221 89
all 11222
imp 11223 89
= 11207 11217
imp 11225 89
all 11226
imp 11227 89
imp 11228 89
all 11229
imp 11230 89
imp 11224 11231
imp 11215 11232
+ 285 1801
= 11234 1812
imp 11235 89
all 11236
imp 11237 89
imp 11238 89
all 11239
imp 11240 89
= 11234 1803
imp 11242 89
all 11243
imp 11244 89
imp 11245 89
all 11246
imp 11247 89
imp 1810 11248
imp 11241 11249
all 11250
spec 1799 1 2906
spec 1798 5 11252
spec 11251 17 11253
spec 11233 0 11254
+ 127 70
= 11191 11256
imp 11257 89
all 11258
imp 11259 89
imp 11260 89
all 11261
imp 11262 89
= 1757 11208
imp 11264 89
all 11265
imp 11266 89
imp 11267 89
all 11268
imp 11269 89
imp 11224 11270
spec 1822 1 2906
spec 1821 17 11272
spec 11271 5 11273
= 70 285
imp 11275 89
all 11276
imp 11277 89
+ 285 9612
+ 17 1579
= 11279 11280
imp 11281 89
all 11282
imp 11283 89
imp 11284 89
all 11285
imp 11286 89
imp 11287 11224
imp 11278 11288
= 370 621
imp 11290 89
all 11291
imp 11292 89
+ 127 10178
+ 17 2167
= 11294 11295
imp 11296 89
all 11297
imp 11298 89
imp 11299 89
all 11300
imp 11301 89
imp 11302 1810
imp 11293 11303
all 11304
spec 1832 1 2906
spec 1831 127 11306
spec 11305 17 11307
spec 11289 5 11308
mp 1842 2906 2906
intro 11310
intro 11311
mp 1844 2906 11312
intro 11313
dne 11314
mp 606 2906 2906
intro 11316
intro 11317
mp 1841 11315 11318
intro 11319
dne 11320
mp 606 11309 11321
mp 1778 11322 2906
mp 11263 11274 11323
mp 11206 11255 11324
spec 1835 1 2906
spec 1834 17 11326
mp 525 2906 2906
intro 11328
intro 11329
mp 1844 2906 11330
intro 11331
dne 11332
mp 525 11327 11333
mp 11198 11325 11334
mp 11188 11190 11335
mp 397 2906 11336
mp 606 2906 11321
imp 2003 525
imp 481 11339
all 11340
imp 11341 89
imp 11278 11342
imp 11343 89
imp 11344 89
imp 9410 11345
mp 11344 2906 2906
intro 11347
intro 11348
mp 11346 2906 11349
intro 11350
dne 11351
mp 11341 2906 2906
intro 11353
intro 11354
mp 11343 11352 11355
intro 11356
dne 11357
spec 11340 1 11358
+ 285 69
= 11360 11181
imp 11361 89
all 11362
imp 11363 89
imp 11364 89
all 11365
imp 11366 89
spec 1766 127 11189
= 11360 11199
imp 11369 89
all 11370
imp 11371 89
imp 11372 89
all 11373
imp 11374 89
+ 621 163
= 11376 11208
imp 11377 89
all 11378
imp 11379 89
imp 11380 89
all 11381
imp 11382 89
= 11376 11217
imp 11384 89
all 11385
imp 11386 89
imp 11387 89
all 11388
imp 11389 89
imp 11224 11390
imp 11383 11391
+ 628 1801
= 11393 1812
imp 11394 89
all 11395
imp 11396 89
imp 11397 89
all 11398
imp 11399 89
= 11393 1803
imp 11401 89
all 11402
imp 11403 89
imp 11404 89
all 11405
imp 11406 89
imp 1810 11407
imp 11400 11408
all 11409
spec 1798 127 11252
spec 11410 17 11411
spec 11392 0 11412
+ 285 70
= 11191 11414
imp 11415 89
all 11416
imp 11417 89
imp 11418 89
all 11419
imp 11420 89
spec 11271 127 11273
= 70 621
imp 11423 89
all 11424
imp 11425 89
= 10179 11295
imp 11427 89
all 11428
imp 11429 89
imp 11430 89
all 11431
imp 11432 89
imp 11433 11224
imp 11426 11434
= 370 628
imp 11436 89
all 11437
imp 11438 89
+ 127 10199
+ 17 4406
= 11440 11441
imp 11442 89
all 11443
imp 11444 89
imp 11445 89
all 11446
imp 11447 89
imp 11448 1810
imp 11439 11449
all 11450
spec 1831 142 11306
spec 11451 17 11452
spec 11435 127 11453
mp 481 11454 2906
+ 142 1579
= 11279 11456
imp 11457 89
all 11458
imp 11459 89
imp 11460 89
all 11461
imp 11462 89
+ 621 10178
= 11464 11295
imp 11465 89
all 11466
imp 11467 89
imp 11468 89
all 11469
imp 11470 89
+ 17 10178
+ 621 2167
= 11472 11473
imp 11474 89
all 11475
imp 11476 89
imp 11477 89
all 11478
imp 11479 89
imp 11471 11480
+ 17 10199
= 11482 10201
imp 11483 89
all 11484
imp 11485 89
imp 11486 89
all 11487
imp 11488 89
imp 11448 11489
all 11490
spec 1822 142 2906
spec 11491 127 11492
spec 11481 17 11493
mp 11463 11494 2906
mp 10175 11455 11495
mp 11421 11422 11496
mp 11375 11413 11497
mp 525 11327 2906
mp 11198 11498 11499
mp 11367 11368 11500
mp 606 11359 11501
mp 481 11502 2906
intro 11503
intro 11504
gen 11505
mp 1847 11338 11506
intro 11507
mp 1850 11337 11508
intro 11509
intro 11510
intro 11511
gen 11512
gen 11513
gen 11514
gen 11515
mp 1859 11179 11516
intro 11517
+ 0 1006
= 1802 11519
imp 11520 89
all 11521
imp 11522 89
imp 11523 89
all 11524
imp 11525 89
+ 17 4432
= 11527 1758
imp 11528 89
all 11529
imp 11530 89
spec 11524 0 2906
+ 5 7343
= 11533 11181
spec 11529 1 2906
= 11527 1
+ 0 163
= 1 11537
= 11537 1
+ 0 1438
spec 3 1438 2906
= 11537 2
refl 11181
law 11543
subst 11542 70 1438 9398 11544
subst 11539 11540 1438 11541 11545
subst 11538 11181 1438 11546 11544
subst 7336 1438 11181 11547 9398
subst 1910 70 11181 11548 7352
+ 5 0
add0 5
law 11551
= 11527 25
refl 11533
law 11554
subst 11553 7343 0 7345 11555
subst 11536 11550 5 11552 11556
subst 11536 5 11181 11549 11557
mp 11534 11535 11558
intro 11559
mp 11531 11532 11560
intro 11561
mp 11526 2906 11562
intro 11563
gen 11564
mp 1038 2906 11565
intro 11566
dne 11567
intro 11568
gen 11569
gen 11570
mp 1836 11518 11571
intro 11572
+ 127 1579
= 10167 11574
imp 11575 89
all 11576
imp 11577 89
imp 11578 89
all 11579
imp 11580 89
+ 142 2167
= 10179 11582
imp 11583 89
all 11584
imp 11585 89
imp 11586 89
all 11587
imp 11588 89
+ 621 10199
+ 285 4406
= 11590 11591
imp 11592 89
all 11593
imp 11594 89
imp 11595 89
all 11596
imp 11597 89
* 628 462
+ 285 11599
= 11600 11582
imp 11601 89
all 11602
imp 11603 89
spec 11596 69 2906
* 621 69
+ 142 11606
* 621 70
+ 127 11608
= 11607 11609
spec 11602 70 2906
= 11600 1
* 9610 5
+ 142 11613
* 628 127
* 11615 17
+ 285 11616
= 11617 1
+ 285 9610
= 11619 1
= 10167 1
+ 127 9611
* 11615 5
+ 142 11623
= 11624 1
* 17 621
* 1 11626
+ 11627 127
* 628 163
+ 142 11629
= 1 11630
= 11630 1
+ 127 11627
= 143 10966
spec 15 127 2906
spec 11634 11627 11635
= 11630 143
= 11629 1
* 621 1438
* 628 2547
= 11640 1
* 1 9610
* 5 11615
= 11643 59
* 1 628
= 2167 11645
spec 66 621 2906
spec 11646 17 11647
refl 11642
law 11649
subst 11644 9610 11626 11648 11650
* 5299 17
* 862 1
* 5 2167
= 11653 11654
spec 85 621 8783
spec 11655 17 11656
* 1579 17
* 10178 127
= 11659 1150
spec 11646 1 11647
refl 11658
law 11662
subst 11660 1579 5299 11661 11663
= 1 11659
* 10178 1
* 628 59
= 11666 11667
* 10199 1
* 794 59
= 11669 11670
all 11671
spec 86 621 2906
spec 11672 1 11673
spec 11668 17 11674
subst 11665 11658 11639 11675 11663
subst 11641 11658 11652 11664 11676
subst 11641 11652 11642 11657 11677
subst 11641 11642 11627 11651 11678
= 11629 2167
refl 11608
law 11681
subst 11680 70 1438 9398 11682
subst 11638 11639 11627 11679 11683
refl 11609
law 11685
subst 11637 11608 11627 11684 11686
subst 11632 11633 11628 11636 11687
subst 11631 11609 11628 11688 11686
= 11624 143
= 11623 1
* 11626 1
* 6619 5
= 11693 1
* 17 5299
* 127 862
= 11696 1
* 1438 621
spec 9756 621 9757
* 70 621
* 163 628
= 11701 11645
refl 11700
law 11703
subst 11702 70 1438 9398 11704
= 1 11701
spec 8799 621 9768
subst 11706 11700 11695 11707 11704
subst 11697 11700 11698 11705 11708
subst 11697 11698 11627 11699 11709
* 17 1579
* 127 10178
= 11712 370
refl 11711
law 11714
subst 11713 1579 5299 11661 11715
* 6619 1
* 127 2167
= 11717 11718
spec 9766 621 9767
spec 11719 1 11720
subst 11694 11711 11695 11716 11721
subst 11694 11695 11627 11710 11722
= 11623 64
refl 9611
law 11725
subst 11724 9610 11626 11648 11726
subst 11691 11692 11627 11723 11727
refl 11622
law 11729
subst 11690 9611 11627 11728 11730
subst 11625 11633 11628 11636 11731
subst 11625 11628 11609 11689 11732
+ 142 64
= 10167 11734
= 1 11615
refl 9610
law 11737
subst 11736 9610 285 2906 11738
refl 1771
law 11740
subst 11735 285 9610 11739 11741
subst 11621 11622 11609 11733 11742
subst 11620 1771 11609 11743 2906
+ 285 1438
= 11617 11745
refl 11614
law 11747
subst 11746 9610 285 2906 11748
subst 11618 1770 11609 11744 11749
* 5 11626
+ 11751 142
= 1 11617
+ 142 11751
spec 5303 11751 5304
= 11617 1403
= 11616 1
* 11626 5
* 6619 17
= 11759 1
* 17 1049
* 127 5456
= 11762 1
* 8779 621
= 9747 9773
spec 8800 17 8801
spec 11765 621 11766
* 69 621
* 462 628
= 11769 11645
refl 11768
law 11771
subst 11770 69 8779 9280 11772
= 1 11769
= 1295 9736
spec 9766 5 9767
spec 11775 621 11776
subst 11774 11768 11761 11777 11772
subst 11763 11768 11764 11773 11778
subst 11763 11764 11751 11767 11779
* 17 9612
* 628 17
* 127 11782
= 11783 370
spec 11646 5 11647
refl 11781
law 11786
subst 11784 9612 1049 11785 11787
spec 11719 5 11720
subst 11760 11781 11761 11788 11789
subst 11760 11761 11751 11780 11790
= 11616 1438
refl 11613
law 11793
subst 11792 9610 11626 11648 11794
subst 11757 11758 11751 11791 11795
subst 11756 11613 11751 11796 11748
subst 11618 11754 11752 11755 11797
subst 11753 11614 11752 11798 11748
= 11600 1403
= 11599 1
* 621 8779
* 628 2023
= 11803 1
* 5 9610
* 17 11615
= 11806 70
refl 11805
law 11808
subst 11807 9610 11626 11648 11809
* 1049 17
* 5456 1
* 17 2167
= 11812 11813
spec 8800 621 8801
spec 11814 17 11815
* 9612 17
* 11782 127
= 11818 1150
refl 11817
law 11820
subst 11819 9612 1049 11785 11821
= 1 11818
* 11782 1
* 628 70
= 11824 11825
spec 11672 5 11673
spec 11826 17 11827
subst 11823 11817 11802 11828 11821
subst 11804 11817 11811 11822 11829
subst 11804 11811 11805 11816 11830
subst 11804 11805 11751 11810 11831
= 11599 2167
refl 11606
law 11834
subst 11833 69 8779 9280 11835
subst 11801 11802 11751 11832 11836
refl 11607
law 11838
subst 11800 11606 11751 11837 11839
subst 11612 11754 11752 11755 11840
subst 11612 11752 11614 11799 11841
subst 11612 11614 11609 11750 11842
mp 11610 11611 11843
intro 11844
mp 11604 11605 11845
intro 11846
mp 11598 2906 11847
intro 11848
gen 11849
mp 1774 2906 11850
intro 11851
dne 11852
mp 11589 2906 11853
intro 11854
gen 11855
mp 1777 2906 11856
intro 11857
dne 11858
mp 11581 2906 11859
intro 11860
gen 11861
mp 1826 2906 11862
intro 11863
dne 11864
intro 11865
intro 11866
gen 11867
gen 11868
gen 11869
gen 11870
mp 1833 11573 11871
intro 11872
spec 10173 1 2906
= 1803 1802
spec 10161 5 2906
+ 142 4999
= 1 11877
refl 1802
law 11879
subst 11878 1802 1803 2906 11880
mp 11875 11876 11881
intro 11882
mp 10163 11874 11883
intro 11884
mp 10175 2906 11885
intro 11886
gen 11887
mp 1806 2906 11888
intro 11889
dne 11890
mp 10166 2906 11891
intro 11892
gen 11893
mp 1809 2906 11894
intro 11895
dne 11896
intro 11897
gen 11898
gen 11899
gen 11900
mp 1823 11873 11901
intro 11902
= 11279 11574
imp 11904 89
all 11905
imp 11906 89
imp 11907 89
all 11908
imp 11909 89
= 11464 11582
imp 11911 89
all 11912
imp 11913 89
imp 11914 89
all 11915
imp 11916 89
+ 628 10199
= 11918 11591
imp 11919 89
all 11920
imp 11921 89
imp 11922 89
all 11923
imp 11924 89
+ 794 8507
+ 621 2815
= 11926 11927
imp 11928 89
all 11929
imp 11930 89
imp 11931 89
all 11932
imp 11933 89
* 794 148
+ 628 11935
= 11936 11591
imp 11937 89
all 11938
imp 11939 89
spec 11932 150 2906
* 628 150
+ 621 11942
* 628 25
+ 142 11944
= 11943 11945
spec 11938 25 2906
= 11936 1
+ 621 11615
+ 11949 10178
* 794 142
+ 628 11951
* 794 17
+ 11952 11953
= 11954 1
+ 285 11782
+ 11956 10178
+ 621 10660
+ 11958 11953
= 11959 1
+ 10179 11782
+ 621 11953
+ 11962 10660
= 11963 1
+ 11582 11782
+ 285 10199
+ 11966 10660
= 11967 1
+ 5456 142
+ 11645 11969
* 794 150
+ 285 11971
= 1 11972
= 11972 1
+ 11645 5456
+ 142 11975
+ 1120 5473
+ 285 11977
= 11978 1
+ 142 5456
+ 11645 11980
+ 285 5473
+ 1120 11982
+ 1120 1
= 11983 11984
spec 5303 5456 5304
refl 11981
law 11987
subst 11985 11980 11969 11986 11988
+ 285 11984
+ 1120 1403
= 11990 11991
+ 621 8
+ 5 1528
= 11993 11994
all 11995
spec 34 142 2906
spec 11996 11645 11997
spec 11992 5456 11998
subst 11979 11981 11970 11989 11999
= 11972 1403
= 11971 1
* 628 42
+ 5 127
* 794 12004
= 12005 1
+ 2167 11782
+ 10199 10660
= 12008 1
+ 11645 11782
+ 1120 10660
= 12011 11984
* 1 794
= 4406 12013
spec 66 628 2906
spec 12014 17 12015
refl 12010
law 12017
subst 12012 11782 5456 12016 12018
+ 1 10660
= 12008 12020
spec 12014 1 12015
refl 12007
law 12023
subst 12021 2167 11645 12022 12024
subst 12009 12010 11975 12019 12025
* 794 8
+ 10199 4406
= 12027 12028
* 827 8
+ 8507 2815
= 12030 12031
all 12032
spec 74 628 2906
spec 12033 1 12034
spec 12029 17 12035
subst 12006 12007 11975 12026 12036
= 11971 4406
spec 6150 1 6151
refl 11944
law 12040
subst 12038 25 42 12039 12041
subst 12002 12003 11975 12037 12042
refl 11945
law 12044
subst 12001 11944 11975 12043 12045
subst 11974 11976 11970 12000 12046
subst 11973 11945 11970 12047 12045
+ 11645 142
+ 12049 5456
+ 1120 285
+ 12051 5473
= 12052 1
+ 12051 1
= 12054 11991
* 17 827
+ 12056 5
+ 12057 1
+ 12056 8
= 12058 12059
all 12060
spec 23 11645 2906
spec 12061 142 12062
spec 12055 5456 12063
subst 12053 11981 11970 11989 12064
+ 12049 11782
+ 12051 10660
= 12067 12054
refl 12066
law 12069
subst 12068 11782 5456 12016 12070
= 11967 12020
= 11966 1
+ 142 11645
spec 5303 11645 5304
= 11966 1403
refl 11582
law 12077
subst 12076 2167 11645 12022 12078
subst 12073 12074 12049 12075 12079
refl 11965
law 12081
subst 12072 11582 12049 12080 12082
subst 11968 12066 12050 12071 12083
subst 11968 12050 11970 12065 12084
subst 11968 11970 11945 12048 12085
= 11963 12020
refl 11961
law 12088
subst 12087 10179 11582 2906 12089
subst 11964 11965 11945 12086 12090
+ 5456 285
+ 862 12092
= 1 11963
+ 862 285
+ 12095 5456
* 17 794
+ 12097 621
+ 12098 5473
= 12099 1
+ 285 5456
+ 862 12101
+ 621 5473
+ 12097 12103
+ 12097 1
= 12104 12105
spec 5272 5456 5273
refl 12102
law 12108
subst 12106 12101 12092 12107 12109
+ 12098 1
+ 12097 1528
= 12111 12112
* 127 827
+ 12114 5
+ 12115 1
+ 12114 8
= 12116 12117
all 12118
spec 23 862 2906
spec 12119 285 12120
spec 12113 5456 12121
subst 12100 12102 12093 12110 12122
+ 12095 11782
+ 12098 10660
= 12125 12111
refl 12124
law 12127
subst 12126 11782 5456 12016 12128
= 11962 1
+ 285 862
spec 5272 862 5273
= 11962 1528
spec 12014 5 12015
refl 10179
law 12135
subst 12133 10178 862 12134 12136
subst 12130 12131 12095 12132 12137
subst 12087 10179 12095 12138 12089
subst 11964 12124 12096 12129 12139
subst 11964 12096 12093 12123 12140
subst 12094 11961 12093 12141 12089
+ 12092 862
+ 5473 621
+ 12144 12097
= 12145 1
+ 5456 12095
+ 5473 12105
+ 5473 1
+ 12097 12149
= 12148 12150
+ 5513 8
+ 5513 1
+ 5 12153
= 12152 12154
all 12155
spec 34 5456 2906
spec 12156 862 12157
spec 12151 285 12158
+ 5456 12131
+ 621 12097
+ 5473 12161
= 12162 12149
refl 12160
law 12164
subst 12163 12131 12095 12132 12165
+ 12144 1
+ 5473 1528
= 12167 12168
+ 5513 5
+ 12170 1
= 12171 12152
all 12172
spec 23 5456 2906
spec 12173 285 12174
spec 12169 862 12175
subst 12146 12160 12147 12166 12176
subst 12146 12147 12093 12159 12177
+ 12092 10178
+ 12144 11953
= 12180 12167
refl 12179
law 12182
subst 12181 10178 862 12134 12183
+ 1 11953
= 11959 12185
= 11958 1
= 11958 1528
refl 11956
law 12189
subst 12188 11782 5456 12016 12190
subst 12187 12101 12092 12107 12191
refl 11957
law 12193
subst 12186 11956 12092 12192 12194
subst 11960 12179 12143 12184 12195
subst 11960 12143 12093 12178 12196
subst 11960 12093 11961 12142 12197
subst 11960 11961 11945 12091 12198
= 11954 12185
refl 11950
law 12201
subst 12200 11949 11956 2906 12202
subst 11955 11957 11945 12199 12203
+ 6619 621
+ 862 12205
= 1 11954
+ 12205 862
* 142 794
+ 12209 628
+ 12210 12097
= 12211 1
+ 862 621
+ 6619 12213
+ 12209 12105
+ 12209 1
+ 12097 12216
= 12215 12217
* 285 827
+ 12219 8
+ 12219 1
+ 5 12221
= 12220 12222
all 12223
spec 34 6619 2906
spec 12224 862 12225
spec 12218 621 12226
+ 621 862
+ 6619 12228
+ 628 12097
+ 12209 12230
= 12231 12216
+ 1 628
= 2122 12233
spec 15 621 2906
spec 12234 862 12235
refl 12229
law 12237
subst 12232 12228 12213 12236 12238
+ 12210 1
+ 12209 2122
= 12240 12241
+ 12219 5
+ 12243 1
= 12244 12220
all 12245
spec 23 6619 2906
spec 12246 621 12247
spec 12242 862 12248
subst 12212 12229 12214 12239 12249
subst 12212 12214 12206 12227 12250
+ 12205 10178
+ 12210 11953
= 12253 12240
refl 12252
law 12255
subst 12254 10178 862 12134 12256
= 11952 1
+ 621 6619
spec 12234 6619 12235
= 11952 2122
spec 12014 127 12015
refl 11949
law 12263
subst 12261 11615 6619 12262 12264
subst 12258 12259 12205 12260 12265
subst 12200 11949 12205 12266 12202
subst 11955 12252 12208 12257 12267
subst 11955 12208 12206 12251 12268
subst 12207 11950 12206 12269 12202
+ 862 6619
+ 621 12271
+ 12097 12209
+ 628 12273
= 12274 1
+ 862 12259
+ 628 12209
+ 12097 12277
= 12278 12105
refl 12276
law 12280
subst 12279 12259 12205 12260 12281
+ 628 12105
+ 12097 2122
= 12283 12284
+ 794 8
+ 5 4381
= 12286 12287
all 12288
spec 34 621 2906
spec 12289 862 12290
spec 12285 6619 12291
subst 12275 12276 12206 12282 12292
= 11936 2122
= 11935 1
* 628 12004
+ 17 142
* 794 12297
= 12298 1
+ 10178 11615
+ 11953 11951
= 12301 1
+ 862 11615
+ 12097 11951
= 12304 12105
refl 12303
law 12306
subst 12305 11615 6619 12262 12307
+ 1 11951
= 12301 12309
refl 12300
law 12311
subst 12310 10178 862 12134 12312
subst 12302 12303 12271 12308 12313
* 794 25
+ 11953 4406
= 12315 12316
spec 12033 5 12034
spec 12317 127 12318
subst 12299 12300 12271 12314 12319
= 11935 4406
spec 11634 5 11635
refl 11942
law 12323
subst 12321 150 12004 12322 12324
subst 12295 12296 12271 12320 12325
refl 11943
law 12327
subst 12294 11942 12271 12326 12328
subst 11948 12272 12206 12293 12329
subst 11948 12206 11950 12270 12330
subst 11948 11950 11945 12204 12331
mp 11946 11947 12332
intro 12333
mp 11940 11941 12334
intro 12335
mp 11934 2906 12336
intro 12337
gen 12338
mp 11585 2906 12339
intro 12340
dne 12341
mp 11925 2906 12342
intro 12343
gen 12344
mp 11588 2906 12345
intro 12346
dne 12347
mp 11917 2906 12348
intro 12349
gen 12350
mp 1774 2906 12351
intro 12352
dne 12353
mp 11910 2906 12354
intro 12355
gen 12356
mp 1777 2906 12357
intro 12358
dne 12359
intro 12360
intro 12361
gen 12362
gen 12363
gen 12364
gen 12365
mp 1800 11903 12366
intro 12367
+ 127 161
= 1006 12369
imp 12370 89
all 12371
imp 12372 89
= 1006 161
imp 12374 89
all 12375
imp 12376 89
+ 142 5
= 1342 12378
imp 12379 89
all 12380
imp 12381 89
= 1342 142
imp 12383 89
all 12384
imp 12385 89
imp 12382 12386
imp 1346 12387
= 1579 18
imp 12389 89
all 12390
imp 12391 89
= 1579 17
imp 12393 89
all 12394
imp 12395 89
imp 12392 12396
imp 1622 12397
all 12398
spec 1755 127 2906
spec 12399 17 12400
spec 12388 163 12401
= 163 163
spec 12375 5 2906
refl 163
law 12405
mp 12403 12404 12406
intro 12407
mp 12377 12402 12408
= 370 1757
spec 12371 1 2906
= 1 12369
refl 1757
law 12413
subst 12412 1757 1758 2906 12414
+ 0 1801
= 1 12416
= 12416 1
+ 0 1150
spec 3 1150 2906
= 12416 2
refl 1758
law 12422
subst 12421 370 1150 8831 12423
subst 12418 12419 1150 12420 12424
subst 12417 1758 1150 12425 12423
subst 4431 1150 1758 12426 8831
subst 4431 1758 1757 12415 12427
mp 12410 12411 12428
intro 12429
mp 12373 12409 12430
mp 1827 2906 12431
intro 12432
gen 12433
mp 1761 2906 12434
intro 12435
dne 12436
mp 374 2906 12437
intro 12438
gen 12439
mp 1764 2906 12440
intro 12441
dne 12442
intro 12443
gen 12444
gen 12445
mp 1768 12368 12446
intro 12447
+ 5 17
= 370 12449
imp 12450 89
all 12451
imp 12452 89
= 1006 17
imp 12454 89
all 12455
imp 12456 89
= 1006 18
imp 12458 89
all 12459
imp 12460 89
imp 12461 1010
imp 12457 12462
= 1342 18
imp 12464 89
all 12465
imp 12466 89
imp 12467 1346
imp 1450 12468
all 12469
spec 1750 17 2906
spec 12470 1 12471
spec 12463 5 12472
mp 1043 12473 2906
spec 10455 1 10456
subst 1010 8 13 12475 2906
mp 12453 12474 12476
intro 12477
intro 12478
gen 12479
gen 12480
gen 12481
mp 1756 12448 12482
intro 12483
= 1006 2221
imp 12485 89
all 12486
= 1342 127
imp 12488 89
all 12489
imp 12490 89
+ 7544 1
= 12492 142
imp 12493 89
all 12494
imp 12495 89
spec 102 142 2906
subst 1622 0 17 11161 12497
intro 12498
= 128 0
imp 12500 89
all 12501
imp 12502 89
spec 1658 17 2906
+ 127 142
+ 12505 1
+ 0 142
= 12506 12507
imp 12508 89
all 12509
imp 12510 89
+ 12378 1
+ 0 5
= 12512 12513
imp 12514 89
all 12515
imp 12516 89
= 143 0
imp 12518 89
all 12519
imp 12520 89
imp 12517 12521
+ 584 1
= 12523 18
imp 12524 89
all 12525
imp 12526 89
imp 12527 7309
all 12528
spec 181 17 2906
spec 12529 0 12530
spec 12522 127 12531
= 12492 12507
imp 12533 89
all 12534
imp 12535 89
= 12506 7544
imp 12537 89
all 12538
imp 12539 89
+ 142 285
+ 12541 1
= 12542 7664
imp 12543 89
all 12544
imp 12545 89
+ 7664 1
= 12547 5
imp 12548 89
all 12549
imp 12550 89
= 12542 5
imp 12552 89
all 12553
imp 12554 89
imp 12551 12555
imp 12546 12556
+ 0 127
+ 285 621
+ 12559 1
= 12560 17
imp 12561 89
all 12562
imp 12563 89
= 12560 5
imp 12565 89
all 12566
imp 12567 89
imp 123 12568
imp 12564 12569
all 12570
+ 17 127
spec 140 12572 2906
spec 12571 2221 12573
spec 12557 12558 12574
= 12572 2221
= 12505 1
imp 12577 12555
spec 125 12572 2906
spec 12578 2221 12579
spec 11634 17 11635
refl 2221
law 12582
subst 7545 2221 12572 12581 12583
mp 12576 12580 12584
mp 12540 12575 12585
= 143 12507
imp 12587 89
all 12588
imp 12589 89
= 12547 285
imp 12591 89
all 12592
imp 12593 89
imp 7313 12551
imp 12594 12595
+ 621 285
+ 12597 1
= 12598 17
imp 12599 89
all 12600
imp 12601 89
= 12598 5
imp 12603 89
all 12604
imp 12605 89
imp 123 12606
imp 12602 12607
all 12608
spec 140 2221 2906
spec 12609 127 12610
spec 12596 12558 12611
mp 12496 12612 2906
= 127 12558
= 142 1
imp 12615 7313
spec 125 127 2906
spec 12616 12558 12617
= 1 12507
spec 3 127 2906
refl 12558
law 12621
subst 12619 12558 127 12620 12622
mp 12614 12618 12623
mp 12590 12613 12624
mp 12536 12586 12625
mp 12511 12532 12626
mp 12503 12504 12627
mp 942 12499 12628
intro 12629
= 10597 142
imp 12631 89
all 12632
imp 12633 89
= 12492 1769
imp 12635 89
all 12636
imp 12637 89
= 12547 9610
imp 12639 89
all 12640
imp 12641 89
+ 9610 1
= 12643 5
imp 12644 89
all 12645
imp 12646 89
imp 12647 12551
imp 12642 12648
spec 12609 1006 12610
spec 12649 127 12650
= 2221 1006
= 7544 1
imp 12653 12551
spec 125 2221 2906
spec 12654 1006 12655
= 1 1769
refl 1006
law 12658
subst 12657 1006 2221 2906 12659
mp 12652 12656 12660
mp 12638 12651 12661
= 10385 142
imp 12663 89
all 12664
imp 12665 89
= 10597 4999
imp 12667 89
all 12668
imp 12669 89
= 12643 8608
imp 12671 89
all 12672
imp 12673 89
+ 8608 1
= 12675 5
imp 12676 89
all 12677
imp 12678 89
imp 12679 12647
imp 12674 12680
+ 11615 1
= 12682 17
imp 12683 89
all 12684
imp 12685 89
= 12682 5
imp 12687 89
all 12688
imp 12689 89
imp 123 12690
imp 12686 12691
all 12692
spec 140 1006 2906
spec 12693 1801 12694
spec 12681 127 12695
= 1403 285
imp 12697 89
all 12698
imp 12699 89
= 1528 621
imp 12701 89
all 12702
imp 12703 89
= 12643 9612
imp 12705 89
all 12706
imp 12707 89
imp 123 12708
imp 12704 12709
= 2122 628
imp 12711 89
all 12712
imp 12713 89
+ 11782 1
= 12715 10178
imp 12716 89
all 12717
imp 12718 89
imp 123 12719
imp 12714 12720
all 12721
= 4381 127
imp 12723 89
all 12724
imp 12725 89
+ 11953 1
= 12727 163
imp 12728 89
all 12729
imp 12730 89
imp 123 12731
imp 12726 12732
all 12733
all 12734
spec 172 142 2906
spec 12735 142 12736
spec 12722 1 12737
spec 12710 5 12738
spec 107 142 2906
mp 12700 12739 12740
imp 401 393
spec 221 5 2906
spec 12742 1 12743
mp 215 12744 2906
mp 219 12741 12745
mp 12670 12696 12746
= 1801 127
= 4999 1
imp 12749 12679
spec 125 1801 2906
spec 12750 127 12751
mp 12748 12752 2906
mp 12666 12747 12753
mp 12634 12662 12754
mp 12496 12630 12755
mp 12491 2906 12756
intro 12757
= 1579 142
imp 12759 89
all 12760
imp 12761 89
spec 12760 1 2906
= 10159 7544
+ 1 9612
= 12765 10966
= 9612 142
imp 12766 12767
+ 1 11782
= 12769 13
= 11782 5
imp 12770 12771
all 12772
spec 46 1342 2906
spec 12773 127 12774
spec 12768 142 12775
= 11279 1
+ 4999 1342
+ 8608 9612
= 12779 1
* 285 25
* 621 150
= 12782 1
= 12782 1579
refl 12781
law 12785
subst 12784 25 5 2906 12786
subst 12783 1769 7544 2906 12787
= 1 12782
* 621 128
+ 8608 1579
= 12790 12791
* 628 8
+ 10178 2167
= 12793 12794
all 12795
spec 74 285 2906
spec 12796 17 12797
spec 12792 1 12798
subst 12789 12781 12778 12799 12786
subst 12780 12781 7544 12788 12800
= 11279 12765
= 1 8608
refl 4999
law 12804
subst 12803 4999 142 2906 12805
refl 10159
law 12807
subst 12802 142 4999 12806 12808
subst 12777 12778 7544 12801 12809
mp 12764 12776 12810
mp 12488 12763 12811
intro 12812
mp 12762 2906 12813
intro 12814
gen 12815
mp 122 2906 12816
intro 12817
dne 12818
mp 12491 2906 12819
intro 12820
mp 215 12758 12821
intro 12822
dne 12823
mp 12491 2906 12824
intro 12825
gen 12826
mp 12487 2906 12827
intro 12828
dne 12829
mp 12457 2906 12830
intro 12831
gen 12832
mp 373 2906 12833
intro 12834
dne 12835
intro 12836
intro 12837
gen 12838
gen 12839
gen 12840
mp 1751 12484 12841
intro 12842
mp 1726 2906 2906
intro 12844
intro 12845
mp 1728 2906 12846
intro 12847
dne 12848
mp 397 2906 2906
intro 12850
intro 12851
mp 1725 12849 12852
intro 12853
dne 12854
mp 397 2906 12855
mp 1728 2906 11330
intro 12857
dne 12858
mp 525 2906 12859
imp 606 525
imp 481 12861
all 12862
imp 12863 89
imp 9292 12864
imp 12865 89
imp 12866 89
imp 9410 12867
mp 12866 2906 2906
intro 12869
intro 12870
mp 12868 2906 12871
intro 12872
dne 12873
mp 12863 2906 2906
intro 12875
intro 12876
mp 12865 12874 12877
intro 12878
dne 12879
spec 12862 1 12880
mp 606 12881 2906
mp 525 12882 2906
intro 12883
intro 12884
gen 12885
mp 1732 12860 12886
intro 12887
mp 1735 12856 12888
intro 12889
intro 12890
gen 12891
gen 12892
gen 12893
mp 1742 12843 12894
intro 12895
imp 1697 89
all 12897
imp 12898 89
imp 10378 89
all 12900
imp 12901 89
spec 12900 1 2906
imp 1868 10378
imp 1909 10408
all 12905
imp 10502 10434
all 12907
all 12908
spec 1701 127 2906
spec 12909 17 12910
spec 12906 5 12911
spec 12904 1 12912
mp 1674 12913 2906
mp 1697 12903 12914
intro 12915
mp 12902 2906 12916
intro 12917
gen 12918
mp 1676 2906 12919
intro 12920
dne 12921
mp 12899 2906 12922
intro 12923
gen 12924
mp 1679 11070 12925
intro 12926
dne 12927
mp 1718 2906 12928
intro 12929
= 5 5
imp 206 12931
+ 59 17
= 12933 17
imp 12934 89
all 12935
imp 12936 89
imp 12937 89
imp 201 12938
imp 12939 89
imp 361 12940
imp 12941 89
imp 12932 12942
imp 12943 89
spec 1716 5 2906
intro 4938
mp 12932 2906 12946
mp 12941 12947 11130
intro 12948
mp 12944 12945 12949
intro 12950
mp 1718 2906 12951
intro 12952
mp 207 12930 12953
intro 12954
dne 12955
gen 12956
gen 12957
mp 1720 12896 12958
intro 12959
mp 1685 2906 11165
mp 532 2906 11158
spec 1688 5 2906
mp 1673 2906 10517
intro 12964
dne 12965
mp 1671 12963 12966
intro 12967
mp 1690 12962 12968
intro 12969
intro 12970
mp 1694 12961 12971
intro 12972
intro 12973
gen 12974
gen 12975
gen 12976
gen 12977
mp 1702 12960 12978
intro 12979
spec 451 1 2906
mp 361 12981 2906
imp 10291 89
all 12983
imp 12984 89
imp 10304 89
all 12986
imp 12987 89
subst 1647 5 208 2906 4938
= 7 183
imp 12990 89
all 12991
imp 12992 89
+ 10874 5
= 12994 142
imp 12995 89
all 12996
imp 12997 89
imp 12998 89
imp 12993 12999
imp 13000 89
imp 13001 89
all 13002
spec 429 1 2906
spec 428 17 13004
+ 10885 1
= 13006 285
imp 13007 89
imp 9929 13008
imp 13009 89
imp 13010 89
all 13011
imp 13012 89
imp 13013 89
all 13014
imp 13015 89
= 7 667
imp 13017 89
all 13018
imp 13019 89
+ 672 1
= 13021 621
imp 13022 89
imp 13020 13023
imp 13024 89
imp 13025 89
all 13026
imp 13027 89
imp 13028 89
all 13029
imp 13030 89
spec 13029 1 2906
imp 690 12996
imp 13033 89
spec 13011 5 2906
mp 690 2906 2906
mp 12995 13036 2906
intro 13037
mp 13034 13035 13038
intro 13039
mp 13013 13032 13040
intro 13041
mp 13031 2906 13042
intro 13043
gen 13044
mp 12997 2906 13045
intro 13046
dne 13047
intro 13048
mp 12998 2906 2906
intro 13050
intro 13051
mp 13000 2906 13052
intro 13053
dne 13054
mp 12998 13049 13055
intro 13056
mp 12993 2906 2906
intro 13058
intro 13059
mp 13000 2906 13060
intro 13061
dne 13062
mp 12993 13057 13063
intro 13064
mp 13001 13065 2906
mp 13016 2906 13066
intro 13067
gen 13068
mp 13003 13005 13069
intro 13070
dne 13071
subst 12988 208 5 12989 13072
mp 12985 2906 13073
intro 13074
gen 13075
mp 211 12982 13076
intro 13077
dne 13078
intro 13079
gen 13080
gen 13081
mp 1683 12980 13082
intro 13083
mp 102 2906 9711
spec 92 1 2906
mp 92 2906 13086
gen 6947
mp 1662 13087 13088
intro 13089
mp 1665 13085 13090
intro 13091
gen 13092
mp 1669 13084 13093
intro 13094
spec 229 1 2906
spec 228 0 13096
mp 1657 13097 2906
mp 112 13098 7328
intro 13099
gen 13100
mp 1659 13095 13101
intro 13102
imp 2199 2161
imp 13104 89
imp 13105 89
all 13106
imp 13107 89
imp 13108 2175
imp 13109 89
imp 13110 89
imp 2325 13111
imp 13112 89
imp 13113 89
imp 2184 13114
imp 13115 89
imp 5825 2327
imp 13117 89
imp 13118 89
all 13119
imp 13120 89
imp 13121 2335
imp 13122 89
imp 13123 89
imp 6827 13124
imp 13125 89
imp 13126 89
imp 6069 13127
imp 13128 89
= 17 142
imp 13129 13130
imp 13116 13131
imp 4650 6851
imp 7763 13133
all 13134
all 13135
imp 3888 1409
= 1150 827
imp 13138 89
imp 3622 13139
imp 13140 89
imp 13141 89
all 13142
imp 13143 89
= 2883 127
imp 13145 89
all 13146
imp 13147 89
imp 13148 89
imp 3911 13149
imp 2882 13150
imp 13151 89
imp 13144 13152
imp 13153 89
imp 13154 89
imp 13137 13155
imp 13156 89
imp 13157 89
imp 3608 13158
imp 13159 89
imp 4721 1635
imp 13160 13161
all 13162
all 13163
all 13164
imp 3710 1568
imp 13166 89
imp 13167 89
all 13168
imp 13169 89
= 2977 127
imp 13171 89
all 13172
imp 13173 89
imp 13174 89
imp 1578 13175
imp 2976 13176
imp 13177 89
imp 13170 13178
imp 13179 89
imp 13180 89
imp 1535 13181
imp 13182 89
imp 13183 89
imp 3695 13184
imp 13185 89
imp 2967 1613
imp 13187 89
imp 13188 89
all 13189
imp 13190 89
imp 13191 5587
imp 13192 89
imp 13193 89
imp 1597 13194
imp 13195 89
imp 13196 89
imp 2936 13197
imp 13198 89
imp 13199 1635
imp 13186 13200
all 13201
all 13202
all 13203
all 13204
spec 1642 285 2906
spec 13205 142 13206
spec 13165 5 13207
spec 13136 1 13208
spec 6881 127 13209
spec 13132 17 13210
mp 1634 13211 2906
mp 1595 13212 2906
mp 10341 2906 13213
intro 13214
gen 13215
mp 1645 2906 13216
intro 13217
dne 13218
intro 13219
gen 13220
intro 13221
gen 13222
gen 13223
gen 13224
gen 13225
mp 1654 13103 13226
intro 13227
imp 1532 89
= 8 285
imp 13230 89
all 13231
imp 13232 89
imp 13233 12615
imp 7313 13234
spec 229 127 2906
spec 13235 5 13236
imp 1566 2003
all 13238
imp 13239 1388
imp 1388 13239
imp 13241 89
imp 13240 13242
imp 1611 1612
all 13244
imp 2199 2326
all 13246
imp 5825 4467
all 13248
imp 13249 10841
imp 10841 13249
imp 13251 89
imp 13250 13252
imp 13253 89
imp 2209 13254
imp 13247 13255
imp 2121 13256
imp 2108 13257
imp 4400 3513
all 13259
imp 4302 2112
all 13261
= 1528 17
imp 13263 89
all 13264
imp 13265 89
imp 13262 13266
imp 13266 13262
imp 13268 89
imp 13267 13269
imp 13270 89
imp 4411 13271
imp 13260 13272
imp 3520 13273
imp 3230 13274
all 13275
imp 2805 994
all 13277
imp 4240 606
all 13279
= 2122 17
imp 13281 89
all 13282
imp 13283 89
imp 13280 13284
imp 13284 13280
imp 13286 89
imp 13285 13287
imp 13288 89
imp 2820 13289
imp 13278 13290
imp 1005 13291
imp 2814 13292
all 13293
all 13294
imp 2873 994
all 13296
imp 3622 606
all 13298
imp 13299 1388
imp 1388 13299
imp 13301 89
imp 13300 13302
imp 13303 89
imp 2888 13304
imp 13297 13305
imp 1005 13306
imp 2882 13307
all 13308
all 13309
all 13310
spec 1401 285 2906
spec 13311 127 13312
spec 13295 142 13313
spec 13276 5 13314
spec 13258 1 13315
= 2122 5
imp 13317 89
all 13318
imp 13319 89
imp 13320 89
imp 13321 10618
spec 351 285 2906
spec 13322 51 13323
mp 13229 13324 2906
mp 1577 13316 13325
mp 1578 13326 2906
imp 2343 13247
imp 4451 13260
all 13329
imp 4492 13278
all 13331
all 13332
spec 1474 285 2906
spec 13333 142 13334
spec 13330 5 13335
spec 13328 1 13336
mp 1634 13337 2906
mp 13245 13327 13338
imp 2343 2334
imp 4451 4442
all 13341
imp 4492 4483
all 13343
all 13344
spec 1479 285 2906
spec 13345 142 13346
spec 13342 5 13347
spec 13340 1 13348
mp 1634 13349 2906
mp 1577 13350 13325
mp 1578 13351 2906
mp 1623 13339 13352
mp 13240 2906 2906
intro 13354
intro 13355
mp 13243 13353 13356
intro 13357
dne 13358
imp 13129 13249
imp 4400 2112
all 13361
imp 4451 13362
all 13363
imp 2805 606
all 13365
imp 4492 13366
all 13367
all 13368
spec 1486 285 2906
spec 13369 142 13370
spec 13364 127 13371
spec 13360 17 13372
mp 1595 13373 2906
mp 13239 13359 13374
mp 1388 13237 13375
imp 1611 2003
all 13377
imp 13378 9830
imp 9830 13378
imp 13380 89
imp 13379 13381
imp 1566 1567
all 13383
imp 5825 2326
all 13385
imp 2199 4467
all 13387
imp 13388 10837
imp 10837 13388
imp 13390 89
imp 13389 13391
imp 13392 89
imp 2209 13393
imp 13386 13394
imp 2121 13395
imp 2108 13396
imp 4550 2112
all 13398
imp 13399 1388
imp 1388 13399
imp 13401 89
imp 13400 13402
imp 13403 89
imp 4411 13404
imp 13260 13405
imp 3520 13406
imp 3230 13407
all 13408
imp 7745 606
all 13410
imp 13411 7309
imp 7309 13411
imp 13413 89
imp 13412 13414
imp 13415 89
imp 2820 13416
imp 13278 13417
imp 1005 13418
imp 2814 13419
all 13420
all 13421
spec 13311 5 13312
spec 13422 142 13423
spec 13409 127 13424
spec 13397 17 13425
mp 1577 13426 13325
mp 1578 13427 2906
imp 13129 13386
spec 13330 127 13335
spec 13429 17 13430
mp 1595 13431 2906
mp 13384 13428 13432
imp 13129 2334
spec 13342 127 13347
spec 13434 17 13435
mp 1595 13436 2906
mp 1577 13437 13325
mp 1578 13438 2906
mp 1584 13433 13439
mp 13379 2906 2906
intro 13441
intro 13442
mp 13382 13440 13443
intro 13444
dne 13445
imp 2343 13388
spec 13364 5 13371
spec 13447 1 13448
mp 1634 13449 2906
mp 13378 13446 13450
mp 9830 13376 13451
mp 1635 2906 13452
intro 13453
imp 1611 1496
imp 13455 89
imp 13456 89
all 13457
imp 13458 89
imp 1506 1623
imp 1577 13460
imp 13461 89
imp 13459 13462
imp 13463 89
imp 13464 89
imp 1494 13465
imp 13466 89
imp 13467 89
imp 1596 13468
imp 13469 89
imp 2199 1496
imp 13471 89
imp 13472 89
all 13473
imp 13474 89
imp 13475 6078
imp 13476 89
imp 13477 89
imp 6416 13478
imp 13479 89
imp 13480 89
imp 2184 13481
imp 13482 89
imp 13483 942
imp 6105 940
all 13485
spec 1521 285 2906
spec 13486 5 13487
spec 13484 1 13488
imp 206 942
= 1438 5
imp 13491 89
imp 2199 13492
imp 13493 89
imp 13494 89
all 13495
imp 13496 89
imp 207 2172
imp 2108 13498
imp 13499 89
imp 13497 13500
imp 13501 89
imp 13502 89
imp 13490 13503
imp 13504 89
imp 13505 89
imp 2184 13506
imp 13507 89
subst 13508 142 0 2906 2906
mp 13470 13489 13509
subst 1647 5 0 13510 4938
imp 1493 1409
imp 9706 89
imp 1566 13513
imp 13514 89
imp 13515 89
all 13516
imp 13517 89
imp 1506 1584
imp 1577 13519
imp 13520 89
imp 13518 13521
imp 13522 89
imp 13523 89
imp 13512 13524
imp 13525 89
imp 13526 89
imp 1533 13527
imp 13528 89
imp 6086 1534
spec 13486 127 13487
spec 13530 17 13531
imp 206 1534
= 7400 5
imp 13534 89
imp 5825 13535
imp 13536 89
imp 13537 89
all 13538
imp 13539 89
= 2167 142
imp 13541 89
all 13542
imp 13543 89
imp 13544 89
imp 207 13545
imp 2108 13546
imp 13547 89
imp 13540 13548
imp 13549 89
imp 13550 89
imp 13533 13551
imp 13552 89
imp 13553 89
imp 6069 13554
imp 13555 89
subst 13556 142 0 2906 2906
mp 13529 13532 13557
subst 12615 0 5 13511 13558
mp 1635 2906 13559
intro 13560
mp 1578 13454 13561
intro 13562
dne 13563
mp 1635 2906 13564
intro 13565
imp 2343 2184
imp 4451 4386
all 13568
imp 4492 2774
all 13570
all 13571
spec 1526 285 2906
spec 13572 142 13573
spec 13569 5 13574
spec 13567 1 13575
mp 1634 13576 2906
mp 1532 13577 2906
subst 1647 5 0 13578 4938
imp 13129 6069
spec 13569 127 13574
spec 13580 17 13581
mp 1595 13582 2906
mp 1532 13583 2906
subst 12615 0 5 13579 13584
mp 1635 2906 13585
intro 13586
mp 13229 13566 13587
intro 13588
dne 13589
intro 13590
intro 13591
gen 13592
gen 13593
gen 13594
gen 13595
gen 13596
gen 13597
mp 1643 13228 13598
intro 13599
mp 939 2906 2906
intro 13601
mp 1013 2906 2906
intro 13603
intro 13604
mp 1015 2906 13605
intro 13606
dne 13607
mp 1013 13602 13608
intro 13609
mp 1000 2906 2906
intro 13611
intro 13612
mp 1015 2906 13613
intro 13614
dne 13615
mp 1000 13610 13616
intro 13617
mp 1016 2906 2906
intro 13619
intro 13620
mp 1018 2906 13621
intro 13622
dne 13623
mp 1016 13618 13624
intro 13625
mp 943 2906 2906
intro 13627
intro 13628
mp 1018 2906 13629
intro 13630
dne 13631
mp 943 13626 13632
intro 13633
mp 1019 2906 2906
intro 13635
intro 13636
mp 1021 2906 13637
intro 13638
dne 13639
mp 1019 13634 13640
intro 13641
mp 941 2906 2906
intro 13643
intro 13644
mp 1021 2906 13645
intro 13646
dne 13647
mp 941 13642 13648
intro 13649
mp 1022 13650 2906
intro 13651
intro 13652
gen 13653
gen 13654
gen 13655
gen 13656
mp 1527 13600 13657
intro 13658
mp 1493 2906 5861
intro 13660
mp 1509 2906 2906
intro 13662
intro 13663
mp 1511 2906 13664
intro 13665
dne 13666
mp 1509 13661 13667
intro 13668
mp 1501 2906 2906
intro 13670
intro 13671
mp 1511 2906 13672
intro 13673
dne 13674
mp 1501 13669 13675
intro 13676
mp 1512 2906 2906
intro 13678
intro 13679
mp 1514 2906 13680
intro 13681
dne 13682
mp 1512 13677 13683
intro 13684
mp 1494 2906 2906
intro 13686
intro 13687
mp 1514 2906 13688
intro 13689
dne 13690
mp 1494 13685 13691
intro 13692
mp 1515 2906 2906
intro 13694
intro 13695
mp 1517 2906 13696
intro 13697
dne 13698
mp 1515 13693 13699
intro 13700
mp 1492 2906 2906
intro 13702
intro 13703
mp 1517 2906 13704
intro 13705
dne 13706
mp 1492 13701 13707
intro 13708
mp 1518 13709 2906
intro 13710
gen 13711
gen 13712
gen 13713
mp 1522 13659 13714
intro 13715
spec 604 5 2906
imp 1437 1439
imp 1595 13718
imp 5825 2161
imp 13720 89
imp 13721 89
all 13722
imp 13723 89
imp 13724 2175
imp 13725 89
imp 13726 89
imp 6827 13727
imp 13728 89
imp 13729 89
imp 6069 13730
imp 13731 89
imp 1566 1612
imp 13732 13733
all 13734
imp 6205 7708
imp 13736 89
imp 13737 89
all 13738
imp 13739 89
imp 13740 7721
imp 13741 89
imp 13742 89
imp 5714 13743
imp 13744 89
imp 13745 89
imp 6194 13746
imp 13747 89
imp 2361 2326
imp 13748 13749
all 13750
all 13751
imp 4615 1440
imp 13753 89
imp 13754 89
all 13755
imp 13756 89
= 2815 17
imp 13758 89
all 13759
imp 13760 89
imp 13761 89
imp 1446 13762
imp 2814 13763
imp 13764 89
imp 13757 13765
imp 13766 89
imp 13767 89
imp 1410 13768
imp 13769 89
imp 13770 89
imp 4601 13771
imp 13772 89
imp 4400 994
imp 13773 13774
all 13775
all 13776
all 13777
spec 1468 142 2906
spec 13778 127 13779
spec 13752 17 13780
spec 13735 5 13781
spec 13719 1 13782
mp 1462 13783 2906
mp 993 13784 2906
mp 994 13717 13785
intro 13786
intro 13787
gen 13788
intro 13789
gen 13790
gen 13791
gen 13792
gen 13793
mp 1487 13716 13794
intro 13795
mp 1004 2906 2906
mp 1005 13797 2906
intro 13798
mp 1013 13799 13608
intro 13800
mp 1000 13801 13616
intro 13802
mp 1016 13803 13624
intro 13804
mp 943 13805 13632
intro 13806
mp 1019 13807 13640
intro 13808
mp 941 13809 13648
intro 13810
mp 1022 13811 2906
intro 13812
intro 13813
intro 13814
gen 13815
gen 13816
gen 13817
gen 13818
mp 1480 13796 13819
intro 13820
intro 13785
gen 13822
intro 13823
gen 13824
gen 13825
gen 13826
gen 13827
mp 1475 13821 13828
intro 13829
= 8779 142
imp 1413 1275
imp 13832 89
imp 13833 89
imp 265 13834
imp 13835 89
imp 13836 89
all 13837
imp 13838 89
imp 13839 89
all 13840
imp 13841 89
imp 1566 119
imp 5355 13843
imp 3017 4987
imp 13845 89
imp 13846 89
imp 265 13847
imp 13848 89
imp 13849 89
all 13850
imp 13851 89
imp 13852 89
all 13853
imp 13854 89
imp 5825 119
imp 13855 13856
all 13857
imp 4400 119
imp 5029 13859
all 13860
all 13861
spec 1190 285 2906
spec 13862 127 13863
spec 13858 1 13864
spec 13844 5 13865
mp 1437 13866 2906
mp 13842 13867 2906
subst 1567 1 5 13868 2906
intro 13869
mp 1439 2906 2906
intro 13871
intro 13872
mp 1441 2906 13873
intro 13874
dne 13875
mp 1439 13870 13876
intro 13877
mp 1437 2906 2906
intro 13879
intro 13880
mp 1441 2906 13881
intro 13882
dne 13883
mp 1437 13878 13884
intro 13885
mp 1442 13886 2906
mp 13831 2906 13887
intro 13888
gen 13889
mp 1444 2906 13890
intro 13891
dne 13892
intro 13893
mp 1453 2906 2906
intro 13895
intro 13896
mp 1455 2906 13897
intro 13898
dne 13899
mp 1453 13894 13900
intro 13901
mp 1445 2906 2906
intro 13903
intro 13904
mp 1455 2906 13905
intro 13906
dne 13907
mp 1445 13902 13908
intro 13909
mp 1456 2906 2906
intro 13911
intro 13912
mp 1458 2906 13913
intro 13914
dne 13915
mp 1456 13910 13916
intro 13917
mp 1410 2906 2906
intro 13919
intro 13920
mp 1458 2906 13921
intro 13922
dne 13923
mp 1410 13918 13924
intro 13925
mp 1459 2906 2906
intro 13927
intro 13928
mp 1461 2906 13929
intro 13930
dne 13931
mp 1459 13926 13932
intro 13933
mp 1408 2906 2906
intro 13935
intro 13936
mp 1461 2906 13937
intro 13938
dne 13939
mp 1408 13934 13940
intro 13941
mp 1462 13942 2906
intro 13943
intro 13944
gen 13945
gen 13946
gen 13947
gen 13948
gen 13949
mp 1469 13830 13950
intro 13951
imp 1339 89
all 13953
spec 5248 5 5249
imp 4576 3660
imp 13956 89
imp 13957 89
imp 265 13958
imp 13959 89
imp 13960 89
all 13961
imp 13962 89
imp 13963 89
all 13964
imp 13965 89
imp 13966 89
all 13967
imp 787 2145
all 13969
all 13970
imp 13971 881
imp 13972 89
imp 13973 89
imp 265 13974
imp 13975 89
imp 13976 89
all 13977
imp 13978 89
imp 13979 89
all 13980
imp 13981 89
imp 13982 89
all 13983
imp 13984 89
spec 1034 285 2906
spec 13985 142 13986
= 11812 285
imp 13988 89
all 13989
imp 13990 89
= 11812 2023
imp 13992 89
all 13993
imp 13994 89
* 5473 1
= 13996 163
imp 13997 89
all 13998
imp 13999 89
imp 14000 4410
imp 1005 14001
* 161 1
= 14003 1801
imp 14004 89
all 14005
imp 14006 89
imp 14007 1039
imp 1446 14008
all 14009
spec 1303 5 2906
spec 14010 621 14011
spec 14002 17 14012
subst 2624 8779 142 2906 9709
subst 10850 8779 0 9707 14014
mp 1534 2906 14015
intro 14016
mp 2302 14013 14017
= 13996 5
imp 14019 89
all 14020
imp 14021 89
subst 14022 142 8779 14014 2906
mp 13995 14018 14023
mp 6838 2906 14024
intro 14025
= 11812 5
imp 14027 89
all 14028
imp 14029 89
= 13996 17
imp 14031 89
all 14032
imp 14033 89
imp 1039 14022
imp 14034 14035
* 5513 1
= 14037 17
imp 14038 89
all 14039
imp 14040 89
= 14037 5
imp 14042 89
all 14043
imp 14044 89
imp 1039 14045
imp 14041 14046
all 14047
spec 1047 1049 2906
spec 14048 1 14049
spec 14036 142 14050
imp 6239 1552
all 14052
all 14053
s 5513
+ 14055 1
= 14056 6245
imp 14057 89
all 14058
imp 14059 89
+ 6250 5513
= 17 14061
imp 14062 89
all 14063
imp 14064 89
imp 14065 89
imp 14060 14066
imp 14067 89
imp 14068 89
imp 14054 14069
imp 14070 89
imp 14071 89
imp 265 14072
imp 14073 89
imp 14074 89
all 14075
imp 14076 89
imp 14077 89
all 14078
imp 14079 89
= 323 621
imp 14081 89
all 14082
imp 14083 89
= 2635 628
imp 14085 89
all 14086
imp 14087 89
imp 5902 2145
all 14089
all 14090
s 5557
+ 14092 1
= 14093 5908
imp 14094 89
all 14095
imp 14096 89
+ 5913 5557
= 17 14098
imp 14099 89
all 14100
imp 14101 89
imp 14102 89
imp 14097 14103
imp 14104 89
imp 14105 89
imp 14091 14106
imp 14107 89
imp 14108 89
imp 265 14109
imp 14110 89
imp 14111 89
all 14112
imp 14113 89
imp 14114 89
all 14115
imp 14116 89
imp 4661 3749
imp 14118 89
imp 14119 89
imp 265 14120
imp 14121 89
imp 14122 89
all 14123
imp 14124 89
imp 14125 89
all 14126
imp 14127 89
imp 14128 14022
imp 14117 14129
imp 14088 14130
= 3018 794
imp 14132 89
all 14133
imp 14134 89
imp 5937 3067
all 14136
all 14137
= 323 5943
imp 14139 89
all 14140
imp 14141 89
+ 5948 142
= 17 14143
imp 14144 89
all 14145
imp 14146 89
imp 14147 89
imp 14142 14148
imp 14149 89
imp 14150 89
imp 14138 14151
imp 14152 89
imp 14153 89
imp 265 14154
imp 14155 89
imp 14156 89
all 14157
imp 14158 89
imp 14159 89
all 14160
imp 14161 89
imp 3124 3067
all 14163
all 14164
imp 14165 4229
imp 14166 89
imp 14167 89
imp 265 14168
imp 14169 89
imp 14170 89
all 14171
imp 14172 89
imp 14173 89
all 14174
imp 14175 89
imp 14176 1039
imp 14162 14177
imp 14135 14178
all 14179
= 3071 127
imp 14181 89
all 14182
imp 14183 89
imp 5975 2791
all 14185
all 14186
= 323 5981
imp 14188 89
all 14189
imp 14190 89
+ 5986 142
= 17 14192
imp 14193 89
all 14194
imp 14195 89
imp 14196 89
imp 14191 14197
imp 14198 89
imp 14199 89
imp 14187 14200
imp 14201 89
imp 14202 89
imp 265 14203
imp 14204 89
imp 14205 89
all 14206
imp 14207 89
imp 14208 89
all 14209
imp 14210 89
imp 2805 1039
imp 14211 14212
imp 14184 14213
all 14214
all 14215
imp 3455 1275
imp 14217 89
imp 14218 89
imp 265 14219
imp 14220 89
imp 14221 89
all 14222
imp 14223 89
imp 14224 89
all 14225
imp 14226 89
imp 2873 1039
imp 14227 14228
imp 147 14229
all 14230
all 14231
all 14232
spec 1293 621 2906
spec 14233 412 14234
spec 14216 285 14235
spec 14180 1049 14236
spec 14131 1 14237
= 1528 142
imp 14239 89
all 14240
imp 14241 89
imp 14242 89
spec 13322 127 13323
mp 14243 14244 2906
mp 14084 14238 14245
imp 1256 1552
all 14247
all 14248
imp 14249 1275
imp 14250 89
imp 14251 89
imp 265 14252
imp 14253 89
imp 14254 89
all 14255
imp 14256 89
imp 14257 89
all 14258
imp 14259 89
* 127 1309
s 14261
+ 14262 1
= 14263 5908
imp 14264 89
all 14265
imp 14266 89
+ 5913 14261
= 17 14268
imp 14269 89
all 14270
imp 14271 89
imp 14272 89
imp 14267 14273
imp 14274 89
imp 14275 89
imp 14091 14276
imp 14277 89
imp 14278 89
imp 265 14279
imp 14280 89
imp 14281 89
all 14282
imp 14283 89
imp 14284 89
all 14285
imp 14286 89
imp 2159 14287
imp 897 3067
all 14289
all 14290
* 127 1536
s 14292
+ 14293 1
= 14294 906
imp 14295 89
all 14296
imp 14297 89
+ 911 14292
= 17 14299
imp 14300 89
all 14301
imp 14302 89
imp 14303 89
imp 14298 14304
imp 14305 89
imp 14306 89
imp 14291 14307
imp 14308 89
imp 14309 89
imp 265 14310
imp 14311 89
imp 14312 89
all 14313
imp 14314 89
imp 14315 89
all 14316
imp 14317 89
imp 5840 14318
all 14319
spec 934 621 2906
spec 14320 127 14321
spec 14288 5 14322
mp 14260 14323 2906
mp 14080 14246 14324
mp 13966 14325 2906
mp 14030 14051 14326
imp 14128 2003
spec 14328 1 2906
mp 13966 14329 2906
mp 481 14327 14330
mp 13991 14026 14331
intro 14332
imp 2159 1567
spec 14334 5 2906
mp 14260 14335 2906
mp 13831 14333 14336
mp 89 2906 14337
intro 14338
gen 14339
mp 13968 13987 14340
intro 14341
dne 14342
mp 89 2906 14343
intro 14344
gen 14345
mp 13954 13955 14346
intro 14347
dne 14348
intro 14349
dne 14350
intro 14351
mp 1389 2906 14352
imp 14249 1426
imp 14354 89
imp 14355 89
imp 265 14356
imp 14357 89
imp 14358 89
all 14359
imp 14360 89
imp 14361 89
all 14362
imp 14363 89
imp 14364 89
all 14365
spec 13985 17 13986
imp 1039 1010
imp 12457 14368
all 14369
spec 1047 5 2906
spec 14370 1 14371
spec 1045 142 14372
= 2122 285
imp 14374 89
all 14375
imp 14376 89
imp 2159 1043
imp 4685 14378
imp 14377 14379
= 4381 621
imp 14381 89
all 14382
imp 14383 89
imp 14165 3144
imp 14385 89
imp 14386 89
imp 265 14387
imp 14388 89
imp 14389 89
all 14390
imp 14391 89
imp 14392 89
all 14393
imp 14394 89
imp 8644 3660
imp 14396 89
imp 14397 89
imp 265 14398
imp 14399 89
imp 14400 89
all 14401
imp 14402 89
imp 14403 89
all 14404
imp 14405 89
imp 14406 1039
imp 14395 14407
imp 14384 14408
all 14409
= 2769 127
imp 14411 89
all 14412
imp 14413 89
imp 3540 2791
all 14415
all 14416
imp 14417 3560
imp 14418 89
imp 14419 89
imp 265 14420
imp 14421 89
imp 14422 89
all 14423
imp 14424 89
imp 14425 89
all 14426
imp 14427 89
imp 14428 14212
imp 14414 14429
all 14430
all 14431
spec 14233 285 14234
spec 14432 127 14433
spec 14410 5 14434
spec 14380 1 14435
mp 14242 14436 2906
mp 4998 14437 2906
mp 14364 14438 2906
mp 1039 14373 14439
spec 479 17 2906
spec 14334 1 2906
mp 14364 14442 2906
mp 1439 14441 14443
intro 14444
mp 481 14440 14445
mp 11278 2906 14446
intro 14447
gen 14448
mp 14366 14367 14449
intro 14450
dne 14451
intro 14452
gen 14453
intro 14454
mp 1390 14353 14455
intro 14456
intro 14457
intro 14458
intro 14459
intro 14460
gen 14461
gen 14462
gen 14463
gen 14464
gen 14465
mp 1402 13952 14466
intro 14467
spec 372 1 2906
= 142 208
imp 14470 89
all 14471
spec 213 127 2906
mp 1446 14473 2906
= 163 17
* 163 208
= 14476 235
* 161 208
* 127 208
= 14478 14479
= 161 127
imp 14480 14481
* 1214 208
= 14483 236
= 1214 5
imp 14484 14485
all 14486
spec 244 163 2906
spec 14487 17 14488
spec 14482 1 14489
= 14003 370
* 161 285
= 14492 1
* 2224 17
= 14494 1
= 1342 7423
spec 66 142 2906
spec 14496 17 14497
subst 14495 161 2018 14498 2906
= 1 14494
* 5260 17
= 14501 1
* 142 2013
= 14503 1
* 2547 142
spec 8855 142 8856
= 14492 7423
spec 8815 5 8816
refl 9760
law 14509
subst 14507 163 2547 14508 14510
= 1 14492
* 142 70
= 14003 14513
spec 8842 5 8843
spec 14514 142 14515
subst 14512 9760 9751 14516 14510
subst 14504 9760 14505 14511 14517
subst 14504 14505 8775 14506 14518
* 142 4999
= 14520 1006
spec 14496 5 14497
refl 9774
law 14523
subst 14521 1801 8822 14522 14524
* 5260 1
* 142 1342
= 14526 14527
spec 8842 142 8843
spec 14528 5 14529
subst 14502 9774 9751 14525 14530
subst 14502 9751 8775 14519 14531
= 14494 1438
spec 14496 127 14497
refl 9734
law 14535
subst 14533 1895 8774 14534 14536
subst 14495 9748 8775 14532 14537
subst 14500 9734 8775 14538 14536
subst 14493 14505 8775 14506 14511
subst 14493 8775 9734 14539 14540
subst 14493 9734 2018 14499 14541
subst 14491 142 208 2906 14542
mp 14477 14490 14543
mp 14475 2906 14544
intro 14545
gen 14546
mp 14472 14474 14547
intro 14548
dne 14549
mp 1036 14469 14550
intro 14551
mp 374 2906 14552
intro 14553
gen 14554
mp 1298 2906 14555
intro 14556
dne 14557
intro 14558
intro 14559
gen 14560
gen 14561
gen 14562
mp 1304 14468 14563
intro 14564
spec 13985 1 13986
= 2635 1357
imp 14567 89
all 14568
imp 14569 89
+ 1362 285
= 17 14571
imp 14572 89
all 14573
imp 14574 89
imp 14575 89
imp 14570 14576
imp 14577 89
imp 14578 89
imp 1555 14579
imp 14580 89
imp 14581 89
imp 265 14582
imp 14583 89
imp 14584 89
all 14585
imp 14586 89
imp 14587 89
all 14588
imp 14589 89
= 8610 1357
imp 14591 89
all 14592
imp 14593 89
+ 1362 8608
= 17 14595
imp 14596 89
all 14597
imp 14598 89
imp 14599 89
imp 14594 14600
imp 14601 89
imp 14602 89
imp 1555 14603
imp 14604 89
imp 14605 89
imp 265 14606
imp 14607 89
imp 14608 89
all 14609
imp 14610 89
imp 14611 89
all 14612
imp 14613 89
* 628 142
s 14615
+ 14616 1
= 14617 3021
imp 14618 89
all 14619
imp 14620 89
+ 3026 14615
= 17 14622
imp 14623 89
all 14624
imp 14625 89
imp 14626 89
imp 14621 14627
imp 14628 89
imp 14629 89
imp 3017 14630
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
imp 5825 4431
imp 14641 14642
imp 4302 119
imp 5423 14644
all 14645
imp 2805 119
imp 6021 14647
all 14648
all 14649
spec 1190 621 2906
spec 14650 142 14651
spec 14646 370 14652
spec 14643 17 14653
imp 620 2145
all 14655
all 14656
s 10885
= 14617 14658
imp 14659 89
all 14660
imp 14661 89
* 1 14658
+ 14663 14615
= 17 14664
imp 14665 89
all 14666
imp 14667 89
imp 14668 89
imp 14662 14669
imp 14670 89
imp 14671 89
imp 14657 14672
imp 14673 89
imp 14674 89
imp 265 14675
imp 14676 89
imp 14677 89
all 14678
imp 14679 89
imp 14680 89
all 14681
imp 14682 89
+ 1536 628
= 184 14684
imp 14685 89
all 14686
imp 14687 89
imp 14688 2145
all 14689
all 14690
s 11615
+ 14692 1
+ 827 285
s 14694
* 14695 5
s 14696
= 14693 14697
imp 14698 89
all 14699
imp 14700 89
* 1 14697
+ 14702 11615
= 17 14703
imp 14704 89
all 14705
imp 14706 89
imp 14707 89
imp 14701 14708
imp 14709 89
imp 14710 89
imp 14691 14711
imp 14712 89
imp 14713 89
imp 265 14714
imp 14715 89
imp 14716 89
all 14717
imp 14718 89
imp 14719 89
all 14720
imp 14721 89
imp 2361 14722
imp 8604 3067
all 14724
all 14725
s 10660
+ 14727 1
= 14728 8614
imp 14729 89
all 14730
imp 14731 89
+ 8619 10660
= 17 14733
imp 14734 89
all 14735
imp 14736 89
imp 14737 89
imp 14732 14738
imp 14739 89
imp 14740 89
imp 14726 14741
imp 14742 89
imp 14743 89
imp 265 14744
imp 14745 89
imp 14746 89
all 14747
imp 14748 89
imp 14749 89
all 14750
imp 14751 89
imp 5840 14752
all 14753
imp 4576 3035
imp 14755 89
imp 14756 89
imp 265 14757
imp 14758 89
imp 14759 89
all 14760
imp 14761 89
imp 14762 89
all 14763
imp 14764 89
imp 8674 2791
all 14766
all 14767
imp 14768 8695
imp 14769 89
imp 14770 89
imp 265 14771
imp 14772 89
imp 14773 89
all 14774
imp 14775 89
imp 14776 89
all 14777
imp 14778 89
imp 4317 14779
all 14780
all 14781
imp 14128 14782
imp 1210 2859
all 14784
all 14785
imp 14786 1234
imp 14787 89
imp 14788 89
imp 265 14789
imp 14790 89
imp 14791 89
all 14792
imp 14793 89
imp 14794 89
all 14795
imp 14796 89
imp 4255 14797
all 14798
all 14799
imp 5840 14800
all 14801
spec 1251 621 2906
spec 14802 285 14803
spec 14783 127 14804
mp 14765 14805 2906
spec 14754 5 14806
spec 14723 1 14807
mp 5245 14808 2906
subst 14683 584 142 2906 14809
mp 14614 14654 14810
mp 14590 14811 2906
= 370 370
= 1006 1801
imp 14814 89
spec 14815 1 2906
mp 14813 14816 4509
intro 14817
subst 1346 370 17 14812 14818
mp 1827 2906 14819
intro 14820
gen 14821
mp 5247 14566 14822
intro 14823
dne 14824
mp 374 2906 14825
intro 14826
gen 14827
mp 146 2906 14828
intro 14829
dne 14830
intro 14831
intro 14832
intro 14833
gen 14834
gen 14835
gen 14836
gen 14837
gen 14838
mp 1294 14565 14839
intro 14840
+ 794 893
= 184 14842
imp 14843 89
all 14844
imp 14845 89
imp 14846 963
all 14847
all 14848
+ 621 322
s 14850
* 14851 5
s 14852
= 1216 14853
imp 14854 89
all 14855
imp 14856 89
* 1 14853
+ 14858 1214
= 17 14859
imp 14860 89
all 14861
imp 14862 89
imp 14863 89
imp 14857 14864
imp 14865 89
imp 14866 89
imp 14849 14867
imp 14868 89
imp 14869 89
imp 265 14870
imp 14871 89
imp 14872 89
all 14873
imp 14874 89
imp 14875 89
all 14876
imp 14877 89
imp 7422 14878
all 14879
imp 1247 14880
all 14881
imp 5103 1080
imp 14883 89
imp 14884 89
imp 265 14885
imp 14886 89
imp 14887 89
all 14888
imp 14889 89
imp 14890 89
all 14891
imp 14892 89
+ 628 0
= 184 14894
imp 14895 89
all 14896
imp 14897 89
imp 14898 1135
all 14899
all 14900
* 5312 5
s 14902
= 8544 14903
imp 14904 89
all 14905
imp 14906 89
* 1 14903
+ 14908 1895
= 17 14909
imp 14910 89
all 14911
imp 14912 89
imp 14913 89
imp 14907 14914
imp 14915 89
imp 14916 89
imp 14901 14917
imp 14918 89
imp 14919 89
imp 265 14920
imp 14921 89
imp 14922 89
all 14923
imp 14924 89
imp 14925 89
all 14926
imp 14927 89
imp 14893 14928
all 14929
ind 1247
+ 794 0
= 184 14932
imp 14933 89
all 14934
imp 14935 89
imp 14936 963
all 14937
all 14938
s 3007
* 14940 5
s 14941
= 769 14942
imp 14943 89
all 14944
imp 14945 89
* 1 14942
+ 14947 127
= 17 14948
imp 14949 89
all 14950
imp 14951 89
imp 14952 89
imp 14946 14953
imp 14954 89
imp 14955 89
imp 14939 14956
imp 14957 89
imp 14958 89
imp 265 14959
imp 14960 89
imp 14961 89
all 14962
imp 14963 89
imp 14964 89
all 14965
imp 14966 89
= 1 69
spec 5218 1 5219
mp 14893 14969 2906
subst 2719 1 51 14970 7160
spec 53 5 2906
subst 9868 51 1 14971 14972
refl 59
law 14974
subst 14968 59 5 14973 14975
imp 620 963
all 14977
all 14978
= 2635 14658
imp 14980 89
all 14981
imp 14982 89
+ 14663 285
= 17 14984
imp 14985 89
all 14986
imp 14987 89
imp 14988 89
imp 14983 14989
imp 14990 89
imp 14991 89
imp 14979 14992
imp 14993 89
imp 14994 89
imp 265 14995
imp 14996 89
imp 14997 89
all 14998
imp 14999 89
imp 15000 89
all 15001
imp 15002 89
= 1 6158
refl 6156
law 15005
subst 15004 6156 17 6162 15006
subst 15003 17 6156 15007 2906
subst 14967 5 59 14976 15008
intro 15009
gen 15010
mp 14930 14931 15011
imp 2515 1325
all 15013
all 15014
imp 15015 2535
imp 15016 89
imp 15017 89
imp 265 15018
imp 15019 89
imp 15020 89
all 15021
imp 15022 89
imp 15023 89
all 15024
imp 15025 89
= 5 5299
imp 15027 89
imp 14364 15028
imp 15029 89
imp 15030 89
all 15031
imp 15032 89
imp 15026 15033
imp 897 1552
all 15035
all 15036
imp 15037 1108
imp 15038 89
imp 15039 89
imp 265 15040
imp 15041 89
imp 15042 89
all 15043
imp 15044 89
imp 15045 89
all 15046
imp 15047 89
= 5 11645
imp 15049 89
imp 2361 15050
imp 15051 89
imp 15052 89
all 15053
imp 15054 89
imp 15048 15055
all 15056
spec 1160 142 2906
spec 15057 5 15058
spec 15034 1 15059
mp 7422 15060 2906
+ 827 1355
= 184 15062
imp 15063 89
all 15064
imp 15065 89
imp 15066 1325
all 15067
all 15068
s 5688
+ 15070 1
+ 628 667
s 15072
* 15073 5
s 15074
= 15071 15075
imp 15076 89
all 15077
imp 15078 89
* 1 15075
+ 15080 5688
= 17 15081
imp 15082 89
all 15083
imp 15084 89
imp 15085 89
imp 15079 15086
imp 15087 89
imp 15088 89
imp 15069 15089
imp 15090 89
imp 15091 89
imp 265 15092
imp 15093 89
imp 15094 89
all 15095
imp 15096 89
imp 15097 89
all 15098
imp 15099 89
+ 1309 3019
= 184 15101
imp 15102 89
all 15103
imp 15104 89
imp 15105 1552
all 15106
all 15107
s 14842
* 15109 5
s 15110
= 769 15111
imp 15112 89
all 15113
imp 15114 89
* 1 15111
+ 15116 127
= 17 15117
imp 15118 89
all 15119
imp 15120 89
imp 15121 89
imp 15115 15122
imp 15123 89
imp 15124 89
imp 15108 15125
imp 15126 89
imp 15127 89
imp 265 15128
imp 15129 89
imp 15130 89
all 15131
imp 15132 89
imp 15133 89
all 15134
imp 15135 89
* 370 285
* 1801 621
= 15138 1
* 127 7423
* 142 1049
= 15141 1006
subst 1647 5 7423 2906 4938
refl 15140
law 15144
subst 15142 7423 5 15143 15145
* 1 901
= 1 15141
= 15141 1
* 1150 285
spec 8825 285 8826
= 15138 5299
refl 15137
law 15153
subst 15152 370 1150 8831 15154
= 1 15138
spec 8838 285 8844
subst 15156 15137 15140 15157 15154
subst 15149 15137 15150 15155 15158
subst 15149 15150 15147 15151 15159
subst 15148 15140 15147 15160 15145
subst 15139 15150 15147 15151 15155
subst 15139 15147 15140 15161 15162
subst 15139 15140 163 15146 15163
imp 620 1552
all 15165
all 15166
* 14615 827
s 15168
+ 15169 1
= 15170 14658
imp 15171 89
all 15172
imp 15173 89
+ 14663 15168
= 17 15175
imp 15176 89
all 15177
imp 15178 89
imp 15179 89
imp 15174 15180
imp 15181 89
imp 15182 89
imp 15167 15183
imp 15184 89
imp 15185 89
imp 265 15186
imp 15187 89
imp 15188 89
all 15189
imp 15190 89
imp 15191 89
all 15192
imp 15193 89
s 148
+ 142 183
+ 285 127
s 15197
= 15198 1
+ 51 12297
+ 285 412
= 1 15201
= 15201 1
+ 142 6141
+ 51 127
+ 285 15205
= 15206 1
+ 51 148
+ 51 15197
= 15209 328
spec 5303 17 5304
refl 15208
law 15212
subst 15210 148 12297 15211 15213
+ 285 328
+ 51 1403
= 15215 15216
spec 11996 51 11997
spec 15217 17 15218
subst 15207 15208 15200 15214 15219
= 15201 1403
refl 15196
law 15222
subst 15221 183 6141 6172 15223
subst 15203 15204 15200 15220 15224
subst 15202 15196 15200 15225 15223
+ 12297 51
+ 127 285
+ 15228 51
= 15229 1
+ 17 5265
+ 127 328
+ 51 128
= 15232 15233
+ 142 8
+ 5 143
= 15235 15236
all 15237
spec 34 17 2906
spec 15238 51 15239
spec 15234 142 15240
+ 17 5302
+ 127 5306
= 15243 128
refl 15242
law 15245
subst 15244 5302 5265 5305 15246
+ 15228 1
+ 127 1403
= 15248 15249
= 12512 15235
all 15251
spec 23 17 2906
spec 15252 142 15253
spec 15250 51 15254
subst 15230 15242 15231 15247 15255
subst 15230 15231 15200 15241 15256
s 12297
= 1 15229
+ 12297 0
s 15260
+ 15228 0
s 15262
= 15263 208
add0 12297
law 15265
refl 15261
law 15267
subst 15264 15260 12297 15266 15268
addS 12297 0
law 15270
subst 15230 15261 15258 15269 15271
refl 15227
law 15273
subst 15259 15227 15258 15272 15274
= 15198 208
refl 15195
law 15277
subst 15276 148 12297 15211 15278
subst 15199 15258 15227 15275 15279
subst 15199 15227 15200 15257 15280
subst 15199 15200 15196 15226 15281
+ 827 628
= 184 15283
imp 15284 89
all 15285
imp 15286 89
imp 15287 1325
all 15288
all 15289
+ 628 285
s 15291
* 15292 5
s 15293
= 8610 15294
imp 15295 89
all 15296
imp 15297 89
* 1 15294
+ 15299 8608
= 17 15300
imp 15301 89
all 15302
imp 15303 89
imp 15304 89
imp 15298 15305
imp 15306 89
imp 15307 89
imp 15290 15308
imp 15309 89
imp 15310 89
imp 265 15311
imp 15312 89
imp 15313 89
all 15314
imp 15315 89
imp 15316 89
all 15317
imp 15318 89
+ 1309 794
= 184 15320
imp 15321 89
all 15322
imp 15323 89
imp 15324 1552
all 15325
all 15326
s 1206
* 15328 5
s 15329
= 769 15330
imp 15331 89
all 15332
imp 15333 89
* 1 15330
+ 15335 127
= 17 15336
imp 15337 89
all 15338
imp 15339 89
imp 15340 89
imp 15334 15341
imp 15342 89
imp 15343 89
imp 15327 15344
imp 15345 89
imp 15346 89
imp 265 15347
imp 15348 89
imp 15349 89
all 15350
imp 15351 89
imp 15352 89
all 15353
imp 15354 89
s 15320
= 184 15356
imp 15357 89
all 15358
imp 15359 89
imp 15360 1552
all 15361
all 15362
s 12114
+ 15364 1
s 15328
* 15366 5
s 15367
= 15365 15368
imp 15369 89
all 15370
imp 15371 89
* 1 15368
+ 15373 12114
= 17 15374
imp 15375 89
all 15376
imp 15377 89
imp 15378 89
imp 15372 15379
imp 15380 89
imp 15381 89
imp 15363 15382
imp 15383 89
imp 15384 89
imp 265 15385
imp 15386 89
imp 15387 89
all 15388
imp 15389 89
imp 15390 89
all 15391
imp 15392 89
imp 15355 15393
imp 897 2145
all 15395
all 15396
= 14263 906
imp 15398 89
all 15399
imp 15400 89
+ 911 14261
= 17 15402
imp 15403 89
all 15404
imp 15405 89
imp 15406 89
imp 15401 15407
imp 15408 89
imp 15409 89
imp 15397 15410
imp 15411 89
imp 15412 89
imp 265 15413
imp 15414 89
imp 15415 89
all 15416
imp 15417 89
imp 15418 89
all 15419
imp 15420 89
imp 13982 15421
all 15422
spec 934 285 2906
spec 15423 148 15424
spec 15394 370 15425
= 14693 15330
imp 15427 89
all 15428
imp 15429 89
+ 15335 11615
= 17 15431
imp 15432 89
all 15433
imp 15434 89
imp 15435 89
imp 15430 15436
imp 15437 89
imp 15438 89
imp 15327 15439
imp 15440 89
imp 15441 89
imp 265 15442
imp 15443 89
imp 15444 89
all 15445
imp 15446 89
imp 15447 89
all 15448
imp 15449 89
imp 14364 15450
spec 15451 1 2906
mp 1339 15452 2906
mp 15319 15426 15453
subst 15194 15195 15196 15282 15454
subst 15136 15137 163 15164 15455
intro 15456
mp 7424 2906 2906
intro 15458
intro 15459
mp 7426 2906 15460
intro 15461
dne 15462
mp 7424 15457 15463
intro 15464
mp 1339 2906 2906
intro 15466
intro 15467
mp 7426 2906 15468
intro 15469
dne 15470
mp 1339 15465 15471
intro 15472
mp 7427 15473 2906
mp 15100 2906 15474
intro 15475
gen 15476
mp 7429 15061 15477
intro 15478
dne 15479
intro 15480
gen 15481
intro 15482
gen 15483
mp 14882 15012 15484
intro 15485
gen 15486
gen 15487
gen 15488
mp 1252 14841 15489
intro 15490
imp 2518 5082
imp 15492 89
imp 15493 89
imp 265 15494
imp 15495 89
imp 15496 89
all 15497
imp 15498 89
imp 15499 89
all 15500
imp 15501 89
imp 2546 119
imp 15502 15503
all 15504
all 15505
imp 1189 15506
all 15507
imp 7378 5116
imp 15509 89
imp 15510 89
imp 265 15511
imp 15512 89
imp 15513 89
all 15514
imp 15515 89
imp 15516 89
all 15517
imp 15518 89
imp 7389 119
imp 15519 15520
all 15521
all 15522
ind 1189
imp 14893 1092
spec 1094 17 2906
spec 15525 1 15526
mp 7389 15527 2906
subst 2719 1 51 15528 7160
spec 15525 5 15526
mp 15519 15530 2906
subst 1910 51 1 15529 15531
intro 15532
intro 15533
gen 15534
gen 15535
mp 15523 15524 15536
= 17 7400
imp 15538 89
imp 6427 15539
imp 15540 89
imp 15541 89
all 15542
imp 1382 7425
imp 15544 89
imp 15545 89
all 15546
imp 15547 89
imp 6542 15548
imp 6663 1108
imp 15550 89
imp 15551 89
imp 265 15552
imp 15553 89
imp 15554 89
all 15555
imp 15556 89
imp 15557 89
all 15558
imp 15559 89
imp 1611 15028
imp 15561 89
imp 15562 89
all 15563
imp 15564 89
imp 15560 15565
all 15566
spec 1160 127 2906
spec 15567 17 15568
spec 15549 5 15569
mp 15502 15570 2906
= 17 7423
imp 15572 89
imp 1382 15573
imp 15574 89
imp 15575 89
all 15576
imp 13966 15028
imp 15578 89
imp 15579 89
all 15580
imp 15581 89
imp 6595 15582
spec 15057 127 15058
spec 15583 5 15584
mp 6531 15585 2906
= 127 17
= 11626 1
mp 15572 2906 2906
intro 15589
intro 15590
mp 15574 2906 15591
intro 15592
dne 15593
subst 1684 17 7423 15594 7185
= 11626 5299
imp 1354 5344
imp 15597 89
imp 15598 89
imp 265 15599
imp 15600 89
imp 15601 89
all 15602
imp 15603 89
imp 15604 89
all 15605
imp 15606 89
imp 4576 5368
imp 15608 89
imp 15609 89
imp 265 15610
imp 15611 89
imp 15612 89
all 15613
imp 15614 89
imp 15615 89
all 15616
imp 15617 89
imp 13966 1910
imp 15618 15619
imp 4661 5412
imp 15621 89
imp 15622 89
imp 265 15623
imp 15624 89
imp 15625 89
all 15626
imp 15627 89
imp 15628 89
all 15629
imp 15630 89
imp 14128 119
imp 15631 15632
all 15633
spec 15634 5 2906
spec 15620 1 15635
= 127 286
imp 15637 89
imp 15607 15638
mp 15607 2906 2906
intro 15640
intro 15641
mp 15639 2906 15642
intro 15643
dne 15644
mp 15607 15636 15645
mp 1382 2906 2906
intro 15647
intro 15648
mp 15574 2906 15649
intro 15650
dne 15651
mp 1382 15646 15652
refl 286
law 15654
subst 15596 5 1 15653 15655
subst 15588 7423 17 15595 15656
mp 15637 2906 2906
intro 15658
intro 15659
mp 15639 2906 15660
intro 15661
dne 15662
subst 12615 286 17 15657 15663
mp 15587 2906 15664
intro 15665
gen 15666
mp 15577 15586 15667
intro 15668
dne 15669
mp 37 2906 15670
intro 15671
gen 15672
mp 15543 15571 15673
intro 15674
dne 15675
intro 15676
intro 15677
gen 15678
gen 15679
intro 15680
gen 15681
mp 15508 15537 15682
gen 15683
mp 1191 15491 15684
intro 15685
imp 15543 89
= 127 7423
imp 15688 89
imp 1382 15689
imp 15690 89
imp 15691 89
all 15692
imp 15693 89
* 667 17
s 15695
= 7 15696
imp 15697 89
all 15698
imp 15699 89
* 1 15696
+ 15701 5
= 127 15702
imp 15703 89
all 15704
imp 15705 89
imp 15706 89
imp 15700 15707
imp 15708 89
imp 15709 89
all 15710
= 285 277
imp 15712 89
all 15713
imp 15714 89
imp 15715 89
imp 275 15716
imp 15717 89
imp 15718 89
all 15719
imp 15720 89
all 15721
spec 449 5 2906
spec 15722 1 15723
spec 447 127 15724
= 142 5299
imp 15726 89
imp 13966 15727
imp 15728 89
imp 15729 89
all 15730
imp 15731 89
spec 15730 1 2906
= 142 258
imp 15734 89
all 15735
imp 15736 89
imp 15737 89
imp 256 15738
imp 15739 89
= 621 277
imp 15741 89
all 15742
imp 15743 89
imp 15744 89
imp 275 15745
imp 15746 89
= 621 955
imp 15748 89
all 15749
imp 15750 89
imp 15751 89
imp 954 15752
imp 15753 89
imp 15747 15754
imp 1256 15755
all 15756
all 15757
= 184 1261
imp 15759 89
all 15760
imp 15761 89
+ 1266 17
= 142 15763
imp 15764 89
all 15765
imp 15766 89
imp 15767 89
imp 15762 15768
imp 15769 89
imp 15770 89
imp 15758 15771
imp 15772 89
imp 15773 89
imp 15740 15774
imp 15775 89
imp 15776 89
all 15777
imp 15778 89
spec 1380 17 2906
s 6932
= 250 15781
imp 15782 89
all 15783
imp 15784 89
* 1 15781
+ 15786 51
= 127 15787
imp 15788 89
all 15789
imp 15790 89
imp 15791 89
imp 15785 15792
imp 15793 89
* 289 142
s 15795
= 1122 15796
imp 15797 89
all 15798
imp 15799 89
* 1 15796
+ 15801 1120
= 285 15802
imp 15803 89
all 15804
imp 15805 89
imp 15806 89
imp 15800 15807
imp 15808 89
imp 851 15809
imp 947 15810
all 15811
all 15812
imp 15813 15710
imp 15814 89
imp 15815 89
imp 15794 15816
imp 15817 89
spec 15777 5 2906
mp 15794 2906 2906
= 769 3019
imp 15821 89
all 15822
imp 15823 89
= 7 493
imp 15825 89
all 15826
imp 15827 89
* 1 493
+ 15829 5
= 621 15830
imp 15831 89
all 15832
imp 15833 89
imp 15834 89
imp 15828 15835
imp 15836 89
s 412
* 15838 285
s 15839
= 950 15840
imp 15841 89
all 15842
imp 15843 89
* 1 15840
+ 15845 948
= 621 15846
imp 15847 89
all 15848
imp 15849 89
imp 15850 89
imp 15844 15851
imp 15852 89
imp 15837 15853
imp 15824 15854
* 289 621
s 15856
= 1312 15857
imp 15858 89
all 15859
imp 15860 89
* 1 15857
+ 15862 1310
= 628 15863
imp 15864 89
all 15865
imp 15866 89
imp 15867 89
imp 15861 15868
imp 15869 89
imp 637 15870
imp 5902 15871
all 15872
spec 15873 5 2906
spec 15855 1 15874
= 2122 1355
imp 15876 89
all 15877
imp 15878 89
= 4381 5
imp 15880 89
all 15881
imp 15882 89
imp 15883 9945
imp 10634 15884
= 323 17
imp 15886 89
all 15887
imp 15888 89
imp 123 10797
imp 15889 15890
all 15891
spec 140 6 2906
spec 15892 621 15893
spec 15885 893 15894
mp 947 15895 2906
spec 117 621 2906
mp 15879 15896 15897
mp 2515 15875 15898
mp 851 15899 2906
intro 15900
intro 15901
gen 15902
gen 15903
mp 15813 2906 15904
mp 15709 15905 2906
intro 15906
mp 15815 15820 15907
intro 15908
mp 15818 15819 15909
intro 15910
mp 15779 15780 15911
intro 15912
mp 1382 2906 15913
* 2519 17
s 15915
= 1051 15916
imp 15917 89
all 15918
imp 15919 89
* 1 15916
+ 15921 1049
= 127 15922
imp 15923 89
all 15924
imp 15925 89
imp 15926 89
imp 15920 15927
imp 15928 89
= 323 15916
imp 15930 89
all 15931
imp 15932 89
+ 15921 142
= 127 15934
imp 15935 89
all 15936
imp 15937 89
imp 15938 89
imp 15933 15939
imp 15940 89
* 6243 127
s 15942
= 2635 15943
imp 15944 89
all 15945
imp 15946 89
* 1 15943
+ 15948 285
= 142 15949
imp 15950 89
all 15951
imp 15952 89
imp 15953 89
imp 15947 15954
imp 15955 89
= 7 15943
imp 15957 89
all 15958
imp 15959 89
+ 15948 5
= 142 15961
imp 15962 89
all 15963
imp 15964 89
imp 15965 89
imp 15960 15966
imp 15967 89
imp 15968 12615
imp 15956 15969
* 5906 142
s 15971
= 184 15972
imp 15973 89
all 15974
imp 15975 89
* 1 15972
+ 15977 17
= 285 15978
imp 15979 89
all 15980
imp 15981 89
imp 15982 89
imp 15976 15983
imp 15984 89
= 7 15972
imp 15986 89
all 15987
imp 15988 89
+ 15977 5
= 285 15990
imp 15991 89
all 15992
imp 15993 89
imp 15994 89
imp 15989 15995
imp 15996 89
imp 15997 119
imp 15985 15998
all 15999
= 184 493
imp 16001 89
all 16002
imp 16003 89
+ 15829 17
= 621 16005
imp 16006 89
all 16007
imp 16008 89
imp 16009 89
imp 16004 16010
imp 16011 89
imp 15837 119
imp 16012 16013
all 16014
all 16015
= 628 571
imp 16017 89
all 16018
imp 16019 89
imp 16020 89
imp 569 16021
imp 16022 89
= 628 721
imp 16024 89
all 16025
imp 16026 89
imp 16027 89
imp 720 16028
imp 16029 89
imp 16030 119
imp 16023 16031
all 16032
all 16033
all 16034
spec 734 17 2906
spec 16035 5 16036
spec 16016 322 16037
spec 16000 127 16038
spec 15970 7423 16039
mp 15941 16040 2906
= 2635 667
imp 16042 89
all 16043
imp 16044 89
= 3018 893
imp 16046 89
all 16047
imp 16048 89
* 893 127
s 16050
= 7 16051
imp 16052 89
all 16053
imp 16054 89
* 1 16051
+ 16056 5
= 142 16057
imp 16058 89
all 16059
imp 16060 89
imp 16061 89
imp 16055 16062
imp 16063 89
= 864 15943
imp 16065 89
all 16066
imp 16067 89
+ 15948 862
= 142 16069
imp 16070 89
all 16071
imp 16072 89
imp 16073 89
imp 16068 16074
imp 16075 89
imp 16064 16076
imp 16049 16077
imp 2515 15810
all 16079
spec 16080 142 2906
spec 16078 1 16081
spec 107 322 2906
mp 16045 16082 16083
mp 15709 16084 2906
mp 15929 16041 16085
mp 15688 15914 16086
intro 16087
mp 15691 15733 16088
intro 16089
mp 15732 2906 16090
intro 16091
gen 16092
mp 15711 15725 16093
intro 16094
dne 16095
intro 16096
mp 1107 2906 2906
intro 16098
intro 16099
mp 1109 2906 16100
intro 16101
dne 16102
mp 1107 16097 16103
intro 16104
mp 900 2906 2906
intro 16106
intro 16107
mp 1109 2906 16108
intro 16109
dne 16110
mp 900 16105 16111
intro 16112
mp 1110 2906 2906
intro 16114
intro 16115
mp 1112 2906 16116
intro 16117
dne 16118
mp 1110 16113 16119
intro 16120
mp 265 2906 2906
intro 16122
intro 16123
mp 1112 2906 16124
intro 16125
dne 16126
mp 265 16121 16127
intro 16128
mp 1113 16129 2906
mp 15694 2906 16130
intro 16131
gen 16132
mp 1115 2906 16133
intro 16134
dne 16135
mp 15687 2906 16136
intro 16137
gen 16138
mp 1118 2906 16139
intro 16140
dne 16141
intro 16142
gen 16143
gen 16144
gen 16145
mp 1161 15686 16146
intro 16147
= 323 15781
imp 16149 89
all 16150
imp 16151 89
+ 15786 142
= 127 16153
imp 16154 89
all 16155
imp 16156 89
imp 16157 89
imp 16152 16158
imp 16159 89
= 7 15781
imp 16161 89
all 16162
imp 16163 89
+ 15786 5
= 127 16165
imp 16166 89
all 16167
imp 16168 89
imp 16169 89
imp 16164 16170
imp 16171 89
imp 16172 3003
imp 16160 16173
* 51 127
s 16175
= 184 16176
imp 16177 89
all 16178
imp 16179 89
* 1 16176
+ 16181 17
= 142 16182
imp 16183 89
all 16184
imp 16185 89
imp 16186 89
imp 16180 16187
imp 16188 89
= 7 16176
imp 16190 89
all 16191
imp 16192 89
+ 16181 5
= 142 16194
imp 16195 89
all 16196
imp 16197 89
imp 16198 89
imp 16193 16199
imp 16200 89
imp 16201 119
imp 16189 16202
all 16203
= 621 571
imp 16205 89
all 16206
imp 16207 89
imp 16208 89
imp 569 16209
imp 16210 89
= 621 721
imp 16212 89
all 16213
imp 16214 89
imp 16215 89
imp 720 16216
imp 16217 89
imp 16218 119
imp 16211 16219
all 16220
all 16221
all 16222
spec 734 5 2906
spec 16223 1 16224
spec 732 0 16225
spec 16204 17 16226
spec 16174 51 16227
mp 1079 16228 2906
mp 265 16229 2906
intro 16230
mp 1079 2906 2906
intro 16232
intro 16233
mp 1081 2906 16234
intro 16235
dne 16236
mp 1079 16231 16237
intro 16238
mp 1067 2906 2906
intro 16240
intro 16241
mp 1081 2906 16242
intro 16243
dne 16244
mp 1067 16239 16245
intro 16246
mp 1082 2906 2906
intro 16248
intro 16249
mp 1084 2906 16250
intro 16251
dne 16252
mp 1082 16247 16253
intro 16254
mp 1084 2906 16124
intro 16256
dne 16257
mp 265 16255 16258
intro 16259
mp 1085 16260 2906
mp 7180 2906 16261
intro 16262
gen 16263
mp 1087 2906 16264
intro 16265
dne 16266
mp 4914 2906 16267
intro 16268
gen 16269
mp 1090 2906 16270
intro 16271
dne 16272
intro 16273
gen 16274
gen 16275
mp 1095 16148 16276
intro 16277
= 8837 17
spec 12489 59 2906
* 285 69
= 16281 1
* 4999 5
= 16283 1
= 16283 64
refl 8836
law 16286
subst 16285 1801 127 2906 16287
subst 16284 370 17 2906 16288
= 1 16283
* 285 70
= 9604 16291
* 9612 1
* 621 59
= 16293 16294
all 16295
spec 86 142 2906
spec 16296 5 16297
spec 16292 1 16298
subst 16290 8836 8837 16299 16287
subst 16282 8836 17 16289 16300
mp 16279 16280 16301
intro 16302
mp 12491 2906 16303
intro 16304
gen 16305
mp 373 2906 16306
intro 16307
dne 16308
mp 12457 2906 16309
intro 16310
gen 16311
mp 373 2906 16312
intro 16313
dne 16314
intro 16315
intro 16316
gen 16317
gen 16318
gen 16319
mp 1048 16278 16320
intro 16321
imp 1119 89
all 16323
imp 16324 89
imp 1033 16325
all 16326
imp 1091 89
all 16328
imp 16329 89
ind 1033
spec 16328 51 2906
spec 320 1 2906
mp 320 16332 16333
intro 16334
mp 16330 16331 16335
imp 2546 89
all 16337
imp 16338 89
spec 16337 1438 2906
s 9453
+ 16341 1
= 16342 2521
imp 16343 89
all 16344
imp 16345 89
+ 2526 9453
= 17 16347
imp 16348 89
all 16349
imp 16350 89
imp 16351 89
imp 16346 16352
imp 16353 89
imp 16354 89
imp 2518 16355
imp 16356 89
imp 16357 89
imp 265 16358
imp 16359 89
imp 16360 89
all 16361
imp 16362 89
imp 16363 89
all 16364
imp 16365 89
imp 1149 16366
= 6621 906
imp 16368 89
all 16369
imp 16370 89
+ 911 6619
= 17 16372
imp 16373 89
all 16374
imp 16375 89
imp 16376 89
imp 16371 16377
imp 16378 89
imp 16379 89
imp 7411 16380
imp 16381 89
imp 16382 89
imp 265 16383
imp 16384 89
imp 16385 89
all 16386
imp 16387 89
imp 16388 89
all 16389
imp 16390 89
imp 1205 16391
all 16392
spec 934 17 2906
spec 16393 5 16394
spec 16367 1 16395
mp 892 16396 2906
mp 931 16340 16397
intro 16398
mp 16339 2906 16399
intro 16400
gen 16401
mp 1032 2906 16402
intro 16403
dne 16404
intro 16405
gen 16406
mp 16327 16336 16407
gen 16408
mp 1035 16322 16409
intro 16410
imp 2464 89
all 16412
imp 16413 89
spec 1029 5 2906
spec 16414 1 16415
imp 1339 2661
imp 16417 89
imp 16418 89
all 16419
imp 16420 89
imp 16421 6741
imp 16422 89
imp 16423 89
imp 5380 16424
imp 16425 89
imp 16426 89
imp 2445 16427
imp 16428 89
imp 16429 89
all 16430
imp 16431 89
imp 16432 89
all 16433
imp 16434 89
imp 1646 89
all 16436
imp 16437 89
imp 6749 89
all 16439
imp 16440 89
spec 16436 5 2906
spec 16439 1 2906
mp 1022 16443 2906
intro 16444
mp 16441 16442 16445
intro 16446
mp 16438 2906 16447
intro 16448
gen 16449
mp 1024 2906 16450
intro 16451
dne 16452
mp 16435 2906 16453
intro 16454
gen 16455
mp 1027 16416 16456
intro 16457
dne 16458
gen 16459
gen 16460
mp 1030 16411 16461
intro 16462
imp 349 16414
all 16464
all 16465
= 7 6
imp 16467 89
all 16468
imp 16469 89
imp 12993 16414
imp 2758 89
all 16472
imp 16473 89
imp 349 16474
all 16475
spec 16476 208 2906
spec 16471 1 16477
spec 107 208 2906
mp 16470 16478 16479
gen 16480
intro 16481
all 16471
imp 16465 16483
all 16484
= 7 0
imp 16486 89
all 16487
imp 16488 89
imp 16489 1028
all 16490
ind 16465
spec 196 1 2906
imp 112 201
imp 269 16494
spec 9948 0 9949
spec 16495 1 16496
mp 16489 16497 2906
mp 112 16498 7328
mp 195 16493 16499
intro 16500
dne 16501
intro 16502
gen 16503
mp 16491 16492 16504
imp 1491 89
imp 940 1493
imp 5217 5184
imp 16508 89
imp 16509 89
all 16510
imp 16511 89
imp 2302 1011
imp 1004 16513
imp 16514 89
imp 16512 16515
imp 16516 89
imp 16517 89
imp 16507 16518
imp 16519 89
imp 16520 89
imp 6775 16521
imp 16522 89
imp 16523 89
all 16524
imp 16525 89
spec 16412 0 2906
imp 1491 1493
= 64 5
imp 16529 89
imp 14893 16530
imp 16531 89
imp 16532 89
all 16533
imp 16534 89
imp 207 1507
imp 1505 16536
imp 16537 89
imp 16535 16538
imp 16539 89
imp 16540 89
imp 11111 16541
imp 16542 89
imp 16543 89
imp 16528 16544
imp 16545 89
spec 16524 1 2906
mp 16528 2906 6918
imp 7378 309
imp 16549 89
imp 16550 89
imp 265 16551
imp 16552 89
imp 16553 89
all 16554
imp 16555 89
imp 16556 89
all 16557
imp 16558 89
imp 56 89
imp 16559 16560
imp 16561 89
spec 16533 51 2906
spec 320 17 2906
mp 16559 2906 16564
spec 56 1 2906
mp 56 16565 16566
intro 16567
mp 16562 16563 16568
intro 16569
mp 16535 2906 16570
mp 16537 16571 6947
intro 16572
mp 16540 11125 16573
intro 16574
mp 16543 16548 16575
intro 16576
mp 16546 16547 16577
intro 16578
mp 16526 16527 16579
intro 16580
mp 16414 2906 16581
intro 16582
imp 6986 89
all 16584
imp 16585 89
imp 2623 89
all 16587
imp 16588 89
imp 532 16589
spec 16590 1 2906
+ 252 1
= 16592 17
imp 16593 89
all 16594
imp 16595 89
= 7 252
imp 16597 89
all 16598
imp 16599 89
= 184 15781
imp 16601 89
all 16602
imp 16603 89
+ 15781 1
= 16605 5
imp 16606 89
all 16607
imp 16608 89
imp 16609 201
imp 16604 16610
s 55
spec 9948 16612 9949
spec 16611 5 16613
= 208 16612
= 6 1
imp 16616 201
spec 125 208 2906
spec 16617 16612 16618
= 1 252
= 252 1
+ 1 51
spec 15 1 2906
spec 14 51 16623
+ 5 51
= 1 16625
= 16625 1
+ 1 0
s 16628
s 11550
= 16630 208
add0 1
law 16632
refl 16629
law 16634
subst 16631 16628 1 16633 16635
addS 1 0
law 16637
subst 16627 16629 208 16636 16638
refl 16622
law 16640
subst 16626 16622 208 16639 16641
= 252 208
refl 16612
law 16644
subst 16643 55 1 16566 16645
subst 16621 208 16622 16642 16646
subst 16621 16622 328 16624 16647
subst 16620 16612 328 16648 16645
subst 16616 16622 328 16624 16642
subst 16616 328 16612 16649 16650
mp 16615 16619 16651
mp 16600 16614 16652
= 1905 17
imp 16654 89
all 16655
imp 16656 89
= 16592 1801
imp 16658 89
all 16659
imp 16660 89
= 16605 4999
imp 16662 89
all 16663
imp 16664 89
= 10385 5
imp 16666 89
all 16667
imp 16668 89
imp 16669 16609
imp 16665 16670
+ 16176 1
= 16672 17
imp 16673 89
all 16674
imp 16675 89
= 16672 5
imp 16677 89
all 16678
imp 16679 89
imp 123 16680
imp 16676 16681
all 16682
spec 140 16612 2906
spec 16683 370 16684
spec 16671 5 16685
= 16605 1769
imp 16687 89
all 16688
imp 16689 89
imp 123 16690
imp 332 16691
imp 1308 16692
= 16605 9612
imp 16694 89
all 16695
imp 16696 89
imp 123 16697
imp 332 16698
imp 1577 16699
all 16700
= 16605 163
imp 16702 89
all 16703
imp 16704 89
imp 123 16705
imp 332 16706
imp 1505 16707
all 16708
all 16709
spec 344 51 2906
spec 16710 127 16711
spec 16701 1 16712
spec 16693 1 16713
imp 939 89
imp 7313 89
imp 16716 1904
spec 351 127 2906
spec 16717 51 16718
mp 16715 16719 2906
mp 1004 16714 16720
= 1006 0
subst 16722 0 1 7161 4434
subst 1910 370 0 16723 9664
mp 940 2906 16724
intro 16725
mp 206 16726 7330
intro 16727
mp 4213 7329 16728
mp 361 16721 16729
spec 107 1 2906
mp 107 16730 16731
mp 16661 16686 16732
imp 4431 16669
spec 125 370 2906
spec 16734 5 16735
mp 1040 16736 2906
mp 16657 16733 16737
mp 16596 16653 16738
mp 349 16591 16739
imp 2377 89
all 16741
imp 16742 89
imp 7047 89
all 16744
imp 16745 89
imp 2805 3514
imp 16747 89
imp 16748 89
all 16749
imp 16750 89
imp 16751 7771
imp 16752 89
imp 16753 89
imp 3512 16754
imp 16755 89
imp 16756 89
imp 2774 16757
imp 16758 89
imp 16759 89
all 16760
imp 16761 89
imp 16762 89
all 16763
imp 16764 89
= 412 0
imp 4385 16766
imp 2120 16766
imp 5902 3067
all 16769
all 16770
imp 16771 6584
imp 16772 89
imp 16773 89
imp 265 16774
imp 16775 89
imp 16776 89
all 16777
imp 16778 89
imp 16779 89
all 16780
imp 16781 89
imp 16782 2327
imp 16783 89
imp 16784 89
all 16785
imp 16786 89
imp 16787 7036
imp 16788 89
imp 16789 89
imp 16768 16790
imp 16791 89
imp 16792 89
imp 16767 16793
imp 16794 89
imp 16795 89
all 16796
imp 16797 89
spec 16763 183 2906
= 183 0
imp 2126 16800
imp 1534 16800
imp 6239 2145
all 16803
all 16804
imp 16805 6259
imp 16806 89
imp 16807 89
imp 265 16808
imp 16809 89
imp 16810 89
all 16811
imp 16812 89
imp 16813 89
all 16814
imp 16815 89
= 1438 285
imp 16817 89
imp 16816 16818
imp 16819 89
imp 16820 89
all 16821
imp 16822 89
imp 1578 2172
imp 2108 16824
imp 16825 89
imp 16823 16826
imp 16827 89
imp 16828 89
imp 16802 16829
imp 16830 89
imp 16831 89
imp 16801 16832
imp 16833 89
spec 16796 5 2906
mp 2126 2906 2906
intro 16836
dne 16837
intro 16838
mp 16801 2906 16839
mp 1534 2906 2906
intro 16841
dne 16842
intro 16843
mp 16802 2906 16844
imp 2515 1552
all 16846
all 16847
= 15365 2521
imp 16849 89
all 16850
imp 16851 89
+ 2526 12114
= 17 16853
imp 16854 89
all 16855
imp 16856 89
imp 16857 89
imp 16852 16858
imp 16859 89
imp 16860 89
imp 16848 16861
imp 16862 89
imp 16863 89
imp 265 16864
imp 16865 89
imp 16866 89
all 16867
imp 16868 89
imp 16869 89
all 16870
imp 16871 89
* 5299 5
= 16873 142
imp 16874 89
imp 16872 16875
imp 16876 89
spec 16821 5299 2906
= 14263 6245
imp 16879 89
all 16880
imp 16881 89
+ 6250 14261
= 17 16883
imp 16884 89
all 16885
imp 16886 89
imp 16887 89
imp 16882 16888
imp 16889 89
imp 16890 89
imp 16805 16891
imp 16892 89
imp 16893 89
imp 265 16894
imp 16895 89
imp 16896 89
all 16897
imp 16898 89
imp 16899 89
all 16900
imp 16901 89
imp 2199 16902
spec 14320 17 14321
spec 16903 1 16904
mp 1611 16905 2906
mp 16872 2906 16906
* 862 17
= 16908 1
* 621 64
* 628 8779
= 16911 1
= 16911 2167
refl 16910
law 16914
subst 16913 64 127 2906 16915
subst 16912 8608 142 2906 16916
* 1 1049
= 1 16911
* 1 9612
* 5 11782
= 16921 59
refl 16920
law 16923
subst 16922 9612 1049 11785 16924
spec 11655 5 11656
* 1579 5
* 10178 17
= 16928 1438
refl 16927
law 16930
subst 16929 1579 5299 11661 16931
= 1 16928
spec 11668 5 11674
subst 16933 16927 16910 16934 16931
subst 16912 16927 16873 16932 16935
subst 16912 16873 16920 16926 16936
subst 16912 16920 16918 16925 16937
subst 16919 16910 16918 16938 16915
subst 16909 16920 16918 16925 16926
subst 16909 16918 16910 16939 16940
subst 16909 16910 142 16917 16941
mp 16874 16907 16942
intro 16943
mp 16877 16878 16944
intro 16945
mp 16823 2906 16946
mp 2108 2906 2906
= 2167 0
mul0 621
law 16950
subst 16949 0 127 4342 16951
= 1 14615
refl 8608
law 16954
subst 16953 8608 142 2906 16955
subst 10850 8608 0 16952 16956
mp 1534 2906 16957
intro 16958
mp 1446 16948 16959
intro 16960
intro 16961
mp 16825 16947 16962
intro 16963
mp 16828 16845 16964
intro 16965
mp 16831 16840 16966
intro 16967
mp 16834 16835 16968
intro 16969
mp 16798 16799 16970
intro 16971
intro 16972
mp 994 2906 2906
intro 16974
intro 16975
mp 2740 2906 16976
intro 16977
dne 16978
mp 994 16973 16979
intro 16980
mp 1611 2906 2906
intro 16982
intro 16983
mp 2740 2906 16984
intro 16985
dne 16986
mp 1611 16981 16987
intro 16988
mp 2741 16989 2906
mp 16765 2906 16990
intro 16991
gen 16992
mp 2743 2906 16993
intro 16994
dne 16995
intro 16996
mp 2746 2906 2906
intro 16998
intro 16999
mp 2748 2906 17000
intro 17001
dne 17002
mp 2746 16997 17003
intro 17004
mp 2744 2906 2906
intro 17006
intro 17007
mp 2748 2906 17008
intro 17009
dne 17010
mp 2744 17005 17011
intro 17012
mp 2749 2906 2906
intro 17014
intro 17015
mp 2751 2906 17016
intro 17017
dne 17018
mp 2749 17013 17019
intro 17020
mp 2751 2906 13629
intro 17022
dne 17023
mp 943 17021 17024
intro 17025
mp 2752 2906 2906
intro 17027
intro 17028
mp 2754 2906 17029
intro 17030
dne 17031
mp 2752 17026 17032
intro 17033
mp 1596 2906 2906
intro 17035
intro 17036
mp 2754 2906 17037
intro 17038
dne 17039
mp 1596 17034 17040
intro 17041
mp 2755 17042 2906
mp 16746 2906 17043
intro 17044
gen 17045
mp 2757 2906 17046
intro 17047
dne 17048
mp 16743 2906 17049
intro 17050
gen 17051
mp 16473 16740 17052
intro 17053
dne 17054
mp 16586 2906 17055
intro 17056
gen 17057
mp 1042 2906 17058
intro 17059
dne 17060
mp 16414 2906 17061
intro 17062
mp 1507 16583 17063
intro 17064
dne 17065
mp 16414 2906 17066
intro 17067
mp 206 2906 2906
intro 17069
dne 17070
intro 17071
intro 17072
mp 16537 16571 17073
intro 17074
mp 16540 11125 17075
intro 17076
mp 16543 16548 17077
intro 17078
mp 16546 16547 17079
intro 17080
mp 16526 16527 17081
intro 17082
mp 16414 2906 17083
intro 17084
mp 207 17068 17085
intro 17086
dne 17087
mp 16414 2906 17088
intro 17089
intro 7144
mp 16537 16571 17091
intro 17092
mp 16540 11125 17093
intro 17094
mp 16543 16548 17095
intro 17096
mp 16546 16547 17097
intro 17098
mp 16526 16527 17099
intro 17100
mp 16414 2906 17101
intro 17102
mp 16506 17090 17103
intro 17104
dne 17105
intro 17106
imp 1863 16589
spec 17108 1 2906
imp 136 201
imp 844 17110
spec 9948 5 9949
spec 17111 17 17112
mp 349 17113 2906
= 769 6
imp 17115 89
all 17116
imp 17117 89
imp 17118 136
spec 247 5 2906
spec 17119 17 17120
mp 690 17121 2906
mp 488 17114 17122
mp 532 17109 17123
intro 17124
gen 17125
mp 16476 17107 17126
intro 17127
gen 17128
intro 17129
gen 17130
mp 16485 16505 17131
mp 16466 16482 17132
gen 17133
mp 1030 16463 17134
intro 17135
s 9563
+ 17137 1
= 17138 6245
imp 17139 89
all 17140
imp 17141 89
+ 6250 9563
= 17 17143
imp 17144 89
all 17145
imp 17146 89
imp 17147 89
imp 17142 17148
imp 17149 89
imp 17150 89
imp 6507 17151
imp 17152 89
imp 17153 89
imp 265 17154
imp 17155 89
imp 17156 89
all 17157
imp 17158 89
imp 17159 89
all 17160
imp 17161 89
= 7 490
imp 17163 89
all 17164
imp 17165 89
* 1 490
+ 17167 5
= 621 17168
imp 17169 89
all 17170
imp 17171 89
imp 17172 89
imp 17166 17173
imp 17174 89
imp 17175 284
imp 6239 17176
all 17177
all 17178
imp 17179 89
imp 17150 17180
imp 17181 89
imp 17182 89
all 17183
imp 17184 89
imp 17185 89
all 17186
imp 637 284
imp 5902 17188
all 17189
all 17190
imp 17191 89
imp 6583 17192
imp 17193 89
imp 17194 89
all 17195
imp 17196 89
imp 17197 89
all 17198
imp 17199 89
= 827 796
imp 17201 89
all 17202
imp 17203 89
imp 17204 89
imp 793 17205
imp 17206 89
imp 17207 284
imp 787 17208
all 17209
all 17210
imp 17211 89
imp 783 17212
imp 17213 89
imp 17214 89
all 17215
imp 17216 89
imp 17217 89
all 17218
imp 17219 89
all 17220
all 17221
spec 819 5 2906
spec 17222 1 17223
spec 817 412 17224
spec 17200 2018 17225
* 621 794
s 17227
+ 17228 1
= 17229 5908
imp 17230 89
all 17231
imp 17232 89
+ 5913 17227
= 17 17234
imp 17235 89
all 17236
imp 17237 89
imp 17238 89
imp 17233 17239
imp 17240 89
imp 17241 89
imp 6547 17242
imp 17243 89
imp 17244 89
imp 265 17245
imp 17246 89
imp 17247 89
all 17248
imp 17249 89
imp 17250 89
all 17251
imp 17252 89
imp 5937 1552
all 17254
all 17255
* 628 827
s 17257
+ 17258 1
= 17259 5943
imp 17260 89
all 17261
imp 17262 89
+ 5948 17257
= 17 17264
imp 17265 89
all 17266
imp 17267 89
imp 17268 89
imp 17263 17269
imp 17270 89
imp 17271 89
imp 17256 17272
imp 17273 89
imp 17274 89
imp 265 17275
imp 17276 89
imp 17277 89
all 17278
imp 17279 89
imp 17280 89
all 17281
imp 17282 89
= 127 258
imp 17284 89
all 17285
imp 17286 89
imp 17287 89
imp 256 17288
imp 17289 89
= 285 1317
imp 17291 89
all 17292
imp 17293 89
imp 17294 89
imp 1316 17295
imp 17296 89
imp 15718 17297
imp 5902 17298
all 17299
all 17300
= 127 17234
imp 17302 89
all 17303
imp 17304 89
imp 17305 89
imp 17233 17306
imp 17307 89
imp 17308 89
imp 17301 17309
imp 17310 89
imp 17311 89
imp 17290 17312
imp 17313 89
imp 17314 89
all 17315
imp 17316 89
spec 17281 5 2906
spec 17315 1 2906
= 250 16176
imp 17320 89
all 17321
imp 17322 89
+ 16181 51
= 142 17324
imp 17325 89
all 17326
imp 17327 89
imp 17328 89
imp 17323 17329
imp 17330 89
= 328 893
imp 17332 89
all 17333
imp 17334 89
= 328 1355
imp 17336 89
all 17337
imp 17338 89
* 51 142
s 17340
= 7 17341
imp 17342 89
all 17343
imp 17344 89
* 1 17341
+ 17346 5
= 285 17347
imp 17348 89
all 17349
imp 17350 89
imp 17351 89
imp 17345 17352
imp 17353 89
imp 17354 16172
imp 17339 17355
spec 17178 0 2906
spec 17356 51 17357
spec 356 285 2906
mp 17335 17358 17359
mp 17331 17360 2906
mp 265 2906 17361
= 5 628
imp 17363 89
* 289 285
s 17365
= 950 17366
imp 17367 89
all 17368
imp 17369 89
* 1 17366
+ 17371 948
= 621 17372
imp 17373 89
all 17374
imp 17375 89
imp 17376 89
imp 17370 17377
imp 17378 89
+ 289 1
= 17380 3019
imp 17381 89
all 17382
imp 17383 89
+ 15838 1
= 17385 3072
imp 17386 89
all 17387
imp 17388 89
* 15838 621
s 17390
= 7 17391
imp 17392 89
all 17393
imp 17394 89
* 1 17391
+ 17396 5
= 628 17397
imp 17398 89
all 17399
imp 17400 89
imp 17401 89
imp 17395 17402
imp 17403 89
* 15838 142
s 17405
= 7 17406
imp 17407 89
all 17408
imp 17409 89
* 1 17406
+ 17411 5
= 285 17412
imp 17413 89
all 17414
imp 17415 89
imp 17416 89
imp 17410 17417
imp 17418 89
imp 17404 17419
imp 17389 17420
imp 803 17175
imp 5937 17422
all 17423
spec 17424 6 2906
spec 17421 12013 17425
= 17385 6
imp 17427 89
all 17428
imp 17429 89
imp 9945 17430
spec 190 6 2906
spec 17431 628 17432
mp 1256 17433 2906
mp 17384 17426 17434
* 412 621
s 17436
= 7 17437
imp 17438 89
all 17439
imp 17440 89
* 1 17437
+ 17442 5
= 628 17443
imp 17444 89
all 17445
imp 17446 89
imp 17447 89
imp 17441 17448
imp 17449 89
= 1312 17391
imp 17451 89
all 17452
imp 17453 89
+ 17396 1310
= 628 17455
imp 17456 89
all 17457
imp 17458 89
imp 17459 89
imp 17454 17460
imp 17461 89
imp 17450 17462
imp 10659 17463
* 289 628
s 17465
= 1539 17466
imp 17467 89
all 17468
imp 17469 89
* 1 17466
+ 17471 1537
= 794 17472
imp 17473 89
all 17474
imp 17475 89
imp 17476 89
imp 17470 17477
imp 17478 89
imp 803 17479
imp 3014 17480
all 17481
spec 17482 5 2906
spec 17464 1 17483
mp 1256 17484 2906
all 17424
imp 5975 837
all 17487
all 17488
= 769 3072
imp 17490 89
all 17491
imp 17492 89
imp 728 17450
imp 17493 17494
imp 17489 17495
s 2129
= 184 17497
imp 17498 89
all 17499
imp 17500 89
* 183 827
s 17502
= 7 17503
imp 17504 89
all 17505
imp 17506 89
* 1 17503
+ 17508 5
= 1309 17509
imp 17510 89
all 17511
imp 17512 89
imp 17513 89
imp 17507 17514
imp 17515 89
imp 17516 803
imp 17501 17517
all 17518
all 17519
imp 17175 803
imp 5937 17521
imp 17520 17522
all 17523
* 183 1309
s 17525
= 7 17526
imp 17527 89
all 17528
imp 17529 89
* 1 17526
+ 17531 5
= 1536 17532
imp 17533 89
all 17534
imp 17535 89
imp 17536 89
imp 17530 17537
imp 17538 89
imp 17539 836
imp 620 17540
all 17541
all 17542
imp 637 836
imp 844 17544
imp 17543 17545
all 17546
all 17547
* 183 1536
s 17549
= 7 17550
imp 17551 89
all 17552
imp 17553 89
* 1 17550
+ 17555 5
= 2129 17556
imp 17557 89
all 17558
imp 17559 89
imp 17560 89
imp 17554 17561
imp 17562 89
= 1309 630
imp 17564 89
all 17565
imp 17566 89
imp 17567 89
imp 627 17568
imp 17569 89
imp 17563 17570
imp 620 17571
all 17572
all 17573
= 794 747
imp 17575 89
all 17576
imp 17577 89
imp 17578 89
imp 745 17579
imp 17580 89
imp 17581 17516
imp 844 17582
imp 17574 17583
all 17584
all 17585
all 17586
* 183 2129
s 17588
= 7 17589
imp 17590 89
all 17591
imp 17592 89
* 1 17589
+ 17594 5
= 3051 17595
imp 17596 89
all 17597
imp 17598 89
imp 17599 89
imp 17593 17600
imp 17601 89
imp 17602 637
imp 620 17603
all 17604
all 17605
imp 851 17539
imp 844 17607
imp 17606 17608
all 17609
all 17610
all 17611
all 17612
= 2775 829
imp 17614 89
all 17615
imp 17616 89
imp 17617 89
imp 826 17618
imp 17619 89
imp 17620 637
imp 620 17621
all 17622
all 17623
= 2129 630
imp 17625 89
all 17626
imp 17627 89
imp 17628 89
imp 627 17629
imp 17630 89
imp 851 17631
imp 844 17632
imp 17624 17633
all 17634
all 17635
all 17636
all 17637
all 17638
spec 860 285 2906
spec 17639 142 17640
spec 17613 127 17641
spec 17587 17 17642
spec 17548 1355 17643
spec 17524 5 17644
spec 17496 1 17645
mp 17486 17646 2906
mp 6239 17647 2906
mp 284 17648 2906
mp 17175 17485 17649
mp 17379 17435 17650
intro 17651
= 25 794
imp 17653 89
all 17654
imp 17655 89
imp 1911 9945
imp 136 17657
spec 225 5 2906
spec 17658 628 17659
spec 17119 628 17120
mp 6239 17661 2906
mp 17656 17660 17662
mp 17364 17663 2906
mp 1256 17652 17664
mp 962 2906 17665
intro 17666
* 17 1309
s 17668
+ 17669 1
s 6
* 17671 142
s 17672
= 17670 17673
imp 17674 89
all 17675
imp 17676 89
* 1 17673
+ 17678 17668
= 285 17679
imp 17680 89
all 17681
imp 17682 89
imp 17683 89
imp 17677 17684
imp 17685 89
subst 1647 5 628 2906 4938
* 5979 142
s 17688
= 1312 17689
imp 17690 89
all 17691
imp 17692 89
* 1 17689
+ 17694 1310
= 285 17695
imp 17696 89
all 17697
imp 17698 89
imp 17699 89
imp 17693 17700
imp 17701 89
* 3019 127
s 17703
= 7 17704
imp 17705 89
all 17706
imp 17707 89
* 1 17704
+ 17709 5
= 142 17710
imp 17711 89
all 17712
imp 17713 89
imp 17714 89
imp 17708 17715
imp 17716 89
= 3071 17704
imp 17718 89
all 17719
imp 17720 89
+ 17709 628
= 142 17722
imp 17723 89
all 17724
imp 17725 89
imp 17726 89
imp 17721 17727
imp 17728 89
* 3072 142
s 17730
= 3486 17731
imp 17732 89
all 17733
imp 17734 89
* 1 17731
+ 17736 794
= 285 17737
imp 17738 89
all 17739
imp 17740 89
imp 17741 89
imp 17735 17742
imp 17743 89
= 7 17731
imp 17745 89
all 17746
imp 17747 89
+ 17736 5
= 285 17749
imp 17750 89
all 17751
imp 17752 89
imp 17753 89
imp 17748 17754
imp 17755 89
imp 17756 10976
imp 17744 17757
* 3128 285
s 17759
= 184 17760
imp 17761 89
all 17762
imp 17763 89
* 1 17760
+ 17765 17
= 621 17766
imp 17767 89
all 17768
imp 17769 89
imp 17770 89
imp 17764 17771
imp 17772 89
= 7 17760
imp 17774 89
all 17775
imp 17776 89
+ 17765 5
= 621 17778
imp 17779 89
all 17780
imp 17781 89
imp 17782 89
imp 17777 17783
imp 17784 89
imp 17785 119
imp 17773 17786
all 17787
= 184 17437
imp 17789 89
all 17790
imp 17791 89
+ 17442 17
= 628 17793
imp 17794 89
all 17795
imp 17796 89
imp 17797 89
imp 17792 17798
imp 17799 89
imp 17450 119
imp 17800 17801
all 17802
all 17803
= 794 571
imp 17805 89
all 17806
imp 17807 89
imp 17808 89
imp 569 17809
imp 17810 89
= 794 721
imp 17812 89
all 17813
imp 17814 89
imp 17815 89
imp 720 17816
imp 17817 89
imp 17818 119
imp 17811 17819
all 17820
all 17821
all 17822
spec 734 127 2906
spec 17823 17 17824
spec 17804 628 17825
spec 17788 621 17826
spec 17758 1 17827
* 3019 285
s 17829
= 3071 17830
imp 17831 89
all 17832
imp 17833 89
* 1 17830
+ 17835 628
= 621 17836
imp 17837 89
all 17838
imp 17839 89
imp 17840 89
imp 17834 17841
imp 17842 89
= 3486 3019
imp 17844 89
all 17845
imp 17846 89
+ 3072 1
= 17848 3072
imp 17849 89
all 17850
imp 17851 89
* 3072 621
s 17853
= 7 17854
imp 17855 89
all 17856
imp 17857 89
* 1 17854
+ 17859 5
= 628 17860
imp 17861 89
all 17862
imp 17863 89
imp 17864 89
imp 17858 17865
imp 17866 89
imp 17867 17756
imp 17852 17868
spec 17424 628 2906
spec 17869 621 17870
spec 107 1355 2906
mp 17847 17871 17872
mp 17843 17873 2906
mp 17729 17828 17874
= 184 534
imp 17876 89
all 17877
imp 17878 89
* 1 534
+ 17880 17
= 285 17881
imp 17882 89
all 17883
imp 17884 89
imp 17885 89
imp 17879 17886
imp 17887 89
subst 17888 5 628 2906 2906
mp 17717 17875 17889
subst 17702 621 1 17890 2906
subst 17686 628 5 17687 17891
mp 962 2906 17892
intro 17893
mp 17364 17667 17894
intro 17895
dne 17896
intro 17897
intro 17898
gen 17899
gen 17900
mp 6507 2906 17901
mp 17150 17902 2906
intro 17903
mp 17153 17362 17904
intro 17905
mp 17156 17319 17906
intro 17907
mp 17317 17318 17908
intro 17909
intro 17910
mp 17179 2906 2906
intro 17912
intro 17913
mp 17181 2906 17914
intro 17915
dne 17916
mp 17179 17911 17917
intro 17918
mp 17150 2906 2906
intro 17920
intro 17921
mp 17181 2906 17922
intro 17923
dne 17924
mp 17150 17919 17925
intro 17926
mp 17182 17927 2906
mp 17283 2906 17928
intro 17929
gen 17930
mp 17184 2906 17931
intro 17932
dne 17933
mp 17253 2906 17934
intro 17935
gen 17936
mp 17187 17226 17937
intro 17938
dne 17939
intro 17940
mp 783 2906 2906
intro 17942
intro 17943
mp 882 2906 17944
intro 17945
dne 17946
mp 783 17941 17947
intro 17948
mp 880 2906 2906
intro 17950
intro 17951
mp 882 2906 17952
intro 17953
dne 17954
mp 880 17949 17955
intro 17956
mp 883 2906 2906
intro 17958
intro 17959
mp 885 2906 17960
intro 17961
dne 17962
mp 883 17957 17963
intro 17964
mp 885 2906 16124
intro 17966
dne 17967
mp 265 17965 17968
intro 17969
mp 886 17970 2906
mp 17162 2906 17971
intro 17972
gen 17973
mp 888 2906 17974
intro 17975
dne 17976
mp 6504 2906 17977
intro 17978
gen 17979
mp 891 2906 17980
intro 17981
dne 17982
intro 17983
gen 17984
gen 17985
gen 17986
mp 935 17136 17987
intro 17988
* 412 628
s 17990
= 7 17991
imp 17992 89
all 17993
imp 17994 89
* 1 17991
+ 17996 5
= 794 17997
imp 17998 89
all 17999
imp 18000 89
imp 18001 89
imp 17995 18002
imp 18003 89
imp 18004 89
all 18005
imp 836 89
all 18007
imp 18008 89
= 1309 277
imp 18010 89
all 18011
imp 18012 89
imp 18013 89
imp 275 18014
imp 18015 89
imp 18016 89
all 18017
imp 18018 89
all 18019
spec 449 621 2906
spec 18020 285 18021
spec 18009 5 18022
= 184 17991
imp 18024 89
all 18025
imp 18026 89
+ 17996 17
= 794 18028
imp 18029 89
all 18030
imp 18031 89
imp 18032 89
imp 18027 18033
imp 18034 89
* 322 794
s 18036
= 7 18037
imp 18038 89
all 18039
imp 18040 89
* 1 18037
+ 18042 5
= 827 18043
imp 18044 89
all 18045
imp 18046 89
imp 18047 89
imp 18041 18048
imp 18049 89
* 322 621
s 18051
= 184 18052
imp 18053 89
all 18054
imp 18055 89
* 1 18052
+ 18057 17
= 628 18058
imp 18059 89
all 18060
imp 18061 89
imp 18062 89
imp 18056 18063
imp 18064 89
= 7 18052
imp 18066 89
all 18067
imp 18068 89
+ 18057 5
= 628 18070
imp 18071 89
all 18072
imp 18073 89
imp 18074 89
imp 18069 18075
imp 18076 89
imp 18077 119
imp 18065 18078
* 667 628
s 18080
= 184 18081
imp 18082 89
all 18083
imp 18084 89
* 1 18081
+ 18086 17
= 794 18087
imp 18088 89
all 18089
imp 18090 89
imp 18091 89
imp 18085 18092
imp 18093 89
= 7 18081
imp 18095 89
all 18096
imp 18097 89
+ 18086 5
= 794 18099
imp 18100 89
all 18101
imp 18102 89
imp 18103 89
imp 18098 18104
imp 18105 89
imp 18106 119
imp 18094 18107
all 18108
* 412 794
s 18110
= 184 18111
imp 18112 89
all 18113
imp 18114 89
* 1 18111
+ 18116 17
= 827 18117
imp 18118 89
all 18119
imp 18120 89
imp 18121 89
imp 18115 18122
imp 18123 89
= 7 18111
imp 18125 89
all 18126
imp 18127 89
+ 18116 5
= 827 18129
imp 18130 89
all 18131
imp 18132 89
imp 18133 89
imp 18128 18134
imp 18135 89
imp 18136 119
imp 18124 18137
all 18138
all 18139
= 1309 571
imp 18141 89
all 18142
imp 18143 89
imp 18144 89
imp 569 18145
imp 18146 89
= 1309 721
imp 18148 89
all 18149
imp 18150 89
imp 18151 89
imp 720 18152
imp 18153 89
imp 18154 119
imp 18147 18155
all 18156
all 18157
all 18158
spec 734 285 2906
spec 18159 142 18160
spec 18140 17 18161
spec 18109 1 18162
spec 18079 5 18163
= 769 142
imp 18165 89
all 18166
imp 18167 89
= 323 285
imp 18169 89
all 18170
imp 18171 89
imp 18050 18077
imp 18172 18173
imp 787 17517
all 18175
spec 18176 17 2906
spec 18174 1 18177
mp 18168 18178 2906
mp 18004 18179 2906
mp 15837 18164 18180
mp 16012 18181 2906
subst 18050 1 5 18182 2906
mp 18035 2906 18183
intro 18184
gen 18185
mp 18006 18023 18186
intro 18187
dne 18188
intro 18189
intro 18190
intro 18191
gen 18192
gen 18193
gen 18194
gen 18195
gen 18196
gen 18197
gen 18198
mp 861 17989 18199
intro 18200
imp 477 397
imp 361 18202
all 18203
+ 285 17
+ 18205 1
= 18206 5
imp 18207 89
all 18208
imp 18209 89
imp 18210 89
imp 18204 18211
imp 18212 89
imp 18213 89
imp 361 18214
imp 18215 89
imp 18216 89
all 18217
+ 621 127
+ 18219 1
= 18220 5
imp 18221 89
all 18222
imp 18223 89
imp 18224 89
imp 400 18225
imp 18226 89
imp 18227 89
imp 361 18228
imp 18229 89
imp 18230 89
all 18231
imp 18232 89
spec 410 128 2906
spec 18233 5 18234
imp 836 284
imp 947 18236
all 18237
all 18238
imp 18239 89
imp 1173 18240
imp 18241 89
imp 18242 89
all 18243
imp 18244 89
imp 18245 89
all 18246
imp 18247 89
imp 803 754
imp 787 18249
all 18250
all 18251
imp 18252 89
all 18253
imp 13233 397
imp 361 18255
all 18256
imp 836 754
imp 947 18258
all 18259
all 18260
imp 18261 89
all 18262
imp 18263 89
imp 10845 18264
imp 18257 18265
imp 361 18266
imp 17516 754
imp 620 18268
all 18269
all 18270
imp 18271 89
all 18272
imp 18273 89
imp 13320 18274
imp 400 18275
imp 361 18276
all 18277
= 1536 630
imp 18279 89
all 18280
imp 18281 89
imp 18282 89
imp 627 18283
imp 18284 89
imp 18285 754
imp 620 18286
all 18287
all 18288
imp 18289 89
all 18290
imp 18291 89
imp 15883 18292
imp 400 18293
imp 361 18294
all 18295
all 18296
spec 767 142 2906
spec 18297 127 18298
spec 18278 17 18299
spec 18267 1 18300
mp 361 18301 2906
mp 18204 18302 2906
= 1403 18205
imp 18304 89
all 18305
imp 18306 89
= 1528 18219
imp 18308 89
all 18309
imp 18310 89
imp 18224 10845
imp 18311 18312
imp 123 13320
imp 13284 18314
all 18315
spec 140 142 2906
spec 18316 12378 18317
spec 18313 1 18318
= 12378 12378
spec 18305 5 2906
refl 12378
law 18322
mp 18320 18321 18323
intro 18324
mp 18307 18319 18325
mp 18210 18326 2906
mp 7313 18303 18327
imp 17516 284
imp 1256 18329
all 18330
all 18331
imp 18332 89
imp 2647 18333
imp 18334 89
imp 18335 89
all 18336
imp 18337 89
imp 18338 89
all 18339
imp 18340 89
* 667 127
s 18342
= 323 18343
imp 18344 89
all 18345
imp 18346 89
* 1 18343
+ 18348 142
= 5 18349
imp 18350 89
all 18351
imp 18352 89
imp 18353 89
imp 18347 18354
imp 18355 89
= 142 17168
imp 18357 89
all 18358
imp 18359 89
imp 18360 89
imp 17166 18361
imp 18362 89
= 127 17168
imp 18364 89
all 18365
imp 18366 89
imp 18367 89
imp 17166 18368
imp 18369 89
imp 18363 18370
imp 947 18371
all 18372
all 18373
imp 18374 89
imp 18356 18375
imp 18376 89
imp 18377 89
all 18378
imp 13233 525
imp 361 18380
all 18381
imp 10849 606
imp 361 18383
all 18384
* 893 142
s 18386
= 184 18387
imp 18388 89
all 18389
imp 18390 89
* 1 18387
+ 18392 17
= 5 18393
imp 18394 89
all 18395
imp 18396 89
imp 18397 89
imp 18391 18398
imp 18399 89
= 285 630
imp 18401 89
all 18402
imp 18403 89
imp 18404 89
imp 627 18405
imp 18406 89
imp 18407 644
imp 1256 18408
all 18409
all 18410
imp 18411 89
imp 18400 18412
imp 18413 89
imp 18414 89
all 18415
imp 18416 89
imp 393 18417
imp 18385 18418
imp 602 18419
imp 393 481
imp 361 18421
all 18422
= 5 16005
imp 18424 89
all 18425
imp 18426 89
imp 18427 89
imp 16004 18428
imp 18429 89
= 621 796
imp 18431 89
all 18432
imp 18433 89
imp 18434 89
imp 793 18435
imp 18436 89
= 127 796
imp 18438 89
all 18439
imp 18440 89
imp 18441 89
imp 793 18442
imp 18443 89
imp 18437 18444
imp 620 18445
all 18446
all 18447
imp 18448 89
imp 18430 18449
imp 18450 89
imp 18451 89
all 18452
imp 18453 89
imp 477 18454
imp 18423 18455
imp 473 18456
all 18457
spec 660 1 2906
spec 659 5 18459
spec 18458 127 18460
spec 18420 17 18461
mp 332 18462 2906
mp 18382 18463 2906
= 18220 17
imp 18465 89
all 18466
imp 18467 89
= 128 18219
imp 18469 89
all 18470
imp 18471 89
+ 628 142
= 143 18473
imp 18474 89
all 18475
imp 18476 89
+ 18473 1
= 18478 5
imp 18479 89
all 18480
imp 18481 89
imp 18482 739
imp 18477 18483
spec 7316 18205 7317
spec 18484 5 18485
+ 17 285
= 18487 18205
spec 18470 285 2906
spec 6150 285 6151
mp 18488 18489 18490
intro 18491
mp 18472 18486 18492
mp 18468 18493 2906
mp 132 18464 18494
imp 17539 284
imp 1351 18496
all 18497
all 18498
imp 18499 89
imp 4523 18500
imp 18501 89
imp 18502 89
all 18503
imp 18504 89
imp 18505 89
all 18506
imp 18507 89
spec 18506 1 2906
imp 836 18370
imp 947 18510
all 18511
all 18512
imp 18513 89
imp 18356 18514
imp 18515 89
spec 18336 17 2906
mp 18356 2906 2906
= 285 17443
imp 18519 89
all 18520
imp 18521 89
imp 18522 89
imp 17441 18523
imp 18524 89
= 142 17443
imp 18526 89
all 18527
imp 18528 89
imp 18529 89
imp 17441 18530
imp 18531 89
imp 18525 18532
imp 10634 18533
= 285 796
imp 18535 89
all 18536
imp 18537 89
imp 18538 89
imp 793 18539
imp 18540 89
imp 18437 18541
imp 1351 18542
all 18543
spec 18544 5 2906
spec 18534 1 18545
mp 947 18546 2906
* 412 827
s 18548
= 7 18549
imp 18550 89
all 18551
imp 18552 89
* 1 18549
+ 18554 5
= 1309 18555
imp 18556 89
all 18557
imp 18558 89
imp 18559 89
imp 18553 18560
imp 18561 89
imp 18562 18525
imp 10634 18563
imp 17539 18437
imp 1351 18565
all 18566
spec 18567 5 2906
spec 18564 1 18568
mp 947 18569 2906
mp 836 18570 2906
mp 18363 18547 18571
intro 18572
intro 18573
gen 18574
gen 18575
mp 18513 18518 18576
intro 18577
mp 18516 18517 18578
intro 18579
mp 18338 18509 18580
intro 18581
intro 18582
mp 18374 2906 2906
intro 18584
intro 18585
mp 18376 2906 18586
intro 18587
dne 18588
mp 18374 18583 18589
intro 18590
intro 18518
intro 18592
mp 18376 2906 18593
intro 18594
dne 18595
mp 18356 18591 18596
intro 18597
mp 18377 18598 2906
mp 18508 2906 18599
intro 18600
gen 18601
mp 18379 18495 18602
intro 18603
dne 18604
mp 18341 2906 18605
intro 18606
gen 18607
mp 18254 18328 18608
intro 18609
dne 18610
intro 18611
mp 18210 2906 2906
intro 18613
intro 18614
mp 18212 2906 18615
intro 18616
dne 18617
mp 18210 18612 18618
intro 18619
mp 18204 2906 2906
intro 18621
intro 18622
mp 18212 2906 18623
intro 18624
dne 18625
mp 18204 18620 18626
intro 18627
mp 18213 2906 2906
intro 18629
intro 18630
mp 18215 2906 18631
intro 18632
dne 18633
mp 18213 18628 18634
intro 18635
mp 361 2906 2906
intro 18637
intro 18638
mp 18215 2906 18639
intro 18640
dne 18641
mp 361 18636 18642
intro 18643
mp 18216 18644 2906
mp 18248 2906 18645
intro 18646
gen 18647
mp 18218 18235 18648
intro 18649
dne 18650
gen 18651
gen 18652
gen 18653
gen 18654
mp 820 18201 18655
intro 18656
imp 803 18370
imp 1952 18658
all 18659
all 18660
imp 18661 89
all 18662
imp 18663 89
imp 393 18664
all 18665
spec 18665 5 2906
mp 9810 18667 9836
intro 18668
= 184 322
imp 18670 89
all 18671
imp 18672 89
imp 18673 18658
all 18674
all 18675
imp 18676 89
all 18677
imp 18678 89
imp 532 18679
imp 18665 18680
all 18681
= 2 17
imp 18683 89
all 18684
imp 18685 89
imp 269 755
all 18687
all 18688
imp 18689 89
all 18690
imp 18691 89
imp 18686 18692
ind 18665
= 0 277
imp 18695 89
all 18696
imp 18697 89
imp 18698 89
imp 275 18699
imp 18700 89
imp 17175 18701
imp 269 18702
all 18703
all 18704
spec 18690 0 2906
= 184 17
imp 18707 89
all 18708
imp 18709 89
spec 196 5 2906
= 769 0
imp 18712 89
all 18713
imp 18714 89
imp 112 9945
imp 18715 18716
spec 15892 0 15893
spec 18717 5 18718
mp 269 18719 2906
spec 112 5 2906
mp 18686 18720 18721
mp 18710 18711 18722
intro 18723
dne 18724
intro 18725
intro 18726
gen 18727
gen 18728
mp 18705 18706 18729
intro 18730
intro 18731
mp 18693 18694 18732
mp 393 2906 2906
= 184 667
imp 18735 89
all 18736
imp 18737 89
imp 836 644
imp 18738 18739
all 18740
all 18741
imp 18742 89
all 18743
imp 18744 89
imp 17450 89
all 18746
imp 803 89
all 18748
imp 18749 89
= 827 277
imp 18751 89
all 18752
imp 18753 89
imp 18754 89
imp 275 18755
imp 18756 89
imp 18757 89
all 18758
imp 18759 89
all 18760
spec 449 285 2906
spec 18761 142 18762
spec 18750 5 18763
imp 17516 18444
imp 897 18765
all 18766
all 18767
imp 18768 89
all 18769
imp 18770 89
s 5255
= 184 18772
imp 18773 89
all 18774
imp 18775 89
* 1 18772
+ 18777 17
= 5 18778
imp 18779 89
all 18780
imp 18781 89
imp 18782 89
imp 18776 18783
imp 18784 89
imp 18541 18444
imp 787 18786
all 18787
all 18788
imp 18789 89
imp 18785 18790
imp 18791 89
imp 18792 89
all 18793
imp 13233 2003
imp 361 18795
all 18796
s 5262
= 184 18798
imp 18799 89
all 18800
imp 18801 89
* 1 18798
+ 18803 17
= 5 18804
imp 18805 89
all 18806
imp 18807 89
imp 18808 89
imp 18802 18809
imp 18810 89
= 621 829
imp 18812 89
all 18813
imp 18814 89
imp 18815 89
imp 826 18816
imp 18817 89
= 127 829
imp 18819 89
all 18820
imp 18821 89
imp 18822 89
imp 826 18823
imp 18824 89
imp 18818 18825
imp 947 18826
all 18827
all 18828
imp 18829 89
imp 18811 18830
imp 18831 89
imp 18832 89
all 18833
imp 18834 89
imp 13233 18835
imp 18797 18836
imp 4211 18837
imp 393 4467
imp 361 18839
all 18840
= 5 18028
imp 18842 89
all 18843
imp 18844 89
imp 18845 89
imp 18027 18846
imp 18847 89
= 628 17509
imp 18849 89
all 18850
imp 18851 89
imp 18852 89
imp 17507 18853
imp 18854 89
= 127 17509
imp 18856 89
all 18857
imp 18858 89
imp 18859 89
imp 17507 18860
imp 18861 89
imp 18855 18862
imp 620 18863
all 18864
all 18865
imp 18866 89
imp 18848 18867
imp 18868 89
imp 18869 89
all 18870
imp 18871 89
imp 10849 18872
imp 18841 18873
imp 10024 18874
all 18875
= 794 630
imp 18877 89
all 18878
imp 18879 89
imp 18880 89
imp 627 18881
imp 18882 89
imp 18883 644
imp 620 18884
all 18885
all 18886
imp 18887 89
imp 616 18888
imp 18889 89
imp 18890 89
all 18891
imp 18892 89
imp 393 18893
imp 609 18894
imp 602 18895
all 18896
all 18897
spec 660 5 2906
spec 18898 127 18899
spec 18876 17 18900
spec 18838 1 18901
mp 473 18902 2906
= 8 628
imp 18904 89
all 18905
imp 18906 89
imp 18907 2003
imp 361 18908
spec 18909 1 2906
mp 361 18910 2906
= 143 621
imp 18912 89
all 18913
imp 18914 89
imp 7313 123
imp 9916 18916
spec 140 1 2906
spec 139 127 18918
spec 18917 285 18919
mp 477 18920 2906
mp 18915 18921 2906
mp 10849 18911 18922
intro 18923
intro 18924
gen 18925
mp 484 18903 18926
= 2122 142
imp 18928 89
all 18929
imp 18930 89
imp 15883 123
imp 17656 18932
spec 139 621 18918
spec 18933 127 18934
* 322 628
s 18936
= 7 18937
imp 18938 89
all 18939
imp 18940 89
* 1 18937
+ 18942 5
= 794 18943
imp 18944 89
all 18945
imp 18946 89
imp 18947 89
imp 18941 18948
imp 18949 89
= 8 794
imp 18951 89
all 18952
imp 18953 89
imp 18950 18954
= 8 827
imp 18956 89
all 18957
imp 18958 89
imp 836 18959
all 18960
= 8 1309
imp 18962 89
all 18963
imp 18964 89
imp 18016 18965
all 18966
all 18967
spec 665 621 2906
spec 18968 285 18969
spec 18961 17 18970
spec 18955 1 18971
mp 17450 18972 2906
mp 18907 18935 18973
mp 18931 18974 2906
mp 477 18927 18975
imp 17539 18825
imp 2515 18977
all 18978
all 18979
imp 18980 89
all 18981
imp 18982 89
spec 18981 1 2906
imp 2909 89
= 769 628
imp 18986 89
all 18987
imp 18988 89
= 621 18129
imp 18990 89
all 18991
imp 18992 89
imp 18993 89
imp 18128 18994
imp 18995 89
= 142 18129
imp 18997 89
all 18998
imp 18999 89
imp 19000 89
imp 18128 19001
imp 19002 89
imp 18996 19003
imp 18989 19004
= 285 17509
imp 19006 89
all 19007
imp 19008 89
imp 19009 89
imp 17507 19010
imp 19011 89
imp 18855 19012
imp 1256 19013
all 19014
spec 19015 5 2906
spec 19005 1 19016
mp 787 19017 2906
* 412 1309
s 19019
= 7 19020
imp 19021 89
all 19022
imp 19023 89
* 1 19020
+ 19025 5
= 1536 19026
imp 19027 89
all 19028
imp 19029 89
imp 19030 89
imp 19024 19031
imp 19032 89
imp 19033 18996
imp 18989 19034
imp 17563 18855
imp 1256 19036
all 19037
spec 19038 5 2906
spec 19035 1 19039
mp 787 19040 2906
mp 17516 19041 2906
mp 18541 19018 19042
intro 19043
spec 17658 285 17659
spec 17119 285 17120
mp 897 19046 2906
mp 9921 19045 19047
mp 18985 19048 2906
mp 787 19044 19049
mp 18444 2906 19050
intro 19051
* 6 794
s 19053
= 184 19054
imp 19055 89
all 19056
imp 19057 89
* 1 19054
+ 19059 17
= 142 19060
imp 19061 89
all 19062
imp 19063 89
imp 19064 89
imp 19058 19065
imp 19066 89
subst 1647 5 285 2906 4938
* 893 827
s 19069
= 7 19070
imp 19071 89
all 19072
imp 19073 89
* 1 19070
+ 19075 5
= 1309 19076
imp 19077 89
all 19078
imp 19079 89
imp 19080 89
imp 19074 19081
imp 19082 89
* 1355 794
s 19084
= 7 19085
imp 19086 89
all 19087
imp 19088 89
* 1 19085
+ 19090 5
= 142 19091
imp 19092 89
all 19093
imp 19094 89
imp 19095 89
imp 19089 19096
imp 19097 89
= 323 19070
imp 19099 89
all 19100
imp 19101 89
+ 19075 142
= 1309 19103
imp 19104 89
all 19105
imp 19106 89
imp 19107 89
imp 19102 19108
imp 19109 89
* 1355 1309
s 19111
= 2635 19112
imp 19113 89
all 19114
imp 19115 89
* 1 19112
+ 19117 285
= 1536 19118
imp 19119 89
all 19120
imp 19121 89
imp 19122 89
imp 19116 19123
imp 19124 89
= 7 19112
imp 19126 89
all 19127
imp 19128 89
+ 19117 5
= 1536 19130
imp 19131 89
all 19132
imp 19133 89
imp 19134 89
imp 19129 19135
imp 19136 89
imp 19137 12615
imp 19125 19138
* 3019 1536
s 19140
= 184 19141
imp 19142 89
all 19143
imp 19144 89
* 1 19141
+ 19146 17
= 2129 19147
imp 19148 89
all 19149
imp 19150 89
imp 19151 89
imp 19145 19152
imp 19153 89
= 7 19141
imp 19155 89
all 19156
imp 19157 89
+ 19146 5
= 2129 19159
imp 19160 89
all 19161
imp 19162 89
imp 19163 89
imp 19158 19164
imp 19165 89
imp 19166 119
imp 19154 19167
all 19168
* 412 2129
s 19170
= 184 19171
imp 19172 89
all 19173
imp 19174 89
* 1 19171
+ 19176 17
= 3051 19177
imp 19178 89
all 19179
imp 19180 89
imp 19181 89
imp 19175 19182
imp 19183 89
= 7 19171
imp 19185 89
all 19186
imp 19187 89
+ 19176 5
= 3051 19189
imp 19190 89
all 19191
imp 19192 89
imp 19193 89
imp 19188 19194
imp 19195 89
imp 19196 119
imp 19184 19197
all 19198
all 19199
= 2775 571
imp 19201 89
all 19202
imp 19203 89
imp 19204 89
imp 569 19205
imp 19206 89
= 2775 721
imp 19208 89
all 19209
imp 19210 89
imp 19211 89
imp 720 19212
imp 19213 89
imp 19214 119
imp 19207 19215
all 19216
all 19217
all 19218
spec 734 827 2906
spec 19219 794 19220
spec 19200 285 19221
spec 19169 127 19222
spec 19139 1 19223
mp 19110 19224 2906
mp 19083 19225 2906
subst 19098 127 1 19226 2906
intro 19227
* 6 1309
s 19229
= 184 19230
imp 19231 89
all 19232
imp 19233 89
* 1 19230
+ 19235 17
= 1536 19236
imp 19237 89
all 19238
imp 19239 89
imp 19240 89
imp 19234 19241
imp 19242 89
refl 285
law 19244
subst 4468 285 5 19068 19245
subst 19243 5 285 19246 2906
mp 19083 19228 19247
subst 19067 285 5 19068 19248
mp 18444 2906 19249
intro 19250
mp 18985 19052 19251
intro 19252
dne 19253
intro 19254
intro 19255
gen 19256
gen 19257
mp 18768 18984 19258
intro 19259
intro 19260
mp 18789 2906 2906
intro 19262
intro 19263
mp 18791 2906 19264
intro 19265
dne 19266
mp 18789 19261 19267
intro 19268
mp 18785 2906 2906
intro 19270
intro 19271
mp 18791 2906 19272
intro 19273
dne 19274
mp 18785 19269 19275
intro 19276
mp 18792 19277 2906
mp 18983 2906 19278
intro 19279
gen 19280
mp 18794 18976 19281
intro 19282
dne 19283
mp 18771 2906 19284
intro 19285
gen 19286
mp 18747 18764 19287
intro 19288
dne 19289
mp 18745 2906 19290
intro 19291
gen 19292
mp 18663 18734 19293
intro 19294
dne 19295
intro 19296
= 25 183
imp 19298 89
all 19299
imp 19300 89
imp 201 123
imp 19301 19302
spec 139 208 18918
spec 19303 17 19304
spec 117 1 2906
mp 117 19305 19306
mp 532 19307 2906
mp 393 19297 19308
intro 19309
intro 19310
gen 19311
mp 18682 18733 19312
mp 18666 18669 19313
intro 19314
intro 19315
intro 19316
gen 19317
gen 19318
gen 19319
gen 19320
mp 768 18657 19321
intro 19322
+ 579 5
= 19324 285
imp 19325 89
all 19326
imp 19327 89
imp 19328 89
imp 720 19329
imp 19330 89
+ 579 17
= 19332 285
imp 19333 89
all 19334
imp 19335 89
imp 19336 89
imp 569 19337
imp 19338 89
= 769 18772
imp 19340 89
all 19341
imp 19342 89
* 18772 1
+ 19344 127
= 19345 621
imp 19346 89
all 19347
imp 19348 89
imp 19349 89
imp 19343 19350
imp 19351 89
= 7 18772
imp 19353 89
all 19354
imp 19355 89
+ 19344 5
= 19357 621
imp 19358 89
all 19359
imp 19360 89
imp 19361 89
imp 19356 19362
imp 19363 89
imp 19364 1910
imp 19352 19365
* 18798 1
+ 19367 17
= 19368 628
imp 19369 89
all 19370
imp 19371 89
imp 19372 89
imp 18802 19373
imp 19374 89
= 7 18798
imp 19376 89
all 19377
imp 19378 89
+ 19367 5
= 19380 628
imp 19381 89
all 19382
imp 19383 89
imp 19384 89
imp 19379 19385
imp 19386 89
imp 19387 119
imp 19375 19388
all 19389
= 691 794
imp 19391 89
all 19392
imp 19393 89
imp 19394 89
imp 690 19395
imp 19396 89
= 418 794
imp 19398 89
all 19399
imp 19400 89
imp 19401 89
imp 416 19402
imp 19403 89
imp 19404 119
imp 19397 19405
all 19406
all 19407
spec 710 142 2906
spec 19408 270 19409
spec 19390 5 19410
spec 19366 1 19411
+ 18777 5
= 621 19413
imp 19414 89
all 19415
imp 19416 89
imp 19417 89
imp 19356 19418
imp 19419 89
imp 19420 19364
* 623 1
+ 19422 5
= 19423 628
imp 19424 89
all 19425
imp 19426 89
imp 19427 89
imp 627 19428
imp 19429 89
imp 637 19430
all 19431
= 794 277
imp 19433 89
all 19434
imp 19435 89
imp 19436 89
imp 275 19437
imp 19438 89
= 432 794
imp 19440 89
all 19441
imp 19442 89
imp 19443 89
imp 275 19444
imp 19445 89
imp 19439 19446
all 19447
all 19448
spec 715 142 2906
spec 19449 127 19450
spec 19432 17 19451
spec 19421 5 19452
mp 578 19453 2906
mp 19339 19412 19454
spec 19421 1 19452
mp 728 19456 2906
mp 19331 19455 19457
intro 19458
intro 19459
gen 19460
gen 19461
gen 19462
gen 19463
gen 19464
mp 735 19323 19465
intro 19466
mp 275 2906 2906
intro 19468
intro 19469
mp 283 2906 19470
intro 19471
dne 19472
mp 275 2906 19473
mp 281 2906 2906
intro 19475
intro 19476
mp 283 2906 19477
intro 19478
dne 19479
spec 19334 1 2906
* 537 5
+ 19482 17
= 19483 1
subst 4283 142 277 2906 4285
= 19483 42
= 579 570
spec 66 271 2906
spec 19487 1 19488
refl 432
law 19490
subst 19486 431 276 19489 19491
subst 19484 277 142 19485 19492
mp 433 19481 19493
intro 19494
mp 19336 2906 19495
intro 19496
gen 19497
mp 280 19480 19498
intro 19499
dne 19500
mp 436 19474 19501
intro 19502
intro 19503
gen 19504
gen 19505
gen 19506
gen 19507
mp 716 19467 19508
intro 19509
imp 677 89
all 19511
+ 672 17
= 673 19513
= 10966 6149
= 142 127
imp 19515 19516
spec 10971 17 10972
spec 19517 672 19518
+ 15695 142
= 19520 1
* 667 1
+ 19522 127
+ 15695 127
= 19523 19524
= 769 667
imp 19526 89
all 19527
imp 19528 89
= 323 893
imp 19530 89
all 19531
imp 19532 89
+ 967 127
= 19534 621
+ 19522 142
= 19536 621
imp 19537 219
imp 19535 19538
imp 19533 19539
= 2635 1355
imp 19541 89
all 19542
imp 19543 89
+ 1260 142
= 19545 628
* 893 1
+ 19547 285
= 19548 628
imp 19549 219
imp 19546 19550
imp 19544 19551
all 19552
= 3018 3019
imp 19554 89
all 19555
imp 19556 89
+ 1356 285
= 19558 794
* 1355 1
+ 19560 17
= 19561 794
imp 19562 219
imp 19559 19563
imp 19557 19564
all 19565
all 19566
= 323 3072
imp 19568 89
all 19569
imp 19570 89
+ 3020 127
= 19572 827
* 3019 1
+ 19574 17
= 19575 827
imp 19576 219
imp 19573 19577
imp 19571 19578
all 19579
all 19580
all 19581
all 10901
spec 685 285 2906
spec 19583 142 19584
spec 19582 17 19585
spec 19567 127 19586
spec 19553 1 19587
spec 19540 5 19588
mp 19529 19589 2906
mp 677 19590 2906
mp 674 19591 2906
mp 123 7220 19592
= 2635 893
imp 19594 89
all 19595
imp 19596 89
= 19520 621
= 19523 621
imp 19599 393
imp 19598 19600
imp 19597 19601
= 3018 1355
imp 19603 89
all 19604
imp 19605 89
+ 1260 285
= 19607 628
+ 19547 142
= 19609 628
imp 19610 219
imp 19608 19611
imp 19606 19612
all 19613
= 3071 3019
imp 19615 89
all 19616
imp 19617 89
+ 1356 621
= 19619 794
imp 19620 19563
imp 19618 19621
all 19622
all 19623
spec 19582 127 19585
spec 19624 17 19625
spec 19614 5 19626
spec 19602 1 19627
mp 671 19628 2906
mp 674 19629 2906
mp 677 19630 2906
mp 219 19593 19631
subst 1647 5 1 19632 4938
subst 2719 1 5 19633 7160
refl 19513
law 19635
subst 19525 5 1 19634 19636
= 1 19534
refl 676
law 19639
subst 19638 676 285 2906 19640
subst 4475 676 19513 19637 19641
subst 19521 285 19513 19642 2906
mp 19514 19519 19643
mp 15587 2906 19644
intro 19645
gen 19646
mp 19512 2906 19647
intro 19648
dne 19649
mp 37 2906 19650
intro 19651
gen 19652
mp 694 2906 19653
intro 19654
dne 19655
intro 19656
mp 702 2906 2906
intro 19658
intro 19659
mp 704 2906 19660
intro 19661
dne 19662
mp 702 19657 19663
intro 19664
mp 416 2906 2906
intro 19666
intro 19667
mp 704 2906 19668
intro 19669
dne 19670
mp 416 19665 19671
intro 19672
mp 705 19673 2906
intro 19674
mp 695 2906 2906
intro 19676
intro 19677
mp 697 2906 19678
intro 19679
dne 19680
mp 695 19675 19681
intro 19682
intro 13036
intro 19684
mp 697 2906 19685
intro 19686
dne 19687
mp 690 19683 19688
intro 19689
mp 698 19690 2906
intro 19691
intro 19692
gen 19693
gen 19694
gen 19695
gen 19696
mp 711 19510 19697
intro 19698
s 19520
+ 19700 1
= 19701 19520
imp 19702 89
all 19703
imp 19704 89
spec 196 673 2906
+ 19534 1
= 19707 19520
imp 19708 89
all 19709
imp 19710 89
= 19701 19534
imp 19712 89
all 19713
imp 19714 89
+ 16050 285
s 19716
+ 19717 1
* 893 17
+ 19719 142
= 19718 19720
imp 19721 89
all 19722
imp 19723 89
+ 19720 1
= 19725 5
imp 19726 89
all 19727
imp 19728 89
= 19718 5
imp 19730 89
all 19731
imp 19732 89
imp 19729 19733
imp 19724 19734
* 1355 142
+ 19736 621
s 19737
+ 19738 1
= 19739 17
imp 19740 89
all 19741
imp 19742 89
= 19739 5
imp 19744 89
all 19745
imp 19746 89
imp 123 19747
imp 19743 19748
all 19749
s 673
spec 140 19751 2906
spec 19750 676 19752
spec 19735 673 19753
+ 15695 667
+ 19755 1
= 19756 19534
imp 19757 89
all 19758
imp 19759 89
= 19701 19755
imp 19761 89
all 19762
imp 19763 89
+ 16050 893
= 19718 19765
imp 19766 89
all 19767
imp 19768 89
+ 19765 1
= 19770 5
imp 19771 89
all 19772
imp 19773 89
imp 19774 19733
imp 19769 19775
+ 672 322
spec 19750 19777 19752
spec 19776 676 19778
+ 15695 322
+ 19780 1
= 19781 19755
imp 19782 89
all 19783
imp 19784 89
= 19701 19780
imp 19786 89
all 19787
imp 19788 89
+ 16050 667
= 19718 19790
imp 19791 89
all 19792
imp 19793 89
+ 19790 1
= 19795 5
imp 19796 89
all 19797
imp 19798 89
imp 19799 19733
imp 19794 19800
+ 672 412
spec 19750 19802 19752
spec 19801 19777 19803
= 19751 19802
= 19700 1
imp 19806 19733
spec 125 19751 2906
spec 19807 19802 19808
= 1 19780
addS 672 127
law 19811
refl 19802
law 19813
subst 19810 19802 19751 19812 19814
mp 19805 19809 19815
mp 19789 19804 19816
+ 15695 1
= 19818 15695
imp 19819 89
all 19820
imp 19821 89
+ 16050 1
= 19823 16050
imp 19824 89
all 19825
imp 19826 89
+ 16050 5
= 19795 19828
imp 19829 89
all 19830
imp 19831 89
imp 11033 19832
imp 19827 19833
+ 19736 1
= 19835 19736
imp 19836 89
all 19837
imp 19838 89
+ 19736 17
+ 19840 1
+ 19736 5
= 19841 19842
imp 19843 89
all 19844
imp 19845 89
imp 123 19846
imp 19839 19847
all 19848
+ 17829 1
= 19850 127
imp 19851 89
all 19852
imp 19853 89
+ 17829 17
+ 19855 1
= 19856 150
imp 19857 89
all 19858
imp 19859 89
imp 123 19860
imp 19854 19861
all 19862
all 19863
spec 159 672 2906
spec 19864 672 19865
spec 19849 412 19866
spec 19834 322 19867
spec 107 672 2906
mp 19822 19868 19869
mp 671 19870 2906
mp 19785 19817 19871
mp 19764 19779 19872
+ 967 1
= 19874 19534
imp 19875 89
all 19876
imp 19877 89
= 19756 967
imp 19879 89
all 19880
imp 19881 89
= 19770 19719
imp 19883 89
all 19884
imp 19885 89
+ 19719 1
= 19887 5
imp 19888 89
all 19889
imp 19890 89
imp 19891 19774
imp 19886 19892
+ 19736 1355
+ 19894 1
= 19895 17
imp 19896 89
all 19897
imp 19898 89
= 19895 5
imp 19900 89
all 19901
imp 19902 89
imp 123 19903
imp 19899 19904
all 19905
spec 140 19777 2906
spec 19906 675 19907
spec 19893 676 19908
* 667 183
+ 19910 1
= 19911 967
imp 19912 89
all 19913
imp 19914 89
= 19756 19910
imp 19916 89
all 19917
imp 19918 89
* 893 412
= 19770 19920
imp 19921 89
all 19922
imp 19923 89
+ 19920 1
= 19925 5
imp 19926 89
all 19927
imp 19928 89
imp 19929 19774
imp 19924 19930
* 322 6
spec 19906 19932 19907
spec 19931 675 19933
= 19777 19932
= 19755 1
imp 19936 19774
spec 125 19777 2906
spec 19937 19932 19938
= 1 19910
mulS 322 5
law 19941
refl 19932
law 19943
subst 19940 19932 19777 19942 19944
mp 19935 19939 19945
mp 19919 19934 19946
= 19925 1260
imp 19948 89
all 19949
imp 19950 89
imp 9945 19951
imp 16049 19952
= 3071 1355
imp 19954 89
all 19955
imp 19956 89
* 1355 17
+ 19958 1
= 19959 1356
imp 19960 89
all 19961
imp 19962 89
imp 123 19963
imp 19957 19964
all 19965
= 3486 127
imp 19967 89
all 19968
imp 19969 89
* 3019 17
+ 19971 1
= 19972 163
imp 19973 89
all 19974
imp 19975 89
imp 123 19976
imp 19970 19977
all 19978
all 19979
spec 172 322 2906
spec 19980 322 19981
spec 19966 6 19982
spec 19953 1 19983
mp 16045 19984 16083
mp 201 19985 2906
mp 19915 19947 19986
mp 19882 19909 19987
= 676 676
spec 19876 17 2906
mp 19989 19990 19640
intro 19991
mp 19878 19988 19992
mp 19760 19873 19993
mp 19715 19754 19994
= 676 673
= 19534 1
imp 19997 19729
spec 125 676 2906
spec 19998 673 19999
= 1 19520
refl 673
law 20002
subst 20001 673 285 2906 20003
subst 19997 285 673 20004 2906
mp 19996 20000 20005
mp 19711 19995 20006
mp 19705 19706 20007
intro 20008
imp 219 89
spec 351 1 2906
spec 350 5 20011
mp 20010 20012 2906
mp 201 20009 20013
intro 20014
dne 20015
intro 20016
intro 20017
intro 20018
gen 20019
gen 20020
gen 20021
gen 20022
gen 20023
gen 20024
mp 686 19699 20025
intro 20026
+ 5 276
= 20028 142
spec 9914 276 2906
* 5 537
+ 17 20031
= 20032 1
spec 10455 276 10456
subst 20033 277 142 19485 20034
mp 20029 20030 20035
intro 20036
mp 9916 2906 20037
intro 20038
gen 20039
mp 280 19480 20040
intro 20041
dne 20042
intro 20043
gen 20044
gen 20045
gen 20046
gen 20047
mp 666 20027 20048
intro 20049
s 10925
* 20051 1
* 18772 17
s 20053
= 20052 20054
imp 20055 89
all 20056
imp 20057 89
imp 1863 20058
all 20059
imp 20060 89
all 20061
imp 219 481
imp 361 20063
all 20064
* 6 621
s 20066
* 20067 1
* 17437 17
s 20069
= 20068 20070
imp 20071 89
all 20072
imp 20073 89
imp 532 20074
all 20075
imp 20076 89
all 20077
imp 20078 89
imp 20065 20079
imp 473 20080
spec 551 17 2906
spec 20081 5 20082
mp 602 20083 2906
mp 609 20084 2906
+ 18777 127
= 5 20086
imp 20087 89
all 20088
imp 20089 89
imp 20090 89
imp 19343 20091
imp 20092 89
imp 803 18444
imp 787 20094
all 20095
all 20096
imp 20097 89
imp 20093 20098
imp 20099 89
imp 20100 89
all 20101
imp 20102 89
s 19482
* 536 285
+ 20105 17
* 20104 20106
+ 285 20107
= 20108 571
imp 20109 89
all 20110
imp 20111 89
imp 20112 89
imp 569 20113
imp 20114 89
* 18798 127
s 20116
* 5262 628
+ 20118 142
* 20117 20119
+ 628 20120
= 20121 630
imp 20122 89
all 20123
imp 20124 89
imp 20125 89
imp 627 20126
imp 20127 89
imp 637 20128
imp 620 20129
all 20130
all 20131
imp 20132 89
imp 20115 20133
imp 20134 89
s 431
* 270 142
+ 20137 5
* 20136 20138
+ 142 20139
spec 20101 20140 2906
= 25 536
imp 20142 89
all 20143
imp 20144 89
imp 136 17118
spec 190 5 2906
spec 20146 270 20147
= 143 536
imp 20149 89
all 20150
imp 20151 89
imp 7313 136
imp 10837 20153
imp 123 739
imp 1388 20155
all 20156
spec 140 5 2906
spec 20157 127 20158
spec 20154 270 20159
mp 9830 20160 2906
+ 17340 1
= 20162 536
imp 20163 89
all 20164
imp 20165 89
= 143 17340
imp 20167 89
all 20168
imp 20169 89
= 1403 5275
imp 20171 89
all 20172
imp 20173 89
+ 5275 1
= 20175 5
imp 20176 89
all 20177
imp 20178 89
imp 20179 7313
imp 20174 20180
imp 123 10845
imp 13266 20182
all 20183
spec 140 127 2906
spec 20184 16175 20185
spec 20181 270 20186
= 127 16175
spec 12616 16175 12617
= 1 17340
spec 56 127 2906
refl 16175
law 20192
subst 20190 16175 127 20191 20193
mp 20188 20189 20194
mp 20170 20187 20195
= 143 142
imp 20197 89
all 20198
imp 20199 89
= 20175 672
imp 20201 89
all 20202
imp 20203 89
imp 7313 20204
imp 10793 20205
= 328 667
imp 20207 89
all 20208
imp 20209 89
+ 6932 1
= 20211 967
imp 20212 89
all 20213
imp 20214 89
imp 123 20215
imp 20210 20216
all 20217
= 20211 163
imp 20219 89
all 20220
imp 20221 89
imp 123 20222
imp 602 20223
all 20224
all 20225
spec 172 51 2906
spec 20226 183 20227
spec 20218 127 20228
spec 20206 127 20229
spec 356 17 2906
mp 10789 20230 20231
spec 107 127 2906
mp 20200 20232 20233
mp 20166 20196 20234
mp 20152 20161 20235
mp 20145 20148 20236
mp 569 2906 20237
* 1 20138
+ 20239 142
* 20240 271
+ 20241 5
= 20140 20242
spec 20110 20240 2906
s 579
* 20245 20106
+ 285 20246
* 1 20106
+ 20248 285
* 20249 537
+ 20250 17
= 20247 20251
s 19344
* 5255 621
+ 20254 5
* 20253 20255
+ 621 20256
* 1 20255
+ 20258 621
* 20259 18772
+ 20260 5
= 20257 20261
all 20262
s 19367
* 5262 17
+ 20265 5
* 20264 20266
+ 17 20267
* 1 20266
+ 20269 17
* 20270 18798
+ 20271 5
= 20268 20272
all 20273
all 20274
spec 564 270 2906
spec 20275 142 20276
spec 20263 5 20277
spec 20252 1 20278
mp 20243 20244 20279
intro 20280
mp 20112 20238 20281
intro 20282
mp 20115 2906 20283
= 19422 20120
imp 20285 89
all 20286
imp 20287 89
* 17991 1
= 20289 5
imp 20290 89
all 20291
imp 20292 89
+ 794 5
= 20294 18028
imp 20295 89
all 20296
imp 20297 89
imp 20298 89
imp 18027 20299
imp 20300 89
imp 20293 20301
imp 18035 20302
+ 20254 127
* 20054 20304
= 184 18037
imp 20306 89
all 20307
imp 20308 89
+ 18042 17
= 827 20310
imp 20311 89
all 20312
imp 20313 89
imp 20314 89
imp 20309 20315
imp 20316 89
* 18037 1
= 20318 5
imp 20319 89
all 20320
imp 20321 89
+ 827 5
= 20323 20310
imp 20324 89
all 20325
imp 20326 89
imp 20327 89
imp 20309 20328
imp 20329 89
imp 20322 20330
imp 20317 20331
all 20332
= 184 18549
imp 20334 89
all 20335
imp 20336 89
+ 18554 17
= 1309 20338
imp 20339 89
all 20340
imp 20341 89
imp 20342 89
imp 20337 20343
imp 20344 89
* 18549 1
= 20346 5
imp 20347 89
all 20348
imp 20349 89
+ 1309 5
= 20351 20338
imp 20352 89
all 20353
imp 20354 89
imp 20355 89
imp 20337 20356
imp 20357 89
imp 20350 20358
imp 20345 20359
all 20360
all 20361
= 1536 571
imp 20363 89
all 20364
imp 20365 89
imp 20366 89
imp 569 20367
imp 20368 89
+ 1536 5
= 20370 571
imp 20371 89
all 20372
imp 20373 89
imp 20374 89
imp 569 20375
imp 20376 89
imp 583 20377
imp 20369 20378
all 20379
all 20380
all 20381
spec 597 621 2906
spec 20382 285 20383
spec 20362 5 20384
spec 20333 1 20385
spec 20303 20305 20386
mp 637 20387 2906
= 19422 20117
imp 20389 89
all 20390
imp 20391 89
* 893 628
s 20393
* 20394 142
s 20395
= 20289 20396
imp 20397 89
all 20398
imp 20399 89
* 20396 5
= 20289 20401
imp 20402 89
all 20403
imp 20404 89
imp 20400 20405
= 20318 17
imp 20407 89
all 20408
imp 20409 89
= 20318 69
imp 20411 89
all 20412
imp 20413 89
imp 20410 20414
all 20415
spec 381 20051 2906
spec 20416 20054 20417
spec 20406 20304 20418
* 6 628
s 20420
* 20421 1
= 20422 20396
imp 20423 89
all 20424
imp 20425 89
imp 10384 20426
spec 20427 5 2906
mp 620 20428 2906
mp 20392 20419 20429
mp 20288 20388 20430
intro 20431
intro 20432
gen 20433
gen 20434
mp 20132 20284 20435
intro 20436
mp 20135 20141 20437
intro 20438
mp 20103 2906 20439
intro 20440
gen 20441
mp 20062 20085 20442
intro 20443
dne 20444
intro 20445
intro 20446
intro 20447
gen 20448
gen 20449
gen 20450
gen 20451
mp 661 20050 20452
intro 20453
mp 569 2906 2906
intro 20455
intro 20456
mp 577 2906 20457
intro 20458
dne 20459
mp 569 2906 20460
mp 575 2906 2906
intro 20462
intro 20463
mp 577 2906 20464
intro 20465
dne 20466
= 7987 20086
imp 20468 89
all 20469
imp 20470 89
= 19344 17
imp 20472 89
all 20473
+ 628 127
+ 18803 142
= 20475 20476
imp 20477 89
all 20478
imp 20479 89
* 8 18772
+ 20481 127
= 7987 20482
spec 20478 8 2906
* 18 18798
+ 20485 142
= 6149 20486
* 5 18772
+ 20488 127
refl 621
law 20490
subst 2113 621 20489 2906 20491
* 17 18798
+ 20493 142
+ 20494 1
= 20495 20486
* 18798 5
= 1 20497
refl 19344
law 20499
subst 20498 19344 17 2906 20500
subst 1684 17 19344 20501 7185
+ 20494 20497
= 20503 1
* 1 5260
* 5 5260
+ 286 127
+ 20506 20507
+ 5 20508
+ 7423 20509
+ 20505 20510
+ 1 20511
= 1 20486
= 20486 1
+ 20506 286
+ 5 20515
+ 7423 20516
+ 20505 20517
+ 1 20518
+ 20519 127
* 5 5278
* 17 5278
+ 20522 11626
+ 17 20523
+ 1049 20524
+ 20521 20525
+ 5 20526
+ 20527 142
= 20528 1
+ 20518 127
+ 1 20530
+ 20526 142
+ 5 20532
= 20533 8
= 20532 1
+ 20517 127
+ 20505 20536
+ 20525 142
+ 20521 20538
+ 20521 1
= 20539 20540
= 20538 1
+ 20516 127
+ 7423 20543
+ 20524 142
+ 1049 20545
+ 1049 1
= 20546 20547
= 20545 1
+ 20515 127
+ 5 20550
+ 20523 142
+ 17 20552
= 20553 25
+ 20523 1
+ 11626 1
+ 20522 20556
= 20555 20557
* 127 5424
+ 20559 5
+ 20560 1
+ 20559 8
= 20561 20562
all 20563
spec 23 20506 2906
spec 20564 286 20565
spec 20558 127 20566
refl 20551
law 20568
subst 20554 20550 20508 20567 20569
+ 20524 1
+ 17 20555
= 20571 20572
+ 127 8
= 174 20574
all 20575
spec 23 5 2906
spec 20576 20515 20577
spec 20573 127 20578
subst 20549 20551 20509 20570 20579
refl 20544
law 20581
subst 20548 20543 20509 20580 20582
+ 20525 1
+ 1049 20571
= 20584 20585
+ 5456 5
+ 20587 1
+ 5456 8
= 20588 20589
all 20590
spec 23 7423 2906
spec 20591 20516 20592
spec 20586 127 20593
subst 20542 20544 20510 20583 20594
refl 20537
law 20596
subst 20541 20536 20510 20595 20597
+ 20526 1
+ 20521 20584
= 20599 20600
* 17 5424
+ 20602 5
+ 20603 1
+ 20602 8
= 20604 20605
all 20606
spec 23 20505 2906
spec 20607 20517 20608
spec 20601 127 20609
subst 20535 20537 20511 20598 20610
refl 20531
law 20612
subst 20534 20530 20511 20611 20613
+ 20527 1
+ 5 20599
= 20615 20616
spec 23 1 2906
spec 22 20518 20618
spec 20617 127 20619
subst 20529 20531 20512 20614 20620
= 20486 10966
= 20485 1
+ 51 5261
* 13 20624
+ 5278 621
+ 51 20626
* 12449 20627
= 20628 1
+ 20505 7423
+ 1 20630
+ 20631 20516
+ 20521 1049
+ 5 20633
+ 20634 20524
= 20635 1
+ 20630 20516
+ 1 20637
+ 20633 20524
+ 5 20639
= 20640 8
+ 20633 1
+ 20521 20547
= 20642 20643
spec 20607 7423 20608
spec 20644 20516 20645
refl 20638
law 20647
subst 20641 20637 20518 20646 20648
+ 20634 1
+ 5 20642
= 20650 20651
spec 22 20630 20618
spec 20652 20516 20653
subst 20636 20638 20519 20649 20654
* 1 20624
* 5 20624
+ 20656 20657
* 5 20627
* 17 20627
+ 20659 20660
= 20661 1
+ 20631 20657
+ 20634 20660
= 20664 20650
= 20660 1
* 5 51
* 5 5261
+ 20667 20668
* 17 20626
+ 9312 20670
= 20671 1
+ 5 20668
+ 17 20670
= 20674 25
+ 5278 1
* 17 20676
+ 20522 70
= 20677 20678
* 127 8
+ 163 370
= 20680 20681
all 20682
spec 74 5 2906
spec 20683 5260 20684
spec 20679 285 20685
refl 20673
law 20687
subst 20675 20668 20515 20686 20688
+ 1 20670
= 20671 20690
refl 20669
law 20692
subst 20691 20667 5 14972 20693
subst 20672 20673 20516 20689 20694
* 17 328
+ 9312 70
= 20696 20697
spec 20683 51 20684
spec 20698 5261 20699
subst 20666 20669 20516 20695 20700
refl 20663
law 20702
subst 20665 20657 20516 20701 20703
+ 1 20660
= 20661 20705
= 20659 1
* 1 5261
+ 52 20708
* 5 20626
+ 20667 20710
= 20711 1
+ 1 20708
+ 5 20710
= 20714 8
* 5 20676
+ 20521 59
= 20716 20717
spec 74 1 2906
spec 73 5260 20719
spec 20718 285 20720
refl 20713
law 20722
subst 20715 20708 20630 20721 20723
+ 1 20710
= 20711 20725
refl 20709
law 20727
subst 20726 52 1 7174 20728
subst 20712 20713 20631 20724 20729
* 5 328
+ 20667 59
= 20731 20732
spec 73 51 20719
spec 20733 5261 20734
subst 20707 20709 20631 20730 20735
refl 20658
law 20737
subst 20706 20656 20631 20736 20738
subst 20662 20663 20632 20704 20739
* 12449 1
+ 59 70
= 20741 20742
spec 80 1 2906
spec 79 5 20744
spec 20743 20624 20745
subst 20629 20658 20632 20740 20746
subst 20629 20632 20519 20655 20747
* 13 18772
* 12449 18798
= 20750 20741
= 18798 1
+ 5261 51
+ 20626 51
= 20754 1
+ 5260 5267
+ 5278 328
+ 51 20676
= 20757 20758
+ 5424 8
+ 5424 1
+ 5 20761
= 20760 20762
all 20763
spec 34 5260 2906
spec 20764 51 20765
spec 20759 285 20766
+ 5260 5306
+ 621 51
+ 5278 20769
= 20770 20676
spec 5272 51 5273
refl 20768
law 20773
subst 20771 5306 5267 20772 20774
+ 20626 1
+ 5278 1528
= 20776 20777
+ 5424 5
+ 20779 1
= 20780 20760
all 20781
spec 23 5260 2906
spec 20782 285 20783
spec 20778 51 20784
subst 20755 20768 20756 20775 20785
subst 20755 20756 20624 20767 20786
s 5261
= 1 20754
+ 5261 0
s 20790
+ 20626 0
s 20792
= 20793 208
add0 5261
law 20795
refl 20791
law 20797
subst 20794 20790 5261 20796 20798
addS 5261 0
law 20800
subst 20755 20791 20788 20799 20801
refl 20753
law 20803
subst 20789 20753 20788 20802 20804
= 18798 208
refl 18772
law 20807
subst 20806 5255 5261 5329 20808
subst 20752 20788 20753 20805 20809
subst 20752 20753 20624 20787 20810
refl 20749
law 20812
subst 20751 18772 20624 20811 20813
= 20485 18803
refl 20481
law 20816
subst 20815 8 13 12475 20817
subst 20623 20749 20625 20814 20818
subst 20623 20625 20519 20748 20819
refl 20482
law 20821
subst 20622 20481 20519 20820 20822
subst 20514 20520 20512 20621 20823
subst 20513 20482 20512 20824 20822
+ 20509 20631
+ 11626 142
+ 20522 20827
+ 17 20828
+ 20829 20634
= 20830 1
+ 7423 20508
+ 20505 20832
+ 1 20833
+ 5 20834
+ 1049 20828
+ 20521 20836
+ 5 20837
+ 17 20838
= 20839 1
+ 5 20833
+ 1 20841
+ 17 20837
+ 5 20843
= 20844 8
= 20843 1
+ 5 20832
+ 20505 20847
+ 17 20836
+ 20521 20849
= 20850 20540
+ 17 20547
+ 1049 25
= 20852 20853
+ 5 128
= 20574 20855
all 20856
spec 34 5 2906
spec 20857 7423 20858
spec 20854 20508 20859
refl 20848
law 20861
subst 20851 20847 20510 20860 20862
+ 17 20540
+ 20521 25
= 20864 20865
spec 20857 20505 20858
spec 20866 20832 20867
subst 20846 20848 20511 20863 20868
refl 20842
law 20870
subst 20845 20841 20511 20869 20871
spec 20857 1 20858
spec 32 20833 20873
subst 20840 20842 20512 20872 20874
+ 20508 20631
+ 5 20876
+ 20828 20634
+ 17 20878
= 20879 25
= 20878 1
+ 7423 20507
+ 20505 20882
+ 1 20883
+ 20506 20884
+ 1049 20827
+ 20521 20886
+ 5 20887
+ 20522 20888
= 20889 1
+ 20506 20883
+ 1 20891
+ 20522 20887
+ 5 20893
= 20894 8
= 20893 1
+ 20506 20882
+ 20505 20897
+ 20522 20886
+ 20521 20899
= 20900 20540
+ 20522 20547
+ 20522 1
+ 1049 20903
= 20902 20904
+ 20559 1
+ 5 20906
= 20562 20907
all 20908
spec 34 20506 2906
spec 20909 7423 20910
spec 20905 20507 20911
refl 20898
law 20913
subst 20901 20897 20832 20912 20914
+ 20522 20540
+ 20521 20903
= 20916 20917
spec 20909 20505 20910
spec 20918 20882 20919
subst 20896 20898 20833 20915 20920
refl 20892
law 20922
subst 20895 20891 20833 20921 20923
+ 20522 8
+ 5 20903
= 20925 20926
spec 20909 1 20910
spec 20927 20883 20928
subst 20890 20892 20834 20924 20929
+ 20507 20631
+ 20506 20931
+ 20827 20634
+ 20522 20933
= 20934 20903
= 20933 1
+ 7423 127
+ 20505 20937
+ 1 20938
+ 286 20939
+ 1049 142
+ 20521 20941
+ 5 20942
+ 11626 20943
= 20944 1
+ 286 20938
+ 1 20946
+ 11626 20942
+ 5 20948
= 20949 8
= 20948 1
+ 286 20937
+ 20505 20952
+ 11626 20941
+ 20521 20954
= 20955 20540
+ 11626 20547
+ 1049 20556
= 20957 20958
+ 6619 8
+ 6619 1
+ 5 20961
= 20960 20962
all 20963
spec 34 286 2906
spec 20964 7423 20965
spec 20959 127 20966
refl 20953
law 20968
subst 20956 20952 20882 20967 20969
+ 11626 20540
+ 20521 20556
= 20971 20972
spec 20964 20505 20965
spec 20973 20937 20974
subst 20951 20953 20883 20970 20975
refl 20947
law 20977
subst 20950 20946 20883 20976 20978
+ 11626 8
+ 5 20556
= 20980 20981
spec 20964 1 20965
spec 20982 20938 20983
subst 20945 20947 20884 20979 20984
+ 127 20631
+ 286 20986
+ 142 20634
+ 11626 20988
= 20989 20556
= 20988 1
+ 127 20630
+ 1 20992
+ 142 20633
+ 5 20994
= 20995 8
= 20994 1
+ 127 7423
+ 20505 20998
+ 142 1049
+ 20521 21000
= 21001 20540
spec 11634 7423 11635
refl 20999
law 21004
subst 21002 20998 20937 21003 21005
+ 142 20540
+ 20521 143
= 21007 21008
+ 285 8
+ 5 1403
= 21010 21011
all 21012
spec 34 127 2906
spec 21013 20505 21014
spec 21009 7423 21015
subst 20997 20999 20938 21006 21016
refl 20993
law 21018
subst 20996 20992 20938 21017 21019
spec 21013 1 21014
spec 15237 20630 21021
subst 20991 20993 20939 21020 21022
refl 20987
law 21024
subst 20990 20986 20939 21023 21025
+ 20827 1
+ 11626 143
= 21027 21028
+ 6619 5
+ 21030 1
= 21031 20960
all 21032
spec 23 286 2906
spec 21033 127 21034
spec 21029 20631 21035
subst 20936 20987 20940 21026 21036
subst 20936 20940 20884 20985 21037
refl 20932
law 21039
subst 20935 20931 20884 21038 21040
+ 20828 1
+ 20522 21027
= 21042 21043
spec 20564 20507 20565
spec 21044 20631 21045
subst 20881 20932 20885 21041 21046
subst 20881 20885 20834 20930 21047
refl 20877
law 21049
subst 20880 20876 20834 21048 21050
+ 20829 1
+ 17 21042
= 21052 21053
spec 20576 20508 20577
spec 21054 20631 21055
subst 20831 20877 20835 21051 21056
subst 20831 20835 20512 20875 21057
+ 20509 19344
+ 20829 20497
= 21060 21052
= 20497 1
* 20624 1
* 20627 5
= 21064 1
* 5261 1
+ 55 21066
* 20626 5
+ 251 21068
= 21069 1
+ 1 21066
+ 5 21068
= 21072 8
= 21068 1
+ 14526 1342
* 5278 5
+ 21076 9612
= 21077 1
+ 20505 1342
+ 20521 9612
= 21080 20540
= 1579 5299
spec 66 285 2906
spec 21082 1 21083
refl 21079
law 21085
subst 21081 1342 7423 21084 21086
= 21077 12765
= 21076 1
* 142 7423
* 285 1049
= 21091 1
* 7400 285
* 286 1
* 5 1342
= 21094 21095
spec 85 142 8783
spec 21096 285 21097
* 1006 285
* 1769 621
= 21100 5299
spec 14496 1 14497
refl 21099
law 21103
subst 21101 1006 7400 21102 21104
= 1 21100
spec 16296 1 16297
spec 8841 285 21107
subst 21106 21099 21090 21108 21104
subst 21092 21099 21093 21105 21109
subst 21092 21093 20505 21098 21110
* 285 9612
= 21112 1342
refl 14527
law 21114
subst 21113 1342 7423 21084 21115
* 5278 1
* 285 1579
= 21117 21118
spec 16296 285 16297
spec 21119 1 21120
subst 21089 14527 21090 21116 21121
subst 21089 21090 20505 21111 21122
refl 21075
law 21124
subst 21088 14526 20505 21123 21125
subst 21078 21079 20630 21087 21126
* 20626 1
+ 21117 1579
= 21128 21129
* 20779 1
* 5424 1
+ 21132 59
= 21131 21133
all 21134
spec 80 5260 2906
spec 21135 285 21136
spec 21130 1 21137
subst 21074 21075 20630 21127 21138
refl 21071
law 21140
subst 21073 21066 20630 21139 21141
+ 1 21068
= 21069 21143
refl 21067
law 21145
subst 21144 55 1 16566 21146
subst 21070 21071 20631 21142 21147
* 20627 1
+ 55 21128
= 21149 21150
spec 5293 5261 5294
spec 21151 1 21152
subst 21065 21067 20631 21148 21153
= 20497 64
subst 21155 18772 20624 20811 20500
subst 21062 21063 20631 21154 21156
refl 21059
law 21158
subst 21061 19344 20631 21157 21159
+ 1 20497
= 20503 21161
= 20494 1
= 20494 10966
= 20493 1
= 20493 70
refl 20488
law 21167
subst 21166 18772 20624 20811 21168
subst 21165 20657 20516 20701 21169
refl 20489
law 21171
subst 21164 20488 20516 21170 21172
subst 21163 20543 20509 20580 21173
+ 20489 19344
refl 21175
law 21176
subst 21162 20489 20509 21174 21177
subst 20504 21059 20826 21160 21178
subst 20504 20826 20512 21058 21179
subst 20504 20512 20482 20825 21180
subst 20496 19344 17 20502 21181
subst 20487 20489 621 20492 21182
mp 20483 20484 21183
intro 21184
mp 20480 2906 21185
intro 21186
gen 21187
mp 20474 2906 21188
intro 21189
dne 21190
mp 20471 2906 21191
intro 21192
gen 21193
mp 574 20467 21194
intro 21195
dne 21196
mp 588 20461 21197
intro 21198
intro 21199
intro 21200
gen 21201
gen 21202
gen 21203
gen 21204
gen 21205
mp 598 20454 21206
intro 21207
* 770 1896
+ 127 21209
= 21210 1
* 127 127
* 17 21212
* 1 21213
+ 17 2023
+ 5 21215
+ 21214 21216
+ 8772 21217
+ 8763 21218
+ 64 21219
* 5 1896
+ 21221 127
* 21222 322
+ 21223 17
= 1 21224
= 21224 1
+ 21214 21215
+ 8772 21227
+ 8763 21228
+ 64 21229
+ 21230 5
* 5 2018
* 142 142
* 127 21233
* 5 21234
+ 127 8774
+ 21235 21236
+ 8775 21237
+ 21232 21238
+ 8779 21239
+ 21240 17
= 21241 1
+ 21229 5
+ 64 21243
+ 21239 17
+ 8779 21245
+ 8779 1
= 21246 21247
= 21245 1
+ 21228 5
+ 8763 21250
+ 21238 17
+ 21232 21252
+ 21232 1
= 21253 21254
= 21252 1
+ 21227 5
+ 8772 21257
+ 21237 17
+ 8775 21259
+ 8775 1
= 21260 21261
= 21259 1
+ 21215 5
+ 21214 21264
+ 21236 17
+ 21235 21266
+ 21235 1
= 21267 21268
= 21266 1
+ 5 2023
+ 17 21271
+ 127 25
+ 17 128
= 21273 21274
spec 15238 5 15239
spec 21275 2023 21276
+ 2023 5
+ 17 21278
+ 8774 17
+ 127 21280
= 21281 128
+ 8774 1
+ 1 8774
= 21283 21284
spec 15 2023 2906
spec 21285 5 21286
refl 21279
law 21288
subst 21282 21278 21271 21287 21289
+ 21236 1
+ 127 21283
= 21291 21292
spec 15252 2023 15253
spec 21293 5 21294
subst 21270 21279 21272 21290 21295
subst 21270 21272 21216 21277 21296
refl 21265
law 21298
subst 21269 21264 21216 21297 21299
+ 21237 1
+ 21235 21291
= 21301 21302
* 285 285
* 142 21304
* 17 21305
+ 21306 5
+ 21307 1
+ 21306 8
= 21308 21309
all 21310
spec 23 21214 2906
spec 21311 21215 21312
spec 21303 5 21313
subst 21263 21265 21217 21300 21314
refl 21258
law 21316
subst 21262 21257 21217 21315 21317
+ 21238 1
+ 8775 21301
= 21319 21320
* 17 5260
+ 21322 5
+ 21323 1
+ 21322 8
= 21324 21325
all 21326
spec 23 8772 2906
spec 21327 21227 21328
spec 21321 5 21329
subst 21256 21258 21218 21318 21330
refl 21251
law 21332
subst 21255 21250 21218 21331 21333
+ 21239 1
+ 21232 21319
= 21335 21336
* 17 901
+ 21338 5
+ 21339 1
+ 21338 8
= 21340 21341
all 21342
spec 23 8763 2906
spec 21343 21228 21344
spec 21337 5 21345
subst 21249 21251 21219 21334 21346
refl 21244
law 21348
subst 21248 21243 21219 21347 21349
+ 21240 1
+ 8779 21335
= 21351 21352
+ 21278 1
+ 2023 8
= 21354 21355
all 21356
spec 23 64 2906
spec 21357 21229 21358
spec 21353 5 21359
subst 21242 21244 21220 21350 21360
= 21224 42
= 21223 1
+ 8772 17
+ 64 21364
* 21365 15205
+ 8775 127
+ 8779 21367
* 21368 5265
= 21369 1
+ 64 8763
+ 21371 21228
+ 8779 21232
+ 21373 1
+ 8779 21254
= 21374 21375
spec 21357 8763 21358
spec 21376 21228 21377
* 64 15205
* 21364 15205
+ 21379 21380
* 8779 5265
* 21367 5265
+ 21382 21383
= 21384 1
+ 21371 21380
+ 21373 21383
= 21387 21374
= 21383 1
+ 8772 21214
+ 21390 21215
+ 8775 21235
+ 21392 1
+ 8775 21268
= 21393 21394
spec 21327 21214 21328
spec 21395 21215 21396
* 8772 15205
* 17 15205
+ 21398 21399
* 8775 5265
* 127 5265
+ 21401 21402
= 21403 1
+ 21390 21399
+ 21392 21402
= 21406 21393
= 21402 1
+ 9312 2023
* 127 51
+ 21410 8774
= 21411 21284
refl 21409
law 21413
subst 21412 9312 17 9313 21414
* 127 328
+ 21410 370
= 21416 21417
* 142 8
+ 1801 1006
= 21419 21420
all 21421
spec 74 17 2906
spec 21422 51 21423
spec 21418 127 21424
subst 21408 21409 21215 21415 21425
refl 21405
law 21427
subst 21407 21399 21215 21426 21428
+ 1 21402
= 21403 21430
= 21401 1
* 8772 51
* 8772 127
+ 21433 21434
* 8775 51
* 8775 142
+ 21436 21437
= 21438 1
+ 8772 21434
+ 8775 21437
= 21441 21261
= 21437 1
* 2023 127
* 1 21444
* 8774 142
* 5 21446
= 21447 59
spec 9781 127 9782
refl 21445
law 21450
subst 21448 21444 21213 21449 21451
* 8775 1
* 5 9779
= 21453 21454
spec 85 2023 8783
spec 21455 127 21456
subst 21443 21445 21214 21452 21457
refl 21440
law 21459
subst 21442 21434 21214 21458 21460
+ 1 21437
= 21438 21462
spec 53 8772 2906
refl 21435
law 21465
subst 21463 21433 8772 21464 21466
subst 21439 21440 21390 21461 21467
* 8775 328
+ 21436 21453
= 21469 21470
* 21322 8
* 21322 5
* 21322 1
+ 21473 21474
= 21472 21475
all 21476
spec 74 8772 2906
spec 21477 51 21478
spec 21471 127 21479
subst 21432 21435 21390 21468 21480
refl 21400
law 21482
subst 21431 21398 21390 21481 21483
subst 21404 21405 21391 21429 21484
* 21367 1
+ 21453 370
= 21486 21487
* 21323 1
+ 21474 59
= 21489 21490
all 21491
spec 80 8772 2906
spec 21492 17 21493
spec 21488 15205 21494
subst 21389 21400 21391 21485 21495
subst 21389 21391 21228 21397 21496
refl 21386
law 21498
subst 21388 21380 21228 21497 21499
+ 1 21383
= 21384 21501
= 21382 1
* 64 51
* 64 127
+ 21504 21505
* 8779 51
* 8779 142
+ 21507 21508
= 21509 1
+ 64 21505
+ 8779 21508
= 21512 21247
spec 8782 127 8784
refl 21511
law 21515
subst 21513 21505 8763 21514 21516
+ 1 21508
= 21509 21518
spec 53 64 2906
refl 21506
law 21521
subst 21519 21504 64 21520 21522
subst 21510 21511 21371 21517 21523
* 8779 328
+ 21507 8780
= 21525 21526
* 2023 8
* 2023 5
+ 21529 9747
= 21528 21530
all 21531
spec 74 64 2906
spec 21532 51 21533
spec 21527 127 21534
subst 21503 21506 21371 21524 21535
refl 21381
law 21537
subst 21502 21379 21371 21536 21538
subst 21385 21386 21372 21500 21539
* 21368 1
+ 8780 21486
= 21541 21542
* 21278 1
+ 9747 59
= 21544 21545
all 21546
spec 80 64 2906
spec 21547 21364 21548
spec 21543 15205 21549
subst 21370 21381 21372 21540 21550
subst 21370 21372 21230 21378 21551
* 21365 412
* 21368 322
= 21554 21541
= 322 1
spec 11634 51 11635
= 1 5302
= 5302 1
= 5310 208
refl 6159
law 21561
subst 21560 6158 127 10334 21562
addS 127 0
law 21564
subst 21559 6159 412 21563 21565
refl 6153
law 21567
subst 21558 6153 412 21566 21568
subst 21556 6153 15205 21557 21569
refl 21553
law 21571
subst 21555 412 15205 21570 21572
* 1 322
= 21223 21574
= 21222 1
+ 64 8772
+ 21577 17
+ 8779 8775
+ 21579 1
+ 8779 21261
= 21580 21581
spec 21357 8772 21358
spec 21582 17 21583
= 21222 6149
= 21221 1
* 1 21271
* 5 25
+ 8779 59
= 21588 21589
spec 73 5 20719
spec 21590 2023 21591
= 21221 59
= 1896 1
= 1896 42
refl 554
law 21596
subst 21595 462 2023 8817 21597
subst 21594 21278 21271 21287 21598
refl 557
law 21600
subst 21593 554 21271 21599 21601
subst 21586 21587 21577 21592 21602
refl 558
law 21604
subst 21585 557 21577 21603 21605
subst 21576 21578 21365 21584 21606
refl 559
law 21608
subst 21575 558 21365 21607 21609
subst 21363 21553 21366 21573 21610
subst 21363 21366 21230 21552 21611
refl 560
law 21613
subst 21362 559 21230 21612 21614
subst 21226 21231 21220 21361 21615
subst 21225 560 21220 21616 21614
+ 21214 21271
+ 8772 21618
+ 8763 21619
+ 64 21620
+ 17 21621
+ 17 8774
+ 21235 21623
+ 8775 21624
+ 21232 21625
+ 8779 21626
+ 127 21627
= 21628 1
+ 17 21620
+ 64 21630
+ 127 21626
+ 8779 21632
= 21633 21247
= 21632 1
+ 17 21619
+ 8763 21636
+ 127 21625
+ 21232 21638
= 21639 21254
= 21638 1
+ 17 21618
+ 8772 21642
+ 127 21624
+ 8775 21644
= 21645 21261
= 21644 1
+ 21214 21272
+ 127 21623
+ 21235 21649
= 21650 21268
refl 21648
law 21652
subst 21651 21272 21216 21277 21653
+ 127 21268
+ 21235 128
= 21655 21656
spec 15238 21214 15239
spec 21657 21271 21658
subst 21647 21648 21217 21654 21659
refl 21643
law 21661
subst 21646 21642 21217 21660 21662
+ 127 21261
+ 8775 128
= 21664 21665
spec 15238 8772 15239
spec 21666 21618 21667
subst 21641 21643 21218 21663 21668
refl 21637
law 21670
subst 21640 21636 21218 21669 21671
+ 127 21254
+ 21232 128
= 21673 21674
spec 15238 8763 15239
spec 21675 21619 21676
subst 21635 21637 21219 21672 21677
refl 21631
law 21679
subst 21634 21630 21219 21678 21680
+ 127 21247
+ 8779 128
= 21682 21683
spec 15238 64 15239
spec 21684 21620 21685
subst 21629 21631 21220 21681 21686
= 21210 128
= 21209 1
+ 1 1150
+ 51 21690
* 21691 21271
+ 5 8822
+ 51 21693
* 21694 21623
= 21695 1
+ 8763 21390
+ 64 21697
+ 21271 21698
+ 21232 21392
+ 8779 21700
+ 21623 21701
= 21702 1
+ 21214 2023
+ 8772 21704
+ 8763 21705
+ 64 21706
+ 5 21707
+ 21235 8774
+ 8775 21709
+ 21232 21710
+ 8779 21711
+ 17 21712
= 21713 1
+ 5 21706
+ 64 21715
+ 17 21711
+ 8779 21717
= 21718 21247
= 21717 1
+ 5 21705
+ 8763 21721
+ 17 21710
+ 21232 21723
= 21724 21254
= 21723 1
+ 5 21704
+ 8772 21727
+ 17 21709
+ 8775 21729
= 21730 21261
+ 17 21268
+ 21235 25
= 21732 21733
spec 20857 21214 20858
spec 21734 2023 21735
refl 21728
law 21737
subst 21731 21727 21618 21736 21738
+ 17 21261
+ 8775 25
= 21740 21741
spec 20857 8772 20858
spec 21742 21704 21743
subst 21726 21728 21619 21739 21744
refl 21722
law 21746
subst 21725 21721 21619 21745 21747
+ 17 21254
+ 21232 25
= 21749 21750
spec 20857 8763 20858
spec 21751 21705 21752
subst 21720 21722 21620 21748 21753
refl 21716
law 21755
subst 21719 21715 21620 21754 21756
+ 17 21247
+ 8779 25
= 21758 21759
spec 20857 64 20858
spec 21760 21706 21761
subst 21714 21716 21621 21757 21762
+ 2023 21698
+ 5 21764
+ 8774 21701
+ 17 21766
= 21767 25
= 21766 1
+ 2023 21697
+ 64 21770
+ 8774 21700
+ 8779 21772
= 21773 21247
= 21772 1
+ 2023 21390
+ 8763 21776
+ 8774 21392
+ 21232 21778
= 21779 21254
= 21778 1
+ 2023 21214
+ 8772 21782
+ 8774 21235
+ 8775 21784
= 21785 21261
spec 21285 21214 21286
refl 21783
law 21788
subst 21786 21782 21704 21787 21789
+ 8774 21261
+ 8775 21283
= 21791 21792
+ 5260 8
+ 5260 1
+ 5 21795
= 21794 21796
all 21797
spec 34 2023 2906
spec 21798 8772 21799
spec 21793 21214 21800
subst 21781 21783 21705 21790 21801
refl 21777
law 21803
subst 21780 21776 21705 21802 21804
+ 8774 21254
+ 21232 21283
= 21806 21807
spec 21798 8763 21799
spec 21808 21390 21809
subst 21775 21777 21706 21805 21810
refl 21771
law 21812
subst 21774 21770 21706 21811 21813
+ 8774 21247
+ 8779 21283
= 21815 21816
spec 21798 64 21799
spec 21817 21697 21818
subst 21769 21771 21707 21814 21819
refl 21765
law 21821
subst 21768 21764 21707 21820 21822
+ 21623 1
+ 17 21283
= 21824 21825
spec 20576 2023 20577
spec 21826 21698 21827
subst 21703 21765 21708 21823 21828
subst 21703 21708 21621 21763 21829
* 51 21271
* 21690 21271
+ 21831 21832
* 51 21623
* 21693 21623
+ 21834 21835
= 21836 1
+ 21271 21832
+ 21623 21835
= 21839 21824
= 21835 1
+ 8763 21214
+ 21577 21842
+ 21232 21235
+ 21579 21844
= 21845 1
+ 8772 21842
+ 64 21847
+ 8775 21844
+ 8779 21849
= 21850 21247
+ 8775 21254
+ 21232 21261
= 21852 21853
+ 21322 1
+ 5 21855
= 21325 21856
all 21857
spec 34 8772 2906
spec 21858 8763 21859
spec 21854 21214 21860
refl 21848
law 21862
subst 21851 21847 21697 21861 21863
spec 21582 21842 21583
subst 21846 21848 21698 21864 21865
* 1150 21271
+ 21587 21867
* 5 21623
* 8822 21623
+ 21869 21870
= 21871 1
+ 21577 21867
+ 21579 21870
= 21874 21580
= 21870 1
* 1150 5
* 1150 2023
+ 21877 21878
* 8822 17
* 8822 8774
+ 21880 21881
= 21882 1
+ 8763 21878
+ 21232 21881
= 21885 21254
= 21881 1
* 127 2023
* 1 21888
* 142 8774
* 5 21890
= 21891 59
= 21890 1
* 462 127
* 1895 142
= 21895 7400
refl 21894
law 21897
subst 21896 462 2023 8817 21898
= 1 21895
* 142 370
= 9728 21901
spec 8842 17 8843
spec 21902 127 21903
subst 21900 21894 21888 21904 21898
subst 21893 21894 21444 21899 21905
subst 21893 21444 21213 21449 21906
refl 21889
law 21908
subst 21892 21888 21213 21907 21909
spec 8825 2023 8826
subst 21887 21889 21214 21910 21911
refl 21884
law 21913
subst 21886 21878 21214 21912 21914
+ 1 21881
= 21882 21916
= 21880 1
* 5 161
= 21919 59
refl 7780
law 21921
subst 21920 163 2547 14508 21922
spec 8825 5 8826
subst 21918 7780 8763 21923 21924
refl 21879
law 21926
subst 21917 21877 8763 21925 21927
subst 21883 21884 21842 21915 21928
* 8822 25
+ 21880 8823
= 21930 21931
* 2013 8
* 2013 5
* 2013 1
+ 21934 21935
= 21933 21936
all 21937
spec 74 1150 2906
spec 21938 5 21939
spec 21932 2023 21940
subst 21876 21879 21842 21929 21941
refl 21873
law 21943
subst 21875 21867 21842 21942 21944
+ 1 21870
= 21871 21946
refl 21868
law 21948
subst 21947 21587 21577 21592 21949
subst 21872 21873 21843 21945 21950
* 21693 1
+ 59 8823
= 21952 21953
spec 79 1150 20744
spec 21954 21271 21955
subst 21841 21868 21843 21951 21956
subst 21841 21843 21698 21866 21957
refl 21838
law 21959
subst 21840 21832 21698 21958 21960
+ 1 21835
= 21836 21962
= 21834 1
* 51 2023
+ 251 21965
* 51 8774
+ 6932 21967
= 21968 1
+ 5 21965
+ 17 21967
= 21971 25
spec 56 2023 2906
refl 21970
law 21974
subst 21972 21965 2023 21973 21975
+ 1 21967
= 21968 21977
spec 56 5 2906
refl 21966
law 21980
subst 21978 251 5 21979 21981
subst 21969 21970 21271 21976 21982
* 51 25
+ 6932 55
= 21984 21985
* 51 8
+ 251 55
= 21987 21988
all 21989
spec 74 51 2906
spec 21990 5 21991
spec 21986 2023 21992
subst 21964 21966 21271 21983 21993
refl 21833
law 21995
subst 21963 21831 21271 21994 21996
subst 21837 21838 21699 21961 21997
* 21694 1
+ 55 21952
= 21999 22000
spec 5293 21690 5294
spec 22001 21271 22002
subst 21696 21833 21699 21998 22003
subst 21696 21699 21621 21830 22004
* 21691 554
* 21694 1896
= 22007 21999
refl 22006
law 22009
subst 22008 554 21271 21599 22010
* 1 1896
= 21209 22012
= 770 1
+ 21690 51
+ 21693 51
= 22016 1
+ 51 1150
+ 1 22018
+ 5 328
+ 51 8
= 22020 22021
spec 34 1 2906
spec 33 51 22023
spec 22022 1150 22024
+ 1150 51
+ 1 22026
+ 8822 51
+ 5 22028
= 22029 8
+ 8822 1
+ 1 8822
= 22031 22032
spec 15 1150 2906
spec 22033 51 22034
refl 22027
law 22036
subst 22030 22026 22018 22035 22037
+ 21693 1
+ 5 22031
= 22039 22040
spec 22 1150 20618
spec 22041 51 22042
subst 22017 22027 22019 22038 22043
subst 22017 22019 21691 22025 22044
s 21690
= 1 22016
+ 21690 0
s 22048
+ 21693 0
s 22050
= 22051 208
add0 21690
law 22053
refl 22049
law 22055
subst 22052 22048 21690 22054 22056
addS 21690 0
law 22058
subst 22017 22049 22046 22057 22059
refl 22015
law 22061
subst 22047 22015 22046 22060 22062
= 770 208
= 672 1
* 15205 1
* 5265 5
= 22067 1
+ 55 370
+ 251 1801
= 22070 1
+ 1 370
+ 5 1801
= 22073 8
refl 22072
law 22075
subst 22074 370 1150 8831 22076
+ 1 1801
= 22070 22078
refl 22069
law 22080
subst 22079 55 1 16566 22081
subst 22071 22072 21690 22077 22082
* 5265 1
+ 55 1006
= 22084 22085
spec 5293 127 5294
spec 22086 1 22087
subst 22068 22069 21690 22083 22088
= 672 64
refl 417
law 22091
subst 22090 412 15205 21570 22092
subst 22065 22066 21690 22089 22093
refl 553
law 22095
subst 22064 417 21690 22094 22096
subst 22014 22046 22015 22063 22097
subst 22014 22015 21691 22045 22098
refl 555
law 22100
subst 22013 553 21691 22099 22101
subst 21689 22006 21692 22011 22102
subst 21689 21692 21621 22005 22103
refl 556
law 22105
subst 21688 555 21621 22104 22106
subst 21211 21622 21220 21687 22107
subst 21211 21220 560 21617 22108
gen 22109
gen 22110
gen 22111
gen 22112
mp 565 21208 22113
intro 22114
imp 532 20058
all 22116
imp 22117 89
all 22118
imp 22119 89
imp 219 22120
all 22121
spec 22121 1 2906
mp 107 22123 16731
intro 22124
imp 416 20058
all 22126
imp 22127 89
all 22128
imp 22129 89
imp 349 22130
imp 22121 22131
all 22132
imp 16489 543
all 22134
imp 22135 89
all 22136
imp 22137 89
imp 112 22138
ind 22121
s 10859
* 22141 1
* 271 0
s 22143
= 22142 22144
imp 22145 89
all 22146
imp 22147 89
imp 16489 22148
all 22149
spec 22136 0 2906
mp 22150 22151 16504
intro 22152
intro 22153
mp 22139 22140 22154
spec 19303 5 19304
mp 117 22156 19306
mp 349 22157 2906
mp 219 2906 22158
* 18798 17
s 22160
= 20068 22161
imp 22162 89
all 22163
imp 22164 89
imp 9929 22165
all 22166
imp 22167 89
all 22168
imp 22169 89
* 493 5
= 22171 20253
imp 22172 89
all 22173
imp 22174 89
imp 22175 89
all 22176
* 623 5
= 22178 20264
imp 22179 89
all 22180
imp 22181 89
imp 22182 89
all 22183
imp 22184 89
imp 1863 22185
imp 20200 22186
imp 18797 22187
imp 4211 22188
imp 10849 4467
imp 361 22190
all 22191
* 789 5
s 20289
= 22193 22194
imp 22195 89
all 22196
imp 22197 89
imp 22198 89
all 22199
imp 22200 89
imp 349 22201
imp 9916 22202
imp 22192 22203
imp 10024 22204
all 22205
imp 477 2112
imp 361 22207
all 22208
* 822 5
* 18111 1
s 22211
= 22210 22212
imp 22213 89
all 22214
imp 22215 89
imp 22216 89
all 22217
imp 22218 89
imp 349 22219
imp 488 22220
imp 22209 22221
imp 5846 22222
all 22223
all 22224
spec 509 127 2906
spec 22225 17 22226
spec 22206 17 22227
spec 22189 5 22228
mp 473 22229 2906
mp 484 22230 2906
spec 107 17 2906
mp 9814 22231 22232
mp 844 22233 2906
* 20394 17
s 22235
= 20422 22236
imp 22237 89
all 22238
imp 22239 89
imp 13020 22240
all 22241
imp 22242 89
all 22243
imp 22244 89
= 7 893
imp 22246 89
all 22247
imp 22248 89
* 19054 1
* 19085 17
s 22251
= 22250 22252
imp 22253 89
all 22254
imp 22255 89
imp 22249 22256
all 22257
imp 22258 89
all 22259
imp 22260 89
* 142 22236
+ 22262 17
* 20394 22263
s 22264
= 20422 22265
imp 22266 89
all 22267
imp 22268 89
imp 13020 22269
all 22270
* 17 20253
+ 22272 1
spec 22259 22273 2906
* 822 1
= 22275 5
imp 22276 89
all 22277
imp 22278 89
s 20497
* 20117 22280
* 127 22280
+ 22282 5
* 18798 22283
s 22284
= 1 22265
* 20394 1
s 22287
* 142 22288
+ 22289 1
* 20394 22290
s 22291
* 20396 22288
= 22292 22293
* 19085 1
s 22295
* 5 22296
+ 22297 1
* 19085 22298
s 22299
* 19085 5
s 22301
* 22302 22296
= 22300 22303
all 22304
spec 520 18798 2906
spec 22305 127 22306
spec 22294 5 22307
refl 22285
law 22309
subst 22286 22285 22281 22308 22310
imp 4339 89
* 20396 22236
= 20422 22313
imp 22314 89
all 22315
imp 22316 89
* 19085 285
s 22318
= 22275 22319
imp 22320 89
all 22321
imp 22322 89
* 22319 5
= 22275 22324
imp 22325 89
all 22326
imp 22327 89
imp 22323 22328
= 20346 17
imp 22330 89
all 22331
imp 22332 89
= 20346 69
imp 22334 89
all 22335
imp 22336 89
imp 22333 22337
all 22338
* 208 621
s 22340
spec 381 22341 2906
spec 22339 20117 22342
spec 22329 22280 22343
= 22250 22319
imp 22345 89
all 22346
imp 22347 89
imp 10384 22348
spec 22349 1 2906
spec 225 1 2906
spec 224 142 22351
spec 246 142 9930
mp 13020 22353 2906
mp 13233 22352 22354
mp 22312 22355 2906
mp 1904 22350 22356
mp 20426 22344 22357
mp 22317 2906 22358
intro 22359
* 19085 127
s 22361
* 22319 22362
= 22250 22363
imp 22364 89
all 22365
imp 22366 89
subst 2719 1 142 2906 7160
* 893 794
s 22369
* 22370 1
= 22371 5
imp 22372 89
all 22373
imp 22374 89
* 22280 20117
= 1 22313
* 20396 1
* 1 20396
= 22378 22379
spec 66 20117 2906
spec 22380 22280 22381
refl 22281
law 22383
subst 22377 22281 22376 22382 22384
* 18081 1
= 22386 22236
imp 22387 89
all 22388
imp 22389 89
= 22371 22362
imp 22391 89
all 22392
imp 22393 89
* 22362 5
= 22371 22395
imp 22396 89
all 22397
imp 22398 89
imp 22394 22399
* 1355 827
s 22401
* 22402 1
= 22403 17
imp 22404 89
all 22405
imp 22406 89
= 22403 69
imp 22408 89
all 22409
imp 22410 89
imp 22407 22411
all 22412
spec 381 18052 2906
spec 22413 22280 22414
spec 22400 20117 22415
* 18052 17
= 22417 22280
spec 22388 17 2906
mp 22418 22419 2906
intro 22420
mp 22390 22416 22421
subst 22375 22376 22281 22385 22422
subst 22367 142 1 22368 22423
mp 22317 2906 22424
intro 22425
mp 22312 22360 22426
intro 22427
dne 22428
subst 22279 22281 22285 22311 22429
intro 22430
gen 22431
mp 22271 22274 22432
intro 22433
mp 22261 2906 22434
intro 22435
gen 22436
mp 22174 2906 22437
intro 22438
dne 22439
mp 22245 2906 22440
intro 22441
gen 22442
mp 22177 22234 22443
intro 22444
dne 22445
mp 22170 2906 22446
intro 22447
gen 22448
mp 22119 22159 22449
intro 22450
dne 22451
intro 22452
intro 22453
gen 22454
mp 22133 22155 22455
mp 22122 22125 22456
intro 22457
intro 22458
gen 22459
gen 22460
mp 552 22115 22461
intro 22462
s 163
* 17 22464
+ 22465 5
* 127 22466
s 22467
= 22468 1
* 17 17
* 5 22470
* 1 22471
+ 1438 8779
+ 22472 22473
+ 51 22474
s 462
* 22476 22464
= 1 22477
= 22477 1
+ 51 8779
+ 51 1438
* 22480 22481
+ 51 2023
+ 51 2547
* 22483 22484
= 22485 1
+ 22472 8779
+ 22481 22487
* 5 21213
+ 22489 2023
+ 22484 22490
= 22491 1
+ 1438 22487
+ 51 22493
+ 2547 22490
+ 51 22495
= 22496 328
+ 22489 1
+ 2547 22498
+ 2547 1
+ 22489 22500
= 22499 22501
+ 2018 8
+ 2018 1
+ 5 22504
= 22503 22505
all 22506
spec 34 1438 2906
spec 22507 22472 22508
spec 22502 8779 22509
refl 22494
law 22511
subst 22497 22493 22474 22510 22512
+ 22484 1
+ 51 22500
= 22514 22515
+ 5289 1
= 22517 22021
all 22518
spec 23 51 2906
spec 22519 1438 22520
spec 22516 22487 22521
subst 22492 22494 22475 22513 22522
* 51 22481
* 8779 22481
+ 22524 22525
* 51 22484
* 2023 22484
+ 22527 22528
= 22529 1
+ 22481 22525
+ 22484 22528
= 22532 22514
= 22528 1
+ 8779 22472
+ 2023 1
+ 1 2023
= 22536 22537
spec 15 8779 2906
spec 22538 22472 22539
* 8779 1438
+ 21507 22541
* 2023 51
* 2023 2547
+ 22543 22544
= 22545 1
+ 8779 22541
+ 2023 22544
= 22548 22536
= 22544 1
* 1 22470
* 5 22551
* 5 21212
* 17 22553
= 22554 1
* 64 22470
spec 8782 22470 8784
* 59 22470
* 69 21212
* 1 21212
= 22559 22560
refl 22558
law 22562
subst 22561 59 64 8792 22563
= 1 22559
spec 84 22470 8802
subst 22565 22558 22552 22566 22563
subst 22555 22558 22556 22564 22567
subst 22555 22556 22472 22557 22568
* 17 1438
* 5 22570
* 127 2547
* 17 22572
= 22573 70
= 22572 1
* 1438 17
spec 9756 17 9757
* 70 17
* 163 127
= 22579 1150
refl 22578
law 22581
subst 22580 70 1438 9398 22582
= 1 22579
spec 8799 17 9768
subst 22584 22578 22570 22585 22582
subst 22575 22578 22576 22583 22586
subst 22575 22576 22551 22577 22587
refl 22571
law 22589
subst 22574 22570 22551 22588 22590
spec 11765 1438 11766
subst 22550 22571 22552 22591 22592
subst 22550 22552 22472 22569 22593
refl 22547
law 22595
subst 22549 22541 22472 22594 22596
+ 1 22544
= 22545 22598
spec 53 8779 2906
refl 22542
law 22601
subst 22599 21507 8779 22600 22602
subst 22546 22547 22535 22597 22603
* 2023 328
+ 22543 9747
= 22605 22606
* 8774 8
+ 9748 9779
= 22608 22609
all 22610
spec 74 8779 2906
spec 22611 51 22612
spec 22607 1438 22613
subst 22534 22542 22535 22604 22614
subst 22534 22535 22487 22540 22615
refl 22531
law 22617
subst 22533 22525 22487 22616 22618
+ 1 22528
= 22529 22620
= 22527 1
* 51 51
* 51 1438
+ 22623 22624
* 51 2547
+ 22623 22626
= 22627 1
+ 51 22624
+ 51 22626
= 22630 328
spec 56 1438 2906
refl 22629
law 22633
subst 22631 22624 1438 22632 22634
+ 1 22626
= 22627 22636
spec 56 51 2906
refl 22625
law 22639
subst 22637 22623 51 22638 22640
subst 22628 22629 22481 22635 22641
* 51 328
+ 22623 55
= 22643 22644
spec 21990 51 21991
spec 22645 1438 22646
subst 22622 22625 22481 22642 22647
refl 22526
law 22649
subst 22621 22524 22481 22648 22650
subst 22530 22531 22488 22619 22651
* 22483 1
+ 55 9747
= 22653 22654
spec 5293 8779 5294
spec 22655 22481 22656
subst 22486 22526 22488 22652 22657
subst 22486 22488 22475 22523 22658
* 22480 511
* 22483 22464
= 22661 22653
= 22464 1
+ 1438 51
+ 1 2547
= 22500 22665
spec 15 1438 2906
spec 22666 51 22667
s 1438
+ 2547 51
= 1 22670
= 22670 1
+ 1438 0
s 22673
+ 2547 0
s 22675
= 22676 208
add0 1438
law 22678
refl 22674
law 22680
subst 22677 22673 1438 22679 22681
addS 1438 0
law 22683
subst 22672 22674 22669 22682 22684
refl 22664
law 22686
subst 22671 22664 22669 22685 22687
= 22464 208
refl 511
law 22690
subst 22689 70 1438 9398 22691
subst 22663 22669 22664 22688 22692
subst 22663 22664 22481 22668 22693
refl 22660
law 22695
subst 22662 511 22481 22694 22696
* 1 22464
= 22477 22698
= 22476 1
+ 8779 51
spec 22538 51 22539
s 8779
+ 2023 51
= 1 22704
= 22704 1
+ 8779 0
s 22707
+ 2023 0
s 22709
= 22710 208
add0 8779
law 22712
refl 22708
law 22714
subst 22711 22707 8779 22713 22715
addS 8779 0
law 22717
subst 22706 22708 22703 22716 22718
refl 22701
law 22720
subst 22705 22701 22703 22719 22721
= 22476 208
refl 516
law 22724
subst 22723 69 8779 9280 22725
subst 22700 22703 22701 22722 22726
subst 22700 22701 22480 22702 22727
refl 517
law 22729
subst 22699 516 22480 22728 22730
subst 22479 22660 22482 22697 22731
subst 22479 22482 22475 22659 22732
subst 22478 517 22475 22733 22730
+ 22474 51
+ 2547 2023
+ 22489 22736
+ 22737 51
= 22738 1
+ 51 22473
+ 22472 22740
+ 22489 328
+ 51 22498
= 22742 22743
* 17 21234
+ 22745 8
+ 22745 1
+ 5 22747
= 22746 22748
all 22749
spec 34 22472 2906
spec 22750 51 22751
spec 22744 22473 22752
+ 22473 51
+ 22472 22754
+ 22736 51
+ 22489 22756
= 22757 22498
= 22756 1
+ 1438 22480
+ 2547 328
= 22761 22515
spec 22507 51 22508
spec 22762 8779 22763
+ 1438 22701
+ 2547 22704
= 22766 22500
refl 22765
law 22768
subst 22767 22701 22480 22702 22769
+ 22736 1
+ 2547 22536
= 22771 22772
+ 2018 5
+ 22774 1
= 22775 22503
all 22776
spec 23 1438 2906
spec 22777 8779 22778
spec 22773 51 22779
subst 22759 22765 22760 22770 22780
subst 22759 22760 22740 22764 22781
refl 22755
law 22783
subst 22758 22754 22740 22782 22784
+ 22737 1
+ 22489 22771
= 22786 22787
+ 22745 5
+ 22789 1
= 22790 22746
all 22791
spec 23 22472 2906
spec 22792 22473 22793
spec 22788 51 22794
subst 22739 22755 22741 22785 22795
subst 22739 22741 22475 22753 22796
s 22474
= 1 22738
+ 22474 0
s 22800
+ 22737 0
s 22802
= 22803 208
add0 22474
law 22805
refl 22801
law 22807
subst 22804 22800 22474 22806 22808
addS 22474 0
law 22810
subst 22739 22801 22798 22809 22811
refl 22735
law 22813
subst 22799 22735 22798 22812 22814
= 22468 208
= 22467 1
* 1 8779
+ 22818 5
+ 1 22819
* 17 22820
+ 8769 17
+ 5 22822
* 127 22823
= 22824 1
* 17 22819
+ 70 22826
* 127 22822
+ 163 22828
= 22829 1
+ 1438 22826
+ 2547 22828
= 22832 22500
= 22828 1
* 17 22818
+ 22835 69
* 127 8769
+ 22837 462
= 22838 1
+ 22472 69
+ 22489 462
= 22841 22498
refl 22840
law 22843
subst 22842 69 8779 9280 22844
+ 1 462
= 22838 22846
= 22837 1
* 17 8779
* 1 22849
* 5 21888
= 22851 59
= 21888 1
* 8779 17
spec 11765 17 11766
* 69 17
= 21894 1150
refl 22856
law 22858
subst 22857 69 8779 9280 22859
= 1 21894
spec 11775 17 11776
subst 22861 22856 22849 22862 22859
subst 22853 22856 22854 22860 22863
subst 22853 22854 22471 22855 22864
refl 22850
law 22866
subst 22852 22849 22471 22865 22867
* 1438 8779
spec 9756 8779 9757
* 70 8779
* 163 2023
= 22872 8772
refl 22871
law 22874
subst 22873 70 1438 9398 22875
= 1 22872
spec 8799 8779 9768
subst 22877 22871 22835 22878 22875
subst 22848 22871 22869 22876 22879
subst 22848 22869 22850 22870 22880
subst 22848 22850 22472 22868 22881
refl 22836
law 22883
subst 22847 22835 22472 22882 22884
subst 22839 22840 22487 22845 22885
+ 8769 1
* 127 22887
+ 22837 370
= 22888 22889
spec 21422 22818 21423
spec 22890 5 22891
subst 22834 22836 22487 22886 22892
refl 22831
law 22894
subst 22833 22826 22487 22893 22895
+ 1 22828
= 22829 22897
refl 22827
law 22899
subst 22898 70 1438 9398 22900
subst 22830 22831 22493 22896 22901
spec 21422 1 21423
spec 20682 22819 22903
subst 22825 22827 22493 22902 22904
subst 22825 22493 22474 22510 22905
= 22467 370
= 22466 1
+ 22819 1
+ 22822 5
= 22910 1
+ 22818 13
+ 8769 8
+ 5 22887
= 22913 22914
* 17 8774
+ 22916 8
+ 22916 1
+ 5 22918
= 22917 22919
all 22920
spec 34 22818 2906
spec 22921 1 22922
spec 22915 5 22923
+ 22818 8
+ 8769 18
= 22926 22887
refl 22925
law 22928
subst 22927 8 13 12475 22929
+ 22822 1
+ 8769 25
= 22931 22932
+ 22916 5
+ 22934 1
= 22935 22917
all 22936
spec 23 22818 2906
spec 22937 5 22938
spec 22933 1 22939
subst 22911 22925 22912 22930 22940
subst 22911 22912 22820 22924 22941
= 22466 13
= 22465 1
* 5 22481
* 17 22484
= 22946 1
+ 5 22818
spec 10455 22818 10456
* 5 1438
+ 20667 22950
* 17 2547
+ 9312 22952
= 22953 1
+ 5 22950
+ 17 22952
= 22956 25
= 22952 1
* 64 17
spec 8782 17 8784
* 59 17
* 69 127
= 22962 1150
refl 22961
law 22964
subst 22963 59 64 8792 22965
= 1 22962
spec 84 17 8802
subst 22967 22961 22950 22968 22965
subst 22958 22961 22959 22966 22969
subst 22958 22959 22818 22960 22970
refl 22955
law 22972
subst 22957 22950 22818 22971 22973
+ 1 22952
= 22953 22975
refl 22951
law 22977
subst 22976 20667 5 14972 22978
subst 22954 22955 22948 22974 22979
spec 20698 1438 20699
subst 22947 22951 22948 22980 22981
subst 22947 22948 22819 22949 22982
= 22465 70
refl 512
law 22985
subst 22984 511 22481 22694 22986
subst 22944 22945 22819 22983 22987
refl 513
law 22989
subst 22943 512 22819 22988 22990
subst 22908 22909 22820 22942 22991
refl 514
law 22993
subst 22907 513 22820 22992 22994
subst 22817 22821 22474 22906 22995
refl 515
law 22997
subst 22816 514 22474 22996 22998
subst 22469 22798 22735 22815 22999
subst 22469 22735 22475 22797 23000
subst 22469 22475 517 22734 23001
gen 23002
gen 23003
gen 23004
mp 521 22463 23005
intro 23006
* 17437 5
* 18052 1
s 23009
= 23008 23010
imp 23011 89
all 23012
imp 23013 89
imp 23014 89
all 23015
imp 23016 89
= 58 285
imp 23018 89
all 23019
spec 18796 208 2906
spec 356 1 2906
mp 356 23021 23022
= 128 142
imp 23024 89
all 23025
imp 23026 89
spec 9937 127 9950
+ 208 5
= 23029 17
spec 530 5 2906
+ 6 17
= 23032 1
+ 51 13
+ 183 5
= 1 23035
= 23035 1
+ 6141 5
= 23038 1
+ 51 18
= 23040 328
refl 22021
law 23042
subst 23041 8 13 12475 23043
+ 6141 1
+ 51 25
= 23045 23046
spec 22519 5 22520
spec 23047 1 23048
subst 23039 22021 23034 23044 23049
= 23035 13
= 183 1
spec 10455 51 10456
= 1 6148
= 6148 1
= 6157 208
refl 16630
law 23057
subst 23056 11550 5 11552 23058
addS 5 0
law 23060
subst 23055 16630 6 23059 23061
refl 16625
law 23063
subst 23054 16625 6 23062 23064
subst 23052 16625 5289 23053 23065
refl 7
law 23067
subst 23051 6 5289 23066 23068
subst 23037 22517 23034 23050 23069
subst 23036 7 23034 23070 23068
+ 328 5
spec 22519 1 22520
spec 22518 5 23073
= 23032 42
refl 23029
law 23076
subst 23075 208 328 16650 23077
subst 23033 23072 23034 23074 23078
subst 23033 23034 7 23071 23079
subst 23033 7 17 2906 23080
mp 23030 23031 23081
intro 23082
mp 532 23028 23083
mp 23027 23084 2906
mp 1863 23023 23085
* 18937 5
s 22386
= 23087 23088
imp 23089 89
all 23090
imp 23091 89
imp 23092 89
all 23093
imp 23094 89
* 17437 1
* 17436 17436
* 17436 23097
s 23098
= 23096 23099
imp 23100 89
all 23101
= 328 17436
imp 23103 89
all 23104
imp 23105 89
spec 460 489 2906
= 328 672
imp 23108 89
all 23109
imp 23110 89
imp 361 23111
imp 10793 23112
spec 368 183 2906
spec 23113 285 23114
mp 10789 23115 20231
mp 10024 23116 2906
mp 23106 23107 23117
* 667 794
s 23119
* 23120 5
s 22371
= 23121 23122
imp 23123 89
all 23124
imp 23125 89
imp 23126 89
all 23127
imp 23128 89
* 322 17
* 322 18936
* 23130 23131
+ 23132 5
* 18937 23133
= 23134 23088
imp 23135 89
all 23136
imp 23137 89
* 412 17436
* 10885 23139
+ 23140 1
spec 23127 23141 2906
* 17437 23141
* 18052 23140
s 23144
= 23143 23145
spec 23136 23140 2906
= 23134 1
* 17437 23140
+ 23149 23096
* 18937 23132
+ 23151 23087
= 23152 1
+ 23149 23099
* 18936 18936
* 18936 23155
s 23156
+ 23151 23157
= 23158 1
* 622 23140
s 23160
+ 23149 23161
* 17990 23132
s 23163
+ 23151 23164
= 23165 1
+ 17437 622
* 23167 23140
s 23168
+ 18937 17990
* 23170 23132
s 23171
* 1 23132
s 23173
= 23172 23174
= 1 18081
= 18081 1
+ 412 183
* 23178 621
s 23179
+ 322 412
* 23181 628
s 23182
= 23183 1
+ 17436 622
s 23185
= 1 23170
+ 18937 1
+ 18936 1
s 23189
= 23188 23190
spec 11 17436 2906
spec 23191 622 23192
refl 23167
law 23194
subst 23187 23167 23186 23193 23195
= 23183 208
* 23181 1
+ 675 417
= 23198 23199
+ 667 5
* 23201 1
+ 19522 59
= 23202 23203
all 23204
spec 80 412 2906
spec 23205 183 23206
spec 23200 621 23207
refl 23180
law 23209
subst 23197 23179 23185 23208 23210
subst 23184 23186 23167 23196 23211
s 11645
= 18081 23213
+ 412 17
s 23215
= 1 23181
addS 412 17
law 23218
refl 23178
law 23220
subst 23217 23178 23216 23219 23221
= 667 208
+ 322 127
= 1 23224
refl 23215
law 23226
subst 23225 23215 142 2906 23227
refl 322
law 23229
subst 23223 142 23215 23228 23230
subst 5301 23216 23178 23222 23231
refl 18052
law 23233
subst 23214 322 23178 23232 23234
subst 23177 23180 23167 23212 23235
subst 23176 18052 23167 23236 23234
refl 23169
law 23238
subst 23175 23167 18052 23237 23239
+ 23149 23160
s 23241
+ 23151 23163
s 23243
= 23244 208
= 1 23171
* 23170 1
* 18937 1
* 17990 1
+ 23248 23249
= 23247 23250
+ 23120 5
* 23252 1
* 23120 1
+ 23254 59
= 23253 23255
all 23256
spec 80 17437 2906
spec 23257 622 23258
spec 23251 23140 23259
refl 23168
law 23261
subst 23246 23168 23241 23260 23262
refl 23242
law 23264
subst 23245 23241 23168 23263 23265
addS 23149 23160
law 23267
subst 23166 23242 23169 23266 23268
subst 23166 23169 23145 23240 23269
+ 23151 208
= 23158 23271
= 1 23163
= 23163 1
* 183 10885
* 621 23139
* 23275 23276
* 628 23131
* 1 23278
= 23279 23156
* 412 23130
= 1 23281
= 23281 1
* 412 10871
* 412 17
* 322 23285
= 23286 675
refl 23284
law 23288
subst 23287 10871 621 2906 23289
+ 8769 2547
+ 8779 23291
+ 5 23292
= 1 23286
= 23286 1
+ 5 8779
* 15205 23296
* 5265 21215
= 23298 1
+ 23296 23291
+ 21215 1
+ 17 22536
= 23301 23302
spec 20576 8779 20577
spec 23303 23291 23304
* 51 23296
* 127 23296
+ 23306 23307
* 51 21215
* 142 21215
+ 23309 23310
= 23311 1
+ 23296 23307
+ 21215 23310
= 23314 23301
= 23310 1
+ 2547 8769
+ 1 2018
= 22504 23318
spec 15 2547 2906
spec 23319 8769 23320
* 127 8779
+ 163 23322
* 142 2023
+ 161 23324
= 23325 1
+ 2547 23322
+ 2018 23324
= 23328 22504
= 23324 1
* 5 462
* 17 1895
= 23332 70
refl 23331
law 23334
subst 23333 462 2023 8817 23335
* 2547 17
spec 8855 17 8856
* 163 17
* 161 127
= 23340 1150
refl 23339
law 23342
subst 23341 163 2547 14508 23343
= 1 23340
spec 14514 17 14515
subst 23345 23339 23322 23346 23343
subst 23330 23339 23337 23344 23347
subst 23330 23337 23331 23338 23348
subst 23330 23331 8769 23336 23349
refl 23327
law 23351
subst 23329 23322 8769 23350 23352
+ 1 23324
= 23325 23354
refl 23323
law 23356
subst 23355 163 2547 14508 23357
subst 23326 23327 23317 23353 23358
* 142 25
+ 161 1006
= 23360 23361
* 285 8
+ 1769 1342
= 23363 23364
all 23365
spec 74 127 2906
spec 23366 5 23367
spec 23362 8779 23368
subst 23316 23323 23317 23359 23369
subst 23316 23317 23291 23321 23370
refl 23313
law 23372
subst 23315 23307 23291 23371 23373
+ 1 23310
= 23311 23375
= 23309 1
* 51 8779
+ 251 23378
+ 6932 21965
= 23380 1
+ 5 23378
+ 17 21965
= 23383 25
spec 56 8779 2906
refl 23382
law 23386
subst 23384 23378 8779 23385 23387
+ 1 21965
= 23380 23389
refl 23379
law 23391
subst 23390 251 5 21979 23392
subst 23381 23382 23296 23388 23393
spec 21986 8779 21992
subst 23377 23379 23296 23394 23395
refl 23308
law 23397
subst 23376 23306 23296 23396 23398
subst 23312 23313 23300 23374 23399
spec 22086 23296 22087
subst 23299 23308 23300 23400 23401
subst 23299 23300 23293 23305 23402
* 15205 10871
* 5265 23285
= 23405 22084
= 23285 1
* 6141 5
* 15205 17
= 23409 1
+ 251 69
+ 6932 462
= 23412 1
+ 5 69
+ 17 462
= 23415 25
refl 23414
law 23417
subst 23416 69 8779 9280 23418
= 23412 22846
refl 23411
law 23421
subst 23420 251 5 21979 23422
subst 23413 23414 23296 23419 23423
= 22066 22069
spec 5293 17 5294
spec 23425 5 23426
subst 23410 23411 23296 23424 23427
= 23285 1438
refl 10871
law 23430
subst 23429 183 6141 6172 23431
subst 23407 23408 23296 23428 23432
refl 23404
law 23434
subst 23406 10871 23296 23433 23435
* 1 23285
= 23286 23437
subst 23438 412 15205 21570 23289
subst 23295 23404 23297 23436 23439
subst 23295 23297 23293 23403 23440
subst 23294 23284 23293 23441 23289
+ 5 2547
* 6141 23443
+ 17 2018
* 15205 23445
= 23446 1
+ 8779 8769
+ 23443 23448
+ 2023 22916
+ 23445 23450
= 23451 1
+ 2547 23448
+ 5 23453
+ 2018 23450
+ 17 23455
= 23456 25
= 23455 1
+ 8779 23317
+ 2018 22916
+ 2023 23460
= 23461 22536
refl 23459
law 23463
subst 23462 23317 23291 23321 23464
+ 2018 22536
+ 2023 22504
= 23466 23467
+ 901 8
+ 901 1
+ 5 23470
= 23469 23471
all 23472
spec 34 2547 2906
spec 23473 8779 23474
spec 23468 8769 23475
subst 23458 23459 23292 23465 23476
refl 23454
law 23478
subst 23457 23453 23292 23477 23479
+ 23445 1
+ 17 22504
= 23481 23482
spec 20576 2547 20577
spec 23483 23448 23484
subst 23452 23454 23293 23480 23485
* 51 23443
* 17 23443
+ 23487 23488
* 51 23445
* 127 23445
+ 23490 23491
= 23492 1
+ 23443 23488
+ 23445 23491
= 23495 23481
= 23491 1
+ 69 22952
* 127 2018
+ 462 23499
= 23500 1
+ 8779 22952
+ 2023 23499
= 23503 22536
= 23499 1
* 8779 127
spec 11765 127 11766
* 462 142
= 23508 7400
refl 22962
law 23510
subst 23509 69 8779 9280 23511
= 1 23508
spec 11775 127 11776
subst 23513 22962 22952 23514 23511
subst 23505 22962 23506 23512 23515
subst 23505 23506 8769 23507 23516
refl 23502
law 23518
subst 23504 22952 8769 23517 23519
+ 1 23499
= 23500 23521
refl 23498
law 23523
subst 23522 69 8779 9280 23524
subst 23501 23502 23448 23520 23525
* 127 25
+ 462 370
= 23527 23528
spec 21422 5 21423
spec 23529 2547 23530
subst 23497 23498 23448 23526 23531
refl 23494
law 23533
subst 23496 23488 23448 23532 23534
+ 1 23491
= 23492 23536
= 23490 1
+ 251 22626
* 51 2018
+ 6932 23540
= 23541 1
+ 5 22626
+ 17 23540
= 23544 25
spec 56 2547 2906
refl 23543
law 23547
subst 23545 22626 2547 23546 23548
+ 1 23540
= 23541 23550
refl 23539
law 23552
subst 23551 251 5 21979 23553
subst 23542 23543 23443 23549 23554
spec 21986 2547 21992
subst 23538 23539 23443 23555 23556
refl 23489
law 23558
subst 23537 23487 23443 23557 23559
subst 23493 23494 23449 23535 23560
spec 23425 23443 23426
subst 23447 23489 23449 23561 23562
subst 23447 23449 23293 23486 23563
* 6141 10885
* 15205 23130
= 23566 22066
= 23130 1
* 15205 5
* 5265 17
= 23570 1
+ 251 163
+ 6932 161
= 23573 1
+ 5 163
+ 17 161
= 23576 25
refl 23575
law 23578
subst 23577 163 2547 14508 23579
+ 1 161
= 23573 23581
refl 23572
law 23583
subst 23582 251 5 21979 23584
subst 23574 23575 23443 23580 23585
spec 22086 5 22087
subst 23571 23572 23443 23586 23587
= 23130 1438
refl 10885
law 23590
subst 23589 412 15205 21570 23591
subst 23568 23569 23443 23588 23592
refl 23565
law 23594
subst 23567 10885 23443 23593 23595
* 1 23130
= 23281 23597
refl 23275
law 23599
subst 23598 183 6141 6172 23600
subst 23283 23565 23444 23596 23601
subst 23283 23444 23293 23564 23602
subst 23283 23293 23284 23442 23603
subst 23283 23284 17436 23290 23604
subst 23282 23275 17436 23605 23600
* 18936 1
= 23607 23156
= 1 23278
= 23278 1
* 621 412
* 23611 17436
* 628 322
* 23613 18936
* 1 18936
= 23614 23615
spec 11646 412 11647
refl 23612
law 23618
subst 23616 23611 17436 23617 23619
= 1 23614
* 23613 1
* 628 675
= 23622 23623
spec 11672 412 11673
spec 23624 17436 23625
subst 23621 23612 23276 23626 23619
subst 23610 23612 23097 23620 23627
refl 23276
law 23629
subst 23609 23276 23097 23628 23630
refl 23098
law 23632
subst 23608 23097 23276 23631 23633
subst 23280 17436 23275 23606 23634
* 23130 1
* 17990 23636
* 23281 2167
= 23637 23638
* 18036 59
* 672 4406
= 23640 23641
all 23642
* 15695 59
* 967 70
= 23644 23645
all 23646
all 23647
spec 468 183 2906
spec 23648 621 23649
spec 23643 10885 23650
spec 23639 23139 23651
subst 23274 23277 23098 23635 23652
refl 23160
law 23654
subst 23273 23160 23098 23653 23655
refl 23154
law 23657
subst 23272 23098 23160 23656 23658
subst 23159 23162 23145 23270 23659
+ 23151 1
= 23152 23661
refl 23150
law 23663
subst 23662 23096 23099 2906 23664
subst 23153 23154 23145 23660 23665
+ 23132 1
* 18937 23667
+ 23151 23248
= 23668 23669
* 23120 8
+ 23121 23254
= 23671 23672
all 23673
spec 74 17437 2906
spec 23674 23140 23675
spec 23670 1 23676
subst 23148 23150 23145 23666 23677
mp 23146 23147 23678
intro 23679
mp 23138 23142 23680
intro 23681
mp 23129 2906 23682
intro 23683
gen 23684
mp 23102 23118 23685
intro 23686
dne 23687
mp 23095 2906 23688
intro 23689
gen 23690
mp 23020 23086 23691
intro 23692
dne 23693
mp 23017 2906 23694
intro 23695
gen 23696
mp 348 2906 23697
intro 23698
dne 23699
intro 23700
intro 23701
intro 23702
intro 23703
gen 23704
gen 23705
gen 23706
gen 23707
mp 510 23007 23708
intro 23709
* 1895 69
= 23711 1
* 127 83
* 127 69
* 142 23714
= 23715 1
* 127 8781
* 161 163
= 1 23718
spec 14514 70 14515
refl 464
law 23721
subst 23719 464 23717 23720 23722
= 23715 1006
= 23714 1
* 17 163
= 1 23726
= 23726 1
= 23726 70
refl 8781
law 23730
subst 23729 70 1438 9398 23731
subst 23728 22950 22818 22971 23732
subst 23727 8781 22818 23733 23731
* 17 64
= 23322 1
= 23331 59
refl 2264
law 23738
subst 23737 69 8779 9280 23739
* 1438 5
spec 9756 5 9757
* 70 5
= 23339 1438
refl 23743
law 23745
subst 23744 70 1438 9398 23746
= 1 23339
spec 8799 5 9768
subst 23748 23743 23735 23749 23746
subst 23736 23743 23741 23747 23750
subst 23736 23741 2264 23742 23751
subst 23736 2264 22818 23740 23752
= 23714 370
refl 83
law 23755
subst 23754 59 64 8792 23756
subst 23725 23735 22818 23753 23757
subst 23725 22818 8781 23734 23758
refl 23713
law 23760
subst 23724 83 8781 23759 23761
subst 23716 23717 464 23723 23762
spec 21902 59 21903
subst 23712 23713 464 23763 23764
gen 23765
gen 23766
gen 23767
gen 23768
mp 469 23710 23769
intro 23770
* 17 22470
s 23772
= 10874 23773
imp 23774 89
all 23775
imp 23776 89
s 59
* 6 23778
= 23779 455
spec 23775 23778 2906
s 64
* 208 23782
* 1 1
* 1 23784
s 23785
= 23783 23786
* 6 5
s 23788
* 17671 23789
= 23790 1
+ 23784 23785
+ 23784 23792
+ 23784 23793
+ 1 23794
+ 1 23795
+ 1 23796
+ 51 23797
+ 51 23798
* 208 208
* 208 23800
s 23801
* 6 6
* 6 23803
s 23804
= 1 23805
= 23805 1
+ 23798 51
+ 453 454
+ 453 23809
+ 453 23810
+ 5 23811
+ 5 23812
+ 5 23813
+ 51 23814
+ 23815 51
= 23816 1
+ 23797 51
+ 51 23818
+ 23814 51
+ 51 23820
= 23821 328
= 23820 1
+ 51 23796
+ 1 23824
spec 22022 23796 22024
+ 23796 51
+ 1 23827
+ 23813 51
+ 5 23829
= 23830 8
= 23829 1
+ 51 23795
+ 1 23833
spec 22022 23795 22024
+ 23795 51
+ 1 23836
+ 23812 51
+ 5 23838
= 23839 8
= 23838 1
+ 51 23794
+ 1 23842
spec 22022 23794 22024
+ 23794 51
+ 1 23845
+ 23811 51
+ 5 23847
= 23848 8
= 23847 1
+ 51 23793
+ 23784 23851
+ 453 328
+ 453 1
+ 51 23854
= 23853 23855
+ 22470 8
+ 22470 1
+ 5 23858
= 23857 23859
all 23860
spec 34 23784 2906
spec 23861 51 23862
spec 23856 23793 23863
+ 23793 51
+ 23784 23865
+ 23810 51
+ 453 23867
= 23868 23854
= 23867 1
+ 51 23792
+ 23784 23871
spec 23856 23792 23863
+ 23792 51
+ 23784 23874
+ 23809 51
+ 453 23876
= 23877 23854
= 23876 1
+ 51 23785
+ 23784 23880
spec 23856 23785 23863
+ 23785 51
+ 23784 23883
+ 454 51
+ 453 23885
= 23886 23854
+ 454 1
+ 1 454
= 23888 23889
spec 15 23785 2906
spec 23890 51 23891
refl 23884
law 23893
subst 23887 23883 23880 23892 23894
+ 23809 1
+ 453 23888
= 23896 23897
+ 22470 5
+ 23899 1
= 23900 23857
all 23901
spec 23 23784 2906
spec 23902 23785 23903
spec 23898 51 23904
subst 23879 23884 23881 23895 23905
subst 23879 23881 23871 23882 23906
refl 23875
law 23908
subst 23878 23874 23871 23907 23909
+ 23810 1
+ 453 23896
= 23911 23912
spec 23902 23792 23903
spec 23913 51 23914
subst 23870 23875 23872 23910 23915
subst 23870 23872 23851 23873 23916
refl 23866
law 23918
subst 23869 23865 23851 23917 23919
+ 23811 1
+ 453 23911
= 23921 23922
spec 23902 23793 23903
spec 23923 51 23924
subst 23850 23866 23852 23920 23925
subst 23850 23852 23842 23864 23926
refl 23846
law 23928
subst 23849 23845 23842 23927 23929
+ 23812 1
+ 5 23921
= 23931 23932
spec 22 23794 20618
spec 23933 51 23934
subst 23841 23846 23843 23930 23935
subst 23841 23843 23833 23844 23936
refl 23837
law 23938
subst 23840 23836 23833 23937 23939
+ 23813 1
+ 5 23931
= 23941 23942
spec 22 23795 20618
spec 23943 51 23944
subst 23832 23837 23834 23940 23945
subst 23832 23834 23824 23835 23946
refl 23828
law 23948
subst 23831 23827 23824 23947 23949
+ 23814 1
+ 5 23941
= 23951 23952
spec 22 23796 20618
spec 23953 51 23954
subst 23823 23828 23825 23950 23955
subst 23823 23825 23798 23826 23956
refl 23819
law 23958
subst 23822 23818 23798 23957 23959
+ 23815 1
+ 51 23951
= 23961 23962
spec 22519 23797 22520
spec 23963 51 23964
subst 23817 23819 23799 23960 23965
s 23798
= 1 23816
+ 23798 0
s 23969
+ 23815 0
s 23971
= 23972 208
add0 23798
law 23974
refl 23970
law 23976
subst 23973 23969 23798 23975 23977
addS 23798 0
law 23979
subst 23817 23970 23967 23978 23980
refl 23808
law 23982
subst 23968 23808 23967 23981 23983
= 23805 208
= 23804 1
+ 1 23784
+ 1 23987
+ 51 23988
* 328 23989
+ 5 453
+ 5 23991
+ 51 23992
* 5289 23993
= 23994 1
+ 1 23793
+ 23989 23996
+ 5 23810
+ 23993 23998
= 23999 1
+ 23988 23996
+ 51 24001
+ 23992 23998
+ 51 24003
= 24004 328
= 24003 1
+ 23987 23996
+ 1 24007
+ 23991 23998
+ 5 24009
= 24010 8
= 24009 1
+ 23784 23996
+ 1 24013
+ 453 23998
+ 5 24015
= 24016 8
+ 453 8
+ 5 23854
= 24018 24019
spec 23861 1 23862
spec 24020 23793 24021
refl 24014
law 24023
subst 24017 24013 23795 24022 24024
+ 23991 1
= 24026 24019
spec 22 23784 20618
spec 24027 23996 24028
subst 24012 24014 23796 24025 24029
refl 24008
law 24031
subst 24011 24007 23796 24030 24032
+ 23992 1
+ 5 24026
= 24034 24035
spec 22 23987 20618
spec 24036 23996 24037
subst 24006 24008 23797 24033 24038
refl 24002
law 24040
subst 24005 24001 23797 24039 24041
+ 23993 1
+ 51 24034
= 24043 24044
spec 22519 23988 22520
spec 24045 23996 24046
subst 24000 24002 23798 24042 24047
* 51 23989
* 1 23989
+ 24049 24050
* 51 23993
* 5 23993
+ 24052 24053
= 24054 1
+ 23989 24050
+ 23993 24053
= 24057 24043
= 24053 1
* 1 23988
+ 52 24060
* 5 23992
+ 20667 24062
= 24063 1
+ 1 24060
+ 5 24062
= 24066 8
= 24062 1
* 1 23987
+ 23784 24069
* 5 23991
+ 453 24071
= 24072 23854
* 5 8
+ 453 59
= 24074 24075
spec 73 1 20719
spec 24076 23784 24077
refl 24070
law 24079
subst 24073 24069 23792 24078 24080
spec 24076 23987 24077
subst 24068 24070 23793 24081 24082
refl 24065
law 24084
subst 24067 24060 23793 24083 24085
+ 1 24062
= 24063 24087
refl 24061
law 24089
subst 24088 52 1 7174 24090
subst 24064 24065 23996 24086 24091
spec 20733 23988 20734
subst 24059 24061 23996 24092 24093
refl 24056
law 24095
subst 24058 24050 23996 24094 24096
+ 1 24053
= 24054 24098
= 24052 1
* 51 23988
+ 22623 24101
* 51 23992
+ 22623 24103
= 24104 1
+ 51 24101
+ 51 24103
= 24107 328
= 24103 1
* 51 23987
+ 55 24110
* 51 23991
+ 251 24112
= 24113 1
+ 1 24110
+ 5 24112
= 24116 8
= 24112 1
* 51 23784
+ 55 24119
* 51 453
+ 251 24121
= 24122 1
+ 1 24119
+ 5 24121
= 24125 8
spec 56 23784 2906
refl 24124
law 24128
subst 24126 24119 23784 24127 24129
+ 1 24121
= 24122 24131
refl 24120
law 24133
subst 24132 55 1 16566 24134
subst 24123 24124 23987 24130 24135
spec 21990 1 21991
spec 21989 23784 24137
subst 24118 24120 23987 24136 24138
refl 24115
law 24140
subst 24117 24110 23987 24139 24141
+ 1 24112
= 24113 24143
refl 24111
law 24145
subst 24144 55 1 16566 24146
subst 24114 24115 23988 24142 24147
spec 21989 23987 24137
subst 24109 24111 23988 24148 24149
refl 24106
law 24151
subst 24108 24101 23988 24150 24152
+ 1 24103
= 24104 24154
refl 24102
law 24156
subst 24155 22623 51 22638 24157
subst 24105 24106 23989 24153 24158
spec 22645 23988 22646
subst 24100 24102 23989 24159 24160
refl 24051
law 24162
subst 24099 24049 23989 24161 24163
subst 24055 24056 23997 24097 24164
spec 5293 1 5294
spec 5292 23989 24166
subst 23995 24051 23997 24165 24167
subst 23995 23997 23798 24048 24168
* 328 23800
* 5289 23803
= 24171 5290
= 23803 1
* 328 328
* 5289 5289
= 24175 1
+ 328 23987
spec 22518 23987 23073
* 1 328
+ 22643 24179
* 51 5289
* 5 5289
+ 24181 24182
= 24183 1
+ 328 24179
+ 5289 24182
= 24186 22517
= 24182 1
+ 52 23784
+ 20667 453
+ 1 453
= 24190 24191
refl 24189
law 24193
subst 24192 52 1 7174 24194
spec 20733 1 20734
subst 24188 24189 23987 24195 24196
refl 24185
law 24198
subst 24187 24179 23987 24197 24199
+ 1 24182
= 24183 24201
= 24181 1
+ 22623 251
= 24204 1
+ 51 55
+ 51 251
= 24207 328
refl 24206
law 24209
subst 24208 55 1 16566 24210
+ 1 251
= 24204 24212
refl 22644
law 24214
subst 24213 22623 51 22638 24215
subst 24205 24206 328 24211 24216
spec 22645 1 22646
subst 24203 22644 328 24217 24218
refl 24180
law 24220
subst 24202 22643 328 24219 24221
subst 24184 24185 24177 24200 24222
spec 5292 328 24166
subst 24176 24180 24177 24223 24224
subst 24176 24177 23989 24178 24225
* 328 208
* 5289 6
= 24228 5290
refl 24227
law 24230
subst 24229 208 328 16650 24231
* 1 6
= 23803 24233
refl 23800
law 24235
subst 24234 208 328 16650 24236
subst 24173 24227 24174 24232 24237
subst 24173 24174 23989 24226 24238
refl 24170
law 24240
subst 24172 23800 23989 24239 24241
* 1 23803
= 23804 24243
refl 23801
law 24245
subst 24244 208 328 16650 24246
subst 23986 24170 23990 24242 24247
subst 23986 23990 23798 24169 24248
refl 23802
law 24250
subst 23985 23801 23798 24249 24251
subst 23807 23967 23808 23984 24252
subst 23807 23808 23799 23966 24253
subst 23806 23802 23799 24254 24251
+ 51 328
+ 51 23987
* 24256 24257
+ 51 5289
+ 51 23991
* 24259 24260
= 24261 1
+ 1 23996
+ 51 24263
+ 24257 24264
+ 5 23998
+ 51 24266
+ 24260 24267
= 24268 1
+ 23987 24264
+ 51 24270
+ 23991 24267
+ 51 24272
= 24273 328
= 24272 1
+ 23784 24264
+ 1 24276
+ 453 24267
+ 5 24278
= 24279 8
= 24278 1
+ 23784 24263
+ 51 24282
+ 453 24266
+ 51 24284
= 24285 328
= 24284 1
spec 24020 23996 24021
subst 24287 24014 23796 24025 24288
refl 24283
law 24290
subst 24286 24282 23796 24289 24291
spec 23856 24263 23863
subst 24281 24283 23824 24292 24293
refl 24277
law 24295
subst 24280 24276 23824 24294 24296
spec 24027 24264 24028
subst 24275 24277 23825 24297 24298
subst 24275 23825 23798 23826 24299
refl 24271
law 24301
subst 24274 24270 23798 24300 24302
+ 24260 1
+ 51 24026
= 24304 24305
spec 22519 23987 22520
spec 24306 24264 24307
subst 24269 24271 23799 24303 24308
* 51 24257
* 328 24257
+ 24310 24311
* 51 24260
* 5289 24260
+ 24313 24314
= 24315 1
+ 24257 24311
+ 24260 24314
= 24318 24304
= 24314 1
+ 1 23792
+ 24257 24321
+ 5 23809
+ 24260 24323
= 24324 1
+ 23987 24321
+ 51 24326
+ 23991 24323
+ 51 24328
= 24329 328
= 24328 1
+ 23784 24321
+ 1 24332
+ 453 24323
+ 5 24334
= 24335 8
spec 24020 23792 24021
refl 24333
law 24338
subst 24336 24332 23996 24337 24339
spec 24027 24321 24028
subst 24331 24333 24263 24340 24341
refl 24327
law 24343
subst 24330 24326 24263 24342 24344
spec 24306 24321 24307
subst 24325 24327 24264 24345 24346
* 1 24257
+ 24310 24348
* 5 24260
+ 24313 24350
= 24351 1
+ 24257 24348
+ 24260 24350
= 24354 24304
= 24350 1
+ 52 24069
+ 20667 24071
= 24358 1
+ 1 24069
+ 5 24071
= 24361 8
refl 24360
law 24363
subst 24362 24069 23792 24078 24364
+ 1 24071
= 24358 24366
refl 24357
law 24368
subst 24367 52 1 7174 24369
subst 24359 24360 24321 24365 24370
spec 20733 23987 20734
subst 24356 24357 24321 24371 24372
refl 24353
law 24374
subst 24355 24348 24321 24373 24375
+ 1 24350
= 24351 24377
= 24313 1
+ 22623 24110
+ 22623 24112
= 24381 1
+ 51 24110
+ 51 24112
= 24384 328
refl 24383
law 24386
subst 24385 24110 23987 24139 24387
= 24381 24143
refl 24380
law 24390
subst 24389 22623 51 22638 24391
subst 24382 24383 24257 24388 24392
spec 22645 23987 22646
subst 24379 24380 24257 24393 24394
refl 24349
law 24396
subst 24378 24310 24257 24395 24397
subst 24352 24353 24322 24376 24398
spec 5292 24257 24166
subst 24320 24349 24322 24399 24400
subst 24320 24322 24264 24347 24401
refl 24317
law 24403
subst 24319 24311 24264 24402 24404
+ 1 24314
= 24315 24406
refl 24312
law 24408
subst 24407 24310 24257 24395 24409
subst 24316 24317 24265 24405 24410
* 24259 1
+ 55 5290
= 24412 24413
spec 5293 328 5294
spec 24414 24257 24415
subst 24262 24312 24265 24411 24416
subst 24262 24265 23799 24309 24417
* 208 1
s 24419
* 24256 24420
* 24259 23789
= 24422 24412
= 23789 1
+ 23987 51
+ 23991 51
= 24426 1
+ 51 23784
+ 1 24428
spec 22022 23784 22024
+ 23784 51
+ 1 24431
+ 453 51
+ 5 24433
= 24434 8
= 23854 24191
spec 15 23784 2906
spec 24436 51 24437
refl 24432
law 24439
subst 24435 24431 24428 24438 24440
spec 24027 51 24028
subst 24427 24432 24429 24441 24442
subst 24427 24429 24257 24430 24443
s 23987
= 1 24426
+ 23987 0
s 24447
+ 23991 0
s 24449
= 24450 208
add0 23987
law 24452
refl 24448
law 24454
subst 24451 24447 23987 24453 24455
addS 23987 0
law 24457
subst 24427 24448 24445 24456 24458
refl 24425
law 24460
subst 24446 24425 24445 24459 24461
= 23789 208
= 23788 1
* 328 1
* 5289 5
= 24466 1
+ 55 23784
+ 251 453
= 24469 24191
refl 24468
law 24471
subst 24470 55 1 16566 24472
spec 5292 1 24166
subst 24467 24468 23987 24473 24474
= 23788 64
refl 24419
law 24477
subst 24476 208 328 16650 24478
subst 24464 24465 23987 24475 24479
refl 24420
law 24481
subst 24463 24419 23987 24480 24482
subst 24424 24445 24425 24462 24483
subst 24424 24425 24257 24444 24484
refl 24421
law 24486
subst 24423 24420 24257 24485 24487
* 1 23789
= 23790 24489
s 208
= 17671 1
+ 328 51
+ 5289 51
= 24494 1
+ 51 16622
+ 51 16625
= 24497 328
refl 24496
law 24499
subst 24498 16622 328 16624 24500
spec 22518 51 23073
subst 24495 24496 24256 24501 24502
s 328
= 1 24494
+ 328 0
s 24506
+ 5289 0
s 24508
= 24509 208
add0 328
law 24511
refl 24507
law 24513
subst 24510 24506 328 24512 24514
addS 328 0
law 24516
subst 24495 24507 24504 24515 24517
refl 24493
law 24519
subst 24505 24493 24504 24518 24520
= 17671 208
refl 24491
law 24523
subst 24522 208 328 16650 24524
subst 24492 24504 24493 24521 24525
subst 24492 24493 24256 24503 24526
* 24491 24420
refl 24528
law 24529
subst 24490 24491 24256 24527 24530
subst 23791 24421 24258 24488 24531
subst 23791 24258 23799 24418 24532
subst 23791 23799 23802 24255 24533
subst 23787 208 5 12989 24534
mp 23780 23781 24535
intro 24536
mp 23777 2906 24537
intro 24538
gen 24539
mp 211 12982 24540
intro 24541
dne 24542
intro 24543
gen 24544
mp 461 23771 24545
intro 24546
spec 213 1 2906
mp 207 24548 11128
intro 24549
gen 24550
mp 452 24547 24551
intro 24552
imp 439 89
all 24554
= 19324 17
imp 24556 89
all 24557
imp 24558 89
imp 24559 89
imp 720 24560
imp 24561 89
imp 24562 89
all 24563
imp 24564 89
* 208 5
spec 429 24566 2906
spec 24565 17 24567
imp 728 89
all 24569
imp 24570 89
spec 24569 1 2906
imp 19331 728
* 490 1
+ 24574 5
= 24575 621
imp 24576 89
all 24577
imp 24578 89
imp 24579 89
imp 17166 24580
imp 24581 89
imp 24582 17175
all 24583
= 432 628
imp 24585 89
all 24586
imp 24587 89
imp 24588 89
imp 275 24589
imp 24590 89
= 628 277
imp 24592 89
all 24593
imp 24594 89
imp 24595 89
imp 275 24596
imp 24597 89
imp 24591 24598
all 24599
all 24600
spec 443 127 2906
spec 24601 17 24602
spec 24584 5 24603
spec 24573 1 24604
mp 439 24605 2906
mp 284 24572 24606
intro 24607
mp 24571 2906 24608
intro 24609
gen 24610
mp 24555 24568 24611
intro 24612
dne 24613
gen 24614
gen 24615
gen 24616
mp 450 24553 24617
intro 24618
mp 438 2906 19470
intro 24620
dne 24621
mp 275 2906 24622
mp 436 2906 2906
intro 24624
intro 24625
mp 438 2906 24626
intro 24627
dne 24628
spec 573 1 2906
= 1 19483
subst 24631 432 142 2906 19491
subst 10850 432 277 19492 24632
mp 278 24630 24633
intro 24634
mp 575 2906 24635
intro 24636
gen 24637
mp 435 24629 24638
intro 24639
dne 24640
mp 281 24623 24641
intro 24642
intro 24643
gen 24644
gen 24645
gen 24646
gen 24647
mp 444 24619 24648
intro 24649
= 418 183
imp 24651 89
all 24652
imp 24653 89
imp 24654 89
imp 416 24655
imp 24656 89
imp 24657 89
all 24658
imp 24659 89
imp 428 24660
all 24661
= 12994 0
imp 24663 89
all 24664
imp 24665 89
imp 24666 89
imp 12993 24667
imp 24668 89
imp 24669 89
all 24670
imp 24671 89
ind 428
+ 58 0
= 24674 0
imp 24675 89
all 24676
imp 24677 89
imp 24678 89
imp 356 24679
imp 24680 89
spec 24670 0 2906
mp 356 2906 23022
* 208 0
+ 24684 0
= 24685 0
spec 24676 0 2906
* 6 0
+ 24688 0
= 24689 1
mul0 208
law 24691
add0 24684
law 24693
subst 24690 24684 0 24692 24694
mp 24686 24687 24695
intro 24696
mp 24678 24683 24697
intro 24698
mp 24681 24682 24699
intro 24700
mp 24672 24673 24701
+ 675 5
= 24703 412
imp 24704 89
all 24705
imp 24706 89
imp 24707 89
imp 9929 24708
imp 24709 89
imp 24710 89
all 24711
imp 24712 89
mp 422 2906 2906
intro 24714
intro 24715
mp 424 2906 24716
intro 24717
dne 24718
+ 19522 5
= 24720 322
imp 24721 89
all 24722
imp 24723 89
imp 24724 89
imp 13020 24725
imp 24726 89
imp 24727 89
all 24728
imp 24729 89
= 6 412
imp 24731 89
= 17380 322
imp 24733 89
all 24734
imp 24735 89
+ 675 183
= 24737 412
imp 24738 89
all 24739
imp 24740 89
imp 24741 89
imp 24736 24742
imp 24743 89
spec 24728 6 2906
imp 23052 89
= 17385 5
imp 24747 89
all 24748
imp 24749 89
imp 24746 24750
imp 9945 24751
spec 225 6 2906
spec 24752 412 24753
mp 18673 24754 2906
mp 24732 24755 2906
mp 24736 2906 24756
+ 417 6
= 24758 183
spec 24739 1 2906
+ 672 183
= 24761 1
s 418
s 19513
= 24764 208
refl 24763
law 24766
subst 24765 418 17 2906 24767
addS 417 5
law 24769
subst 24762 24763 183 24768 24770
mp 24759 24760 24771
intro 24772
mp 24741 24757 24773
intro 24774
mp 24744 24745 24775
intro 24776
mp 24730 2906 24777
intro 24778
+ 675 0
= 24780 412
imp 24781 89
all 24782
imp 24783 89
imp 24784 89
imp 10793 24785
imp 24786 89
spec 24728 0 2906
spec 356 127 2906
mp 10793 2906 24789
* 412 208
+ 24791 0
= 24792 183
spec 24782 208 2906
+ 19932 0
= 24795 1
+ 417 412
= 19777 1
+ 64 1
+ 64 183
= 24799 24800
= 1 322
= 1 183
refl 6
law 24804
subst 24803 6 412 2906 24805
refl 412
law 24807
subst 24802 412 6 24806 24808
+ 58 6
refl 24810
law 24811
subst 24801 6 412 24809 24812
subst 24798 24758 183 24771 24813
mulS 412 1
law 24815
add0 24791
law 24817
subst 24796 24791 24797 24816 24818
subst 24796 24797 183 24814 24819
mp 24793 24794 24820
intro 24821
mp 24784 24790 24822
intro 24823
mp 24787 24788 24824
intro 24825
mp 24730 2906 24826
intro 24827
mp 24732 24779 24828
intro 24829
dne 24830
mp 24730 2906 24831
intro 24832
gen 24833
mp 421 24719 24834
intro 24835
dne 24836
intro 24837
mp 424 2906 19668
intro 24839
dne 24840
mp 416 24838 24841
mp 24713 2906 24842
intro 24843
gen 24844
mp 427 2906 24845
intro 24846
dne 24847
intro 24848
gen 24849
mp 24662 24702 24850
gen 24851
mp 430 24650 24852
intro 24853
= 8 412
imp 24855 89
all 24856
imp 24857 89
imp 24858 397
imp 361 24859
all 24860
imp 24861 401
imp 24862 89
imp 24863 89
imp 361 24864
imp 24865 89
imp 24866 89
all 24867
imp 24868 89
imp 409 24869
all 24870
imp 1657 397
imp 361 24872
all 24873
imp 24874 215
imp 24875 89
imp 24876 89
imp 361 24877
imp 24878 89
imp 24879 89
all 24880
imp 24881 89
ind 409
= 59 183
imp 24884 89
all 24885
imp 24886 89
imp 1657 24887
imp 361 24888
all 24889
imp 117 89
imp 24890 24891
imp 24892 89
imp 24893 89
imp 356 24894
imp 24895 89
spec 24880 208 2906
= 328 0
imp 24898 89
all 24899
imp 24900 89
spec 196 0 2906
spec 4271 1 4272
spec 4270 0 24903
mp 361 24904 2906
mp 1657 24905 2906
mp 24901 24902 24906
intro 24907
dne 24908
intro 24909
intro 24910
gen 24911
mp 24890 2906 24912
mp 117 24913 19306
intro 24914
mp 24893 24683 24915
intro 24916
mp 24896 24897 24917
intro 24918
mp 24882 24883 24919
= 8 322
imp 24921 89
all 24922
imp 24923 89
imp 24924 397
imp 361 24925
all 24926
imp 739 89
imp 24927 24928
imp 24929 89
imp 24930 89
imp 361 24931
imp 24932 89
imp 24933 89
all 24934
imp 24935 89
* 5 183
= 328 24937
imp 24938 89
all 24939
imp 24940 89
* 17 412
= 59 24942
imp 24943 89
all 24944
imp 24945 89
imp 24858 24946
imp 361 24947
all 24948
= 128 24937
imp 24950 89
all 24951
imp 24952 89
imp 24953 89
imp 24949 24954
imp 24955 89
imp 24956 89
imp 24941 24957
imp 24958 89
spec 24934 24233 2906
spec 367 6 7444
mp 361 24961 2906
spec 356 5 2906
mp 11148 24962 24963
mp 24941 2906 24964
imp 24803 89
spec 9297 183 9299
imp 477 525
imp 361 24968
spec 24969 1 2906
mp 361 24970 2906
spec 246 17 9930
spec 224 183 22351
mp 24858 24973 2906
mp 24966 24974 2906
mp 416 24972 24975
mp 393 24971 24976
mp 397 24967 24977
mp 24946 2906 24978
intro 24979
= 64 24937
spec 24944 5 2906
= 1438 24942
subst 2719 1 183 2906 7160
* 1 412
= 417 24985
spec 66 183 2906
spec 24986 5 24987
subst 24983 183 1 24984 24988
mp 24981 24982 24989
intro 24990
mp 24946 2906 24991
intro 24992
mp 24966 24980 24993
intro 24994
dne 24995
intro 24996
intro 24997
gen 24998
mp 24949 2906 24999
= 8 24937
imp 25001 89
all 25002
imp 25003 89
spec 7316 1 7317
spec 20156 24233 25005
mp 136 25006 2906
spec 388 1 2906
spec 387 6 25008
mp 11148 25009 24963
mp 25004 25007 25010
mp 24953 25000 25011
intro 25012
mp 24956 24965 25013
intro 25014
mp 24959 24960 25015
intro 25016
intro 25017
mp 136 2906 2906
intro 25019
intro 25020
mp 402 2906 25021
intro 25022
dne 25023
mp 136 25018 25024
intro 25025
mp 400 2906 2906
intro 25027
intro 25028
mp 402 2906 25029
intro 25030
dne 25031
mp 400 25026 25032
intro 25033
mp 403 2906 2906
intro 25035
intro 25036
mp 405 2906 25037
intro 25038
dne 25039
mp 403 25034 25040
intro 25041
mp 405 2906 18639
intro 25043
dne 25044
mp 361 25042 25045
intro 25046
mp 406 25047 2906
mp 24936 2906 25048
intro 25049
gen 25050
mp 408 2906 25051
intro 25052
dne 25053
intro 25054
gen 25055
mp 24871 24920 25056
gen 25057
mp 411 24854 25058
intro 25059
+ 9312 1
= 25061 69
imp 25062 89
all 25063
imp 25064 89
= 25 9312
imp 25066 89
all 25067
imp 25068 89
= 128 21410
imp 25070 89
all 25071
imp 25072 89
+ 21410 1
= 25074 5
imp 25075 89
all 25076
imp 25077 89
imp 25078 136
imp 25073 25079
spec 20157 20667 20158
spec 25080 59 25081
= 5 20667
imp 1910 136
spec 125 5 2906
spec 25084 20667 25085
= 1 9312
refl 20667
law 25088
subst 25087 20667 5 14972 25089
mp 25083 25086 25090
mp 25069 25082 25091
= 25074 163
imp 25093 89
all 25094
imp 25095 89
imp 361 25096
imp 9814 25097
= 162 1801
imp 25099 89
all 25100
imp 25101 89
imp 123 25102
imp 20200 25103
all 25104
= 10385 163
imp 25106 89
all 25107
imp 25108 89
imp 123 25109
imp 10841 25110
all 25111
all 25112
spec 172 5 2906
spec 25113 5 25114
spec 25105 51 25115
spec 25098 1 25116
mp 9810 25117 9836
mp 361 25118 2906
mp 25065 25092 25119
intro 25120
gen 25121
gen 25122
mp 389 25060 25123
intro 25124
= 1006 462
imp 25126 89
all 25127
imp 25128 89
* 127 64
= 25130 69
spec 25127 64 2906
* 142 8779
= 25133 1
* 370 5
* 1801 17
= 25136 1438
refl 25135
law 25138
subst 25137 370 17 2906 25139
= 1 25136
spec 8838 5 8844
subst 25141 25135 25130 25142 25139
subst 25134 25135 69 25140 25143
mp 25131 25132 25144
intro 25145
mp 25129 2906 25146
intro 25147
gen 25148
mp 373 2906 25149
intro 25150
dne 25151
intro 25152
gen 25153
gen 25154
gen 25155
mp 382 25125 25156
intro 25157
+ 22623 1
= 25159 69
imp 25160 89
all 25161
imp 25162 89
= 328 22623
imp 25164 89
all 25165
imp 25166 89
= 25159 5
imp 25168 89
all 25169
imp 25170 89
imp 25171 361
imp 25167 25172
spec 4271 22623 4272
spec 25173 59 25174
= 51 22623
imp 4925 361
spec 125 51 2906
spec 25177 22623 25178
= 1 22623
refl 22623
law 25181
subst 25180 22623 51 22638 25182
mp 25176 25179 25183
mp 25167 25175 25184
= 25159 163
imp 25186 89
all 25187
imp 25188 89
imp 361 25189
imp 602 25190
= 20211 1801
imp 25192 89
all 25193
imp 25194 89
imp 123 25195
imp 473 25196
all 25197
spec 20226 5 20227
spec 25198 51 25199
spec 25191 1 25200
mp 332 25201 2906
mp 361 25202 2906
mp 25163 25185 25203
intro 25204
intro 25205
gen 25206
gen 25207
mp 369 25158 25208
intro 25209
gen 11154
mp 357 25210 25211
intro 25212
imp 2719 89
spec 224 5 22351
mp 219 25215 12745
spec 25084 1 25085
subst 2719 1 5 2906 7160
mp 119 25217 25218
mp 123 2906 25219
intro 25220
mp 25214 25216 25221
intro 25222
gen 25223
gen 25224
mp 352 25213 25225
intro 25226
+ 23130 1
= 25228 163
imp 25229 89
all 25230
imp 25231 89
= 334 23130
imp 25233 89
all 25234
imp 25235 89
= 1216 18342
imp 25237 89
all 25238
imp 25239 89
+ 18342 1
= 25241 5
imp 25242 89
all 25243
imp 25244 89
= 1216 5
imp 25246 89
all 25247
imp 25248 89
imp 25245 25249
imp 25240 25250
= 15071 17
imp 25252 89
all 25253
imp 25254 89
= 15071 5
imp 25256 89
all 25257
imp 25258 89
imp 123 25259
imp 25255 25260
all 25261
spec 140 22464 2906
spec 25262 10885 25263
spec 25251 70 25264
+ 161 51
+ 25266 1
= 25267 23130
imp 25268 89
all 25269
imp 25270 89
= 334 25266
imp 25272 89
all 25273
imp 25274 89
+ 1214 51
= 1216 25276
imp 25277 89
all 25278
imp 25279 89
+ 25276 1
= 25281 5
imp 25282 89
all 25283
imp 25284 89
imp 25285 25249
imp 25280 25286
+ 163 51
spec 25262 25288 25263
spec 25287 10885 25289
= 22464 25288
= 333 1
imp 25292 25249
spec 125 22464 2906
spec 25293 25288 25294
= 1 25266
= 25266 1
spec 23319 51 23320
= 25266 16622
refl 25288
law 25300
subst 25299 163 2547 14508 25301
subst 25297 22670 22484 25298 25302
subst 25296 25288 22484 25303 25301
s 2547
+ 2018 51
= 1 25306
= 25306 1
+ 2018 0
s 25309
= 25310 208
add0 2547
law 25312
refl 22676
law 25314
subst 25311 22675 2547 25313 25315
addS 2547 0
law 25317
subst 25308 22676 25305 25316 25318
refl 22670
law 25320
subst 25307 22670 25305 25319 25321
= 333 208
refl 22464
law 25324
subst 25323 163 2547 14508 25325
subst 25292 25305 22670 25322 25326
subst 25292 22670 22484 25298 25327
subst 25292 22484 25288 25304 25328
mp 25291 25295 25329
mp 25275 25290 25330
+ 161 17
+ 25332 1
= 25333 23130
imp 25334 89
all 25335
imp 25336 89
= 25267 25332
imp 25338 89
all 25339
imp 25340 89
+ 1214 127
= 25281 25342
imp 25343 89
all 25344
imp 25345 89
+ 25342 1
= 25347 5
imp 25348 89
all 25349
imp 25350 89
imp 25351 25285
imp 25346 25352
+ 5688 51
+ 25354 1
= 25355 17
imp 25356 89
all 25357
imp 25358 89
= 25355 5
imp 25360 89
all 25361
imp 25362 89
imp 123 25363
imp 25359 25364
all 25365
+ 163 5
spec 140 25288 2906
spec 25366 25367 25368
spec 25353 10885 25369
= 162 161
imp 25371 89
all 25372
imp 25373 89
+ 1214 1
= 25375 1214
imp 25376 89
all 25377
imp 25378 89
+ 1214 5
= 25281 25380
imp 25381 89
all 25382
imp 25383 89
imp 361 25384
imp 25379 25385
+ 5688 1
= 25387 5688
imp 25388 89
all 25389
imp 25390 89
+ 5688 17
+ 25392 1
+ 5688 5
= 25393 25394
imp 25395 89
all 25396
imp 25397 89
imp 123 25398
imp 25391 25399
all 25400
+ 5691 1
= 25402 127
imp 25403 89
all 25404
imp 25405 89
+ 5691 17
+ 25407 1
= 25408 150
imp 25409 89
all 25410
imp 25411 89
imp 123 25412
imp 25406 25413
all 25414
all 25415
spec 159 163 2906
spec 25416 163 25417
spec 25401 51 25418
spec 25386 5 25419
spec 107 163 2906
mp 25374 25420 25421
mp 332 25422 2906
mp 25341 25370 25423
= 25367 10885
= 25332 1
imp 25426 25351
spec 125 25367 2906
spec 25427 10885 25428
= 1 23130
subst 25430 10885 23443 23593 23591
+ 2547 5
spec 23319 5 23320
= 25332 42
refl 25367
law 25435
subst 25434 163 2547 14508 25436
subst 25426 25432 23443 25433 25437
subst 25426 23443 10885 25431 25438
mp 25425 25429 25439
mp 25337 25424 25440
mp 25271 25331 25441
mp 25236 25265 25442
= 2635 142
imp 25444 89
all 25445
imp 25446 89
= 25241 1801
imp 25448 89
all 25449
imp 25450 89
imp 136 25451
imp 25447 25452
= 3018 285
imp 25454 89
all 25455
imp 25456 89
= 19887 1769
imp 25458 89
all 25459
imp 25460 89
imp 123 25461
imp 25457 25462
all 25463
= 19959 163
imp 25465 89
all 25466
imp 25467 89
imp 123 25468
imp 14184 25469
all 25470
all 25471
spec 172 412 2906
spec 25472 17 25473
spec 25464 5 25474
spec 25453 1 25475
mp 327 25476 2906
mp 123 25477 2906
mp 25232 25443 25478
intro 25479
intro 25480
intro 25481
gen 25482
gen 25483
gen 25484
gen 25485
mp 345 25227 25486
intro 25487
= 51 258
imp 25489 89
all 25490
imp 25491 89
imp 25492 89
imp 256 25493
imp 25494 89
= 51 277
imp 25496 89
all 25497
imp 25498 89
imp 25499 89
imp 275 25500
imp 25501 89
s 8822
+ 25503 1
= 25504 291
imp 25505 89
all 25506
imp 25507 89
+ 296 8822
= 51 25509
imp 25510 89
all 25511
imp 25512 89
imp 25513 89
imp 25508 25514
imp 25515 89
imp 25502 25516
imp 269 25517
all 25518
all 25519
imp 25495 89
imp 25520 25521
imp 25522 89
imp 25523 89
imp 25495 25524
imp 25525 89
imp 25526 89
all 25527
imp 25528 89
spec 318 51 2906
s 22623
= 250 25531
imp 25532 89
all 25533
imp 25534 89
* 1 25531
+ 25536 51
= 51 25537
imp 25538 89
all 25539
imp 25540 89
imp 25541 89
imp 25535 25542
imp 25543 89
* 183 51
s 25545
= 7 25546
imp 25547 89
all 25548
imp 25549 89
* 1 25546
+ 25551 5
= 51 25552
imp 25553 89
all 25554
imp 25555 89
imp 25556 89
imp 25550 25557
imp 25558 89
+ 25305 1
* 289 51
s 25561
= 25560 25562
imp 25563 89
all 25564
imp 25565 89
* 1 25562
+ 25567 2547
= 51 25568
imp 25569 89
all 25570
imp 25571 89
imp 25572 89
imp 25566 25573
imp 25574 89
imp 25559 25575
imp 269 25576
all 25577
all 25578
imp 25544 89
imp 25579 25580
imp 25581 89
imp 25582 89
imp 25544 25583
imp 25584 89
spec 25527 51 2906
+ 249 0
= 25587 25531
spec 25533 0 2906
= 25587 1
+ 51 51
= 1 25531
= 25531 1
= 1 25591
= 25591 1
+ 51 0
s 25596
= 25597 208
add0 51
law 25599
refl 25597
law 25601
subst 25598 25596 51 25600 25602
addS 51 0
law 25604
subst 25595 25597 249 25603 25605
refl 25591
law 25607
subst 25594 25591 249 25606 25608
= 25531 208
refl 25531
law 25611
subst 25610 22623 51 22638 25612
subst 25593 249 25591 25609 25613
subst 25592 25531 25591 25614 25612
+ 25591 0
add0 25591
law 25617
= 25587 16628
refl 25587
law 25620
subst 25619 249 25591 25609 25621
subst 25590 25616 25591 25618 25622
subst 25590 25591 25531 25615 25623
mp 25588 25589 25624
intro 25625
mp 25535 2906 25626
* 0 25531
+ 25628 51
= 51 25629
spec 25539 0 2906
= 1 25629
= 25629 1
+ 0 51
spec 3 51 2906
= 25629 16622
= 25628 1
* 0 25591
spec 49 25591 2906
= 25628 48
refl 25628
law 25641
subst 25640 25531 25591 25614 25642
subst 25637 25638 0 25639 25643
refl 25629
law 25645
subst 25636 25628 0 25644 25646
subst 25633 25634 51 25635 25647
subst 25632 25629 51 25648 25646
mp 25630 25631 25649
intro 25650
mp 25541 25627 25651
intro 25652
mp 25544 2906 25653
mp 25579 2906 18729
mp 25544 25655 25653
intro 25656
mp 25582 25654 25657
intro 25658
mp 25585 25586 25659
intro 25660
mp 25529 25530 25661
intro 25662
gen 25663
mp 321 25488 25664
intro 25665
+ 6148 1
= 25667 16625
imp 25668 89
all 25669
imp 25670 89
= 12512 18
imp 25672 89
all 25673
imp 25674 89
imp 25675 1388
all 25676
spec 181 5 2906
spec 25677 1 25678
spec 179 51 25679
= 184 16625
imp 25681 89
all 25682
imp 25683 89
= 25667 183
imp 25685 89
all 25686
imp 25687 89
+ 6153 1
= 25689 412
imp 25690 89
all 25691
imp 25692 89
= 25689 5
imp 25694 89
all 25695
imp 25696 89
imp 9945 25697
imp 25693 25698
+ 5302 1
= 25700 17
imp 25701 89
all 25702
imp 25703 89
= 25700 5
imp 25705 89
all 25706
imp 25707 89
imp 123 25708
imp 25704 25709
all 25710
spec 140 16625 2906
spec 25711 6 25712
spec 25699 16622 25713
= 16625 6
imp 23055 25697
spec 125 16625 2906
spec 25716 6 25717
subst 24803 6 5289 23066 24805
subst 23055 5289 6 25719 23053
mp 25715 25718 25720
mp 25688 25714 25721
= 7 16625
imp 25723 89
all 25724
imp 25725 89
imp 201 9945
imp 10858 25727
spec 15892 208 15893
spec 25728 16622 25729
mp 188 25730 2906
= 208 16622
spec 16617 16622 16618
subst 16626 16622 328 16624 16641
subst 16616 328 16622 25734 16650
mp 25732 25733 25735
mp 25726 25731 25736
mp 25684 25722 25737
mp 25671 25680 25738
intro 25739
gen 25740
gen 25741
mp 248 25666 25742
intro 25743
imp 132 89
= 236 235
= 235 14479
imp 25747 9994
imp 23027 25748
= 14479 236
imp 25750 1635
imp 1388 25751
all 25752
spec 241 5 2906
spec 25753 17 25754
spec 25749 1 25755
imp 24928 477
spec 221 17 2906
spec 25757 5 25758
mp 25745 25759 2906
mp 488 25756 25760
* 127 6
= 1 25762
refl 235
law 25764
subst 25763 235 236 2906 25765
mp 25746 25761 25766
subst 1647 5 17 25767 4938
mp 37 2906 25768
intro 25769
= 14479 235
imp 25771 15587
imp 147 25772
* 142 208
= 25774 236
imp 25775 6851
imp 7309 25776
all 25777
spec 241 17 2906
spec 25778 5 25779
spec 25773 1 25780
mp 132 25781 2906
mp 237 25782 2906
mp 37 2906 25783
intro 25784
mp 25745 25770 25785
intro 25786
dne 25787
intro 25788
gen 25789
gen 25790
gen 25791
mp 245 25744 25792
intro 25793
= 24233 0
= 142 143
= 1 5309
refl 6158
law 25798
subst 25797 6158 127 10334 25799
subst 25796 0 1 7161 25800
subst 12615 128 17 2906 25801
intro 25802
= 24799 0
= 21247 0
imp 25805 206
spec 233 64 2906
spec 25806 1 25807
+ 8779 5
= 25809 1
= 1 24937
mulS 1 5
law 25812
refl 24233
law 25814
subst 25811 24233 24799 25813 25815
subst 25810 24233 0 2906 25816
mp 25804 25808 25817
mp 206 25803 25818
intro 25819
+ 25762 24233
+ 25762 0
= 25821 25822
+ 1 24937
= 25824 16628
= 24937 0
imp 25825 25826
+ 1 24942
= 25828 13
= 24942 5
imp 25829 25830
all 25831
spec 46 24233 2906
spec 25832 0 25833
spec 25827 25762 25834
* 142 183
+ 25836 24937
= 25837 1
* 128 6
* 12378 183
= 25840 1
* 17 6
* 127 183
= 25843 1
+ 25836 0
= 1 25845
add0 25762
law 25847
refl 25822
law 25849
subst 25846 25822 25762 25848 25850
= 1 25836
refl 25762
law 25853
subst 25852 25762 25842 2906 25854
subst 25844 25762 25822 25851 25855
* 1 183
= 25840 25857
refl 25839
law 25859
subst 25858 128 17 2906 25860
subst 25841 25842 25822 25856 25861
+ 2547 127
+ 64 25863
+ 1 25864
= 1 25840
* 6149 5289
+ 5 142
* 25868 6141
= 25869 1
+ 1 64
+ 25871 25863
+ 23296 1
+ 5 21247
= 25873 25874
spec 22 64 20618
spec 25875 25863 25876
* 1 5289
* 127 5289
+ 25878 25879
* 5 6141
* 142 6141
+ 25881 25882
= 25883 1
+ 25871 25879
+ 23296 25882
= 25886 25873
= 25882 1
+ 127 2547
spec 11634 2547 11635
+ 21410 163
+ 9344 161
= 25892 1
+ 127 163
+ 142 161
= 25895 143
refl 25894
law 25897
subst 25896 163 2547 14508 25898
= 25892 23581
spec 53 127 2906
refl 25891
law 25902
subst 25900 21410 127 25901 25903
subst 25893 25894 25889 25899 25904
* 142 328
+ 9344 1006
= 25906 25907
spec 23366 51 23367
spec 25908 5 25909
subst 25888 25891 25889 25905 25910
subst 25888 25889 25863 25890 25911
refl 25885
law 25913
subst 25887 25879 25863 25912 25914
+ 1 25882
= 25883 25916
= 25881 1
+ 52 64
+ 20667 8779
+ 1 8779
= 25920 25921
refl 25919
law 25923
subst 25922 52 1 7174 25924
spec 20733 5 20734
subst 25918 25919 25871 25925 25926
refl 25880
law 25928
subst 25917 25878 25871 25927 25929
subst 25884 25885 25872 25915 25930
* 25868 1
+ 59 1006
= 25932 25933
spec 79 127 20744
spec 25934 5289 25935
subst 25870 25880 25872 25931 25936
subst 25870 25872 25865 25877 25937
* 6149 6
* 25868 183
= 25940 25932
refl 25939
law 25942
subst 25941 6 5289 23066 25943
spec 11634 1 11635
subst 25858 128 6149 25945 25860
subst 25841 25939 25867 25944 25946
subst 25841 25867 25865 25938 25947
subst 25866 25839 25865 25948 25860
+ 25863 25871
+ 2018 142
+ 25951 23296
= 25952 1
+ 64 127
+ 1 25954
+ 2547 25955
+ 8779 142
+ 5 25957
+ 2018 25958
= 25959 1
+ 2547 25954
+ 1 25961
+ 2018 25957
+ 5 25963
= 25964 8
+ 2018 21247
+ 8779 22504
= 25966 25967
spec 23473 64 23474
spec 25968 127 25969
refl 25962
law 25971
subst 25965 25961 25864 25970 25972
spec 23473 1 23474
spec 22506 25954 25974
subst 25960 25962 25865 25973 25975
+ 127 25871
+ 2547 25977
+ 142 23296
+ 2018 25979
= 25980 22504
= 25979 1
+ 127 64
+ 1 25983
+ 142 8779
+ 5 25985
= 25986 8
spec 11634 64 11635
refl 25984
law 25989
subst 25987 25983 25954 25988 25990
spec 15237 64 21021
subst 25982 25984 25955 25991 25992
refl 25978
law 25994
subst 25981 25977 25955 25993 25995
+ 25951 1
+ 2018 143
= 25997 25998
+ 901 5
+ 26000 1
= 26001 23469
all 26002
spec 23 2547 2906
spec 26003 127 26004
spec 25999 25871 26005
subst 25953 25978 25956 25996 26006
subst 25953 25956 25865 25976 26007
+ 25863 24233
+ 25951 24937
= 26010 25997
= 24937 1
= 24937 59
subst 26013 6 5289 23066 25815
subst 26012 25878 25871 25927 26014
refl 26009
law 26016
subst 26011 24233 25871 26015 26017
= 25837 25824
= 25836 1
= 25836 1006
subst 26021 6 5289 23066 25854
subst 26020 25879 25863 25912 26022
refl 25821
law 26024
subst 26019 25762 25863 26023 26025
subst 25838 26009 25950 26018 26026
subst 25838 25950 25865 26008 26027
subst 25838 25865 25839 25949 26028
subst 25838 25839 25822 25862 26029
mp 25823 25835 26030
mp 25795 25820 26031
mp 15587 2906 26032
intro 26033
gen 26034
mp 131 2906 26035
intro 26036
dne 26037
intro 26038
intro 26039
gen 26040
gen 26041
gen 26042
mp 242 25794 26043
intro 26044
+ 5 208
= 26046 0
= 208 0
imp 26047 26048
imp 232 26049
all 26050
= 16628 0
imp 26052 1493
ind 232
mp 26053 26054 6918
= 9 0
nz 8
law 26057
s 18
= 26059 1
+ 17 6
= 1 26061
addS 5 1
law 26063
refl 26046
law 26065
subst 26062 26046 9 26064 26066
subst 26060 26046 0 2906 26067
mp 26056 26058 26068
intro 26069
dne 26070
intro 26071
intro 26072
gen 26073
mp 26051 26055 26074
gen 26075
mp 234 26045 26076
intro 26077
spec 15892 1 15893
spec 9947 5 26079
spec 17658 1 17659
mp 123 26081 2906
mp 202 26082 2906
mp 201 26080 26083
mp 219 26084 2906
mp 18710 18711 26085
intro 26086
dne 26087
intro 26088
intro 26089
gen 26090
gen 26091
mp 230 26078 26092
intro 26093
mp 207 24548 2906
spec 325 1 2906
+ 322 5
= 26097 1
= 1 148
refl 150
law 26100
subst 26099 150 17 2906 26101
subst 1684 17 150 26102 7185
= 26097 143
+ 51 6149
+ 127 208
+ 142 6
= 1 26107
= 26107 1
+ 142 5289
= 26110 1
+ 51 12378
= 26112 328
refl 15233
law 26114
subst 26113 128 6149 25945 26115
+ 142 328
+ 51 143
= 26117 26118
spec 21013 51 21014
spec 26119 1 26120
subst 26111 15233 26105 26116 26121
= 26107 143
refl 26106
law 26124
subst 26123 208 328 16650 26125
subst 26109 15232 26105 26122 26126
subst 26108 26106 26105 26127 26125
+ 15205 1
+ 5265 5
= 26130 1
+ 5265 1
= 26132 26118
spec 22519 127 22520
spec 26133 1 26134
subst 26131 15233 26105 26116 26135
= 26097 13
refl 769
law 26138
subst 26137 412 15205 21570 26139
subst 26098 26129 26105 26136 26140
subst 26098 26105 26106 26128 26141
subst 26104 208 5 12989 26142
subst 26098 150 17 26103 26143
mp 9938 26096 26144
intro 26145
mp 327 2906 26146
intro 26147
gen 26148
mp 211 26095 26149
intro 26150
dne 26151
mp 9941 2906 26152
intro 26153
= 127 128
subst 26155 0 1 7161 15007
subst 3003 25 5 2906 26156
mp 37 2906 26157
intro 26158
dne 26159
mp 9941 2906 26160
intro 26161
mp 207 26154 26162
intro 26163
dne 26164
mp 9941 2906 26165
intro 26166
gen 26167
mp 122 2906 26168
intro 26169
dne 26170
intro 26171
intro 26172
gen 26173
gen 26174
mp 226 26094 26175
intro 26176
imp 201 89
= 8 183
imp 26179 89
all 26180
imp 26181 89
imp 26178 26182
all 26183
imp 221 26184
all 26185
imp 112 89
imp 26187 1657
all 26188
ind 221
mp 112 2906 7328
intro 26191
dne 26192
intro 26193
gen 26194
mp 26189 26190 26195
spec 190 1 2906
spec 189 17 26197
spec 25757 1 2906
imp 739 10821
spec 190 17 2906
spec 26200 1 26201
mp 136 26202 2906
subst 10797 208 5 12989 26203
mp 9941 2906 26204
intro 26205
mp 401 26199 26206
mp 393 26198 26207
subst 24924 208 5 12989 26208
mp 9845 2906 26209
intro 26210
gen 26211
mp 211 26095 26212
intro 26213
dne 26214
mp 26182 2906 26215
intro 26216
spec 112 6 2906
subst 24858 0 1 7161 26218
mp 26182 2906 26219
intro 26220
mp 207 26217 26221
intro 26222
dne 26223
intro 26224
gen 26225
intro 26226
gen 26227
mp 26186 26196 26228
mp 222 26177 26229
intro 26230
imp 26048 89
= 6 208
imp 26233 89
all 26234
imp 26235 89
imp 26232 26236
imp 213 26237
all 26238
= 0 208
imp 26240 89
all 26241
imp 26242 89
imp 1506 26243
ind 213
dne 13661
intro 26246
mp 26244 26245 26247
= 208 208
spec 26234 1 2906
refl 208
law 26251
mp 26249 26250 26252
intro 26253
intro 26254
intro 26255
gen 26256
mp 26239 26248 26257
mp 214 26231 26258
intro 26259
mp 201 26080 2906
spec 124 5 6713
subst 1647 5 1 2906 4938
mp 2719 26262 26263
mp 219 26261 26264
mp 18710 18711 26265
intro 26266
intro 26267
gen 26268
gen 26269
mp 205 26260 26270
intro 26271
nz 1
law 26273
= 26046 11550
+ 1 6
= 26276 16628
= 6 0
imp 26277 26278
+ 1 183
= 26280 13
= 183 5
imp 26281 26282
all 26283
spec 46 208 2906
spec 26284 0 26285
spec 26279 5 26286
= 26061 1
= 1 6156
refl 11550
law 26290
subst 26289 11550 5 11552 26291
subst 23037 5 11550 26292 2906
+ 17 5289
= 26294 1
+ 17 328
= 26296 23046
spec 20857 51 20858
spec 26297 1 26298
subst 26295 22021 23034 23044 26299
= 26061 25
subst 26301 208 328 16650 26066
subst 26288 22020 23034 26300 26302
subst 26288 23034 7 23071 26303
subst 26288 7 11550 26293 26304
mp 26275 26287 26305
mp 26048 26274 26306
mp 89 2906 26307
intro 26308
gen 26309
mp 194 2906 26310
intro 26311
dne 26312
intro 26313
gen 26314
mp 197 26272 26315
intro 26316
spec 10856 1 2906
+ 412 5
= 26319 208
= 1 150
refl 25
law 26322
subst 26321 25 5 2906 26323
subst 1647 5 25 26324 4938
= 26319 1
+ 51 42
s 25
s 150
= 1 26329
= 26329 1
+ 42 51
+ 12004 51
= 26333 1
+ 1 6141
spec 22022 17 22024
+ 1 6148
+ 5 6153
= 26338 8
refl 26337
law 26340
subst 26339 6148 6141 6152 26341
+ 12004 1
= 26343 20855
spec 22 17 20618
spec 26344 51 26345
subst 26334 26337 26335 26342 26346
subst 26334 26335 26327 26336 26347
s 42
= 1 26333
+ 42 0
s 26351
+ 12004 0
s 26353
= 26354 208
add0 42
law 26356
refl 26352
law 26358
subst 26355 26351 42 26357 26359
addS 42 0
law 26361
subst 26334 26352 26349 26360 26362
refl 26332
law 26364
subst 26350 26332 26349 26363 26365
= 26329 208
refl 26328
law 26368
subst 26367 25 42 12039 26369
subst 26331 26349 26332 26366 26370
subst 26331 26332 26327 26348 26371
subst 26330 26328 26327 26372 26369
+ 15205 5
= 26374 1
+ 51 150
= 26376 328
refl 23046
law 26378
subst 26377 25 42 12039 26379
= 26129 15233
spec 22519 17 22520
spec 26381 1 26382
subst 26375 23046 26327 26380 26383
= 26319 13
refl 184
law 26386
subst 26385 183 6141 6172 26387
subst 26326 23045 26327 26384 26388
subst 26326 26327 26328 26373 26389
subst 26320 25 5 26325 26390
mp 185 26318 26391
intro 26392
mp 10858 2906 26393
intro 26394
gen 26395
mp 122 2906 26396
intro 26397
dne 26398
intro 26399
gen 26400
gen 26401
mp 191 26317 26402
intro 26403
spec 145 1 2906
+ 128 5
= 26406 18
= 12512 128
= 12378 127
imp 26408 26409
= 18206 8
= 18205 5
imp 26411 26412
all 26413
spec 40 128 2906
spec 26414 17 26415
spec 26410 5 26416
+ 12378 17
= 26418 1
+ 1 12004
+ 148 5
= 1 26421
= 26421 1
+ 12297 5
= 26424 1
+ 5 6149
spec 32 127 20873
+ 17 12378
= 26428 25
refl 20855
law 26430
subst 26429 128 6149 25945 26431
+ 12297 1
+ 17 143
= 26433 26434
spec 20576 127 20577
spec 26435 1 26436
subst 26425 20855 26426 26432 26437
subst 26425 26426 26420 26427 26438
= 26421 13
refl 174
law 26441
subst 26440 150 12004 12322 26442
subst 26423 26343 26420 26439 26443
subst 26422 174 26420 26444 26442
+ 6149 5
+ 25868 17
= 26447 1
+ 1 150
+ 5 148
= 26450 8
refl 26449
law 26452
subst 26451 150 12004 12322 26453
+ 25868 1
= 26455 15236
spec 22 127 20618
spec 26456 5 26457
subst 26448 26449 26420 26454 26458
= 26418 42
refl 26406
law 26461
subst 26460 128 6149 25945 26462
subst 26419 26446 26420 26459 26463
subst 26419 26420 174 26445 26464
subst 26419 174 18 2906 26465
mp 26407 26417 26466
mp 129 26405 26467
intro 26468
mp 147 2906 26469
intro 26470
gen 26471
mp 177 2906 26472
intro 26473
dne 26474
intro 26475
gen 26476
gen 26477
gen 26478
mp 182 26404 26479
intro 26480
= 25375 161
imp 26482 89
all 26483
imp 26484 89
= 25387 1214
imp 26486 89
all 26487
imp 26488 89
+ 2547 1006
+ 1214 26490
= 26491 161
spec 26487 26490 2906
+ 2018 64
+ 5688 26494
= 26495 1150
= 1 7987
refl 584
law 26498
subst 26497 584 142 2906 26499
subst 4283 142 584 26500 4285
* 7987 5
+ 2018 26502
+ 5688 26503
* 7987 1
= 26504 26505
= 1 12378
refl 128
law 26508
subst 26507 128 17 2906 26509
subst 1684 17 128 26510 7185
= 26504 1
+ 2547 901
+ 7423 26513
+ 64 26514
* 584 128
* 7987 12378
= 1 26517
= 26517 1
+ 5 285
* 26520 6149
+ 17 621
* 26522 25868
= 26523 1
+ 64 2547
+ 7423 901
+ 26525 26526
+ 8779 2018
+ 1049 6478
+ 26528 26529
= 26530 1
+ 2547 26526
+ 64 26532
+ 2018 26529
+ 8779 26534
= 26535 21247
+ 2018 20547
+ 1049 22504
= 26537 26538
spec 23473 7423 23474
spec 26539 901 26540
refl 26533
law 26542
subst 26536 26532 26514 26541 26543
+ 26528 1
= 26545 25967
spec 21357 2547 21358
spec 26546 26526 26547
subst 26531 26533 26515 26544 26548
* 5 6149
* 285 6149
+ 26550 26551
* 17 25868
* 621 25868
+ 26553 26554
= 26555 1
+ 26525 26551
+ 26528 26554
= 26558 26545
= 26554 1
+ 1342 1214
+ 9612 5688
= 26562 1
+ 7423 1214
+ 1049 5688
= 26565 20547
spec 21082 127 21083
refl 26564
law 26568
subst 26566 1214 901 26567 26569
+ 1 5688
= 26562 26571
refl 26561
law 26573
subst 26572 1342 7423 21084 26574
subst 26563 26564 26526 26570 26575
* 621 8
+ 9612 1579
= 26577 26578
spec 12796 1 12797
spec 26579 127 26580
subst 26560 26561 26526 26576 26581
refl 26557
law 26583
subst 26559 26551 26526 26582 26584
+ 1 26554
= 26555 26586
= 26553 1
+ 59 2547
+ 69 2018
= 26590 23318
refl 26589
law 26592
subst 26591 59 64 8792 26593
spec 20683 1 20684
spec 72 127 26595
subst 26588 26589 26525 26594 26596
refl 26552
law 26598
subst 26587 26550 26525 26597 26599
subst 26556 26557 26527 26585 26600
* 26522 1
+ 70 1579
= 26602 26603
* 150 1
+ 370 59
= 26605 26606
all 26607
spec 80 5 2906
spec 26608 285 26609
spec 26604 6149 26610
subst 26524 26552 26527 26601 26611
subst 26524 26527 26515 26549 26612
* 26520 128
* 26522 12378
= 26615 26602
refl 26614
law 26617
subst 26616 128 6149 25945 26618
* 1 12378
= 26517 26620
spec 5272 5 5273
refl 26516
law 26623
subst 26621 584 26520 26622 26624
subst 26519 26614 26521 26619 26625
subst 26519 26521 26515 26613 26626
subst 26518 26516 26515 26627 26624
+ 7423 2547
+ 64 26629
+ 901 26630
+ 1049 2018
+ 8779 26632
+ 6478 26633
= 26634 1
+ 901 26629
+ 64 26636
+ 6478 26632
+ 8779 26638
= 26639 21247
= 26638 1
+ 901 2547
+ 7423 26642
+ 6478 2018
+ 1049 26644
= 26645 20547
+ 6478 1
+ 1 6478
= 26647 26648
spec 15 901 2906
spec 26649 2547 26650
refl 26643
law 26652
subst 26646 26642 26513 26651 26653
+ 6478 20547
+ 1049 26647
= 26655 26656
+ 9563 8
+ 9563 1
+ 5 26659
= 26658 26660
all 26661
spec 34 901 2906
spec 26662 7423 26663
spec 26657 2547 26664
subst 26641 26643 26514 26654 26665
refl 26637
law 26667
subst 26640 26636 26514 26666 26668
+ 6478 21247
+ 8779 26647
= 26670 26671
spec 26662 64 26663
spec 26672 26629 26673
subst 26635 26637 26515 26669 26674
* 584 1
+ 2547 26676
+ 901 26677
+ 6478 26503
= 26679 26647
= 26503 1
+ 64 7423
+ 2547 26682
+ 8779 1049
+ 2018 26684
= 26685 1
+ 2547 7423
+ 64 26687
+ 2018 1049
+ 8779 26689
= 26690 21247
spec 23319 7423 23320
refl 26688
law 26693
subst 26691 26687 26629 26692 26694
spec 25968 7423 25969
subst 26686 26688 26630 26695 26696
= 26503 22504
= 26502 1
* 26520 1
* 26522 5
= 26701 1
+ 59 1342
+ 69 9612
= 26704 1
+ 64 1342
+ 8779 9612
= 26707 21247
refl 26706
law 26709
subst 26708 1342 7423 21084 26710
= 26704 12765
refl 26703
law 26713
subst 26712 59 64 8792 26714
subst 26705 26706 26682 26711 26715
spec 26604 1 26610
subst 26702 26703 26682 26716 26717
= 26502 64
refl 26676
law 26720
subst 26719 584 26520 26622 26721
subst 26699 26700 26682 26718 26722
refl 26677
law 26724
subst 26698 26676 26682 26723 26725
subst 26681 26683 26630 26697 26726
refl 26678
law 26728
subst 26680 26677 26630 26727 26729
+ 1 26503
= 26504 26731
+ 1214 26677
refl 26733
law 26734
subst 26732 1214 901 26567 26735
subst 26512 26678 26631 26730 26736
subst 26512 26631 26515 26675 26737
subst 26512 26515 26516 26628 26738
subst 26506 128 17 26511 26739
subst 26496 584 142 26501 26740
mp 26492 26493 26741
intro 26742
mp 26489 2906 26743
intro 26744
gen 26745
mp 131 2906 26746
intro 26747
dne 26748
mp 26485 2906 26749
intro 26750
gen 26751
mp 146 2906 26752
intro 26753
dne 26754
intro 26755
intro 26756
gen 26757
gen 26758
gen 26759
gen 26760
mp 173 26481 26761
intro 26762
+ 15197 1
= 26764 148
imp 26765 89
all 26766
imp 26767 89
+ 1217 1
= 26769 15197
imp 26770 89
all 26771
imp 26772 89
+ 15197 8
= 26774 148
spec 26771 8 2906
+ 1217 18
= 26777 6149
+ 7987 1
= 26777 26779
= 26777 1
+ 5 15228
+ 1 26782
+ 584 128
+ 7987 12378
= 1 26785
= 26785 1
+ 26520 6149
+ 26522 25868
= 26789 1
+ 1 15228
+ 5 26791
spec 32 15228 20873
+ 285 6149
+ 5 26794
+ 621 25868
+ 17 26796
= 26797 25
= 26796 1
+ 1 15197
+ 5 1217
= 26801 8
spec 5272 127 5273
refl 26800
law 26804
subst 26802 15197 15228 26803 26805
+ 628 8
+ 5 2122
= 26807 26808
all 26809
spec 34 285 2906
spec 26810 1 26811
spec 11995 127 26812
subst 26799 26800 26791 26806 26813
refl 26795
law 26815
subst 26798 26794 26791 26814 26816
+ 26522 1
+ 17 1528
= 26818 26819
spec 20576 285 20577
spec 26820 6149 26821
subst 26790 26795 26792 26817 26822
subst 26790 26792 26783 26793 26823
+ 26520 128
+ 26522 12378
= 26826 26818
refl 26825
law 26828
subst 26827 128 6149 25945 26829
+ 1 12378
= 26785 26831
refl 26784
law 26833
subst 26832 584 26520 26622 26834
subst 26787 26825 26788 26830 26835
subst 26787 26788 26783 26824 26836
subst 26786 26784 26783 26837 26834
+ 15228 13
+ 142 621
+ 26840 12449
= 26841 1
+ 1 26520
+ 127 26843
+ 5 26522
+ 142 26845
= 26846 1
+ 127 26520
+ 1 26848
+ 142 26522
+ 5 26850
= 26851 8
+ 142 25
= 26853 26434
spec 21013 5 21014
spec 26854 285 26855
refl 26849
law 26857
subst 26852 26848 26782 26856 26858
spec 15237 26520 21021
subst 26847 26849 26783 26859 26860
+ 285 13
+ 127 26862
+ 621 12449
+ 142 26864
= 26865 143
= 26864 1
+ 1 584
+ 5 7987
= 26869 8
refl 26868
law 26871
subst 26870 584 26520 26622 26872
spec 11995 5 26812
subst 26867 26868 26843 26873 26874
refl 26863
law 26876
subst 26866 26862 26843 26875 26877
+ 26840 1
+ 142 1528
= 26879 26880
= 12523 21010
all 26882
spec 23 127 2906
spec 26883 285 26884
spec 26881 13 26885
subst 26842 26863 26844 26878 26886
subst 26842 26844 26783 26861 26887
+ 15228 8
+ 26840 18
= 26890 26879
refl 26889
law 26892
subst 26891 8 13 12475 26893
+ 1 18
= 26777 26895
refl 26774
law 26897
subst 26896 15197 15228 26803 26898
subst 26781 26889 26839 26894 26899
subst 26781 26839 26783 26888 26900
subst 26781 26783 26784 26838 26901
subst 26780 128 17 26511 26902
subst 26778 584 142 26501 26903
mp 26775 26776 26904
intro 26905
mp 26773 2906 26906
intro 26907
gen 26908
mp 131 2906 26909
intro 26910
dne 26911
mp 26768 2906 26912
intro 26913
gen 26914
mp 146 2906 26915
intro 26916
dne 26917
intro 26918
intro 26919
gen 26920
gen 26921
gen 26922
gen 26923
mp 160 26763 26924
intro 26925
= 15235 17
spec 10839 8 2906
+ 285 18
= 26929 1
= 26929 13
= 1 18205
subst 26932 12378 127 2906 18323
subst 4339 127 12378 26933 4341
+ 1 25868
+ 18205 5
= 1 26936
= 26936 1
+ 18487 5
= 26939 1
+ 5 10966
spec 32 142 20873
+ 17 584
= 26943 25
spec 5303 1 5304
refl 15236
law 26946
subst 26944 143 10966 26945 26947
+ 18487 1
+ 17 1403
= 26949 26950
spec 20576 142 20577
spec 26951 1 26952
subst 26940 15236 26941 26948 26953
subst 26940 26941 26935 26942 26954
= 26936 13
spec 5303 5 5304
refl 12512
law 26958
subst 26956 12378 25868 26957 26959
subst 26938 26455 26935 26955 26960
subst 26937 12512 26935 26961 26959
+ 142 13
+ 285 12449
= 26964 1
+ 5 18205
= 26966 8
refl 26831
law 26968
subst 26967 12378 25868 26957 26969
spec 11996 1 11997
spec 21012 5 26971
subst 26965 26831 26935 26970 26972
= 26929 1403
refl 15235
law 26975
subst 26974 8 13 12475 26976
subst 26930 26963 26935 26973 26977
subst 26930 26935 12512 26962 26978
subst 26931 12378 127 26934 26979
subst 26930 128 17 26511 26980
mp 26927 26928 26981
intro 26982
mp 10841 2906 26983
intro 26984
gen 26985
mp 131 2906 26986
intro 26987
dne 26988
mp 1388 2906 26989
intro 26990
gen 26991
mp 131 2906 26992
intro 26993
dne 26994
intro 26995
intro 26996
gen 26997
gen 26998
gen 26999
mp 141 26926 27000
intro 27001
= 11550 1
spec 121 0 2906
= 6156 1
subst 27005 5 1 2906 11552
mp 27003 27004 27006
intro 27007
intro 27008
gen 27009
gen 27010
mp 126 27002 27011
intro 27012
= 16622 208
spec 115 51 2906
= 1 6
subst 27016 208 328 16650 26252
subst 16627 328 208 27017 16624
mp 27014 27015 27018
intro 27019
gen 27020
mp 118 27013 27021
intro 27022
spec 110 1 2906
mp 3 27024 10531
intro 27025
gen 27026
mp 113 27023 27027
intro 27028
= 16628 1
spec 105 0 2906
mp 27030 27031 16633
intro 27032
gen 27033
mp 108 27029 27034
intro 27035
= 6145 0
spec 100 0 2906
mp 27037 27038 6384
intro 27039
gen 27040
mp 103 27036 27041
intro 27042
spec 95 1 2906
mp 56 27044 16566
intro 27045
gen 27046
mp 98 27043 27047
intro 27048
spec 90 51 2906
mp 53 27050 7174
intro 27051
gen 27052
mp 93 27049 27053
intro 27054
* 69 208
* 17 236
= 27056 27057
imp 84 27058
all 27059
* 59 0
* 5 6145
= 27061 27062
ind 84
* 69 0
= 27065 1
= 7343 70
= 1 2561
refl 6145
law 27069
subst 27068 6145 0 6384 27070
refl 2561
law 27072
subst 27067 0 6145 27071 27073
= 1 7343
mul0 5
law 27076
subst 27075 2561 0 27077 27073
subst 4212 2561 27062 27074 27078
mul0 59
law 27080
subst 27066 0 27062 27079 27081
mp 27063 27064 27082
* 462 6
= 27084 1
+ 82 69
* 462 5
+ 27087 462
= 27088 1
+ 83 69
+ 23714 462
= 27091 1
+ 59 5
* 17 27093
+ 69 17
* 127 27095
= 27096 370
= 1 25842
mulS 5 1
law 27099
refl 236
law 27101
subst 27098 236 27093 27100 27102
refl 27094
law 27104
subst 27097 27093 236 27103 27105
= 1 27096
* 127 1670
+ 23714 370
= 27108 27109
spec 21422 59 21423
spec 27110 5 27111
subst 27107 27094 27090 27112 27105
subst 27092 27094 27057 27106 27113
= 27088 22846
refl 27086
law 27116
subst 27115 82 83 2906 27117
subst 27089 27090 27057 27114 27118
mulS 69 1
law 27120
subst 27085 27086 27057 27119 27121
intro 27122
gen 27123
mp 27060 27083 27124
gen 27125
gen 27126
mp 87 27055 27127
intro 27128
* 2221 5
= 27130 1
* 1 18
* 5 2221
= 27133 1
+ 1438 64
+ 2547 8779
= 27136 1
+ 70 64
+ 163 8779
= 27139 7287
spec 66 1 2906
spec 65 5 27141
refl 27138
law 27143
subst 27140 64 59 27142 27144
= 27136 25921
spec 65 17 27141
refl 27135
law 27148
subst 27146 1438 70 27147 27149
subst 27137 27138 77 27145 27150
* 5 128
+ 2547 59
= 27152 27153
spec 73 17 20719
spec 27154 5 27155
subst 27134 27135 77 27151 27156
* 2221 1
* 1 2221
= 27158 27159
spec 66 18 2906
spec 27160 1 27161
subst 27131 27132 77 27157 27162
gen 27163
gen 27164
gen 27165
mp 81 27129 27166
intro 27167
* 17 26046
+ 69 235
= 27169 27170
imp 72 27171
all 27172
* 5 16628
+ 59 2561
= 27174 27175
ind 72
* 17 11550
= 27178 1
= 69 1
+ 59 0
+ 69 0
= 27182 1670
refl 27181
law 27184
subst 27183 0 2561 27078 27185
= 1 27182
add0 59
law 27188
subst 27187 27181 59 27189 27185
subst 27180 27181 27175 27186 27190
= 27178 70
refl 27174
law 27193
subst 27192 16628 1 16633 27194
subst 27179 59 27175 27191 27195
mp 27176 27177 27196
* 127 26061
= 27198 1
* 17 9
* 127 26059
= 27201 1
+ 68 17
* 127 18
+ 27204 127
= 27205 1
+ 71 17
+ 462 163
+ 27208 127
= 27209 1
+ 70 17
+ 69 27211
+ 163 127
+ 462 27213
= 27214 1864
mulS 17 1
law 27216
subst 25763 235 27211 27217 25765
refl 27212
law 27219
subst 27215 27211 235 27218 27220
+ 27208 1
+ 462 7287
= 27222 27223
+ 10583 1
+ 1895 8
= 27225 27226
all 27227
spec 23 69 2906
spec 27228 70 27229
spec 27224 17 27230
subst 27210 27212 27170 27221 27231
= 27205 6149
refl 27203
law 27234
subst 27233 68 71 2906 27235
subst 27206 27207 27170 27232 27236
mulS 17 8
law 27238
subst 27202 27203 27170 27237 27239
= 27198 370
refl 27169
law 27242
subst 27241 26046 9 26064 27243
subst 27199 27200 27170 27240 27244
intro 27245
gen 27246
mp 27173 27197 27247
gen 27248
gen 27249
mp 75 27168 27250
intro 27251
= 236 24566
imp 65 27253
all 27254
= 6145 48
ind 65
= 2561 1
subst 7272 48 0 7270 7274
subst 27258 0 48 27259 6384
mp 27256 27257 27260
= 25842 1
= 27095 1
+ 64 5
* 6 17
= 1 27265
spec 62 1 2906
spec 61 5 27267
refl 24566
law 27269
subst 27266 24566 27264 27268 27270
= 27095 42
refl 27093
law 27273
subst 27272 59 64 2906 27274
subst 27263 27264 24566 27271 27275
subst 27262 27093 24566 27276 27100
intro 27277
gen 27278
mp 27255 27261 27279
gen 27280
mp 67 27252 27281
intro 27282
* 6 208
+ 236 208
= 27284 27285
imp 61 27286
all 27287
+ 6145 0
= 24684 27289
ind 61
= 24688 1
+ 2561 0
= 1 27293
add0 6145
law 27295
refl 27289
law 27297
subst 27294 27289 6145 27296 27298
subst 4212 6145 27289 27299 27071
subst 27292 0 27289 27300 24692
mp 27290 27291 27301
* 183 6
= 27303 1
+ 10871 183
= 27305 1
+ 60 6
+ 69 5
+ 27308 183
= 27309 1
+ 60 5
s 27311
+ 27308 17
s 27313
= 27314 1
+ 27093 1
s 27316
+ 27095 5
s 27318
= 27319 1
+ 27093 208
+ 27095 6
= 27322 26276
refl 27321
law 27324
subst 27323 27093 236 27103 27325
= 1 27322
addS 27093 1
law 27328
subst 27327 27321 27317 27329 27325
subst 27320 27321 27285 27326 27330
= 27314 208
+ 27308 1
+ 1670 5
= 27333 27334
+ 554 1
+ 1864 5
= 27336 27337
all 27338
spec 29 59 2906
spec 27339 1 27340
spec 27335 5 27341
refl 27312
law 27343
subst 27332 27311 27316 27342 27344
subst 27315 27317 27285 27331 27345
addS 60 5
law 27347
subst 27310 27312 27285 27346 27348
= 27305 26280
subst 27350 58 60 2906 24812
subst 27306 27307 27285 27349 27351
mulS 6 1
law 27353
subst 27304 24810 27285 27352 27354
intro 27355
gen 27356
mp 27288 27302 27357
gen 27358
mp 63 27283 27359
intro 27360
* 51 208
= 27362 208
imp 56 27363
all 27364
* 51 0
= 27366 0
ind 56
mul0 51
law 27369
mp 27367 27368 27370
* 51 6
= 27372 1
+ 55 51
+ 251 51
= 27375 1
+ 55 0
s 27377
+ 251 0
s 27379
= 27380 1
subst 16643 55 1 2906 16645
= 27380 208
add0 55
law 27384
refl 27378
law 27386
subst 27383 27377 55 27385 27387
subst 27381 16612 208 27382 27388
addS 55 0
law 27390
subst 27376 27378 208 27389 27391
mulS 51 1
law 27393
subst 27373 27374 208 27392 27394
intro 27395
gen 27396
mp 27365 27371 27397
mp 57 27361 27398
intro 27399
= 20667 1
+ 6145 1
+ 2561 5
= 27403 1
= 27403 13
refl 27402
law 27406
subst 27405 6145 0 6384 27407
subst 27404 2 1 10531 27408
mulS 1 0
law 27410
subst 27401 27402 1 27409 27411
gen 27412
mp 54 27400 27413
intro 27414
* 0 208
= 27416 0
imp 49 27417
all 27418
* 0 0
= 27420 0
ind 49
mul0 0
law 27423
mp 27421 27422 27424
* 0 6
= 27426 1
+ 48 0
+ 7271 0
= 27429 1
add0 48
law 27431
subst 27430 48 0 2906 27432
mulS 0 1
law 27434
subst 27427 27428 0 27433 27435
intro 27436
gen 27437
mp 27419 27425 27438
mp 50 27415 27439
intro 27440
= 128 25
imp 27442 15587
= 143 8
imp 27444 6851
all 27445
spec 40 17 2906
spec 27446 5 27447
spec 27443 1 27448
= 150 1
= 12004 1
spec 14 5 16623
subst 27451 13 8 27452 2906
subst 27450 42 8 27453 12039
mp 36 27449 27454
intro 27455
gen 27456
gen 27457
gen 27458
mp 47 27441 27459
intro 27460
+ 17 208
= 27462 26046
imp 27463 37
imp 38 27464
all 27465
= 11550 16628
imp 27467 119
ind 38
subst 27005 16628 1 16633 2906
subst 1910 11550 1 27470 26292
intro 27471
mp 27468 27469 27472
= 26328 9
inj 25 8
law 27475
+ 127 6
= 27477 1
subst 27478 26046 9 26064 2906
= 1 27477
addS 17 1
law 27481
refl 27462
law 27483
subst 27480 27462 26328 27482 27484
subst 26331 27462 9 27479 27485
mp 27474 27476 27486
mp 36 2906 27487
intro 27488
intro 27489
gen 27490
mp 27466 27473 27491
gen 27492
gen 27493
mp 41 27461 27494
intro 27495
+ 127 18
= 27497 1
+ 2221 5
= 27499 1
+ 12449 1
+ 12572 1
= 27502 21274
spec 20576 17 20577
spec 27503 1 27504
= 27499 13
spec 6150 5 6151
refl 19
law 27508
subst 27506 18 12449 27507 27509
subst 27500 27501 31 27505 27510
= 1 27499
+ 2221 1
= 27513 21273
spec 15252 5 15253
spec 27514 1 27515
subst 27512 19 20 27516 27509
subst 27498 19 31 27511 27517
gen 27518
gen 27519
gen 27520
mp 35 27496 27521
intro 27522
+ 17 13
+ 150 17
= 1 27525
spec 15252 1 15253
spec 20575 5 27527
refl 26
law 27529
subst 27526 26 27524 27528 27530
= 27497 128
refl 20
law 27533
subst 27532 8 13 12475 27534
subst 27498 27524 26 27531 27535
subst 27500 20 26 27536 27516
gen 27537
gen 27538
gen 27539
mp 30 27523 27540
intro 27541
+ 18 208
+ 17 26046
= 27543 27544
imp 21 27545
all 27546
+ 8 0
+ 5 16628
= 27548 27549
ind 21
+ 18 0
= 27552 1
= 18 25
= 1 11550
refl 16628
law 27556
subst 27555 16628 1 16633 27557
subst 27554 1 16628 27558 3605
add0 8
law 27560
subst 27553 8 27549 27559 27561
mp 27550 27551 27562
+ 2221 6
= 27564 1
s 19
s 27499
= 27567 1
s 20
s 27497
= 27570 1
+ 17 9
+ 127 26059
= 27573 128
refl 27572
law 27575
subst 27574 9 26046 26067 27576
= 1 27573
addS 17 8
law 27579
subst 27578 27572 27569 27580 27576
subst 27571 27572 27544 27577 27581
= 27567 208
refl 27566
law 27584
subst 27583 19 20 2906 27585
subst 27568 27569 27544 27582 27586
addS 18 1
law 27588
subst 27565 27566 27544 27587 27589
intro 27590
gen 27591
mp 27547 27563 27592
gen 27593
gen 27594
mp 24 27542 27595
intro 27596
= 26046 23029
imp 14 27598
all 27599
= 16628 2
ind 14
= 1 12513
refl 2
law 27604
subst 27603 2 1 10531 27605
subst 27003 1 2 27606 16633
mp 27601 27602 27607
s 13
= 1 23032
spec 11 1 2906
spec 10 5 27611
subst 27610 23029 27609 27612 23077
= 26059 208
refl 9
law 27615
subst 27614 8 13 2906 27616
subst 26060 27609 23029 27613 27617
subst 26288 9 23029 27618 26064
intro 27619
gen 27620
mp 27600 27608 27621
gen 27622
mp 16 27597 27623
intro 27624
+ 6 208
s 26046
= 27626 27627
imp 10 27628
all 27629
+ 208 0
= 27631 16629
ind 10
+ 6 0
= 27634 1
subst 26233 1 16628 27558 26252
add0 208
law 27637
subst 27635 208 16629 27636 27638
mp 27632 27633 27639
+ 183 6
= 27641 1
s 7
s 23035
= 27644 1
s 9
s 26059
= 27647 208
refl 27646
law 27649
subst 27648 9 26046 26067 27650
= 27644 208
refl 27643
law 27653
subst 27652 7 9 2906 27654
subst 27645 27646 27627 27651 27655
addS 6 1
law 27657
subst 27642 27643 27627 27656 27658
intro 27659
gen 27660
mp 27630 27640 27661
gen 27662
mp 12 27625 27663
intro 27664
+ 0 208
= 27666 208
imp 3 27667
all 27668
+ 0 0
= 27670 0
ind 3
add0 0
law 27673
mp 27671 27672 27674
+ 0 6
= 27676 1
s 2
s 12513
= 27679 208
refl 27678
law 27681
subst 27680 2 1 2906 27682
addS 0 1
law 27684
subst 27677 27678 208 27683 27685
intro 27686
gen 27687
mp 27669 27675 27688
mp 4 27665 27689"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n0)))) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1)))) → False)) → False) → (((n0 = n1) → False) → (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n2) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n3) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, ((((((∀ n8 : Nat, (((n0 + n8) = (Nat.succ 0)) → False)) → False) → (n6 = 0)) → ((((((n4 * n5) = 0) → (n6 = 0)) → (((((∀ n8 : Nat, (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n6) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 * n0)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n6) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n6) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n8 * n7) = (n4 * n5)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n0) → False)) → False) → ((((n4 * n5) = 0) → False) → (((∀ n8 : Nat, (((n0 * n8) = n7) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n6 = n2)))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n0))))) → (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n1)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1))))) → (((n0 = n1) → False) → (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n2)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4)))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n3)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n5)))))))) → ((∃ n7 : Nat, (((∃ n8 : Nat, ((n0 + n8) = (Nat.succ 0))) → (n6 = 0)) ∧ ((((n4 * n5) = 0) → (n6 = 0)) ∧ ((∃ n8 : Nat, ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n6)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 * n0)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n0))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n6) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n6) * n10))) + n8)))))))) ∧ ((n8 * n7) = (n4 * n5)))) ∧ ((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n0)) → ((((n4 * n5) = 0) → False) → ((∃ n8 : Nat, ((n0 * n8) = n7)) → False))))))) → (n6 = n2)))))))))))))) :=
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
