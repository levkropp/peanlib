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
v n6
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n7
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
v n5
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
v n2
* 3 38
+ 44 1
= 43 45
imp 46 7
all 47
imp 48 7
imp 49 7
imp 42 50
imp 51 7
s 43
+ 53 3
v n11
= 54 55
imp 56 7
all 57
imp 58 7
s 11
+ 60 3
v n3
* 53 62
s 63
= 61 64
imp 65 7
all 66
imp 67 7
v n4
* 3 64
+ 70 11
= 69 71
imp 72 7
all 73
imp 74 7
imp 75 7
imp 68 76
imp 77 7
v n12
* 11 79
s 80
+ 81 3
s 53
* 83 62
s 84
= 82 85
imp 86 7
all 87
imp 88 7
* 3 85
+ 90 80
= 69 91
imp 92 7
all 93
imp 94 7
imp 95 7
imp 89 96
imp 97 7
imp 78 98
imp 59 99
all 100
all 101
s 62
+ 103 3
v n9
s 105
* 106 11
s 107
= 104 108
imp 109 7
all 110
imp 111 7
* 3 108
+ 113 62
= 43 114
imp 115 7
all 116
imp 117 7
imp 118 7
imp 112 119
imp 120 7
imp 121 7
imp 102 122
imp 123 7
imp 124 7
imp 52 125
imp 126 7
imp 127 7
all 128
imp 129 7
imp 130 7
all 131
imp 132 7
* 3 11
v n8
= 134 135
imp 136 7
imp 133 137
imp 138 7
imp 139 7
all 140
imp 141 7
= 4 13
imp 143 7
all 144
imp 145 7
imp 35 7
* 13 3
= 148 11
imp 149 7
all 150
imp 151 7
imp 152 7
imp 147 153
imp 146 154
imp 155 7
imp 142 156
imp 157 7
imp 158 7
imp 36 159
imp 160 7
imp 161 7
imp 34 162
imp 163 7
imp 164 7
all 165
imp 166 7
imp 26 167
imp 26 7
= 69 0
imp 169 170
imp 171 7
imp 168 172
imp 173 7
= 54 105
imp 175 7
all 176
imp 177 7
v n10
* 11 179
s 180
+ 181 3
= 182 85
imp 183 7
all 184
imp 185 7
+ 90 180
= 69 187
imp 188 7
all 189
imp 190 7
imp 191 7
imp 186 192
imp 193 7
imp 78 194
imp 178 195
all 196
all 197
s 5
+ 199 3
s 13
* 201 11
s 202
= 200 203
imp 204 7
all 205
imp 206 7
* 3 203
+ 208 5
= 43 209
imp 210 7
all 211
imp 212 7
imp 213 7
imp 207 214
imp 215 7
imp 216 7
imp 198 217
imp 218 7
imp 219 7
imp 52 220
imp 221 7
imp 222 7
all 223
imp 224 7
imp 225 7
all 226
imp 227 7
= 62 0
imp 31 229
imp 35 229
imp 178 99
all 232
all 233
= 104 203
imp 235 7
all 236
imp 237 7
+ 208 62
= 43 239
imp 240 7
all 241
imp 242 7
imp 243 7
imp 238 244
imp 245 7
imp 246 7
imp 234 247
imp 248 7
imp 249 7
imp 52 250
imp 251 7
imp 252 7
all 253
imp 254 7
imp 255 7
all 256
imp 257 7
imp 258 137
imp 259 7
imp 260 7
all 261
imp 262 7
imp 263 156
imp 264 7
imp 265 7
imp 231 266
imp 267 7
imp 268 7
imp 230 269
imp 270 7
imp 271 7
all 272
imp 273 7
imp 26 274
= 43 0
imp 169 276
imp 277 7
imp 275 278
imp 279 7
= 54 13
imp 281 7
all 282
imp 283 7
imp 284 195
all 285
all 286
s 69
+ 288 3
s 32
* 290 11
s 291
= 289 292
imp 293 7
all 294
imp 295 7
* 3 292
+ 297 69
= 43 298
imp 299 7
all 300
imp 301 7
imp 302 7
imp 296 303
imp 304 7
imp 305 7
imp 287 306
imp 307 7
imp 308 7
imp 52 309
imp 310 7
imp 311 7
all 312
imp 313 7
imp 314 7
all 315
imp 316 7
= 11 0
= 3 0
imp 318 319
+ 1 3
= 321 43
imp 322 7
all 323
imp 324 7
= 61 62
imp 326 7
all 327
imp 328 7
* 43 11
+ 330 3
= 331 13
imp 332 7
imp 329 333
imp 334 7
imp 335 7
all 336
imp 337 7
imp 325 338
imp 339 7
imp 320 340
imp 341 7
* 62 3
= 343 5
imp 342 344
imp 317 345
imp 280 346
imp 228 347
imp 174 348
all 349
all 350
all 351
all 352
all 353
all 354
all 355"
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
+ 140 1
= 164 18
imp 165 89
all 166
imp 167 89
imp 168 122
all 169
all 170
all 171
s 17
+ 173 1
= 174 6
imp 175 89
all 176
imp 177 89
imp 113 178
all 179
all 180
= 7 5
imp 182 89
all 183
imp 184 89
imp 185 89
all 186
= 174 5
imp 188 89
all 189
imp 190 89
imp 109 89
imp 191 192
all 193
all 194
= 1 0
imp 196 89
s 1
= 5 198
imp 199 89
all 200
imp 201 89
imp 197 202
all 203
imp 113 89
= 8 17
imp 206 89
all 207
imp 208 89
imp 205 209
all 210
all 211
imp 192 191
imp 113 213
all 214
all 215
imp 209 109
imp 113 217
all 218
all 219
= 8 0
imp 221 196
all 222
all 223
* 17 198
* 5 198
= 225 226
imp 227 37
imp 122 228
all 229
all 230
all 231
all 228
all 233
all 234
= 7 17
imp 236 89
all 237
imp 238 89
imp 205 239
all 240
all 241
s 132
+ 243 1
v n5
s 245
= 244 246
imp 247 89
all 248
imp 249 89
* 243 5
+ 251 117
= 252 245
* 243 1
+ 254 17
= 255 245
imp 256 209
imp 253 257
imp 250 258
all 259
all 260
all 261
all 262
all 263
all 264
s 117
= 174 266
imp 267 89
all 268
imp 269 89
* 266 1
+ 271 17
= 272 132
imp 273 89
all 274
imp 275 89
imp 276 89
imp 270 277
imp 278 89
= 7 266
imp 280 89
all 281
imp 282 89
+ 271 5
= 284 132
imp 285 89
all 286
imp 287 89
imp 288 89
imp 283 289
imp 290 89
imp 291 109
imp 279 292
all 293
all 294
all 295
all 296
* 173 117
s 298
= 7 299
imp 300 89
all 301
imp 302 89
* 1 299
+ 304 5
= 132 305
imp 306 89
all 307
imp 308 89
imp 309 89
imp 303 310
imp 311 89
* 299 1
+ 313 5
= 314 132
imp 315 89
all 316
imp 317 89
imp 318 89
imp 303 319
imp 320 89
imp 312 321
all 322
all 323
all 324
all 325
* 266 132
s 327
= 174 328
imp 329 89
all 330
imp 331 89
* 1 328
+ 333 17
= 245 334
imp 335 89
all 336
imp 337 89
imp 338 89
imp 332 339
imp 340 89
= 7 328
imp 342 89
all 343
imp 344 89
+ 333 5
= 245 346
imp 347 89
all 348
imp 349 89
imp 350 89
imp 345 351
imp 352 89
imp 353 109
imp 341 354
all 355
all 356
all 357
all 358
all 359
s 51
+ 361 1
* 51 5
s 363
= 362 364
imp 365 89
all 366
imp 367 89
* 1 364
+ 369 51
= 17 370
imp 371 89
all 372
imp 373 89
imp 374 89
imp 368 375
imp 376 89
= 174 0
imp 378 89
all 379
imp 380 89
v n6
* 5 382
s 383
+ 384 1
s 173
* 386 117
s 387
= 385 388
imp 389 89
all 390
imp 391 89
* 1 388
+ 393 383
= 132 394
imp 395 89
all 396
imp 397 89
imp 398 89
imp 392 399
imp 400 89
imp 312 401
imp 381 402
all 403
all 404
+ 266 1
= 406 364
imp 407 89
all 408
imp 409 89
+ 369 117
= 17 411
imp 412 89
all 413
imp 414 89
imp 415 89
imp 410 416
imp 417 89
imp 418 89
imp 405 419
imp 420 89
imp 421 89
imp 377 422
imp 423 89
imp 424 89
all 425
imp 426 89
imp 427 89
all 428
imp 429 89
= 1 51
imp 430 431
all 432
all 433
+ 51 1
= 435 6
imp 436 89
all 437
imp 438 89
all 439
= 284 17
imp 441 89
all 442
imp 443 89
imp 444 89
imp 283 445
imp 446 89
imp 447 89
all 448
imp 449 89
all 450
all 451
imp 321 312
all 453
all 454
all 455
all 456
imp 312 89
all 458
imp 459 89
all 460
all 461
all 462
s 382
= 174 464
imp 465 89
all 466
imp 467 89
v n7
* 5 469
s 470
+ 471 1
= 472 388
imp 473 89
all 474
imp 475 89
+ 393 470
= 132 477
imp 478 89
all 479
imp 480 89
imp 481 89
imp 476 482
imp 483 89
imp 312 484
imp 468 485
all 486
all 487
s 243
* 489 5
s 490
= 406 491
imp 492 89
all 493
imp 494 89
* 1 491
+ 496 117
= 17 497
imp 498 89
all 499
imp 500 89
imp 501 89
imp 495 502
imp 503 89
imp 504 89
imp 488 505
imp 506 89
imp 507 89
imp 377 508
imp 509 89
imp 510 89
all 511
imp 512 89
imp 513 89
all 514
imp 515 89
= 174 469
imp 517 89
all 518
imp 519 89
v n8
* 5 521
s 522
+ 523 1
= 524 388
imp 525 89
all 526
imp 527 89
+ 393 522
= 132 529
imp 530 89
all 531
imp 532 89
imp 533 89
imp 528 534
imp 535 89
imp 312 536
imp 520 537
all 538
all 539
* 246 5
s 541
= 406 542
imp 543 89
all 544
imp 545 89
* 1 542
+ 547 117
= 17 548
imp 549 89
all 550
imp 551 89
imp 552 89
imp 546 553
imp 554 89
imp 555 89
imp 540 556
imp 557 89
imp 558 89
imp 377 559
imp 560 89
imp 561 89
all 562
imp 563 89
imp 564 89
all 565
imp 566 89
* 1 117
= 5 568
imp 569 89
imp 567 570
imp 571 89
imp 572 89
all 573
imp 574 89
imp 516 575
all 576
all 577
all 578
= 244 542
imp 580 89
all 581
imp 582 89
+ 547 132
= 17 584
imp 585 89
all 586
imp 587 89
imp 588 89
imp 583 589
imp 590 89
imp 591 89
imp 540 592
imp 593 89
imp 594 89
imp 377 595
imp 596 89
imp 597 89
all 598
imp 599 89
imp 600 89
all 601
imp 602 89
imp 567 109
imp 603 604
all 605
all 606
all 607
all 608
* 5 245
s 610
+ 611 1
= 612 388
imp 613 89
all 614
imp 615 89
+ 393 610
= 132 617
imp 618 89
all 619
imp 620 89
imp 621 89
imp 616 622
imp 623 89
imp 312 624
imp 381 625
all 626
all 627
imp 377 89
imp 628 629
imp 630 89
imp 631 89
imp 377 632
imp 633 89
imp 634 89
all 635
imp 636 89
imp 637 89
all 638
imp 639 89
all 640
= 435 17
imp 642 89
all 643
imp 644 89
= 435 5
imp 646 89
all 647
imp 648 89
= 435 69
imp 650 89
all 651
imp 652 89
imp 649 653
imp 645 654
all 655
all 656
* 117 1
= 658 17
imp 659 89
all 660
imp 661 89
= 658 69
imp 663 89
all 664
imp 665 89
imp 662 666
all 667
all 668
all 669
imp 178 113
all 671
all 672
= 25 69
imp 674 89
all 675
imp 676 89
imp 649 677
all 678
all 679
= 8 117
imp 681 89
all 682
imp 683 89
= 59 17
imp 685 89
all 686
imp 687 89
imp 684 688
imp 649 689
all 690
imp 126 89
imp 691 692
imp 693 89
imp 694 89
imp 649 695
imp 696 89
imp 697 89
all 698
imp 699 89
all 700
all 701
imp 649 202
all 703
* 5 5
* 5 705
s 706
= 58 707
imp 708 89
all 709
imp 710 89
imp 649 711
all 712
* 117 17
* 714 59
* 153 70
= 715 716
all 717
all 718
all 719
all 720
= 435 132
imp 722 89
all 723
imp 724 89
= 8 132
imp 726 89
all 727
imp 728 89
= 59 245
imp 730 89
all 731
imp 732 89
imp 729 733
imp 649 734
all 735
= 25 117
imp 737 89
all 738
imp 739 89
* 173 245
s 741
* 742 5
* 266 245
s 744
* 745 1
s 746
= 743 747
imp 748 89
all 749
imp 750 89
imp 751 89
all 752
imp 753 89
imp 239 754
imp 740 755
imp 736 756
imp 725 757
all 758
all 759
all 760
all 761
s 70
* 5 763
+ 764 1
* 17 765
s 766
s 69
* 768 763
= 767 769
all 770
all 771
all 772
= 59 117
imp 774 89
all 775
imp 776 89
imp 209 777
imp 649 778
all 779
= 7 117
imp 781 89
all 782
imp 783 89
* 6 132
s 785
* 786 1
* 328 17
s 788
= 787 789
imp 790 89
all 791
imp 792 89
imp 784 793
all 794
imp 795 89
all 796
imp 797 89
imp 780 798
imp 645 799
all 800
all 801
s 271
+ 714 5
* 803 804
+ 17 805
* 1 804
+ 807 17
* 808 266
+ 809 5
= 806 810
all 811
all 812
all 813
all 814
* 328 1
= 816 5
imp 817 89
all 818
imp 819 89
+ 245 5
= 821 334
imp 822 89
all 823
imp 824 89
imp 825 89
imp 332 826
imp 827 89
imp 820 828
imp 341 829
all 830
all 831
all 832
all 833
all 834
= 435 117
imp 836 89
all 837
imp 838 89
= 59 132
imp 840 89
all 841
imp 842 89
imp 684 843
imp 649 844
all 845
= 5 334
imp 847 89
all 848
imp 849 89
imp 850 89
imp 332 851
imp 852 89
= 174 245
imp 854 89
all 855
imp 856 89
* 173 382
s 858
= 7 859
imp 860 89
all 861
imp 862 89
* 1 859
+ 864 5
= 469 865
imp 866 89
all 867
imp 868 89
imp 869 89
imp 863 870
imp 871 89
= 117 865
imp 873 89
all 874
imp 875 89
imp 876 89
imp 863 877
imp 878 89
imp 872 879
imp 857 880
all 881
all 882
imp 883 89
imp 853 884
imp 885 89
imp 886 89
all 887
imp 888 89
imp 684 889
imp 846 890
imp 839 891
all 892
all 893
all 894
all 895
imp 312 729
all 897
all 898
all 899
all 900
= 133 5
imp 902 89
all 903
imp 904 89
* 173 132
s 906
= 7 907
imp 908 89
all 909
imp 910 89
* 1 907
+ 912 5
= 117 913
imp 914 89
all 915
imp 916 89
imp 917 89
imp 911 918
imp 919 89
imp 872 920
imp 857 921
all 922
all 923
imp 924 89
all 925
imp 926 89
imp 905 927
imp 691 928
imp 649 929
all 930
all 931
all 932
all 933
s 251
= 406 935
imp 936 89
all 937
imp 938 89
* 1 935
+ 940 117
= 17 941
imp 942 89
all 943
imp 944 89
imp 945 89
imp 939 946
imp 947 89
= 174 382
imp 949 89
all 950
imp 951 89
* 173 469
s 953
= 7 954
imp 955 89
all 956
imp 957 89
* 1 954
+ 959 5
= 521 960
imp 961 89
all 962
imp 963 89
imp 964 89
imp 958 965
imp 966 89
imp 967 312
imp 952 968
all 969
all 970
imp 971 89
imp 948 972
imp 973 89
imp 974 89
all 975
imp 976 89
imp 977 89
all 978
imp 979 89
all 980
all 981
all 982
all 983
* 173 521
s 985
= 7 986
imp 987 89
all 988
imp 989 89
v n9
* 1 986
+ 992 5
= 991 993
imp 994 89
all 995
imp 996 89
imp 997 89
imp 990 998
imp 999 89
imp 1000 872
imp 857 1001
all 1002
all 1003
= 174 117
imp 1005 89
all 1006
imp 1007 89
= 245 913
imp 1009 89
all 1010
imp 1011 89
imp 1012 89
imp 911 1013
imp 1014 89
imp 1015 872
imp 1008 1016
imp 1004 1017
all 1018
all 1019
all 1020
all 1021
all 1022
all 1023
all 1024
imp 952 485
all 1026
all 1027
imp 948 89
imp 1028 1029
imp 1030 89
imp 1031 89
imp 377 1032
imp 1033 89
imp 1034 89
all 1035
imp 1036 89
imp 1037 89
all 1038
imp 1039 89
* 117 245
s 1041
+ 1042 1
= 1043 491
imp 1044 89
all 1045
imp 1046 89
+ 496 1041
= 17 1048
imp 1049 89
all 1050
imp 1051 89
imp 1052 89
imp 1047 1053
imp 1054 89
imp 1055 89
imp 488 1056
imp 1057 89
imp 1058 89
imp 377 1059
imp 1060 89
imp 1061 89
all 1062
imp 1063 89
imp 1064 89
all 1065
imp 1066 89
imp 1040 1067
all 1068
all 1069
all 1070
imp 1040 89
all 1072
imp 1073 89
all 1074
all 1075
= 70 5
imp 1077 89
all 1078
imp 1079 89
= 658 5
imp 1081 89
all 1082
imp 1083 89
imp 1080 1084
imp 662 1085
all 1086
all 1087
all 1088
* 5 991
s 1090
+ 1091 1
= 1092 388
imp 1093 89
all 1094
imp 1095 89
+ 393 1090
= 132 1097
imp 1098 89
all 1099
imp 1100 89
imp 1101 89
imp 1096 1102
imp 1103 89
imp 312 1104
imp 952 1105
all 1106
all 1107
imp 1108 1029
imp 1109 89
imp 1110 89
imp 377 1111
imp 1112 89
imp 1113 89
all 1114
imp 1115 89
imp 1116 89
all 1117
imp 1118 89
+ 521 382
= 174 1120
imp 1121 89
all 1122
imp 1123 89
imp 1124 1105
all 1125
all 1126
* 245 117
s 1128
+ 1129 1
+ 382 132
s 1131
* 1132 5
s 1133
= 1130 1134
imp 1135 89
all 1136
imp 1137 89
* 1 1134
+ 1139 1128
= 17 1140
imp 1141 89
all 1142
imp 1143 89
imp 1144 89
imp 1138 1145
imp 1146 89
imp 1147 89
imp 1127 1148
imp 1149 89
imp 1150 89
imp 377 1151
imp 1152 89
imp 1153 89
all 1154
imp 1155 89
imp 1156 89
all 1157
imp 1158 89
imp 1119 1159
all 1160
all 1161
imp 1040 1162
all 1163
all 1164
all 1165
= 174 521
imp 1167 89
all 1168
imp 1169 89
imp 1170 1105
all 1171
all 1172
* 464 5
s 1174
= 244 1175
imp 1176 89
all 1177
imp 1178 89
* 1 1175
+ 1180 132
= 17 1181
imp 1182 89
all 1183
imp 1184 89
imp 1185 89
imp 1179 1186
imp 1187 89
imp 1188 89
imp 1173 1189
imp 1190 89
imp 1191 89
imp 377 1192
imp 1193 89
imp 1194 89
all 1195
imp 1196 89
imp 1197 89
all 1198
imp 1199 89
imp 520 1105
all 1201
all 1202
imp 1203 556
imp 1204 89
imp 1205 89
imp 377 1206
imp 1207 89
imp 1208 89
all 1209
imp 1210 89
imp 1211 89
all 1212
imp 1213 89
imp 1214 1080
imp 1200 1215
imp 137 1216
all 1217
all 1218
all 1219
all 1220
all 1221
= 17 0
imp 1223 89
* 714 1
= 1225 153
imp 1226 89
all 1227
imp 1228 89
imp 1229 1080
imp 1224 1230
all 1231
all 1232
all 1233
= 362 245
imp 1235 89
all 1236
imp 1237 89
v n10
* 5 1239
s 1240
+ 1241 1
= 1242 388
imp 1243 89
all 1244
imp 1245 89
+ 393 1240
= 132 1247
imp 1248 89
all 1249
imp 1250 89
imp 1251 89
imp 1246 1252
imp 1253 89
imp 312 1254
imp 520 1255
all 1256
all 1257
imp 1258 556
imp 1259 89
imp 1260 89
imp 377 1261
imp 1262 89
imp 1263 89
all 1264
imp 1265 89
imp 1266 89
all 1267
imp 1268 89
= 64 117
imp 1269 1270
all 1271
* 245 1
= 1273 5
imp 1274 89
all 1275
imp 1276 89
imp 1277 89
= 174 991
imp 1279 89
all 1280
imp 1281 89
imp 1282 1255
all 1283
all 1284
s 469
* 1286 5
s 1287
= 406 1288
imp 1289 89
all 1290
imp 1291 89
* 1 1288
+ 1293 117
= 17 1294
imp 1295 89
all 1296
imp 1297 89
imp 1298 89
imp 1292 1299
imp 1300 89
imp 1301 89
imp 1285 1302
imp 1303 89
imp 1304 89
imp 377 1305
imp 1306 89
imp 1307 89
all 1308
imp 1309 89
imp 1310 89
all 1311
imp 1312 89
imp 1313 843
all 1314
= 133 17
imp 1316 89
all 1317
imp 1318 89
imp 1315 1319
imp 1319 1315
imp 1321 89
imp 1320 1322
imp 1323 89
imp 1278 1324
imp 1272 1325
imp 1224 1326
imp 1238 1327
all 1328
all 1329
all 1330
all 1331
all 1332
+ 245 1
= 1334 51
imp 1335 89
all 1336
imp 1337 89
imp 1338 1223
= 117 0
imp 1340 1223
imp 1170 1255
all 1342
all 1343
= 406 1175
imp 1345 89
all 1346
imp 1347 89
+ 1180 117
= 17 1349
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
imp 1348 1354
imp 1355 89
imp 1356 89
imp 1344 1357
imp 1358 89
imp 1359 89
imp 377 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
* 1 17
= 1369 132
imp 1370 89
imp 1368 1371
imp 1372 89
imp 1373 89
all 1374
imp 1375 89
imp 1340 89
= 1273 17
imp 1378 89
all 1379
imp 1380 89
imp 1381 89
imp 1377 1382
imp 1238 1383
imp 1384 89
imp 1376 1385
imp 1386 89
imp 1387 89
imp 1341 1388
imp 1389 89
imp 1390 89
imp 1339 1391
imp 1392 89
imp 1214 1270
imp 1393 1394
all 1395
all 1396
all 1397
all 1398
all 1399
= 133 51
imp 1401 89
all 1402
imp 1403 89
= 5 0
imp 1404 1405
imp 1223 1405
imp 1270 89
imp 1214 1408
imp 1409 89
imp 1410 89
all 1411
imp 1412 89
= 362 132
imp 1414 89
all 1415
imp 1416 89
* 132 1
= 1418 5
imp 1419 89
all 1420
imp 1421 89
imp 1422 89
imp 1224 1423
imp 1417 1424
imp 1425 89
imp 1413 1426
imp 1427 89
imp 1428 89
imp 1407 1429
imp 1430 89
imp 1431 89
imp 1406 1432
imp 1433 89
all 1394
imp 1434 1435
all 1436
all 1437
all 1438
all 1439
imp 1434 1425
all 1441
all 1442
all 1443
all 1444
imp 1214 843
all 1446
imp 1434 1447
all 1448
all 1449
all 1450
all 1451
= 118 51
imp 1453 89
all 1454
imp 1455 89
imp 1456 1405
= 0 0
imp 1458 1405
= 64 0
imp 1460 89
imp 567 1461
imp 1462 89
imp 1463 89
all 1464
imp 1465 89
= 362 117
imp 1467 89
all 1468
imp 1469 89
imp 1458 89
imp 1084 89
imp 1471 1472
imp 1470 1473
imp 1474 89
imp 1466 1475
imp 1476 89
imp 1477 89
imp 1459 1478
imp 1479 89
imp 1480 89
imp 1457 1481
imp 1482 89
imp 1483 1405
all 1484
all 1485
all 1486
imp 1434 1406
all 1488
all 1489
all 1490
all 1491
+ 382 1
= 1493 51
imp 1494 89
all 1495
imp 1496 89
imp 1497 1340
= 132 0
imp 1499 1340
v n11
* 5 1501
s 1502
+ 1503 1
= 1504 388
imp 1505 89
all 1506
imp 1507 89
+ 393 1502
= 132 1509
imp 1510 89
all 1511
imp 1512 89
imp 1513 89
imp 1508 1514
imp 1515 89
imp 312 1516
imp 1282 1517
all 1518
all 1519
imp 1520 1302
imp 1521 89
imp 1522 89
imp 377 1523
imp 1524 89
imp 1525 89
all 1526
imp 1527 89
imp 1528 89
all 1529
imp 1530 89
= 568 245
imp 1532 89
imp 1531 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
= 362 382
imp 1539 89
all 1540
imp 1541 89
imp 1499 89
* 382 1
= 1544 117
imp 1545 89
all 1546
imp 1547 89
imp 1548 89
imp 1543 1549
imp 1542 1550
imp 1551 89
imp 1538 1552
imp 1553 89
imp 1554 89
imp 1500 1555
imp 1556 89
imp 1557 89
imp 1498 1558
imp 1559 89
imp 1497 1405
imp 1499 1405
imp 520 1517
all 1563
all 1564
imp 1565 556
imp 1566 89
imp 1567 89
imp 377 1568
imp 1569 89
imp 1570 89
all 1571
imp 1572 89
imp 1573 89
all 1574
imp 1575 89
= 64 245
imp 1577 89
imp 1576 1578
imp 1579 89
imp 1580 89
all 1581
imp 1582 89
= 1544 5
imp 1584 89
all 1585
imp 1586 89
imp 1587 89
imp 1543 1588
imp 1542 1589
imp 1590 89
imp 1583 1591
imp 1592 89
imp 1593 89
imp 1562 1594
imp 1595 89
imp 1596 89
imp 1561 1597
imp 1598 89
= 117 5
imp 1599 1600
imp 1560 1601
all 1602
all 1603
all 1604
all 1605
all 1606
all 1607
= 64 132
imp 1609 89
imp 1368 1610
imp 1611 89
imp 1612 89
all 1613
imp 1614 89
imp 1377 1278
imp 1238 1616
imp 1617 89
imp 1615 1618
imp 1619 89
imp 1620 89
imp 1341 1621
imp 1622 89
imp 1623 89
imp 1339 1624
imp 1625 89
imp 1626 89
all 1627
imp 1628 89
imp 1338 1405
imp 1340 1405
imp 1269 1610
imp 1632 89
imp 1633 89
all 1634
imp 1635 89
imp 1636 1618
imp 1637 89
imp 1638 89
imp 1631 1639
imp 1640 89
imp 1641 89
imp 1630 1642
imp 1643 89
imp 1644 89
all 1645
imp 1646 89
imp 1647 109
imp 1629 1648
all 1649
all 1650
all 1651
all 1652
imp 431 89
= 1 117
imp 1654 1655
imp 843 1656
all 1657
imp 1658 89
imp 1470 1659
imp 1660 89
imp 1404 1223
imp 1499 1223
imp 1173 1357
imp 1664 89
imp 1665 89
imp 377 1666
imp 1667 89
imp 1668 89
all 1669
imp 1670 89
imp 1671 89
all 1672
imp 1673 89
imp 1674 1578
imp 1675 89
imp 1676 89
all 1677
imp 1678 89
imp 1543 1423
imp 1417 1680
imp 1681 89
imp 1679 1682
imp 1683 89
imp 1684 89
imp 1663 1685
imp 1686 89
imp 1687 89
imp 1662 1688
imp 1689 89
imp 1690 89
all 1691
imp 1692 89
imp 1661 1693
imp 1661 89
imp 1695 1405
imp 1696 89
imp 1694 1697
imp 1698 89
imp 1214 1578
imp 1700 89
imp 1701 89
all 1702
imp 1703 89
imp 1704 1682
imp 1705 89
imp 1706 89
imp 1562 1707
imp 1708 89
imp 1709 89
imp 1406 1710
imp 1711 89
imp 1712 89
all 1713
imp 1714 89
imp 1661 1715
imp 1695 196
imp 1717 89
imp 1716 1718
imp 1719 89
imp 1720 109
imp 1699 1721
all 1722
all 1723
all 1724
all 1725
imp 1040 843
imp 1699 1727
all 1728
all 1729
all 1730
all 1731
= 406 245
imp 1733 89
all 1734
imp 1735 89
* 132 117
+ 1737 17
= 1738 245
imp 1739 89
imp 1736 1740
imp 1741 89
= 7 245
imp 1743 89
all 1744
imp 1745 89
* 132 5
+ 1747 1
= 1748 245
imp 1749 89
imp 1746 1750
imp 1751 89
= 17 1
imp 1753 89
imp 1600 1754
imp 1755 89
imp 1752 1756
imp 1742 1757
all 1758
all 1759
all 1760
all 1761
all 1762
all 1763
= 7 132
imp 1765 89
all 1766
imp 1767 89
+ 714 1
= 1769 132
imp 1770 89
imp 1768 1771
imp 1772 89
imp 1773 89
all 1774
imp 1775 89
imp 839 1776
imp 1777 89
imp 1407 1778
imp 1779 89
imp 1223 196
+ 153 1
= 1782 132
imp 1783 89
imp 1768 1784
imp 1785 89
imp 1786 89
all 1787
imp 1788 89
imp 839 1789
imp 1790 89
imp 1781 1791
imp 1792 89
imp 1793 109
imp 1780 1794
all 1795
all 1796
all 1797
all 1798
+ 69 1
= 1800 117
imp 1801 89
imp 784 1802
imp 1803 89
imp 1804 1780
all 1805
all 1806
all 1807
all 1808
imp 1040 649
all 1810
all 1811
imp 649 1812
all 1813
imp 1699 1810
all 1815
all 1816
all 1817
all 1818
= 1 132
imp 1654 1820
imp 733 1821
all 1822
imp 1823 89
imp 1417 1824
imp 1825 89
imp 1338 1340
= 245 0
imp 1828 1340
= 64 382
imp 1830 89
imp 1313 1831
imp 1832 89
imp 1833 89
all 1834
imp 1835 89
imp 1828 89
imp 1837 1278
imp 1238 1838
imp 1839 89
imp 1836 1840
imp 1841 89
imp 1842 89
imp 1829 1843
imp 1844 89
imp 1845 89
imp 1827 1846
imp 1847 89
imp 1848 89
all 1849
imp 1850 89
imp 1826 1851
imp 1826 89
imp 1853 1223
imp 1854 89
imp 1852 1855
imp 1856 89
imp 1405 196
= 1800 245
imp 1859 89
imp 784 1860
imp 1861 89
imp 1862 89
all 1863
imp 1864 89
imp 645 1865
imp 1866 89
imp 1858 1867
imp 1868 89
imp 1869 840
imp 603 1870
imp 1857 1871
all 1872
all 1873
all 1874
all 1875
all 1876
= 1747 1
= 1800 469
imp 1879 89
imp 784 1880
imp 1881 89
imp 1882 89
all 1883
imp 1884 89
imp 645 1885
imp 1886 89
imp 1858 1887
imp 1888 89
imp 1258 592
imp 1890 89
imp 1891 89
imp 377 1892
imp 1893 89
imp 1894 89
all 1895
imp 1896 89
imp 1897 89
all 1898
imp 1899 89
= 59 469
imp 1901 89
all 1902
imp 1903 89
= 1 382
imp 1654 1905
imp 1904 1906
all 1907
imp 1908 89
imp 1542 1909
imp 1910 89
+ 469 1
= 1912 51
imp 1913 89
all 1914
imp 1915 89
imp 1916 1340
= 469 0
imp 1918 1340
v n12
* 5 1920
s 1921
+ 1922 1
= 1923 388
imp 1924 89
all 1925
imp 1926 89
+ 393 1921
= 132 1928
imp 1929 89
all 1930
imp 1931 89
imp 1932 89
imp 1927 1933
imp 1934 89
imp 312 1935
imp 1282 1936
all 1937
all 1938
imp 1939 1302
imp 1940 89
imp 1941 89
imp 377 1942
imp 1943 89
imp 1944 89
all 1945
imp 1946 89
imp 1947 89
all 1948
imp 1949 89
= 64 521
imp 1951 89
imp 1950 1952
imp 1953 89
imp 1954 89
all 1955
imp 1956 89
= 362 469
imp 1958 89
all 1959
imp 1960 89
imp 1918 89
* 469 1
= 1963 5
imp 1964 89
all 1965
imp 1966 89
imp 1967 89
imp 1962 1968
imp 1961 1969
imp 1970 89
imp 1957 1971
imp 1972 89
imp 1973 89
imp 1919 1974
imp 1975 89
imp 1976 89
imp 1917 1977
imp 1978 89
imp 1979 89
all 1980
imp 1981 89
imp 1911 1982
imp 1911 89
imp 1984 1223
imp 1985 89
imp 1983 1986
imp 1987 89
= 59 521
imp 1989 89
all 1990
imp 1991 89
= 1 469
imp 1654 1993
imp 1992 1994
all 1995
imp 1996 89
imp 1961 1997
imp 1998 89
+ 521 1
= 2000 51
imp 2001 89
all 2002
imp 2003 89
imp 2004 1499
= 521 0
imp 2006 1499
= 174 1239
imp 2008 89
all 2009
imp 2010 89
v n13
* 5 2012
s 2013
+ 2014 1
= 2015 388
imp 2016 89
all 2017
imp 2018 89
+ 393 2013
= 132 2020
imp 2021 89
all 2022
imp 2023 89
imp 2024 89
imp 2019 2025
imp 2026 89
imp 312 2027
imp 2011 2028
all 2029
all 2030
s 521
* 2032 5
s 2033
= 406 2034
imp 2035 89
all 2036
imp 2037 89
* 1 2034
+ 2039 117
= 17 2040
imp 2041 89
all 2042
imp 2043 89
imp 2044 89
imp 2038 2045
imp 2046 89
imp 2047 89
imp 2031 2048
imp 2049 89
imp 2050 89
imp 377 2051
imp 2052 89
imp 2053 89
all 2054
imp 2055 89
imp 2056 89
all 2057
imp 2058 89
= 64 991
imp 2060 89
imp 2059 2061
imp 2062 89
imp 2063 89
all 2064
imp 2065 89
= 362 521
imp 2067 89
all 2068
imp 2069 89
imp 2006 89
* 521 1
= 2072 5
imp 2073 89
all 2074
imp 2075 89
imp 2076 89
imp 2071 2077
imp 2070 2078
imp 2079 89
imp 2066 2080
imp 2081 89
imp 2082 89
imp 2007 2083
imp 2084 89
imp 2085 89
imp 2005 2086
imp 2087 89
imp 2088 89
all 2089
imp 2090 89
imp 1999 2091
imp 1999 89
imp 2093 1340
imp 2094 89
imp 2092 2095
imp 2096 89
imp 1170 1517
all 2098
all 2099
+ 246 1
= 2101 1175
imp 2102 89
all 2103
imp 2104 89
+ 1180 245
= 17 2106
imp 2107 89
all 2108
imp 2109 89
imp 2110 89
imp 2105 2111
imp 2112 89
imp 2113 89
imp 2100 2114
imp 2115 89
imp 2116 89
imp 377 2117
imp 2118 89
imp 2119 89
all 2120
imp 2121 89
imp 2122 89
all 2123
imp 2124 89
= 1782 521
imp 2126 89
imp 1768 2127
imp 2128 89
imp 2129 89
all 2130
imp 2131 89
imp 839 2132
imp 2133 89
imp 1781 2134
imp 2135 89
= 70 469
imp 2136 2137
imp 2125 2138
imp 2097 2139
= 59 991
imp 2141 89
all 2142
imp 2143 89
= 1 521
imp 1654 2145
imp 2144 2146
all 2147
imp 2148 89
imp 2070 2149
imp 2150 89
+ 991 1
= 2152 51
imp 2153 89
all 2154
imp 2155 89
imp 2156 1828
= 991 0
imp 2158 1828
= 174 1501
imp 2160 89
all 2161
imp 2162 89
v n14
* 5 2164
s 2165
+ 2166 1
= 2167 388
imp 2168 89
all 2169
imp 2170 89
+ 393 2165
= 132 2172
imp 2173 89
all 2174
imp 2175 89
imp 2176 89
imp 2171 2177
imp 2178 89
imp 312 2179
imp 2163 2180
all 2181
all 2182
s 991
* 2184 5
s 2185
= 406 2186
imp 2187 89
all 2188
imp 2189 89
* 1 2186
+ 2191 117
= 17 2192
imp 2193 89
all 2194
imp 2195 89
imp 2196 89
imp 2190 2197
imp 2198 89
imp 2199 89
imp 2183 2200
imp 2201 89
imp 2202 89
imp 377 2203
imp 2204 89
imp 2205 89
all 2206
imp 2207 89
imp 2208 89
all 2209
imp 2210 89
= 64 1239
imp 2212 89
imp 2211 2213
imp 2214 89
imp 2215 89
all 2216
imp 2217 89
= 362 991
imp 2219 89
all 2220
imp 2221 89
imp 2158 89
* 991 1
= 2224 5
imp 2225 89
all 2226
imp 2227 89
imp 2228 89
imp 2223 2229
imp 2222 2230
imp 2231 89
imp 2218 2232
imp 2233 89
imp 2234 89
imp 2159 2235
imp 2236 89
imp 2237 89
imp 2157 2238
imp 2239 89
imp 2240 89
all 2241
imp 2242 89
imp 2151 2243
imp 2151 89
imp 2245 1499
imp 2246 89
imp 2244 2247
imp 2248 89
= 244 1288
imp 2250 89
all 2251
imp 2252 89
+ 1293 132
= 17 2254
imp 2255 89
all 2256
imp 2257 89
imp 2258 89
imp 2253 2259
imp 2260 89
imp 2261 89
imp 1939 2262
imp 2263 89
imp 2264 89
imp 377 2265
imp 2266 89
imp 2267 89
all 2268
imp 2269 89
imp 2270 89
all 2271
imp 2272 89
= 1800 991
imp 2274 89
imp 784 2275
imp 2276 89
imp 2277 89
all 2278
imp 2279 89
imp 645 2280
imp 2281 89
imp 1858 2282
imp 2283 89
imp 2284 1989
imp 2273 2285
imp 2249 2286
all 2287
= 59 1239
imp 2289 89
all 2290
imp 2291 89
= 1 991
imp 1654 2293
imp 2292 2294
all 2295
imp 2296 89
imp 2222 2297
imp 2298 89
+ 1239 1
= 2300 51
imp 2301 89
all 2302
imp 2303 89
imp 2304 1340
= 1239 0
imp 2306 1340
v n15
* 5 2308
s 2309
+ 2310 1
= 2311 388
imp 2312 89
all 2313
imp 2314 89
+ 393 2309
= 132 2316
imp 2317 89
all 2318
imp 2319 89
imp 2320 89
imp 2315 2321
imp 2322 89
imp 312 2323
imp 1282 2324
all 2325
all 2326
imp 2327 1302
imp 2328 89
imp 2329 89
imp 377 2330
imp 2331 89
imp 2332 89
all 2333
imp 2334 89
imp 2335 89
all 2336
imp 2337 89
= 64 1501
imp 2339 89
imp 2338 2340
imp 2341 89
imp 2342 89
all 2343
imp 2344 89
= 362 1239
imp 2346 89
all 2347
imp 2348 89
imp 2306 89
* 1239 1
= 2351 5
imp 2352 89
all 2353
imp 2354 89
imp 2355 89
imp 2350 2356
imp 2349 2357
imp 2358 89
imp 2345 2359
imp 2360 89
imp 2361 89
imp 2307 2362
imp 2363 89
imp 2364 89
imp 2305 2365
imp 2366 89
imp 2367 89
all 2368
imp 2369 89
imp 2299 2370
imp 2299 89
imp 2372 1223
imp 2373 89
imp 2371 2374
imp 2375 89
imp 520 2028
all 2377
all 2378
imp 2379 592
imp 2380 89
imp 2381 89
imp 377 2382
imp 2383 89
imp 2384 89
all 2385
imp 2386 89
imp 2387 89
all 2388
imp 2389 89
= 1800 1239
imp 2391 89
imp 784 2392
imp 2393 89
imp 2394 89
all 2395
imp 2396 89
imp 645 2397
imp 2398 89
imp 1858 2399
imp 2400 89
imp 2401 2141
imp 2390 2402
imp 2376 2403
all 2404
all 2405
= 1501 0
imp 2407 1340
= 64 1920
imp 2409 89
imp 1313 2410
imp 2411 89
imp 2412 89
all 2413
imp 2414 89
imp 2407 89
imp 2416 1278
imp 1238 2417
imp 2418 89
imp 2415 2419
imp 2420 89
imp 2421 89
imp 2408 2422
imp 2423 89
imp 2424 89
imp 1827 2425
imp 2426 89
imp 2427 89
all 2428
imp 2429 89
imp 1826 2430
imp 2431 1855
imp 2432 89
= 1800 1501
imp 2434 89
imp 784 2435
imp 2436 89
imp 2437 89
all 2438
imp 2439 89
imp 645 2440
imp 2441 89
imp 1858 2442
imp 2443 89
imp 2444 2289
imp 603 2445
imp 2433 2446
all 2447
all 2448
all 2449
hyp
spec 1876 382 2451
spec 2450 245 2452
spec 2406 17 2453
spec 2288 5 2454
spec 2140 1 2455
mp 1988 2456 2451
mp 1900 2457 2451
mp 1889 2458 2451
= 1747 64
imp 1285 2262
imp 2461 89
imp 2462 89
imp 377 2463
imp 2464 89
imp 2465 89
all 2466
imp 2467 89
imp 2468 89
all 2469
imp 2470 89
+ 464 1
= 2472 1288
imp 2473 89
all 2474
imp 2475 89
+ 1293 382
= 17 2477
imp 2478 89
all 2479
imp 2480 89
imp 2481 89
imp 2476 2482
imp 2483 89
imp 2484 89
imp 1285 2485
imp 2486 89
imp 2487 89
imp 377 2488
imp 2489 89
imp 2490 89
all 2491
imp 2492 89
imp 2493 89
all 2494
imp 2495 89
imp 2011 1517
all 2497
all 2498
+ 1286 1
= 2500 2034
imp 2501 89
all 2502
imp 2503 89
+ 2039 469
= 17 2505
imp 2506 89
all 2507
imp 2508 89
imp 2509 89
imp 2504 2510
imp 2511 89
imp 2512 89
imp 2499 2513
imp 2514 89
imp 2515 89
imp 377 2516
imp 2517 89
imp 2518 89
all 2519
imp 2520 89
imp 2521 89
all 2522
imp 2523 89
imp 2499 2048
imp 2525 89
imp 2526 89
imp 377 2527
imp 2528 89
imp 2529 89
all 2530
imp 2531 89
imp 2532 89
all 2533
imp 2534 89
= 132 1
imp 2535 2536
imp 2524 2537
imp 2163 1936
all 2539
all 2540
= 244 2186
imp 2542 89
all 2543
imp 2544 89
+ 2191 132
= 17 2546
imp 2547 89
all 2548
imp 2549 89
imp 2550 89
imp 2545 2551
imp 2552 89
imp 2553 89
imp 2541 2554
imp 2555 89
imp 2556 89
imp 377 2557
imp 2558 89
imp 2559 89
all 2560
imp 2561 89
imp 2562 89
all 2563
imp 2564 89
imp 2541 2200
imp 2566 89
imp 2567 89
imp 377 2568
imp 2569 89
imp 2570 89
all 2571
imp 2572 89
imp 2573 89
all 2574
imp 2575 89
imp 2576 109
imp 2565 2577
all 2578
imp 2379 556
imp 2580 89
imp 2581 89
imp 377 2582
imp 2583 89
imp 2584 89
all 2585
imp 2586 89
imp 2587 89
all 2588
imp 2589 89
imp 2590 109
imp 2390 2591
all 2592
all 2593
spec 608 245 2451
spec 2594 132 2595
spec 2579 117 2596
spec 2538 5 2597
mp 2496 2598 2451
imp 857 1517
all 2600
all 2601
* 266 5
s 2603
= 2101 2604
imp 2605 89
all 2606
imp 2607 89
* 1 2604
+ 2609 245
= 17 2610
imp 2611 89
all 2612
imp 2613 89
imp 2614 89
imp 2608 2615
imp 2616 89
imp 2617 89
imp 2602 2618
imp 2619 89
imp 2620 89
imp 377 2621
imp 2622 89
imp 2623 89
all 2624
imp 2625 89
imp 2626 89
all 2627
imp 2628 89
= 1 245
imp 1916 1828
imp 1918 1828
imp 2576 1952
imp 2633 89
imp 2634 89
all 2635
imp 2636 89
imp 2637 1971
imp 2638 89
imp 2639 89
imp 2632 2640
imp 2641 89
imp 2642 89
imp 2631 2643
imp 2644 89
imp 2645 89
all 2646
imp 2647 89
imp 1911 2648
imp 1984 1499
imp 2650 89
imp 2649 2651
imp 2652 89
= 382 0
imp 2004 2654
imp 2006 2654
= 174 1920
imp 2657 89
all 2658
imp 2659 89
imp 2660 2028
all 2661
all 2662
s 1239
* 2664 5
s 2665
= 406 2666
imp 2667 89
all 2668
imp 2669 89
* 1 2666
+ 2671 117
= 17 2672
imp 2673 89
all 2674
imp 2675 89
imp 2676 89
imp 2670 2677
imp 2678 89
imp 2679 89
imp 2663 2680
imp 2681 89
imp 2682 89
imp 377 2683
imp 2684 89
imp 2685 89
all 2686
imp 2687 89
imp 2688 89
all 2689
imp 2690 89
imp 2691 2061
imp 2692 89
imp 2693 89
all 2694
imp 2695 89
imp 2696 2080
imp 2697 89
imp 2698 89
imp 2656 2699
imp 2700 89
imp 2701 89
imp 2655 2702
imp 2703 89
imp 2704 89
all 2705
imp 2706 89
imp 1999 2707
imp 2093 1828
imp 2709 89
imp 2708 2710
imp 2711 89
imp 2004 1405
imp 2006 1405
imp 2590 2061
imp 2715 89
imp 2716 89
all 2717
imp 2718 89
imp 2719 2080
imp 2720 89
imp 2721 89
imp 2714 2722
imp 2723 89
imp 2724 89
imp 2713 2725
imp 2726 89
imp 2727 89
all 2728
imp 2729 89
imp 1999 2730
imp 2093 196
imp 2732 89
imp 2731 2733
imp 2734 89
= 245 1
imp 2735 2736
imp 2712 2737
imp 2156 1223
imp 2158 1223
imp 1170 2180
all 2741
all 2742
imp 2743 1357
imp 2744 89
imp 2745 89
imp 377 2746
imp 2747 89
imp 2748 89
all 2749
imp 2750 89
imp 2751 89
all 2752
imp 2753 89
imp 2754 2213
imp 2755 89
imp 2756 89
all 2757
imp 2758 89
imp 2759 2232
imp 2760 89
imp 2761 89
imp 2740 2762
imp 2763 89
imp 2764 89
imp 2739 2765
imp 2766 89
imp 2767 89
all 2768
imp 2769 89
imp 2151 2770
imp 2245 1405
imp 2772 89
imp 2771 2773
imp 2774 89
imp 2156 1405
imp 2158 1405
imp 520 2180
all 2778
all 2779
imp 2780 556
imp 2781 89
imp 2782 89
imp 377 2783
imp 2784 89
imp 2785 89
all 2786
imp 2787 89
imp 2788 89
all 2789
imp 2790 89
imp 2791 2213
imp 2792 89
imp 2793 89
all 2794
imp 2795 89
imp 2796 2232
imp 2797 89
imp 2798 89
imp 2777 2799
imp 2800 89
imp 2801 89
imp 2776 2802
imp 2803 89
imp 2804 89
all 2805
imp 2806 89
imp 2151 2807
imp 2245 196
imp 2809 89
imp 2808 2810
imp 2811 89
imp 2812 109
imp 2775 2813
all 2814
imp 2306 1223
imp 1674 2340
imp 2817 89
imp 2818 89
all 2819
imp 2820 89
imp 2350 1423
imp 1417 2822
imp 2823 89
imp 2821 2824
imp 2825 89
imp 2826 89
imp 2816 2827
imp 2828 89
imp 2829 89
imp 1662 2830
imp 2831 89
imp 2832 89
all 2833
imp 2834 89
imp 1661 2835
imp 2836 1697
imp 2837 89
imp 2306 1405
imp 1214 2340
imp 2840 89
imp 2841 89
all 2842
imp 2843 89
imp 2844 2824
imp 2845 89
imp 2846 89
imp 2839 2847
imp 2848 89
imp 2849 89
imp 1406 2850
imp 2851 89
imp 2852 89
all 2853
imp 2854 89
imp 1661 2855
imp 2856 1718
imp 2857 89
imp 2858 109
imp 2838 2859
all 2860
all 2861
spec 1725 382 2451
spec 2862 245 2863
spec 2815 132 2864
spec 2738 17 2865
mp 2653 2866 2451
mp 1988 2867 2451
refl 132
law 2869
subst 2630 132 17 2868 2870
subst 2629 17 132 2871 2451
mp 2471 2599 2872
refl 658
law 2874
subst 2460 117 5 2873 2875
subst 1878 59 382 2459 2876
intro 2877
intro 2878
intro 2879
intro 2880
intro 2881
gen 2882
gen 2883
gen 2884
gen 2885
gen 2886
gen 2887
gen 2888
intro 2889
= 70 245
imp 2891 89
all 2892
= 59 382
imp 2894 89
all 2895
imp 2896 89
imp 1654 2630
imp 2897 2898
all 2899
imp 2900 89
imp 1238 2901
imp 2902 89
imp 1497 1499
imp 2654 1499
= 64 469
imp 2906 89
imp 2535 2907
imp 2908 89
imp 2909 89
all 2910
imp 2911 89
imp 2654 89
imp 2913 1588
imp 1542 2914
imp 2915 89
imp 2912 2916
imp 2917 89
imp 2918 89
imp 2905 2919
imp 2920 89
imp 2921 89
imp 2904 2922
imp 2923 89
imp 2924 89
all 2925
imp 2926 89
imp 2903 2927
imp 2903 89
imp 2929 1340
imp 2930 89
imp 2928 2931
imp 2932 89
imp 1674 2897
imp 2933 2934
imp 1916 1223
imp 1918 1223
imp 1170 1936
all 2938
all 2939
imp 2940 1357
imp 2941 89
imp 2942 89
imp 377 2943
imp 2944 89
imp 2945 89
all 2946
imp 2947 89
imp 2948 89
all 2949
imp 2950 89
imp 2951 1952
imp 2952 89
imp 2953 89
all 2954
imp 2955 89
imp 2956 1971
imp 2957 89
imp 2958 89
imp 2937 2959
imp 2960 89
imp 2961 89
imp 2936 2962
imp 2963 89
imp 2964 89
all 2965
imp 2966 89
imp 1911 2967
imp 1984 1405
imp 2969 89
imp 2968 2970
imp 2971 89
imp 952 1255
all 2973
all 2974
imp 2975 1029
imp 2976 89
imp 2977 89
imp 377 2978
imp 2979 89
imp 2980 89
all 2981
imp 2982 89
imp 2983 89
all 2984
imp 2985 89
imp 2986 1904
imp 2972 2987
all 2988
imp 2006 1223
imp 1674 2061
imp 2991 89
imp 2992 89
all 2993
imp 2994 89
imp 2071 1423
imp 1417 2996
imp 2997 89
imp 2995 2998
imp 2999 89
imp 3000 89
imp 2990 3001
imp 3002 89
imp 3003 89
imp 1662 3004
imp 3005 89
imp 3006 89
all 3007
imp 3008 89
imp 1661 3009
imp 3010 1697
imp 3011 89
imp 1040 1992
imp 3012 3013
all 3014
all 3015
spec 1731 132 2451
spec 3016 117 3017
spec 2989 17 3018
spec 2935 5 3019
mp 1857 3020 2451
mp 603 3021 2451
= 69 245
= 658 382
= 1 17
= 1782 382
imp 3026 89
imp 1768 3027
imp 3028 89
imp 3029 89
all 3030
imp 3031 89
imp 839 3032
imp 3033 89
imp 1781 3034
imp 3035 89
= 1769 382
imp 3037 89
imp 1768 3038
imp 3039 89
imp 3040 89
all 3041
imp 3042 89
imp 839 3043
imp 3044 89
imp 1407 3045
imp 3046 89
+ 1737 1
= 3048 469
imp 3049 89
imp 1746 3050
imp 3051 89
imp 3052 89
all 3053
imp 3054 89
imp 725 3055
imp 3056 89
imp 1341 3057
imp 3058 89
imp 1340 196
= 1748 469
imp 3061 89
imp 1746 3062
imp 3063 89
imp 3064 89
all 3065
imp 3066 89
imp 725 3067
imp 3068 89
imp 3060 3069
imp 3070 89
imp 3071 1753
imp 3059 3072
= 435 245
imp 3074 89
all 3075
imp 3076 89
= 7 382
imp 3078 89
all 3079
imp 3080 89
* 245 17
+ 3082 1
= 3083 521
imp 3084 89
imp 3081 3085
imp 3086 89
imp 3087 89
all 3088
imp 3089 89
imp 3077 3090
imp 3091 89
imp 1562 3092
imp 3093 89
imp 1499 196
* 245 5
+ 3096 1
= 3097 521
imp 3098 89
imp 3081 3099
imp 3100 89
imp 3101 89
all 3102
imp 3103 89
imp 3077 3104
imp 3105 89
imp 3095 3106
imp 3107 89
imp 3108 109
imp 3094 3109
all 3110
= 1769 991
imp 3112 89
imp 1768 3113
imp 3114 89
imp 3115 89
all 3116
imp 3117 89
imp 839 3118
imp 3119 89
imp 1407 3120
imp 3121 89
= 1782 991
imp 3123 89
imp 1768 3124
imp 3125 89
imp 3126 89
all 3127
imp 3128 89
imp 839 3129
imp 3130 89
imp 1781 3131
imp 3132 89
imp 3133 109
imp 3122 3134
all 3135
all 3136
spec 1798 245 2451
spec 3137 17 3138
spec 3111 5 3139
spec 3073 1 3140
mp 3047 3141 2451
+ 70 0
= 3143 245
imp 3144 89
imp 839 3145
imp 3146 89
= 152 469
imp 3148 89
imp 1746 3149
imp 3150 89
imp 3151 89
all 3152
imp 3153 89
imp 725 3154
imp 3155 89
imp 1631 3156
imp 3157 89
imp 3029 3158
imp 3064 3094
all 3160
= 1800 521
imp 3162 89
imp 784 3163
imp 3164 89
imp 3165 3122
all 3166
all 3167
spec 1808 245 2451
spec 3168 17 3169
spec 3161 1 3170
spec 3159 0 3171
imp 1173 2114
imp 3173 89
imp 3174 89
imp 377 3175
imp 3176 89
imp 3177 89
all 3178
imp 3179 89
imp 3180 89
all 3181
imp 3182 89
imp 1313 649
imp 2653 3184
imp 2004 1223
imp 1170 2028
all 3187
all 3188
imp 3189 1357
imp 3190 89
imp 3191 89
imp 377 3192
imp 3193 89
imp 3194 89
all 3195
imp 3196 89
imp 3197 89
all 3198
imp 3199 89
imp 3200 2061
imp 3201 89
imp 3202 89
all 3203
imp 3204 89
imp 3205 2080
imp 3206 89
imp 3207 89
imp 2990 3208
imp 3209 89
imp 3210 89
imp 3186 3211
imp 3212 89
imp 3213 89
all 3214
imp 3215 89
imp 1999 3216
imp 2093 1405
imp 3218 89
imp 3217 3219
imp 3220 89
imp 952 1517
all 3222
all 3223
imp 3224 1029
imp 3225 89
imp 3226 89
imp 377 3227
imp 3228 89
imp 3229 89
all 3230
imp 3231 89
imp 3232 89
all 3233
imp 3234 89
imp 3235 649
imp 3221 3236
all 3237
imp 1674 2213
imp 3239 89
imp 3240 89
all 3241
imp 3242 89
imp 2223 1423
imp 1417 3244
imp 3245 89
imp 3243 3246
imp 3247 89
imp 3248 89
imp 2740 3249
imp 3250 89
imp 3251 89
imp 1662 3252
imp 3253 89
imp 3254 89
all 3255
imp 3256 89
imp 1661 3257
imp 3258 1697
imp 3259 89
imp 3260 1810
all 3261
all 3262
spec 1818 245 2451
spec 3263 132 3264
spec 3238 117 3265
spec 3185 17 3266
mp 2933 3267 2451
mp 3183 3268 2451
mp 839 2451 3269
+ 153 0
= 3271 1
= 1 153
= 658 568
spec 66 17 2451
spec 3274 1 3275
refl 70
law 3277
subst 3273 70 1369 3276 3278
+ 1369 0
add0 1369
law 3281
+ 1 0
= 3271 3283
refl 3143
law 3285
subst 3284 70 1369 3276 3286
subst 3272 3280 1369 3282 3287
subst 3272 1369 70 3279 3288
subst 3272 70 245 2451 3289
mp 3144 3270 3290
intro 3291
mp 3147 3172 3292
mp 3036 3142 3293
refl 5
law 3295
subst 3025 5 1 3294 3296
subst 3024 1 5 3297 2451
mp 3023 2451 3298
intro 3299
gen 3300
mp 2893 3022 3301
intro 3302
dne 3303
intro 3304
intro 3305
intro 3306
gen 3307
gen 3308
gen 3309
gen 3310
gen 3311
mp 1877 2890 3312
intro 3313
= 1 5
imp 381 485
all 3316
all 3317
imp 3318 419
imp 3319 89
imp 3320 89
imp 377 3321
imp 3322 89
imp 3323 89
all 3324
imp 3325 89
imp 3326 89
all 3327
imp 3328 89
imp 381 537
all 3330
all 3331
imp 3332 419
imp 3333 89
imp 3334 89
imp 377 3335
imp 3336 89
imp 3337 89
all 3338
imp 3339 89
imp 3340 89
all 3341
imp 3342 89
imp 3343 431
spec 433 17 2451
spec 3344 1 3345
imp 857 537
all 3347
all 3348
= 244 2604
imp 3350 89
all 3351
imp 3352 89
+ 2609 132
= 17 3354
imp 3355 89
all 3356
imp 3357 89
imp 3358 89
imp 3353 3359
imp 3360 89
imp 3361 89
imp 3349 3362
imp 3363 89
imp 3364 89
imp 377 3365
imp 3366 89
imp 3367 89
all 3368
imp 3369 89
imp 3370 89
all 3371
imp 3372 89
mp 1696 2451 2451
intro 3374
intro 3375
mp 1698 2451 3376
intro 3377
dne 3378
mp 1695 3379 2451
subst 3373 5 0 3380 2451
mp 3329 3346 3381
refl 1
law 3383
subst 3315 1 51 3382 3384
spec 439 0 2451
subst 649 51 1 3385 3386
mp 649 2451 3387
intro 3388
imp 567 649
imp 1119 649
all 3391
spec 1813 17 2451
= 435 361
imp 3394 89
all 3395
imp 3396 89
= 362 5
imp 3398 89
all 3399
imp 3400 89
imp 3401 649
imp 3397 3402
imp 113 649
imp 645 3404
all 3405
spec 130 51 2451
spec 3406 361 3407
spec 3403 17 3408
spec 107 51 2451
mp 3397 3409 3410
mp 1470 2451 2451
intro 3412
intro 3413
mp 1660 2451 3414
intro 3415
dne 3416
mp 1470 3411 3417
mp 839 3393 3418
spec 3392 5 3419
spec 3390 1 3420
mp 1040 3421 2451
mp 649 2451 3422
intro 3423
mp 1695 3389 3424
intro 3425
dne 3426
intro 3427
intro 3428
gen 3429
gen 3430
gen 3431
gen 3432
mp 1819 3314 3433
intro 3434
imp 516 649
all 3436
imp 1811 3437
all 3438
imp 430 649
all 3440
ind 1811
imp 3329 431
spec 433 5 2451
spec 3443 1 3444
mp 430 3445 2451
subst 3315 1 51 3446 3384
spec 97 51 2451
subst 649 51 1 3447 3448
intro 3449
gen 3450
mp 3441 3442 3451
= 174 1286
imp 3453 89
all 3454
imp 3455 89
imp 3456 537
all 3457
all 3458
s 246
* 3460 5
s 3461
= 406 3462
imp 3463 89
all 3464
imp 3465 89
* 1 3462
+ 3467 117
= 17 3468
imp 3469 89
all 3470
imp 3471 89
imp 3472 89
imp 3466 3473
imp 3474 89
imp 3475 89
imp 3459 3476
imp 3477 89
imp 3478 89
imp 377 3479
imp 3480 89
imp 3481 89
all 3482
imp 3483 89
imp 3484 89
all 3485
imp 3486 89
* 1 132
= 5 3488
imp 3489 89
imp 1674 3490
imp 3491 89
imp 3492 89
all 3493
imp 3494 89
imp 3487 3495
imp 468 1105
all 3497
all 3498
imp 3499 505
imp 3500 89
imp 3501 89
imp 377 3502
imp 3503 89
imp 3504 89
all 3505
imp 3506 89
imp 3507 89
all 3508
imp 3509 89
* 1 245
= 5 3511
imp 3512 89
imp 1269 3513
imp 3514 89
imp 3515 89
all 3516
imp 3517 89
imp 3510 3518
all 3519
spec 578 17 2451
spec 3520 5 3521
spec 3496 1 3522
mp 516 3523 2451
mp 569 2451 2451
intro 3525
intro 3526
mp 571 2451 3527
intro 3528
dne 3529
subst 3025 5 568 3530 3296
spec 656 1 2451
spec 655 117 3532
imp 1674 649
spec 3534 1 2451
mp 567 2451 2451
intro 3536
intro 3537
mp 571 2451 3538
intro 3539
dne 3540
mp 567 3535 3541
mp 649 3533 3542
mp 725 3543 2451
subst 649 568 5 3531 3544
mp 645 2451 3545
intro 3546
gen 3547
mp 574 3524 3548
intro 3549
dne 3550
intro 3551
gen 3552
intro 3553
gen 3554
mp 3439 3452 3555
intro 3556
gen 3557
mp 1814 3435 3558
intro 3559
= 0 17
= 0 1
imp 3562 89
imp 649 3563
spec 194 0 2451
spec 3564 17 3565
= 435 173
imp 3567 89
all 3568
imp 3569 89
imp 191 649
imp 3570 3571
spec 3406 198 3407
spec 3572 17 3573
imp 102 439
spec 180 0 2451
spec 3575 1 3576
spec 102 1 2451
mp 102 3577 3578
mp 439 3574 3579
mp 784 2451 2451
intro 3581
intro 3582
mp 1803 2451 3583
intro 3584
dne 3585
mp 784 3580 3586
mp 839 3566 3587
refl 17
law 3589
subst 1655 17 0 2451 3590
mp 3561 3588 3591
intro 3592
dne 3593
intro 3594
mp 1407 2451 3595
spec 1774 1 2451
mp 1804 3597 2451
intro 3598
intro 3599
mp 1777 3596 3600
intro 3601
intro 3602
gen 3603
gen 3604
gen 3605
gen 3606
mp 1809 3560 3607
intro 3608
mp 1777 2451 2451
intro 3610
intro 3611
mp 1779 2451 3612
intro 3613
dne 3614
imp 3561 89
= 2 117
imp 3617 89
all 3618
imp 3619 89
imp 3563 649
imp 102 3621
spec 215 0 2451
spec 3622 17 3623
spec 102 17 2451
mp 3620 3624 3625
refl 0
law 3627
subst 196 0 17 2451 3628
mp 1223 2451 3629
intro 3630
mp 3616 3626 3631
mp 839 3615 3632
= 152 245
imp 3634 89
imp 1746 3635
imp 3636 89
imp 3637 89
all 3638
imp 3639 89
imp 725 3640
imp 3641 89
imp 1631 3642
mp 3641 2451 2451
intro 3644
intro 3645
mp 3643 2451 3646
intro 3647
dne 3648
= 0 117
imp 3650 89
= 2 132
imp 3652 89
all 3653
imp 3654 89
spec 3622 117 3623
spec 102 117 2451
mp 3655 3656 3657
subst 196 0 117 2451 3628
mp 1340 2451 3659
intro 3660
mp 3651 3658 3661
mp 725 3649 3662
= 117 17
imp 3664 192
+ 1737 5
= 3666 245
imp 3667 89
imp 857 3668
imp 3669 89
= 406 382
imp 3671 89
all 3672
imp 3673 89
* 245 132
+ 3675 17
= 3676 382
imp 3677 89
imp 3674 3678
imp 3679 89
+ 1128 1
= 3681 382
imp 3682 89
imp 3081 3683
imp 3684 89
= 132 117
imp 3686 1754
imp 3687 89
imp 3685 3688
imp 3680 3689
= 244 469
imp 3691 89
all 3692
imp 3693 89
* 382 245
+ 3695 117
= 3696 469
imp 3697 89
imp 3694 3698
imp 3699 89
= 7 469
imp 3701 89
all 3702
imp 3703 89
* 382 5
+ 3705 1
= 3706 469
imp 3707 89
imp 3704 3708
imp 3709 89
= 245 5
= 117 1
imp 3712 89
imp 3711 3713
imp 3714 89
imp 3710 3715
imp 3700 3716
all 3717
= 406 521
imp 3719 89
all 3720
imp 3721 89
* 469 382
+ 3723 17
= 3724 521
imp 3725 89
imp 3722 3726
imp 3727 89
= 7 521
imp 3729 89
all 3730
imp 3731 89
* 469 5
+ 3733 1
= 3734 521
imp 3735 89
imp 3732 3736
imp 3737 89
= 382 5
imp 3739 1754
imp 3740 89
imp 3738 3741
imp 3728 3742
all 3743
all 3744
= 406 991
imp 3746 89
all 3747
imp 3748 89
* 521 117
+ 3750 17
= 3751 991
imp 3752 89
imp 3749 3753
imp 3754 89
= 7 991
imp 3756 89
all 3757
imp 3758 89
* 521 5
+ 3760 1
= 3761 991
imp 3762 89
imp 3759 3763
imp 3764 89
imp 3765 1756
imp 3755 3766
all 3767
all 3768
all 3769
= 1738 1239
imp 3771 89
imp 1736 3772
imp 3773 89
= 1748 1239
imp 3775 89
imp 1746 3776
imp 3777 89
imp 3778 1756
imp 3774 3779
all 3780
all 3781
all 3782
all 3783
spec 1763 245 2451
spec 3784 132 3785
spec 3770 117 3786
spec 3745 5 3787
spec 3718 17 3788
spec 3690 1 3789
mp 3670 3790 2451
mp 3637 3791 2451
mp 3664 2451 2451
intro 3793
intro 3794
mp 3665 3792 3795
intro 3796
dne 3797
intro 3798
mp 3634 2451 2451
intro 3800
intro 3801
mp 3636 2451 3802
intro 3803
dne 3804
mp 3634 3799 3805
intro 3806
mp 1746 2451 2451
intro 3808
intro 3809
mp 3636 2451 3810
intro 3811
dne 3812
mp 1746 3807 3813
intro 3814
mp 3637 3815 2451
mp 3664 2451 3816
intro 3817
gen 3818
mp 3639 3663 3819
intro 3820
dne 3821
intro 3822
mp 1770 2451 2451
intro 3824
intro 3825
mp 1772 2451 3826
intro 3827
dne 3828
mp 1770 3823 3829
intro 3830
mp 1768 2451 2451
intro 3832
intro 3833
mp 1772 2451 3834
intro 3835
dne 3836
mp 1768 3831 3837
intro 3838
mp 1773 3839 2451
mp 37 2451 3840
intro 3841
gen 3842
mp 1775 3633 3843
intro 3844
dne 3845
mp 109 2451 3846
intro 3847
mp 1781 2451 2451
intro 3849
intro 3850
mp 1792 2451 3851
intro 3852
dne 3853
mp 1223 3854 2451
subst 3315 1 0 3855 3384
mp 1407 2451 2451
intro 3857
intro 3858
mp 1779 2451 3859
intro 3860
dne 3861
mp 1223 3862 2451
subst 1753 0 1 3856 3863
mp 109 2451 3864
intro 3865
mp 1224 3848 3866
intro 3867
dne 3868
intro 3869
intro 3870
gen 3871
gen 3872
gen 3873
gen 3874
mp 1799 3609 3875
intro 3876
= 245 198
imp 3878 89
all 3879
spec 703 132 2451
= 435 266
imp 3882 89
all 3883
imp 3884 89
= 435 243
imp 3886 89
all 3887
imp 3888 89
= 244 5
imp 3890 89
all 3891
imp 3892 89
imp 3893 649
imp 3889 3894
spec 3406 173 3407
spec 3895 132 3896
spec 3575 17 3576
mp 3620 3898 3625
mp 3885 3897 3899
mp 1736 2451 2451
intro 3901
intro 3902
mp 1741 2451 3903
intro 3904
dne 3905
mp 1736 3900 3906
mp 3077 3881 3907
= 132 17
imp 1600 89
imp 3909 3910
imp 3911 89
= 244 6
imp 3913 89
all 3914
imp 3915 89
* 198 132
+ 3917 117
= 3918 382
imp 3919 89
imp 3916 3920
imp 3921 89
* 198 17
+ 3923 5
= 3924 382
imp 3925 89
imp 178 3926
imp 3927 89
= 118 245
imp 3929 89
all 3930
imp 3931 89
= 1334 117
imp 3933 89
all 3934
imp 3935 89
= 1493 5
imp 3937 89
all 3938
imp 3939 89
= 8 382
imp 3941 89
all 3942
imp 3943 89
imp 3944 2736
imp 3940 3945
spec 219 132 2451
spec 3946 17 3947
= 406 173
imp 3949 89
all 3950
imp 3951 89
* 6 117
+ 3953 17
= 3954 469
+ 58 132
= 3956 469
imp 3957 729
imp 3955 3958
imp 3952 3959
= 244 266
imp 3961 89
all 3962
imp 3963 89
* 173 5
+ 3965 117
= 3966 521
* 173 1
+ 3968 245
= 3969 521
imp 3970 209
imp 3967 3971
imp 3964 3972
all 3973
= 2101 243
imp 3975 89
all 3976
imp 3977 89
+ 2603 132
= 3979 991
= 272 991
imp 3981 209
imp 3980 3982
imp 3978 3983
all 3984
all 3985
= 252 1239
= 255 1239
imp 3988 209
imp 3987 3989
imp 250 3990
all 3991
all 3992
all 3993
= 252 1501
= 255 1501
imp 3996 209
imp 3995 3997
imp 250 3998
all 3999
all 4000
all 4001
all 4002
spec 264 382 2451
spec 4003 1 4004
spec 3994 5 4005
spec 3986 117 4006
spec 3974 17 4007
spec 3960 132 4008
mp 178 4009 2451
mp 3925 4010 2451
mp 3919 4011 2451
mp 3936 3948 4012
= 2101 173
imp 4014 89
all 4015
imp 4016 89
* 6 245
+ 4018 132
= 4019 469
+ 58 17
= 4021 469
imp 4022 3944
imp 4020 4023
imp 4017 4024
= 2472 266
imp 4026 89
all 4027
imp 4028 89
+ 3965 245
= 4030 521
+ 3968 117
= 4032 521
imp 4033 209
imp 4031 4034
imp 4029 4035
all 4036
= 2500 243
imp 4038 89
all 4039
imp 4040 89
+ 2603 382
= 4042 991
imp 4043 3982
imp 4041 4044
all 4045
all 4046
spec 3994 117 4005
spec 4047 5 4048
spec 4037 132 4049
spec 4025 17 4050
mp 3916 4051 2451
mp 3919 4052 2451
mp 3925 4053 2451
mp 3932 4013 4054
mp 3909 2451 4055
+ 3917 5
= 3918 4057
+ 1 132
= 4059 42
imp 4060 3909
+ 1 245
= 4062 13
imp 4063 3711
all 4064
spec 46 117 2451
spec 4065 5 4066
spec 4061 3917 4067
= 4019 1
= 469 1
= 3954 4021
subst 2630 132 17 4055 2870
refl 3924
law 4073
subst 4071 17 132 4072 4074
= 1 3954
subst 4076 3924 382 2451 4074
subst 4070 3924 4057 4075 4077
subst 4069 382 4057 4078 2451
mp 4058 4068 4079
mp 1600 4056 4080
intro 4081
intro 4082
mp 3925 2451 2451
intro 4084
intro 4085
mp 3927 2451 4086
intro 4087
dne 4088
mp 3925 4083 4089
intro 4090
mp 178 2451 2451
intro 4092
intro 4093
mp 3927 2451 4094
intro 4095
dne 4096
mp 178 4091 4097
intro 4098
= 406 5
imp 4100 89
all 4101
imp 4102 89
+ 568 17
= 4104 469
imp 4105 89
imp 4103 4106
imp 4107 89
subst 4108 245 198 2451 2451
mp 3928 4099 4109
intro 4110
mp 3919 2451 2451
intro 4112
intro 4113
mp 3921 2451 4114
intro 4115
dne 4116
mp 3919 4111 4117
intro 4118
mp 3916 2451 2451
intro 4120
intro 4121
mp 3921 2451 4122
intro 4123
dne 4124
mp 3916 4119 4125
intro 4126
= 2101 5
imp 4128 89
all 4129
imp 4130 89
+ 3511 132
= 4132 469
imp 4133 89
imp 4131 4134
imp 4135 89
subst 4136 245 198 2451 2451
mp 3922 4127 4137
mp 3912 2451 4138
intro 4139
gen 4140
mp 3880 3908 4141
intro 4142
dne 4143
intro 4144
intro 4145
gen 4146
gen 4147
gen 4148
gen 4149
gen 4150
gen 4151
mp 1764 3877 4152
intro 4153
spec 92 117 2451
subst 733 51 1 3385 4155
mp 843 2451 4156
intro 4157
mp 1694 2451 2451
intro 4159
intro 4160
mp 1698 2451 4161
intro 4162
dne 4163
mp 1661 4164 2451
imp 2893 89
spec 2892 1 2451
= 1369 382
imp 4168 89
imp 1313 4169
imp 4170 89
imp 4171 89
all 4172
imp 4173 89
imp 1837 1382
imp 1238 4175
imp 4176 89
imp 4174 4177
imp 4178 89
imp 4179 89
imp 1829 4180
imp 4181 89
imp 4182 89
imp 1827 4183
imp 4184 89
imp 1674 1577
imp 4185 4186
= 1369 469
imp 4188 89
imp 2535 4189
imp 4190 89
imp 4191 89
all 4192
imp 4193 89
= 1544 17
imp 4195 89
all 4196
imp 4197 89
imp 4198 89
imp 2913 4199
imp 1542 4200
imp 4201 89
imp 4194 4202
imp 4203 89
imp 4204 89
imp 2905 4205
imp 4206 89
imp 4207 89
imp 2904 4208
imp 4209 89
imp 1313 1830
imp 4210 4211
all 4212
= 1369 521
imp 4214 89
imp 2951 4215
imp 4216 89
imp 4217 89
all 4218
imp 4219 89
= 1963 17
imp 4221 89
all 4222
imp 4223 89
imp 4224 89
imp 1962 4225
imp 1961 4226
imp 4227 89
imp 4220 4228
imp 4229 89
imp 4230 89
imp 2937 4231
imp 4232 89
imp 4233 89
imp 2936 4234
imp 4235 89
imp 1576 2906
imp 4236 4237
all 4238
all 4239
imp 3200 1371
imp 4241 89
imp 4242 89
all 4243
imp 4244 89
= 2072 17
imp 4246 89
all 4247
imp 4248 89
imp 4249 89
imp 1377 4250
imp 2070 4251
imp 4252 89
imp 4245 4253
imp 4254 89
imp 4255 89
imp 1341 4256
imp 4257 89
imp 4258 89
imp 3186 4259
imp 4260 89
imp 520 1936
all 4262
all 4263
imp 4264 556
imp 4265 89
imp 4266 89
imp 377 4267
imp 4268 89
imp 4269 89
all 4270
imp 4271 89
imp 4272 89
all 4273
imp 4274 89
imp 4275 1270
imp 4261 4276
all 4277
all 4278
all 4279
spec 1399 117 2451
spec 4280 132 4281
spec 4240 17 4282
spec 4213 1 4283
spec 4187 5 4284
mp 1690 4285 2451
mp 603 4286 2451
mp 840 4167 4287
intro 4288
mp 4166 2451 4289
intro 4290
gen 4291
mp 1692 4165 4292
intro 4293
dne 4294
mp 843 2451 4295
intro 4296
mp 1695 4158 4297
intro 4298
dne 4299
intro 4300
intro 4301
gen 4302
gen 4303
gen 4304
gen 4305
mp 1732 4154 4306
intro 4307
mp 1717 2451 2451
intro 4309
intro 4310
mp 1719 2451 4311
intro 4312
dne 4313
mp 1695 4314 2451
subst 3315 1 0 4315 3384
subst 1753 0 1 4316 3380
mp 109 2451 4317
intro 4318
imp 1828 1405
imp 1269 1831
imp 4321 89
imp 4322 89
all 4323
imp 4324 89
imp 4325 1840
imp 4326 89
imp 4327 89
imp 4320 4328
imp 4329 89
imp 4330 89
imp 1630 4331
imp 4332 89
imp 4333 89
all 4334
imp 4335 89
imp 4336 1753
imp 1851 4337
imp 1497 1223
imp 2654 1223
imp 2100 1357
imp 4341 89
imp 4342 89
imp 377 4343
imp 4344 89
imp 4345 89
all 4346
imp 4347 89
imp 4348 89
all 4349
imp 4350 89
imp 4351 2907
imp 4352 89
imp 4353 89
all 4354
imp 4355 89
imp 4356 2916
imp 4357 89
imp 4358 89
imp 4340 4359
imp 4360 89
imp 4361 89
imp 4339 4362
imp 4363 89
imp 4364 89
all 4365
imp 4366 89
imp 2654 1405
imp 1576 2907
imp 4369 89
imp 4370 89
all 4371
imp 4372 89
imp 4373 2916
imp 4374 89
imp 4375 89
imp 4368 4376
imp 4377 89
imp 4378 89
imp 1561 4379
imp 4380 89
imp 4381 89
all 4382
imp 4383 89
imp 4384 109
imp 4367 4385
all 4386
imp 2951 1610
imp 4388 89
imp 4389 89
all 4390
imp 4391 89
imp 1377 1968
imp 1961 4393
imp 4394 89
imp 4392 4395
imp 4396 89
imp 4397 89
imp 1341 4398
imp 4399 89
imp 4400 89
imp 2936 4401
imp 4402 89
imp 4403 89
all 4404
imp 4405 89
imp 1916 1405
imp 4275 1610
imp 4408 89
imp 4409 89
all 4410
imp 4411 89
imp 4412 4395
imp 4413 89
imp 4414 89
imp 1631 4415
imp 4416 89
imp 4417 89
imp 4407 4418
imp 4419 89
imp 4420 89
all 4421
imp 4422 89
imp 4423 109
imp 4406 4424
all 4425
all 4426
spec 1652 17 2451
spec 4427 117 4428
spec 4387 5 4429
spec 4338 1 4430
mp 1693 4431 4165
mp 1716 2451 2451
intro 4433
intro 4434
mp 1719 2451 4435
intro 4436
dne 4437
mp 1661 4438 2451
mp 1715 4432 4439
mp 109 2451 4440
intro 4441
mp 1695 4319 4442
intro 4443
dne 4444
intro 4445
intro 4446
gen 4447
gen 4448
gen 4449
gen 4450
mp 1726 4308 4451
intro 4452
imp 4351 1578
imp 4454 89
imp 4455 89
all 4456
imp 4457 89
imp 4458 1591
imp 4459 89
imp 4460 89
imp 1663 4461
imp 4462 89
imp 4463 89
imp 4339 4464
imp 4465 89
imp 4466 89
all 4467
= 1369 245
imp 4469 89
imp 1531 4470
imp 4471 89
imp 4472 89
all 4473
imp 4474 89
imp 1543 4199
imp 1542 4476
imp 4477 89
imp 4475 4478
imp 4479 89
imp 4480 89
imp 1500 4481
imp 4482 89
imp 4483 89
imp 1498 4484
imp 4485 89
imp 1916 1499
imp 1828 1499
imp 2011 1936
all 4489
all 4490
imp 4491 2048
imp 4492 89
imp 4493 89
imp 377 4494
imp 4495 89
imp 4496 89
all 4497
imp 4498 89
imp 4499 89
all 4500
imp 4501 89
= 568 382
imp 4503 89
imp 4502 4504
imp 4505 89
imp 4506 89
all 4507
imp 4508 89
= 1963 117
imp 4510 89
all 4511
imp 4512 89
imp 4513 89
imp 1837 4514
imp 1961 4515
imp 4516 89
imp 4509 4517
imp 4518 89
imp 4519 89
imp 4488 4520
imp 4521 89
imp 4522 89
imp 4487 4523
imp 4524 89
imp 1950 1831
imp 4526 89
imp 4527 89
all 4528
imp 4529 89
imp 1837 1968
imp 1961 4531
imp 4532 89
imp 4530 4533
imp 4534 89
imp 4535 89
imp 1829 4536
imp 4537 89
imp 4538 89
imp 1917 4539
imp 4540 89
imp 4541 3686
imp 4525 4542
imp 2004 1828
imp 2654 1828
imp 2163 2028
all 4546
all 4547
imp 4548 2200
imp 4549 89
imp 4550 89
imp 377 4551
imp 4552 89
imp 4553 89
all 4554
imp 4555 89
imp 4556 89
all 4557
imp 4558 89
= 3488 469
imp 4560 89
imp 4559 4561
imp 4562 89
imp 4563 89
all 4564
imp 4565 89
= 2072 132
imp 4567 89
all 4568
imp 4569 89
imp 4570 89
imp 2913 4571
imp 2070 4572
imp 4573 89
imp 4566 4574
imp 4575 89
imp 4576 89
imp 4545 4577
imp 4578 89
imp 4579 89
imp 4544 4580
imp 4581 89
imp 2590 2907
imp 4583 89
imp 4584 89
all 4585
imp 4586 89
imp 2913 2077
imp 2070 4588
imp 4589 89
imp 4587 4590
imp 4591 89
imp 4592 89
imp 4368 4593
imp 4594 89
imp 4595 89
imp 2713 4596
imp 4597 89
imp 4598 3711
imp 4582 4599
all 4600
imp 2156 2654
imp 1918 2654
imp 2660 2180
all 4604
all 4605
imp 4606 2680
imp 4607 89
imp 4608 89
imp 377 4609
imp 4610 89
imp 4611 89
all 4612
imp 4613 89
imp 4614 89
all 4615
imp 4616 89
= 568 521
imp 4618 89
imp 4617 4619
imp 4620 89
imp 4621 89
all 4622
imp 4623 89
= 2224 117
imp 4625 89
all 4626
imp 4627 89
imp 4628 89
imp 1962 4629
imp 2222 4630
imp 4631 89
imp 4624 4632
imp 4633 89
imp 4634 89
imp 4603 4635
imp 4636 89
imp 4637 89
imp 4602 4638
imp 4639 89
imp 1918 1405
imp 2791 1952
imp 4642 89
imp 4643 89
all 4644
imp 4645 89
imp 1962 2229
imp 2222 4647
imp 4648 89
imp 4646 4649
imp 4650 89
imp 4651 89
imp 4641 4652
imp 4653 89
imp 4654 89
imp 2776 4655
imp 4656 89
imp 4657 3739
imp 4640 4658
all 4659
all 4660
imp 2006 1340
= 568 991
imp 4663 89
imp 2338 4664
imp 4665 89
imp 4666 89
all 4667
imp 4668 89
= 2351 117
imp 4670 89
all 4671
imp 4672 89
imp 4673 89
imp 2071 4674
imp 2349 4675
imp 4676 89
imp 4669 4677
imp 4678 89
imp 4679 89
imp 4662 4680
imp 4681 89
imp 4682 89
imp 2305 4683
imp 4684 89
imp 2304 1405
imp 520 2324
all 4687
all 4688
imp 4689 556
imp 4690 89
imp 4691 89
imp 377 4692
imp 4693 89
imp 4694 89
all 4695
imp 4696 89
imp 4697 89
all 4698
imp 4699 89
imp 4700 2061
imp 4701 89
imp 4702 89
all 4703
imp 4704 89
imp 2071 2356
imp 2349 4706
imp 4707 89
imp 4705 4708
imp 4709 89
imp 4710 89
imp 2714 4711
imp 4712 89
imp 4713 89
imp 4686 4714
imp 4715 89
imp 4716 1600
imp 4685 4717
all 4718
all 4719
all 4720
+ 1501 1
= 4722 51
imp 4723 89
all 4724
imp 4725 89
imp 4726 1340
v n16
* 5 4728
s 4729
+ 4730 1
= 4731 388
imp 4732 89
all 4733
imp 4734 89
+ 393 4729
= 132 4736
imp 4737 89
all 4738
imp 4739 89
imp 4740 89
imp 4735 4741
imp 4742 89
imp 312 4743
imp 1282 4744
all 4745
all 4746
imp 4747 1302
imp 4748 89
imp 4749 89
imp 377 4750
imp 4751 89
imp 4752 89
all 4753
imp 4754 89
imp 4755 89
all 4756
imp 4757 89
imp 4758 1533
imp 4759 89
imp 4760 89
all 4761
imp 4762 89
= 362 1501
imp 4764 89
all 4765
imp 4766 89
* 1501 1
= 4768 117
imp 4769 89
all 4770
imp 4771 89
imp 4772 89
imp 1543 4773
imp 4767 4774
imp 4775 89
imp 4763 4776
imp 4777 89
imp 4778 89
imp 1500 4779
imp 4780 89
imp 4781 89
imp 4727 4782
imp 4783 89
imp 4726 1405
imp 520 4744
all 4786
all 4787
imp 4788 556
imp 4789 89
imp 4790 89
imp 377 4791
imp 4792 89
imp 4793 89
all 4794
imp 4795 89
imp 4796 89
all 4797
imp 4798 89
imp 4799 1578
imp 4800 89
imp 4801 89
all 4802
imp 4803 89
= 4768 5
imp 4805 89
all 4806
imp 4807 89
imp 4808 89
imp 1543 4809
imp 4767 4810
imp 4811 89
imp 4804 4812
imp 4813 89
imp 4814 89
imp 1562 4815
imp 4816 89
imp 4817 89
imp 4785 4818
imp 4819 89
imp 4820 1600
imp 4784 4821
all 4822
all 4823
all 4824
all 4825
spec 1607 245 2451
spec 4826 132 4827
spec 4721 117 4828
spec 4661 5 4829
spec 4601 17 4830
spec 4543 1 4831
mp 4486 4832 2451
mp 4466 4833 2451
mp 3664 2451 4834
intro 4835
gen 4836
mp 4468 2451 4837
intro 4838
dne 4839
mp 37 2451 4840
intro 4841
gen 4842
mp 1628 2451 4843
intro 4844
dne 4845
intro 4846
intro 4847
gen 4848
gen 4849
gen 4850
gen 4851
mp 1653 4453 4852
intro 4853
imp 1497 89
= 25 132
imp 4856 89
all 4857
imp 4858 89
= 1334 5
imp 4860 89
all 4861
imp 4862 89
= 8 245
imp 4864 89
all 4865
imp 4866 89
imp 4867 2536
imp 4863 4868
spec 219 117 2451
spec 4869 5 4870
imp 1531 2897
all 4872
imp 4873 1319
imp 1319 4873
imp 4875 89
imp 4874 4876
imp 1576 1577
all 4878
imp 2951 1830
all 4880
imp 4502 1904
all 4882
imp 4883 3936
imp 3936 4883
imp 4885 89
imp 4884 4886
imp 4887 89
imp 1968 4888
imp 4881 4889
imp 1837 4890
imp 1961 4891
imp 2590 2906
all 4893
imp 4559 1992
all 4895
= 1493 17
imp 4897 89
all 4898
imp 4899 89
imp 4896 4900
imp 4900 4896
imp 4902 89
imp 4901 4903
imp 4904 89
imp 2077 4905
imp 4894 4906
imp 2913 4907
imp 2070 4908
all 4909
imp 2791 1270
all 4911
imp 4617 843
all 4913
= 1912 17
imp 4915 89
all 4916
imp 4917 89
imp 4914 4918
imp 4918 4914
imp 4920 89
imp 4919 4921
imp 4922 89
imp 2229 4923
imp 4912 4924
imp 1224 4925
imp 2222 4926
all 4927
all 4928
imp 4700 1270
all 4930
imp 2338 843
all 4932
imp 4933 1319
imp 1319 4933
imp 4935 89
imp 4934 4936
imp 4937 89
imp 2356 4938
imp 4931 4939
imp 1224 4940
imp 2349 4941
all 4942
all 4943
all 4944
spec 1332 245 2451
spec 4945 117 4946
spec 4929 132 4947
spec 4910 5 4948
spec 4892 1 4949
= 1912 5
imp 4951 89
all 4952
imp 4953 89
imp 4954 89
imp 4955 3704
spec 241 245 2451
spec 4956 51 4957
mp 4855 4958 2451
mp 1542 4950 4959
mp 1543 4960 2451
imp 1828 1223
imp 2951 1831
imp 4963 89
imp 4964 89
all 4965
imp 4966 89
imp 4967 4533
imp 4968 89
imp 4969 89
imp 4962 4970
imp 4971 89
imp 4972 89
imp 2936 4973
imp 4974 89
imp 4975 4881
imp 4598 4894
all 4977
imp 2791 1408
imp 4979 89
imp 4980 89
all 4981
imp 4982 89
imp 1224 2229
imp 2222 4984
imp 4985 89
imp 4983 4986
imp 4987 89
imp 4988 89
imp 1407 4989
imp 4990 89
imp 4991 89
imp 2776 4992
imp 4993 89
imp 4994 4912
all 4995
all 4996
spec 1439 245 2451
spec 4997 132 4998
spec 4978 5 4999
spec 4976 1 5000
mp 1599 5001 2451
mp 4879 4961 5002
imp 4975 4532
imp 4598 4589
all 5005
imp 4994 4985
all 5007
all 5008
spec 1444 245 2451
spec 5009 132 5010
spec 5006 5 5011
spec 5004 1 5012
mp 1599 5013 2451
mp 1542 5014 4959
mp 1543 5015 2451
mp 1588 5003 5016
mp 4874 2451 2451
intro 5018
intro 5019
mp 4877 5017 5020
intro 5021
dne 5022
imp 4502 1831
imp 5024 89
imp 5025 89
all 5026
imp 5027 89
imp 5028 4533
imp 5029 89
imp 5030 89
imp 4488 5031
imp 5032 89
imp 5033 89
imp 4487 5034
imp 5035 89
imp 5036 4883
imp 2590 1992
all 5038
imp 4598 5039
all 5040
imp 2791 843
all 5042
imp 4994 5043
all 5044
all 5045
spec 1451 245 2451
spec 5046 132 5047
spec 5041 117 5048
spec 5037 17 5049
mp 1560 5050 2451
mp 4873 5023 5051
mp 1319 4871 5052
imp 1576 2897
all 5054
imp 5055 4859
imp 4859 5055
imp 5057 89
imp 5056 5058
imp 1531 1532
all 5060
imp 4502 1830
all 5062
imp 2951 1904
all 5064
imp 5065 3932
imp 3932 5065
imp 5067 89
imp 5066 5068
imp 5069 89
imp 1968 5070
imp 5063 5071
imp 1837 5072
imp 1961 5073
imp 1282 2028
all 5075
all 5076
imp 5077 1302
imp 5078 89
imp 5079 89
imp 377 5080
imp 5081 89
imp 5082 89
all 5083
imp 5084 89
imp 5085 89
all 5086
imp 5087 89
imp 5088 1992
all 5089
imp 5090 1319
imp 1319 5090
imp 5092 89
imp 5091 5093
imp 5094 89
imp 2077 5095
imp 4894 5096
imp 2913 5097
imp 2070 5098
all 5099
imp 2011 2180
all 5101
all 5102
imp 5103 2048
imp 5104 89
imp 5105 89
imp 377 5106
imp 5107 89
imp 5108 89
all 5109
imp 5110 89
imp 5111 89
all 5112
imp 5113 89
imp 5114 843
all 5115
= 1334 17
imp 5117 89
all 5118
imp 5119 89
imp 5116 5120
imp 5120 5116
imp 5122 89
imp 5121 5123
imp 5124 89
imp 2229 5125
imp 4912 5126
imp 1224 5127
imp 2222 5128
all 5129
all 5130
spec 4945 5 4946
spec 5131 132 5132
spec 5100 117 5133
spec 5074 17 5134
mp 1542 5135 4959
mp 1543 5136 2451
imp 5036 5063
spec 4978 117 4999
spec 5138 17 5139
mp 1560 5140 2451
mp 5061 5137 5141
imp 5036 4532
spec 5006 117 5011
spec 5143 17 5144
mp 1560 5145 2451
mp 1542 5146 4959
mp 1543 5147 2451
mp 1549 5142 5148
mp 5056 2451 2451
intro 5150
intro 5151
mp 5059 5149 5152
intro 5153
dne 5154
imp 4975 5065
spec 5041 5 5048
spec 5156 1 5157
mp 1599 5158 2451
mp 5055 5155 5159
mp 4859 5053 5160
mp 1600 2451 5161
intro 5162
imp 1576 1461
imp 5164 89
imp 5165 89
all 5166
imp 5167 89
imp 1471 1588
imp 1542 5169
imp 5170 89
imp 5168 5171
imp 5172 89
imp 5173 89
imp 1459 5174
imp 5175 89
imp 5176 89
imp 1561 5177
imp 5178 89
imp 1458 1223
imp 2951 1461
imp 5181 89
imp 5182 89
all 5183
imp 5184 89
imp 1471 1968
imp 1961 5186
imp 5187 89
imp 5185 5188
imp 5189 89
imp 5190 89
imp 5180 5191
imp 5192 89
imp 5193 89
imp 2936 5194
imp 5195 89
imp 5196 1223
imp 2590 1461
imp 5198 89
imp 5199 89
all 5200
imp 5201 89
imp 1471 2077
imp 2070 5203
imp 5204 89
imp 5202 5205
imp 5206 89
imp 5207 89
imp 1459 5208
imp 5209 89
imp 5210 89
imp 2713 5211
imp 5212 89
imp 5213 1405
all 5214
spec 1486 245 2451
spec 5215 5 5216
spec 5197 1 5217
imp 196 1223
= 1369 5
imp 5220 89
imp 2951 5221
imp 5222 89
imp 5223 89
all 5224
imp 5225 89
imp 197 4225
imp 1961 5227
imp 5228 89
imp 5226 5229
imp 5230 89
imp 5231 89
imp 5219 5232
imp 5233 89
imp 5234 89
imp 2936 5235
imp 5236 89
subst 5237 132 0 2451 2451
mp 5179 5218 5238
subst 3025 5 0 5239 3296
imp 1458 1340
= 568 0
imp 5242 89
imp 1531 5243
imp 5244 89
imp 5245 89
all 5246
imp 5247 89
imp 1471 1549
imp 1542 5249
imp 5250 89
imp 5248 5251
imp 5252 89
imp 5253 89
imp 5241 5254
imp 5255 89
imp 5256 89
imp 1498 5257
imp 5258 89
imp 1458 1499
imp 4502 1461
imp 5261 89
imp 5262 89
all 5263
imp 5264 89
imp 5265 5188
imp 5266 89
imp 5267 89
imp 5260 5268
imp 5269 89
imp 5270 89
imp 4487 5271
imp 5272 89
imp 5273 1499
spec 5215 117 5216
spec 5274 17 5275
imp 196 1499
= 3488 5
imp 5278 89
imp 4502 5279
imp 5280 89
imp 5281 89
all 5282
imp 5283 89
= 1963 132
imp 5285 89
all 5286
imp 5287 89
imp 5288 89
imp 197 5289
imp 1961 5290
imp 5291 89
imp 5284 5292
imp 5293 89
imp 5294 89
imp 5277 5295
imp 5296 89
imp 5297 89
imp 4487 5298
imp 5299 89
subst 5300 132 0 2451 2451
mp 5259 5276 5301
subst 2536 0 5 5240 5302
mp 1600 2451 5303
intro 5304
mp 1543 5163 5305
intro 5306
dne 5307
mp 1600 2451 5308
intro 5309
imp 4975 2936
imp 4598 2713
all 5312
imp 4994 2776
all 5314
all 5315
spec 1491 245 2451
spec 5316 132 5317
spec 5313 5 5318
spec 5311 1 5319
mp 1599 5320 2451
mp 1497 5321 2451
subst 3025 5 0 5322 3296
imp 5036 4487
spec 5313 117 5318
spec 5324 17 5325
mp 1560 5326 2451
mp 1497 5327 2451
subst 2536 0 5 5323 5328
mp 1600 2451 5329
intro 5330
mp 4855 5310 5331
intro 5332
dne 5333
intro 5334
intro 5335
gen 5336
gen 5337
gen 5338
gen 5339
gen 5340
gen 5341
mp 1608 4854 5342
intro 5343
mp 1404 2451 2451
intro 5345
mp 1425 2451 2451
intro 5347
intro 5348
mp 1427 2451 5349
intro 5350
dne 5351
mp 1425 5346 5352
intro 5353
mp 1413 2451 2451
intro 5355
intro 5356
mp 1427 2451 5357
intro 5358
dne 5359
mp 1413 5354 5360
intro 5361
mp 1428 2451 2451
intro 5363
intro 5364
mp 1430 2451 5365
intro 5366
dne 5367
mp 1428 5362 5368
intro 5369
mp 1430 2451 3859
intro 5371
dne 5372
mp 1407 5370 5373
intro 5374
mp 1431 2451 2451
intro 5376
intro 5377
mp 1433 2451 5378
intro 5379
dne 5380
mp 1431 5375 5381
intro 5382
mp 1406 2451 2451
intro 5384
intro 5385
mp 1433 2451 5386
intro 5387
dne 5388
mp 1406 5383 5389
intro 5390
mp 1434 5391 2451
intro 5392
intro 5393
gen 5394
gen 5395
gen 5396
gen 5397
mp 1492 5344 5398
intro 5399
mp 1458 2451 3628
intro 5401
mp 1474 2451 2451
intro 5403
intro 5404
mp 1476 2451 5405
intro 5406
dne 5407
mp 1474 5402 5408
intro 5409
mp 1466 2451 2451
intro 5411
intro 5412
mp 1476 2451 5413
intro 5414
dne 5415
mp 1466 5410 5416
intro 5417
mp 1477 2451 2451
intro 5419
intro 5420
mp 1479 2451 5421
intro 5422
dne 5423
mp 1477 5418 5424
intro 5425
mp 1459 2451 2451
intro 5427
intro 5428
mp 1479 2451 5429
intro 5430
dne 5431
mp 1459 5426 5432
intro 5433
mp 1480 2451 2451
intro 5435
intro 5436
mp 1482 2451 5437
intro 5438
dne 5439
mp 1480 5434 5440
intro 5441
mp 1457 2451 2451
intro 5443
intro 5444
mp 1482 2451 5445
intro 5446
dne 5447
mp 1457 5442 5448
intro 5449
mp 1483 5450 2451
intro 5451
gen 5452
gen 5453
gen 5454
mp 1487 5400 5455
intro 5456
spec 841 5 2451
imp 1368 1370
imp 1560 5459
imp 4502 4169
imp 5461 89
imp 5462 89
all 5463
imp 5464 89
imp 1837 4225
imp 1961 5466
imp 5467 89
imp 5465 5468
imp 5469 89
imp 5470 89
imp 4488 5471
imp 5472 89
imp 5473 89
imp 4487 5474
imp 5475 89
imp 1531 1577
imp 5476 5477
all 5478
imp 3200 4189
imp 5480 89
imp 5481 89
all 5482
imp 5483 89
imp 2913 4250
imp 2070 5485
imp 5486 89
imp 5484 5487
imp 5488 89
imp 5489 89
imp 4340 5490
imp 5491 89
imp 5492 89
imp 3186 5493
imp 5494 89
imp 4275 1830
imp 5495 5496
all 5497
all 5498
imp 2754 1371
imp 5500 89
imp 5501 89
all 5502
imp 5503 89
= 2224 17
imp 5505 89
all 5506
imp 5507 89
imp 5508 89
imp 1377 5509
imp 2222 5510
imp 5511 89
imp 5504 5512
imp 5513 89
imp 5514 89
imp 1341 5515
imp 5516 89
imp 5517 89
imp 2739 5518
imp 5519 89
imp 2590 1270
imp 5520 5521
all 5522
all 5523
all 5524
spec 1399 132 2451
spec 5525 117 5526
spec 5499 17 5527
spec 5479 5 5528
spec 5460 1 5529
mp 1393 5530 2451
mp 1214 5531 2451
mp 1270 5458 5532
intro 5533
intro 5534
gen 5535
intro 5536
gen 5537
gen 5538
gen 5539
gen 5540
mp 1452 5457 5541
intro 5542
mp 1417 2451 2451
mp 1224 5544 2451
intro 5545
mp 1425 5546 5352
intro 5547
mp 1413 5548 5360
intro 5549
mp 1428 5550 5368
intro 5551
mp 1407 5552 5373
intro 5553
mp 1431 5554 5381
intro 5555
mp 1406 5556 5389
intro 5557
mp 1434 5558 2451
intro 5559
intro 5560
intro 5561
gen 5562
gen 5563
gen 5564
gen 5565
mp 1445 5543 5566
intro 5567
intro 5532
gen 5569
intro 5570
gen 5571
gen 5572
gen 5573
gen 5574
mp 1440 5568 5575
intro 5576
* 5 17
= 5578 132
imp 1344 1189
imp 5580 89
imp 5581 89
imp 377 5582
imp 5583 89
imp 5584 89
all 5585
imp 5586 89
imp 5587 89
all 5588
imp 5589 89
imp 1520 2262
imp 5591 89
imp 5592 89
imp 377 5593
imp 5594 89
imp 5595 89
all 5596
imp 5597 89
imp 5598 89
all 5599
imp 5600 89
imp 1531 109
imp 5601 5602
= 244 2034
imp 5604 89
all 5605
imp 5606 89
+ 2039 132
= 17 5608
imp 5609 89
all 5610
imp 5611 89
imp 5612 89
imp 5607 5613
imp 5614 89
imp 5615 89
imp 4491 5616
imp 5617 89
imp 5618 89
imp 377 5619
imp 5620 89
imp 5621 89
all 5622
imp 5623 89
imp 5624 89
all 5625
imp 5626 89
imp 4502 109
imp 5627 5628
all 5629
spec 2594 117 2595
spec 5630 1 5631
spec 5603 5 5632
mp 1368 5633 2451
mp 5590 5634 2451
subst 1532 1 5 5635 2451
intro 5636
mp 1370 2451 2451
intro 5638
intro 5639
mp 1372 2451 5640
intro 5641
dne 5642
mp 1370 5637 5643
intro 5644
mp 1368 2451 2451
intro 5646
intro 5647
mp 1372 2451 5648
intro 5649
dne 5650
mp 1368 5645 5651
intro 5652
mp 1373 5653 2451
mp 5579 2451 5654
intro 5655
gen 5656
mp 1375 2451 5657
intro 5658
dne 5659
intro 5660
mp 1384 2451 2451
intro 5662
intro 5663
mp 1386 2451 5664
intro 5665
dne 5666
mp 1384 5661 5667
intro 5668
mp 1376 2451 2451
intro 5670
intro 5671
mp 1386 2451 5672
intro 5673
dne 5674
mp 1376 5669 5675
intro 5676
mp 1387 2451 2451
intro 5678
intro 5679
mp 1389 2451 5680
intro 5681
dne 5682
mp 1387 5677 5683
intro 5684
mp 1341 2451 2451
intro 5686
intro 5687
mp 1389 2451 5688
intro 5689
dne 5690
mp 1341 5685 5691
intro 5692
mp 1390 2451 2451
intro 5694
intro 5695
mp 1392 2451 5696
intro 5697
dne 5698
mp 1390 5693 5699
intro 5700
mp 1339 2451 2451
intro 5702
intro 5703
mp 1392 2451 5704
intro 5705
dne 5706
mp 1339 5701 5707
intro 5708
mp 1393 5709 2451
intro 5710
intro 5711
gen 5712
gen 5713
gen 5714
gen 5715
gen 5716
mp 1400 5577 5717
intro 5718
imp 1269 89
all 5720
imp 3235 89
all 5722
imp 5723 89
spec 1075 132 2451
spec 5724 5 5725
imp 2535 89
all 5727
imp 952 1936
all 5729
all 5730
imp 5731 1029
imp 5732 89
imp 5733 89
imp 377 5734
imp 5735 89
imp 5736 89
all 5737
imp 5738 89
imp 5739 89
all 5740
imp 5741 89
imp 5742 89
all 5743
imp 5744 89
spec 1075 245 2451
spec 5745 132 5746
* 17 469
* 5748 1
= 5749 245
imp 5750 89
all 5751
imp 5752 89
* 17 117
= 5749 5754
imp 5755 89
all 5756
imp 5757 89
imp 1405 89
* 117 521
* 5760 1
= 5761 153
imp 5762 89
all 5763
imp 5764 89
imp 5765 2076
imp 1224 5766
* 151 1
= 5768 1747
imp 5769 89
all 5770
imp 5771 89
imp 5772 1080
imp 1377 5773
all 5774
spec 1233 5 2451
spec 5775 382 5776
spec 5767 17 5777
subst 3025 5 0 2451 3296
spec 49 17 2451
subst 5242 0 5 5779 5780
= 1 5754
refl 5578
law 5783
subst 5782 5578 132 2451 5784
subst 2736 5578 0 5781 5785
mp 1499 2451 5786
intro 5787
mp 5759 5778 5788
= 5761 5
imp 5790 89
all 5791
imp 5792 89
subst 5793 132 5578 5785 2451
mp 5758 5789 5794
mp 4513 2451 5795
intro 5796
= 5749 5
imp 5798 89
all 5799
imp 5800 89
= 5761 17
imp 5802 89
all 5803
imp 5804 89
imp 1080 5793
imp 5805 5806
* 132 991
* 5808 1
= 5809 17
imp 5810 89
all 5811
imp 5812 89
= 5809 5
imp 5814 89
all 5815
imp 5816 89
imp 1080 5817
imp 5813 5818
all 5819
spec 1088 383 2451
spec 5820 1 5821
spec 5807 132 5822
= 174 2032
imp 5824 89
all 5825
imp 5826 89
imp 5827 1517
all 5828
all 5829
s 5808
+ 5831 1
s 464
* 5833 5
s 5834
= 5832 5835
imp 5836 89
all 5837
imp 5838 89
* 1 5835
+ 5840 5808
= 17 5841
imp 5842 89
all 5843
imp 5844 89
imp 5845 89
imp 5839 5846
imp 5847 89
imp 5848 89
imp 5830 5849
imp 5850 89
imp 5851 89
imp 377 5852
imp 5853 89
imp 5854 89
all 5855
imp 5856 89
imp 5857 89
all 5858
imp 5859 89
= 244 382
imp 5861 89
all 5862
imp 5863 89
= 2101 469
imp 5865 89
all 5866
imp 5867 89
= 174 2184
imp 5869 89
all 5870
imp 5871 89
imp 5872 1936
all 5873
all 5874
* 245 1239
s 5876
+ 5877 1
s 1286
* 5879 5
s 5880
= 5878 5881
imp 5882 89
all 5883
imp 5884 89
* 1 5881
+ 5886 5876
= 17 5887
imp 5888 89
all 5889
imp 5890 89
imp 5891 89
imp 5885 5892
imp 5893 89
imp 5894 89
imp 5875 5895
imp 5896 89
imp 5897 89
imp 377 5898
imp 5899 89
imp 5900 89
all 5901
imp 5902 89
imp 5903 89
all 5904
imp 5905 89
imp 2576 5793
imp 5906 5907
imp 5868 5908
= 2472 521
imp 5910 89
all 5911
imp 5912 89
= 174 2664
imp 5914 89
all 5915
imp 5916 89
imp 5917 2028
all 5918
all 5919
s 2032
* 5921 5
s 5922
= 244 5923
imp 5924 89
all 5925
imp 5926 89
* 1 5923
+ 5928 132
= 17 5929
imp 5930 89
all 5931
imp 5932 89
imp 5933 89
imp 5927 5934
imp 5935 89
imp 5936 89
imp 5920 5937
imp 5938 89
imp 5939 89
imp 377 5940
imp 5941 89
imp 5942 89
all 5943
imp 5944 89
imp 5945 89
all 5946
imp 5947 89
imp 2691 1080
imp 5948 5949
imp 5913 5950
all 5951
= 2500 117
imp 5953 89
all 5954
imp 5955 89
s 1501
= 174 5957
imp 5958 89
all 5959
imp 5960 89
imp 5961 2180
all 5962
all 5963
s 2184
* 5965 5
s 5966
= 244 5967
imp 5968 89
all 5969
imp 5970 89
* 1 5967
+ 5972 132
= 17 5973
imp 5974 89
all 5975
imp 5976 89
imp 5977 89
imp 5971 5978
imp 5979 89
imp 5980 89
imp 5964 5981
imp 5982 89
imp 5983 89
imp 377 5984
imp 5985 89
imp 5986 89
all 5987
imp 5988 89
imp 5989 89
all 5990
imp 5991 89
imp 2791 1080
imp 5992 5993
imp 5956 5994
all 5995
all 5996
imp 1170 2324
all 5998
all 5999
imp 6000 1189
imp 6001 89
imp 6002 89
imp 377 6003
imp 6004 89
imp 6005 89
all 6006
imp 6007 89
imp 6008 89
all 6009
imp 6010 89
imp 4700 1080
imp 6011 6012
imp 137 6013
all 6014
all 6015
all 6016
spec 1221 382 2451
spec 6017 266 6018
spec 5997 245 6019
spec 5952 383 6020
spec 5909 1 6021
= 1493 132
imp 6023 89
all 6024
imp 6025 89
imp 6026 89
spec 4956 117 4957
mp 6027 6028 2451
mp 5864 6022 6029
imp 2100 1189
imp 6031 89
imp 6032 89
imp 377 6033
imp 6034 89
imp 6035 89
all 6036
imp 6037 89
imp 6038 89
all 6039
imp 6040 89
* 117 1239
s 6042
+ 6043 1
= 6044 5881
imp 6045 89
all 6046
imp 6047 89
+ 5886 6042
= 17 6049
imp 6050 89
all 6051
imp 6052 89
imp 6053 89
imp 6048 6054
imp 6055 89
imp 6056 89
imp 5875 6057
imp 6058 89
imp 6059 89
imp 377 6060
imp 6061 89
imp 6062 89
all 6063
imp 6064 89
imp 6065 89
all 6066
imp 6067 89
imp 1950 6068
imp 952 2028
all 6070
all 6071
imp 6072 1029
imp 6073 89
imp 6074 89
imp 377 6075
imp 6076 89
imp 6077 89
all 6078
imp 6079 89
imp 6080 89
all 6081
imp 6082 89
imp 468 2028
all 6084
all 6085
* 117 1501
s 6087
+ 6088 1
= 6089 491
imp 6090 89
all 6091
imp 6092 89
+ 496 6087
= 17 6094
imp 6095 89
all 6096
imp 6097 89
imp 6098 89
imp 6093 6099
imp 6100 89
imp 6101 89
imp 6086 6102
imp 6103 89
imp 6104 89
imp 377 6105
imp 6106 89
imp 6107 89
all 6108
imp 6109 89
imp 6110 89
all 6111
imp 6112 89
imp 6083 6113
all 6114
spec 1070 382 2451
spec 6115 117 6116
spec 6069 5 6117
mp 6041 6118 2451
mp 5860 6030 6119
mp 2535 6120 2451
mp 5801 5823 6121
imp 2576 2897
spec 6123 1 2451
mp 2535 6124 2451
mp 733 6122 6125
mp 5753 5797 6126
intro 6127
imp 1950 1532
spec 6129 5 2451
mp 6041 6130 2451
mp 5579 6128 6131
mp 89 2451 6132
intro 6133
gen 6134
mp 5728 5747 6135
intro 6136
dne 6137
mp 89 2451 6138
intro 6139
gen 6140
mp 5721 5726 6141
intro 6142
dne 6143
intro 6144
dne 6145
intro 6146
mp 1320 2451 6147
imp 4351 89
all 6149
spec 5745 17 5746
= 1418 17
imp 6152 89
all 6153
imp 6154 89
imp 1080 1422
imp 6155 6156
all 6157
spec 1088 5 2451
spec 6158 1 6159
spec 1086 132 6160
imp 2499 5616
imp 6162 89
imp 6163 89
imp 377 6164
imp 6165 89
imp 6166 89
all 6167
imp 6168 89
imp 6169 89
all 6170
imp 6171 89
= 1912 245
imp 6173 89
all 6174
imp 6175 89
= 2101 2186
imp 6177 89
all 6178
imp 6179 89
+ 2191 245
= 17 6181
imp 6182 89
all 6183
imp 6184 89
imp 6185 89
imp 6180 6186
imp 6187 89
imp 6188 89
imp 2541 6189
imp 6190 89
imp 6191 89
imp 377 6192
imp 6193 89
imp 6194 89
all 6195
imp 6196 89
imp 6197 89
all 6198
imp 6199 89
imp 1950 1084
imp 6200 6201
imp 6176 6202
= 2000 382
imp 6204 89
all 6205
imp 6206 89
= 244 2666
imp 6208 89
all 6209
imp 6210 89
+ 2671 132
= 17 6212
imp 6213 89
all 6214
imp 6215 89
imp 6216 89
imp 6211 6217
imp 6218 89
imp 6219 89
imp 2663 6220
imp 6221 89
imp 6222 89
imp 377 6223
imp 6224 89
imp 6225 89
all 6226
imp 6227 89
imp 6228 89
all 6229
imp 6230 89
imp 2059 1080
imp 6231 6232
imp 6207 6233
all 6234
= 2152 117
imp 6236 89
all 6237
imp 6238 89
= 174 2012
imp 6240 89
all 6241
imp 6242 89
imp 6243 2180
all 6244
all 6245
* 5957 5
s 6247
= 244 6248
imp 6249 89
all 6250
imp 6251 89
* 1 6248
+ 6253 132
= 17 6254
imp 6255 89
all 6256
imp 6257 89
imp 6258 89
imp 6252 6259
imp 6260 89
imp 6261 89
imp 6246 6262
imp 6263 89
imp 6264 89
imp 377 6265
imp 6266 89
imp 6267 89
all 6268
imp 6269 89
imp 6270 89
all 6271
imp 6272 89
imp 6273 5993
imp 6239 6274
all 6275
all 6276
spec 6017 245 6018
spec 6277 117 6278
spec 6235 5 6279
spec 6203 1 6280
mp 6026 6281 2451
mp 6172 6282 2451
mp 4351 6283 2451
mp 1080 6161 6284
spec 731 17 2451
spec 6129 1 2451
mp 4351 6287 2451
mp 1370 6286 6288
intro 6289
mp 733 6285 6290
mp 4166 2451 6291
intro 6292
gen 6293
mp 6150 6151 6294
intro 6295
dne 6296
intro 6297
gen 6298
intro 6299
mp 1321 6148 6300
intro 6301
intro 6302
intro 6303
intro 6304
intro 6305
gen 6306
gen 6307
gen 6308
gen 6309
gen 6310
mp 1333 5719 6311
intro 6312
spec 660 1 2451
= 132 198
imp 6315 89
all 6316
spec 203 117 2451
mp 1377 6318 2451
= 153 17
* 153 198
= 6321 225
* 151 198
* 117 198
= 6323 6324
= 151 117
imp 6325 6326
* 1128 198
= 6328 226
= 1128 5
imp 6329 6330
all 6331
spec 234 153 2451
spec 6332 17 6333
spec 6327 1 6334
= 5768 658
* 151 245
= 6337 1
* 1737 5
* 17 132
* 3675 17
= 6341 1
= 1273 3511
spec 66 132 2451
spec 6343 17 6344
subst 6342 151 6340 6345 2451
* 117 132
* 5 6347
= 1 6341
* 6347 5
* 132 245
* 6351 17
= 6352 1
* 5 132
* 117 6354
* 17 245
* 132 6356
= 6357 1
* 5 117
* 6359 132
* 6340 1
* 17 1418
= 6361 6362
* 153 1
* 117 59
= 6364 6365
all 6366
spec 86 5 2451
spec 6367 117 6368
spec 6363 132 6369
* 153 132
= 6337 3511
= 1418 3488
spec 66 117 2451
spec 6373 5 6374
refl 6371
law 6376
subst 6372 153 6359 6375 6377
= 1 6337
* 132 70
= 5768 6380
* 3096 1
* 245 59
= 6382 6383
all 6384
spec 86 117 2451
spec 6385 5 6386
spec 6381 132 6387
subst 6379 6371 6355 6388 6377
subst 6358 6371 6360 6378 6389
subst 6358 6360 6348 6370 6390
* 117 1747
* 132 3082
= 6393 1418
spec 6343 5 6344
refl 6392
law 6396
subst 6394 1747 6354 6395 6397
* 6351 1
* 132 1273
= 6399 6400
spec 6385 132 6386
spec 6401 5 6402
subst 6353 6392 6355 6398 6403
subst 6353 6355 6348 6391 6404
= 6341 1369
spec 6343 117 6344
refl 6339
law 6408
subst 6406 1737 6347 6407 6409
subst 6342 6350 6348 6405 6410
subst 6349 6339 6348 6411 6409
subst 6338 6360 6348 6370 6378
subst 6338 6348 6339 6412 6413
subst 6338 6339 6340 6346 6414
subst 6336 132 198 2451 6415
mp 6322 6335 6416
mp 6320 2451 6417
intro 6418
gen 6419
mp 6317 6319 6420
intro 6421
dne 6422
mp 1077 6314 6423
intro 6424
mp 662 2451 6425
intro 6426
gen 6427
mp 1228 2451 6428
intro 6429
dne 6430
intro 6431
intro 6432
gen 6433
gen 6434
gen 6435
mp 1234 6313 6436
intro 6437
spec 5745 1 5746
= 1418 117
imp 6440 89
all 6441
imp 6442 89
= 2101 1288
imp 6444 89
all 6445
imp 6446 89
+ 1293 245
= 17 6448
imp 6449 89
all 6450
imp 6451 89
imp 6452 89
imp 6447 6453
imp 6454 89
imp 6455 89
imp 1520 6456
imp 6457 89
imp 6458 89
imp 377 6459
imp 6460 89
imp 6461 89
all 6462
imp 6463 89
imp 6464 89
all 6465
imp 6466 89
* 382 117
s 6468
+ 6469 1
= 6470 1288
imp 6471 89
all 6472
imp 6473 89
+ 1293 6468
= 17 6475
imp 6476 89
all 6477
imp 6478 89
imp 6479 89
imp 6474 6480
imp 6481 89
imp 6482 89
imp 1520 6483
imp 6484 89
imp 6485 89
imp 377 6486
imp 6487 89
imp 6488 89
all 6489
imp 6490 89
imp 6491 89
all 6492
imp 6493 89
* 469 132
s 6495
+ 6496 1
= 6497 2034
imp 6498 89
all 6499
imp 6500 89
+ 2039 6495
= 17 6502
imp 6503 89
all 6504
imp 6505 89
imp 6506 89
imp 6501 6507
imp 6508 89
imp 6509 89
imp 4491 6510
imp 6511 89
imp 6512 89
imp 377 6513
imp 6514 89
imp 6515 89
all 6516
imp 6517 89
imp 6518 89
all 6519
imp 6520 89
imp 4502 1878
imp 6521 6522
imp 4548 2554
imp 6524 89
imp 6525 89
imp 377 6526
imp 6527 89
imp 6528 89
all 6529
imp 6530 89
imp 6531 89
all 6532
imp 6533 89
imp 4559 109
imp 6534 6535
all 6536
imp 2780 592
imp 6538 89
imp 6539 89
imp 377 6540
imp 6541 89
imp 6542 89
all 6543
imp 6544 89
imp 6545 89
all 6546
imp 6547 89
imp 2791 109
imp 6548 6549
all 6550
all 6551
spec 608 382 2451
spec 6552 132 6553
spec 6537 658 6554
spec 6523 17 6555
imp 857 1936
all 6557
all 6558
= 6497 2604
imp 6560 89
all 6561
imp 6562 89
+ 2609 6495
= 17 6564
imp 6565 89
all 6566
imp 6567 89
imp 6568 89
imp 6563 6569
imp 6570 89
imp 6571 89
imp 6559 6572
imp 6573 89
imp 6574 89
imp 377 6575
imp 6576 89
imp 6577 89
all 6578
imp 6579 89
imp 6580 89
all 6581
imp 6582 89
+ 1501 469
= 174 6584
imp 6585 89
all 6586
imp 6587 89
imp 6588 1936
all 6589
all 6590
* 469 117
s 6592
+ 6593 1
+ 991 245
s 6595
* 6596 5
s 6597
= 6594 6598
imp 6599 89
all 6600
imp 6601 89
* 1 6598
+ 6603 6592
= 17 6604
imp 6605 89
all 6606
imp 6607 89
imp 6608 89
imp 6602 6609
imp 6610 89
imp 6611 89
imp 6591 6612
imp 6613 89
imp 6614 89
imp 377 6615
imp 6616 89
imp 6617 89
all 6618
imp 6619 89
imp 6620 89
all 6621
imp 6622 89
imp 4275 6623
+ 1920 382
= 174 6625
imp 6626 89
all 6627
imp 6628 89
imp 6629 2028
all 6630
all 6631
s 3750
+ 6633 1
+ 1239 132
s 6635
* 6636 5
s 6637
= 6634 6638
imp 6639 89
all 6640
imp 6641 89
* 1 6638
+ 6643 3750
= 17 6644
imp 6645 89
all 6646
imp 6647 89
imp 6648 89
imp 6642 6649
imp 6650 89
imp 6651 89
imp 6632 6652
imp 6653 89
imp 6654 89
imp 377 6655
imp 6656 89
imp 6657 89
all 6658
imp 6659 89
imp 6660 89
all 6661
imp 6662 89
imp 6083 6663
all 6664
= 2472 2034
imp 6666 89
all 6667
imp 6668 89
+ 2039 382
= 17 6670
imp 6671 89
all 6672
imp 6673 89
imp 6674 89
imp 6669 6675
imp 6676 89
imp 6677 89
imp 2499 6678
imp 6679 89
imp 6680 89
imp 377 6681
imp 6682 89
imp 6683 89
all 6684
imp 6685 89
imp 6686 89
all 6687
imp 6688 89
imp 952 2180
all 6690
all 6691
imp 6692 1029
imp 6693 89
imp 6694 89
imp 377 6695
imp 6696 89
imp 6697 89
all 6698
imp 6699 89
imp 6700 89
all 6701
imp 6702 89
+ 2012 382
= 174 6704
imp 6705 89
all 6706
imp 6707 89
imp 6708 2180
all 6709
all 6710
+ 1501 132
s 6712
* 6713 5
s 6714
= 1130 6715
imp 6716 89
all 6717
imp 6718 89
* 1 6715
+ 6720 1128
= 17 6721
imp 6722 89
all 6723
imp 6724 89
imp 6725 89
imp 6719 6726
imp 6727 89
imp 6728 89
imp 6711 6729
imp 6730 89
imp 6731 89
imp 377 6732
imp 6733 89
imp 6734 89
all 6735
imp 6736 89
imp 6737 89
all 6738
imp 6739 89
imp 6703 6740
all 6741
all 6742
imp 2576 6743
imp 952 2324
all 6745
all 6746
imp 6747 1029
imp 6748 89
imp 6749 89
imp 377 6750
imp 6751 89
imp 6752 89
all 6753
imp 6754 89
imp 6755 89
all 6756
imp 6757 89
imp 1124 2324
all 6759
all 6760
imp 6761 1148
imp 6762 89
imp 6763 89
imp 377 6764
imp 6765 89
imp 6766 89
all 6767
imp 6768 89
imp 6769 89
all 6770
imp 6771 89
imp 6758 6772
all 6773
all 6774
imp 6083 6775
all 6776
spec 1165 382 2451
spec 6777 245 6778
spec 6744 117 6779
mp 6689 6780 2451
spec 6665 5 6781
spec 6624 1 6782
mp 3235 6783 2451
subst 6583 821 132 2451 6784
mp 6494 6556 6785
mp 6467 6786 2451
= 658 658
= 1418 1747
imp 6789 89
spec 6790 1 2451
mp 6788 6791 2875
intro 6792
subst 1277 658 17 6787 6793
mp 6443 2451 6794
intro 6795
gen 6796
mp 5723 6439 6797
intro 6798
dne 6799
mp 662 2451 6800
intro 6801
gen 6802
mp 136 2451 6803
intro 6804
dne 6805
intro 6806
intro 6807
intro 6808
gen 6809
gen 6810
gen 6811
gen 6812
gen 6813
mp 1222 6438 6814
intro 6815
+ 521 464
= 174 6817
imp 6818 89
all 6819
imp 6820 89
imp 6821 1105
all 6822
all 6823
+ 382 243
s 6825
* 6826 5
s 6827
= 1130 6828
imp 6829 89
all 6830
imp 6831 89
* 1 6828
+ 6833 1128
= 17 6834
imp 6835 89
all 6836
imp 6837 89
imp 6838 89
imp 6832 6839
imp 6840 89
imp 6841 89
imp 6824 6842
imp 6843 89
imp 6844 89
imp 377 6845
imp 6846 89
imp 6847 89
all 6848
imp 6849 89
imp 6850 89
all 6851
imp 6852 89
imp 3510 6853
all 6854
imp 1161 6855
all 6856
+ 469 0
= 174 6858
imp 6859 89
all 6860
imp 6861 89
imp 6862 537
all 6863
all 6864
s 1737
+ 6866 1
+ 245 0
s 6868
* 6869 5
s 6870
= 6867 6871
imp 6872 89
all 6873
imp 6874 89
* 1 6871
+ 6876 1737
= 17 6877
imp 6878 89
all 6879
imp 6880 89
imp 6881 89
imp 6875 6882
imp 6883 89
imp 6884 89
imp 6865 6885
imp 6886 89
imp 6887 89
imp 377 6888
imp 6889 89
imp 6890 89
all 6891
imp 6892 89
imp 6893 89
all 6894
imp 6895 89
imp 3343 6896
all 6897
ind 1161
+ 521 0
= 174 6900
imp 6901 89
all 6902
imp 6903 89
imp 6904 1105
all 6905
all 6906
+ 382 0
s 6908
* 6909 5
s 6910
= 406 6911
imp 6912 89
all 6913
imp 6914 89
* 1 6911
+ 6916 117
= 17 6917
imp 6918 89
all 6919
imp 6920 89
imp 6921 89
imp 6915 6922
imp 6923 89
imp 6924 89
imp 6907 6925
imp 6926 89
imp 6927 89
imp 377 6928
imp 6929 89
imp 6930 89
all 6931
imp 6932 89
imp 6933 89
all 6934
imp 6935 89
= 1 69
= 70 17
imp 381 1105
all 6939
all 6940
imp 6941 419
imp 6942 89
imp 6943 89
imp 377 6944
imp 6945 89
imp 6946 89
all 6947
imp 6948 89
imp 6949 89
all 6950
imp 6951 89
imp 6952 431
spec 433 117 2451
spec 6953 1 6954
mp 3343 6955 2451
subst 3315 1 51 6956 3384
spec 53 5 2451
subst 6938 51 1 6957 6958
refl 59
law 6960
subst 6937 59 5 6959 6961
imp 857 1105
all 6963
all 6964
imp 6965 2618
imp 6966 89
imp 6967 89
imp 377 6968
imp 6969 89
imp 6970 89
all 6971
imp 6972 89
imp 6973 89
all 6974
imp 6975 89
+ 17 0
+ 117 0
= 1 6978
add0 17
law 6980
refl 6977
law 6982
subst 6979 6977 17 6981 6983
subst 6976 17 6977 6984 2451
subst 6936 5 59 6962 6985
intro 6986
gen 6987
mp 6898 6899 6988
imp 3456 1255
all 6990
all 6991
imp 6992 3476
imp 6993 89
imp 6994 89
imp 377 6995
imp 6996 89
imp 6997 89
all 6998
imp 6999 89
imp 7000 89
all 7001
imp 7002 89
* 1 382
= 5 7004
imp 7005 89
imp 4351 7006
imp 7007 89
imp 7008 89
all 7009
imp 7010 89
imp 7003 7011
imp 468 1517
all 7013
all 7014
imp 7015 505
imp 7016 89
imp 7017 89
imp 377 7018
imp 7019 89
imp 7020 89
all 7021
imp 7022 89
imp 7023 89
all 7024
imp 7025 89
* 1 469
= 5 7027
imp 7028 89
imp 4275 7029
imp 7030 89
imp 7031 89
all 7032
imp 7033 89
imp 7026 7034
all 7035
spec 578 132 2451
spec 7036 5 7037
spec 7012 1 7038
mp 3510 7039 2451
+ 991 1286
= 174 7041
imp 7042 89
all 7043
imp 7044 89
imp 7045 1255
all 7046
all 7047
* 382 132
s 7049
+ 7050 1
+ 469 246
s 7052
* 7053 5
s 7054
= 7051 7055
imp 7056 89
all 7057
imp 7058 89
* 1 7055
+ 7060 7049
= 17 7061
imp 7062 89
all 7063
imp 7064 89
imp 7065 89
imp 7059 7066
imp 7067 89
imp 7068 89
imp 7048 7069
imp 7070 89
imp 7071 89
imp 377 7072
imp 7073 89
imp 7074 89
all 7075
imp 7076 89
imp 7077 89
all 7078
imp 7079 89
+ 1239 2032
= 174 7081
imp 7082 89
all 7083
imp 7084 89
imp 7085 1517
all 7086
all 7087
s 6817
* 7089 5
s 7090
= 406 7091
imp 7092 89
all 7093
imp 7094 89
* 1 7091
+ 7096 117
= 17 7097
imp 7098 89
all 7099
imp 7100 89
imp 7101 89
imp 7095 7102
imp 7103 89
imp 7104 89
imp 7088 7105
imp 7106 89
imp 7107 89
imp 377 7108
imp 7109 89
imp 7110 89
all 7111
imp 7112 89
imp 7113 89
all 7114
imp 7115 89
* 658 245
* 1747 382
= 7118 1
* 117 3511
* 132 383
= 7121 1418
subst 3025 5 3511 2451 3296
refl 7120
law 7124
subst 7122 3511 5 7123 7125
* 1 1041
= 1 7121
= 7121 1
* 568 245
* 6354 1
* 5 1418
= 7131 7132
spec 86 1 2451
spec 85 117 7134
spec 7133 245 7135
= 7118 7004
spec 6373 1 6374
refl 7117
law 7139
subst 7137 658 568 7138 7140
= 1 7118
* 1747 1
* 132 59
= 7143 7144
spec 6385 1 6386
spec 7145 245 7146
subst 7142 7117 7120 7147 7140
subst 7129 7117 7130 7141 7148
subst 7129 7130 7127 7136 7149
subst 7128 7120 7127 7150 7125
subst 7119 7130 7127 7136 7141
subst 7119 7127 7120 7151 7152
subst 7119 7120 153 7126 7153
* 6495 991
s 7155
+ 7156 1
= 7157 2604
imp 7158 89
all 7159
imp 7160 89
+ 2609 7155
= 17 7162
imp 7163 89
all 7164
imp 7165 89
imp 7166 89
imp 7161 7167
imp 7168 89
imp 7169 89
imp 2602 7170
imp 7171 89
imp 7172 89
imp 377 7173
imp 7174 89
imp 7175 89
all 7176
imp 7177 89
imp 7178 89
all 7179
imp 7180 89
s 138
+ 132 173
+ 245 117
s 7184
= 7185 1
+ 17 132
+ 51 7187
+ 245 266
= 1 7189
= 7189 1
+ 51 17
+ 132 7192
+ 51 117
+ 245 7194
= 7195 1
+ 51 138
+ 51 7184
= 7198 435
= 1334 4062
spec 15 132 2451
spec 7200 17 7201
refl 7197
law 7203
subst 7199 138 7187 7202 7204
+ 245 435
+ 51 1334
= 7206 7207
+ 382 8
+ 5 1493
= 7209 7210
all 7211
spec 34 132 2451
spec 7212 51 7213
spec 7208 17 7214
subst 7196 7197 7188 7205 7215
= 7189 1334
= 266 1
+ 17 51
+ 1 117
= 118 7220
spec 15 17 2451
spec 7221 51 7222
+ 117 51
= 1 7224
= 7224 1
s 6977
s 6978
= 7228 198
refl 7227
law 7230
subst 7229 6977 17 6981 7231
addS 17 0
law 7233
subst 7226 7227 173 7232 7234
refl 7219
law 7236
subst 7225 7219 173 7235 7237
subst 7218 7219 7192 7223 7238
refl 7183
law 7240
subst 7217 173 7192 7239 7241
subst 7191 7193 7188 7216 7242
subst 7190 7183 7188 7243 7241
+ 7187 51
+ 117 245
+ 7246 51
= 7247 1
+ 51 132
+ 17 7249
+ 117 435
+ 51 118
= 7251 7252
+ 132 8
+ 5 133
= 7254 7255
all 7256
spec 34 17 2451
spec 7257 51 7258
spec 7253 132 7259
+ 132 51
+ 17 7261
+ 245 51
+ 117 7263
= 7264 118
spec 7200 51 7201
refl 7262
law 7267
subst 7265 7261 7249 7266 7268
+ 7246 1
+ 117 1334
= 7270 7271
+ 132 5
+ 7273 1
= 7274 7254
all 7275
spec 23 17 2451
spec 7276 132 7277
spec 7272 51 7278
subst 7248 7262 7250 7269 7279
subst 7248 7250 7188 7260 7280
s 7187
= 1 7247
+ 7187 0
s 7284
+ 7246 0
s 7286
= 7287 198
add0 7187
law 7289
refl 7285
law 7291
subst 7288 7284 7187 7290 7292
addS 7187 0
law 7294
subst 7248 7285 7282 7293 7295
refl 7245
law 7297
subst 7283 7245 7282 7296 7298
= 7185 198
refl 7182
law 7301
subst 7300 138 7187 7202 7302
subst 7186 7282 7245 7299 7303
subst 7186 7245 7188 7281 7304
subst 7186 7188 7183 7244 7305
+ 991 469
= 174 7307
imp 7308 89
all 7309
imp 7310 89
imp 7311 1255
all 7312
all 7313
+ 469 245
s 7315
* 7316 5
s 7317
= 6470 7318
imp 7319 89
all 7320
imp 7321 89
* 1 7318
+ 7323 6468
= 17 7324
imp 7325 89
all 7326
imp 7327 89
imp 7328 89
imp 7322 7329
imp 7330 89
imp 7331 89
imp 7314 7332
imp 7333 89
imp 7334 89
imp 377 7335
imp 7336 89
imp 7337 89
all 7338
imp 7339 89
imp 7340 89
all 7341
imp 7342 89
+ 1239 521
= 174 7344
imp 7345 89
all 7346
imp 7347 89
imp 7348 1517
all 7349
all 7350
s 1120
* 7352 5
s 7353
= 406 7354
imp 7355 89
all 7356
imp 7357 89
* 1 7354
+ 7359 117
= 17 7360
imp 7361 89
all 7362
imp 7363 89
imp 7364 89
imp 7358 7365
imp 7366 89
imp 7367 89
imp 7351 7368
imp 7369 89
imp 7370 89
imp 377 7371
imp 7372 89
imp 7373 89
all 7374
imp 7375 89
imp 7376 89
all 7377
imp 7378 89
s 7344
= 174 7380
imp 7381 89
all 7382
imp 7383 89
imp 7384 1517
all 7385
all 7386
* 117 991
s 7388
+ 7389 1
s 7352
* 7391 5
s 7392
= 7390 7393
imp 7394 89
all 7395
imp 7396 89
* 1 7393
+ 7398 7388
= 17 7399
imp 7400 89
all 7401
imp 7402 89
imp 7403 89
imp 7397 7404
imp 7405 89
imp 7406 89
imp 7387 7407
imp 7408 89
imp 7409 89
imp 377 7410
imp 7411 89
imp 7412 89
all 7413
imp 7414 89
imp 7415 89
all 7416
imp 7417 89
imp 7379 7418
imp 468 1936
all 7420
all 7421
= 6044 491
imp 7423 89
all 7424
imp 7425 89
+ 496 6042
= 17 7427
imp 7428 89
all 7429
imp 7430 89
imp 7431 89
imp 7426 7432
imp 7433 89
imp 7434 89
imp 7422 7435
imp 7436 89
imp 7437 89
imp 377 7438
imp 7439 89
imp 7440 89
all 7441
imp 7442 89
imp 7443 89
all 7444
imp 7445 89
imp 5742 7446
all 7447
spec 1070 245 2451
spec 7448 138 7449
spec 7419 658 7450
= 6594 7354
imp 7452 89
all 7453
imp 7454 89
+ 7359 6592
= 17 7456
imp 7457 89
all 7458
imp 7459 89
imp 7460 89
imp 7455 7461
imp 7462 89
imp 7463 89
imp 7351 7464
imp 7465 89
imp 7466 89
imp 377 7467
imp 7468 89
imp 7469 89
all 7470
imp 7471 89
imp 7472 89
all 7473
imp 7474 89
imp 4351 7475
spec 7476 1 2451
mp 1269 7477 2451
mp 7343 7451 7478
subst 7181 7182 7183 7306 7479
subst 7116 7117 153 7154 7480
intro 7481
mp 3512 2451 2451
intro 7483
intro 7484
mp 3514 2451 7485
intro 7486
dne 7487
mp 3512 7482 7488
intro 7489
mp 1269 2451 2451
intro 7491
intro 7492
mp 3514 2451 7493
intro 7494
dne 7495
mp 1269 7490 7496
intro 7497
mp 3515 7498 2451
mp 7080 2451 7499
intro 7500
gen 7501
mp 3517 7040 7502
intro 7503
dne 7504
intro 7505
gen 7506
intro 7507
gen 7508
mp 6857 6989 7509
intro 7510
gen 7511
gen 7512
gen 7513
mp 1166 6816 7514
intro 7515
= 1273 117
imp 7517 89
all 7518
imp 7519 89
= 7144 17
spec 7518 59 2451
* 245 69
= 7523 1
* 3082 5
= 7525 1
= 7525 64
refl 7143
law 7528
subst 7527 1747 117 2451 7529
subst 7526 658 17 2451 7530
= 1 7525
* 3082 1
* 245 70
= 7533 7534
* 3705 1
* 382 59
= 7536 7537
all 7538
spec 86 132 2451
spec 7539 5 7540
spec 7535 1 7541
subst 7532 7143 7144 7542 7529
subst 7524 7143 17 7531 7543
mp 7521 7522 7544
intro 7545
mp 7520 2451 7546
intro 7547
gen 7548
mp 661 2451 7549
intro 7550
dne 7551
mp 6155 2451 7552
intro 7553
gen 7554
mp 661 2451 7555
intro 7556
dne 7557
intro 7558
intro 7559
gen 7560
gen 7561
gen 7562
mp 1089 7516 7563
intro 7564
imp 516 89
all 7566
imp 7567 89
imp 1074 7568
all 7569
imp 430 89
all 7571
imp 7572 89
ind 1074
spec 7571 51 2451
spec 640 1 2451
mp 640 7575 7576
intro 7577
mp 7573 7574 7578
imp 3487 89
all 7580
imp 7581 89
spec 7580 1369 2451
* 117 382
s 7584
+ 7585 1
= 7586 3462
imp 7587 89
all 7588
imp 7589 89
+ 3467 7584
= 17 7591
imp 7592 89
all 7593
imp 7594 89
imp 7595 89
imp 7590 7596
imp 7597 89
imp 7598 89
imp 3459 7599
imp 7600 89
imp 7601 89
imp 377 7602
imp 7603 89
imp 7604 89
all 7605
imp 7606 89
imp 7607 89
all 7608
imp 7609 89
imp 567 7610
* 117 469
s 7612
+ 7613 1
= 7614 491
imp 7615 89
all 7616
imp 7617 89
+ 496 7612
= 17 7619
imp 7620 89
all 7621
imp 7622 89
imp 7623 89
imp 7618 7624
imp 7625 89
imp 7626 89
imp 3499 7627
imp 7628 89
imp 7629 89
imp 377 7630
imp 7631 89
imp 7632 89
all 7633
imp 7634 89
imp 7635 89
all 7636
imp 7637 89
imp 1119 7638
all 7639
spec 1070 17 2451
spec 7640 5 7641
spec 7611 1 7642
mp 1040 7643 2451
mp 1067 7583 7644
intro 7645
mp 7582 2451 7646
intro 7647
gen 7648
mp 1073 2451 7649
intro 7650
dne 7651
intro 7652
gen 7653
mp 7570 7579 7654
gen 7655
mp 1076 7565 7656
intro 7657
* 132 382
s 7659
+ 7660 1
= 7661 3462
imp 7662 89
all 7663
imp 7664 89
+ 3467 7659
= 17 7666
imp 7667 89
all 7668
imp 7669 89
imp 7670 89
imp 7665 7671
imp 7672 89
imp 7673 89
imp 3459 7674
imp 7675 89
imp 7676 89
imp 377 7677
imp 7678 89
imp 7679 89
all 7680
imp 7681 89
imp 7682 89
all 7683
imp 7684 89
imp 5827 1105
all 7686
all 7687
* 245 469
s 7689
+ 7690 1
= 7691 5835
imp 7692 89
all 7693
imp 7694 89
+ 5840 7689
= 17 7696
imp 7697 89
all 7698
imp 7699 89
imp 7700 89
imp 7695 7701
imp 7702 89
imp 7703 89
imp 7688 7704
imp 7705 89
imp 7706 89
imp 377 7707
imp 7708 89
imp 7709 89
all 7710
imp 7711 89
imp 7712 89
all 7713
imp 7714 89
= 7 742
imp 7716 89
all 7717
imp 7718 89
* 1 742
+ 7720 5
= 382 7721
imp 7722 89
all 7723
imp 7724 89
imp 7725 89
imp 7719 7726
imp 7727 89
imp 7728 312
imp 5827 7729
all 7730
all 7731
imp 7732 89
imp 7703 7733
imp 7734 89
imp 7735 89
all 7736
imp 7737 89
imp 7738 89
all 7739
= 406 5881
imp 7741 89
all 7742
imp 7743 89
+ 5886 117
= 17 7745
imp 7746 89
all 7747
imp 7748 89
imp 7749 89
imp 7744 7750
imp 7751 89
imp 872 312
imp 5872 7753
all 7754
all 7755
imp 7756 89
imp 7752 7757
imp 7758 89
imp 7759 89
all 7760
imp 7761 89
imp 7762 89
all 7763
imp 7764 89
= 991 960
imp 7766 89
all 7767
imp 7768 89
imp 7769 89
imp 958 7770
imp 7771 89
imp 7772 312
imp 952 7773
all 7774
all 7775
imp 7776 89
imp 948 7777
imp 7778 89
imp 7779 89
all 7780
imp 7781 89
imp 7782 89
all 7783
imp 7784 89
all 7785
all 7786
spec 983 5 2451
spec 7787 1 7788
spec 981 266 7789
spec 7765 6340 7790
imp 5872 1255
all 7792
all 7793
* 382 521
s 7795
+ 7796 1
= 7797 5881
imp 7798 89
all 7799
imp 7800 89
+ 5886 7795
= 17 7802
imp 7803 89
all 7804
imp 7805 89
imp 7806 89
imp 7801 7807
imp 7808 89
imp 7809 89
imp 7794 7810
imp 7811 89
imp 7812 89
imp 377 7813
imp 7814 89
imp 7815 89
all 7816
imp 7817 89
imp 7818 89
all 7819
imp 7820 89
imp 5917 1517
all 7822
all 7823
* 469 991
s 7825
+ 7826 1
= 7827 5923
imp 7828 89
all 7829
imp 7830 89
+ 5928 7825
= 17 7832
imp 7833 89
all 7834
imp 7835 89
imp 7836 89
imp 7831 7837
imp 7838 89
imp 7839 89
imp 7824 7840
imp 7841 89
imp 7842 89
imp 377 7843
imp 7844 89
imp 7845 89
all 7846
imp 7847 89
imp 7848 89
all 7849
imp 7850 89
= 117 370
imp 7852 89
all 7853
imp 7854 89
imp 7855 89
imp 368 7856
imp 7857 89
= 245 305
imp 7859 89
all 7860
imp 7861 89
imp 7862 89
imp 303 7863
imp 7864 89
= 245 1247
imp 7866 89
all 7867
imp 7868 89
imp 7869 89
imp 1246 7870
imp 7871 89
imp 7865 7872
imp 5872 7873
all 7874
all 7875
= 117 7802
imp 7877 89
all 7878
imp 7879 89
imp 7880 89
imp 7801 7881
imp 7882 89
imp 7883 89
imp 7876 7884
imp 7885 89
imp 7886 89
imp 7858 7887
imp 7888 89
imp 7889 89
all 7890
imp 7891 89
spec 7849 5 2451
spec 7890 1 2451
* 51 117
s 7895
= 362 7896
imp 7897 89
all 7898
imp 7899 89
* 1 7896
+ 7901 51
= 132 7902
imp 7903 89
all 7904
imp 7905 89
imp 7906 89
imp 7900 7907
imp 7908 89
= 435 464
imp 7910 89
all 7911
imp 7912 89
= 435 1286
imp 7914 89
all 7915
imp 7916 89
* 51 132
s 7918
= 7 7919
imp 7920 89
all 7921
imp 7922 89
* 1 7919
+ 7924 5
= 245 7925
imp 7926 89
all 7927
imp 7928 89
imp 7929 89
imp 7923 7930
imp 7931 89
* 51 17
s 7933
= 7 7934
imp 7935 89
all 7936
imp 7937 89
* 1 7934
+ 7939 5
= 117 7940
imp 7941 89
all 7942
imp 7943 89
imp 7944 89
imp 7938 7945
imp 7946 89
imp 7932 7947
imp 7917 7948
spec 7731 0 2451
spec 7949 51 7950
spec 439 245 2451
mp 7913 7951 7952
mp 7909 7953 2451
mp 377 2451 7954
= 5 469
imp 7956 89
* 386 245
s 7958
= 1092 7959
imp 7960 89
all 7961
imp 7962 89
* 1 7959
+ 7964 1090
= 382 7965
imp 7966 89
all 7967
imp 7968 89
imp 7969 89
imp 7963 7970
imp 7971 89
+ 386 1
= 7973 2032
imp 7974 89
all 7975
imp 7976 89
s 266
+ 7978 1
= 7979 2184
imp 7980 89
all 7981
imp 7982 89
* 7978 382
s 7984
= 7 7985
imp 7986 89
all 7987
imp 7988 89
* 1 7985
+ 7990 5
= 469 7991
imp 7992 89
all 7993
imp 7994 89
imp 7995 89
imp 7989 7996
imp 7997 89
* 7978 132
s 7999
= 7 8000
imp 8001 89
all 8002
imp 8003 89
* 1 8000
+ 8005 5
= 245 8006
imp 8007 89
all 8008
imp 8009 89
imp 8010 89
imp 8004 8011
imp 8012 89
imp 7998 8013
imp 7983 8014
* 1 521
imp 967 7728
imp 5917 8017
all 8018
spec 8019 6 2451
spec 8015 8016 8020
= 7979 6
imp 8022 89
all 8023
imp 8024 89
imp 4103 8025
spec 180 6 2451
spec 8026 469 8027
mp 1170 8028 2451
mp 7977 8021 8029
* 266 382
s 8031
= 7 8032
imp 8033 89
all 8034
imp 8035 89
* 1 8032
+ 8037 5
= 469 8038
imp 8039 89
all 8040
imp 8041 89
imp 8042 89
imp 8036 8043
imp 8044 89
= 1242 7985
imp 8046 89
all 8047
imp 8048 89
+ 7990 1240
= 469 8050
imp 8051 89
all 8052
imp 8053 89
imp 8054 89
imp 8049 8055
imp 8056 89
imp 8045 8057
imp 3749 8058
* 386 469
s 8060
= 1504 8061
imp 8062 89
all 8063
imp 8064 89
* 1 8061
+ 8066 1502
= 521 8067
imp 8068 89
all 8069
imp 8070 89
imp 8071 89
imp 8065 8072
imp 8073 89
imp 967 8074
imp 2011 8075
all 8076
spec 8077 5 2451
spec 8059 1 8078
mp 1170 8079 2451
all 8019
imp 5961 1001
all 8082
all 8083
= 406 2184
imp 8085 89
all 8086
imp 8087 89
imp 353 8045
imp 8088 8089
imp 8084 8090
s 1920
= 174 8092
imp 8093 89
all 8094
imp 8095 89
* 173 991
s 8097
= 7 8098
imp 8099 89
all 8100
imp 8101 89
* 1 8098
+ 8103 5
= 1239 8104
imp 8105 89
all 8106
imp 8107 89
imp 8108 89
imp 8102 8109
imp 8110 89
imp 8111 967
imp 8096 8112
all 8113
all 8114
imp 7728 967
imp 5917 8116
imp 8115 8117
all 8118
* 173 1239
s 8120
= 7 8121
imp 8122 89
all 8123
imp 8124 89
* 1 8121
+ 8126 5
= 1501 8127
imp 8128 89
all 8129
imp 8130 89
imp 8131 89
imp 8125 8132
imp 8133 89
imp 8134 1000
imp 857 8135
all 8136
all 8137
imp 872 1000
imp 1008 8139
imp 8138 8140
all 8141
all 8142
* 173 1501
s 8144
= 7 8145
imp 8146 89
all 8147
imp 8148 89
* 1 8145
+ 8150 5
= 1920 8151
imp 8152 89
all 8153
imp 8154 89
imp 8155 89
imp 8149 8156
imp 8157 89
= 1239 865
imp 8159 89
all 8160
imp 8161 89
imp 8162 89
imp 863 8163
imp 8164 89
imp 8158 8165
imp 857 8166
all 8167
all 8168
= 521 913
imp 8170 89
all 8171
imp 8172 89
imp 8173 89
imp 911 8174
imp 8175 89
imp 8176 8111
imp 1008 8177
imp 8169 8178
all 8179
all 8180
all 8181
* 173 1920
s 8183
= 7 8184
imp 8185 89
all 8186
imp 8187 89
* 1 8184
+ 8189 5
= 2012 8190
imp 8191 89
all 8192
imp 8193 89
imp 8194 89
imp 8188 8195
imp 8196 89
imp 8197 872
imp 857 8198
all 8199
all 8200
imp 1015 8134
imp 1008 8202
imp 8201 8203
all 8204
all 8205
all 8206
all 8207
= 2164 993
imp 8209 89
all 8210
imp 8211 89
imp 8212 89
imp 990 8213
imp 8214 89
imp 8215 872
imp 857 8216
all 8217
all 8218
= 1920 865
imp 8220 89
all 8221
imp 8222 89
imp 8223 89
imp 863 8224
imp 8225 89
imp 1015 8226
imp 1008 8227
imp 8219 8228
all 8229
all 8230
all 8231
all 8232
all 8233
spec 1024 245 2451
spec 8234 132 8235
spec 8208 117 8236
spec 8182 17 8237
spec 8143 1286 8238
spec 8119 5 8239
spec 8091 1 8240
mp 8081 8241 2451
mp 5827 8242 2451
mp 312 8243 2451
mp 7728 8080 8244
mp 7972 8030 8245
intro 8246
= 25 521
imp 8248 89
all 8249
imp 8250 89
imp 1754 4103
imp 126 8252
spec 215 5 2451
spec 8253 469 8254
= 406 6
imp 8256 89
all 8257
imp 8258 89
imp 8259 126
spec 672 5 2451
spec 8260 469 8261
mp 5827 8262 2451
mp 8251 8255 8263
mp 7957 8264 2451
mp 1170 8247 8265
mp 1104 2451 8266
intro 8267
* 17 1239
s 8269
+ 8270 1
s 6
* 8272 132
s 8273
= 8271 8274
imp 8275 89
all 8276
imp 8277 89
* 1 8274
+ 8279 8269
= 245 8280
imp 8281 89
all 8282
imp 8283 89
imp 8284 89
imp 8278 8285
imp 8286 89
subst 3025 5 469 2451 3296
* 5965 132
s 8289
= 1242 8290
imp 8291 89
all 8292
imp 8293 89
* 1 8290
+ 8295 1240
= 245 8296
imp 8297 89
all 8298
imp 8299 89
imp 8300 89
imp 8294 8301
imp 8302 89
* 2032 117
s 8304
= 7 8305
imp 8306 89
all 8307
imp 8308 89
* 1 8305
+ 8310 5
= 132 8311
imp 8312 89
all 8313
imp 8314 89
imp 8315 89
imp 8309 8316
imp 8317 89
= 2500 8305
imp 8319 89
all 8320
imp 8321 89
+ 8310 469
= 132 8323
imp 8324 89
all 8325
imp 8326 89
imp 8327 89
imp 8322 8328
imp 8329 89
+ 2032 1
* 2184 132
s 8332
= 8331 8333
imp 8334 89
all 8335
imp 8336 89
* 1 8333
+ 8338 521
= 245 8339
imp 8340 89
all 8341
imp 8342 89
imp 8343 89
imp 8337 8344
imp 8345 89
= 7 8333
imp 8347 89
all 8348
imp 8349 89
+ 8338 5
= 245 8351
imp 8352 89
all 8353
imp 8354 89
imp 8355 89
imp 8350 8356
imp 8357 89
imp 8358 4070
imp 8346 8359
* 2664 245
s 8361
= 174 8362
imp 8363 89
all 8364
imp 8365 89
* 1 8362
+ 8367 17
= 382 8368
imp 8369 89
all 8370
imp 8371 89
imp 8372 89
imp 8366 8373
imp 8374 89
= 7 8362
imp 8376 89
all 8377
imp 8378 89
+ 8367 5
= 382 8380
imp 8381 89
all 8382
imp 8383 89
imp 8384 89
imp 8379 8385
imp 8386 89
imp 8387 109
imp 8375 8388
all 8389
= 174 8032
imp 8391 89
all 8392
imp 8393 89
+ 8037 17
= 469 8395
imp 8396 89
all 8397
imp 8398 89
imp 8399 89
imp 8394 8400
imp 8401 89
imp 8045 109
imp 8402 8403
all 8404
all 8405
= 521 334
imp 8407 89
all 8408
imp 8409 89
imp 8410 89
imp 332 8411
imp 8412 89
= 521 346
imp 8414 89
all 8415
imp 8416 89
imp 8417 89
imp 345 8418
imp 8419 89
imp 8420 109
imp 8413 8421
all 8422
all 8423
all 8424
spec 359 117 2451
spec 8425 17 8426
spec 8406 469 8427
spec 8390 382 8428
spec 8360 1 8429
* 2032 245
s 8431
= 2500 8432
imp 8433 89
all 8434
imp 8435 89
* 1 8432
+ 8437 469
= 382 8438
imp 8439 89
all 8440
imp 8441 89
imp 8442 89
imp 8436 8443
imp 8444 89
= 8331 2032
imp 8446 89
all 8447
imp 8448 89
+ 2184 1
= 8450 2184
imp 8451 89
all 8452
imp 8453 89
* 2184 382
s 8455
= 7 8456
imp 8457 89
all 8458
imp 8459 89
* 1 8456
+ 8461 5
= 469 8462
imp 8463 89
all 8464
imp 8465 89
imp 8466 89
imp 8460 8467
imp 8468 89
imp 8469 8358
imp 8454 8470
spec 8019 469 2451
spec 8471 382 8472
spec 97 1286 2451
mp 8449 8473 8474
mp 8445 8475 2451
mp 8330 8430 8476
= 174 786
imp 8478 89
all 8479
imp 8480 89
* 1 786
+ 8482 17
= 245 8483
imp 8484 89
all 8485
imp 8486 89
imp 8487 89
imp 8481 8488
imp 8489 89
subst 8490 5 469 2451 2451
mp 8318 8477 8491
subst 8303 382 1 8492 2451
subst 8287 469 5 8288 8493
mp 1104 2451 8494
intro 8495
mp 7957 8268 8496
intro 8497
dne 8498
intro 8499
intro 8500
gen 8501
gen 8502
mp 7688 2451 8503
mp 7703 8504 2451
intro 8505
mp 7706 7955 8506
intro 8507
mp 7709 7894 8508
intro 8509
mp 7892 7893 8510
intro 8511
intro 8512
mp 7732 2451 2451
intro 8514
intro 8515
mp 7734 2451 8516
intro 8517
dne 8518
mp 7732 8513 8519
intro 8520
mp 7703 2451 2451
intro 8522
intro 8523
mp 7734 2451 8524
intro 8525
dne 8526
mp 7703 8521 8527
intro 8528
mp 7735 8529 2451
mp 7851 2451 8530
intro 8531
gen 8532
mp 7737 2451 8533
intro 8534
dne 8535
mp 7821 2451 8536
intro 8537
gen 8538
mp 7740 7791 8539
intro 8540
dne 8541
intro 8542
mp 948 2451 2451
intro 8544
intro 8545
mp 1030 2451 8546
intro 8547
dne 8548
mp 948 8543 8549
intro 8550
mp 1028 2451 2451
intro 8552
intro 8553
mp 1030 2451 8554
intro 8555
dne 8556
mp 1028 8551 8557
intro 8558
mp 1031 2451 2451
intro 8560
intro 8561
mp 1033 2451 8562
intro 8563
dne 8564
mp 1031 8559 8565
intro 8566
mp 377 2451 2451
intro 8568
intro 8569
mp 1033 2451 8570
intro 8571
dne 8572
mp 377 8567 8573
intro 8574
mp 1034 8575 2451
mp 7715 2451 8576
intro 8577
gen 8578
mp 1036 2451 8579
intro 8580
dne 8581
mp 7685 2451 8582
intro 8583
gen 8584
mp 1039 2451 8585
intro 8586
dne 8587
intro 8588
gen 8589
gen 8590
gen 8591
mp 1071 7658 8592
intro 8593
* 266 469
s 8595
= 7 8596
imp 8597 89
all 8598
imp 8599 89
* 1 8596
+ 8601 5
= 521 8602
imp 8603 89
all 8604
imp 8605 89
imp 8606 89
imp 8600 8607
imp 8608 89
imp 8609 89
all 8610
imp 1000 89
all 8612
imp 8613 89
= 1239 305
imp 8615 89
all 8616
imp 8617 89
imp 8618 89
imp 303 8619
imp 8620 89
imp 8621 89
all 8622
imp 8623 89
all 8624
spec 462 382 2451
spec 8625 245 8626
spec 8614 5 8627
= 174 8596
imp 8629 89
all 8630
imp 8631 89
+ 8601 17
= 521 8633
imp 8634 89
all 8635
imp 8636 89
imp 8637 89
imp 8632 8638
imp 8639 89
* 243 521
s 8641
= 7 8642
imp 8643 89
all 8644
imp 8645 89
* 1 8642
+ 8647 5
= 991 8648
imp 8649 89
all 8650
imp 8651 89
imp 8652 89
imp 8646 8653
imp 8654 89
= 174 745
imp 8656 89
all 8657
imp 8658 89
* 1 745
+ 8660 17
= 382 8661
imp 8662 89
all 8663
imp 8664 89
imp 8665 89
imp 8659 8666
imp 8667 89
= 7 745
imp 8669 89
all 8670
imp 8671 89
+ 8660 5
= 382 8673
imp 8674 89
all 8675
imp 8676 89
imp 8677 89
imp 8672 8678
imp 8679 89
* 243 382
s 8681
= 174 8682
imp 8683 89
all 8684
imp 8685 89
* 1 8682
+ 8687 17
= 469 8688
imp 8689 89
all 8690
imp 8691 89
imp 8692 89
imp 8686 8693
imp 8694 89
= 7 8682
imp 8696 89
all 8697
imp 8698 89
+ 8687 5
= 469 8700
imp 8701 89
all 8702
imp 8703 89
imp 8704 89
imp 8699 8705
imp 8706 89
imp 8707 109
imp 8695 8708
* 246 469
s 8710
= 174 8711
imp 8712 89
all 8713
imp 8714 89
* 1 8711
+ 8716 17
= 521 8717
imp 8718 89
all 8719
imp 8720 89
imp 8721 89
imp 8715 8722
imp 8723 89
= 7 8711
imp 8725 89
all 8726
imp 8727 89
+ 8716 5
= 521 8729
imp 8730 89
all 8731
imp 8732 89
imp 8733 89
imp 8728 8734
imp 8735 89
imp 8736 109
imp 8724 8737
all 8738
* 266 521
s 8740
= 174 8741
imp 8742 89
all 8743
imp 8744 89
* 1 8741
+ 8746 17
= 991 8747
imp 8748 89
all 8749
imp 8750 89
imp 8751 89
imp 8745 8752
imp 8753 89
= 7 8741
imp 8755 89
all 8756
imp 8757 89
+ 8746 5
= 991 8759
imp 8760 89
all 8761
imp 8762 89
imp 8763 89
imp 8758 8764
imp 8765 89
imp 8766 109
imp 8754 8767
all 8768
all 8769
= 1239 334
imp 8771 89
all 8772
imp 8773 89
imp 8774 89
imp 332 8775
imp 8776 89
= 1239 346
imp 8778 89
all 8779
imp 8780 89
imp 8781 89
imp 345 8782
imp 8783 89
imp 8784 109
imp 8777 8785
all 8786
all 8787
all 8788
spec 359 245 2451
spec 8789 132 8790
spec 8770 17 8791
spec 8739 1 8792
spec 8709 5 8793
= 406 132
imp 8795 89
all 8796
imp 8797 89
= 244 245
imp 8799 89
all 8800
imp 8801 89
imp 8655 8707
imp 8802 8803
imp 952 8112
all 8805
spec 8806 17 2451
spec 8804 1 8807
mp 8798 8808 2451
mp 8609 8809 2451
mp 8680 8794 8810
mp 8668 8811 2451
subst 8655 1 5 8812 2451
mp 8640 2451 8813
intro 8814
gen 8815
mp 8611 8628 8816
intro 8817
dne 8818
intro 8819
intro 8820
intro 8821
gen 8822
gen 8823
gen 8824
gen 8825
gen 8826
gen 8827
gen 8828
mp 1025 8594 8829
intro 8830
imp 729 688
imp 649 8832
all 8833
+ 245 17
+ 8835 1
= 8836 5
imp 8837 89
all 8838
imp 8839 89
imp 8840 89
imp 8834 8841
imp 8842 89
imp 8843 89
imp 649 8844
imp 8845 89
imp 8846 89
all 8847
+ 382 117
+ 8849 1
= 8850 5
imp 8851 89
all 8852
imp 8853 89
imp 8854 89
imp 691 8855
imp 8856 89
imp 8857 89
imp 649 8858
imp 8859 89
imp 8860 89
all 8861
imp 8862 89
spec 701 118 2451
spec 8863 5 8864
imp 1000 312
imp 520 8866
all 8867
all 8868
imp 8869 89
imp 591 8870
imp 8871 89
imp 8872 89
all 8873
imp 8874 89
imp 8875 89
all 8876
imp 8877 89
imp 967 920
imp 952 8879
all 8880
all 8881
imp 8882 89
all 8883
imp 4867 688
imp 649 8885
all 8886
imp 1000 920
imp 520 8888
all 8889
all 8890
imp 8891 89
all 8892
imp 8893 89
imp 3940 8894
imp 8887 8895
imp 649 8896
imp 8111 920
imp 857 8898
all 8899
all 8900
imp 8901 89
all 8902
imp 8903 89
imp 4954 8904
imp 691 8905
imp 649 8906
all 8907
= 2000 5
imp 8909 89
all 8910
imp 8911 89
= 1501 865
imp 8913 89
all 8914
imp 8915 89
imp 8916 89
imp 863 8917
imp 8918 89
imp 8919 920
imp 857 8920
all 8921
all 8922
imp 8923 89
all 8924
imp 8925 89
imp 8912 8926
imp 691 8927
imp 649 8928
all 8929
all 8930
spec 933 132 2451
spec 8931 117 8932
spec 8908 17 8933
spec 8897 1 8934
mp 649 8935 2451
mp 8834 8936 2451
= 1334 8835
imp 8938 89
all 8939
imp 8940 89
= 1493 8849
imp 8942 89
all 8943
imp 8944 89
imp 8854 3940
imp 8945 8946
imp 113 4954
imp 4918 8948
all 8949
spec 130 132 2451
spec 8950 7273 8951
spec 8947 1 8952
= 7273 7273
spec 8939 5 2451
refl 7273
law 8956
mp 8954 8955 8957
intro 8958
mp 8941 8953 8959
mp 8840 8960 2451
mp 4863 8937 8961
imp 8111 312
imp 1170 8963
all 8964
all 8965
imp 8966 89
imp 2113 8967
imp 8968 89
imp 8969 89
all 8970
imp 8971 89
imp 8972 89
all 8973
imp 8974 89
* 246 117
s 8976
= 244 8977
imp 8978 89
all 8979
imp 8980 89
* 1 8977
+ 8982 132
= 5 8983
imp 8984 89
all 8985
imp 8986 89
imp 8987 89
imp 8981 8988
imp 8989 89
= 132 7721
imp 8991 89
all 8992
imp 8993 89
imp 8994 89
imp 7719 8995
imp 8996 89
= 117 7721
imp 8998 89
all 8999
imp 9000 89
imp 9001 89
imp 7719 9002
imp 9003 89
imp 8997 9004
imp 520 9005
all 9006
all 9007
imp 9008 89
imp 8990 9009
imp 9010 89
imp 9011 89
all 9012
imp 4867 777
imp 649 9014
all 9015
imp 3944 843
imp 649 9017
all 9018
* 464 132
s 9020
= 174 9021
imp 9022 89
all 9023
imp 9024 89
* 1 9021
+ 9026 17
= 5 9027
imp 9028 89
all 9029
imp 9030 89
imp 9031 89
imp 9025 9032
imp 9033 89
= 245 865
imp 9035 89
all 9036
imp 9037 89
imp 9038 89
imp 863 9039
imp 9040 89
imp 9041 879
imp 1170 9042
all 9043
all 9044
imp 9045 89
imp 9034 9046
imp 9047 89
imp 9048 89
all 9049
imp 9050 89
imp 684 9051
imp 9019 9052
imp 839 9053
imp 684 733
imp 649 9055
all 9056
= 5 8661
imp 9058 89
all 9059
imp 9060 89
imp 9061 89
imp 8659 9062
imp 9063 89
= 382 960
imp 9065 89
all 9066
imp 9067 89
imp 9068 89
imp 958 9069
imp 9070 89
= 117 960
imp 9072 89
all 9073
imp 9074 89
imp 9075 89
imp 958 9076
imp 9077 89
imp 9071 9078
imp 857 9079
all 9080
all 9081
imp 9082 89
imp 9064 9083
imp 9084 89
imp 9085 89
all 9086
imp 9087 89
imp 729 9088
imp 9057 9089
imp 725 9090
all 9091
spec 895 1 2451
spec 894 5 9093
spec 9092 117 9094
spec 9054 17 9095
mp 645 9096 2451
mp 9016 9097 2451
= 8850 17
imp 9099 89
all 9100
imp 9101 89
= 118 8849
imp 9103 89
all 9104
imp 9105 89
+ 469 132
= 133 9107
imp 9108 89
all 9109
imp 9110 89
+ 9107 1
= 9112 5
imp 9113 89
all 9114
imp 9115 89
imp 9116 905
imp 9111 9117
imp 113 4863
imp 5120 9119
all 9120
spec 130 17 2451
spec 9121 8835 9122
spec 9118 5 9123
+ 17 245
= 9125 8835
spec 9104 245 2451
spec 7221 245 7222
mp 9126 9127 9128
intro 9129
mp 9106 9124 9130
mp 9102 9131 2451
mp 122 9098 9132
imp 8134 312
imp 1282 9134
all 9135
all 9136
imp 9137 89
imp 2484 9138
imp 9139 89
imp 9140 89
all 9141
imp 9142 89
imp 9143 89
all 9144
imp 9145 89
spec 9144 1 2451
imp 1000 9004
imp 520 9148
all 9149
all 9150
imp 9151 89
imp 8990 9152
imp 9153 89
spec 8970 17 2451
mp 8990 2451 2451
= 245 8038
imp 9157 89
all 9158
imp 9159 89
imp 9160 89
imp 8036 9161
imp 9162 89
= 132 8038
imp 9164 89
all 9165
imp 9166 89
imp 9167 89
imp 8036 9168
imp 9169 89
imp 9163 9170
imp 3722 9171
= 245 960
imp 9173 89
all 9174
imp 9175 89
imp 9176 89
imp 958 9177
imp 9178 89
imp 9071 9179
imp 1282 9180
all 9181
spec 9182 5 2451
spec 9172 1 9183
mp 520 9184 2451
* 266 991
s 9186
= 7 9187
imp 9188 89
all 9189
imp 9190 89
* 1 9187
+ 9192 5
= 1239 9193
imp 9194 89
all 9195
imp 9196 89
imp 9197 89
imp 9191 9198
imp 9199 89
imp 9200 9163
imp 3722 9201
imp 8134 9071
imp 1282 9203
all 9204
spec 9205 5 2451
spec 9202 1 9206
mp 520 9207 2451
mp 1000 9208 2451
mp 8997 9185 9209
intro 9210
intro 9211
gen 9212
gen 9213
mp 9151 9156 9214
intro 9215
mp 9154 9155 9216
intro 9217
mp 8972 9147 9218
intro 9219
intro 9220
mp 9008 2451 2451
intro 9222
intro 9223
mp 9010 2451 9224
intro 9225
dne 9226
mp 9008 9221 9227
intro 9228
intro 9156
intro 9230
mp 9010 2451 9231
intro 9232
dne 9233
mp 8990 9229 9234
intro 9235
mp 9011 9236 2451
mp 9146 2451 9237
intro 9238
gen 9239
mp 9013 9133 9240
intro 9241
dne 9242
mp 8975 2451 9243
intro 9244
gen 9245
mp 8884 8962 9246
intro 9247
dne 9248
intro 9249
mp 8840 2451 2451
intro 9251
intro 9252
mp 8842 2451 9253
intro 9254
dne 9255
mp 8840 9250 9256
intro 9257
mp 8834 2451 2451
intro 9259
intro 9260
mp 8842 2451 9261
intro 9262
dne 9263
mp 8834 9258 9264
intro 9265
mp 8843 2451 2451
intro 9267
intro 9268
mp 8845 2451 9269
intro 9270
dne 9271
mp 8843 9266 9272
intro 9273
mp 649 2451 2451
intro 9275
intro 9276
mp 8845 2451 9277
intro 9278
dne 9279
mp 649 9274 9280
intro 9281
mp 8846 9282 2451
mp 8878 2451 9283
intro 9284
gen 9285
mp 8848 8865 9286
intro 9287
dne 9288
gen 9289
gen 9290
gen 9291
gen 9292
mp 984 8831 9293
intro 9294
= 174 132
imp 9296 89
all 9297
imp 9298 89
imp 967 9004
imp 9299 9300
all 9301
all 9302
imp 9303 89
all 9304
imp 9305 89
imp 684 9306
all 9307
= 25 17
imp 9309 89
all 9310
imp 9311 89
spec 9307 5 2451
spec 97 5 2451
mp 9312 9313 9314
intro 9315
= 174 243
imp 9317 89
all 9318
imp 9319 89
imp 9320 9300
all 9321
all 9322
imp 9323 89
all 9324
imp 9325 89
imp 784 9326
imp 9307 9327
all 9328
= 2 17
imp 9330 89
all 9331
imp 9332 89
imp 381 921
all 9334
all 9335
imp 9336 89
all 9337
imp 9338 89
imp 9333 9339
ind 9307
= 0 305
imp 9342 89
all 9343
imp 9344 89
imp 9345 89
imp 303 9346
imp 9347 89
imp 7728 9348
imp 381 9349
all 9350
all 9351
spec 9337 0 2451
= 174 17
imp 9354 89
all 9355
imp 9356 89
spec 186 5 2451
= 406 0
imp 9359 89
all 9360
imp 9361 89
imp 102 4103
imp 9362 9363
= 244 17
imp 9365 89
all 9366
imp 9367 89
imp 113 3893
imp 9368 9369
all 9370
spec 130 6 2451
spec 9371 0 9372
spec 9364 5 9373
mp 381 9374 2451
spec 102 5 2451
mp 9333 9375 9376
mp 9357 9358 9377
intro 9378
dne 9379
intro 9380
intro 9381
gen 9382
gen 9383
mp 9352 9353 9384
intro 9385
intro 9386
mp 9340 9341 9387
mp 684 2451 2451
= 174 246
imp 9390 89
all 9391
imp 9392 89
imp 1000 879
imp 9393 9394
all 9395
all 9396
imp 9397 89
all 9398
imp 9399 89
imp 8045 89
all 9401
imp 967 89
all 9403
imp 9404 89
= 991 305
imp 9406 89
all 9407
imp 9408 89
imp 9409 89
imp 303 9410
imp 9411 89
imp 9412 89
all 9413
imp 9414 89
all 9415
spec 462 245 2451
spec 9416 132 9417
spec 9405 5 9418
imp 8111 9078
imp 468 9420
all 9421
all 9422
imp 9423 89
all 9424
imp 9425 89
* 243 245
s 9427
= 174 9428
imp 9429 89
all 9430
imp 9431 89
* 1 9428
+ 9433 17
= 5 9434
imp 9435 89
all 9436
imp 9437 89
imp 9438 89
imp 9432 9439
imp 9440 89
imp 9179 9078
imp 952 9442
all 9443
all 9444
imp 9445 89
imp 9441 9446
imp 9447 89
imp 9448 89
all 9449
imp 4867 2897
imp 649 9451
all 9452
* 246 382
s 9454
= 174 9455
imp 9456 89
all 9457
imp 9458 89
* 1 9455
+ 9460 17
= 5 9461
imp 9462 89
all 9463
imp 9464 89
imp 9465 89
imp 9459 9466
imp 9467 89
= 382 993
imp 9469 89
all 9470
imp 9471 89
imp 9472 89
imp 990 9473
imp 9474 89
= 117 993
imp 9476 89
all 9477
imp 9478 89
imp 9479 89
imp 990 9480
imp 9481 89
imp 9475 9482
imp 520 9483
all 9484
all 9485
imp 9486 89
imp 9468 9487
imp 9488 89
imp 9489 89
all 9490
imp 9491 89
imp 4867 9492
imp 9453 9493
imp 3077 9494
= 435 382
imp 9496 89
all 9497
imp 9498 89
imp 684 1904
imp 649 9500
all 9501
= 5 8633
imp 9503 89
all 9504
imp 9505 89
imp 9506 89
imp 8632 9507
imp 9508 89
= 469 8104
imp 9510 89
all 9511
imp 9512 89
imp 9513 89
imp 8102 9514
imp 9515 89
= 117 8104
imp 9517 89
all 9518
imp 9519 89
imp 9520 89
imp 8102 9521
imp 9522 89
imp 9516 9523
imp 857 9524
all 9525
all 9526
imp 9527 89
imp 9509 9528
imp 9529 89
imp 9530 89
all 9531
imp 9532 89
imp 3944 9533
imp 9502 9534
imp 9499 9535
all 9536
= 521 865
imp 9538 89
all 9539
imp 9540 89
imp 9541 89
imp 863 9542
imp 9543 89
imp 9544 879
imp 857 9545
all 9546
all 9547
imp 9548 89
imp 853 9549
imp 9550 89
imp 9551 89
all 9552
imp 9553 89
imp 684 9554
imp 846 9555
imp 839 9556
all 9557
all 9558
spec 895 5 2451
spec 9559 117 9560
spec 9537 17 9561
spec 9495 1 9562
mp 725 9563 2451
= 8 469
imp 9565 89
all 9566
imp 9567 89
imp 9568 2897
imp 649 9569
spec 9570 1 2451
mp 649 9571 2451
= 133 382
imp 9573 89
all 9574
imp 9575 89
= 25 245
imp 9577 89
all 9578
imp 9579 89
imp 4863 113
imp 9580 9581
spec 130 1 2451
spec 129 117 9583
spec 9582 245 9584
mp 729 9585 2451
mp 9576 9586 2451
mp 3944 9572 9587
intro 9588
intro 9589
gen 9590
mp 736 9564 9591
= 1912 132
imp 9593 89
all 9594
imp 9595 89
imp 8912 113
imp 8251 9597
spec 129 382 9583
spec 9598 117 9599
* 243 469
s 9601
= 7 9602
imp 9603 89
all 9604
imp 9605 89
* 1 9602
+ 9607 5
= 521 9608
imp 9609 89
all 9610
imp 9611 89
imp 9612 89
imp 9606 9613
imp 9614 89
= 8 521
imp 9616 89
all 9617
imp 9618 89
imp 9615 9619
= 8 991
imp 9621 89
all 9622
imp 9623 89
imp 1000 9624
all 9625
= 8 1239
imp 9627 89
all 9628
imp 9629 89
imp 8621 9630
all 9631
all 9632
spec 900 382 2451
spec 9633 245 9634
spec 9626 17 9635
spec 9620 1 9636
mp 8045 9637 2451
mp 9568 9600 9638
mp 9596 9639 2451
mp 729 9592 9640
imp 8134 9482
imp 3456 9642
all 9643
all 9644
imp 9645 89
all 9646
imp 9647 89
spec 9646 1 2451
= 5 245
imp 9650 89
= 406 469
imp 9652 89
all 9653
imp 9654 89
= 382 8759
imp 9656 89
all 9657
imp 9658 89
imp 9659 89
imp 8758 9660
imp 9661 89
= 132 8759
imp 9663 89
all 9664
imp 9665 89
imp 9666 89
imp 8758 9667
imp 9668 89
imp 9662 9669
imp 9655 9670
= 245 8104
imp 9672 89
all 9673
imp 9674 89
imp 9675 89
imp 8102 9676
imp 9677 89
imp 9516 9678
imp 1170 9679
all 9680
spec 9681 5 2451
spec 9671 1 9682
mp 952 9683 2451
* 266 1239
s 9685
= 7 9686
imp 9687 89
all 9688
imp 9689 89
* 1 9686
+ 9691 5
= 1501 9692
imp 9693 89
all 9694
imp 9695 89
imp 9696 89
imp 9690 9697
imp 9698 89
imp 9699 9662
imp 9655 9700
imp 8158 9516
imp 1170 9702
all 9703
spec 9704 5 2451
spec 9701 1 9705
mp 952 9706 2451
mp 8111 9707 2451
mp 9179 9684 9708
intro 9709
= 25 382
imp 9711 89
all 9712
imp 9713 89
spec 8253 245 8254
spec 8260 245 8261
mp 468 9716 2451
mp 9714 9715 9717
mp 9651 9718 2451
mp 952 9710 9719
mp 9078 2451 9720
intro 9721
* 6 521
s 9723
= 174 9724
imp 9725 89
all 9726
imp 9727 89
* 1 9724
+ 9729 17
= 132 9730
imp 9731 89
all 9732
imp 9733 89
imp 9734 89
imp 9728 9735
imp 9736 89
subst 3025 5 245 2451 3296
* 464 991
s 9739
= 7 9740
imp 9741 89
all 9742
imp 9743 89
* 1 9740
+ 9745 5
= 1239 9746
imp 9747 89
all 9748
imp 9749 89
imp 9750 89
imp 9744 9751
imp 9752 89
* 1286 521
s 9754
= 7 9755
imp 9756 89
all 9757
imp 9758 89
* 1 9755
+ 9760 5
= 132 9761
imp 9762 89
all 9763
imp 9764 89
imp 9765 89
imp 9759 9766
imp 9767 89
= 244 9740
imp 9769 89
all 9770
imp 9771 89
+ 9745 132
= 1239 9773
imp 9774 89
all 9775
imp 9776 89
imp 9777 89
imp 9772 9778
imp 9779 89
* 1286 1239
s 9781
= 2101 9782
imp 9783 89
all 9784
imp 9785 89
* 1 9782
+ 9787 245
= 1501 9788
imp 9789 89
all 9790
imp 9791 89
imp 9792 89
imp 9786 9793
imp 9794 89
= 7 9782
imp 9796 89
all 9797
imp 9798 89
+ 9787 5
= 1501 9800
imp 9801 89
all 9802
imp 9803 89
imp 9804 89
imp 9799 9805
imp 9806 89
imp 9807 2536
imp 9795 9808
* 2032 1501
s 9810
= 174 9811
imp 9812 89
all 9813
imp 9814 89
* 1 9811
+ 9816 17
= 1920 9817
imp 9818 89
all 9819
imp 9820 89
imp 9821 89
imp 9815 9822
imp 9823 89
= 7 9811
imp 9825 89
all 9826
imp 9827 89
+ 9816 5
= 1920 9829
imp 9830 89
all 9831
imp 9832 89
imp 9833 89
imp 9828 9834
imp 9835 89
imp 9836 109
imp 9824 9837
all 9838
* 266 1920
s 9840
= 174 9841
imp 9842 89
all 9843
imp 9844 89
* 1 9841
+ 9846 17
= 2012 9847
imp 9848 89
all 9849
imp 9850 89
imp 9851 89
imp 9845 9852
imp 9853 89
= 7 9841
imp 9855 89
all 9856
imp 9857 89
+ 9846 5
= 2012 9859
imp 9860 89
all 9861
imp 9862 89
imp 9863 89
imp 9858 9864
imp 9865 89
imp 9866 109
imp 9854 9867
all 9868
all 9869
= 2164 334
imp 9871 89
all 9872
imp 9873 89
imp 9874 89
imp 332 9875
imp 9876 89
= 2164 346
imp 9878 89
all 9879
imp 9880 89
imp 9881 89
imp 345 9882
imp 9883 89
imp 9884 109
imp 9877 9885
all 9886
all 9887
all 9888
spec 359 991 2451
spec 9889 521 9890
spec 9870 245 9891
spec 9839 117 9892
spec 9809 1 9893
mp 9780 9894 2451
mp 9753 9895 2451
subst 9768 117 1 9896 2451
intro 9897
* 6 1239
s 9899
= 174 9900
imp 9901 89
all 9902
imp 9903 89
* 1 9900
+ 9905 17
= 1501 9906
imp 9907 89
all 9908
imp 9909 89
imp 9910 89
imp 9904 9911
imp 9912 89
refl 245
law 9914
subst 1905 245 5 9738 9915
subst 9913 5 245 9916 2451
mp 9753 9898 9917
subst 9737 245 5 9738 9918
mp 9078 2451 9919
intro 9920
mp 9651 9722 9921
intro 9922
dne 9923
intro 9924
intro 9925
gen 9926
gen 9927
mp 9423 9649 9928
intro 9929
intro 9930
mp 9445 2451 2451
intro 9932
intro 9933
mp 9447 2451 9934
intro 9935
dne 9936
mp 9445 9931 9937
intro 9938
mp 9441 2451 2451
intro 9940
intro 9941
mp 9447 2451 9942
intro 9943
dne 9944
mp 9441 9939 9945
intro 9946
mp 9448 9947 2451
mp 9648 2451 9948
intro 9949
gen 9950
mp 9450 9641 9951
intro 9952
dne 9953
mp 9426 2451 9954
intro 9955
gen 9956
mp 9402 9419 9957
intro 9958
dne 9959
mp 9400 2451 9960
intro 9961
gen 9962
mp 9305 9389 9963
intro 9964
dne 9965
intro 9966
= 25 173
imp 9968 89
all 9969
imp 9970 89
imp 191 113
imp 9971 9972
spec 129 198 9583
spec 9973 17 9974
spec 107 1 2451
mp 107 9975 9976
mp 784 9977 2451
mp 684 9967 9978
intro 9979
intro 9980
gen 9981
mp 9329 9388 9982
mp 9308 9316 9983
intro 9984
intro 9985
intro 9986
gen 9987
gen 9988
gen 9989
gen 9990
mp 934 9295 9991
intro 9992
mp 309 2451 2451
intro 9994
intro 9995
mp 311 2451 9996
intro 9997
dne 9998
+ 5 304
= 10000 132
spec 9578 304 2451
* 5 328
+ 17 10003
= 10004 1
subst 2630 132 305 2451 2870
= 25 42
spec 15 5 2451
spec 10007 304 10008
subst 10005 305 132 10006 10009
mp 10001 10002 10010
intro 10011
mp 9580 2451 10012
intro 10013
gen 10014
mp 308 9999 10015
intro 10016
dne 10017
intro 10018
gen 10019
gen 10020
gen 10021
gen 10022
mp 901 9993 10023
intro 10024
s 4018
* 10026 1
* 9428 17
s 10028
= 10027 10029
imp 10030 89
all 10031
imp 10032 89
imp 1768 10033
all 10034
imp 10035 89
all 10036
imp 209 733
imp 649 10038
all 10039
* 6 382
s 10041
* 10042 1
* 8032 17
s 10044
= 10043 10045
imp 10046 89
all 10047
imp 10048 89
imp 784 10049
all 10050
imp 10051 89
all 10052
imp 10053 89
imp 10040 10054
imp 725 10055
spec 801 17 2451
spec 10056 5 10057
mp 839 10058 2451
mp 846 10059 2451
= 406 9428
imp 10061 89
all 10062
imp 10063 89
+ 9433 117
= 5 10065
imp 10066 89
all 10067
imp 10068 89
imp 10069 89
imp 10064 10070
imp 10071 89
imp 967 9078
imp 952 10073
all 10074
all 10075
imp 10076 89
imp 10072 10077
imp 10078 89
imp 10079 89
all 10080
imp 10081 89
* 328 5
s 10083
* 327 245
+ 10085 17
* 10084 10086
+ 245 10087
= 10088 334
imp 10089 89
all 10090
imp 10091 89
imp 10092 89
imp 332 10093
imp 10094 89
* 9455 117
s 10096
* 9454 469
+ 10098 132
* 10097 10099
+ 469 10100
= 10101 865
imp 10102 89
all 10103
imp 10104 89
imp 10105 89
imp 863 10106
imp 10107 89
imp 872 10108
imp 857 10109
all 10110
all 10111
imp 10112 89
imp 10095 10113
imp 10114 89
s 313
* 298 132
+ 10117 5
* 10116 10118
+ 132 10119
spec 10080 10120 2451
= 25 327
imp 10122 89
all 10123
imp 10124 89
imp 126 8259
spec 180 5 2451
spec 10126 298 10127
= 133 327
imp 10129 89
all 10130
imp 10131 89
imp 4863 126
imp 3932 10133
imp 113 905
imp 1319 10135
all 10136
spec 130 5 2451
spec 10137 117 10138
spec 10134 298 10139
mp 4859 10140 2451
+ 7918 1
= 10142 327
imp 10143 89
all 10144
imp 10145 89
= 133 7918
imp 10147 89
all 10148
imp 10149 89
* 51 245
= 1334 10151
imp 10152 89
all 10153
imp 10154 89
+ 10151 1
= 10156 5
imp 10157 89
all 10158
imp 10159 89
imp 10160 4863
imp 10155 10161
imp 113 3940
imp 4900 10163
all 10164
spec 130 117 2451
spec 10165 7895 10166
spec 10162 298 10167
= 117 7895
imp 2536 4863
spec 115 117 2451
spec 10170 7895 10171
= 1 7918
spec 56 117 2451
refl 7895
law 10175
subst 10173 7895 117 10174 10176
mp 10169 10172 10177
mp 10150 10168 10178
= 133 132
imp 10180 89
all 10181
imp 10182 89
= 10156 251
imp 10184 89
all 10185
imp 10186 89
imp 4863 10187
imp 3889 10188
= 435 246
imp 10190 89
all 10191
imp 10192 89
+ 7933 1
= 10194 541
imp 10195 89
all 10196
imp 10197 89
imp 113 10198
imp 10193 10199
all 10200
= 10194 153
imp 10202 89
all 10203
imp 10204 89
imp 113 10205
imp 839 10206
all 10207
all 10208
spec 162 51 2451
spec 10209 173 10210
spec 10201 117 10211
spec 10189 117 10212
spec 439 17 2451
mp 3885 10213 10214
spec 97 117 2451
mp 10183 10215 10216
mp 10146 10179 10217
mp 10132 10141 10218
mp 10125 10128 10219
mp 332 2451 10220
* 1 10118
+ 10222 132
* 10223 299
+ 10224 5
= 10120 10225
spec 10090 10223 2451
s 816
* 10228 10086
+ 245 10229
* 1 10086
+ 10231 245
* 10232 328
+ 10233 17
= 10230 10234
* 9428 1
s 10236
* 9427 382
+ 10238 5
* 10237 10239
+ 382 10240
* 1 10239
+ 10242 382
* 10243 9428
+ 10244 5
= 10241 10245
all 10246
* 9455 1
s 10248
* 9454 17
+ 10250 5
* 10249 10251
+ 17 10252
* 1 10251
+ 10254 17
* 10255 9455
+ 10256 5
= 10253 10257
all 10258
all 10259
spec 814 298 2451
spec 10260 132 10261
spec 10247 5 10262
spec 10235 1 10263
mp 10226 10227 10264
intro 10265
mp 10092 10221 10266
intro 10267
mp 10095 2451 10268
* 859 1
= 10270 10100
imp 10271 89
all 10272
imp 10273 89
* 8596 1
= 10275 5
imp 10276 89
all 10277
imp 10278 89
+ 521 5
= 10280 8633
imp 10281 89
all 10282
imp 10283 89
imp 10284 89
imp 8632 10285
imp 10286 89
imp 10279 10287
imp 8640 10288
+ 10238 117
* 10029 10290
= 174 8642
imp 10292 89
all 10293
imp 10294 89
+ 8647 17
= 991 10296
imp 10297 89
all 10298
imp 10299 89
imp 10300 89
imp 10295 10301
imp 10302 89
* 8642 1
= 10304 5
imp 10305 89
all 10306
imp 10307 89
+ 991 5
= 10309 10296
imp 10310 89
all 10311
imp 10312 89
imp 10313 89
imp 10295 10314
imp 10315 89
imp 10308 10316
imp 10303 10317
all 10318
= 174 9187
imp 10320 89
all 10321
imp 10322 89
+ 9192 17
= 1239 10324
imp 10325 89
all 10326
imp 10327 89
imp 10328 89
imp 10323 10329
imp 10330 89
* 9187 1
= 10332 5
imp 10333 89
all 10334
imp 10335 89
+ 1239 5
= 10337 10324
imp 10338 89
all 10339
imp 10340 89
imp 10341 89
imp 10323 10342
imp 10343 89
imp 10336 10344
imp 10331 10345
all 10346
all 10347
= 1501 334
imp 10349 89
all 10350
imp 10351 89
imp 10352 89
imp 332 10353
imp 10354 89
+ 1501 5
= 10356 334
imp 10357 89
all 10358
imp 10359 89
imp 10360 89
imp 332 10361
imp 10362 89
imp 820 10363
imp 10355 10364
all 10365
all 10366
all 10367
spec 834 382 2451
spec 10368 245 10369
spec 10348 5 10370
spec 10319 1 10371
spec 10289 10291 10372
mp 872 10373 2451
= 10270 10097
imp 10375 89
all 10376
imp 10377 89
* 464 469
s 10379
* 10380 132
s 10381
= 10275 10382
imp 10383 89
all 10384
imp 10385 89
* 10382 5
= 10275 10387
imp 10388 89
all 10389
imp 10390 89
imp 10386 10391
= 10304 17
imp 10393 89
all 10394
imp 10395 89
= 10304 69
imp 10397 89
all 10398
imp 10399 89
imp 10396 10400
all 10401
spec 669 10026 2451
spec 10402 10029 10403
spec 10392 10290 10404
* 6 469
s 10406
* 10407 1
= 10408 10382
imp 10409 89
all 10410
imp 10411 89
imp 3081 10412
spec 10413 5 2451
mp 857 10414 2451
mp 10378 10405 10415
mp 10274 10374 10416
intro 10417
intro 10418
gen 10419
gen 10420
mp 10112 10269 10421
intro 10422
mp 10115 10121 10423
intro 10424
mp 10082 2451 10425
intro 10426
gen 10427
mp 10037 10060 10428
intro 10429
dne 10430
intro 10431
intro 10432
intro 10433
gen 10434
gen 10435
gen 10436
gen 10437
mp 896 10025 10438
intro 10439
mp 332 2451 2451
intro 10441
intro 10442
mp 340 2451 10443
intro 10444
dne 10445
mp 332 2451 10446
mp 338 2451 2451
intro 10448
intro 10449
mp 340 2451 10450
intro 10451
dne 10452
+ 382 17
= 10454 10065
imp 10455 89
all 10456
imp 10457 89
= 10236 17
imp 10459 89
all 10460
+ 469 117
+ 9460 132
= 10462 10463
imp 10464 89
all 10465
imp 10466 89
* 8 9428
+ 10468 117
= 10454 10469
spec 10465 8 2451
* 18 9455
+ 10472 132
= 7220 10473
* 5 9428
+ 10475 117
refl 382
law 10477
subst 1993 382 10476 2451 10478
* 17 9455
+ 10480 132
+ 10481 1
= 10482 10473
* 9455 5
= 1 10484
refl 10236
law 10486
subst 10485 10236 17 2451 10487
subst 1655 17 10236 10488 3590
+ 10481 10484
= 10490 1
* 1 6351
* 5 6351
+ 610 117
+ 10493 10494
+ 5 10495
+ 3511 10496
+ 10492 10497
+ 1 10498
= 1 10473
= 10473 1
+ 10493 610
+ 5 10502
+ 3511 10503
+ 10492 10504
+ 1 10505
+ 10506 117
* 245 382
* 5 10508
* 17 10508
* 17 382
+ 10510 10511
+ 17 10512
+ 383 10513
+ 10509 10514
+ 5 10515
+ 10516 132
= 10517 1
+ 10505 117
+ 1 10519
+ 10515 132
+ 5 10521
= 10522 8
= 10521 1
+ 10504 117
+ 10492 10525
+ 10514 132
+ 10509 10527
+ 10509 1
= 10528 10529
= 10527 1
+ 10503 117
+ 3511 10532
+ 10513 132
+ 383 10534
+ 383 1
= 10535 10536
= 10534 1
+ 10502 117
+ 5 10539
+ 10512 132
+ 17 10541
= 10542 25
+ 10512 1
+ 10511 1
+ 10510 10545
= 10544 10546
* 382 469
* 117 10548
+ 10549 5
+ 10550 1
+ 10549 8
= 10551 10552
all 10553
spec 23 10493 2451
spec 10554 610 10555
spec 10547 117 10556
refl 10540
law 10558
subst 10543 10539 10495 10557 10559
+ 10513 1
+ 17 10544
= 10561 10562
+ 117 8
= 164 10564
all 10565
spec 23 5 2451
spec 10566 10502 10567
spec 10563 117 10568
subst 10538 10540 10496 10560 10569
refl 10533
law 10571
subst 10537 10532 10496 10570 10572
+ 10514 1
+ 383 10561
= 10574 10575
+ 5748 5
+ 10577 1
+ 5748 8
= 10578 10579
all 10580
spec 23 3511 2451
spec 10581 10503 10582
spec 10576 117 10583
subst 10531 10533 10497 10573 10584
refl 10526
law 10586
subst 10530 10525 10497 10585 10587
+ 10515 1
+ 10509 10574
= 10589 10590
* 17 10548
+ 10592 5
+ 10593 1
+ 10592 8
= 10594 10595
all 10596
spec 23 10492 2451
spec 10597 10504 10598
spec 10591 117 10599
subst 10524 10526 10498 10588 10600
refl 10520
law 10602
subst 10523 10519 10498 10601 10603
+ 10516 1
+ 5 10589
= 10605 10606
spec 23 1 2451
spec 22 10505 10608
spec 10607 117 10609
subst 10518 10520 10499 10604 10610
= 10473 4059
= 10472 1
+ 6351 245
+ 51 10614
* 13 10615
+ 5 17
+ 10508 382
+ 51 10618
* 10617 10619
= 10620 1
+ 10492 3511
+ 1 10622
+ 10623 10503
+ 10509 383
+ 5 10625
+ 10626 10513
= 10627 1
+ 10622 10503
+ 1 10629
+ 10625 10513
+ 5 10631
= 10632 8
+ 10625 1
+ 10509 10536
= 10634 10635
spec 10597 3511 10598
spec 10636 10503 10637
refl 10630
law 10639
subst 10633 10629 10505 10638 10640
+ 10626 1
+ 5 10634
= 10642 10643
spec 22 10622 10608
spec 10644 10503 10645
subst 10628 10630 10506 10641 10646
* 1 10615
* 5 10615
+ 10648 10649
* 5 10619
* 17 10619
+ 10651 10652
= 10653 1
+ 10623 10649
+ 10626 10652
= 10656 10642
= 10652 1
* 5 51
* 5 10614
+ 10659 10660
* 17 51
* 17 10618
+ 10662 10663
= 10664 1
+ 5 10660
+ 17 10663
= 10667 25
+ 10508 1
* 17 10669
+ 10510 70
= 10670 10671
* 117 8
+ 153 658
= 10673 10674
all 10675
spec 74 5 2451
spec 10676 6351 10677
spec 10672 245 10678
refl 10666
law 10680
subst 10668 10660 10502 10679 10681
+ 1 10663
= 10664 10683
refl 10661
law 10685
subst 10684 10659 5 6958 10686
subst 10665 10666 10503 10682 10687
* 17 435
+ 10662 70
= 10689 10690
spec 10676 51 10677
spec 10691 10614 10692
subst 10658 10661 10503 10688 10693
refl 10655
law 10695
subst 10657 10649 10503 10694 10696
+ 1 10652
= 10653 10698
= 10651 1
* 1 10614
+ 52 10701
* 5 10618
+ 10659 10703
= 10704 1
+ 1 10701
+ 5 10703
= 10707 8
* 5 10669
+ 10509 59
= 10709 10710
spec 74 1 2451
spec 73 6351 10712
spec 10711 245 10713
refl 10706
law 10715
subst 10708 10701 10622 10714 10716
+ 1 10703
= 10704 10718
spec 53 1 2451
refl 10702
law 10721
subst 10719 52 1 10720 10722
subst 10705 10706 10623 10717 10723
* 5 435
+ 10659 59
= 10725 10726
spec 73 51 10712
spec 10727 10614 10728
subst 10700 10702 10623 10724 10729
refl 10650
law 10731
subst 10699 10648 10623 10730 10732
subst 10654 10655 10624 10697 10733
* 10617 1
+ 59 70
= 10735 10736
spec 80 1 2451
spec 79 5 10738
spec 10737 10615 10739
subst 10621 10650 10624 10734 10740
subst 10621 10624 10506 10647 10741
* 13 9428
* 10617 9455
= 10744 10735
= 9455 1
+ 10614 51
+ 10618 51
= 10748 1
+ 51 245
+ 6351 10750
+ 10508 435
+ 51 10669
= 10752 10753
+ 10548 8
+ 10548 1
+ 5 10756
= 10755 10757
all 10758
spec 34 6351 2451
spec 10759 51 10760
spec 10754 245 10761
+ 6351 7263
+ 382 51
+ 10508 10764
= 10765 10669
+ 1 382
= 1493 10767
spec 15 245 2451
spec 10768 51 10769
refl 10763
law 10771
subst 10766 7263 10750 10770 10772
+ 10618 1
+ 10508 1493
= 10774 10775
+ 10548 5
+ 10777 1
= 10778 10755
all 10779
spec 23 6351 2451
spec 10780 245 10781
spec 10776 51 10782
subst 10749 10763 10751 10773 10783
subst 10749 10751 10615 10762 10784
s 10614
= 1 10748
+ 10614 0
s 10788
+ 10618 0
s 10790
= 10791 198
add0 10614
law 10793
refl 10789
law 10795
subst 10792 10788 10614 10794 10796
addS 10614 0
law 10798
subst 10749 10789 10786 10797 10799
refl 10747
law 10801
subst 10787 10747 10786 10800 10802
= 9455 198
= 9454 1
* 7249 245
* 10750 382
= 10807 1
+ 245 6351
spec 10768 6351 10769
+ 10151 6351
* 51 382
+ 10812 10508
+ 1 10508
= 10813 10814
spec 56 245 2451
refl 10811
law 10817
subst 10815 10151 245 10816 10818
* 10750 1
+ 55 1273
= 10820 10821
+ 51 5
* 10823 1
+ 55 59
= 10824 10825
all 10826
spec 80 51 2451
spec 10827 132 10828
spec 10822 245 10829
subst 10808 10811 10809 10819 10830
subst 10808 10809 10614 10810 10831
= 9454 7004
= 246 1
= 1 7263
= 7263 1
+ 132 0
s 10837
= 6869 198
add0 132
law 10840
refl 10838
law 10842
subst 10839 10837 132 10841 10843
addS 132 0
law 10845
subst 10836 10838 243 10844 10846
refl 7261
law 10848
subst 10835 7261 243 10847 10849
subst 10834 7261 7249 7266 10850
refl 9427
law 10852
subst 10833 243 7249 10851 10853
subst 10805 10806 10614 10832 10854
refl 9428
law 10856
subst 10804 9427 10614 10855 10857
subst 10746 10786 10747 10803 10858
subst 10746 10747 10615 10785 10859
refl 10743
law 10861
subst 10745 9428 10615 10860 10862
= 10472 9460
spec 10007 1 10008
refl 10468
law 10866
subst 10864 8 13 10865 10867
subst 10613 10743 10616 10863 10868
subst 10613 10616 10506 10742 10869
refl 10469
law 10871
subst 10612 10468 10506 10870 10872
subst 10501 10507 10499 10611 10873
subst 10500 10469 10499 10874 10872
+ 10496 10623
+ 10511 132
+ 10510 10877
+ 17 10878
+ 10879 10626
= 10880 1
+ 3511 10495
+ 10492 10882
+ 1 10883
+ 5 10884
+ 383 10878
+ 10509 10886
+ 5 10887
+ 17 10888
= 10889 1
+ 5 10883
+ 1 10891
+ 17 10887
+ 5 10893
= 10894 8
= 10893 1
+ 5 10882
+ 10492 10897
+ 17 10886
+ 10509 10899
= 10900 10529
+ 17 10536
+ 383 25
= 10902 10903
+ 5 118
= 10564 10905
all 10906
spec 34 5 2451
spec 10907 3511 10908
spec 10904 10495 10909
refl 10898
law 10911
subst 10901 10897 10497 10910 10912
+ 17 10529
+ 10509 25
= 10914 10915
spec 10907 10492 10908
spec 10916 10882 10917
subst 10896 10898 10498 10913 10918
refl 10892
law 10920
subst 10895 10891 10498 10919 10921
spec 10907 1 10908
spec 32 10883 10923
subst 10890 10892 10499 10922 10924
+ 10495 10623
+ 5 10926
+ 10878 10626
+ 17 10928
= 10929 25
= 10928 1
+ 3511 10494
+ 10492 10932
+ 1 10933
+ 10493 10934
+ 383 10877
+ 10509 10936
+ 5 10937
+ 10510 10938
= 10939 1
+ 10493 10933
+ 1 10941
+ 10510 10937
+ 5 10943
= 10944 8
= 10943 1
+ 10493 10932
+ 10492 10947
+ 10510 10936
+ 10509 10949
= 10950 10529
+ 10510 10536
+ 10510 1
+ 383 10953
= 10952 10954
+ 10549 1
+ 5 10956
= 10552 10957
all 10958
spec 34 10493 2451
spec 10959 3511 10960
spec 10955 10494 10961
refl 10948
law 10963
subst 10951 10947 10882 10962 10964
+ 10510 10529
+ 10509 10953
= 10966 10967
spec 10959 10492 10960
spec 10968 10932 10969
subst 10946 10948 10883 10965 10970
refl 10942
law 10972
subst 10945 10941 10883 10971 10973
+ 10510 8
+ 5 10953
= 10975 10976
spec 10959 1 10960
spec 10977 10933 10978
subst 10940 10942 10884 10974 10979
+ 10494 10623
+ 10493 10981
+ 10877 10626
+ 10510 10983
= 10984 10953
= 10983 1
+ 3511 117
+ 10492 10987
+ 1 10988
+ 610 10989
+ 383 132
+ 10509 10991
+ 5 10992
+ 10511 10993
= 10994 1
+ 610 10988
+ 1 10996
+ 10511 10992
+ 5 10998
= 10999 8
= 10998 1
+ 610 10987
+ 10492 11002
+ 10511 10991
+ 10509 11004
= 11005 10529
+ 10511 10536
+ 383 10545
= 11007 11008
+ 7612 8
+ 7612 1
+ 5 11011
= 11010 11012
all 11013
spec 34 610 2451
spec 11014 3511 11015
spec 11009 117 11016
refl 11003
law 11018
subst 11006 11002 10932 11017 11019
+ 10511 10529
+ 10509 10545
= 11021 11022
spec 11014 10492 11015
spec 11023 10987 11024
subst 11001 11003 10933 11020 11025
refl 10997
law 11027
subst 11000 10996 10933 11026 11028
+ 10511 8
+ 5 10545
= 11030 11031
spec 11014 1 11015
spec 11032 10988 11033
subst 10995 10997 10934 11029 11034
+ 117 10623
+ 610 11036
+ 132 10626
+ 10511 11038
= 11039 10545
= 11038 1
+ 117 10622
+ 1 11042
+ 132 10625
+ 5 11044
= 11045 8
= 11044 1
+ 117 3511
+ 10492 11048
+ 132 383
+ 10509 11050
= 11051 10529
= 133 4059
spec 15 117 2451
spec 11053 3511 11054
refl 11049
law 11056
subst 11052 11048 10987 11055 11057
+ 132 10529
+ 10509 133
= 11059 11060
+ 245 8
+ 5 1334
= 11062 11063
all 11064
spec 34 117 2451
spec 11065 10492 11066
spec 11061 3511 11067
subst 11047 11049 10988 11058 11068
refl 11043
law 11070
subst 11046 11042 10988 11069 11071
spec 11065 1 11066
spec 7256 10622 11073
subst 11041 11043 10989 11072 11074
refl 11037
law 11076
subst 11040 11036 10989 11075 11077
+ 10877 1
+ 10511 133
= 11079 11080
+ 7612 5
+ 11082 1
= 11083 11010
all 11084
spec 23 610 2451
spec 11085 117 11086
spec 11081 10623 11087
subst 10986 11037 10990 11078 11088
subst 10986 10990 10934 11035 11089
refl 10982
law 11091
subst 10985 10981 10934 11090 11092
+ 10878 1
+ 10510 11079
= 11094 11095
spec 10554 10494 10555
spec 11096 10623 11097
subst 10931 10982 10935 11093 11098
subst 10931 10935 10884 10980 11099
refl 10927
law 11101
subst 10930 10926 10884 11100 11102
+ 10879 1
+ 17 11094
= 11104 11105
spec 10566 10495 10567
spec 11106 10623 11107
subst 10881 10927 10885 11103 11108
subst 10881 10885 10499 10925 11109
+ 10496 10236
+ 10879 10484
= 11112 11104
= 10484 1
* 10615 1
* 10619 5
= 11116 1
* 10614 1
+ 55 11118
* 10618 5
+ 363 11120
= 11121 1
+ 1 11118
+ 5 11120
= 11124 8
= 11120 1
+ 6399 1273
* 10508 5
+ 11128 3705
= 11129 1
+ 10492 1273
+ 10509 3705
= 11132 10529
= 1544 7004
spec 66 245 2451
spec 11134 1 11135
refl 11131
law 11137
subst 11133 1273 3511 11136 11138
+ 1 3705
= 11129 11140
= 11128 1
* 132 3511
* 245 383
= 11144 1
* 3488 245
* 610 1
* 5 1273
= 11147 11148
spec 85 132 7134
spec 11149 245 11150
* 1418 245
* 3096 382
= 11153 7004
spec 6343 1 6344
refl 11152
law 11156
subst 11154 1418 3488 11155 11157
= 1 11153
spec 7539 1 7540
spec 6384 245 11160
subst 11159 11152 11143 11161 11157
subst 11145 11152 11146 11158 11162
subst 11145 11146 10492 11151 11163
* 245 3705
= 11165 1273
refl 6400
law 11167
subst 11166 1273 3511 11136 11168
* 10508 1
* 245 1544
= 11170 11171
spec 7539 245 7540
spec 11172 1 11173
subst 11142 6400 11143 11169 11174
subst 11142 11143 10492 11164 11175
refl 11127
law 11177
subst 11141 6399 10492 11176 11178
subst 11130 11131 10622 11139 11179
* 10618 1
+ 11170 1544
= 11181 11182
* 10777 1
* 10548 1
+ 11185 59
= 11184 11186
all 11187
spec 80 6351 2451
spec 11188 245 11189
spec 11183 1 11190
subst 11126 11127 10622 11180 11191
refl 11123
law 11193
subst 11125 11118 10622 11192 11194
+ 1 11120
= 11121 11196
spec 56 1 2451
refl 11119
law 11199
subst 11197 55 1 11198 11200
subst 11122 11123 10623 11195 11201
* 10619 1
+ 55 11181
= 11203 11204
spec 10827 10614 10828
spec 11205 1 11206
subst 11117 11119 10623 11202 11207
= 10484 64
subst 11209 9428 10615 10860 10487
subst 11114 11115 10623 11208 11210
refl 11111
law 11212
subst 11113 10236 10623 11211 11213
+ 1 10484
= 10490 11215
= 10481 1
= 10481 4059
= 10480 1
= 10480 70
refl 10475
law 11221
subst 11220 9428 10615 10860 11222
subst 11219 10649 10503 10694 11223
refl 10476
law 11225
subst 11218 10475 10503 11224 11226
subst 11217 10532 10496 10570 11227
+ 10476 10236
refl 11229
law 11230
subst 11216 10476 10496 11228 11231
subst 10491 11111 10876 11214 11232
subst 10491 10876 10499 11110 11233
subst 10491 10499 10469 10875 11234
subst 10483 10236 17 10489 11235
subst 10474 10476 382 10479 11236
mp 10470 10471 11237
intro 11238
mp 10467 2451 11239
intro 11240
gen 11241
mp 10461 2451 11242
intro 11243
dne 11244
mp 10458 2451 11245
intro 11246
gen 11247
mp 337 10453 11248
intro 11249
dne 11250
mp 825 10447 11251
intro 11252
intro 11253
intro 11254
gen 11255
gen 11256
gen 11257
gen 11258
gen 11259
mp 835 10440 11260
intro 11261
* 935 1738
+ 117 11263
= 11264 1
* 1 6359
* 1 5754
* 117 117
* 17 11268
* 1 11269
+ 17 5754
+ 5 11271
+ 11270 11272
+ 11267 11273
+ 11266 11274
+ 64 11275
* 5 1738
+ 11277 117
* 11278 243
+ 11279 17
= 1 11280
= 11280 1
+ 11270 11271
+ 11267 11283
+ 11266 11284
+ 64 11285
+ 11286 5
* 5 6340
* 132 132
* 117 11289
* 5 11290
+ 117 6347
+ 11291 11292
+ 6348 11293
+ 11288 11294
+ 5578 11295
+ 11296 17
= 11297 1
+ 11285 5
+ 64 11299
+ 11295 17
+ 5578 11301
+ 5578 1
= 11302 11303
= 11301 1
+ 11284 5
+ 11266 11306
+ 11294 17
+ 11288 11308
+ 11288 1
= 11309 11310
= 11308 1
+ 11283 5
+ 11267 11313
+ 11293 17
+ 6348 11315
+ 6348 1
= 11316 11317
= 11315 1
+ 11271 5
+ 11270 11320
+ 11292 17
+ 11291 11322
+ 11291 1
= 11323 11324
= 11322 1
+ 5 5754
+ 17 11327
+ 117 25
+ 17 118
= 11329 11330
spec 7257 5 7258
spec 11331 5754 11332
+ 5754 5
+ 17 11334
+ 6347 17
+ 117 11336
= 11337 118
+ 6347 1
+ 1 6347
= 11339 11340
spec 15 5754 2451
spec 11341 5 11342
refl 11335
law 11344
subst 11338 11334 11327 11343 11345
+ 11292 1
+ 117 11339
= 11347 11348
spec 7276 5754 7277
spec 11349 5 11350
subst 11326 11335 11328 11346 11351
subst 11326 11328 11272 11333 11352
refl 11321
law 11354
subst 11325 11320 11272 11353 11355
+ 11293 1
+ 11291 11347
= 11357 11358
* 245 245
* 132 11360
* 17 11361
+ 11362 5
+ 11363 1
+ 11362 8
= 11364 11365
all 11366
spec 23 11270 2451
spec 11367 11271 11368
spec 11359 5 11369
subst 11319 11321 11273 11356 11370
refl 11314
law 11372
subst 11318 11313 11273 11371 11373
+ 11294 1
+ 6348 11357
= 11375 11376
* 17 6351
+ 11378 5
+ 11379 1
+ 11378 8
= 11380 11381
all 11382
spec 23 11267 2451
spec 11383 11283 11384
spec 11377 5 11385
subst 11312 11314 11274 11374 11386
refl 11307
law 11388
subst 11311 11306 11274 11387 11389
+ 11295 1
+ 11288 11375
= 11391 11392
* 17 1041
+ 11394 5
+ 11395 1
+ 11394 8
= 11396 11397
all 11398
spec 23 11266 2451
spec 11399 11284 11400
spec 11393 5 11401
subst 11305 11307 11275 11390 11402
refl 11300
law 11404
subst 11304 11299 11275 11403 11405
+ 11296 1
+ 5578 11391
= 11407 11408
+ 11334 1
+ 5754 8
= 11410 11411
all 11412
spec 23 64 2451
spec 11413 11285 11414
spec 11409 5 11415
subst 11298 11300 11276 11406 11416
= 11280 42
= 11279 1
+ 11267 17
+ 64 11420
* 11421 7194
+ 6348 117
+ 5578 11423
* 11424 7249
= 11425 1
+ 64 11266
+ 11427 11284
+ 5578 11288
+ 11429 1
+ 5578 11310
= 11430 11431
spec 11413 11266 11414
spec 11432 11284 11433
* 64 7194
* 11420 7194
+ 11435 11436
* 5578 7249
* 11423 7249
+ 11438 11439
= 11440 1
+ 11427 11436
+ 11429 11439
= 11443 11430
= 11439 1
+ 11267 11270
+ 11446 11271
+ 6348 11291
+ 11448 1
+ 6348 11324
= 11449 11450
spec 11383 11270 11384
spec 11451 11271 11452
* 11267 7194
* 17 7194
+ 11454 11455
* 6348 7249
* 117 7249
+ 11457 11458
= 11459 1
+ 11446 11455
+ 11448 11458
= 11462 11449
= 11458 1
+ 10662 5754
* 117 51
+ 11466 6347
= 11467 11340
spec 53 17 2451
refl 11465
law 11470
subst 11468 10662 17 11469 11471
* 117 435
+ 11466 658
= 11473 11474
* 132 8
+ 1747 1418
= 11476 11477
all 11478
spec 74 17 2451
spec 11479 51 11480
spec 11475 117 11481
subst 11464 11465 11271 11472 11482
refl 11461
law 11484
subst 11463 11455 11271 11483 11485
+ 1 11458
= 11459 11487
= 11457 1
* 11267 51
* 11267 117
+ 11490 11491
* 6348 51
* 6348 132
+ 11493 11494
= 11495 1
+ 11267 11491
+ 6348 11494
= 11498 11317
= 11494 1
* 5754 117
* 1 11501
* 6347 132
* 5 11503
= 11504 59
* 6347 1
* 117 1418
= 11506 11507
all 7145
spec 86 17 2451
spec 11509 117 11510
spec 11508 117 11511
refl 11502
law 11513
subst 11505 11501 11269 11512 11514
* 6348 1
* 5 11506
= 11516 11517
spec 85 5754 7134
spec 11518 117 11519
subst 11500 11502 11270 11515 11520
refl 11497
law 11522
subst 11499 11491 11270 11521 11523
+ 1 11494
= 11495 11525
spec 53 11267 2451
refl 11492
law 11528
subst 11526 11490 11267 11527 11529
subst 11496 11497 11446 11524 11530
* 6348 435
+ 11493 11516
= 11532 11533
* 11378 8
* 11378 5
* 11378 1
+ 11536 11537
= 11535 11538
all 11539
spec 74 11267 2451
spec 11540 51 11541
spec 11534 117 11542
subst 11489 11492 11446 11531 11543
refl 11456
law 11545
subst 11488 11454 11446 11544 11546
subst 11460 11461 11447 11486 11547
* 11423 1
+ 11516 658
= 11549 11550
* 11379 1
+ 11537 59
= 11552 11553
all 11554
spec 80 11267 2451
spec 11555 17 11556
spec 11551 7194 11557
subst 11445 11456 11447 11548 11558
subst 11445 11447 11284 11453 11559
refl 11442
law 11561
subst 11444 11436 11284 11560 11562
+ 1 11439
= 11440 11564
= 11438 1
* 64 51
* 64 117
+ 11567 11568
* 5578 51
* 5578 132
+ 11570 11571
= 11572 1
+ 64 11568
+ 5578 11571
= 11575 11303
* 5578 1
* 5 70
= 11577 11578
spec 85 5 7134
spec 11579 117 11580
refl 11574
law 11582
subst 11576 11568 11266 11581 11583
+ 1 11571
= 11572 11585
spec 53 64 2451
refl 11569
law 11588
subst 11586 11567 64 11587 11589
subst 11573 11574 11427 11584 11590
* 5578 435
+ 11570 11577
= 11592 11593
* 5754 8
* 5754 5
* 5754 1
+ 11596 11597
= 11595 11598
all 11599
spec 74 64 2451
spec 11600 51 11601
spec 11594 117 11602
subst 11566 11569 11427 11591 11603
refl 11437
law 11605
subst 11565 11435 11427 11604 11606
subst 11441 11442 11428 11563 11607
* 11424 1
+ 11577 11549
= 11609 11610
* 11334 1
+ 11597 59
= 11612 11613
all 11614
spec 80 64 2451
spec 11615 11420 11616
spec 11611 7194 11617
subst 11426 11437 11428 11608 11618
subst 11426 11428 11286 11434 11619
* 11421 266
* 11424 243
= 11622 11609
= 243 1
spec 11053 51 11054
= 1 7261
= 7261 1
= 10838 198
add0 117
law 11629
refl 7228
law 11631
subst 11628 6978 117 11630 11632
addS 117 0
law 11634
subst 11627 7228 266 11633 11635
refl 7224
law 11637
subst 11626 7224 266 11636 11638
subst 11624 7224 7194 11625 11639
refl 11621
law 11641
subst 11623 266 7194 11640 11642
* 1 243
= 11279 11644
= 11278 1
+ 64 11267
+ 11647 17
+ 5578 6348
+ 11649 1
+ 5578 11317
= 11650 11651
spec 11413 11267 11414
spec 11652 17 11653
= 11278 7220
= 11277 1
* 1 11327
* 5 25
+ 5578 59
= 11658 11659
spec 73 5 10712
spec 11660 5754 11661
= 11277 59
= 1738 1
= 1738 42
spec 6373 17 6374
refl 804
law 11667
subst 11665 714 5754 11666 11668
subst 11664 11334 11327 11343 11669
refl 807
law 11671
subst 11663 804 11327 11670 11672
subst 11656 11657 11647 11662 11673
refl 808
law 11675
subst 11655 807 11647 11674 11676
subst 11646 11648 11421 11654 11677
refl 809
law 11679
subst 11645 808 11421 11678 11680
subst 11419 11621 11422 11643 11681
subst 11419 11422 11286 11620 11682
refl 810
law 11684
subst 11418 809 11286 11683 11685
subst 11282 11287 11276 11417 11686
subst 11281 810 11276 11687 11685
+ 11270 11327
+ 11267 11689
+ 11266 11690
+ 64 11691
+ 17 11692
+ 17 6347
+ 11291 11694
+ 6348 11695
+ 11288 11696
+ 5578 11697
+ 117 11698
= 11699 1
+ 17 11691
+ 64 11701
+ 117 11697
+ 5578 11703
= 11704 11303
= 11703 1
+ 17 11690
+ 11266 11707
+ 117 11696
+ 11288 11709
= 11710 11310
= 11709 1
+ 17 11689
+ 11267 11713
+ 117 11695
+ 6348 11715
= 11716 11317
= 11715 1
+ 11270 11328
+ 117 11694
+ 11291 11720
= 11721 11324
refl 11719
law 11723
subst 11722 11328 11272 11333 11724
+ 117 11324
+ 11291 118
= 11726 11727
spec 7257 11270 7258
spec 11728 11327 11729
subst 11718 11719 11273 11725 11730
refl 11714
law 11732
subst 11717 11713 11273 11731 11733
+ 117 11317
+ 6348 118
= 11735 11736
spec 7257 11267 7258
spec 11737 11689 11738
subst 11712 11714 11274 11734 11739
refl 11708
law 11741
subst 11711 11707 11274 11740 11742
+ 117 11310
+ 11288 118
= 11744 11745
spec 7257 11266 7258
spec 11746 11690 11747
subst 11706 11708 11275 11743 11748
refl 11702
law 11750
subst 11705 11701 11275 11749 11751
+ 117 11303
+ 5578 118
= 11753 11754
spec 7257 64 7258
spec 11755 11691 11756
subst 11700 11702 11276 11752 11757
= 11264 118
= 11263 1
+ 1 568
+ 51 11761
* 11762 11327
+ 5 6354
+ 51 11764
* 11765 11694
= 11766 1
+ 11266 11446
+ 64 11768
+ 11327 11769
+ 11288 11448
+ 5578 11771
+ 11694 11772
= 11773 1
+ 11270 5754
+ 11267 11775
+ 11266 11776
+ 64 11777
+ 5 11778
+ 11291 6347
+ 6348 11780
+ 11288 11781
+ 5578 11782
+ 17 11783
= 11784 1
+ 5 11777
+ 64 11786
+ 17 11782
+ 5578 11788
= 11789 11303
= 11788 1
+ 5 11776
+ 11266 11792
+ 17 11781
+ 11288 11794
= 11795 11310
= 11794 1
+ 5 11775
+ 11267 11798
+ 17 11780
+ 6348 11800
= 11801 11317
+ 17 11324
+ 11291 25
= 11803 11804
spec 10907 11270 10908
spec 11805 5754 11806
refl 11799
law 11808
subst 11802 11798 11689 11807 11809
+ 17 11317
+ 6348 25
= 11811 11812
spec 10907 11267 10908
spec 11813 11775 11814
subst 11797 11799 11690 11810 11815
refl 11793
law 11817
subst 11796 11792 11690 11816 11818
+ 17 11310
+ 11288 25
= 11820 11821
spec 10907 11266 10908
spec 11822 11776 11823
subst 11791 11793 11691 11819 11824
refl 11787
law 11826
subst 11790 11786 11691 11825 11827
+ 17 11303
+ 5578 25
= 11829 11830
spec 10907 64 10908
spec 11831 11777 11832
subst 11785 11787 11692 11828 11833
+ 5754 11769
+ 5 11835
+ 6347 11772
+ 17 11837
= 11838 25
= 11837 1
+ 5754 11768
+ 64 11841
+ 6347 11771
+ 5578 11843
= 11844 11303
= 11843 1
+ 5754 11446
+ 11266 11847
+ 6347 11448
+ 11288 11849
= 11850 11310
= 11849 1
+ 5754 11270
+ 11267 11853
+ 6347 11291
+ 6348 11855
= 11856 11317
spec 11341 11270 11342
refl 11854
law 11859
subst 11857 11853 11775 11858 11860
+ 6347 11317
+ 6348 11339
= 11862 11863
+ 6351 8
+ 6351 1
+ 5 11866
= 11865 11867
all 11868
spec 34 5754 2451
spec 11869 11267 11870
spec 11864 11270 11871
subst 11852 11854 11776 11861 11872
refl 11848
law 11874
subst 11851 11847 11776 11873 11875
+ 6347 11310
+ 11288 11339
= 11877 11878
spec 11869 11266 11870
spec 11879 11446 11880
subst 11846 11848 11777 11876 11881
refl 11842
law 11883
subst 11845 11841 11777 11882 11884
+ 6347 11303
+ 5578 11339
= 11886 11887
spec 11869 64 11870
spec 11888 11768 11889
subst 11840 11842 11778 11885 11890
refl 11836
law 11892
subst 11839 11835 11778 11891 11893
+ 11694 1
+ 17 11339
= 11895 11896
spec 10566 5754 10567
spec 11897 11769 11898
subst 11774 11836 11779 11894 11899
subst 11774 11779 11692 11834 11900
* 51 11327
* 11761 11327
+ 11902 11903
* 51 11694
* 11764 11694
+ 11905 11906
= 11907 1
+ 11327 11903
+ 11694 11906
= 11910 11895
= 11906 1
+ 11266 11270
+ 11647 11913
+ 11288 11291
+ 11649 11915
= 11916 1
+ 11267 11913
+ 64 11918
+ 6348 11915
+ 5578 11920
= 11921 11303
+ 6348 11310
+ 11288 11317
= 11923 11924
+ 11378 1
+ 5 11926
= 11381 11927
all 11928
spec 34 11267 2451
spec 11929 11266 11930
spec 11925 11270 11931
refl 11919
law 11933
subst 11922 11918 11768 11932 11934
spec 11652 11913 11653
subst 11917 11919 11769 11935 11936
* 568 11327
+ 11657 11938
* 5 11694
* 6354 11694
+ 11940 11941
= 11942 1
+ 11647 11938
+ 11649 11941
= 11945 11650
= 11941 1
* 568 5
* 568 5754
+ 11948 11949
* 6354 17
* 6354 6347
+ 11951 11952
= 11953 1
+ 11266 11949
+ 11288 11952
= 11956 11310
= 11952 1
* 117 5754
* 1 11959
* 132 6347
* 5 11961
= 11962 59
= 11961 1
* 714 117
* 1737 132
= 11966 3488
refl 11965
law 11968
subst 11967 714 5754 11666 11969
= 1 11966
* 1737 1
* 132 658
= 11972 11973
spec 6385 17 6386
spec 11974 117 11975
subst 11971 11965 11959 11976 11969
subst 11964 11965 11501 11970 11977
subst 11964 11501 11269 11512 11978
refl 11960
law 11980
subst 11963 11959 11269 11979 11981
spec 7133 5754 7135
subst 11958 11960 11270 11982 11983
refl 11955
law 11985
subst 11957 11949 11270 11984 11986
+ 1 11952
= 11953 11988
= 11951 1
* 1 153
* 5 151
= 11992 59
refl 11991
law 11994
subst 11993 153 6359 6375 11995
spec 7133 5 7135
subst 11990 11991 11266 11996 11997
refl 11950
law 11999
subst 11989 11948 11266 11998 12000
subst 11954 11955 11913 11987 12001
* 6354 25
+ 11951 7131
= 12003 12004
* 6356 8
* 6356 5
* 6356 1
+ 12007 12008
= 12006 12009
all 12010
spec 74 568 2451
spec 12011 5 12012
spec 12005 5754 12013
subst 11947 11950 11913 12002 12014
refl 11944
law 12016
subst 11946 11938 11913 12015 12017
+ 1 11941
= 11942 12019
refl 11939
law 12021
subst 12020 11657 11647 11662 12022
subst 11943 11944 11914 12018 12023
* 11764 1
+ 59 7131
= 12025 12026
spec 79 568 10738
spec 12027 11327 12028
subst 11912 11939 11914 12024 12029
subst 11912 11914 11769 11937 12030
refl 11909
law 12032
subst 11911 11903 11769 12031 12033
+ 1 11906
= 11907 12035
= 11905 1
* 51 5754
+ 363 12038
* 51 6347
+ 7933 12040
= 12041 1
+ 5 12038
+ 17 12040
= 12044 25
spec 56 5754 2451
refl 12043
law 12047
subst 12045 12038 5754 12046 12048
+ 1 12040
= 12041 12050
spec 56 5 2451
refl 12039
law 12053
subst 12051 363 5 12052 12054
subst 12042 12043 11327 12049 12055
* 51 25
+ 7933 55
= 12057 12058
* 51 8
+ 363 55
= 12060 12061
all 12062
spec 74 51 2451
spec 12063 5 12064
spec 12059 5754 12065
subst 12037 12039 11327 12056 12066
refl 11904
law 12068
subst 12036 11902 11327 12067 12069
subst 11908 11909 11770 12034 12070
* 11765 1
+ 55 12025
= 12072 12073
spec 10827 11761 10828
spec 12074 11327 12075
subst 11767 11904 11770 12071 12076
subst 11767 11770 11692 11901 12077
* 11762 804
* 11765 1738
= 12080 12072
refl 12079
law 12082
subst 12081 804 11327 11670 12083
* 1 1738
= 11263 12085
= 935 1
+ 11761 51
+ 11764 51
= 12089 1
+ 51 568
+ 1 12091
+ 5 435
+ 51 8
= 12093 12094
spec 34 1 2451
spec 33 51 12096
spec 12095 568 12097
+ 568 51
+ 1 12099
+ 6354 51
+ 5 12101
= 12102 8
+ 6354 1
+ 1 6354
= 12104 12105
spec 15 568 2451
spec 12106 51 12107
refl 12100
law 12109
subst 12103 12099 12091 12108 12110
+ 11764 1
+ 5 12104
= 12112 12113
spec 22 568 10608
spec 12114 51 12115
subst 12090 12100 12092 12111 12116
subst 12090 12092 11762 12098 12117
s 11761
= 1 12089
+ 11761 0
s 12121
+ 11764 0
s 12123
= 12124 198
add0 11761
law 12126
refl 12122
law 12128
subst 12125 12121 11761 12127 12129
addS 11761 0
law 12131
subst 12090 12122 12119 12130 12132
refl 12088
law 12134
subst 12120 12088 12119 12133 12135
= 935 198
= 251 1
* 7194 1
* 7249 5
= 12140 1
+ 55 658
+ 363 1747
= 12143 1
+ 1 658
+ 5 1747
= 12146 8
refl 12145
law 12148
subst 12147 658 568 7138 12149
+ 1 1747
= 12143 12151
refl 12142
law 12153
subst 12152 55 1 11198 12154
subst 12144 12145 11761 12150 12155
* 7249 1
+ 55 1418
= 12157 12158
spec 10827 117 10828
spec 12159 1 12160
subst 12141 12142 11761 12156 12161
= 251 64
refl 271
law 12164
subst 12163 266 7194 11640 12165
subst 12138 12139 11761 12162 12166
refl 803
law 12168
subst 12137 271 11761 12167 12169
subst 12087 12119 12088 12136 12170
subst 12087 12088 11762 12118 12171
refl 805
law 12173
subst 12086 803 11762 12172 12174
subst 11760 12079 11763 12084 12175
subst 11760 11763 11692 12078 12176
refl 806
law 12178
subst 11759 805 11692 12177 12179
subst 11265 11693 11276 11758 12180
subst 11265 11276 810 11688 12181
gen 12182
gen 12183
gen 12184
gen 12185
mp 815 11262 12186
intro 12187
imp 784 10033
all 12189
imp 12190 89
all 12191
imp 12192 89
imp 209 12193
all 12194
spec 12194 1 2451
spec 97 1 2451
mp 97 12196 12197
intro 12198
imp 283 10033
all 12200
imp 12201 89
all 12202
imp 12203 89
imp 239 12204
imp 12194 12205
all 12206
= 7 0
imp 12208 89
all 12209
imp 12210 89
imp 12211 793
all 12212
imp 12213 89
all 12214
imp 12215 89
imp 102 12216
ind 12194
s 3953
* 12219 1
* 299 0
s 12221
= 12220 12222
imp 12223 89
all 12224
imp 12225 89
imp 12211 12226
all 12227
spec 12214 0 2451
spec 186 1 2451
imp 102 191
imp 381 12231
= 406 17
imp 12233 89
all 12234
imp 12235 89
imp 113 4103
imp 12236 12237
all 12238
spec 130 198 2451
spec 12239 0 12240
spec 12232 1 12241
mp 12211 12242 2451
mp 102 12243 3578
mp 185 12230 12244
intro 12245
dne 12246
intro 12247
gen 12248
mp 12228 12229 12249
intro 12250
intro 12251
mp 12217 12218 12252
spec 9973 5 9974
mp 107 12254 9976
mp 239 12255 2451
mp 209 2451 12256
= 7 243
imp 12258 89
all 12259
imp 12260 89
* 9455 17
s 12262
= 10043 12263
imp 12264 89
all 12265
imp 12266 89
imp 12261 12267
all 12268
imp 12269 89
all 12270
imp 12271 89
* 745 5
= 12273 10237
imp 12274 89
all 12275
imp 12276 89
imp 12277 89
all 12278
= 118 117
imp 12280 89
all 12281
imp 12282 89
* 859 5
= 12284 10249
imp 12285 89
all 12286
imp 12287 89
imp 12288 89
all 12289
imp 12290 89
imp 1768 12291
imp 10183 12292
imp 9453 12293
imp 3077 12294
imp 3944 1904
imp 649 12296
all 12297
* 954 5
s 10275
= 12299 12300
imp 12301 89
all 12302
imp 12303 89
imp 12304 89
all 12305
imp 12306 89
imp 239 12307
imp 9580 12308
imp 12298 12309
imp 9499 12310
all 12311
= 435 469
imp 12313 89
all 12314
imp 12315 89
imp 729 1992
imp 649 12317
all 12318
* 986 5
* 8741 1
s 12321
= 12320 12322
imp 12323 89
all 12324
imp 12325 89
imp 12326 89
all 12327
imp 12328 89
imp 239 12329
imp 740 12330
imp 12319 12331
imp 12316 12332
all 12333
all 12334
spec 761 117 2451
spec 12335 17 12336
spec 12312 17 12337
spec 12295 5 12338
mp 725 12339 2451
mp 736 12340 2451
spec 97 17 2451
mp 12283 12341 12342
mp 1008 12343 2451
= 7 246
imp 12345 89
all 12346
imp 12347 89
* 10380 17
s 12349
= 10408 12350
imp 12351 89
all 12352
imp 12353 89
imp 12348 12354
all 12355
imp 12356 89
all 12357
imp 12358 89
= 7 464
imp 12360 89
all 12361
imp 12362 89
* 9724 1
* 9755 17
s 12365
= 12364 12366
imp 12367 89
all 12368
imp 12369 89
imp 12363 12370
all 12371
imp 12372 89
all 12373
imp 12374 89
* 132 12350
+ 12376 17
* 10380 12377
s 12378
= 10408 12379
imp 12380 89
all 12381
imp 12382 89
imp 12348 12383
all 12384
* 17 10237
+ 12386 1
spec 12373 12387 2451
* 986 1
= 12389 5
imp 12390 89
all 12391
imp 12392 89
s 10484
* 10097 12394
* 117 12394
+ 12396 5
* 9455 12397
s 12398
= 1 12379
* 10380 1
s 12401
* 132 12402
+ 12403 1
* 10380 12404
s 12405
* 10382 12402
= 12406 12407
* 9755 1
s 12409
* 5 12410
+ 12411 1
* 9755 12412
s 12413
* 9755 5
s 12415
* 12416 12410
= 12414 12417
all 12418
spec 772 9455 2451
spec 12419 117 12420
spec 12408 5 12421
refl 12399
law 12423
subst 12400 12399 12395 12422 12424
imp 1820 89
* 10382 12350
= 10408 12427
imp 12428 89
all 12429
imp 12430 89
* 9755 245
s 12432
= 12389 12433
imp 12434 89
all 12435
imp 12436 89
* 12433 5
= 12389 12438
imp 12439 89
all 12440
imp 12441 89
imp 12437 12442
= 10332 17
imp 12444 89
all 12445
imp 12446 89
= 10332 69
imp 12448 89
all 12449
imp 12450 89
imp 12447 12451
all 12452
* 198 382
s 12454
spec 669 12455 2451
spec 12453 10097 12456
spec 12443 12394 12457
= 12364 12433
imp 12459 89
all 12460
imp 12461 89
imp 3081 12462
spec 12463 1 2451
spec 215 1 2451
spec 214 132 12465
spec 672 1 2451
spec 671 132 12467
mp 12348 12468 2451
mp 4867 12466 12469
mp 12426 12470 2451
mp 1746 12464 12471
mp 10412 12458 12472
mp 12431 2451 12473
intro 12474
* 9755 117
s 12476
* 12433 12477
= 12364 12478
imp 12479 89
all 12480
imp 12481 89
subst 3315 1 132 2451 3384
* 464 521
s 12484
* 12485 1
= 12486 5
imp 12487 89
all 12488
imp 12489 89
* 12394 10097
= 1 12427
* 10382 1
* 1 10382
= 12493 12494
spec 66 10097 2451
spec 12495 12394 12496
refl 12395
law 12498
subst 12492 12395 12491 12497 12499
* 8711 1
= 12501 12350
imp 12502 89
all 12503
imp 12504 89
= 12486 12477
imp 12506 89
all 12507
imp 12508 89
* 12477 5
= 12486 12510
imp 12511 89
all 12512
imp 12513 89
imp 12509 12514
* 1286 991
s 12516
* 12517 1
= 12518 17
imp 12519 89
all 12520
imp 12521 89
= 12518 69
imp 12523 89
all 12524
imp 12525 89
imp 12522 12526
all 12527
spec 669 8682 2451
spec 12528 12394 12529
spec 12515 10097 12530
* 8682 17
= 12532 12394
spec 12503 17 2451
mp 12533 12534 2451
intro 12535
mp 12505 12531 12536
subst 12490 12491 12395 12500 12537
subst 12482 132 1 12483 12538
mp 12431 2451 12539
intro 12540
mp 12426 12475 12541
intro 12542
dne 12543
subst 12393 12395 12399 12425 12544
intro 12545
gen 12546
mp 12385 12388 12547
intro 12548
mp 12375 2451 12549
intro 12550
gen 12551
mp 12276 2451 12552
intro 12553
dne 12554
mp 12359 2451 12555
intro 12556
gen 12557
mp 12279 12344 12558
intro 12559
dne 12560
mp 12272 2451 12561
intro 12562
gen 12563
mp 12192 12257 12564
intro 12565
dne 12566
intro 12567
intro 12568
gen 12569
mp 12207 12253 12570
mp 12195 12199 12571
intro 12572
intro 12573
gen 12574
gen 12575
mp 802 12188 12576
intro 12577
s 153
* 17 12579
+ 12580 5
* 117 12581
s 12582
= 12583 1
* 17 17
* 5 12585
* 1 12586
+ 1369 5578
+ 12587 12588
+ 51 12589
s 714
* 12591 12579
= 1 12592
= 12592 1
+ 51 5578
+ 51 1369
* 12595 12596
+ 51 5754
+ 51 6359
* 12598 12599
= 12600 1
+ 12587 5578
+ 12596 12602
* 5 11269
+ 12604 5754
+ 12599 12605
= 12606 1
+ 1369 12602
+ 51 12608
+ 6359 12605
+ 51 12610
= 12611 435
+ 12604 1
+ 6359 12613
+ 6359 1
+ 12604 12615
= 12614 12616
+ 6340 8
+ 6340 1
+ 5 12619
= 12618 12620
all 12621
spec 34 1369 2451
spec 12622 12587 12623
spec 12617 5578 12624
refl 12609
law 12626
subst 12612 12608 12589 12625 12627
+ 12599 1
+ 51 12615
= 12629 12630
+ 10823 1
= 12632 12094
all 12633
spec 23 51 2451
spec 12634 1369 12635
spec 12631 12602 12636
subst 12607 12609 12590 12628 12637
* 51 12596
* 5578 12596
+ 12639 12640
* 51 12599
* 5754 12599
+ 12642 12643
= 12644 1
+ 12596 12640
+ 12599 12643
= 12647 12629
= 12643 1
+ 5578 12587
+ 5754 1
+ 1 5754
= 12651 12652
spec 15 5578 2451
spec 12653 12587 12654
* 5578 1369
+ 11570 12656
* 5754 51
* 5754 6359
+ 12658 12659
= 12660 1
+ 5578 12656
+ 5754 12659
= 12663 12651
= 12659 1
* 1 12585
* 5 12666
* 5 11268
* 17 12668
= 12669 1
* 64 12585
spec 11579 12585 11580
* 59 12585
* 69 11268
* 1 11268
= 12674 12675
= 70 1369
spec 66 5 2451
spec 12677 1 12678
refl 12673
law 12680
subst 12676 59 64 12679 12681
= 1 12674
spec 6367 1 6368
spec 84 12585 12684
subst 12683 12673 12667 12685 12681
subst 12670 12673 12671 12682 12686
subst 12670 12671 12587 12672 12687
* 17 1369
* 5 12689
* 117 6359
* 17 12691
= 12692 70
= 12691 1
* 1369 17
* 6359 1
* 5 658
= 12696 12697
spec 85 17 7134
spec 12698 17 12699
* 70 17
* 153 117
= 12702 568
refl 12701
law 12704
subst 12703 70 1369 3276 12705
= 1 12702
spec 11509 1 11510
spec 6366 17 12708
subst 12707 12701 12689 12709 12705
subst 12694 12701 12695 12706 12710
subst 12694 12695 12666 12700 12711
refl 12690
law 12713
subst 12693 12689 12666 12712 12714
* 17 658
= 11597 12716
spec 6367 17 6368
spec 12717 1369 12718
subst 12665 12690 12667 12715 12719
subst 12665 12667 12587 12688 12720
refl 12662
law 12722
subst 12664 12656 12587 12721 12723
+ 1 12659
= 12660 12725
spec 53 5578 2451
refl 12657
law 12728
subst 12726 11570 5578 12727 12729
subst 12661 12662 12650 12724 12730
* 5754 435
+ 12658 11597
= 12732 12733
* 6347 8
+ 6350 11506
= 12735 12736
all 12737
spec 74 5578 2451
spec 12738 51 12739
spec 12734 1369 12740
subst 12649 12657 12650 12731 12741
subst 12649 12650 12602 12655 12742
refl 12646
law 12744
subst 12648 12640 12602 12743 12745
+ 1 12643
= 12644 12747
= 12642 1
* 51 51
* 51 1369
+ 12750 12751
* 51 6359
+ 12750 12753
= 12754 1
+ 51 12751
+ 51 12753
= 12757 435
spec 56 1369 2451
refl 12756
law 12760
subst 12758 12751 1369 12759 12761
+ 1 12753
= 12754 12763
spec 56 51 2451
refl 12752
law 12766
subst 12764 12750 51 12765 12767
subst 12755 12756 12596 12762 12768
* 51 435
+ 12750 55
= 12770 12771
spec 12063 51 12064
spec 12772 1369 12773
subst 12749 12752 12596 12769 12774
refl 12641
law 12776
subst 12748 12639 12596 12775 12777
subst 12645 12646 12603 12746 12778
* 12598 1
+ 55 11597
= 12780 12781
spec 10827 5578 10828
spec 12782 12596 12783
subst 12601 12641 12603 12779 12784
subst 12601 12603 12590 12638 12785
* 12595 763
* 12598 12579
= 12788 12780
= 12579 1
+ 1369 51
+ 1 6359
= 12615 12792
spec 15 1369 2451
spec 12793 51 12794
s 1369
+ 6359 51
= 1 12797
= 12797 1
s 3280
+ 6359 0
s 12801
= 12802 198
refl 12800
law 12804
subst 12803 3280 1369 3282 12805
addS 1369 0
law 12807
subst 12799 12800 12796 12806 12808
refl 12791
law 12810
subst 12798 12791 12796 12809 12811
= 12579 198
refl 763
law 12814
subst 12813 70 1369 3276 12815
subst 12790 12796 12791 12812 12816
subst 12790 12791 12596 12795 12817
refl 12787
law 12819
subst 12789 763 12596 12818 12820
* 1 12579
= 12592 12822
= 12591 1
+ 5578 51
spec 12653 51 12654
s 5578
+ 5754 51
= 1 12828
= 12828 1
+ 5578 0
s 12831
+ 5754 0
s 12833
= 12834 198
add0 5578
law 12836
refl 12832
law 12838
subst 12835 12831 5578 12837 12839
addS 5578 0
law 12841
subst 12830 12832 12827 12840 12842
refl 12825
law 12844
subst 12829 12825 12827 12843 12845
= 12591 198
spec 3274 5 3275
refl 768
law 12849
subst 12847 69 5578 12848 12850
subst 12824 12827 12825 12846 12851
subst 12824 12825 12595 12826 12852
refl 769
law 12854
subst 12823 768 12595 12853 12855
subst 12594 12787 12597 12821 12856
subst 12594 12597 12590 12786 12857
subst 12593 769 12590 12858 12855
+ 12589 51
+ 6359 5754
+ 12604 12861
+ 12862 51
= 12863 1
+ 51 12588
+ 12587 12865
+ 12604 435
+ 51 12613
= 12867 12868
* 17 11290
+ 12870 8
+ 12870 1
+ 5 12872
= 12871 12873
all 12874
spec 34 12587 2451
spec 12875 51 12876
spec 12869 12588 12877
+ 12588 51
+ 12587 12879
+ 12861 51
+ 12604 12881
= 12882 12613
= 12881 1
+ 1369 12595
+ 6359 435
= 12886 12630
spec 12622 51 12623
spec 12887 5578 12888
+ 1369 12825
+ 6359 12828
= 12891 12615
refl 12890
law 12893
subst 12892 12825 12595 12826 12894
+ 12861 1
+ 6359 12651
= 12896 12897
+ 6340 5
+ 12899 1
= 12900 12618
all 12901
spec 23 1369 2451
spec 12902 5578 12903
spec 12898 51 12904
subst 12884 12890 12885 12895 12905
subst 12884 12885 12865 12889 12906
refl 12880
law 12908
subst 12883 12879 12865 12907 12909
+ 12862 1
+ 12604 12896
= 12911 12912
+ 12870 5
+ 12914 1
= 12915 12871
all 12916
spec 23 12587 2451
spec 12917 12588 12918
spec 12913 51 12919
subst 12864 12880 12866 12910 12920
subst 12864 12866 12590 12878 12921
s 12589
= 1 12863
+ 12589 0
s 12925
+ 12862 0
s 12927
= 12928 198
add0 12589
law 12930
refl 12926
law 12932
subst 12929 12925 12589 12931 12933
addS 12589 0
law 12935
subst 12864 12926 12923 12934 12936
refl 12860
law 12938
subst 12924 12860 12923 12937 12939
= 12583 198
= 12582 1
* 1 5578
+ 12943 5
+ 1 12944
* 17 12945
* 5 5754
+ 12947 17
+ 5 12948
* 117 12949
= 12950 1
* 17 12944
+ 70 12952
* 117 12948
+ 153 12954
= 12955 1
+ 1369 12952
+ 6359 12954
= 12958 12615
= 12954 1
* 17 12943
+ 12961 69
* 117 12947
+ 12963 714
= 12964 1
+ 12587 69
+ 12604 714
= 12967 12613
refl 12966
law 12969
subst 12968 69 5578 12848 12970
+ 1 714
= 12964 12972
= 12963 1
* 17 5578
* 1 12975
* 5 11959
= 12977 59
= 11959 1
* 5578 17
spec 12717 17 12718
* 69 17
= 11965 568
refl 12982
law 12984
subst 12983 69 5578 12848 12985
= 1 11965
* 117 70
= 1225 12988
spec 11509 5 11510
spec 12989 17 12990
subst 12987 12982 12975 12991 12985
subst 12979 12982 12980 12986 12992
subst 12979 12980 12586 12981 12993
refl 12976
law 12995
subst 12978 12975 12586 12994 12996
* 1369 5578
spec 12698 5578 12699
* 70 5578
* 153 5754
= 13001 11267
refl 13000
law 13003
subst 13002 70 1369 3276 13004
= 1 13001
spec 6366 5578 12708
subst 13006 13000 12961 13007 13004
subst 12974 13000 12998 13005 13008
subst 12974 12998 12976 12999 13009
subst 12974 12976 12587 12997 13010
refl 12962
law 13012
subst 12973 12961 12587 13011 13013
subst 12965 12966 12602 12971 13014
+ 12947 1
* 117 13016
+ 12963 658
= 13017 13018
spec 11479 12943 11480
spec 13019 5 13020
subst 12960 12962 12602 13015 13021
refl 12957
law 13023
subst 12959 12952 12602 13022 13024
+ 1 12954
= 12955 13026
refl 12953
law 13028
subst 13027 70 1369 3276 13029
subst 12956 12957 12608 13025 13030
spec 11479 1 11480
spec 10675 12944 13032
subst 12951 12953 12608 13031 13033
subst 12951 12608 12589 12625 13034
= 12582 658
= 12581 1
+ 12944 1
+ 12948 5
= 13039 1
+ 12943 13
+ 12947 8
+ 5 13016
= 13042 13043
* 17 6347
+ 13045 8
+ 13045 1
+ 5 13047
= 13046 13048
all 13049
spec 34 12943 2451
spec 13050 1 13051
spec 13044 5 13052
+ 12943 8
+ 12947 18
= 13055 13016
refl 13054
law 13057
subst 13056 8 13 10865 13058
+ 12948 1
+ 12947 25
= 13060 13061
+ 13045 5
+ 13063 1
= 13064 13046
all 13065
spec 23 12943 2451
spec 13066 5 13067
spec 13062 1 13068
subst 13040 13054 13041 13059 13069
subst 13040 13041 12945 13053 13070
= 12581 13
= 12580 1
* 5 12596
* 17 12599
= 13075 1
+ 5 12943
spec 10007 12943 10008
* 5 1369
+ 10659 13079
* 17 6359
+ 10662 13081
= 13082 1
+ 5 13079
+ 17 13081
= 13085 25
= 13081 1
* 64 17
spec 11579 17 11580
* 59 17
* 69 117
= 13091 568
refl 13090
law 13093
subst 13092 59 64 12679 13094
= 1 13091
spec 84 17 12684
subst 13096 13090 13079 13097 13094
subst 13087 13090 13088 13095 13098
subst 13087 13088 12943 13089 13099
refl 13084
law 13101
subst 13086 13079 12943 13100 13102
+ 1 13081
= 13082 13104
refl 13080
law 13106
subst 13105 10659 5 6958 13107
subst 13083 13084 13077 13103 13108
spec 10691 1369 10692
subst 13076 13080 13077 13109 13110
subst 13076 13077 12944 13078 13111
= 12580 70
refl 764
law 13114
subst 13113 763 12596 12818 13115
subst 13073 13074 12944 13112 13116
refl 765
law 13118
subst 13072 764 12944 13117 13119
subst 13037 13038 12945 13071 13120
refl 766
law 13122
subst 13036 765 12945 13121 13123
subst 12942 12946 12589 13035 13124
refl 767
law 13126
subst 12941 766 12589 13125 13127
subst 12584 12923 12860 12940 13128
subst 12584 12860 12590 12922 13129
subst 12584 12590 769 12859 13130
gen 13131
gen 13132
gen 13133
mp 773 12578 13134
intro 13135
* 8032 5
* 8682 1
s 13138
= 13137 13139
imp 13140 89
all 13141
imp 13142 89
imp 13143 89
all 13144
imp 13145 89
= 58 245
imp 13147 89
all 13148
spec 9452 198 2451
spec 439 1 2451
mp 439 13150 13151
= 118 132
imp 13153 89
all 13154
imp 13155 89
imp 905 191
imp 9299 13157
spec 12239 17 12240
spec 13158 117 13159
+ 198 5
= 13161 17
spec 782 5 2451
+ 6 17
= 13164 1
+ 51 13
+ 173 5
= 1 13167
= 13167 1
+ 7192 5
= 13170 1
+ 51 18
= 13172 435
refl 12094
law 13174
subst 13173 8 13 10865 13175
+ 7192 1
+ 51 25
= 13177 13178
spec 12634 5 12635
spec 13179 1 13180
subst 13171 12094 13166 13176 13181
= 13167 13
= 173 1
+ 5 51
spec 10007 51 10008
= 1 7219
= 7219 1
+ 5 0
s 13189
= 7227 198
add0 5
law 13192
refl 13190
law 13194
subst 13191 13189 5 13193 13195
addS 5 0
law 13197
subst 13188 13190 6 13196 13198
refl 13185
law 13200
subst 13187 13185 6 13199 13201
subst 13184 13185 10823 13186 13202
refl 7
law 13204
subst 13183 6 10823 13203 13205
subst 13169 12632 13166 13182 13206
subst 13168 7 13166 13207 13205
+ 435 5
spec 12634 1 12635
spec 12633 5 13210
= 13164 42
= 6 1
+ 1 51
spec 15 1 2451
spec 14 51 13215
= 1 13185
= 13185 1
s 3283
= 13190 198
add0 1
law 13221
refl 13219
law 13223
subst 13220 3283 1 13222 13224
addS 1 0
law 13226
subst 13218 13219 198 13225 13227
refl 13214
law 13229
subst 13217 13214 198 13228 13230
subst 13213 13214 435 13216 13231
refl 13161
law 13233
subst 13212 198 435 13232 13234
subst 13165 13209 13166 13211 13235
subst 13165 13166 7 13208 13236
subst 13165 7 17 2451 13237
mp 13162 13163 13238
intro 13239
mp 784 13160 13240
mp 13156 13241 2451
mp 1768 13152 13242
* 9602 5
s 12501
= 13244 13245
imp 13246 89
all 13247
imp 13248 89
imp 13249 89
all 13250
imp 13251 89
* 8032 1
* 8031 8031
* 8031 13254
s 13255
= 13253 13256
imp 13257 89
all 13258
= 435 8031
imp 13260 89
all 13261
imp 13262 89
spec 712 741 2451
= 435 251
imp 13265 89
all 13266
imp 13267 89
imp 649 13268
imp 3889 13269
spec 656 173 2451
spec 13270 245 13271
mp 3885 13272 10214
mp 9499 13273 2451
mp 13263 13264 13274
* 246 521
s 13276
* 13277 5
s 12486
= 13278 13279
imp 13280 89
all 13281
imp 13282 89
imp 13283 89
all 13284
imp 13285 89
* 243 17
* 243 9601
* 13287 13288
+ 13289 5
* 9602 13290
= 13291 13245
imp 13292 89
all 13293
imp 13294 89
* 266 8031
* 2603 13296
+ 13297 1
spec 13284 13298 2451
* 8032 13298
* 8682 13297
s 13301
= 13300 13302
spec 13293 13297 2451
= 13291 1
* 8032 13297
+ 13306 13253
* 9602 13289
+ 13308 13244
= 13309 1
+ 13306 13256
* 9601 9601
* 9601 13312
s 13313
+ 13308 13314
= 13315 1
* 858 13297
s 13317
+ 13306 13318
* 8595 13289
s 13320
+ 13308 13321
= 13322 1
+ 8032 858
* 13324 13297
s 13325
+ 9602 8595
* 13327 13289
s 13328
* 1 13289
s 13330
= 13329 13331
= 1 8711
= 8711 1
+ 266 173
* 13335 382
s 13336
+ 243 266
* 13338 469
s 13339
= 13340 1
+ 8031 858
s 13342
= 1 13327
+ 9602 1
+ 9601 1
s 13346
= 13345 13347
spec 11 8031 2451
spec 13348 858 13349
refl 13324
law 13351
subst 13344 13324 13343 13350 13352
= 13340 198
* 13338 1
+ 254 271
= 13355 13356
+ 246 5
* 13358 1
* 246 1
+ 13360 59
= 13359 13361
all 13362
spec 80 266 2451
spec 13363 173 13364
spec 13357 382 13365
refl 13337
law 13367
subst 13354 13336 13342 13366 13368
subst 13341 13343 13324 13353 13369
s 7027
= 8711 13371
+ 266 17
s 13373
= 1 13338
addS 266 17
law 13376
refl 13335
law 13378
subst 13375 13335 13374 13377 13379
= 246 198
+ 243 117
= 1 13382
refl 13373
law 13384
subst 13383 13373 132 2451 13385
refl 243
law 13387
subst 13381 132 13373 13386 13388
subst 10834 13374 13335 13380 13389
refl 8682
law 13391
subst 13372 243 13335 13390 13392
subst 13334 13337 13324 13370 13393
subst 13333 8682 13324 13394 13392
refl 13326
law 13396
subst 13332 13324 8682 13395 13397
+ 13306 13317
s 13399
+ 13308 13320
s 13401
= 13402 198
= 1 13328
* 13327 1
* 9602 1
* 8595 1
+ 13406 13407
= 13405 13408
+ 13277 5
* 13410 1
* 13277 1
+ 13412 59
= 13411 13413
all 13414
spec 80 8032 2451
spec 13415 858 13416
spec 13409 13297 13417
refl 13325
law 13419
subst 13404 13325 13399 13418 13420
refl 13400
law 13422
subst 13403 13399 13325 13421 13423
addS 13306 13317
law 13425
subst 13323 13400 13326 13424 13426
subst 13323 13326 13302 13398 13427
+ 13308 198
= 13315 13429
= 1 13320
= 13320 1
* 173 2603
* 382 13296
* 13433 13434
* 469 13288
* 1 13436
= 13437 13313
* 266 13287
= 1 13439
= 13439 1
* 266 3965
* 266 17
* 243 13443
= 13444 254
refl 13442
law 13446
subst 13445 3965 382 2451 13447
+ 12947 6359
+ 5578 13449
+ 5 13450
= 1 13444
= 13444 1
+ 5 5578
* 7194 13454
* 7249 11271
= 13456 1
+ 13454 13449
+ 11271 1
+ 17 12651
= 13459 13460
spec 10566 5578 10567
spec 13461 13449 13462
* 51 13454
* 117 13454
+ 13464 13465
* 51 11271
* 132 11271
+ 13467 13468
= 13469 1
+ 13454 13465
+ 11271 13468
= 13472 13459
= 13468 1
+ 6359 12947
+ 1 6340
= 12619 13476
spec 15 6359 2451
spec 13477 12947 13478
* 117 5578
+ 153 13480
* 132 5754
+ 151 13482
= 13483 1
+ 6359 13480
+ 6340 13482
= 13486 12619
= 13482 1
* 5 714
* 17 1737
= 13490 70
refl 13489
law 13492
subst 13491 714 5754 11666 13493
* 6359 17
spec 6363 17 6369
* 153 17
* 151 117
= 13498 568
refl 13497
law 13500
subst 13499 153 6359 6375 13501
= 1 13498
spec 6381 17 6387
subst 13503 13497 13480 13504 13501
subst 13488 13497 13495 13502 13505
subst 13488 13495 13489 13496 13506
subst 13488 13489 12947 13494 13507
refl 13485
law 13509
subst 13487 13480 12947 13508 13510
+ 1 13482
= 13483 13512
refl 13481
law 13514
subst 13513 153 6359 6375 13515
subst 13484 13485 13475 13511 13516
* 132 25
+ 151 1418
= 13518 13519
* 245 8
+ 3096 1273
= 13521 13522
all 13523
spec 74 117 2451
spec 13524 5 13525
spec 13520 5578 13526
subst 13474 13481 13475 13517 13527
subst 13474 13475 13449 13479 13528
refl 13471
law 13530
subst 13473 13465 13449 13529 13531
+ 1 13468
= 13469 13533
= 13467 1
* 51 5578
+ 363 13536
+ 7933 12038
= 13538 1
+ 5 13536
+ 17 12038
= 13541 25
spec 56 5578 2451
refl 13540
law 13544
subst 13542 13536 5578 13543 13545
+ 1 12038
= 13538 13547
refl 13537
law 13549
subst 13548 363 5 12052 13550
subst 13539 13540 13454 13546 13551
spec 12059 5578 12065
subst 13535 13537 13454 13552 13553
refl 13466
law 13555
subst 13534 13464 13454 13554 13556
subst 13470 13471 13458 13532 13557
spec 12159 13454 12160
subst 13457 13466 13458 13558 13559
subst 13457 13458 13451 13463 13560
* 7194 3965
* 7249 13443
= 13563 12157
= 13443 1
* 7192 5
* 7194 17
= 13567 1
+ 363 69
+ 7933 714
= 13570 1
+ 5 69
+ 17 714
= 13573 25
refl 13572
law 13575
subst 13574 69 5578 12848 13576
= 13570 12972
refl 13569
law 13579
subst 13578 363 5 12052 13580
subst 13571 13572 13454 13577 13581
= 12139 12142
spec 10827 17 10828
spec 13583 5 13584
subst 13568 13569 13454 13582 13585
= 13443 1369
refl 3965
law 13588
subst 13587 173 7192 7239 13589
subst 13565 13566 13454 13586 13590
refl 13562
law 13592
subst 13564 3965 13454 13591 13593
* 1 13443
= 13444 13595
subst 13596 266 7194 11640 13447
subst 13453 13562 13455 13594 13597
subst 13453 13455 13451 13561 13598
subst 13452 13442 13451 13599 13447
+ 5 6359
* 7192 13601
+ 17 6340
* 7194 13603
= 13604 1
+ 5578 12947
+ 13601 13606
+ 5754 13045
+ 13603 13608
= 13609 1
+ 6359 13606
+ 5 13611
+ 6340 13608
+ 17 13613
= 13614 25
= 13613 1
+ 5578 13475
+ 6340 13045
+ 5754 13618
= 13619 12651
refl 13617
law 13621
subst 13620 13475 13449 13479 13622
+ 6340 12651
+ 5754 12619
= 13624 13625
+ 1041 8
+ 1041 1
+ 5 13628
= 13627 13629
all 13630
spec 34 6359 2451
spec 13631 5578 13632
spec 13626 12947 13633
subst 13616 13617 13450 13623 13634
refl 13612
law 13636
subst 13615 13611 13450 13635 13637
+ 13603 1
+ 17 12619
= 13639 13640
spec 10566 6359 10567
spec 13641 13606 13642
subst 13610 13612 13451 13638 13643
* 51 13601
* 17 13601
+ 13645 13646
* 51 13603
* 117 13603
+ 13648 13649
= 13650 1
+ 13601 13646
+ 13603 13649
= 13653 13639
= 13649 1
+ 69 13081
* 117 6340
+ 714 13657
= 13658 1
+ 5578 13081
+ 5754 13657
= 13661 12651
= 13657 1
* 5578 117
spec 12717 117 12718
* 714 132
= 13666 3488
refl 13091
law 13668
subst 13667 69 5578 12848 13669
= 1 13666
spec 12989 117 12990
subst 13671 13091 13081 13672 13669
subst 13663 13091 13664 13670 13673
subst 13663 13664 12947 13665 13674
refl 13660
law 13676
subst 13662 13081 12947 13675 13677
+ 1 13657
= 13658 13679
refl 13656
law 13681
subst 13680 69 5578 12848 13682
subst 13659 13660 13606 13678 13683
* 117 25
+ 714 658
= 13685 13686
spec 11479 5 11480
spec 13687 6359 13688
subst 13655 13656 13606 13684 13689
refl 13652
law 13691
subst 13654 13646 13606 13690 13692
+ 1 13649
= 13650 13694
= 13648 1
+ 363 12753
* 51 6340
+ 7933 13698
= 13699 1
+ 5 12753
+ 17 13698
= 13702 25
spec 56 6359 2451
refl 13701
law 13705
subst 13703 12753 6359 13704 13706
+ 1 13698
= 13699 13708
refl 13697
law 13710
subst 13709 363 5 12052 13711
subst 13700 13701 13601 13707 13712
spec 12059 6359 12065
subst 13696 13697 13601 13713 13714
refl 13647
law 13716
subst 13695 13645 13601 13715 13717
subst 13651 13652 13607 13693 13718
spec 13583 13601 13584
subst 13605 13647 13607 13719 13720
subst 13605 13607 13451 13644 13721
* 7192 2603
* 7194 13287
= 13724 12139
= 13287 1
* 7194 5
* 7249 17
= 13728 1
+ 363 153
+ 7933 151
= 13731 1
+ 5 153
+ 17 151
= 13734 25
refl 13733
law 13736
subst 13735 153 6359 6375 13737
+ 1 151
= 13731 13739
refl 13730
law 13741
subst 13740 363 5 12052 13742
subst 13732 13733 13601 13738 13743
spec 12159 5 12160
subst 13729 13730 13601 13744 13745
= 13287 1369
refl 2603
law 13748
subst 13747 266 7194 11640 13749
subst 13726 13727 13601 13746 13750
refl 13723
law 13752
subst 13725 2603 13601 13751 13753
* 1 13287
= 13439 13755
refl 13433
law 13757
subst 13756 173 7192 7239 13758
subst 13441 13723 13602 13754 13759
subst 13441 13602 13451 13722 13760
subst 13441 13451 13442 13600 13761
subst 13441 13442 8031 13448 13762
subst 13440 13433 8031 13763 13758
* 9601 1
= 13765 13313
= 1 13436
= 13436 1
* 382 266
* 13769 8031
* 469 243
* 13771 9601
* 1 9601
= 13772 13773
= 1963 7027
spec 66 382 2451
spec 13775 266 13776
refl 13770
law 13778
subst 13774 13769 8031 13777 13779
= 1 13772
* 13771 1
* 469 254
= 13782 13783
* 3760 1
* 521 59
= 13785 13786
all 13787
spec 86 382 2451
spec 13788 266 13789
spec 13784 8031 13790
subst 13781 13770 13434 13791 13779
subst 13768 13770 13254 13780 13792
refl 13434
law 13794
subst 13767 13434 13254 13793 13795
refl 13255
law 13797
subst 13766 13254 13434 13796 13798
subst 13438 8031 13433 13764 13799
* 13287 1
* 8595 13801
* 13439 1963
= 13802 13803
* 8641 59
* 251 2072
= 13805 13806
all 13807
* 246 17
* 13809 59
* 541 70
= 13810 13811
all 13812
all 13813
spec 720 173 2451
spec 13814 382 13815
spec 13808 2603 13816
spec 13804 13296 13817
subst 13432 13435 13255 13800 13818
refl 13317
law 13820
subst 13431 13317 13255 13819 13821
refl 13311
law 13823
subst 13430 13255 13317 13822 13824
subst 13316 13319 13302 13428 13825
+ 13308 1
= 13309 13827
refl 13307
law 13829
subst 13828 13253 13256 2451 13830
subst 13310 13311 13302 13826 13831
+ 13289 1
* 9602 13833
+ 13308 13406
= 13834 13835
* 13277 8
+ 13278 13412
= 13837 13838
all 13839
spec 74 8032 2451
spec 13840 13297 13841
spec 13836 1 13842
subst 13305 13307 13302 13832 13843
mp 13303 13304 13844
intro 13845
mp 13295 13299 13846
intro 13847
mp 13286 2451 13848
intro 13849
gen 13850
mp 13259 13275 13851
intro 13852
dne 13853
mp 13252 2451 13854
intro 13855
gen 13856
mp 13149 13243 13857
intro 13858
dne 13859
mp 13146 2451 13860
intro 13861
gen 13862
mp 238 2451 13863
intro 13864
dne 13865
intro 13866
intro 13867
intro 13868
intro 13869
gen 13870
gen 13871
gen 13872
gen 13873
mp 762 13136 13874
intro 13875
* 1737 69
= 13877 1
* 117 83
* 117 69
* 132 13880
= 13881 1
* 117 11578
* 151 153
= 1 13884
spec 6381 70 6387
refl 716
law 13887
subst 13885 716 13883 13886 13888
= 13881 1418
= 13880 1
* 17 153
= 1 13892
= 13892 1
= 13892 70
refl 11578
law 13896
subst 13895 70 1369 3276 13897
subst 13894 13079 12943 13100 13898
subst 13893 11578 12943 13899 13897
* 17 64
= 13480 1
* 1 69
= 13489 59
refl 13903
law 13905
subst 13904 69 5578 12848 13906
* 1369 5
spec 12698 5 12699
* 70 5
= 13497 1369
refl 13910
law 13912
subst 13911 70 1369 3276 13913
= 1 13497
spec 6366 5 12708
subst 13915 13910 13901 13916 13913
subst 13902 13910 13908 13914 13917
subst 13902 13908 13903 13909 13918
subst 13902 13903 12943 13907 13919
= 13880 658
refl 83
law 13922
subst 13921 59 64 12679 13923
subst 13891 13901 12943 13920 13924
subst 13891 12943 11578 13900 13925
refl 13879
law 13927
subst 13890 83 11578 13926 13928
subst 13882 13883 716 13889 13929
spec 11974 59 11975
subst 13878 13879 716 13930 13931
gen 13932
gen 13933
gen 13934
gen 13935
mp 721 13876 13936
intro 13937
spec 703 1 2451
mp 649 13939 2451
* 17 12585
s 13941
= 3968 13942
imp 13943 89
all 13944
imp 13945 89
s 59
* 6 13947
= 13948 707
spec 13944 13947 2451
s 64
* 198 13951
* 1 1
* 1 13953
s 13954
= 13952 13955
subst 3025 5 198 2451 3296
* 6 5
s 13958
* 8272 13959
= 13960 1
+ 13953 13954
+ 13953 13962
+ 13953 13963
+ 1 13964
+ 1 13965
+ 1 13966
+ 51 13967
+ 51 13968
* 198 198
* 198 13970
s 13971
* 6 6
* 6 13973
s 13974
= 1 13975
= 13975 1
+ 13968 51
+ 705 706
+ 705 13979
+ 705 13980
+ 5 13981
+ 5 13982
+ 5 13983
+ 51 13984
+ 13985 51
= 13986 1
+ 13967 51
+ 51 13988
+ 13984 51
+ 51 13990
= 13991 435
= 13990 1
+ 51 13966
+ 1 13994
spec 12095 13966 12097
+ 13966 51
+ 1 13997
+ 13983 51
+ 5 13999
= 14000 8
= 13999 1
+ 51 13965
+ 1 14003
spec 12095 13965 12097
+ 13965 51
+ 1 14006
+ 13982 51
+ 5 14008
= 14009 8
= 14008 1
+ 51 13964
+ 1 14012
spec 12095 13964 12097
+ 13964 51
+ 1 14015
+ 13981 51
+ 5 14017
= 14018 8
= 14017 1
+ 51 13963
+ 13953 14021
+ 705 435
+ 705 1
+ 51 14024
= 14023 14025
+ 12585 8
+ 12585 1
+ 5 14028
= 14027 14029
all 14030
spec 34 13953 2451
spec 14031 51 14032
spec 14026 13963 14033
+ 13963 51
+ 13953 14035
+ 13980 51
+ 705 14037
= 14038 14024
= 14037 1
+ 51 13962
+ 13953 14041
spec 14026 13962 14033
+ 13962 51
+ 13953 14044
+ 13979 51
+ 705 14046
= 14047 14024
= 14046 1
+ 51 13954
+ 13953 14050
spec 14026 13954 14033
+ 13954 51
+ 13953 14053
+ 706 51
+ 705 14055
= 14056 14024
+ 706 1
+ 1 706
= 14058 14059
spec 15 13954 2451
spec 14060 51 14061
refl 14054
law 14063
subst 14057 14053 14050 14062 14064
+ 13979 1
+ 705 14058
= 14066 14067
+ 12585 5
+ 14069 1
= 14070 14027
all 14071
spec 23 13953 2451
spec 14072 13954 14073
spec 14068 51 14074
subst 14049 14054 14051 14065 14075
subst 14049 14051 14041 14052 14076
refl 14045
law 14078
subst 14048 14044 14041 14077 14079
+ 13980 1
+ 705 14066
= 14081 14082
spec 14072 13962 14073
spec 14083 51 14084
subst 14040 14045 14042 14080 14085
subst 14040 14042 14021 14043 14086
refl 14036
law 14088
subst 14039 14035 14021 14087 14089
+ 13981 1
+ 705 14081
= 14091 14092
spec 14072 13963 14073
spec 14093 51 14094
subst 14020 14036 14022 14090 14095
subst 14020 14022 14012 14034 14096
refl 14016
law 14098
subst 14019 14015 14012 14097 14099
+ 13982 1
+ 5 14091
= 14101 14102
spec 22 13964 10608
spec 14103 51 14104
subst 14011 14016 14013 14100 14105
subst 14011 14013 14003 14014 14106
refl 14007
law 14108
subst 14010 14006 14003 14107 14109
+ 13983 1
+ 5 14101
= 14111 14112
spec 22 13965 10608
spec 14113 51 14114
subst 14002 14007 14004 14110 14115
subst 14002 14004 13994 14005 14116
refl 13998
law 14118
subst 14001 13997 13994 14117 14119
+ 13984 1
+ 5 14111
= 14121 14122
spec 22 13966 10608
spec 14123 51 14124
subst 13993 13998 13995 14120 14125
subst 13993 13995 13968 13996 14126
refl 13989
law 14128
subst 13992 13988 13968 14127 14129
+ 13985 1
+ 51 14121
= 14131 14132
spec 12634 13967 12635
spec 14133 51 14134
subst 13987 13989 13969 14130 14135
s 13968
= 1 13986
+ 13968 0
s 14139
+ 13985 0
s 14141
= 14142 198
add0 13968
law 14144
refl 14140
law 14146
subst 14143 14139 13968 14145 14147
addS 13968 0
law 14149
subst 13987 14140 14137 14148 14150
refl 13978
law 14152
subst 14138 13978 14137 14151 14153
= 13975 198
= 13974 1
+ 1 13953
+ 1 14157
+ 51 14158
* 435 14159
+ 5 705
+ 5 14161
+ 51 14162
* 10823 14163
= 14164 1
+ 1 13963
+ 14159 14166
+ 5 13980
+ 14163 14168
= 14169 1
+ 14158 14166
+ 51 14171
+ 14162 14168
+ 51 14173
= 14174 435
= 14173 1
+ 14157 14166
+ 1 14177
+ 14161 14168
+ 5 14179
= 14180 8
= 14179 1
+ 13953 14166
+ 1 14183
+ 705 14168
+ 5 14185
= 14186 8
+ 705 8
+ 5 14024
= 14188 14189
spec 14031 1 14032
spec 14190 13963 14191
refl 14184
law 14193
subst 14187 14183 13965 14192 14194
+ 14161 1
= 14196 14189
spec 22 13953 10608
spec 14197 14166 14198
subst 14182 14184 13966 14195 14199
refl 14178
law 14201
subst 14181 14177 13966 14200 14202
+ 14162 1
+ 5 14196
= 14204 14205
spec 22 14157 10608
spec 14206 14166 14207
subst 14176 14178 13967 14203 14208
refl 14172
law 14210
subst 14175 14171 13967 14209 14211
+ 14163 1
+ 51 14204
= 14213 14214
spec 12634 14158 12635
spec 14215 14166 14216
subst 14170 14172 13968 14212 14217
* 51 14159
* 1 14159
+ 14219 14220
* 51 14163
* 5 14163
+ 14222 14223
= 14224 1
+ 14159 14220
+ 14163 14223
= 14227 14213
= 14223 1
* 1 14158
+ 52 14230
* 5 14162
+ 10659 14232
= 14233 1
+ 1 14230
+ 5 14232
= 14236 8
= 14232 1
* 1 14157
+ 13953 14239
* 5 14161
+ 705 14241
= 14242 14024
* 5 8
+ 705 59
= 14244 14245
spec 73 1 10712
spec 14246 13953 14247
refl 14240
law 14249
subst 14243 14239 13962 14248 14250
spec 14246 14157 14247
subst 14238 14240 13963 14251 14252
refl 14235
law 14254
subst 14237 14230 13963 14253 14255
+ 1 14232
= 14233 14257
refl 14231
law 14259
subst 14258 52 1 10720 14260
subst 14234 14235 14166 14256 14261
spec 10727 14158 10728
subst 14229 14231 14166 14262 14263
refl 14226
law 14265
subst 14228 14220 14166 14264 14266
+ 1 14223
= 14224 14268
= 14222 1
* 51 14158
+ 12750 14271
* 51 14162
+ 12750 14273
= 14274 1
+ 51 14271
+ 51 14273
= 14277 435
= 14273 1
* 51 14157
+ 55 14280
* 51 14161
+ 363 14282
= 14283 1
+ 1 14280
+ 5 14282
= 14286 8
= 14282 1
* 51 13953
+ 55 14289
* 51 705
+ 363 14291
= 14292 1
+ 1 14289
+ 5 14291
= 14295 8
spec 56 13953 2451
refl 14294
law 14298
subst 14296 14289 13953 14297 14299
+ 1 14291
= 14292 14301
refl 14290
law 14303
subst 14302 55 1 11198 14304
subst 14293 14294 14157 14300 14305
spec 12063 1 12064
spec 12062 13953 14307
subst 14288 14290 14157 14306 14308
refl 14285
law 14310
subst 14287 14280 14157 14309 14311
+ 1 14282
= 14283 14313
refl 14281
law 14315
subst 14314 55 1 11198 14316
subst 14284 14285 14158 14312 14317
spec 12062 14157 14307
subst 14279 14281 14158 14318 14319
refl 14276
law 14321
subst 14278 14271 14158 14320 14322
+ 1 14273
= 14274 14324
refl 14272
law 14326
subst 14325 12750 51 12765 14327
subst 14275 14276 14159 14323 14328
spec 12772 14158 12773
subst 14270 14272 14159 14329 14330
refl 14221
law 14332
subst 14269 14219 14159 14331 14333
subst 14225 14226 14167 14267 14334
spec 10827 1 10828
spec 10826 14159 14336
subst 14165 14221 14167 14335 14337
subst 14165 14167 13968 14218 14338
* 435 13970
* 10823 13973
= 14341 10824
= 13973 1
* 435 435
* 10823 10823
= 14345 1
+ 435 14157
spec 12633 14157 13210
* 1 435
+ 12770 14349
* 51 10823
* 5 10823
+ 14351 14352
= 14353 1
+ 435 14349
+ 10823 14352
= 14356 12632
= 14352 1
+ 52 13953
+ 10659 705
+ 1 705
= 14360 14361
refl 14359
law 14363
subst 14362 52 1 10720 14364
spec 10727 1 10728
subst 14358 14359 14157 14365 14366
refl 14355
law 14368
subst 14357 14349 14157 14367 14369
+ 1 14352
= 14353 14371
= 14351 1
+ 12750 363
= 14374 1
+ 51 55
+ 51 363
= 14377 435
refl 14376
law 14379
subst 14378 55 1 11198 14380
+ 1 363
= 14374 14382
refl 12771
law 14384
subst 14383 12750 51 12765 14385
subst 14375 14376 435 14381 14386
spec 12772 1 12773
subst 14373 12771 435 14387 14388
refl 14350
law 14390
subst 14372 12770 435 14389 14391
subst 14354 14355 14347 14370 14392
spec 10826 435 14336
subst 14346 14350 14347 14393 14394
subst 14346 14347 14159 14348 14395
* 435 198
* 10823 6
= 14398 10824
refl 14397
law 14400
subst 14399 198 435 13232 14401
* 1 6
= 13973 14403
refl 13970
law 14405
subst 14404 198 435 13232 14406
subst 14343 14397 14344 14402 14407
subst 14343 14344 14159 14396 14408
refl 14340
law 14410
subst 14342 13970 14159 14409 14411
* 1 13973
= 13974 14413
refl 13971
law 14415
subst 14414 198 435 13232 14416
subst 14156 14340 14160 14412 14417
subst 14156 14160 13968 14339 14418
refl 13972
law 14420
subst 14155 13971 13968 14419 14421
subst 13977 14137 13978 14154 14422
subst 13977 13978 13969 14136 14423
subst 13976 13972 13969 14424 14421
+ 51 435
+ 51 14157
* 14426 14427
+ 51 10823
+ 51 14161
* 14429 14430
= 14431 1
+ 1 14166
+ 51 14433
+ 14427 14434
+ 5 14168
+ 51 14436
+ 14430 14437
= 14438 1
+ 14157 14434
+ 51 14440
+ 14161 14437
+ 51 14442
= 14443 435
= 14442 1
+ 13953 14434
+ 1 14446
+ 705 14437
+ 5 14448
= 14449 8
= 14448 1
+ 13953 14433
+ 51 14452
+ 705 14436
+ 51 14454
= 14455 435
= 14454 1
spec 14190 14166 14191
subst 14457 14184 13966 14195 14458
refl 14453
law 14460
subst 14456 14452 13966 14459 14461
spec 14026 14433 14033
subst 14451 14453 13994 14462 14463
refl 14447
law 14465
subst 14450 14446 13994 14464 14466
spec 14197 14434 14198
subst 14445 14447 13995 14467 14468
subst 14445 13995 13968 13996 14469
refl 14441
law 14471
subst 14444 14440 13968 14470 14472
+ 14430 1
+ 51 14196
= 14474 14475
spec 12634 14157 12635
spec 14476 14434 14477
subst 14439 14441 13969 14473 14478
* 51 14427
* 435 14427
+ 14480 14481
* 51 14430
* 10823 14430
+ 14483 14484
= 14485 1
+ 14427 14481
+ 14430 14484
= 14488 14474
= 14484 1
+ 1 13962
+ 14427 14491
+ 5 13979
+ 14430 14493
= 14494 1
+ 14157 14491
+ 51 14496
+ 14161 14493
+ 51 14498
= 14499 435
= 14498 1
+ 13953 14491
+ 1 14502
+ 705 14493
+ 5 14504
= 14505 8
spec 14190 13962 14191
refl 14503
law 14508
subst 14506 14502 14166 14507 14509
spec 14197 14491 14198
subst 14501 14503 14433 14510 14511
refl 14497
law 14513
subst 14500 14496 14433 14512 14514
spec 14476 14491 14477
subst 14495 14497 14434 14515 14516
* 1 14427
+ 14480 14518
* 5 14430
+ 14483 14520
= 14521 1
+ 14427 14518
+ 14430 14520
= 14524 14474
= 14520 1
+ 52 14239
+ 10659 14241
= 14528 1
+ 1 14239
+ 5 14241
= 14531 8
refl 14530
law 14533
subst 14532 14239 13962 14248 14534
+ 1 14241
= 14528 14536
refl 14527
law 14538
subst 14537 52 1 10720 14539
subst 14529 14530 14491 14535 14540
spec 10727 14157 10728
subst 14526 14527 14491 14541 14542
refl 14523
law 14544
subst 14525 14518 14491 14543 14545
+ 1 14520
= 14521 14547
= 14483 1
+ 12750 14280
+ 12750 14282
= 14551 1
+ 51 14280
+ 51 14282
= 14554 435
refl 14553
law 14556
subst 14555 14280 14157 14309 14557
= 14551 14313
refl 14550
law 14560
subst 14559 12750 51 12765 14561
subst 14552 14553 14427 14558 14562
spec 12772 14157 12773
subst 14549 14550 14427 14563 14564
refl 14519
law 14566
subst 14548 14480 14427 14565 14567
subst 14522 14523 14492 14546 14568
spec 10826 14427 14336
subst 14490 14519 14492 14569 14570
subst 14490 14492 14434 14517 14571
refl 14487
law 14573
subst 14489 14481 14434 14572 14574
+ 1 14484
= 14485 14576
refl 14482
law 14578
subst 14577 14480 14427 14565 14579
subst 14486 14487 14435 14575 14580
* 14429 1
+ 55 10824
= 14582 14583
spec 10827 435 10828
spec 14584 14427 14585
subst 14432 14482 14435 14581 14586
subst 14432 14435 13969 14479 14587
* 198 1
s 14589
* 14426 14590
* 14429 13959
= 14592 14582
= 13959 1
+ 14157 51
+ 14161 51
= 14596 1
+ 51 13953
+ 1 14598
spec 12095 13953 12097
+ 13953 51
+ 1 14601
+ 705 51
+ 5 14603
= 14604 8
= 14024 14361
spec 15 13953 2451
spec 14606 51 14607
refl 14602
law 14609
subst 14605 14601 14598 14608 14610
spec 14197 51 14198
subst 14597 14602 14599 14611 14612
subst 14597 14599 14427 14600 14613
s 14157
= 1 14596
+ 14157 0
s 14617
+ 14161 0
s 14619
= 14620 198
add0 14157
law 14622
refl 14618
law 14624
subst 14621 14617 14157 14623 14625
addS 14157 0
law 14627
subst 14597 14618 14615 14626 14628
refl 14595
law 14630
subst 14616 14595 14615 14629 14631
= 13959 198
= 13958 1
* 435 1
* 10823 5
= 14636 1
+ 55 13953
+ 363 705
= 14639 14361
refl 14638
law 14641
subst 14640 55 1 11198 14642
spec 10826 1 14336
subst 14637 14638 14157 14643 14644
= 13958 64
refl 14589
law 14647
subst 14646 198 435 13232 14648
subst 14634 14635 14157 14645 14649
refl 14590
law 14651
subst 14633 14589 14157 14650 14652
subst 14594 14615 14595 14632 14653
subst 14594 14595 14427 14614 14654
refl 14591
law 14656
subst 14593 14590 14427 14655 14657
* 1 13959
= 13960 14659
s 198
= 8272 1
+ 435 51
+ 10823 51
= 14664 1
+ 51 13214
+ 51 13185
= 14667 435
refl 14666
law 14669
subst 14668 13214 435 13216 14670
spec 12633 51 13210
subst 14665 14666 14426 14671 14672
s 435
= 1 14664
+ 435 0
s 14676
+ 10823 0
s 14678
= 14679 198
add0 435
law 14681
refl 14677
law 14683
subst 14680 14676 435 14682 14684
addS 435 0
law 14686
subst 14665 14677 14674 14685 14687
refl 14663
law 14689
subst 14675 14663 14674 14688 14690
= 8272 198
refl 14661
law 14693
subst 14692 198 435 13232 14694
subst 14662 14674 14663 14691 14695
subst 14662 14663 14426 14673 14696
* 14661 14590
refl 14698
law 14699
subst 14660 14661 14426 14697 14700
subst 13961 14591 14428 14658 14701
subst 13961 14428 13969 14588 14702
subst 13961 13969 13972 14425 14703
subst 13956 198 5 13957 14704
mp 13949 13950 14705
intro 14706
mp 13946 2451 14707
intro 14708
gen 14709
mp 201 13940 14710
intro 14711
dne 14712
intro 14713
gen 14714
mp 713 13938 14715
intro 14716
spec 203 1 2451
spec 3564 1 3565
mp 649 14719 2451
subst 3315 1 0 2451 3384
mp 3562 14720 14721
intro 14722
mp 197 14718 14723
intro 14724
gen 14725
mp 704 14717 14726
intro 14727
= 8 266
imp 14729 89
all 14730
imp 14731 89
imp 14732 688
imp 649 14733
all 14734
imp 14735 692
imp 14736 89
imp 14737 89
imp 649 14738
imp 14739 89
imp 14740 89
all 14741
imp 14742 89
imp 700 14743
all 14744
imp 221 89
all 14746
imp 14747 89
imp 14748 688
imp 649 14749
all 14750
imp 14751 205
imp 14752 89
imp 14753 89
imp 649 14754
imp 14755 89
imp 14756 89
all 14757
imp 14758 89
ind 700
= 59 173
imp 14761 89
all 14762
imp 14763 89
imp 14748 14764
imp 649 14765
all 14766
imp 107 89
imp 14767 14768
imp 14769 89
imp 14770 89
imp 439 14771
imp 14772 89
spec 14757 198 2451
mp 439 2451 13151
= 435 0
imp 14776 89
all 14777
imp 14778 89
spec 186 0 2451
spec 3406 1 3407
spec 3405 0 14781
mp 649 14782 2451
mp 14748 14783 2451
mp 14779 14780 14784
intro 14785
dne 14786
intro 14787
intro 14788
gen 14789
mp 14767 2451 14790
mp 107 14791 9976
intro 14792
mp 14770 14775 14793
intro 14794
mp 14773 14774 14795
intro 14796
mp 14759 14760 14797
= 8 243
imp 14799 89
all 14800
imp 14801 89
imp 14802 688
imp 649 14803
all 14804
imp 905 89
imp 14805 14806
imp 14807 89
imp 14808 89
imp 649 14809
imp 14810 89
imp 14811 89
all 14812
imp 14813 89
* 5 173
= 435 14815
imp 14816 89
all 14817
imp 14818 89
* 17 266
= 59 14820
imp 14821 89
all 14822
imp 14823 89
imp 14732 14824
imp 649 14825
all 14826
= 118 14815
imp 14828 89
all 14829
imp 14830 89
imp 14831 89
imp 14827 14832
imp 14833 89
imp 14834 89
imp 14819 14835
imp 14836 89
spec 14812 14403 2451
spec 655 6 3532
mp 649 14839 2451
spec 439 5 2451
mp 3570 14840 14841
mp 14819 2451 14842
= 1 173
imp 14844 89
= 70 117
imp 14846 89
all 14847
imp 14848 89
= 70 153
imp 14850 89
all 14851
imp 14852 89
imp 14849 14853
spec 669 1 2451
spec 668 5 14855
spec 14854 173 14856
imp 729 777
imp 649 14858
spec 14859 1 2451
mp 649 14860 2451
spec 671 17 12467
spec 214 173 12465
mp 14732 14863 2451
mp 14845 14864 2451
mp 283 14862 14865
mp 684 14861 14866
mp 688 14857 14867
mp 14824 2451 14868
intro 14869
= 64 14815
spec 14822 5 2451
= 1369 14820
subst 3315 1 173 2451 3384
* 1 266
= 271 14875
spec 66 173 2451
spec 14876 5 14877
subst 14873 173 1 14874 14878
mp 14871 14872 14879
intro 14880
mp 14824 2451 14881
intro 14882
mp 14845 14870 14883
intro 14884
dne 14885
intro 14886
intro 14887
gen 14888
mp 14827 2451 14889
= 8 14815
imp 14891 89
all 14892
imp 14893 89
spec 9121 1 9122
spec 10136 14403 14895
mp 126 14896 2451
spec 679 1 2451
spec 678 6 14898
mp 3570 14899 14841
mp 14894 14897 14900
mp 14831 14890 14901
intro 14902
mp 14834 14843 14903
intro 14904
mp 14837 14838 14905
intro 14906
intro 14907
mp 126 2451 2451
intro 14909
intro 14910
mp 693 2451 14911
intro 14912
dne 14913
mp 126 14908 14914
intro 14915
mp 691 2451 2451
intro 14917
intro 14918
mp 693 2451 14919
intro 14920
dne 14921
mp 691 14916 14922
intro 14923
mp 694 2451 2451
intro 14925
intro 14926
mp 696 2451 14927
intro 14928
dne 14929
mp 694 14924 14930
intro 14931
mp 696 2451 9277
intro 14933
dne 14934
mp 649 14932 14935
intro 14936
mp 697 14937 2451
mp 14814 2451 14938
intro 14939
gen 14940
mp 699 2451 14941
intro 14942
dne 14943
intro 14944
gen 14945
mp 14745 14798 14946
gen 14947
mp 702 14728 14948
intro 14949
+ 10662 1
= 14951 69
imp 14952 89
all 14953
imp 14954 89
= 25 10662
imp 14956 89
all 14957
imp 14958 89
= 118 11466
imp 14960 89
all 14961
imp 14962 89
+ 11466 1
= 14964 5
imp 14965 89
all 14966
imp 14967 89
imp 14968 126
imp 14963 14969
spec 10137 10659 10138
spec 14970 59 14971
= 5 10659
imp 1753 126
spec 115 5 2451
spec 14974 10659 14975
= 1 10662
refl 10659
law 14978
subst 14977 10659 5 6958 14979
mp 14973 14976 14980
mp 14959 14972 14981
= 14964 153
imp 14983 89
all 14984
imp 14985 89
imp 649 14986
imp 12283 14987
= 152 1747
imp 14989 89
all 14990
imp 14991 89
imp 113 14992
imp 10183 14993
all 14994
= 3083 153
imp 14996 89
all 14997
imp 14998 89
imp 113 14999
imp 3936 15000
all 15001
all 15002
spec 162 5 2451
spec 15003 5 15004
spec 14995 51 15005
spec 14988 1 15006
mp 9312 15007 9314
mp 649 15008 2451
mp 14955 14982 15009
intro 15010
gen 15011
gen 15012
mp 680 14950 15013
intro 15014
+ 7219 1
= 15016 13185
imp 15017 89
all 15018
imp 15019 89
= 7274 18
imp 15021 89
all 15022
imp 15023 89
imp 15024 1319
all 15025
spec 171 5 2451
spec 15026 1 15027
spec 169 51 15028
= 174 13185
imp 15030 89
all 15031
imp 15032 89
= 15016 173
imp 15034 89
all 15035
imp 15036 89
+ 7224 1
= 15038 266
imp 15039 89
all 15040
imp 15041 89
= 15038 5
imp 15043 89
all 15044
imp 15045 89
imp 4103 15046
imp 15042 15047
+ 7261 1
= 15049 17
imp 15050 89
all 15051
imp 15052 89
= 15049 5
imp 15054 89
all 15055
imp 15056 89
imp 113 15057
imp 15053 15058
all 15059
spec 130 13185 2451
spec 15060 6 15061
spec 15048 13214 15062
= 13185 6
imp 13188 15046
spec 115 13185 2451
spec 15065 6 15066
refl 6
law 15068
subst 14844 6 10823 13203 15069
subst 13188 10823 6 15070 13186
mp 15064 15067 15071
mp 15037 15063 15072
= 7 13185
imp 15074 89
all 15075
imp 15076 89
imp 191 4103
imp 3952 15078
spec 9371 198 9372
spec 15079 13214 15080
mp 178 15081 2451
= 198 13214
imp 13213 191
spec 115 198 2451
spec 15084 13214 15085
subst 13217 13214 435 13216 13230
subst 13213 435 13214 15087 13232
mp 15083 15086 15088
mp 15077 15082 15089
mp 15033 15073 15090
mp 15020 15029 15091
intro 15092
gen 15093
gen 15094
mp 673 15015 15095
intro 15096
= 1418 714
imp 15098 89
all 15099
imp 15100 89
* 117 64
= 15102 69
spec 15099 64 2451
* 132 5578
= 15105 1
* 658 5
* 1747 17
= 15108 1369
refl 15107
law 15110
subst 15109 658 17 2451 15111
= 1 15108
spec 7145 5 7146
subst 15113 15107 15102 15114 15111
subst 15106 15107 69 15112 15115
mp 15103 15104 15116
intro 15117
mp 15101 2451 15118
intro 15119
gen 15120
mp 661 2451 15121
intro 15122
dne 15123
intro 15124
gen 15125
gen 15126
gen 15127
mp 670 15097 15128
intro 15129
+ 12750 1
= 15131 69
imp 15132 89
all 15133
imp 15134 89
= 435 12750
imp 15136 89
all 15137
imp 15138 89
= 15131 5
imp 15140 89
all 15141
imp 15142 89
imp 15143 649
imp 15139 15144
spec 3406 12750 3407
spec 15145 59 15146
= 51 12750
= 51 1
imp 15149 649
spec 115 51 2451
spec 15150 12750 15151
= 1 12750
refl 12750
law 15154
subst 15153 12750 51 12765 15155
mp 15148 15152 15156
mp 15139 15147 15157
= 15131 153
imp 15159 89
all 15160
imp 15161 89
imp 649 15162
imp 839 15163
= 10194 1747
imp 15165 89
all 15166
imp 15167 89
imp 113 15168
imp 725 15169
all 15170
spec 10209 5 10210
spec 15171 51 15172
spec 15164 1 15173
mp 645 15174 2451
mp 649 15175 2451
mp 15135 15158 15176
intro 15177
intro 15178
gen 15179
gen 15180
mp 657 15130 15181
intro 15182
= 51 370
imp 15184 89
all 15185
imp 15186 89
imp 15187 89
imp 368 15188
imp 15189 89
= 51 305
imp 15191 89
all 15192
imp 15193 89
imp 15194 89
imp 303 15195
imp 15196 89
s 6354
+ 15198 1
= 15199 388
imp 15200 89
all 15201
imp 15202 89
+ 393 6354
= 51 15204
imp 15205 89
all 15206
imp 15207 89
imp 15208 89
imp 15203 15209
imp 15210 89
imp 15197 15211
imp 381 15212
all 15213
all 15214
imp 15190 89
imp 15215 15216
imp 15217 89
imp 15218 89
imp 15190 15219
imp 15220 89
imp 15221 89
all 15222
imp 15223 89
spec 638 51 2451
s 12750
= 362 15226
imp 15227 89
all 15228
imp 15229 89
* 1 15226
+ 15231 51
= 51 15232
imp 15233 89
all 15234
imp 15235 89
imp 15236 89
imp 15230 15237
imp 15238 89
* 173 51
s 15240
= 7 15241
imp 15242 89
all 15243
imp 15244 89
* 1 15241
+ 15246 5
= 51 15247
imp 15248 89
all 15249
imp 15250 89
imp 15251 89
imp 15245 15252
imp 15253 89
s 6359
+ 15255 1
* 386 51
s 15257
= 15256 15258
imp 15259 89
all 15260
imp 15261 89
* 1 15258
+ 15263 6359
= 51 15264
imp 15265 89
all 15266
imp 15267 89
imp 15268 89
imp 15262 15269
imp 15270 89
imp 15254 15271
imp 381 15272
all 15273
all 15274
imp 15239 89
imp 15275 15276
imp 15277 89
imp 15278 89
imp 15239 15279
imp 15280 89
spec 15222 51 2451
+ 361 0
= 15283 15226
spec 15228 0 2451
= 15283 1
+ 51 51
= 1 15226
= 15226 1
= 1 15287
= 15287 1
+ 51 0
s 15292
= 15293 198
add0 51
law 15295
refl 15293
law 15297
subst 15294 15292 51 15296 15298
addS 51 0
law 15300
subst 15291 15293 361 15299 15301
refl 15287
law 15303
subst 15290 15287 361 15302 15304
= 15226 198
refl 15226
law 15307
subst 15306 12750 51 12765 15308
subst 15289 361 15287 15305 15309
subst 15288 15226 15287 15310 15308
+ 15287 0
add0 15287
law 15313
= 15283 3283
refl 15283
law 15316
subst 15315 361 15287 15305 15317
subst 15286 15312 15287 15314 15318
subst 15286 15287 15226 15311 15319
mp 15284 15285 15320
intro 15321
mp 15230 2451 15322
* 0 15226
+ 15324 51
= 51 15325
spec 15234 0 2451
= 1 15325
= 15325 1
+ 0 51
spec 3 51 2451
= 15325 13214
= 15324 1
* 0 15287
spec 49 15287 2451
= 15324 48
refl 15324
law 15337
subst 15336 15226 15287 15310 15338
subst 15333 15334 0 15335 15339
refl 15325
law 15341
subst 15332 15324 0 15340 15342
subst 15329 15330 51 15331 15343
subst 15328 15325 51 15344 15342
mp 15326 15327 15345
intro 15346
mp 15236 15323 15347
intro 15348
mp 15239 2451 15349
mp 15275 2451 9384
mp 15239 15351 15349
intro 15352
mp 15278 15350 15353
intro 15354
mp 15281 15282 15355
intro 15356
mp 15224 15225 15357
intro 15358
gen 15359
mp 641 15183 15360
intro 15361
= 244 3462
imp 15363 89
all 15364
imp 15365 89
+ 3467 132
= 17 15367
imp 15368 89
all 15369
imp 15370 89
imp 15371 89
imp 15366 15372
imp 15373 89
imp 15374 89
imp 3459 15375
imp 15376 89
imp 15377 89
imp 377 15378
imp 15379 89
imp 15380 89
all 15381
imp 15382 89
imp 15383 89
all 15384
imp 15385 89
imp 3487 109
imp 15386 15387
all 15388
all 15389
imp 607 15390
all 15391
= 244 364
imp 15393 89
all 15394
imp 15395 89
+ 369 132
= 17 15397
imp 15398 89
all 15399
imp 15400 89
imp 15401 89
imp 15396 15402
imp 15403 89
imp 15404 89
imp 3318 15405
imp 15406 89
imp 15407 89
imp 377 15408
imp 15409 89
imp 15410 89
all 15411
imp 15412 89
imp 15413 89
all 15414
imp 15415 89
imp 3329 109
imp 15416 15417
all 15418
all 15419
ind 607
mp 3329 3346 2451
subst 3315 1 51 15422 3384
spec 3344 5 3345
mp 15416 15424 2451
subst 1753 51 1 15423 15425
intro 15426
intro 15427
gen 15428
gen 15429
mp 15420 15421 15430
= 17 3488
imp 15432 89
imp 1674 15433
imp 15434 89
imp 15435 89
all 15436
= 406 5835
imp 15438 89
all 15439
imp 15440 89
+ 5840 117
= 17 15442
imp 15443 89
all 15444
imp 15445 89
imp 15446 89
imp 15441 15447
imp 15448 89
imp 15449 89
imp 7688 15450
imp 15451 89
imp 15452 89
imp 377 15453
imp 15454 89
imp 15455 89
all 15456
imp 15457 89
imp 15458 89
all 15459
imp 15460 89
imp 1313 3513
imp 15462 89
imp 15463 89
all 15464
imp 15465 89
imp 15461 15466
imp 468 1255
all 15468
all 15469
imp 15470 505
imp 15471 89
imp 15472 89
imp 377 15473
imp 15474 89
imp 15475 89
all 15476
imp 15477 89
imp 15478 89
all 15479
imp 15480 89
imp 1576 7006
imp 15482 89
imp 15483 89
all 15484
imp 15485 89
imp 15481 15486
all 15487
spec 578 117 2451
spec 15488 17 15489
spec 15467 5 15490
mp 15386 15491 2451
= 17 3511
imp 15493 89
imp 1313 15494
imp 15495 89
imp 15496 89
all 15497
= 244 5835
imp 15499 89
all 15500
imp 15501 89
+ 5840 132
= 17 15503
imp 15504 89
all 15505
imp 15506 89
imp 15507 89
imp 15502 15508
imp 15509 89
imp 15510 89
imp 7688 15511
imp 15512 89
imp 15513 89
imp 377 15514
imp 15515 89
imp 15516 89
all 15517
imp 15518 89
imp 15519 89
all 15520
imp 15521 89
imp 7752 89
imp 7794 15523
imp 15524 89
imp 15525 89
imp 377 15526
imp 15527 89
imp 15528 89
all 15529
imp 15530 89
imp 15531 89
all 15532
imp 15533 89
imp 2535 7006
imp 15535 89
imp 15536 89
all 15537
imp 15538 89
imp 15534 15539
spec 7036 117 7037
spec 15540 5 15541
mp 15522 15542 2451
= 10511 1
mp 15493 2451 2451
intro 15545
intro 15546
mp 15495 2451 15547
intro 15548
dne 15549
subst 1655 17 3511 15550 3590
= 10511 7004
= 2101 2034
imp 15553 89
all 15554
imp 15555 89
+ 2039 245
= 17 15557
imp 15558 89
all 15559
imp 15560 89
imp 15561 89
imp 15556 15562
imp 15563 89
imp 15564 89
imp 2499 15565
imp 15566 89
imp 15567 89
imp 377 15568
imp 15569 89
imp 15570 89
all 15571
imp 15572 89
imp 15573 89
all 15574
imp 15575 89
imp 2535 1753
imp 15576 15577
spec 2579 5 2451
spec 15578 1 15579
= 117 610
imp 15581 89
imp 2471 15582
mp 2471 2451 2451
intro 15584
intro 15585
mp 15583 2451 15586
intro 15587
dne 15588
mp 2471 15580 15589
mp 1313 2451 2451
intro 15591
intro 15592
mp 15495 2451 15593
intro 15594
dne 15595
mp 1313 15590 15596
refl 610
law 15598
subst 15552 5 1 15597 15599
subst 15544 3511 17 15551 15600
mp 15581 2451 2451
intro 15602
intro 15603
mp 15583 2451 15604
intro 15605
dne 15606
subst 2536 610 17 15601 15607
mp 3664 2451 15608
intro 15609
gen 15610
mp 15498 15543 15611
intro 15612
dne 15613
mp 37 2451 15614
intro 15615
gen 15616
mp 15437 15492 15617
intro 15618
dne 15619
intro 15620
intro 15621
gen 15622
gen 15623
intro 15624
gen 15625
mp 15392 15431 15626
gen 15627
mp 609 15362 15628
intro 15629
imp 15437 89
= 117 3511
imp 15632 89
imp 1313 15633
imp 15634 89
imp 15635 89
all 15636
imp 15637 89
s 13809
= 7 15639
imp 15640 89
all 15641
imp 15642 89
* 1 15639
+ 15644 5
= 117 15645
imp 15646 89
all 15647
imp 15648 89
imp 15649 89
imp 15643 15650
imp 15651 89
imp 15652 89
all 15653
imp 7865 89
all 15655
imp 15656 89
all 15657
spec 462 5 2451
spec 15658 1 15659
spec 460 117 15660
= 132 7004
imp 15662 89
imp 2535 15663
imp 15664 89
imp 15665 89
all 15666
imp 15667 89
spec 15666 1 2451
= 132 370
imp 15670 89
all 15671
imp 15672 89
imp 15673 89
imp 368 15674
imp 15675 89
= 382 305
imp 15677 89
all 15678
imp 15679 89
imp 15680 89
imp 303 15681
imp 15682 89
= 382 1097
imp 15684 89
all 15685
imp 15686 89
imp 15687 89
imp 1096 15688
imp 15689 89
imp 15683 15690
imp 1170 15691
all 15692
all 15693
= 174 1175
imp 15695 89
all 15696
imp 15697 89
+ 1180 17
= 132 15699
imp 15700 89
all 15701
imp 15702 89
imp 15703 89
imp 15698 15704
imp 15705 89
imp 15706 89
imp 15694 15707
imp 15708 89
imp 15709 89
imp 15676 15710
imp 15711 89
imp 15712 89
all 15713
imp 15714 89
spec 1311 17 2451
= 362 7934
imp 15717 89
all 15718
imp 15719 89
+ 7939 51
= 117 15721
imp 15722 89
all 15723
imp 15724 89
imp 15725 89
imp 15720 15726
imp 15727 89
* 386 132
s 15729
= 524 15730
imp 15731 89
all 15732
imp 15733 89
* 1 15730
+ 15735 522
= 245 15736
imp 15737 89
all 15738
imp 15739 89
imp 15740 89
imp 15734 15741
imp 15742 89
imp 1015 15743
imp 520 15744
all 15745
all 15746
imp 15747 15653
imp 15748 89
imp 15749 89
imp 15728 15750
imp 15751 89
spec 15713 5 2451
mp 15728 2451 2451
= 406 2032
imp 15755 89
all 15756
imp 15757 89
* 7978 245
s 15759
= 1092 15760
imp 15761 89
all 15762
imp 15763 89
* 1 15760
+ 15765 1090
= 382 15766
imp 15767 89
all 15768
imp 15769 89
imp 15770 89
imp 15764 15771
imp 15772 89
imp 8680 15773
imp 15758 15774
* 386 382
s 15776
= 1242 15777
imp 15778 89
all 15779
imp 15780 89
* 1 15777
+ 15782 1240
= 469 15783
imp 15784 89
all 15785
imp 15786 89
imp 15787 89
imp 15781 15788
imp 15789 89
imp 872 15790
imp 5872 15791
all 15792
spec 15793 5 2451
spec 15775 1 15794
= 1912 1286
imp 15796 89
all 15797
imp 15798 89
imp 8912 4103
imp 3722 15800
spec 9371 382 9372
spec 15801 464 15802
mp 520 15803 2451
spec 107 382 2451
mp 15799 15804 15805
mp 3456 15795 15806
mp 1015 15807 2451
intro 15808
intro 15809
gen 15810
gen 15811
mp 15747 2451 15812
mp 15652 15813 2451
intro 15814
mp 15749 15754 15815
intro 15816
mp 15752 15753 15817
intro 15818
mp 15715 15716 15819
intro 15820
mp 1313 2451 15821
* 3460 17
s 15823
= 385 15824
imp 15825 89
all 15826
imp 15827 89
* 1 15824
+ 15829 383
= 117 15830
imp 15831 89
all 15832
imp 15833 89
imp 15834 89
imp 15828 15835
imp 15836 89
= 244 15824
imp 15838 89
all 15839
imp 15840 89
+ 15829 132
= 117 15842
imp 15843 89
all 15844
imp 15845 89
imp 15846 89
imp 15841 15847
imp 15848 89
* 5833 117
s 15850
= 2101 15851
imp 15852 89
all 15853
imp 15854 89
* 1 15851
+ 15856 245
= 132 15857
imp 15858 89
all 15859
imp 15860 89
imp 15861 89
imp 15855 15862
imp 15863 89
= 7 15851
imp 15865 89
all 15866
imp 15867 89
+ 15856 5
= 132 15869
imp 15870 89
all 15871
imp 15872 89
imp 15873 89
imp 15868 15874
imp 15875 89
imp 15876 2536
imp 15864 15877
* 5879 132
s 15879
= 174 15880
imp 15881 89
all 15882
imp 15883 89
* 1 15880
+ 15885 17
= 245 15886
imp 15887 89
all 15888
imp 15889 89
imp 15890 89
imp 15884 15891
imp 15892 89
= 7 15880
imp 15894 89
all 15895
imp 15896 89
+ 15885 5
= 245 15898
imp 15899 89
all 15900
imp 15901 89
imp 15902 89
imp 15897 15903
imp 15904 89
imp 15905 109
imp 15893 15906
all 15907
imp 8680 109
imp 8668 15909
all 15910
all 15911
= 469 334
imp 15913 89
all 15914
imp 15915 89
imp 15916 89
imp 332 15917
imp 15918 89
= 469 346
imp 15920 89
all 15921
imp 15922 89
imp 15923 89
imp 345 15924
imp 15925 89
imp 15926 109
imp 15919 15927
all 15928
all 15929
all 15930
spec 359 17 2451
spec 15931 5 15932
spec 15912 243 15933
spec 15908 117 15934
spec 15878 3511 15935
mp 15849 15936 2451
= 2101 246
imp 15938 89
all 15939
imp 15940 89
= 2472 464
imp 15942 89
all 15943
imp 15944 89
* 464 117
s 15946
= 7 15947
imp 15948 89
all 15949
imp 15950 89
* 1 15947
+ 15952 5
= 132 15953
imp 15954 89
all 15955
imp 15956 89
imp 15957 89
imp 15951 15958
imp 15959 89
= 472 15851
imp 15961 89
all 15962
imp 15963 89
+ 15856 470
= 132 15965
imp 15966 89
all 15967
imp 15968 89
imp 15969 89
imp 15964 15970
imp 15971 89
imp 15960 15972
imp 15945 15973
imp 3456 15744
all 15975
spec 15976 132 2451
spec 15974 1 15977
spec 97 243 2451
mp 15941 15978 15979
mp 15652 15980 2451
mp 15837 15937 15981
mp 15632 15822 15982
intro 15983
mp 15635 15669 15984
intro 15985
mp 15668 2451 15986
intro 15987
gen 15988
mp 15654 15661 15989
intro 15990
dne 15991
intro 15992
mp 504 2451 2451
intro 15994
intro 15995
mp 506 2451 15996
intro 15997
dne 15998
mp 504 15993 15999
intro 16000
mp 488 2451 2451
intro 16002
intro 16003
mp 506 2451 16004
intro 16005
dne 16006
mp 488 16001 16007
intro 16008
mp 507 2451 2451
intro 16010
intro 16011
mp 509 2451 16012
intro 16013
dne 16014
mp 507 16009 16015
intro 16016
mp 509 2451 8570
intro 16018
dne 16019
mp 377 16017 16020
intro 16021
mp 510 16022 2451
mp 15638 2451 16023
intro 16024
gen 16025
mp 512 2451 16026
intro 16027
dne 16028
mp 15631 2451 16029
intro 16030
gen 16031
mp 515 2451 16032
intro 16033
dne 16034
intro 16035
gen 16036
gen 16037
gen 16038
mp 579 15630 16039
intro 16040
imp 321 89
all 16042
+ 816 5
= 16044 17
imp 16045 89
all 16046
imp 16047 89
imp 16048 89
imp 345 16049
imp 16050 89
imp 16051 89
all 16052
imp 16053 89
* 198 5
spec 451 16055 2451
spec 16054 17 16056
imp 353 89
all 16058
imp 16059 89
spec 16058 1 2451
= 16044 245
imp 16062 89
all 16063
imp 16064 89
imp 16065 89
imp 345 16066
imp 16067 89
imp 16068 353
* 742 1
+ 16070 5
= 16071 382
imp 16072 89
all 16073
imp 16074 89
imp 16075 89
imp 7719 16076
imp 16077 89
imp 16078 7728
all 16079
= 314 469
imp 16081 89
all 16082
imp 16083 89
imp 16084 89
imp 303 16085
imp 16086 89
= 469 305
imp 16088 89
all 16089
imp 16090 89
imp 16091 89
imp 303 16092
imp 16093 89
imp 16087 16094
all 16095
all 16096
spec 456 117 2451
spec 16097 17 16098
spec 16080 5 16099
spec 16069 1 16100
mp 321 16101 2451
mp 312 16061 16102
intro 16103
mp 16060 2451 16104
intro 16105
gen 16106
mp 16043 16057 16107
intro 16108
dne 16109
gen 16110
gen 16111
gen 16112
mp 463 16041 16113
intro 16114
mp 303 2451 2451
intro 16116
intro 16117
mp 320 2451 16118
intro 16119
dne 16120
mp 303 2451 16121
mp 318 2451 2451
intro 16123
intro 16124
mp 320 2451 16125
intro 16126
dne 16127
spec 336 1 2451
+ 10083 17
= 16130 42
= 816 333
spec 66 299 2451
spec 16132 1 16133
refl 314
law 16135
subst 16131 313 304 16134 16136
= 1 16130
subst 16138 314 132 2451 16136
subst 2736 314 305 16137 16139
mp 306 16129 16140
intro 16141
mp 338 2451 16142
intro 16143
gen 16144
mp 317 16128 16145
intro 16146
dne 16147
mp 309 16122 16148
intro 16149
intro 16150
gen 16151
gen 16152
gen 16153
gen 16154
mp 457 16115 16155
intro 16156
= 284 173
imp 16158 89
all 16159
imp 16160 89
imp 16161 89
imp 283 16162
imp 16163 89
imp 16164 89
all 16165
imp 16166 89
imp 450 16167
all 16168
= 7 173
imp 16170 89
all 16171
imp 16172 89
+ 3968 5
= 16174 0
imp 16175 89
all 16176
imp 16177 89
imp 16178 89
imp 16173 16179
imp 16180 89
imp 16181 89
all 16182
imp 16183 89
ind 450
+ 58 0
= 16186 0
imp 16187 89
all 16188
imp 16189 89
imp 16190 89
imp 439 16191
imp 16192 89
spec 16182 0 2451
* 198 0
+ 16195 0
= 16196 0
spec 16188 0 2451
* 6 0
+ 16199 0
= 16200 1
mul0 198
law 16202
add0 16195
law 16204
subst 16201 16195 0 16203 16205
mp 16197 16198 16206
intro 16207
mp 16190 14775 16208
intro 16209
mp 16193 16194 16210
intro 16211
mp 16184 16185 16212
+ 254 5
= 16214 266
imp 16215 89
all 16216
imp 16217 89
imp 16218 89
imp 12261 16219
imp 16220 89
imp 16221 89
all 16222
imp 16223 89
mp 444 2451 2451
intro 16225
intro 16226
mp 446 2451 16227
intro 16228
dne 16229
+ 13360 5
= 16231 243
imp 16232 89
all 16233
imp 16234 89
imp 16235 89
imp 12348 16236
imp 16237 89
imp 16238 89
all 16239
imp 16240 89
= 6 266
imp 16242 89
= 7973 243
imp 16244 89
all 16245
imp 16246 89
+ 254 173
= 16248 266
imp 16249 89
all 16250
imp 16251 89
imp 16252 89
imp 16247 16253
imp 16254 89
spec 16239 6 2451
imp 13184 89
= 7979 5
imp 16258 89
all 16259
imp 16260 89
imp 16257 16261
imp 4103 16262
spec 215 6 2451
spec 16263 266 16264
mp 9320 16265 2451
mp 16243 16266 2451
mp 16247 2451 16267
+ 271 6
= 16269 173
spec 16250 1 2451
+ 251 173
= 16272 1
s 284
+ 251 17
s 16275
= 16276 198
refl 16274
law 16278
subst 16277 284 17 2451 16279
addS 271 5
law 16281
subst 16273 16274 173 16280 16282
mp 16270 16271 16283
intro 16284
mp 16252 16268 16285
intro 16286
mp 16255 16256 16287
intro 16288
mp 16241 2451 16289
intro 16290
+ 254 0
= 16292 266
imp 16293 89
all 16294
imp 16295 89
imp 16296 89
imp 3889 16297
imp 16298 89
spec 16239 0 2451
spec 439 117 2451
mp 3889 2451 16301
* 266 198
+ 16303 0
= 16304 173
spec 16294 198 2451
* 243 6
+ 16307 0
= 16308 1
+ 271 266
+ 251 243
= 16311 1
+ 64 1
+ 64 173
= 16313 16314
= 1 243
subst 14844 6 266 2451 15069
refl 266
law 16318
subst 16316 266 6 16317 16319
+ 58 6
refl 16321
law 16322
subst 16315 6 266 16320 16323
subst 16312 16269 173 16283 16324
mulS 266 1
law 16326
add0 16303
law 16328
subst 16309 16303 16310 16327 16329
subst 16309 16310 173 16325 16330
mp 16305 16306 16331
intro 16332
mp 16296 16302 16333
intro 16334
mp 16299 16300 16335
intro 16336
mp 16241 2451 16337
intro 16338
mp 16243 16291 16339
intro 16340
dne 16341
mp 16241 2451 16342
intro 16343
gen 16344
mp 443 16230 16345
intro 16346
dne 16347
intro 16348
mp 283 2451 2451
intro 16350
intro 16351
mp 446 2451 16352
intro 16353
dne 16354
mp 283 16349 16355
mp 16224 2451 16356
intro 16357
gen 16358
mp 449 2451 16359
intro 16360
dne 16361
intro 16362
gen 16363
mp 16169 16213 16364
gen 16365
mp 452 16157 16366
intro 16367
gen 3579
mp 440 16368 16369
intro 16370
= 5 51
= 17 51
= 244 7934
imp 16374 89
all 16375
imp 16376 89
+ 7939 132
= 117 16378
imp 16379 89
all 16380
imp 16381 89
imp 16382 89
imp 16377 16383
imp 16384 89
imp 7947 3712
imp 16385 16386
= 174 7896
imp 16388 89
all 16389
imp 16390 89
+ 7901 17
= 132 16392
imp 16393 89
all 16394
imp 16395 89
imp 16396 89
imp 16391 16397
imp 16398 89
= 7 7896
imp 16400 89
all 16401
imp 16402 89
+ 7901 5
= 132 16404
imp 16405 89
all 16406
imp 16407 89
imp 16408 89
imp 16403 16409
imp 16410 89
imp 16411 109
imp 16399 16412
all 16413
= 382 334
imp 16415 89
all 16416
imp 16417 89
imp 16418 89
imp 332 16419
imp 16420 89
= 382 346
imp 16422 89
all 16423
imp 16424 89
imp 16425 89
imp 345 16426
imp 16427 89
imp 16428 109
imp 16421 16429
all 16430
all 16431
all 16432
spec 359 5 2451
spec 16433 1 16434
spec 357 0 16435
spec 16414 17 16436
spec 16387 51 16437
mp 418 16438 2451
mp 377 16439 2451
intro 16440
mp 418 2451 2451
intro 16442
intro 16443
mp 420 2451 16444
intro 16445
dne 16446
mp 418 16441 16447
intro 16448
mp 405 2451 2451
intro 16450
intro 16451
mp 420 2451 16452
intro 16453
dne 16454
mp 405 16449 16455
intro 16456
mp 421 2451 2451
intro 16458
intro 16459
mp 423 2451 16460
intro 16461
dne 16462
mp 421 16457 16463
intro 16464
mp 423 2451 8570
intro 16466
dne 16467
mp 377 16465 16468
intro 16469
mp 424 16470 2451
mp 16373 2451 16471
intro 16472
gen 16473
mp 426 2451 16474
intro 16475
dne 16476
mp 16372 2451 16477
intro 16478
gen 16479
mp 429 2451 16480
intro 16481
dne 16482
intro 16483
gen 16484
gen 16485
mp 434 16371 16486
intro 16487
+ 816 17
= 16489 245
imp 16490 89
all 16491
imp 16492 89
imp 16493 89
imp 332 16494
imp 16495 89
+ 10236 117
= 16497 382
imp 16498 89
all 16499
imp 16500 89
imp 16501 89
imp 10064 16502
imp 16503 89
= 7 9428
imp 16505 89
all 16506
imp 16507 89
+ 10236 5
= 16509 382
imp 16510 89
all 16511
imp 16512 89
imp 16513 89
imp 16508 16514
imp 16515 89
imp 16516 1753
imp 16504 16517
+ 10248 17
= 16519 469
imp 16520 89
all 16521
imp 16522 89
imp 16523 89
imp 9459 16524
imp 16525 89
= 7 9455
imp 16527 89
all 16528
imp 16529 89
+ 10248 5
= 16531 469
imp 16532 89
all 16533
imp 16534 89
imp 16535 89
imp 16530 16536
imp 16537 89
imp 16538 109
imp 16526 16539
all 16540
= 272 521
imp 16542 89
all 16543
imp 16544 89
imp 16545 89
imp 270 16546
imp 16547 89
= 284 521
imp 16549 89
all 16550
imp 16551 89
imp 16552 89
imp 283 16553
imp 16554 89
imp 16555 109
imp 16548 16556
all 16557
all 16558
spec 296 132 2451
spec 16559 298 16560
spec 16541 5 16561
spec 16518 1 16562
+ 9433 5
= 382 16564
imp 16565 89
all 16566
imp 16567 89
imp 16568 89
imp 16508 16569
imp 16570 89
imp 16571 16516
+ 10270 5
= 16573 469
imp 16574 89
all 16575
imp 16576 89
imp 16577 89
imp 863 16578
imp 16579 89
imp 872 16580
all 16581
= 521 305
imp 16583 89
all 16584
imp 16585 89
imp 16586 89
imp 303 16587
imp 16588 89
= 314 521
imp 16590 89
all 16591
imp 16592 89
imp 16593 89
imp 303 16594
imp 16595 89
imp 16589 16596
all 16597
all 16598
spec 325 132 2451
spec 16599 117 16600
spec 16582 17 16601
spec 16572 5 16602
mp 341 16603 2451
mp 16496 16563 16604
spec 16572 1 16602
mp 353 16606 2451
mp 16068 16605 16607
intro 16608
intro 16609
gen 16610
gen 16611
gen 16612
gen 16613
gen 16614
mp 360 16488 16615
intro 16616
mp 311 2451 16118
intro 16618
dne 16619
mp 303 2451 16620
spec 16491 1 2451
= 16130 1
subst 16623 305 132 10006 16137
mp 315 16622 16624
intro 16625
mp 16493 2451 16626
intro 16627
gen 16628
mp 308 9999 16629
intro 16630
dne 16631
mp 318 16621 16632
intro 16633
intro 16634
gen 16635
gen 16636
gen 16637
gen 16638
mp 326 16617 16639
intro 16640
imp 256 89
all 16642
= 252 16275
= 4059 7220
imp 16645 3686
spec 4065 17 4066
spec 16646 251 16647
+ 13809 132
= 16649 1
= 382 1
+ 13360 117
+ 13809 117
= 16652 16653
imp 684 1753
imp 126 16655
spec 219 5 2451
spec 16656 1 16657
= 406 246
imp 16659 89
all 16660
imp 16661 89
= 244 464
imp 16663 89
all 16664
imp 16665 89
+ 541 117
= 16667 382
+ 13360 132
= 16669 382
imp 16670 209
imp 16668 16671
imp 16666 16672
= 2101 1286
imp 16674 89
all 16675
imp 16676 89
+ 1174 132
= 16678 469
* 464 1
+ 16680 245
= 16681 469
imp 16682 209
imp 16679 16683
imp 16677 16684
all 16685
= 2472 2032
imp 16687 89
all 16688
imp 16689 89
+ 1287 245
= 16691 521
* 1286 1
+ 16693 17
= 16694 521
imp 16695 209
imp 16692 16696
imp 16690 16697
all 16698
all 16699
= 244 2184
imp 16701 89
all 16702
imp 16703 89
+ 2033 117
= 16705 991
* 2032 1
+ 16707 17
= 16708 991
imp 16709 209
imp 16706 16710
imp 16704 16711
all 16712
all 16713
all 16714
all 3994
spec 264 245 2451
spec 16716 132 16717
spec 16715 17 16718
spec 16700 117 16719
spec 16686 1 16720
spec 16673 5 16721
mp 16662 16722 2451
mp 256 16723 2451
mp 253 16724 2451
mp 113 16658 16725
= 2101 464
imp 16727 89
all 16728
imp 16729 89
= 16649 382
= 16652 382
imp 16732 684
imp 16731 16733
imp 16730 16734
= 2472 1286
imp 16736 89
all 16737
imp 16738 89
+ 1174 245
= 16740 469
+ 16680 132
= 16742 469
imp 16743 209
imp 16741 16744
imp 16739 16745
all 16746
= 2500 2032
imp 16748 89
all 16749
imp 16750 89
+ 1287 382
= 16752 521
imp 16753 16696
imp 16751 16754
all 16755
all 16756
spec 16715 117 16718
spec 16757 17 16758
spec 16747 5 16759
spec 16735 1 16760
mp 250 16761 2451
mp 253 16762 2451
mp 256 16763 2451
mp 209 16726 16764
subst 3025 5 1 16765 3296
subst 3315 1 5 16766 3384
refl 16275
law 16768
subst 16654 5 1 16767 16769
= 1 16667
refl 255
law 16772
subst 16771 255 245 2451 16773
subst 16651 255 16275 16770 16774
subst 16650 245 16275 16775 2451
mp 16644 16648 16776
mp 3664 2451 16777
intro 16778
gen 16779
mp 16643 2451 16780
intro 16781
dne 16782
mp 37 2451 16783
intro 16784
gen 16785
mp 275 2451 16786
intro 16787
dne 16788
intro 16789
mp 288 2451 2451
intro 16791
intro 16792
mp 290 2451 16793
intro 16794
dne 16795
mp 288 16790 16796
intro 16797
mp 290 2451 16352
intro 16799
dne 16800
mp 283 16798 16801
intro 16802
mp 291 16803 2451
intro 16804
mp 276 2451 2451
intro 16806
intro 16807
mp 278 2451 16808
intro 16809
dne 16810
mp 276 16805 16811
intro 16812
mp 270 2451 2451
intro 16814
intro 16815
mp 278 2451 16816
intro 16817
dne 16818
mp 270 16813 16819
intro 16820
mp 279 16821 2451
intro 16822
intro 16823
gen 16824
gen 16825
gen 16826
gen 16827
mp 297 16641 16828
intro 16829
s 16649
+ 16831 1
= 16832 16649
imp 16833 89
all 16834
imp 16835 89
spec 186 252 2451
+ 16667 1
= 16838 16649
imp 16839 89
all 16840
imp 16841 89
= 16832 16667
imp 16843 89
all 16844
imp 16845 89
+ 15946 245
s 16847
+ 16848 1
* 464 17
+ 16850 132
= 16849 16851
imp 16852 89
all 16853
imp 16854 89
+ 16851 1
= 16856 5
imp 16857 89
all 16858
imp 16859 89
= 16849 5
imp 16861 89
all 16862
imp 16863 89
imp 16860 16864
imp 16855 16865
* 1286 132
+ 16867 382
s 16868
+ 16869 1
= 16870 17
imp 16871 89
all 16872
imp 16873 89
= 16870 5
imp 16875 89
all 16876
imp 16877 89
imp 113 16878
imp 16874 16879
all 16880
s 252
spec 130 16882 2451
spec 16881 255 16883
spec 16866 252 16884
+ 13809 246
+ 16886 1
= 16887 16667
imp 16888 89
all 16889
imp 16890 89
= 16832 16886
imp 16892 89
all 16893
imp 16894 89
+ 15946 464
= 16849 16896
imp 16897 89
all 16898
imp 16899 89
+ 16896 1
= 16901 5
imp 16902 89
all 16903
imp 16904 89
imp 16905 16864
imp 16900 16906
spec 16881 16311 16883
spec 16907 255 16908
+ 13809 243
+ 16910 1
= 16911 16886
imp 16912 89
all 16913
imp 16914 89
= 16832 16910
imp 16916 89
all 16917
imp 16918 89
+ 15946 246
= 16849 16920
imp 16921 89
all 16922
imp 16923 89
+ 16920 1
= 16925 5
imp 16926 89
all 16927
imp 16928 89
imp 16929 16864
imp 16924 16930
+ 251 266
spec 16881 16932 16883
spec 16931 16311 16933
= 16882 16932
= 16831 1
imp 16936 16864
spec 115 16882 2451
spec 16937 16932 16938
= 1 16910
addS 251 117
law 16941
refl 16932
law 16943
subst 16940 16932 16882 16942 16944
mp 16935 16939 16945
mp 16919 16934 16946
+ 13809 1
= 16948 13809
imp 16949 89
all 16950
imp 16951 89
+ 15946 1
= 16953 15946
imp 16954 89
all 16955
imp 16956 89
+ 15946 5
= 16925 16958
imp 16959 89
all 16960
imp 16961 89
imp 4131 16962
imp 16957 16963
+ 16867 1
= 16965 16867
imp 16966 89
all 16967
imp 16968 89
+ 16867 17
+ 16970 1
+ 16867 5
= 16971 16972
imp 16973 89
all 16974
imp 16975 89
imp 113 16976
imp 16969 16977
all 16978
+ 8431 1
= 16980 117
imp 16981 89
all 16982
imp 16983 89
+ 8431 17
+ 16985 1
= 16986 140
imp 16987 89
all 16988
imp 16989 89
imp 113 16990
imp 16984 16991
all 16992
all 16993
spec 149 251 2451
spec 16994 251 16995
spec 16979 266 16996
spec 16964 243 16997
spec 97 251 2451
mp 16952 16998 16999
mp 250 17000 2451
mp 16915 16947 17001
mp 16895 16909 17002
+ 541 1
= 17004 16667
imp 17005 89
all 17006
imp 17007 89
= 16887 541
imp 17009 89
all 17010
imp 17011 89
= 16901 16850
imp 17013 89
all 17014
imp 17015 89
+ 16850 1
= 17017 5
imp 17018 89
all 17019
imp 17020 89
imp 17021 16905
imp 17016 17022
+ 16867 1286
+ 17024 1
= 17025 17
imp 17026 89
all 17027
imp 17028 89
= 17025 5
imp 17030 89
all 17031
imp 17032 89
imp 113 17033
imp 17029 17034
all 17035
spec 130 16311 2451
spec 17036 254 17037
spec 17023 255 17038
* 246 173
+ 17040 1
= 17041 541
imp 17042 89
all 17043
imp 17044 89
= 16887 17040
imp 17046 89
all 17047
imp 17048 89
* 464 266
= 16901 17050
imp 17051 89
all 17052
imp 17053 89
+ 17050 1
= 17055 5
imp 17056 89
all 17057
imp 17058 89
imp 17059 16905
imp 17054 17060
spec 17036 16307 17037
spec 17061 254 17062
= 16311 16307
= 16886 1
imp 17065 16905
spec 115 16311 2451
spec 17066 16307 17067
= 1 17040
mulS 243 5
law 17070
refl 16307
law 17072
subst 17069 16307 16311 17071 17073
mp 17064 17068 17074
mp 17049 17063 17075
= 17055 1174
imp 17077 89
all 17078
imp 17079 89
imp 4103 17080
imp 15945 17081
= 2500 1286
imp 17083 89
all 17084
imp 17085 89
* 1286 17
+ 17087 1
= 17088 1287
imp 17089 89
all 17090
imp 17091 89
imp 113 17092
imp 17086 17093
all 17094
= 8331 117
imp 17096 89
all 17097
imp 17098 89
* 2032 17
+ 17100 1
= 17101 153
imp 17102 89
all 17103
imp 17104 89
imp 113 17105
imp 17099 17106
all 17107
all 17108
spec 162 243 2451
spec 17109 243 17110
spec 17095 6 17111
spec 17082 1 17112
mp 15941 17113 15979
mp 191 17114 2451
mp 17045 17076 17115
mp 17012 17039 17116
= 255 255
spec 17006 17 2451
mp 17118 17119 16773
intro 17120
mp 17008 17117 17121
mp 16891 17003 17122
mp 16846 16885 17123
= 255 252
= 16667 1
imp 17126 16860
spec 115 255 2451
spec 17127 252 17128
= 1 16649
refl 252
law 17131
subst 17130 252 245 2451 17132
subst 17126 245 252 17133 2451
mp 17125 17129 17134
mp 16842 17124 17135
mp 16836 16837 17136
intro 17137
imp 209 89
spec 241 1 2451
spec 240 5 17140
mp 17139 17141 2451
mp 191 17138 17142
intro 17143
dne 17144
intro 17145
intro 17146
intro 17147
gen 17148
gen 17149
gen 17150
gen 17151
gen 17152
gen 17153
mp 265 16830 17154
intro 17155
imp 3315 89
spec 214 5 12465
imp 692 684
spec 211 5 2451
spec 17159 1 17160
mp 205 17161 2451
mp 209 17158 17162
spec 14974 1 14975
subst 3315 1 5 2451 3384
mp 109 17164 17165
mp 113 2451 17166
intro 17167
mp 17157 17163 17168
intro 17169
gen 17170
gen 17171
mp 242 17156 17172
intro 17173
imp 122 89
= 226 225
= 225 6324
= 17 117
imp 17177 17178
imp 13156 17179
= 6324 226
imp 17181 1600
imp 1319 17182
all 17183
spec 231 5 2451
spec 17184 17 17185
spec 17180 1 17186
imp 14806 729
spec 211 17 2451
spec 17188 5 17189
mp 17175 17190 2451
mp 740 17187 17191
* 117 6
= 1 17193
refl 225
law 17195
subst 17194 225 226 2451 17196
mp 17176 17192 17197
subst 3025 5 17 17198 3296
mp 37 2451 17199
intro 17200
= 6324 225
imp 17202 3664
imp 137 17203
* 132 198
= 17205 226
= 132 5
imp 17206 17207
imp 5120 17208
all 17209
spec 231 17 2451
spec 17210 5 17211
spec 17204 1 17212
mp 122 17213 2451
mp 227 17214 2451
mp 37 2451 17215
intro 17216
mp 17175 17201 17217
intro 17218
dne 17219
intro 17220
gen 17221
gen 17222
gen 17223
mp 235 17174 17224
intro 17225
= 14403 0
= 132 133
= 1 10837
refl 6978
law 17230
subst 17229 6978 117 11630 17231
subst 17228 0 1 14721 17232
subst 2536 118 17 2451 17233
intro 17234
= 16313 0
= 11303 0
imp 17237 196
spec 223 64 2451
spec 17238 1 17239
+ 5578 5
= 17241 1
= 1 14815
mulS 1 5
law 17244
refl 14403
law 17246
subst 17243 14403 16313 17245 17247
subst 17242 14403 0 2451 17248
mp 17236 17240 17249
mp 196 17235 17250
intro 17251
+ 17193 14403
+ 17193 0
= 17253 17254
+ 1 14815
= 17256 3283
= 14815 0
imp 17257 17258
+ 1 14820
= 17260 13
= 14820 5
imp 17261 17262
all 17263
spec 46 14403 2451
spec 17264 0 17265
spec 17259 17193 17266
* 132 173
+ 17268 14815
= 17269 1
* 118 6
* 7273 173
= 17272 1
* 17 6
* 117 173
= 17275 1
+ 17268 0
= 1 17277
add0 17193
law 17279
refl 17254
law 17281
subst 17278 17254 17193 17280 17282
= 1 17268
refl 17193
law 17285
subst 17284 17193 17274 2451 17286
subst 17276 17193 17254 17283 17287
* 1 173
= 17272 17289
refl 17271
law 17291
subst 17290 118 17 2451 17292
subst 17273 17274 17254 17288 17293
+ 6359 117
+ 64 17295
+ 1 17296
= 1 17272
* 7220 10823
+ 5 132
* 17300 7192
= 17301 1
+ 1 64
+ 17303 17295
+ 13454 1
+ 5 11303
= 17305 17306
spec 22 64 10608
spec 17307 17295 17308
* 1 10823
* 117 10823
+ 17310 17311
* 5 7192
* 132 7192
+ 17313 17314
= 17315 1
+ 17303 17311
+ 13454 17314
= 17318 17305
= 17314 1
+ 117 6359
spec 11053 6359 11054
+ 11466 153
* 132 51
+ 17324 151
= 17325 1
+ 117 153
+ 132 151
= 17328 133
refl 17327
law 17330
subst 17329 153 6359 6375 17331
= 17325 13739
spec 53 117 2451
refl 17323
law 17335
subst 17333 11466 117 17334 17336
subst 17326 17327 17321 17332 17337
* 132 435
+ 17324 1418
= 17339 17340
spec 13524 51 13525
spec 17341 5 17342
subst 17320 17323 17321 17338 17343
subst 17320 17321 17295 17322 17344
refl 17317
law 17346
subst 17319 17311 17295 17345 17347
+ 1 17314
= 17315 17349
= 17313 1
+ 52 64
+ 10659 5578
+ 1 5578
= 17353 17354
refl 17352
law 17356
subst 17355 52 1 10720 17357
spec 10727 5 10728
subst 17351 17352 17303 17358 17359
refl 17312
law 17361
subst 17350 17310 17303 17360 17362
subst 17316 17317 17304 17348 17363
* 17300 1
+ 59 1418
= 17365 17366
spec 79 117 10738
spec 17367 10823 17368
subst 17302 17312 17304 17364 17369
subst 17302 17304 17297 17309 17370
* 7220 6
* 17300 173
= 17373 17365
refl 17372
law 17375
subst 17374 6 10823 13203 17376
spec 11053 1 11054
subst 17290 118 7220 17378 17292
subst 17273 17372 17299 17377 17379
subst 17273 17299 17297 17371 17380
subst 17298 17271 17297 17381 17292
+ 17295 17303
+ 6340 132
+ 17384 13454
= 17385 1
+ 64 117
+ 1 17387
+ 6359 17388
+ 5578 132
+ 5 17390
+ 6340 17391
= 17392 1
+ 6359 17387
+ 1 17394
+ 6340 17390
+ 5 17396
= 17397 8
+ 6340 11303
+ 5578 12619
= 17399 17400
spec 13631 64 13632
spec 17401 117 17402
refl 17395
law 17404
subst 17398 17394 17296 17403 17405
spec 13631 1 13632
spec 12621 17387 17407
subst 17393 17395 17297 17406 17408
+ 117 17303
+ 6359 17410
+ 132 13454
+ 6340 17412
= 17413 12619
= 17412 1
+ 117 64
+ 1 17416
+ 132 5578
+ 5 17418
= 17419 8
spec 11053 64 11054
refl 17417
law 17422
subst 17420 17416 17387 17421 17423
spec 7256 64 11073
subst 17415 17417 17388 17424 17425
refl 17411
law 17427
subst 17414 17410 17388 17426 17428
+ 17384 1
+ 6340 133
= 17430 17431
+ 1041 5
+ 17433 1
= 17434 13627
all 17435
spec 23 6359 2451
spec 17436 117 17437
spec 17432 17303 17438
subst 17386 17411 17389 17429 17439
subst 17386 17389 17297 17409 17440
+ 17295 14403
+ 17384 14815
= 17443 17430
= 14815 1
= 14815 59
subst 17446 6 10823 13203 17247
subst 17445 17310 17303 17360 17447
refl 17442
law 17449
subst 17444 14403 17303 17448 17450
= 17269 17256
= 17268 1
= 17268 1418
subst 17454 6 10823 13203 17286
subst 17453 17311 17295 17345 17455
refl 17253
law 17457
subst 17452 17193 17295 17456 17458
subst 17270 17442 17383 17451 17459
subst 17270 17383 17297 17441 17460
subst 17270 17297 17271 17382 17461
subst 17270 17271 17254 17294 17462
mp 17255 17267 17463
mp 17227 17252 17464
mp 3664 2451 17465
intro 17466
gen 17467
mp 121 2451 17468
intro 17469
dne 17470
intro 17471
intro 17472
gen 17473
gen 17474
gen 17475
mp 232 17226 17476
intro 17477
+ 5 198
= 17479 0
= 198 0
imp 17480 17481
imp 222 17482
all 17483
= 3283 0
imp 17485 1458
ind 222
intro 3628
mp 17486 17487 17488
= 9 0
nz 8
law 17491
s 18
= 17493 1
+ 17 6
= 1 17495
addS 5 1
law 17497
refl 17479
law 17499
subst 17496 17479 9 17498 17500
subst 17494 17479 0 2451 17501
mp 17490 17492 17502
intro 17503
dne 17504
intro 17505
intro 17506
gen 17507
mp 17484 17489 17508
gen 17509
mp 224 17478 17510
intro 17511
spec 9371 1 9372
spec 12238 5 17513
spec 8253 1 8254
mp 113 17515 2451
mp 192 17516 2451
mp 191 17514 17517
mp 209 17518 2451
mp 9357 9358 17519
intro 17520
dne 17521
intro 17522
intro 17523
gen 17524
gen 17525
mp 220 17512 17526
intro 17527
mp 197 14718 2451
= 244 117
imp 17530 89
all 17531
imp 17532 89
spec 17531 1 2451
+ 243 5
= 17535 1
= 1 138
refl 140
law 17538
subst 17537 140 17 2451 17539
subst 1655 17 140 17540 3590
= 17535 133
+ 51 7220
+ 117 198
+ 132 6
= 1 17545
= 17545 1
+ 132 10823
= 17548 1
+ 51 7273
= 17550 435
refl 7252
law 17552
subst 17551 118 7220 17378 17553
+ 132 435
+ 51 133
= 17555 17556
spec 11065 51 11066
spec 17557 1 17558
subst 17549 7252 17543 17554 17559
= 17545 133
refl 17544
law 17562
subst 17561 198 435 13232 17563
subst 17547 7251 17543 17560 17564
subst 17546 17544 17543 17565 17563
+ 7194 1
+ 7249 5
= 17568 1
+ 7249 1
= 17570 17556
spec 12634 117 12635
spec 17571 1 17572
subst 17569 7252 17543 17554 17573
= 17535 13
refl 406
law 17576
subst 17575 266 7194 11640 17577
subst 17536 17567 17543 17574 17578
subst 17536 17543 17544 17566 17579
subst 17542 198 5 13957 17580
subst 17536 140 17 17541 17581
mp 12233 17534 17582
intro 17583
mp 17533 2451 17584
intro 17585
gen 17586
mp 201 17529 17587
intro 17588
dne 17589
mp 12236 2451 17590
intro 17591
= 117 118
subst 17593 0 1 14721 6984
subst 3712 25 5 2451 17594
mp 37 2451 17595
intro 17596
dne 17597
mp 12236 2451 17598
intro 17599
mp 197 17592 17600
intro 17601
dne 17602
mp 12236 2451 17603
intro 17604
gen 17605
mp 112 2451 17606
intro 17607
dne 17608
intro 17609
intro 17610
gen 17611
gen 17612
mp 216 17528 17613
intro 17614
imp 191 89
= 8 173
imp 17617 89
all 17618
imp 17619 89
imp 17616 17620
all 17621
imp 211 17622
all 17623
imp 102 89
imp 17625 14748
all 17626
ind 211
mp 102 2451 3578
intro 17629
dne 17630
intro 17631
gen 17632
mp 17627 17628 17633
= 25 266
imp 17635 89
all 17636
imp 17637 89
spec 180 1 2451
spec 179 17 17639
spec 17188 1 2451
imp 905 3916
spec 180 17 2451
spec 17642 1 17643
mp 126 17644 2451
subst 3893 198 5 13957 17645
mp 12236 2451 17646
intro 17647
mp 692 17641 17648
mp 684 17640 17649
subst 14802 198 5 13957 17650
mp 17638 2451 17651
intro 17652
gen 17653
mp 201 17529 17654
intro 17655
dne 17656
mp 17620 2451 17657
intro 17658
spec 102 6 2451
subst 14732 0 1 14721 17660
mp 17620 2451 17661
intro 17662
mp 197 17659 17663
intro 17664
dne 17665
intro 17666
gen 17667
intro 17668
gen 17669
mp 17624 17634 17670
mp 212 17615 17671
intro 17672
imp 17481 89
= 6 198
imp 17675 89
all 17676
imp 17677 89
imp 17674 17678
imp 203 17679
all 17680
= 0 198
imp 17682 89
all 17683
imp 17684 89
imp 1471 17685
ind 203
dne 5402
intro 17688
mp 17686 17687 17689
= 198 198
spec 17676 1 2451
refl 198
law 17693
mp 17691 17692 17694
intro 17695
intro 17696
intro 17697
gen 17698
mp 17681 17690 17699
mp 204 17673 17700
intro 17701
mp 191 17514 2451
spec 115 1 2451
spec 114 5 17704
subst 3025 5 1 2451 3296
mp 3315 17705 17706
mp 209 17703 17707
mp 9357 9358 17708
intro 17709
intro 17710
gen 17711
gen 17712
mp 195 17702 17713
intro 17714
nz 1
law 17716
= 17479 13189
+ 1 6
= 17719 3283
= 6 0
imp 17720 17721
+ 1 173
= 17723 13
= 173 5
imp 17724 17725
all 17726
spec 46 198 2451
spec 17727 0 17728
spec 17722 5 17729
= 17495 1
= 1 6977
refl 13189
law 17733
subst 17732 13189 5 13193 17734
subst 13169 5 13189 17735 2451
+ 17 10823
= 17737 1
+ 17 435
= 17739 13178
spec 10907 51 10908
spec 17740 1 17741
subst 17738 12094 13166 13176 17742
= 17495 25
subst 17744 198 435 13232 17500
subst 17731 12093 13166 17743 17745
subst 17731 13166 7 13208 17746
subst 17731 7 13189 17736 17747
mp 17718 17730 17748
mp 17481 17717 17749
mp 89 2451 17750
intro 17751
gen 17752
mp 184 2451 17753
intro 17754
dne 17755
intro 17756
gen 17757
mp 187 17715 17758
intro 17759
spec 3950 1 2451
+ 266 5
= 17762 198
= 1 140
refl 25
law 17765
subst 17764 25 5 2451 17766
subst 3025 5 25 17767 3296
= 17762 1
+ 51 42
s 25
s 140
= 1 17772
= 17772 1
+ 42 51
+ 5 117
+ 17776 51
= 17777 1
+ 1 7192
spec 12095 17 12097
+ 1 7219
+ 5 7224
= 17782 8
refl 17781
law 17784
subst 17783 7219 7192 7223 17785
+ 17776 1
= 17787 10905
spec 22 17 10608
spec 17788 51 17789
subst 17778 17781 17779 17786 17790
subst 17778 17779 17770 17780 17791
s 42
= 1 17777
+ 42 0
s 17795
+ 17776 0
s 17797
= 17798 198
add0 42
law 17800
refl 17796
law 17802
subst 17799 17795 42 17801 17803
addS 42 0
law 17805
subst 17778 17796 17793 17804 17806
refl 17775
law 17808
subst 17794 17775 17793 17807 17809
= 17772 198
spec 7221 1 7222
refl 17771
law 17813
subst 17811 25 42 17812 17814
subst 17774 17793 17775 17810 17815
subst 17774 17775 17770 17792 17816
subst 17773 17771 17770 17817 17814
+ 7194 5
= 17819 1
+ 51 140
= 17821 435
refl 13178
law 17823
subst 17822 25 42 17812 17824
= 17567 7252
spec 12634 17 12635
spec 17826 1 17827
subst 17820 13178 17770 17825 17828
= 17762 13
refl 174
law 17831
subst 17830 173 7192 7239 17832
subst 17769 13177 17770 17829 17833
subst 17769 17770 17771 17818 17834
subst 17763 25 5 17768 17835
mp 175 17761 17836
intro 17837
mp 3952 2451 17838
intro 17839
gen 17840
mp 112 2451 17841
intro 17842
dne 17843
intro 17844
gen 17845
gen 17846
mp 181 17760 17847
intro 17848
spec 135 1 2451
+ 118 5
= 17851 18
= 7274 118
= 7273 117
imp 17853 17854
= 8836 8
= 8835 5
imp 17856 17857
all 17858
spec 40 118 2451
spec 17859 17 17860
spec 17855 5 17861
+ 7273 17
= 17863 1
+ 1 17776
+ 138 5
= 1 17866
= 17866 1
+ 7187 5
= 17869 1
+ 5 7220
spec 32 117 10923
+ 17 7273
= 17873 25
refl 10905
law 17875
subst 17874 118 7220 17378 17876
+ 7187 1
+ 17 133
= 17878 17879
spec 10566 117 10567
spec 17880 1 17881
subst 17870 10905 17871 17877 17882
subst 17870 17871 17865 17872 17883
= 17866 13
spec 11053 5 11054
refl 164
law 17887
subst 17885 140 17776 17886 17888
subst 17868 17787 17865 17884 17889
subst 17867 164 17865 17890 17888
+ 7220 5
+ 17300 17
= 17893 1
+ 1 140
+ 5 138
= 17896 8
refl 17895
law 17898
subst 17897 140 17776 17886 17899
+ 17300 1
= 17901 7255
spec 22 117 10608
spec 17902 5 17903
subst 17894 17895 17865 17900 17904
= 17863 42
refl 17851
law 17907
subst 17906 118 7220 17378 17908
subst 17864 17892 17865 17905 17909
subst 17864 17865 164 17891 17910
subst 17864 164 18 2451 17911
mp 17852 17862 17912
mp 119 17850 17913
intro 17914
mp 137 2451 17915
intro 17916
gen 17917
mp 167 2451 17918
intro 17919
dne 17920
intro 17921
gen 17922
gen 17923
gen 17924
mp 172 17849 17925
intro 17926
= 3681 151
imp 17928 89
all 17929
imp 17930 89
+ 7049 1
= 17932 1128
imp 17933 89
all 17934
imp 17935 89
+ 6359 1418
+ 1128 17937
= 17938 151
spec 17934 17937 2451
+ 6340 64
+ 7049 17941
= 17942 568
= 1 10454
refl 821
law 17945
subst 17944 821 132 2451 17946
subst 2630 132 821 17947 2870
* 10454 5
+ 6340 17949
+ 7049 17950
* 10454 1
= 17951 17952
= 1 7273
refl 118
law 17955
subst 17954 118 17 2451 17956
subst 1655 17 118 17957 3590
= 17951 1
+ 6359 1041
+ 3511 17960
+ 64 17961
* 821 118
* 10454 7273
= 1 17964
= 17964 1
+ 5 245
* 17967 7220
+ 17 382
* 17969 17300
= 17970 1
+ 64 6359
+ 3511 1041
+ 17972 17973
+ 5578 6340
+ 383 7659
+ 17975 17976
= 17977 1
+ 6359 17973
+ 64 17979
+ 6340 17976
+ 5578 17981
= 17982 11303
+ 6340 10536
+ 383 12619
= 17984 17985
spec 13631 3511 13632
spec 17986 1041 17987
refl 17980
law 17989
subst 17983 17979 17961 17988 17990
+ 17975 1
= 17992 17400
spec 11413 6359 11414
spec 17993 17973 17994
subst 17978 17980 17962 17991 17995
* 5 7220
* 245 7220
+ 17997 17998
* 17 17300
* 382 17300
+ 18000 18001
= 18002 1
+ 17972 17998
+ 17975 18001
= 18005 17992
= 18001 1
+ 1273 1128
+ 3705 7049
= 18009 1
+ 3511 1128
+ 383 7049
= 18012 10536
spec 11134 117 11135
refl 18011
law 18015
subst 18013 1128 1041 18014 18016
+ 1 7049
= 18009 18018
refl 18008
law 18020
subst 18019 1273 3511 11136 18021
subst 18010 18011 17973 18017 18022
* 382 8
+ 3705 1544
= 18024 18025
* 469 8
+ 3733 1963
= 18027 18028
all 18029
spec 74 245 2451
spec 18030 1 18031
spec 18026 117 18032
subst 18007 18008 17973 18023 18033
refl 18004
law 18035
subst 18006 17998 17973 18034 18036
+ 1 18001
= 18002 18038
= 18000 1
+ 59 6359
+ 69 6340
= 18042 13476
refl 18041
law 18044
subst 18043 59 64 12679 18045
spec 10676 1 10677
spec 72 117 18047
subst 18040 18041 17972 18046 18048
refl 17999
law 18050
subst 18039 17997 17972 18049 18051
subst 18003 18004 17974 18037 18052
* 17969 1
+ 70 1544
= 18054 18055
* 140 1
+ 658 59
= 18057 18058
all 18059
spec 80 5 2451
spec 18060 245 18061
spec 18056 7220 18062
subst 17971 17999 17974 18053 18063
subst 17971 17974 17962 17996 18064
* 17967 118
* 17969 7273
= 18067 18054
refl 18066
law 18069
subst 18068 118 7220 17378 18070
* 1 7273
= 17964 18072
spec 10768 5 10769
refl 17963
law 18075
subst 18073 821 17967 18074 18076
subst 17966 18066 17968 18071 18077
subst 17966 17968 17962 18065 18078
subst 17965 17963 17962 18079 18076
+ 3511 6359
+ 64 18081
+ 1041 18082
+ 383 6340
+ 5578 18084
+ 7659 18085
= 18086 1
+ 1041 18081
+ 64 18088
+ 7659 18084
+ 5578 18090
= 18091 11303
= 18090 1
+ 1041 6359
+ 3511 18094
+ 7659 6340
+ 383 18096
= 18097 10536
+ 7659 1
+ 1 7659
= 18099 18100
spec 15 1041 2451
spec 18101 6359 18102
refl 18095
law 18104
subst 18098 18094 17960 18103 18105
+ 7659 10536
+ 383 18099
= 18107 18108
+ 7689 8
+ 7689 1
+ 5 18111
= 18110 18112
all 18113
spec 34 1041 2451
spec 18114 3511 18115
spec 18109 6359 18116
subst 18093 18095 17961 18106 18117
refl 18089
law 18119
subst 18092 18088 17961 18118 18120
+ 7659 11303
+ 5578 18099
= 18122 18123
spec 18114 64 18115
spec 18124 18081 18125
subst 18087 18089 17962 18121 18126
* 821 1
+ 6359 18128
+ 1041 18129
+ 7659 17950
= 18131 18099
= 17950 1
+ 64 3511
+ 6359 18134
+ 5578 383
+ 6340 18136
= 18137 1
+ 6359 3511
+ 64 18139
+ 6340 383
+ 5578 18141
= 18142 11303
spec 13477 3511 13478
refl 18140
law 18145
subst 18143 18139 18081 18144 18146
spec 17401 3511 17402
subst 18138 18140 18082 18147 18148
= 17950 12619
= 17949 1
* 17967 1
* 17969 5
= 18153 1
+ 59 1273
+ 69 3705
= 18156 1
+ 64 1273
+ 5578 3705
= 18159 11303
refl 18158
law 18161
subst 18160 1273 3511 11136 18162
= 18156 11140
refl 18155
law 18165
subst 18164 59 64 12679 18166
subst 18157 18158 18134 18163 18167
spec 18056 1 18062
subst 18154 18155 18134 18168 18169
= 17949 64
refl 18128
law 18172
subst 18171 821 17967 18074 18173
subst 18151 18152 18134 18170 18174
refl 18129
law 18176
subst 18150 18128 18134 18175 18177
subst 18133 18135 18082 18149 18178
refl 18130
law 18180
subst 18132 18129 18082 18179 18181
+ 1 17950
= 17951 18183
+ 1128 18129
refl 18185
law 18186
subst 18184 1128 1041 18014 18187
subst 17959 18130 18083 18182 18188
subst 17959 18083 17962 18127 18189
subst 17959 17962 17963 18080 18190
subst 17953 118 17 17958 18191
subst 17943 821 132 17948 18192
mp 17939 17940 18193
intro 18194
mp 17936 2451 18195
intro 18196
gen 18197
mp 121 2451 18198
intro 18199
dne 18200
mp 17931 2451 18201
intro 18202
gen 18203
mp 136 2451 18204
intro 18205
dne 18206
intro 18207
intro 18208
gen 18209
gen 18210
gen 18211
gen 18212
mp 163 17927 18213
intro 18214
+ 7184 1
= 18216 138
imp 18217 89
all 18218
imp 18219 89
+ 1131 1
= 18221 7184
imp 18222 89
all 18223
imp 18224 89
+ 7184 8
= 18226 138
spec 18223 8 2451
+ 1131 18
= 18229 7220
+ 10454 1
= 18229 18231
= 18229 1
+ 5 7246
+ 1 18234
+ 821 118
+ 10454 7273
= 1 18237
= 18237 1
+ 17967 7220
+ 17969 17300
= 18241 1
+ 1 7246
+ 5 18243
spec 32 7246 10923
+ 245 7220
+ 5 18246
+ 382 17300
+ 17 18248
= 18249 25
= 18248 1
+ 1 7184
+ 5 1131
= 18253 8
spec 10768 117 10769
refl 18252
law 18256
subst 18254 7184 7246 18255 18257
+ 469 8
+ 5 1912
= 18259 18260
all 18261
spec 34 245 2451
spec 18262 1 18263
spec 7211 117 18264
subst 18251 18252 18243 18258 18265
refl 18247
law 18267
subst 18250 18246 18243 18266 18268
+ 17969 1
+ 17 1493
= 18270 18271
spec 10566 245 10567
spec 18272 7220 18273
subst 18242 18247 18244 18269 18274
subst 18242 18244 18235 18245 18275
+ 17967 118
+ 17969 7273
= 18278 18270
refl 18277
law 18280
subst 18279 118 7220 17378 18281
+ 1 7273
= 18237 18283
refl 18236
law 18285
subst 18284 821 17967 18074 18286
subst 18239 18277 18240 18282 18287
subst 18239 18240 18235 18276 18288
subst 18238 18236 18235 18289 18286
+ 7246 13
+ 132 382
+ 18292 10617
= 18293 1
+ 1 17967
+ 117 18295
+ 5 17969
+ 132 18297
= 18298 1
+ 117 17967
+ 1 18300
+ 132 17969
+ 5 18302
= 18303 8
+ 132 25
= 18305 17879
spec 11065 5 11066
spec 18306 245 18307
refl 18301
law 18309
subst 18304 18300 18234 18308 18310
spec 7256 17967 11073
subst 18299 18301 18235 18311 18312
+ 245 13
+ 117 18314
+ 382 10617
+ 132 18316
= 18317 133
= 18316 1
+ 1 821
+ 5 10454
= 18321 8
refl 18320
law 18323
subst 18322 821 17967 18074 18324
spec 7211 5 18264
subst 18319 18320 18295 18325 18326
refl 18315
law 18328
subst 18318 18314 18295 18327 18329
+ 18292 1
+ 132 1493
= 18331 18332
+ 821 1
= 18334 11062
all 18335
spec 23 117 2451
spec 18336 245 18337
spec 18333 13 18338
subst 18294 18315 18296 18330 18339
subst 18294 18296 18235 18313 18340
+ 7246 8
+ 18292 18
= 18343 18331
refl 18342
law 18345
subst 18344 8 13 10865 18346
+ 1 18
= 18229 18348
refl 18226
law 18350
subst 18349 7184 7246 18255 18351
subst 18233 18342 18291 18347 18352
subst 18233 18291 18235 18341 18353
subst 18233 18235 18236 18290 18354
subst 18232 118 17 17958 18355
subst 18230 821 132 17948 18356
mp 18227 18228 18357
intro 18358
mp 18225 2451 18359
intro 18360
gen 18361
mp 121 2451 18362
intro 18363
dne 18364
mp 18220 2451 18365
intro 18366
gen 18367
mp 136 2451 18368
intro 18369
dne 18370
intro 18371
intro 18372
gen 18373
gen 18374
gen 18375
gen 18376
mp 150 18215 18377
intro 18378
= 7254 17
spec 3934 8 2451
+ 245 18
= 18382 1
= 18382 13
= 1 8835
subst 18385 7273 117 2451 8957
refl 117
law 18387
subst 1820 117 7273 18386 18388
+ 1 17300
+ 8835 5
= 1 18391
= 18391 1
+ 9125 5
= 18394 1
+ 5 4059
spec 32 132 10923
+ 17 821
= 18398 25
spec 7200 1 7201
refl 7255
law 18401
subst 18399 133 4059 18400 18402
+ 9125 1
+ 17 1334
= 18404 18405
spec 10566 132 10567
spec 18406 1 18407
subst 18395 7255 18396 18403 18408
subst 18395 18396 18390 18397 18409
= 18391 13
spec 7200 5 7201
refl 7274
law 18413
subst 18411 7273 17300 18412 18414
subst 18393 17901 18390 18410 18415
subst 18392 7274 18390 18416 18414
+ 132 13
+ 245 10617
= 18419 1
+ 5 8835
= 18421 8
refl 18283
law 18423
subst 18422 7273 17300 18412 18424
spec 7212 1 7213
spec 11064 5 18426
subst 18420 18283 18390 18425 18427
= 18382 1334
refl 7254
law 18430
subst 18429 8 13 10865 18431
subst 18383 18418 18390 18428 18432
subst 18383 18390 7274 18417 18433
subst 18384 7273 117 18389 18434
subst 18383 118 17 17958 18435
mp 18380 18381 18436
intro 18437
mp 3936 2451 18438
intro 18439
gen 18440
mp 121 2451 18441
intro 18442
dne 18443
mp 1319 2451 18444
intro 18445
gen 18446
mp 121 2451 18447
intro 18448
dne 18449
intro 18450
intro 18451
gen 18452
gen 18453
gen 18454
mp 131 18379 18455
intro 18456
= 13189 1
spec 111 0 2451
= 6977 1
subst 18460 5 1 2451 13193
mp 18458 18459 18461
intro 18462
intro 18463
gen 18464
gen 18465
mp 116 18457 18466
intro 18467
= 13214 198
spec 105 51 2451
= 1 6
subst 18471 198 435 13232 17694
subst 13218 435 198 18472 13216
mp 18469 18470 18473
intro 18474
gen 18475
mp 108 18468 18476
intro 18477
spec 100 1 2451
spec 3 1 2451
mp 3 18479 18480
intro 18481
gen 18482
mp 103 18478 18483
intro 18484
= 3283 1
spec 95 0 2451
mp 18486 18487 13222
intro 18488
gen 18489
mp 98 18485 18490
intro 18491
spec 90 1 2451
mp 56 18493 11198
intro 18494
gen 18495
mp 93 18492 18496
intro 18497
* 69 198
* 17 226
= 18499 18500
imp 84 18501
all 18502
* 59 0
* 1 0
* 5 18505
= 18504 18506
ind 84
* 69 0
= 18509 1
* 5 0
* 17 0
= 18512 70
= 1 18511
mul0 1
law 18515
refl 18505
law 18517
subst 18514 18505 0 18516 18518
refl 18511
law 18520
subst 18513 0 18505 18519 18521
= 1 18512
mul0 5
law 18524
subst 18523 18511 0 18525 18521
subst 3562 18511 18506 18522 18526
mul0 59
law 18528
subst 18510 0 18506 18527 18529
mp 18507 18508 18530
* 714 6
= 18532 1
+ 82 69
* 714 5
+ 18535 714
= 18536 1
+ 83 69
+ 13880 714
= 18539 1
+ 59 5
* 17 18541
+ 69 17
* 117 18543
= 18544 658
= 1 17274
mulS 5 1
law 18547
refl 226
law 18549
subst 18546 226 18541 18548 18550
refl 18542
law 18552
subst 18545 18541 226 18551 18553
= 1 18544
* 117 1800
+ 13880 658
= 18556 18557
spec 11479 59 11480
spec 18558 5 18559
subst 18555 18542 18538 18560 18553
subst 18540 18542 18500 18554 18561
= 18536 12972
refl 18534
law 18564
subst 18563 82 83 2451 18565
subst 18537 18538 18500 18562 18566
mulS 69 1
law 18568
subst 18533 18534 18500 18567 18569
intro 18570
gen 18571
mp 18503 18531 18572
gen 18573
gen 18574
mp 87 18498 18575
intro 18576
+ 117 17
* 18578 5
= 18579 1
* 1 18
* 5 18578
= 18582 1
+ 1369 64
+ 6359 5578
= 18585 1
+ 70 64
+ 153 5578
= 18588 1782
spec 66 1 2451
spec 65 5 18590
refl 18587
law 18592
subst 18589 64 59 18591 18593
= 18585 17354
spec 65 17 18590
refl 18584
law 18597
subst 18595 1369 70 18596 18598
subst 18586 18587 77 18594 18599
* 5 118
+ 6359 59
= 18601 18602
spec 73 17 10712
spec 18603 5 18604
subst 18583 18584 77 18600 18605
* 18578 1
* 1 18578
= 18607 18608
spec 66 18 2451
spec 18609 1 18610
subst 18580 18581 77 18606 18611
gen 18612
gen 18613
gen 18614
mp 81 18577 18615
intro 18616
* 17 17479
+ 69 225
= 18618 18619
imp 72 18620
all 18621
* 5 3283
+ 59 18511
= 18623 18624
ind 72
* 17 13189
= 18627 1
= 69 1
+ 59 0
+ 69 0
= 18631 1800
refl 18630
law 18633
subst 18632 0 18511 18526 18634
= 1 18631
add0 59
law 18637
subst 18636 18630 59 18638 18634
subst 18629 18630 18624 18635 18639
= 18627 70
refl 18623
law 18642
subst 18641 3283 1 13222 18643
subst 18628 59 18624 18640 18644
mp 18625 18626 18645
* 117 17495
= 18647 1
* 17 9
* 117 17493
= 18650 1
+ 68 17
* 117 18
+ 18653 117
= 18654 1
+ 71 17
+ 714 153
+ 18657 117
= 18658 1
+ 70 17
+ 69 18660
+ 153 117
+ 714 18662
= 18663 1769
mulS 17 1
law 18665
subst 17194 225 18660 18666 17196
refl 18661
law 18668
subst 18664 18660 225 18667 18669
+ 18657 1
+ 714 1782
= 18671 18672
+ 3666 1
+ 1737 8
= 18674 18675
all 18676
spec 23 69 2451
spec 18677 70 18678
spec 18673 17 18679
subst 18659 18661 18619 18670 18680
= 18654 7220
refl 18652
law 18683
subst 18682 68 71 2451 18684
subst 18655 18656 18619 18681 18685
mulS 17 8
law 18687
subst 18651 18652 18619 18686 18688
= 18647 658
refl 18618
law 18691
subst 18690 17479 9 17498 18692
subst 18648 18649 18619 18689 18693
intro 18694
gen 18695
mp 18622 18646 18696
gen 18697
gen 18698
mp 75 18617 18699
intro 18700
= 226 16055
imp 65 18702
all 18703
= 18505 48
ind 65
= 18511 1
* 0 5
= 1 18708
spec 49 1 2451
refl 48
law 18711
subst 18709 48 0 18710 18712
subst 18707 0 48 18713 18516
mp 18705 18706 18714
= 17274 1
= 18543 1
+ 64 5
* 6 17
= 1 18719
spec 62 1 2451
spec 61 5 18721
refl 16055
law 18723
subst 18720 16055 18718 18722 18724
= 18543 42
refl 18541
law 18727
subst 18726 59 64 2451 18728
subst 18717 18718 16055 18725 18729
subst 18716 18541 16055 18730 18548
intro 18731
gen 18732
mp 18704 18715 18733
gen 18734
mp 67 18701 18735
intro 18736
* 6 198
+ 226 198
= 18738 18739
imp 61 18740
all 18741
+ 18505 0
= 16195 18743
ind 61
= 16199 1
+ 18511 0
= 1 18747
add0 18505
law 18749
refl 18743
law 18751
subst 18748 18743 18505 18750 18752
subst 3562 18505 18743 18753 18519
subst 18746 0 18743 18754 16203
mp 18744 18745 18755
* 173 6
= 18757 1
+ 3965 173
= 18759 1
+ 60 6
+ 69 5
+ 18762 173
= 18763 1
+ 60 5
s 18765
+ 18762 17
s 18767
= 18768 1
+ 18541 1
s 18770
+ 18543 5
s 18772
= 18773 1
+ 18541 198
+ 18543 6
= 18776 17719
refl 18775
law 18778
subst 18777 18541 226 18551 18779
= 1 18776
addS 18541 1
law 18782
subst 18781 18775 18771 18783 18779
subst 18774 18775 18739 18780 18784
= 18768 198
+ 18762 1
+ 1800 5
= 18787 18788
+ 804 1
+ 1769 5
= 18790 18791
all 18792
spec 29 59 2451
spec 18793 1 18794
spec 18789 5 18795
refl 18766
law 18797
subst 18786 18765 18770 18796 18798
subst 18769 18771 18739 18785 18799
addS 60 5
law 18801
subst 18764 18766 18739 18800 18802
= 18759 17723
subst 18804 58 60 2451 16323
subst 18760 18761 18739 18803 18805
mulS 6 1
law 18807
subst 18758 16321 18739 18806 18808
intro 18809
gen 18810
mp 18742 18756 18811
gen 18812
mp 63 18737 18813
intro 18814
* 51 198
= 18816 198
imp 56 18817
all 18818
* 51 0
= 18820 0
ind 56
mul0 51
law 18823
mp 18821 18822 18824
* 51 6
= 18826 1
+ 55 51
+ 363 51
= 18829 1
+ 55 0
s 18831
+ 363 0
s 18833
= 18834 1
s 55
= 364 198
refl 18836
law 18838
subst 18837 55 1 2451 18839
= 18834 198
add0 55
law 18842
refl 18832
law 18844
subst 18841 18831 55 18843 18845
subst 18835 18836 198 18840 18846
addS 55 0
law 18848
subst 18830 18832 198 18847 18849
mulS 51 1
law 18851
subst 18827 18828 198 18850 18852
intro 18853
gen 18854
mp 18819 18825 18855
mp 57 18815 18856
intro 18857
= 10659 1
+ 18505 1
+ 18511 5
= 18861 1
= 18861 13
refl 18860
law 18864
subst 18863 18505 0 18516 18865
subst 18862 2 1 18480 18866
mulS 1 0
law 18868
subst 18859 18860 1 18867 18869
gen 18870
mp 54 18858 18871
intro 18872
* 0 198
= 18874 0
imp 49 18875
all 18876
* 0 0
= 18878 0
ind 49
mul0 0
law 18881
mp 18879 18880 18882
* 0 6
= 18884 1
+ 48 0
+ 18708 0
= 18887 1
add0 48
law 18889
subst 18888 48 0 2451 18890
mulS 0 1
law 18892
subst 18885 18886 0 18891 18893
intro 18894
gen 18895
mp 18877 18883 18896
mp 50 18873 18897
intro 18898
= 118 25
imp 18900 3664
= 133 8
imp 18902 17207
all 18903
spec 40 17 2451
spec 18904 5 18905
spec 18901 1 18906
= 140 1
= 17776 1
spec 14 5 13215
subst 18909 13 8 18910 2451
subst 18908 42 8 18911 17812
mp 36 18907 18912
intro 18913
gen 18914
gen 18915
gen 18916
mp 47 18899 18917
intro 18918
+ 17 198
= 18920 17479
imp 18921 37
imp 38 18922
all 18923
= 13189 3283
imp 18925 109
ind 38
subst 18460 3283 1 13222 2451
subst 1753 13189 1 18928 17735
intro 18929
mp 18926 18927 18930
= 17771 9
inj 25 8
law 18933
+ 117 6
= 18935 1
subst 18936 17479 9 17498 2451
= 1 18935
addS 17 1
law 18939
refl 18920
law 18941
subst 18938 18920 17771 18940 18942
subst 17774 18920 9 18937 18943
mp 18932 18934 18944
mp 36 2451 18945
intro 18946
intro 18947
gen 18948
mp 18924 18931 18949
gen 18950
gen 18951
mp 41 18919 18952
intro 18953
+ 117 18
= 18955 1
+ 18578 5
= 18957 1
+ 10617 1
+ 17 117
+ 18960 1
= 18961 11330
spec 10566 17 10567
spec 18962 1 18963
= 18957 13
spec 7221 5 7222
refl 19
law 18967
subst 18965 18 10617 18966 18968
subst 18958 18959 31 18964 18969
= 1 18957
+ 18578 1
= 18972 11329
spec 7276 5 7277
spec 18973 1 18974
subst 18971 19 20 18975 18968
subst 18956 19 31 18970 18976
gen 18977
gen 18978
gen 18979
mp 35 18954 18980
intro 18981
+ 17 13
+ 140 17
= 1 18984
spec 7276 1 7277
spec 10565 5 18986
refl 26
law 18988
subst 18985 26 18983 18987 18989
= 18955 118
refl 20
law 18992
subst 18991 8 13 10865 18993
subst 18956 18983 26 18990 18994
subst 18958 20 26 18995 18975
gen 18996
gen 18997
gen 18998
mp 30 18982 18999
intro 19000
+ 18 198
+ 17 17479
= 19002 19003
imp 21 19004
all 19005
+ 8 0
+ 5 3283
= 19007 19008
ind 21
+ 18 0
= 19011 1
= 18 25
= 1 13189
refl 3283
law 19015
subst 19014 3283 1 13222 19016
refl 8
law 19018
subst 19013 1 3283 19017 19019
add0 8
law 19021
subst 19012 8 19008 19020 19022
mp 19009 19010 19023
+ 18578 6
= 19025 1
s 19
s 18957
= 19028 1
s 20
s 18955
= 19031 1
+ 17 9
+ 117 17493
= 19034 118
refl 19033
law 19036
subst 19035 9 17479 17501 19037
= 1 19034
addS 17 8
law 19040
subst 19039 19033 19030 19041 19037
subst 19032 19033 19003 19038 19042
= 19028 198
refl 19027
law 19045
subst 19044 19 20 2451 19046
subst 19029 19030 19003 19043 19047
addS 18 1
law 19049
subst 19026 19027 19003 19048 19050
intro 19051
gen 19052
mp 19006 19024 19053
gen 19054
gen 19055
mp 24 19001 19056
intro 19057
= 17479 13161
imp 14 19059
all 19060
= 3283 2
ind 14
+ 0 5
= 1 19064
refl 2
law 19066
subst 19065 2 1 18480 19067
subst 18458 1 2 19068 13222
mp 19062 19063 19069
s 13
= 1 13164
spec 11 1 2451
spec 10 5 19073
subst 19072 13161 19071 19074 13234
= 17493 198
refl 9
law 19077
subst 19076 8 13 2451 19078
subst 17494 19071 13161 19075 19079
subst 17731 9 13161 19080 17498
intro 19081
gen 19082
mp 19061 19070 19083
gen 19084
mp 16 19058 19085
intro 19086
+ 6 198
s 17479
= 19088 19089
imp 10 19090
all 19091
+ 198 0
= 19093 13219
ind 10
+ 6 0
= 19096 1
subst 17675 1 3283 19017 17694
add0 198
law 19099
subst 19097 198 13219 19098 19100
mp 19094 19095 19101
+ 173 6
= 19103 1
s 7
s 13167
= 19106 1
s 9
s 17493
= 19109 198
refl 19108
law 19111
subst 19110 9 17479 17501 19112
= 19106 198
refl 19105
law 19115
subst 19114 7 9 2451 19116
subst 19107 19108 19089 19113 19117
addS 6 1
law 19119
subst 19104 19105 19089 19118 19120
intro 19121
gen 19122
mp 19092 19102 19123
gen 19124
mp 12 19087 19125
intro 19126
+ 0 198
= 19128 198
imp 3 19129
all 19130
+ 0 0
= 19132 0
ind 3
add0 0
law 19135
mp 19133 19134 19136
+ 0 6
= 19138 1
s 2
s 19064
= 19141 198
refl 19140
law 19143
subst 19142 2 1 2451 19144
addS 0 1
law 19146
subst 19139 19140 198 19145 19147
intro 19148
gen 19149
mp 19131 19137 19150
mp 4 19127 19151"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 8
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 3
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 9
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 7
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 4
theorem result11 : part11.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part11.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 8 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 3 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 9 result9
    (link Peanis.Theory.pa target part9.rest 7 result10
    (link Peanis.Theory.pa target part10.rest 4 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n1) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n1) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n1)))) → False)) → False) → ((∀ n7 : Nat, ((((((∀ n8 : Nat, (((n1 + n8) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n0 = 0) → (n2 = 0)) → (((((∀ n8 : Nat, (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n2) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 * n1)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n2) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n2) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n8 * n7) = n0) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n1) → False)) → False) → (((n0 = 0) → False) → (((∀ n8 : Nat, (((n1 * n8) = n7) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n1) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n1) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n1)))) → False)) → False) → False) → (n2 = 0)) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n2) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n1) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n1) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n1)))) → False)) → False) → ((∀ n7 : Nat, ((((((∀ n8 : Nat, (((n1 + n8) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → (((((n0 = 0) → (n4 = 0)) → (((((∀ n8 : Nat, (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n4) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 * n1)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n4) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n4) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n8 * n7) = n0) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n1) → False)) → False) → (((n0 = 0) → False) → (((∀ n8 : Nat, (((n1 * n8) = n7) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n1) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n1) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n1)))) → False)) → False) → False) → (n4 = 0)) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n4) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n4) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n5 = 0) → (n6 = 0)) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n5) → False)) → False) → ((∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n5) → False)) → False) → ((((n5 * n6) + n7) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((n3 * n6) = n0))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n1)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n1)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n1))))) → (∃ n7 : Nat, (((∃ n8 : Nat, ((n1 + n8) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n0 = 0) → (n2 = 0)) ∧ ((∃ n8 : Nat, ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n2)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 * n1)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n1))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n2) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n2) * n10))) + n8)))))))) ∧ ((n8 * n7) = n0))) ∧ ((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n1)) → (((n0 = 0) → False) → ((∃ n8 : Nat, ((n1 * n8) = n7)) → False)))))))) ∧ ((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n1)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n1)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n1))))) → False) → (n2 = 0))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n2)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n3)))))))) → (((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n1)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n1)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n1))))) → (∃ n7 : Nat, (((∃ n8 : Nat, ((n1 + n8) = (Nat.succ 0))) → (n4 = 0)) ∧ (((n0 = 0) → (n4 = 0)) ∧ ((∃ n8 : Nat, ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n4)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 * n1)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n1))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n4) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n4) * n10))) + n8)))))))) ∧ ((n8 * n7) = n0))) ∧ ((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n1)) → (((n0 = 0) → False) → ((∃ n8 : Nat, ((n1 * n8) = n7)) → False)))))))) ∧ ((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n1)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n1)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n1))))) → False) → (n4 = 0))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n4)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n4) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n5)))))))) → ((((n5 = 0) → (n6 = 0)) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n5)) → (∃ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n5)) ∧ (((n5 * n6) + n7) = n0))))) → ((n3 * n6) = n0))))))))))))) :=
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
