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
* 1 11
s 27
= 4 28
imp 29 7
all 30
imp 31 7
* 3 28
+ 33 1
= 5 34
imp 35 7
all 36
imp 37 7
imp 38 7
imp 32 39
imp 40 7
s 5
+ 42 3
v n9
= 43 44
imp 45 7
all 46
imp 47 7
s 11
+ 49 3
* 42 13
s 51
= 50 52
imp 53 7
all 54
imp 55 7
v n4
* 3 52
+ 58 11
= 57 59
imp 60 7
all 61
imp 62 7
imp 63 7
imp 56 64
imp 65 7
v n10
* 11 67
s 68
+ 69 3
s 42
* 71 13
s 72
= 70 73
imp 74 7
all 75
imp 76 7
* 3 73
+ 78 68
= 57 79
imp 80 7
all 81
imp 82 7
imp 83 7
imp 77 84
imp 85 7
imp 66 86
imp 48 87
all 88
all 89
v n6
s 91
+ 92 3
v n7
s 94
* 95 11
s 96
= 93 97
imp 98 7
all 99
imp 100 7
* 3 97
+ 102 91
= 5 103
imp 104 7
all 105
imp 106 7
imp 107 7
imp 101 108
imp 109 7
imp 110 7
imp 90 111
imp 112 7
imp 113 7
imp 41 114
imp 115 7
imp 116 7
all 117
imp 118 7
imp 119 7
all 120
imp 121 7
= 4 91
imp 123 7
all 124
imp 125 7
= 12 94
imp 127 7
all 128
imp 129 7
= 3 91
imp 19 131
imp 130 132
all 133
imp 134 7
imp 126 135
imp 136 7
+ 94 3
= 138 1
imp 139 7
all 140
imp 141 7
= 13 0
imp 142 143
= 57 0
imp 145 143
v n12
* 11 147
s 148
+ 149 3
= 150 73
imp 151 7
all 152
imp 153 7
+ 78 148
= 57 155
imp 156 7
all 157
imp 158 7
imp 159 7
imp 154 160
imp 161 7
imp 66 162
imp 48 163
all 164
all 165
s 13
+ 167 3
= 168 97
imp 169 7
all 170
imp 171 7
+ 102 13
= 5 173
imp 174 7
all 175
imp 176 7
imp 177 7
imp 172 178
imp 179 7
imp 180 7
imp 166 181
imp 182 7
imp 183 7
imp 41 184
imp 185 7
imp 186 7
all 187
imp 188 7
imp 189 7
all 190
imp 191 7
* 3 11
v n5
= 193 194
imp 195 7
imp 192 196
imp 197 7
imp 198 7
all 199
imp 200 7
= 4 94
imp 202 7
all 203
imp 204 7
imp 145 7
* 94 3
= 207 11
imp 208 7
all 209
imp 210 7
imp 211 7
imp 206 212
imp 205 213
imp 214 7
imp 201 215
imp 216 7
imp 217 7
imp 146 218
imp 219 7
imp 220 7
imp 144 221
imp 222 7
imp 223 7
all 224
imp 225 7
imp 137 226
imp 137 7
= 5 0
imp 228 229
imp 230 7
imp 227 231
imp 232 7
= 43 94
imp 234 7
all 235
imp 236 7
imp 237 87
all 238
all 239
s 57
+ 241 3
s 194
* 243 11
s 244
= 242 245
imp 246 7
all 247
imp 248 7
* 3 245
+ 250 57
= 5 251
imp 252 7
all 253
imp 254 7
imp 255 7
imp 249 256
imp 257 7
imp 258 7
imp 240 259
imp 260 7
imp 261 7
imp 41 262
imp 263 7
imp 264 7
all 265
imp 266 7
imp 267 7
all 268
imp 269 7
imp 90 181
imp 271 7
imp 272 7
imp 41 273
imp 274 7
imp 275 7
all 276
imp 277 7
imp 278 7
all 279
imp 280 7
= 11 3
imp 281 282
imp 270 283
imp 233 284
imp 122 285
all 286
all 287
all 288
all 289
imp 26 290
all 291
all 292"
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
imp 1599 89
all 1609
imp 1610 89
= 1 17
imp 1611 1612
all 1613
imp 1434 1614
all 1615
all 1616
all 1617
all 1618
imp 1040 649
all 1620
all 1621
imp 649 1622
all 1623
imp 197 113
imp 1080 1625
all 1626
all 1627
= 48 5
imp 1629 89
all 1630
imp 1631 89
imp 1632 196
all 1633
imp 688 109
imp 1080 1635
all 1636
all 1637
= 59 51
imp 1639 89
all 1640
imp 1641 89
imp 1642 431
all 1643
imp 196 1405
= 52 5
imp 1646 89
imp 567 1647
imp 1648 89
imp 1649 89
all 1650
imp 1651 89
= 658 51
imp 1653 89
all 1654
imp 1655 89
imp 1656 89
imp 197 1657
imp 1470 1658
imp 1659 89
imp 1652 1660
imp 1661 89
imp 1662 89
imp 1645 1663
imp 1664 89
imp 1665 89
imp 1457 1666
imp 1667 89
imp 1040 1668
imp 1470 1669
all 1670
all 1671
all 1672
= 362 17
imp 1674 89
all 1675
imp 1676 89
imp 1338 1405
imp 1269 1408
imp 1679 89
imp 1680 89
all 1681
imp 1682 89
imp 1224 1278
imp 1238 1684
imp 1685 89
imp 1683 1686
imp 1687 89
imp 1688 89
imp 1407 1689
imp 1690 89
imp 1691 89
imp 1678 1692
imp 1693 89
imp 1694 89
all 1695
imp 1696 89
imp 1697 1612
imp 603 1698
all 1699
all 1700
imp 1677 1701
all 1702
all 1703
imp 431 89
imp 1705 1612
imp 777 1706
all 1707
imp 1708 89
imp 1677 1709
imp 1710 89
imp 1340 1405
= 64 132
imp 1713 89
imp 567 1714
imp 1715 89
imp 1716 89
all 1717
imp 1718 89
imp 1377 1472
imp 1470 1720
imp 1721 89
imp 1719 1722
imp 1723 89
imp 1724 89
imp 1712 1725
imp 1726 89
imp 1727 89
imp 1457 1728
imp 1729 89
imp 1730 89
all 1731
imp 1732 89
imp 1711 1733
imp 1711 89
imp 1735 196
imp 1736 89
imp 1734 1737
imp 1738 89
imp 1739 1733
imp 1711 1740
all 1741
all 1742
all 1743
= 1 132
imp 1705 1745
imp 733 1746
all 1747
imp 1748 89
imp 1417 1749
imp 1750 89
imp 1751 1697
imp 1751 89
imp 1753 196
imp 1754 89
imp 1752 1755
imp 1756 89
imp 1757 1612
imp 603 1758
all 1759
all 1760
imp 1711 1761
all 1762
all 1763
= 244 1288
imp 1765 89
all 1766
imp 1767 89
+ 1293 132
= 17 1769
imp 1770 89
all 1771
imp 1772 89
imp 1773 89
imp 1768 1774
imp 1775 89
imp 1776 89
imp 1285 1777
imp 1778 89
imp 1779 89
imp 377 1780
imp 1781 89
imp 1782 89
all 1783
imp 1784 89
imp 1785 89
all 1786
imp 1787 89
= 174 1239
imp 1789 89
all 1790
imp 1791 89
imp 1792 1517
all 1793
all 1794
+ 246 1
s 521
* 1797 5
s 1798
= 1796 1799
imp 1800 89
all 1801
imp 1802 89
* 1 1799
+ 1804 245
= 17 1805
imp 1806 89
all 1807
imp 1808 89
imp 1809 89
imp 1803 1810
imp 1811 89
imp 1812 89
imp 1795 1813
imp 1814 89
imp 1815 89
imp 377 1816
imp 1817 89
imp 1818 89
all 1819
imp 1820 89
imp 1821 89
all 1822
imp 1823 89
= 406 1799
imp 1825 89
all 1826
imp 1827 89
+ 1804 117
= 17 1829
imp 1830 89
all 1831
imp 1832 89
imp 1833 89
imp 1828 1834
imp 1835 89
imp 1836 89
imp 1795 1837
imp 1838 89
imp 1839 89
imp 377 1840
imp 1841 89
imp 1842 89
all 1843
imp 1844 89
imp 1845 89
all 1846
imp 1847 89
= 17 1
imp 1848 1849
imp 1824 1850
= 174 1501
imp 1852 89
all 1853
imp 1854 89
v n12
* 5 1856
s 1857
+ 1858 1
= 1859 388
imp 1860 89
all 1861
imp 1862 89
+ 393 1857
= 132 1864
imp 1865 89
all 1866
imp 1867 89
imp 1868 89
imp 1863 1869
imp 1870 89
imp 312 1871
imp 1855 1872
all 1873
all 1874
s 991
* 1876 5
s 1877
= 244 1878
imp 1879 89
all 1880
imp 1881 89
* 1 1878
+ 1883 132
= 17 1884
imp 1885 89
all 1886
imp 1887 89
imp 1888 89
imp 1882 1889
imp 1890 89
imp 1891 89
imp 1875 1892
imp 1893 89
imp 1894 89
imp 377 1895
imp 1896 89
imp 1897 89
all 1898
imp 1899 89
imp 1900 89
all 1901
imp 1902 89
= 406 1878
imp 1904 89
all 1905
imp 1906 89
+ 1883 117
= 17 1908
imp 1909 89
all 1910
imp 1911 89
imp 1912 89
imp 1907 1913
imp 1914 89
imp 1915 89
imp 1875 1916
imp 1917 89
imp 1918 89
imp 377 1919
imp 1920 89
imp 1921 89
all 1922
imp 1923 89
imp 1924 89
all 1925
imp 1926 89
imp 1927 109
imp 1903 1928
all 1929
v n13
* 5 1931
s 1932
+ 1933 1
= 1934 388
imp 1935 89
all 1936
imp 1937 89
+ 393 1932
= 132 1939
imp 1940 89
all 1941
imp 1942 89
imp 1943 89
imp 1938 1944
imp 1945 89
imp 312 1946
imp 520 1947
all 1948
all 1949
imp 1950 592
imp 1951 89
imp 1952 89
imp 377 1953
imp 1954 89
imp 1955 89
all 1956
imp 1957 89
imp 1958 89
all 1959
imp 1960 89
imp 1950 556
imp 1962 89
imp 1963 89
imp 377 1964
imp 1965 89
imp 1966 89
all 1967
imp 1968 89
imp 1969 89
all 1970
imp 1971 89
imp 1972 109
imp 1961 1973
all 1974
all 1975
hyp
spec 608 245 1977
spec 1976 132 1978
spec 1930 5 1979
spec 1851 1 1980
imp 857 1517
all 1982
all 1983
* 266 5
s 1985
= 1796 1986
imp 1987 89
all 1988
imp 1989 89
* 1 1986
+ 1991 245
= 17 1992
imp 1993 89
all 1994
imp 1995 89
imp 1996 89
imp 1990 1997
imp 1998 89
imp 1999 89
imp 1984 2000
imp 2001 89
imp 2002 89
imp 377 2003
imp 2004 89
imp 2005 89
all 2006
imp 2007 89
imp 2008 89
all 2009
imp 2010 89
= 59 469
imp 2012 89
all 2013
imp 2014 89
= 1 382
imp 1705 2016
imp 2015 2017
all 2018
imp 2019 89
imp 1542 2020
imp 2021 89
+ 469 1
= 2023 51
imp 2024 89
all 2025
imp 2026 89
imp 2027 1340
imp 1282 1872
all 2029
all 2030
imp 2031 1302
imp 2032 89
imp 2033 89
imp 377 2034
imp 2035 89
imp 2036 89
all 2037
imp 2038 89
imp 2039 89
all 2040
imp 2041 89
imp 2042 1578
imp 2043 89
imp 2044 89
all 2045
imp 2046 89
= 362 469
imp 2048 89
all 2049
imp 2050 89
* 469 1
= 2052 5
imp 2053 89
all 2054
imp 2055 89
imp 2056 89
imp 1543 2057
imp 2051 2058
imp 2059 89
imp 2047 2060
imp 2061 89
imp 2062 89
imp 1500 2063
imp 2064 89
imp 2065 89
imp 2028 2066
imp 2067 89
imp 2068 89
all 2069
imp 2070 89
imp 2022 2071
imp 2022 89
imp 2073 1223
imp 2074 89
imp 2072 2075
imp 2076 89
+ 464 1
= 2078 1288
imp 2079 89
all 2080
imp 2081 89
+ 1293 382
= 17 2083
imp 2084 89
all 2085
imp 2086 89
imp 2087 89
imp 2082 2088
imp 2089 89
imp 2090 89
imp 1285 2091
imp 2092 89
imp 2093 89
imp 377 2094
imp 2095 89
imp 2096 89
all 2097
imp 2098 89
imp 2099 89
all 2100
imp 2101 89
+ 1286 1
= 2103 1799
imp 2104 89
all 2105
imp 2106 89
+ 1804 469
= 17 2108
imp 2109 89
all 2110
imp 2111 89
imp 2112 89
imp 2107 2113
imp 2114 89
imp 2115 89
imp 1795 2116
imp 2117 89
imp 2118 89
imp 377 2119
imp 2120 89
imp 2121 89
all 2122
imp 2123 89
imp 2124 89
all 2125
imp 2126 89
= 59 521
imp 2128 89
all 2129
imp 2130 89
= 1 469
imp 1705 2132
imp 2131 2133
all 2134
imp 2135 89
imp 2051 2136
imp 2137 89
+ 521 1
= 2139 51
imp 2140 89
all 2141
imp 2142 89
imp 2143 1405
= 245 0
imp 2145 1405
= 64 382
imp 2147 89
imp 1972 2148
imp 2149 89
imp 2150 89
all 2151
imp 2152 89
= 362 521
imp 2154 89
all 2155
imp 2156 89
imp 2145 89
* 521 1
= 2159 5
imp 2160 89
all 2161
imp 2162 89
imp 2163 89
imp 2158 2164
imp 2157 2165
imp 2166 89
imp 2153 2167
imp 2168 89
imp 2169 89
imp 2146 2170
imp 2171 89
imp 2172 89
imp 2144 2173
imp 2174 89
imp 2175 89
all 2176
imp 2177 89
imp 2138 2178
imp 2138 89
imp 2180 196
imp 2181 89
imp 2179 2182
imp 2183 89
= 1 245
imp 2184 2185
imp 2127 2186
= 59 991
imp 2188 89
all 2189
imp 2190 89
= 1 521
imp 1705 2192
imp 2191 2193
all 2194
imp 2195 89
imp 2157 2196
imp 2197 89
+ 991 1
= 2199 51
imp 2200 89
all 2201
imp 2202 89
imp 2203 1405
v n14
* 5 2205
s 2206
+ 2207 1
= 2208 388
imp 2209 89
all 2210
imp 2211 89
+ 393 2206
= 132 2213
imp 2214 89
all 2215
imp 2216 89
imp 2217 89
imp 2212 2218
imp 2219 89
imp 312 2220
imp 520 2221
all 2222
all 2223
imp 2224 556
imp 2225 89
imp 2226 89
imp 377 2227
imp 2228 89
imp 2229 89
all 2230
imp 2231 89
imp 2232 89
all 2233
imp 2234 89
imp 2235 1408
imp 2236 89
imp 2237 89
all 2238
imp 2239 89
= 362 991
imp 2241 89
all 2242
imp 2243 89
* 991 1
= 2245 5
imp 2246 89
all 2247
imp 2248 89
imp 2249 89
imp 1224 2250
imp 2244 2251
imp 2252 89
imp 2240 2253
imp 2254 89
imp 2255 89
imp 1407 2256
imp 2257 89
imp 2258 89
imp 2204 2259
imp 2260 89
imp 2261 89
all 2262
imp 2263 89
imp 2198 2264
imp 2198 89
imp 2266 196
imp 2267 89
imp 2265 2268
imp 2269 89
imp 2270 2016
imp 1903 2271
all 2272
= 59 1239
imp 2274 89
all 2275
imp 2276 89
= 1 991
imp 1705 2278
imp 2277 2279
all 2280
imp 2281 89
imp 2244 2282
imp 2283 89
+ 1239 1
= 2285 51
imp 2286 89
all 2287
imp 2288 89
imp 2289 1405
v n15
* 5 2291
s 2292
+ 2293 1
= 2294 388
imp 2295 89
all 2296
imp 2297 89
+ 393 2292
= 132 2299
imp 2300 89
all 2301
imp 2302 89
imp 2303 89
imp 2298 2304
imp 2305 89
imp 312 2306
imp 520 2307
all 2308
all 2309
imp 2310 556
imp 2311 89
imp 2312 89
imp 377 2313
imp 2314 89
imp 2315 89
all 2316
imp 2317 89
imp 2318 89
all 2319
imp 2320 89
imp 2321 1408
imp 2322 89
imp 2323 89
all 2324
imp 2325 89
= 362 1239
imp 2327 89
all 2328
imp 2329 89
* 1239 1
= 2331 5
imp 2332 89
all 2333
imp 2334 89
imp 2335 89
imp 1224 2336
imp 2330 2337
imp 2338 89
imp 2326 2339
imp 2340 89
imp 2341 89
imp 1407 2342
imp 2343 89
imp 2344 89
imp 2290 2345
imp 2346 89
imp 2347 89
all 2348
imp 2349 89
imp 2284 2350
imp 2284 89
imp 2352 196
imp 2353 89
imp 2351 2354
imp 2355 89
imp 2356 1612
imp 1961 2357
all 2358
all 2359
imp 2138 2360
spec 1763 245 1977
spec 2361 132 2362
mp 2022 2363 1977
spec 2273 117 2364
spec 2187 17 2365
mp 2102 2366 1977
mp 2077 2367 1977
subst 2011 17 132 2368 1977
mp 1788 1981 2369
mp 1313 2370 1977
intro 2371
intro 2372
intro 2373
intro 2374
gen 2375
gen 2376
gen 2377
gen 2378
intro 2379
gen 2380
gen 2381
intro 2382
= 1796 1175
imp 2384 89
all 2385
imp 2386 89
+ 1180 245
= 17 2388
imp 2389 89
all 2390
imp 2391 89
imp 2392 89
imp 2387 2393
imp 2394 89
imp 2395 89
imp 1173 2396
imp 2397 89
imp 2398 89
imp 377 2399
imp 2400 89
imp 2401 89
all 2402
imp 2403 89
imp 2404 89
all 2405
imp 2406 89
imp 1576 1714
imp 2408 89
imp 2409 89
all 2410
imp 2411 89
imp 1377 1588
imp 1542 2413
imp 2414 89
imp 2412 2415
imp 2416 89
imp 2417 89
imp 1712 2418
imp 2419 89
imp 2420 89
imp 1561 2421
imp 2422 89
imp 2423 89
all 2424
imp 2425 89
= 1 117
imp 2426 2427
imp 2407 2428
imp 2027 1405
imp 520 1872
all 2431
all 2432
imp 2433 556
imp 2434 89
imp 2435 89
imp 377 2436
imp 2437 89
imp 2438 89
all 2439
imp 2440 89
imp 2441 89
all 2442
imp 2443 89
imp 2444 1408
imp 2445 89
imp 2446 89
all 2447
imp 2448 89
imp 1224 2057
imp 2051 2450
imp 2451 89
imp 2449 2452
imp 2453 89
imp 2454 89
imp 1407 2455
imp 2456 89
imp 2457 89
imp 2430 2458
imp 2459 89
imp 2460 89
all 2461
imp 2462 89
imp 2463 1745
imp 1788 2464
all 2465
imp 1565 592
imp 2467 89
imp 2468 89
imp 377 2469
imp 2470 89
imp 2471 89
all 2472
imp 2473 89
imp 2474 89
all 2475
imp 2476 89
imp 1972 1408
imp 2478 89
imp 2479 89
all 2480
imp 2481 89
imp 1224 2164
imp 2157 2483
imp 2484 89
imp 2482 2485
imp 2486 89
imp 2487 89
imp 1407 2488
imp 2489 89
imp 2490 89
imp 2144 2491
imp 2492 89
imp 2493 89
all 2494
imp 2495 89
imp 2496 1612
imp 2477 2497
all 2498
all 2499
imp 1238 2500
spec 1703 117 1977
spec 2501 17 2502
mp 1417 1977 1977
intro 2504
intro 2505
mp 1750 1977 2506
intro 2507
dne 2508
mp 1417 2503 2509
spec 2466 5 2510
spec 2429 1 2511
mp 603 2512 1977
= 59 382
imp 2514 89
all 2515
imp 2516 89
imp 1705 2185
imp 2517 2518
all 2519
imp 2520 89
imp 1238 2521
imp 2522 89
imp 2523 2426
imp 2523 89
imp 2525 196
imp 2526 89
imp 2524 2527
imp 2528 89
imp 2529 2426
imp 2523 2530
imp 567 1578
imp 2532 89
imp 2533 89
all 2534
imp 2535 89
imp 1543 1472
imp 1470 2537
imp 2538 89
imp 2536 2539
imp 2540 89
imp 2541 89
imp 1562 2542
imp 2543 89
imp 2544 89
imp 1457 2545
imp 2546 89
imp 2547 89
all 2548
imp 2549 89
imp 1711 2550
imp 2551 1737
imp 2552 89
imp 2553 2550
imp 1711 2554
all 2555
spec 1743 5 1977
spec 2556 117 2557
spec 2531 1 2558
mp 1751 2559 1977
mp 1757 2560 1977
mp 1697 2513 2561
intro 2562
intro 2563
gen 2564
gen 2565
intro 2566
gen 2567
gen 2568
mp 1764 2383 2569
intro 2570
mp 1734 1977 1977
intro 2572
intro 2573
mp 1738 1977 2574
intro 2575
dne 2576
mp 1711 2577 1977
intro 2578
intro 2579
gen 2580
gen 2581
gen 2582
mp 1744 2571 2583
intro 2584
imp 1404 1223
imp 1405 1223
imp 1173 1357
imp 2588 89
imp 2589 89
imp 377 2590
imp 2591 89
imp 2592 89
all 2593
imp 2594 89
imp 2595 89
all 2596
imp 2597 89
= 52 17
imp 2599 89
imp 2598 2600
imp 2601 89
imp 2602 89
all 2603
imp 2604 89
imp 1405 89
= 1418 51
imp 2607 89
all 2608
imp 2609 89
imp 2610 89
imp 2606 2611
imp 1417 2612
imp 2613 89
imp 2605 2614
imp 2615 89
imp 2616 89
imp 2587 2617
imp 2618 89
imp 2619 89
imp 2586 2620
imp 2621 89
imp 1338 1340
imp 1223 1340
imp 1313 1408
imp 2625 89
imp 2626 89
all 2627
imp 2628 89
imp 2629 1686
imp 2630 89
imp 2631 89
imp 2624 2632
imp 2633 89
imp 2634 89
imp 2623 2635
imp 2636 89
imp 2444 1578
imp 2638 89
imp 2639 89
all 2640
imp 2641 89
imp 2642 2060
imp 2643 89
imp 2644 89
imp 1562 2645
imp 2646 89
imp 2647 89
imp 2430 2648
imp 2649 89
imp 2650 89
all 2651
imp 2652 89
imp 2653 1745
all 2654
imp 2637 2655
imp 2178 1612
all 2657
imp 2423 2658
all 2659
imp 2235 1578
imp 2661 89
imp 2662 89
all 2663
imp 2664 89
imp 1543 2250
imp 2244 2666
imp 2667 89
imp 2665 2668
imp 2669 89
imp 2670 89
imp 1562 2671
imp 2672 89
imp 2673 89
imp 2204 2674
imp 2675 89
imp 2676 89
all 2677
imp 2678 89
imp 2679 1612
all 2680
imp 2460 2681
all 2682
all 2683
spec 1618 117 1977
spec 2684 5 2685
spec 2660 17 2686
spec 2656 51 2687
imp 196 1340
imp 1313 1647
imp 2690 89
imp 2691 89
all 2692
imp 2693 89
= 1273 51
imp 2695 89
all 2696
imp 2697 89
imp 2698 89
imp 197 2699
imp 1238 2700
imp 2701 89
imp 2694 2702
imp 2703 89
imp 2704 89
imp 2689 2705
imp 2706 89
imp 2707 89
imp 2623 2708
imp 2709 89
imp 2598 2710
imp 1238 2711
imp 952 1255
all 2713
all 2714
imp 2715 1029
imp 2716 89
imp 2717 89
imp 377 2718
imp 2719 89
imp 2720 89
all 2721
imp 2722 89
imp 2723 89
all 2724
imp 2725 89
imp 1576 1647
imp 2727 89
imp 2728 89
all 2729
imp 2730 89
= 1544 51
imp 2732 89
all 2733
imp 2734 89
imp 2735 89
imp 197 2736
imp 1542 2737
imp 2738 89
imp 2731 2739
imp 2740 89
imp 2741 89
imp 1645 2742
imp 2743 89
imp 2744 89
imp 1561 2745
imp 2746 89
imp 2726 2747
imp 1542 2748
all 2749
spec 1672 117 1977
spec 2750 17 2751
spec 2712 5 2752
mp 1417 2753 1977
mp 603 2754 1977
mp 2622 2688 2755
spec 2428 1 2756
mp 1697 2757 1977
intro 2758
intro 2759
gen 2760
gen 2761
intro 2762
gen 2763
gen 2764
mp 1704 2585 2765
intro 2766
= 362 51
imp 2768 89
all 2769
imp 2770 89
spec 186 51 1977
= 362 5
imp 2773 89
all 2774
imp 2775 89
imp 905 2776
imp 1417 2777
imp 113 2776
imp 1677 2779
all 2780
spec 130 361 1977
spec 2781 17 2782
spec 2778 51 2783
mp 1470 2784 1977
mp 1456 2785 1977
mp 2771 2772 2786
intro 2787
dne 2788
intro 2789
mp 1457 1977 2790
= 0 1
imp 2792 89
imp 649 2793
spec 194 0 1977
spec 2794 1 2795
imp 567 649
imp 1119 649
all 2798
spec 1623 17 1977
= 435 361
imp 2801 89
all 2802
imp 2803 89
imp 2776 649
imp 2804 2805
imp 113 649
imp 645 2807
all 2808
spec 130 51 1977
spec 2809 361 2810
spec 2806 17 2811
spec 107 51 1977
mp 2804 2812 2813
mp 1470 2814 1977
mp 839 2800 2815
spec 2799 5 2816
spec 2797 1 2817
mp 1040 2818 1977
mp 649 2796 2819
= 1 5
refl 1
law 2822
subst 2821 1 0 1977 2823
mp 2792 2820 2824
intro 2825
mp 196 2826 1977
intro 2827
dne 2828
intro 2829
mp 1645 1977 2830
imp 53 89
imp 1040 2832
imp 2833 89
spec 1650 1 1977
mp 1040 1977 1977
spec 53 1 1977
mp 53 2836 2837
intro 2838
mp 2834 2835 2839
intro 2840
mp 1652 1977 2841
= 17 51
= 51 17
= 51 1
imp 2845 89
imp 2776 2846
spec 194 51 1977
spec 2847 17 2848
mp 1470 2849 1977
refl 17
law 2851
subst 2427 17 51 1977 2852
mp 2844 2850 2853
intro 2854
spec 1643 17 1977
mp 1656 2856 1977
mp 2843 2855 2857
intro 2858
intro 2859
intro 2860
mp 1659 2842 2861
intro 2862
mp 1662 2831 2863
intro 2864
mp 1665 2791 2865
intro 2866
intro 2867
intro 2868
gen 2869
gen 2870
gen 2871
mp 1673 2767 2872
intro 2873
spec 1637 1 1977
spec 1636 51 2875
mp 1642 2876 1977
spec 92 1 1977
mp 92 2877 2878
intro 2879
gen 2880
mp 1644 2874 2881
intro 2882
imp 684 1849
imp 126 2884
spec 219 5 1977
spec 2885 1 2886
imp 197 126
imp 1084 2888
spec 1627 5 1977
spec 2889 1 2890
mp 1080 2891 1977
mp 197 2892 1977
mp 113 2887 2893
spec 1627 1 1977
spec 1626 5 2895
mp 688 2896 1977
mp 2606 2897 1977
mp 209 2894 2898
mp 109 1977 2899
intro 2900
refl 5
law 2902
subst 1612 5 0 1977 2903
subst 109 0 5 2904 1977
intro 2905
= 48 17
imp 2907 89
all 2908
imp 2909 89
spec 1633 5 1977
subst 777 1 0 1977 1977
mp 2910 2911 2912
mp 1405 2906 2913
subst 2821 1 5 2914 2823
mp 109 1977 2915
intro 2916
mp 197 2901 2917
intro 2918
dne 2919
mp 109 1977 2920
intro 2921
subst 1849 0 1 2824 1977
intro 2923
spec 1633 1 1977
subst 688 5 0 1977 1977
mp 1632 2925 2926
mp 196 2924 2927
mp 109 1977 2928
intro 2929
mp 2606 2922 2930
intro 2931
dne 2932
intro 2933
intro 2934
gen 2935
gen 2936
mp 1638 2883 2937
intro 2938
spec 49 1 1977
* 0 5
= 1 2941
refl 48
law 2943
subst 2942 48 5 1977 2944
subst 1849 48 0 2940 2945
mp 1405 1977 2946
intro 2947
gen 2948
mp 1631 1977 2949
intro 2950
dne 2951
intro 2952
gen 2953
mp 1634 2939 2954
intro 2955
+ 153 1
= 2957 17
imp 2958 89
all 2959
imp 2960 89
= 118 153
imp 2962 89
all 2963
imp 2964 89
= 133 151
imp 2966 89
all 2967
imp 2968 89
= 152 5
imp 2970 89
all 2971
imp 2972 89
imp 2973 905
imp 2969 2974
= 1334 17
imp 2976 89
all 2977
imp 2978 89
= 1334 5
imp 2980 89
all 2981
imp 2982 89
imp 113 2983
imp 2979 2984
all 2985
spec 130 17 1977
spec 2986 70 2987
spec 2975 5 2988
* 132 5
= 133 2990
imp 2991 89
all 2992
imp 2993 89
imp 649 2994
spec 679 17 1977
spec 2995 1 2996
imp 2793 649
imp 102 2998
spec 215 0 1977
spec 2999 1 3000
spec 102 1 1977
mp 102 3001 3002
refl 0
law 3004
subst 196 0 1 1977 3005
mp 196 1977 3006
intro 3007
mp 2793 3003 3008
mp 649 2997 3009
mp 2965 2989 3010
= 153 1
imp 3012 2973
spec 115 70 1977
spec 3013 5 3014
mp 1077 3015 1977
mp 2961 3011 3016
intro 3017
* 17 0
mul0 17
law 3020
= 153 658
refl 70
law 3023
subst 3022 1 0 1977 3024
subst 3012 3019 0 3021 3025
= 1 153
subst 3027 70 5 1977 3024
subst 1849 70 0 3026 3028
mp 1405 1977 3029
intro 3030
mp 197 3018 3031
mp 122 1977 3032
intro 3033
gen 3034
mp 1079 1977 3035
intro 3036
dne 3037
intro 3038
intro 3039
gen 3040
gen 3041
mp 1628 2956 3042
intro 3043
imp 516 649
all 3045
imp 1621 3046
all 3047
imp 430 649
all 3049
ind 1621
imp 381 485
all 3052
all 3053
imp 3054 419
imp 3055 89
imp 3056 89
imp 377 3057
imp 3058 89
imp 3059 89
all 3060
imp 3061 89
imp 3062 89
all 3063
imp 3064 89
imp 3065 431
spec 433 5 1977
spec 3066 1 3067
mp 430 3068 1977
subst 2821 1 51 3069 2823
spec 97 51 1977
subst 649 51 1 3070 3071
intro 3072
gen 3073
mp 3050 3051 3074
= 174 1286
imp 3076 89
all 3077
imp 3078 89
imp 3079 537
all 3080
all 3081
s 246
* 3083 5
s 3084
= 406 3085
imp 3086 89
all 3087
imp 3088 89
* 1 3085
+ 3090 117
= 17 3091
imp 3092 89
all 3093
imp 3094 89
imp 3095 89
imp 3089 3096
imp 3097 89
imp 3098 89
imp 3082 3099
imp 3100 89
imp 3101 89
imp 377 3102
imp 3103 89
imp 3104 89
all 3105
imp 3106 89
imp 3107 89
all 3108
imp 3109 89
* 1 132
= 5 3111
imp 3112 89
imp 2598 3113
imp 3114 89
imp 3115 89
all 3116
imp 3117 89
imp 3110 3118
imp 468 1105
all 3120
all 3121
imp 3122 505
imp 3123 89
imp 3124 89
imp 377 3125
imp 3126 89
imp 3127 89
all 3128
imp 3129 89
imp 3130 89
all 3131
imp 3132 89
* 1 245
= 5 3134
imp 3135 89
imp 1269 3136
imp 3137 89
imp 3138 89
all 3139
imp 3140 89
imp 3133 3141
all 3142
spec 578 17 1977
spec 3143 5 3144
spec 3119 1 3145
mp 516 3146 1977
mp 569 1977 1977
intro 3148
intro 3149
mp 571 1977 3150
intro 3151
dne 3152
subst 1612 5 568 3153 2903
spec 656 1 1977
spec 655 117 3155
imp 2598 649
spec 3157 1 1977
mp 567 1977 1977
intro 3159
intro 3160
mp 571 1977 3161
intro 3162
dne 3163
mp 567 3158 3164
mp 649 3156 3165
mp 725 3166 1977
subst 649 568 5 3154 3167
mp 645 1977 3168
intro 3169
gen 3170
mp 574 3147 3171
intro 3172
dne 3173
intro 3174
gen 3175
intro 3176
gen 3177
mp 3048 3075 3178
intro 3179
gen 3180
mp 1624 3044 3181
intro 3182
= 5 117
imp 2027 1223
imp 2145 1223
imp 1170 1872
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
= 1369 382
imp 3201 89
imp 3200 3202
imp 3203 89
imp 3204 89
all 3205
imp 3206 89
= 2052 17
imp 3208 89
all 3209
imp 3210 89
imp 3211 89
imp 2158 3212
imp 2051 3213
imp 3214 89
imp 3207 3215
imp 3216 89
imp 3217 89
imp 3186 3218
imp 3219 89
imp 3220 89
imp 3185 3221
imp 3222 89
imp 2027 1499
imp 2145 1499
imp 1792 1872
all 3226
all 3227
imp 3228 1837
imp 3229 89
imp 3230 89
imp 377 3231
imp 3232 89
imp 3233 89
all 3234
imp 3235 89
imp 3236 89
all 3237
imp 3238 89
imp 3239 2148
imp 3240 89
imp 3241 89
all 3242
imp 3243 89
imp 2158 2057
imp 2051 3245
imp 3246 89
imp 3244 3247
imp 3248 89
imp 3249 89
imp 3225 3250
imp 3251 89
imp 3252 89
imp 3224 3253
imp 3254 89
= 17 132
imp 3255 3256
imp 3223 3257
imp 2143 1340
= 382 0
imp 3260 1340
imp 1282 1947
all 3262
all 3263
imp 3264 1302
imp 3265 89
imp 3266 89
imp 377 3267
imp 3268 89
imp 3269 89
all 3270
imp 3271 89
imp 3272 89
all 3273
imp 3274 89
= 568 469
imp 3276 89
imp 3275 3277
imp 3278 89
imp 3279 89
all 3280
imp 3281 89
imp 3260 89
= 2159 117
imp 3284 89
all 3285
imp 3286 89
imp 3287 89
imp 3283 3288
imp 2157 3289
imp 3290 89
imp 3282 3291
imp 3292 89
imp 3293 89
imp 3261 3294
imp 3295 89
imp 3296 89
imp 3259 3297
imp 3298 89
imp 3260 1405
= 64 469
imp 3301 89
imp 1972 3302
imp 3303 89
imp 3304 89
all 3305
imp 3306 89
imp 3283 2164
imp 2157 3308
imp 3309 89
imp 3307 3310
imp 3311 89
imp 3312 89
imp 3300 3313
imp 3314 89
imp 3315 89
imp 2144 3316
imp 3317 89
imp 3318 1600
imp 3299 3319
all 3320
imp 2203 1499
= 469 0
imp 3323 1499
imp 1792 2221
all 3325
all 3326
imp 3327 1837
imp 3328 89
imp 3329 89
imp 377 3330
imp 3331 89
imp 3332 89
all 3333
imp 3334 89
imp 3335 89
all 3336
imp 3337 89
= 568 521
imp 3339 89
imp 3338 3340
imp 3341 89
imp 3342 89
all 3343
imp 3344 89
imp 3323 89
= 2245 117
imp 3347 89
all 3348
imp 3349 89
imp 3350 89
imp 3346 3351
imp 2244 3352
imp 3353 89
imp 3345 3354
imp 3355 89
imp 3356 89
imp 3324 3357
imp 3358 89
imp 3359 89
imp 3322 3360
imp 3361 89
imp 3323 1405
= 64 521
imp 3364 89
imp 2235 3365
imp 3366 89
imp 3367 89
all 3368
imp 3369 89
imp 3346 2250
imp 2244 3371
imp 3372 89
imp 3370 3373
imp 3374 89
imp 3375 89
imp 3363 3376
imp 3377 89
imp 3378 89
imp 2204 3379
imp 3380 89
= 132 5
imp 3381 3382
imp 3362 3383
all 3384
all 3385
imp 2289 1340
= 521 0
imp 3388 1340
imp 1282 2307
all 3390
all 3391
imp 3392 1302
imp 3393 89
imp 3394 89
imp 377 3395
imp 3396 89
imp 3397 89
all 3398
imp 3399 89
imp 3400 89
all 3401
imp 3402 89
= 568 991
imp 3404 89
imp 3403 3405
imp 3406 89
imp 3407 89
all 3408
imp 3409 89
imp 3388 89
= 2331 117
imp 3412 89
all 3413
imp 3414 89
imp 3415 89
imp 3411 3416
imp 2330 3417
imp 3418 89
imp 3410 3419
imp 3420 89
imp 3421 89
imp 3389 3422
imp 3423 89
imp 3424 89
imp 3387 3425
imp 3426 89
imp 3388 1405
= 64 991
imp 3429 89
imp 2321 3430
imp 3431 89
imp 3432 89
all 3433
imp 3434 89
imp 3411 2336
imp 2330 3436
imp 3437 89
imp 3435 3438
imp 3439 89
imp 3440 89
imp 3428 3441
imp 3442 89
imp 3443 89
imp 2290 3444
imp 3445 89
imp 3446 1600
imp 3427 3447
all 3448
all 3449
all 3450
+ 1501 1
= 3452 51
imp 3453 89
all 3454
imp 3455 89
imp 3456 1340
v n16
* 5 3458
s 3459
+ 3460 1
= 3461 388
imp 3462 89
all 3463
imp 3464 89
+ 393 3459
= 132 3466
imp 3467 89
all 3468
imp 3469 89
imp 3470 89
imp 3465 3471
imp 3472 89
imp 312 3473
imp 1282 3474
all 3475
all 3476
imp 3477 1302
imp 3478 89
imp 3479 89
imp 377 3480
imp 3481 89
imp 3482 89
all 3483
imp 3484 89
imp 3485 89
all 3486
imp 3487 89
imp 3488 1533
imp 3489 89
imp 3490 89
all 3491
imp 3492 89
= 362 1501
imp 3494 89
all 3495
imp 3496 89
* 1501 1
= 3498 117
imp 3499 89
all 3500
imp 3501 89
imp 3502 89
imp 1543 3503
imp 3497 3504
imp 3505 89
imp 3493 3506
imp 3507 89
imp 3508 89
imp 1500 3509
imp 3510 89
imp 3511 89
imp 3457 3512
imp 3513 89
imp 3456 1405
imp 520 3474
all 3516
all 3517
imp 3518 556
imp 3519 89
imp 3520 89
imp 377 3521
imp 3522 89
imp 3523 89
all 3524
imp 3525 89
imp 3526 89
all 3527
imp 3528 89
imp 3529 1578
imp 3530 89
imp 3531 89
all 3532
imp 3533 89
= 3498 5
imp 3535 89
all 3536
imp 3537 89
imp 3538 89
imp 1543 3539
imp 3497 3540
imp 3541 89
imp 3534 3542
imp 3543 89
imp 3544 89
imp 1562 3545
imp 3546 89
imp 3547 89
imp 3515 3548
imp 3549 89
imp 3550 1600
imp 3514 3551
all 3552
all 3553
all 3554
all 3555
spec 1607 245 1977
spec 3556 132 3557
spec 3451 5 3558
spec 3386 1 3559
spec 3321 117 3560
spec 3258 17 3561
mp 1599 3562 1977
mp 1560 3563 1977
mp 3184 1977 3564
intro 3565
gen 3566
mp 1610 1977 3567
intro 3568
dne 3569
intro 3570
gen 3571
intro 3572
gen 3573
gen 3574
gen 3575
gen 3576
mp 1619 3183 3577
intro 3578
imp 1497 89
= 25 132
imp 3581 89
all 3582
imp 3583 89
= 8 245
imp 3585 89
all 3586
imp 3587 89
= 132 1
imp 3588 3589
imp 2983 3590
spec 219 117 1977
spec 3591 5 3592
imp 1531 2517
all 3594
imp 3595 1319
imp 1319 3595
imp 3597 89
imp 3596 3598
imp 1576 1577
all 3600
imp 3200 2147
all 3602
imp 3239 2015
all 3604
= 1334 117
imp 3606 89
all 3607
imp 3608 89
imp 3605 3609
imp 3609 3605
imp 3611 89
imp 3610 3612
imp 3613 89
imp 2057 3614
imp 3603 3615
imp 2158 3616
imp 2051 3617
imp 1972 3301
all 3619
imp 1855 1947
all 3621
all 3622
imp 3623 1916
imp 3624 89
imp 3625 89
imp 377 3626
imp 3627 89
imp 3628 89
all 3629
imp 3630 89
imp 3631 89
all 3632
imp 3633 89
imp 3634 2131
all 3635
= 1493 17
imp 3637 89
all 3638
imp 3639 89
imp 3636 3640
imp 3640 3636
imp 3642 89
imp 3641 3643
imp 3644 89
imp 2164 3645
imp 3620 3646
imp 3283 3647
imp 2157 3648
all 3649
imp 2235 1270
all 3651
= 174 1856
imp 3653 89
all 3654
imp 3655 89
imp 3656 2221
all 3657
all 3658
s 1239
* 3660 5
s 3661
= 406 3662
imp 3663 89
all 3664
imp 3665 89
* 1 3662
+ 3667 117
= 17 3668
imp 3669 89
all 3670
imp 3671 89
imp 3672 89
imp 3666 3673
imp 3674 89
imp 3675 89
imp 3659 3676
imp 3677 89
imp 3678 89
imp 377 3679
imp 3680 89
imp 3681 89
all 3682
imp 3683 89
imp 3684 89
all 3685
imp 3686 89
imp 3687 843
all 3688
= 2023 17
imp 3690 89
all 3691
imp 3692 89
imp 3689 3693
imp 3693 3689
imp 3695 89
imp 3694 3696
imp 3697 89
imp 2250 3698
imp 3652 3699
imp 1224 3700
imp 2244 3701
all 3702
all 3703
imp 2321 1270
all 3705
imp 3403 843
all 3707
imp 3708 1319
imp 1319 3708
imp 3710 89
imp 3709 3711
imp 3712 89
imp 2336 3713
imp 3706 3714
imp 1224 3715
imp 2330 3716
all 3717
all 3718
all 3719
spec 1332 245 1977
spec 3720 117 3721
spec 3704 132 3722
spec 3650 5 3723
spec 3618 1 3724
= 2023 5
imp 3726 89
all 3727
imp 3728 89
imp 3729 89
= 7 469
imp 3731 89
all 3732
imp 3733 89
imp 3730 3734
spec 241 245 1977
spec 3735 51 3736
mp 3580 3737 1977
mp 1542 3725 3738
mp 1543 3739 1977
imp 3200 2148
imp 3741 89
imp 3742 89
all 3743
imp 3744 89
imp 3745 3247
imp 3746 89
imp 3747 89
imp 3186 3748
imp 3749 89
imp 3750 89
imp 3185 3751
imp 3752 89
imp 3753 3603
imp 3318 3620
all 3755
imp 2261 3652
all 3757
all 3758
spec 1439 245 1977
spec 3759 132 3760
spec 3756 5 3761
spec 3754 1 3762
mp 1599 3763 1977
mp 3601 3740 3764
imp 3753 3246
imp 3318 3309
all 3767
imp 2261 2252
all 3769
all 3770
spec 1444 245 1977
spec 3771 132 3772
spec 3768 5 3773
spec 3766 1 3774
mp 1599 3775 1977
mp 1542 3776 3738
mp 1543 3777 1977
mp 1588 3765 3778
mp 3596 1977 1977
intro 3780
intro 3781
mp 3599 3779 3782
intro 3783
dne 3784
imp 3255 3605
imp 1972 2131
all 3787
imp 3318 3788
all 3789
imp 2235 843
all 3791
imp 2261 3792
all 3793
all 3794
spec 1451 245 1977
spec 3795 132 3796
spec 3790 117 3797
spec 3786 17 3798
mp 1560 3799 1977
mp 3595 3785 3800
mp 1319 3593 3801
imp 1576 2517
all 3803
imp 3804 3584
imp 3584 3804
imp 3806 89
imp 3805 3807
imp 1531 1532
all 3809
imp 3239 2147
all 3811
imp 3200 2015
all 3813
= 118 245
imp 3815 89
all 3816
imp 3817 89
imp 3814 3818
imp 3818 3814
imp 3820 89
imp 3819 3821
imp 3822 89
imp 2057 3823
imp 3812 3824
imp 2158 3825
imp 2051 3826
imp 3275 2131
all 3828
imp 3829 1319
imp 1319 3829
imp 3831 89
imp 3830 3832
imp 3833 89
imp 2164 3834
imp 3620 3835
imp 3283 3836
imp 2157 3837
all 3838
imp 3338 843
all 3840
imp 3841 2979
imp 2979 3841
imp 3843 89
imp 3842 3844
imp 3845 89
imp 2250 3846
imp 3652 3847
imp 1224 3848
imp 2244 3849
all 3850
all 3851
spec 3720 5 3721
spec 3852 132 3853
spec 3839 117 3854
spec 3827 17 3855
mp 1542 3856 3738
mp 1543 3857 1977
imp 3255 3812
spec 3756 117 3761
spec 3859 17 3860
mp 1560 3861 1977
mp 3810 3858 3862
imp 3255 3246
spec 3768 117 3773
spec 3864 17 3865
mp 1560 3866 1977
mp 1542 3867 3738
mp 1543 3868 1977
mp 1549 3863 3869
mp 3805 1977 1977
intro 3871
intro 3872
mp 3808 3870 3873
intro 3874
dne 3875
imp 3753 3814
spec 3790 5 3797
spec 3877 1 3878
mp 1599 3879 1977
mp 3804 3876 3880
mp 3584 3802 3881
mp 1600 1977 3882
intro 3883
imp 1576 1461
imp 3885 89
imp 3886 89
all 3887
imp 3888 89
imp 1471 1588
imp 1542 3890
imp 3891 89
imp 3889 3892
imp 3893 89
imp 3894 89
imp 1459 3895
imp 3896 89
imp 3897 89
imp 1561 3898
imp 3899 89
imp 1458 1223
imp 3200 1461
imp 3902 89
imp 3903 89
all 3904
imp 3905 89
imp 1471 2057
imp 2051 3907
imp 3908 89
imp 3906 3909
imp 3910 89
imp 3911 89
imp 3901 3912
imp 3913 89
imp 3914 89
imp 3185 3915
imp 3916 89
imp 3917 1223
imp 1972 1461
imp 3919 89
imp 3920 89
all 3921
imp 3922 89
imp 1471 2164
imp 2157 3924
imp 3925 89
imp 3923 3926
imp 3927 89
imp 3928 89
imp 1459 3929
imp 3930 89
imp 3931 89
imp 2144 3932
imp 3933 89
imp 3934 1405
all 3935
spec 1486 245 1977
spec 3936 5 3937
spec 3918 1 3938
imp 196 1223
= 1369 5
imp 3941 89
imp 3200 3942
imp 3943 89
imp 3944 89
all 3945
imp 3946 89
imp 197 3212
imp 2051 3948
imp 3949 89
imp 3947 3950
imp 3951 89
imp 3952 89
imp 3940 3953
imp 3954 89
imp 3955 89
imp 3185 3956
imp 3957 89
subst 3958 132 0 1977 1977
mp 3900 3939 3959
subst 1612 5 0 3960 2903
imp 1458 1340
= 568 0
imp 3963 89
imp 1531 3964
imp 3965 89
imp 3966 89
all 3967
imp 3968 89
imp 1471 1549
imp 1542 3970
imp 3971 89
imp 3969 3972
imp 3973 89
imp 3974 89
imp 3962 3975
imp 3976 89
imp 3977 89
imp 1498 3978
imp 3979 89
imp 1458 1499
imp 3239 1461
imp 3982 89
imp 3983 89
all 3984
imp 3985 89
imp 3986 3909
imp 3987 89
imp 3988 89
imp 3981 3989
imp 3990 89
imp 3991 89
imp 3224 3992
imp 3993 89
imp 3994 1499
spec 3936 117 3937
spec 3995 17 3996
imp 196 1499
= 3111 5
imp 3999 89
imp 3239 4000
imp 4001 89
imp 4002 89
all 4003
imp 4004 89
= 2052 132
imp 4006 89
all 4007
imp 4008 89
imp 4009 89
imp 197 4010
imp 2051 4011
imp 4012 89
imp 4005 4013
imp 4014 89
imp 4015 89
imp 3998 4016
imp 4017 89
imp 4018 89
imp 3224 4019
imp 4020 89
subst 4021 132 0 1977 1977
mp 3980 3997 4022
subst 3589 0 5 3961 4023
mp 1600 1977 4024
intro 4025
mp 1543 3884 4026
intro 4027
dne 4028
mp 1600 1977 4029
intro 4030
imp 3753 3185
imp 3318 2144
all 4033
imp 2261 2204
all 4035
all 4036
spec 1491 245 1977
spec 4037 132 4038
spec 4034 5 4039
spec 4032 1 4040
mp 1599 4041 1977
mp 1497 4042 1977
subst 1612 5 0 4043 2903
imp 3255 3224
spec 4034 117 4039
spec 4045 17 4046
mp 1560 4047 1977
mp 1497 4048 1977
subst 3589 0 5 4044 4049
mp 1600 1977 4050
intro 4051
mp 3580 4031 4052
intro 4053
dne 4054
intro 4055
intro 4056
gen 4057
gen 4058
gen 4059
gen 4060
gen 4061
gen 4062
mp 1608 3579 4063
intro 4064
mp 1404 1977 1977
intro 4066
mp 1425 1977 1977
intro 4068
intro 4069
mp 1427 1977 4070
intro 4071
dne 4072
mp 1425 4067 4073
intro 4074
mp 1413 1977 1977
intro 4076
intro 4077
mp 1427 1977 4078
intro 4079
dne 4080
mp 1413 4075 4081
intro 4082
mp 1428 1977 1977
intro 4084
intro 4085
mp 1430 1977 4086
intro 4087
dne 4088
mp 1428 4083 4089
intro 4090
mp 1407 1977 1977
intro 4092
intro 4093
mp 1430 1977 4094
intro 4095
dne 4096
mp 1407 4091 4097
intro 4098
mp 1431 1977 1977
intro 4100
intro 4101
mp 1433 1977 4102
intro 4103
dne 4104
mp 1431 4099 4105
intro 4106
mp 1406 1977 1977
intro 4108
intro 4109
mp 1433 1977 4110
intro 4111
dne 4112
mp 1406 4107 4113
intro 4114
mp 1434 4115 1977
intro 4116
intro 4117
gen 4118
gen 4119
gen 4120
gen 4121
mp 1492 4065 4122
intro 4123
mp 1458 1977 3005
intro 4125
mp 1474 1977 1977
intro 4127
intro 4128
mp 1476 1977 4129
intro 4130
dne 4131
mp 1474 4126 4132
intro 4133
mp 1466 1977 1977
intro 4135
intro 4136
mp 1476 1977 4137
intro 4138
dne 4139
mp 1466 4134 4140
intro 4141
mp 1477 1977 1977
intro 4143
intro 4144
mp 1479 1977 4145
intro 4146
dne 4147
mp 1477 4142 4148
intro 4149
mp 1459 1977 1977
intro 4151
intro 4152
mp 1479 1977 4153
intro 4154
dne 4155
mp 1459 4150 4156
intro 4157
mp 1480 1977 1977
intro 4159
intro 4160
mp 1482 1977 4161
intro 4162
dne 4163
mp 1480 4158 4164
intro 4165
mp 1457 1977 1977
intro 4167
intro 4168
mp 1482 1977 4169
intro 4170
dne 4171
mp 1457 4166 4172
intro 4173
mp 1483 4174 1977
intro 4175
gen 4176
gen 4177
gen 4178
mp 1487 4124 4179
intro 4180
spec 841 5 1977
imp 1368 1370
imp 1560 4183
imp 3239 3202
imp 4185 89
imp 4186 89
all 4187
imp 4188 89
imp 4189 3215
imp 4190 89
imp 4191 89
imp 3225 4192
imp 4193 89
imp 4194 89
imp 3224 4195
imp 4196 89
imp 1531 1577
imp 4197 4198
all 4199
imp 2143 1223
imp 3260 1223
imp 1170 1947
all 4203
all 4204
imp 4205 1357
imp 4206 89
imp 4207 89
imp 377 4208
imp 4209 89
imp 4210 89
all 4211
imp 4212 89
imp 4213 89
all 4214
imp 4215 89
= 1369 469
imp 4217 89
imp 4216 4218
imp 4219 89
imp 4220 89
all 4221
imp 4222 89
= 2159 17
imp 4224 89
all 4225
imp 4226 89
imp 4227 89
imp 3283 4228
imp 2157 4229
imp 4230 89
imp 4223 4231
imp 4232 89
imp 4233 89
imp 4202 4234
imp 4235 89
imp 4236 89
imp 4201 4237
imp 4238 89
imp 2444 2147
imp 4239 4240
all 4241
all 4242
imp 2203 1223
imp 1170 2221
all 4245
all 4246
imp 4247 1357
imp 4248 89
imp 4249 89
imp 377 4250
imp 4251 89
imp 4252 89
all 4253
imp 4254 89
imp 4255 89
all 4256
imp 4257 89
imp 4258 1371
imp 4259 89
imp 4260 89
all 4261
imp 4262 89
= 2245 17
imp 4264 89
all 4265
imp 4266 89
imp 4267 89
imp 1377 4268
imp 2244 4269
imp 4270 89
imp 4263 4271
imp 4272 89
imp 4273 89
imp 1341 4274
imp 4275 89
imp 4276 89
imp 4244 4277
imp 4278 89
imp 1972 1270
imp 4279 4280
all 4281
all 4282
all 4283
spec 1399 132 1977
spec 4284 117 4285
spec 4243 17 4286
spec 4200 5 4287
spec 4184 1 4288
mp 1393 4289 1977
mp 1214 4290 1977
mp 1270 4182 4291
intro 4292
intro 4293
gen 4294
intro 4295
gen 4296
gen 4297
gen 4298
gen 4299
mp 1452 4181 4300
intro 4301
mp 1224 2504 1977
intro 4303
mp 1425 4304 4073
intro 4305
mp 1413 4306 4081
intro 4307
mp 1428 4308 4089
intro 4309
mp 1407 4310 4097
intro 4311
mp 1431 4312 4105
intro 4313
mp 1406 4314 4113
intro 4315
mp 1434 4316 1977
intro 4317
intro 4318
intro 4319
gen 4320
gen 4321
gen 4322
gen 4323
mp 1445 4302 4324
intro 4325
intro 4291
gen 4327
intro 4328
gen 4329
gen 4330
gen 4331
gen 4332
mp 1440 4326 4333
intro 4334
* 5 17
= 4336 132
imp 1344 1189
imp 4338 89
imp 4339 89
imp 377 4340
imp 4341 89
imp 4342 89
all 4343
imp 4344 89
imp 4345 89
all 4346
imp 4347 89
imp 1520 1777
imp 4349 89
imp 4350 89
imp 377 4351
imp 4352 89
imp 4353 89
all 4354
imp 4355 89
imp 4356 89
all 4357
imp 4358 89
imp 1531 109
imp 4359 4360
= 244 1799
imp 4362 89
all 4363
imp 4364 89
+ 1804 132
= 17 4366
imp 4367 89
all 4368
imp 4369 89
imp 4370 89
imp 4365 4371
imp 4372 89
imp 4373 89
imp 3228 4374
imp 4375 89
imp 4376 89
imp 377 4377
imp 4378 89
imp 4379 89
all 4380
imp 4381 89
imp 4382 89
all 4383
imp 4384 89
imp 3239 109
imp 4385 4386
all 4387
spec 1976 117 1978
spec 4388 1 4389
spec 4361 5 4390
mp 1368 4391 1977
mp 4348 4392 1977
subst 1532 1 5 4393 1977
intro 4394
mp 1370 1977 1977
intro 4396
intro 4397
mp 1372 1977 4398
intro 4399
dne 4400
mp 1370 4395 4401
intro 4402
mp 1368 1977 1977
intro 4404
intro 4405
mp 1372 1977 4406
intro 4407
dne 4408
mp 1368 4403 4409
intro 4410
mp 1373 4411 1977
mp 4337 1977 4412
intro 4413
gen 4414
mp 1375 1977 4415
intro 4416
dne 4417
intro 4418
mp 1384 1977 1977
intro 4420
intro 4421
mp 1386 1977 4422
intro 4423
dne 4424
mp 1384 4419 4425
intro 4426
mp 1376 1977 1977
intro 4428
intro 4429
mp 1386 1977 4430
intro 4431
dne 4432
mp 1376 4427 4433
intro 4434
mp 1387 1977 1977
intro 4436
intro 4437
mp 1389 1977 4438
intro 4439
dne 4440
mp 1387 4435 4441
intro 4442
mp 1341 1977 1977
intro 4444
intro 4445
mp 1389 1977 4446
intro 4447
dne 4448
mp 1341 4443 4449
intro 4450
mp 1390 1977 1977
intro 4452
intro 4453
mp 1392 1977 4454
intro 4455
dne 4456
mp 1390 4451 4457
intro 4458
mp 1339 1977 1977
intro 4460
intro 4461
mp 1392 1977 4462
intro 4463
dne 4464
mp 1339 4459 4465
intro 4466
mp 1393 4467 1977
intro 4468
intro 4469
gen 4470
gen 4471
gen 4472
gen 4473
gen 4474
mp 1400 4335 4475
intro 4476
imp 1269 89
all 4478
imp 952 1517
all 4480
all 4481
imp 4482 1029
imp 4483 89
imp 4484 89
imp 377 4485
imp 4486 89
imp 4487 89
all 4488
imp 4489 89
imp 4490 89
all 4491
imp 4492 89
imp 4493 89
all 4494
imp 4495 89
spec 1075 132 1977
spec 4496 5 4497
imp 1848 89
all 4499
imp 952 1872
all 4501
all 4502
imp 4503 1029
imp 4504 89
imp 4505 89
imp 377 4506
imp 4507 89
imp 4508 89
all 4509
imp 4510 89
imp 4511 89
all 4512
imp 4513 89
imp 4514 89
all 4515
imp 4516 89
spec 1075 245 1977
spec 4517 132 4518
* 17 469
* 4520 1
= 4521 245
imp 4522 89
all 4523
imp 4524 89
= 2052 117
imp 4526 89
all 4527
imp 4528 89
* 17 117
= 4521 4530
imp 4531 89
all 4532
imp 4533 89
* 117 521
* 4535 1
= 4536 153
imp 4537 89
all 4538
imp 4539 89
imp 4540 2163
imp 1224 4541
* 151 1
= 4543 2990
imp 4544 89
all 4545
imp 4546 89
imp 4547 1080
imp 1377 4548
all 4549
spec 1233 5 1977
spec 4550 382 4551
spec 4542 17 4552
= 245 1
spec 49 17 1977
subst 3963 0 5 2904 4555
= 1 4530
refl 4336
law 4558
subst 4557 4336 132 1977 4559
subst 4554 4336 0 4556 4560
mp 1499 1977 4561
intro 4562
mp 2606 4553 4563
= 4536 5
imp 4565 89
all 4566
imp 4567 89
subst 4568 132 4336 4560 1977
mp 4534 4564 4569
mp 4529 1977 4570
intro 4571
= 4521 5
imp 4573 89
all 4574
imp 4575 89
= 4536 17
imp 4577 89
all 4578
imp 4579 89
imp 1080 4568
imp 4580 4581
* 132 991
* 4583 1
= 4584 17
imp 4585 89
all 4586
imp 4587 89
= 4584 5
imp 4589 89
all 4590
imp 4591 89
imp 1080 4592
imp 4588 4593
all 4594
spec 1088 383 1977
spec 4595 1 4596
spec 4582 132 4597
= 174 1797
imp 4599 89
all 4600
imp 4601 89
imp 4602 1517
all 4603
all 4604
s 4583
+ 4606 1
s 464
* 4608 5
s 4609
= 4607 4610
imp 4611 89
all 4612
imp 4613 89
* 1 4610
+ 4615 4583
= 17 4616
imp 4617 89
all 4618
imp 4619 89
imp 4620 89
imp 4614 4621
imp 4622 89
imp 4623 89
imp 4605 4624
imp 4625 89
imp 4626 89
imp 377 4627
imp 4628 89
imp 4629 89
all 4630
imp 4631 89
imp 4632 89
all 4633
imp 4634 89
= 244 382
imp 4636 89
all 4637
imp 4638 89
= 1796 469
imp 4640 89
all 4641
imp 4642 89
= 174 1876
imp 4644 89
all 4645
imp 4646 89
imp 4647 1872
all 4648
all 4649
* 245 1239
s 4651
+ 4652 1
s 1286
* 4654 5
s 4655
= 4653 4656
imp 4657 89
all 4658
imp 4659 89
* 1 4656
+ 4661 4651
= 17 4662
imp 4663 89
all 4664
imp 4665 89
imp 4666 89
imp 4660 4667
imp 4668 89
imp 4669 89
imp 4650 4670
imp 4671 89
imp 4672 89
imp 377 4673
imp 4674 89
imp 4675 89
all 4676
imp 4677 89
imp 4678 89
all 4679
imp 4680 89
imp 1927 4568
imp 4681 4682
imp 4643 4683
= 2078 521
imp 4685 89
all 4686
imp 4687 89
= 174 3660
imp 4689 89
all 4690
imp 4691 89
imp 4692 1947
all 4693
all 4694
s 1797
* 4696 5
s 4697
= 244 4698
imp 4699 89
all 4700
imp 4701 89
* 1 4698
+ 4703 132
= 17 4704
imp 4705 89
all 4706
imp 4707 89
imp 4708 89
imp 4702 4709
imp 4710 89
imp 4711 89
imp 4695 4712
imp 4713 89
imp 4714 89
imp 377 4715
imp 4716 89
imp 4717 89
all 4718
imp 4719 89
imp 4720 89
all 4721
imp 4722 89
imp 3656 1947
all 4724
all 4725
imp 4726 3676
imp 4727 89
imp 4728 89
imp 377 4729
imp 4730 89
imp 4731 89
all 4732
imp 4733 89
imp 4734 89
all 4735
imp 4736 89
imp 4737 1080
imp 4723 4738
imp 4688 4739
all 4740
= 2103 117
imp 4742 89
all 4743
imp 4744 89
s 1501
= 174 4746
imp 4747 89
all 4748
imp 4749 89
imp 4750 2221
all 4751
all 4752
s 1876
* 4754 5
s 4755
= 244 4756
imp 4757 89
all 4758
imp 4759 89
* 1 4756
+ 4761 132
= 17 4762
imp 4763 89
all 4764
imp 4765 89
imp 4766 89
imp 4760 4767
imp 4768 89
imp 4769 89
imp 4753 4770
imp 4771 89
imp 4772 89
imp 377 4773
imp 4774 89
imp 4775 89
all 4776
imp 4777 89
imp 4778 89
all 4779
imp 4780 89
imp 2235 1080
imp 4781 4782
imp 4745 4783
all 4784
all 4785
imp 1170 2307
all 4787
all 4788
imp 4789 1189
imp 4790 89
imp 4791 89
imp 377 4792
imp 4793 89
imp 4794 89
all 4795
imp 4796 89
imp 4797 89
all 4798
imp 4799 89
imp 2321 1080
imp 4800 4801
imp 137 4802
all 4803
all 4804
all 4805
spec 1221 382 1977
spec 4806 266 4807
spec 4786 245 4808
spec 4741 383 4809
spec 4684 1 4810
= 1493 132
imp 4812 89
all 4813
imp 4814 89
imp 4815 89
spec 3735 117 3736
mp 4816 4817 1977
mp 4639 4811 4818
imp 1170 1517
all 4820
all 4821
imp 4822 1189
imp 4823 89
imp 4824 89
imp 377 4825
imp 4826 89
imp 4827 89
all 4828
imp 4829 89
imp 4830 89
all 4831
imp 4832 89
* 117 1239
s 4834
+ 4835 1
= 4836 4656
imp 4837 89
all 4838
imp 4839 89
+ 4661 4834
= 17 4841
imp 4842 89
all 4843
imp 4844 89
imp 4845 89
imp 4840 4846
imp 4847 89
imp 4848 89
imp 4650 4849
imp 4850 89
imp 4851 89
imp 377 4852
imp 4853 89
imp 4854 89
all 4855
imp 4856 89
imp 4857 89
all 4858
imp 4859 89
imp 2042 4860
imp 952 1947
all 4862
all 4863
imp 4864 1029
imp 4865 89
imp 4866 89
imp 377 4867
imp 4868 89
imp 4869 89
all 4870
imp 4871 89
imp 4872 89
all 4873
imp 4874 89
imp 468 1947
all 4876
all 4877
* 117 1501
s 4879
+ 4880 1
= 4881 491
imp 4882 89
all 4883
imp 4884 89
+ 496 4879
= 17 4886
imp 4887 89
all 4888
imp 4889 89
imp 4890 89
imp 4885 4891
imp 4892 89
imp 4893 89
imp 4878 4894
imp 4895 89
imp 4896 89
imp 377 4897
imp 4898 89
imp 4899 89
all 4900
imp 4901 89
imp 4902 89
all 4903
imp 4904 89
imp 4875 4905
all 4906
spec 1070 382 1977
spec 4907 117 4908
spec 4861 5 4909
mp 4833 4910 1977
mp 4635 4819 4911
mp 1848 4912 1977
mp 4576 4598 4913
imp 1927 2517
spec 4915 1 1977
mp 1848 4916 1977
mp 733 4914 4917
mp 4525 4572 4918
intro 4919
imp 2042 1532
spec 4921 5 1977
mp 4833 4922 1977
mp 4337 4920 4923
mp 89 1977 4924
intro 4925
gen 4926
mp 4500 4519 4927
intro 4928
dne 4929
mp 89 1977 4930
intro 4931
gen 4932
mp 4479 4498 4933
intro 4934
dne 4935
intro 4936
dne 4937
intro 4938
mp 1320 1977 4939
imp 4822 1357
imp 4941 89
imp 4942 89
imp 377 4943
imp 4944 89
imp 4945 89
all 4946
imp 4947 89
imp 4948 89
all 4949
imp 4950 89
imp 4951 89
all 4952
spec 4517 17 4518
= 70 245
imp 4955 89
all 4956
imp 4957 89
= 1418 17
imp 4959 89
all 4960
imp 4961 89
imp 1080 1422
imp 4962 4963
all 4964
spec 1088 5 1977
spec 4965 1 4966
spec 1086 132 4967
imp 1795 4374
imp 4969 89
imp 4970 89
imp 377 4971
imp 4972 89
imp 4973 89
all 4974
imp 4975 89
imp 4976 89
all 4977
imp 4978 89
= 2023 245
imp 4980 89
all 4981
imp 4982 89
= 1796 1878
imp 4984 89
all 4985
imp 4986 89
+ 1883 245
= 17 4988
imp 4989 89
all 4990
imp 4991 89
imp 4992 89
imp 4987 4993
imp 4994 89
imp 4995 89
imp 1875 4996
imp 4997 89
imp 4998 89
imp 377 4999
imp 5000 89
imp 5001 89
all 5002
imp 5003 89
imp 5004 89
all 5005
imp 5006 89
imp 2042 1084
imp 5007 5008
imp 4983 5009
= 2139 382
imp 5011 89
all 5012
imp 5013 89
= 244 3662
imp 5015 89
all 5016
imp 5017 89
+ 3667 132
= 17 5019
imp 5020 89
all 5021
imp 5022 89
imp 5023 89
imp 5018 5024
imp 5025 89
imp 5026 89
imp 4726 5027
imp 5028 89
imp 5029 89
imp 377 5030
imp 5031 89
imp 5032 89
all 5033
imp 5034 89
imp 5035 89
all 5036
imp 5037 89
imp 1792 1947
all 5039
all 5040
imp 5041 1837
imp 5042 89
imp 5043 89
imp 377 5044
imp 5045 89
imp 5046 89
all 5047
imp 5048 89
imp 5049 89
all 5050
imp 5051 89
imp 5052 1080
imp 5038 5053
imp 5014 5054
all 5055
= 2199 117
imp 5057 89
all 5058
imp 5059 89
= 174 1931
imp 5061 89
all 5062
imp 5063 89
imp 5064 2221
all 5065
all 5066
* 4746 5
s 5068
= 244 5069
imp 5070 89
all 5071
imp 5072 89
* 1 5069
+ 5074 132
= 17 5075
imp 5076 89
all 5077
imp 5078 89
imp 5079 89
imp 5073 5080
imp 5081 89
imp 5082 89
imp 5067 5083
imp 5084 89
imp 5085 89
imp 377 5086
imp 5087 89
imp 5088 89
all 5089
imp 5090 89
imp 5091 89
all 5092
imp 5093 89
imp 5094 4782
imp 5060 5095
all 5096
all 5097
spec 4806 245 4807
spec 5098 117 5099
spec 5056 5 5100
spec 5010 1 5101
mp 4815 5102 1977
mp 4979 5103 1977
mp 4951 5104 1977
mp 1080 4968 5105
spec 731 17 1977
spec 4921 1 1977
mp 4951 5108 1977
mp 1370 5107 5109
intro 5110
mp 733 5106 5111
mp 4958 1977 5112
intro 5113
gen 5114
mp 4953 4954 5115
intro 5116
dne 5117
intro 5118
gen 5119
intro 5120
mp 1321 4940 5121
intro 5122
intro 5123
intro 5124
intro 5125
intro 5126
gen 5127
gen 5128
gen 5129
gen 5130
gen 5131
mp 1333 4477 5132
intro 5133
spec 660 1 1977
= 132 198
imp 5136 89
all 5137
spec 203 117 1977
mp 1377 5139 1977
= 153 17
* 153 198
= 5142 225
* 151 198
* 117 198
= 5144 5145
= 151 117
imp 5146 5147
* 1128 198
= 5149 226
= 1128 5
imp 5150 5151
all 5152
spec 234 153 1977
spec 5153 17 5154
spec 5148 1 5155
= 4543 658
* 151 245
= 5158 1
* 132 117
* 5160 5
* 17 132
* 245 132
* 5163 17
= 5164 1
= 1273 3134
spec 66 132 1977
spec 5166 17 5167
subst 5165 151 5162 5168 1977
* 117 132
* 5 5170
= 1 5164
* 5170 5
* 132 245
* 5174 17
= 5175 1
* 5 132
* 117 5177
* 17 245
* 132 5179
= 5180 1
* 5 117
* 5182 132
* 5162 1
* 17 1418
= 5184 5185
* 153 1
* 117 59
= 5187 5188
all 5189
spec 86 5 1977
spec 5190 117 5191
spec 5186 132 5192
* 153 132
= 5158 3134
= 1418 3111
spec 66 117 1977
spec 5196 5 5197
refl 5194
law 5199
subst 5195 153 5182 5198 5200
= 1 5158
* 132 70
= 4543 5203
* 245 5
* 5205 1
* 245 59
= 5206 5207
all 5208
spec 86 117 1977
spec 5209 5 5210
spec 5204 132 5211
subst 5202 5194 5178 5212 5200
subst 5181 5194 5183 5201 5213
subst 5181 5183 5171 5193 5214
* 117 2990
* 245 17
* 132 5217
= 5218 1418
spec 5166 5 5167
refl 5216
law 5221
subst 5219 2990 5177 5220 5222
* 5174 1
* 132 1273
= 5224 5225
spec 5209 132 5210
spec 5226 5 5227
subst 5176 5216 5178 5223 5228
subst 5176 5178 5171 5215 5229
= 5164 1369
spec 5166 117 5167
refl 5161
law 5233
subst 5231 5160 5170 5232 5234
subst 5165 5173 5171 5230 5235
subst 5172 5161 5171 5236 5234
subst 5159 5183 5171 5193 5201
subst 5159 5171 5161 5237 5238
subst 5159 5161 5162 5169 5239
subst 5157 132 198 1977 5240
mp 5143 5156 5241
mp 5141 1977 5242
intro 5243
gen 5244
mp 5138 5140 5245
intro 5246
dne 5247
mp 1077 5135 5248
intro 5249
mp 662 1977 5250
intro 5251
gen 5252
mp 1228 1977 5253
intro 5254
dne 5255
intro 5256
intro 5257
gen 5258
gen 5259
gen 5260
mp 1234 5134 5261
intro 5262
spec 4517 1 4518
= 1418 117
imp 5265 89
all 5266
imp 5267 89
= 1796 1288
imp 5269 89
all 5270
imp 5271 89
+ 1293 245
= 17 5273
imp 5274 89
all 5275
imp 5276 89
imp 5277 89
imp 5272 5278
imp 5279 89
imp 5280 89
imp 1520 5281
imp 5282 89
imp 5283 89
imp 377 5284
imp 5285 89
imp 5286 89
all 5287
imp 5288 89
imp 5289 89
all 5290
imp 5291 89
* 382 117
s 5293
+ 5294 1
= 5295 1288
imp 5296 89
all 5297
imp 5298 89
+ 1293 5293
= 17 5300
imp 5301 89
all 5302
imp 5303 89
imp 5304 89
imp 5299 5305
imp 5306 89
imp 5307 89
imp 1520 5308
imp 5309 89
imp 5310 89
imp 377 5311
imp 5312 89
imp 5313 89
all 5314
imp 5315 89
imp 5316 89
all 5317
imp 5318 89
* 469 132
s 5320
+ 5321 1
= 5322 1799
imp 5323 89
all 5324
imp 5325 89
+ 1804 5320
= 17 5327
imp 5328 89
all 5329
imp 5330 89
imp 5331 89
imp 5326 5332
imp 5333 89
imp 5334 89
imp 3228 5335
imp 5336 89
imp 5337 89
imp 377 5338
imp 5339 89
imp 5340 89
all 5341
imp 5342 89
imp 5343 89
all 5344
imp 5345 89
= 2990 1
imp 3239 5347
imp 5346 5348
imp 3623 1892
imp 5350 89
imp 5351 89
imp 377 5352
imp 5353 89
imp 5354 89
all 5355
imp 5356 89
imp 5357 89
all 5358
imp 5359 89
imp 3634 109
imp 5360 5361
all 5362
imp 2224 592
imp 5364 89
imp 5365 89
imp 377 5366
imp 5367 89
imp 5368 89
all 5369
imp 5370 89
imp 5371 89
all 5372
imp 5373 89
imp 2235 109
imp 5374 5375
all 5376
all 5377
spec 608 382 1977
spec 5378 132 5379
spec 5363 658 5380
spec 5349 17 5381
imp 857 1872
all 5383
all 5384
= 5322 1986
imp 5386 89
all 5387
imp 5388 89
+ 1991 5320
= 17 5390
imp 5391 89
all 5392
imp 5393 89
imp 5394 89
imp 5389 5395
imp 5396 89
imp 5397 89
imp 5385 5398
imp 5399 89
imp 5400 89
imp 377 5401
imp 5402 89
imp 5403 89
all 5404
imp 5405 89
imp 5406 89
all 5407
imp 5408 89
+ 1501 469
= 174 5410
imp 5411 89
all 5412
imp 5413 89
imp 5414 1872
all 5415
all 5416
* 469 117
s 5418
+ 5419 1
+ 991 245
s 5421
* 5422 5
s 5423
= 5420 5424
imp 5425 89
all 5426
imp 5427 89
* 1 5424
+ 5429 5418
= 17 5430
imp 5431 89
all 5432
imp 5433 89
imp 5434 89
imp 5428 5435
imp 5436 89
imp 5437 89
imp 5417 5438
imp 5439 89
imp 5440 89
imp 377 5441
imp 5442 89
imp 5443 89
all 5444
imp 5445 89
imp 5446 89
all 5447
imp 5448 89
imp 2444 5449
+ 1856 382
= 174 5451
imp 5452 89
all 5453
imp 5454 89
imp 5455 1947
all 5456
all 5457
* 521 117
s 5459
+ 5460 1
+ 1239 132
s 5462
* 5463 5
s 5464
= 5461 5465
imp 5466 89
all 5467
imp 5468 89
* 1 5465
+ 5470 5459
= 17 5471
imp 5472 89
all 5473
imp 5474 89
imp 5475 89
imp 5469 5476
imp 5477 89
imp 5478 89
imp 5458 5479
imp 5480 89
imp 5481 89
imp 377 5482
imp 5483 89
imp 5484 89
all 5485
imp 5486 89
imp 5487 89
all 5488
imp 5489 89
imp 4875 5490
all 5491
= 2078 1799
imp 5493 89
all 5494
imp 5495 89
+ 1804 382
= 17 5497
imp 5498 89
all 5499
imp 5500 89
imp 5501 89
imp 5496 5502
imp 5503 89
imp 5504 89
imp 1795 5505
imp 5506 89
imp 5507 89
imp 377 5508
imp 5509 89
imp 5510 89
all 5511
imp 5512 89
imp 5513 89
all 5514
imp 5515 89
imp 952 2221
all 5517
all 5518
imp 5519 1029
imp 5520 89
imp 5521 89
imp 377 5522
imp 5523 89
imp 5524 89
all 5525
imp 5526 89
imp 5527 89
all 5528
imp 5529 89
+ 1931 382
= 174 5531
imp 5532 89
all 5533
imp 5534 89
imp 5535 2221
all 5536
all 5537
+ 1501 132
s 5539
* 5540 5
s 5541
= 1130 5542
imp 5543 89
all 5544
imp 5545 89
* 1 5542
+ 5547 1128
= 17 5548
imp 5549 89
all 5550
imp 5551 89
imp 5552 89
imp 5546 5553
imp 5554 89
imp 5555 89
imp 5538 5556
imp 5557 89
imp 5558 89
imp 377 5559
imp 5560 89
imp 5561 89
all 5562
imp 5563 89
imp 5564 89
all 5565
imp 5566 89
imp 5530 5567
all 5568
all 5569
imp 1927 5570
imp 952 2307
all 5572
all 5573
imp 5574 1029
imp 5575 89
imp 5576 89
imp 377 5577
imp 5578 89
imp 5579 89
all 5580
imp 5581 89
imp 5582 89
all 5583
imp 5584 89
imp 1124 2307
all 5586
all 5587
imp 5588 1148
imp 5589 89
imp 5590 89
imp 377 5591
imp 5592 89
imp 5593 89
all 5594
imp 5595 89
imp 5596 89
all 5597
imp 5598 89
imp 5585 5599
all 5600
all 5601
imp 4875 5602
all 5603
spec 1165 382 1977
spec 5604 245 5605
spec 5571 117 5606
mp 5516 5607 1977
spec 5492 5 5608
spec 5450 1 5609
mp 4493 5610 1977
subst 5409 821 132 1977 5611
mp 5319 5382 5612
mp 5292 5613 1977
= 658 658
= 1418 2990
imp 5616 89
spec 5617 1 1977
refl 658
law 5619
mp 5615 5618 5620
intro 5621
subst 1277 658 17 5614 5622
mp 5268 1977 5623
intro 5624
gen 5625
mp 4495 5264 5626
intro 5627
dne 5628
mp 662 1977 5629
intro 5630
gen 5631
mp 136 1977 5632
intro 5633
dne 5634
intro 5635
intro 5636
intro 5637
gen 5638
gen 5639
gen 5640
gen 5641
gen 5642
mp 1222 5263 5643
intro 5644
+ 521 464
= 174 5646
imp 5647 89
all 5648
imp 5649 89
imp 5650 1105
all 5651
all 5652
+ 382 243
s 5654
* 5655 5
s 5656
= 1130 5657
imp 5658 89
all 5659
imp 5660 89
* 1 5657
+ 5662 1128
= 17 5663
imp 5664 89
all 5665
imp 5666 89
imp 5667 89
imp 5661 5668
imp 5669 89
imp 5670 89
imp 5653 5671
imp 5672 89
imp 5673 89
imp 377 5674
imp 5675 89
imp 5676 89
all 5677
imp 5678 89
imp 5679 89
all 5680
imp 5681 89
imp 3133 5682
all 5683
imp 1161 5684
all 5685
imp 381 537
all 5687
all 5688
imp 5689 419
imp 5690 89
imp 5691 89
imp 377 5692
imp 5693 89
imp 5694 89
all 5695
imp 5696 89
imp 5697 89
all 5698
imp 5699 89
+ 469 0
= 174 5701
imp 5702 89
all 5703
imp 5704 89
imp 5705 537
all 5706
all 5707
s 5160
+ 5709 1
+ 245 0
s 5711
* 5712 5
s 5713
= 5710 5714
imp 5715 89
all 5716
imp 5717 89
* 1 5714
+ 5719 5160
= 17 5720
imp 5721 89
all 5722
imp 5723 89
imp 5724 89
imp 5718 5725
imp 5726 89
imp 5727 89
imp 5708 5728
imp 5729 89
imp 5730 89
imp 377 5731
imp 5732 89
imp 5733 89
all 5734
imp 5735 89
imp 5736 89
all 5737
imp 5738 89
imp 5700 5739
all 5740
ind 1161
+ 521 0
= 174 5743
imp 5744 89
all 5745
imp 5746 89
imp 5747 1105
all 5748
all 5749
+ 382 0
s 5751
* 5752 5
s 5753
= 406 5754
imp 5755 89
all 5756
imp 5757 89
* 1 5754
+ 5759 117
= 17 5760
imp 5761 89
all 5762
imp 5763 89
imp 5764 89
imp 5758 5765
imp 5766 89
imp 5767 89
imp 5750 5768
imp 5769 89
imp 5770 89
imp 377 5771
imp 5772 89
imp 5773 89
all 5774
imp 5775 89
imp 5776 89
all 5777
imp 5778 89
= 1 69
= 70 17
imp 381 1105
all 5782
all 5783
imp 5784 419
imp 5785 89
imp 5786 89
imp 377 5787
imp 5788 89
imp 5789 89
all 5790
imp 5791 89
imp 5792 89
all 5793
imp 5794 89
imp 5795 431
spec 433 117 1977
spec 5796 1 5797
mp 5700 5798 1977
subst 2821 1 51 5799 2823
spec 53 5 1977
subst 5781 51 1 5800 5801
refl 59
law 5803
subst 5780 59 5 5802 5804
imp 857 1105
all 5806
all 5807
imp 5808 2000
imp 5809 89
imp 5810 89
imp 377 5811
imp 5812 89
imp 5813 89
all 5814
imp 5815 89
imp 5816 89
all 5817
imp 5818 89
+ 17 0
+ 117 0
= 1 5821
add0 17
law 5823
refl 5820
law 5825
subst 5822 5820 17 5824 5826
subst 5819 17 5820 5827 1977
subst 5779 5 59 5805 5828
intro 5829
gen 5830
mp 5741 5742 5831
imp 3079 1255
all 5833
all 5834
imp 5835 3099
imp 5836 89
imp 5837 89
imp 377 5838
imp 5839 89
imp 5840 89
all 5841
imp 5842 89
imp 5843 89
all 5844
imp 5845 89
* 1 382
= 5 5847
imp 5848 89
imp 4951 5849
imp 5850 89
imp 5851 89
all 5852
imp 5853 89
imp 5846 5854
imp 468 1517
all 5856
all 5857
imp 5858 505
imp 5859 89
imp 5860 89
imp 377 5861
imp 5862 89
imp 5863 89
all 5864
imp 5865 89
imp 5866 89
all 5867
imp 5868 89
* 1 469
= 5 5870
imp 5871 89
imp 2444 5872
imp 5873 89
imp 5874 89
all 5875
imp 5876 89
imp 5869 5877
all 5878
spec 578 132 1977
spec 5879 5 5880
spec 5855 1 5881
mp 3133 5882 1977
+ 991 1286
= 174 5884
imp 5885 89
all 5886
imp 5887 89
imp 5888 1255
all 5889
all 5890
* 382 132
s 5892
+ 5893 1
+ 469 246
s 5895
* 5896 5
s 5897
= 5894 5898
imp 5899 89
all 5900
imp 5901 89
* 1 5898
+ 5903 5892
= 17 5904
imp 5905 89
all 5906
imp 5907 89
imp 5908 89
imp 5902 5909
imp 5910 89
imp 5911 89
imp 5891 5912
imp 5913 89
imp 5914 89
imp 377 5915
imp 5916 89
imp 5917 89
all 5918
imp 5919 89
imp 5920 89
all 5921
imp 5922 89
+ 1239 1797
= 174 5924
imp 5925 89
all 5926
imp 5927 89
imp 5928 1517
all 5929
all 5930
s 5646
* 5932 5
s 5933
= 406 5934
imp 5935 89
all 5936
imp 5937 89
* 1 5934
+ 5939 117
= 17 5940
imp 5941 89
all 5942
imp 5943 89
imp 5944 89
imp 5938 5945
imp 5946 89
imp 5947 89
imp 5931 5948
imp 5949 89
imp 5950 89
imp 377 5951
imp 5952 89
imp 5953 89
all 5954
imp 5955 89
imp 5956 89
all 5957
imp 5958 89
* 658 245
* 2990 382
= 5961 1
* 117 3134
* 132 383
= 5964 1418
subst 1612 5 3134 1977 2903
refl 5963
law 5967
subst 5965 3134 5 5966 5968
* 1 1041
= 1 5964
= 5964 1
* 568 245
* 5177 1
* 5 1418
= 5974 5975
spec 86 1 1977
spec 85 117 5977
spec 5976 245 5978
= 5961 5847
spec 5196 1 5197
refl 5960
law 5982
subst 5980 658 568 5981 5983
= 1 5961
* 2990 1
* 132 59
= 5986 5987
spec 5209 1 5210
spec 5988 245 5989
subst 5985 5960 5963 5990 5983
subst 5972 5960 5973 5984 5991
subst 5972 5973 5970 5979 5992
subst 5971 5963 5970 5993 5968
subst 5962 5973 5970 5979 5984
subst 5962 5970 5963 5994 5995
subst 5962 5963 153 5969 5996
* 5320 991
s 5998
+ 5999 1
= 6000 1986
imp 6001 89
all 6002
imp 6003 89
+ 1991 5998
= 17 6005
imp 6006 89
all 6007
imp 6008 89
imp 6009 89
imp 6004 6010
imp 6011 89
imp 6012 89
imp 1984 6013
imp 6014 89
imp 6015 89
imp 377 6016
imp 6017 89
imp 6018 89
all 6019
imp 6020 89
imp 6021 89
all 6022
imp 6023 89
s 138
+ 132 173
+ 245 117
s 6027
= 6028 1
+ 17 132
+ 51 6030
+ 245 266
= 1 6032
= 6032 1
+ 51 17
+ 132 6035
+ 51 117
+ 245 6037
= 6038 1
+ 51 138
+ 51 6027
= 6041 435
+ 1 245
= 1334 6043
spec 15 132 1977
spec 6044 17 6045
refl 6040
law 6047
subst 6042 138 6030 6046 6048
+ 245 435
+ 51 1334
= 6050 6051
+ 382 8
+ 5 1493
= 6053 6054
all 6055
spec 34 132 1977
spec 6056 51 6057
spec 6052 17 6058
subst 6039 6040 6031 6049 6059
= 6032 1334
= 266 1
+ 17 51
+ 1 117
= 118 6064
spec 15 17 1977
spec 6065 51 6066
+ 117 51
= 1 6068
= 6068 1
s 5820
s 5821
= 6072 198
refl 6071
law 6074
subst 6073 5820 17 5824 6075
addS 17 0
law 6077
subst 6070 6071 173 6076 6078
refl 6063
law 6080
subst 6069 6063 173 6079 6081
subst 6062 6063 6035 6067 6082
refl 6026
law 6084
subst 6061 173 6035 6083 6085
subst 6034 6036 6031 6060 6086
subst 6033 6026 6031 6087 6085
+ 6030 51
+ 117 245
+ 6090 51
= 6091 1
+ 51 132
+ 17 6093
+ 117 435
+ 51 118
= 6095 6096
+ 132 8
+ 5 133
= 6098 6099
all 6100
spec 34 17 1977
spec 6101 51 6102
spec 6097 132 6103
+ 132 51
+ 17 6105
+ 245 51
+ 117 6107
= 6108 118
spec 6044 51 6045
refl 6106
law 6111
subst 6109 6105 6093 6110 6112
+ 6090 1
+ 117 1334
= 6114 6115
+ 132 5
+ 6117 1
= 6118 6098
all 6119
spec 23 17 1977
spec 6120 132 6121
spec 6116 51 6122
subst 6092 6106 6094 6113 6123
subst 6092 6094 6031 6104 6124
s 6030
= 1 6091
+ 6030 0
s 6128
+ 6090 0
s 6130
= 6131 198
add0 6030
law 6133
refl 6129
law 6135
subst 6132 6128 6030 6134 6136
addS 6030 0
law 6138
subst 6092 6129 6126 6137 6139
refl 6089
law 6141
subst 6127 6089 6126 6140 6142
= 6028 198
refl 6025
law 6145
subst 6144 138 6030 6046 6146
subst 6029 6126 6089 6143 6147
subst 6029 6089 6031 6125 6148
subst 6029 6031 6026 6088 6149
+ 991 469
= 174 6151
imp 6152 89
all 6153
imp 6154 89
imp 6155 1255
all 6156
all 6157
+ 469 245
s 6159
* 6160 5
s 6161
= 5295 6162
imp 6163 89
all 6164
imp 6165 89
* 1 6162
+ 6167 5293
= 17 6168
imp 6169 89
all 6170
imp 6171 89
imp 6172 89
imp 6166 6173
imp 6174 89
imp 6175 89
imp 6158 6176
imp 6177 89
imp 6178 89
imp 377 6179
imp 6180 89
imp 6181 89
all 6182
imp 6183 89
imp 6184 89
all 6185
imp 6186 89
+ 1239 521
= 174 6188
imp 6189 89
all 6190
imp 6191 89
imp 6192 1517
all 6193
all 6194
s 1120
* 6196 5
s 6197
= 406 6198
imp 6199 89
all 6200
imp 6201 89
* 1 6198
+ 6203 117
= 17 6204
imp 6205 89
all 6206
imp 6207 89
imp 6208 89
imp 6202 6209
imp 6210 89
imp 6211 89
imp 6195 6212
imp 6213 89
imp 6214 89
imp 377 6215
imp 6216 89
imp 6217 89
all 6218
imp 6219 89
imp 6220 89
all 6221
imp 6222 89
s 6188
= 174 6224
imp 6225 89
all 6226
imp 6227 89
imp 6228 1517
all 6229
all 6230
* 117 991
s 6232
+ 6233 1
s 6196
* 6235 5
s 6236
= 6234 6237
imp 6238 89
all 6239
imp 6240 89
* 1 6237
+ 6242 6232
= 17 6243
imp 6244 89
all 6245
imp 6246 89
imp 6247 89
imp 6241 6248
imp 6249 89
imp 6250 89
imp 6231 6251
imp 6252 89
imp 6253 89
imp 377 6254
imp 6255 89
imp 6256 89
all 6257
imp 6258 89
imp 6259 89
all 6260
imp 6261 89
imp 6223 6262
imp 468 1872
all 6264
all 6265
= 4836 491
imp 6267 89
all 6268
imp 6269 89
+ 496 4834
= 17 6271
imp 6272 89
all 6273
imp 6274 89
imp 6275 89
imp 6270 6276
imp 6277 89
imp 6278 89
imp 6266 6279
imp 6280 89
imp 6281 89
imp 377 6282
imp 6283 89
imp 6284 89
all 6285
imp 6286 89
imp 6287 89
all 6288
imp 6289 89
imp 4514 6290
all 6291
spec 1070 245 1977
spec 6292 138 6293
spec 6263 658 6294
= 5420 6198
imp 6296 89
all 6297
imp 6298 89
+ 6203 5418
= 17 6300
imp 6301 89
all 6302
imp 6303 89
imp 6304 89
imp 6299 6305
imp 6306 89
imp 6307 89
imp 6195 6308
imp 6309 89
imp 6310 89
imp 377 6311
imp 6312 89
imp 6313 89
all 6314
imp 6315 89
imp 6316 89
all 6317
imp 6318 89
imp 4951 6319
spec 6320 1 1977
mp 1269 6321 1977
mp 6187 6295 6322
subst 6024 6025 6026 6150 6323
subst 5959 5960 153 5997 6324
intro 6325
mp 3135 1977 1977
intro 6327
intro 6328
mp 3137 1977 6329
intro 6330
dne 6331
mp 3135 6326 6332
intro 6333
mp 1269 1977 1977
intro 6335
intro 6336
mp 3137 1977 6337
intro 6338
dne 6339
mp 1269 6334 6340
intro 6341
mp 3138 6342 1977
mp 5923 1977 6343
intro 6344
gen 6345
mp 3140 5883 6346
intro 6347
dne 6348
intro 6349
gen 6350
intro 6351
gen 6352
mp 5686 5832 6353
intro 6354
gen 6355
gen 6356
gen 6357
mp 1166 5645 6358
intro 6359
= 1273 117
imp 6361 89
all 6362
imp 6363 89
= 5987 17
spec 6362 59 1977
* 245 69
= 6367 1
* 5217 5
= 6369 1
= 6369 64
refl 5986
law 6372
subst 6371 2990 117 1977 6373
subst 6370 658 17 1977 6374
= 1 6369
* 5217 1
* 245 70
= 6377 6378
* 382 5
* 6380 1
* 382 59
= 6381 6382
all 6383
spec 86 132 1977
spec 6384 5 6385
spec 6379 1 6386
subst 6376 5986 5987 6387 6373
subst 6368 5986 17 6375 6388
mp 6365 6366 6389
intro 6390
mp 6364 1977 6391
intro 6392
gen 6393
mp 661 1977 6394
intro 6395
dne 6396
mp 4962 1977 6397
intro 6398
gen 6399
mp 661 1977 6400
intro 6401
dne 6402
intro 6403
intro 6404
gen 6405
gen 6406
gen 6407
mp 1089 6360 6408
intro 6409
imp 516 89
all 6411
imp 6412 89
imp 1074 6413
all 6414
imp 430 89
all 6416
imp 6417 89
ind 1074
spec 6416 51 1977
spec 640 1 1977
mp 640 6420 6421
intro 6422
mp 6418 6419 6423
imp 3110 89
all 6425
imp 6426 89
spec 6425 1369 1977
* 117 382
s 6429
+ 6430 1
= 6431 3085
imp 6432 89
all 6433
imp 6434 89
+ 3090 6429
= 17 6436
imp 6437 89
all 6438
imp 6439 89
imp 6440 89
imp 6435 6441
imp 6442 89
imp 6443 89
imp 3082 6444
imp 6445 89
imp 6446 89
imp 377 6447
imp 6448 89
imp 6449 89
all 6450
imp 6451 89
imp 6452 89
all 6453
imp 6454 89
imp 567 6455
* 117 469
s 6457
+ 6458 1
= 6459 491
imp 6460 89
all 6461
imp 6462 89
+ 496 6457
= 17 6464
imp 6465 89
all 6466
imp 6467 89
imp 6468 89
imp 6463 6469
imp 6470 89
imp 6471 89
imp 3122 6472
imp 6473 89
imp 6474 89
imp 377 6475
imp 6476 89
imp 6477 89
all 6478
imp 6479 89
imp 6480 89
all 6481
imp 6482 89
imp 1119 6483
all 6484
spec 1070 17 1977
spec 6485 5 6486
spec 6456 1 6487
mp 1040 6488 1977
mp 1067 6428 6489
intro 6490
mp 6427 1977 6491
intro 6492
gen 6493
mp 1073 1977 6494
intro 6495
dne 6496
intro 6497
gen 6498
mp 6415 6424 6499
gen 6500
mp 1076 6410 6501
intro 6502
* 132 382
s 6504
+ 6505 1
= 6506 3085
imp 6507 89
all 6508
imp 6509 89
+ 3090 6504
= 17 6511
imp 6512 89
all 6513
imp 6514 89
imp 6515 89
imp 6510 6516
imp 6517 89
imp 6518 89
imp 3082 6519
imp 6520 89
imp 6521 89
imp 377 6522
imp 6523 89
imp 6524 89
all 6525
imp 6526 89
imp 6527 89
all 6528
imp 6529 89
imp 4602 1105
all 6531
all 6532
* 245 469
s 6534
+ 6535 1
= 6536 4610
imp 6537 89
all 6538
imp 6539 89
+ 4615 6534
= 17 6541
imp 6542 89
all 6543
imp 6544 89
imp 6545 89
imp 6540 6546
imp 6547 89
imp 6548 89
imp 6533 6549
imp 6550 89
imp 6551 89
imp 377 6552
imp 6553 89
imp 6554 89
all 6555
imp 6556 89
imp 6557 89
all 6558
imp 6559 89
= 7 742
imp 6561 89
all 6562
imp 6563 89
* 1 742
+ 6565 5
= 382 6566
imp 6567 89
all 6568
imp 6569 89
imp 6570 89
imp 6564 6571
imp 6572 89
imp 6573 312
imp 4602 6574
all 6575
all 6576
imp 6577 89
imp 6548 6578
imp 6579 89
imp 6580 89
all 6581
imp 6582 89
imp 6583 89
all 6584
= 406 4656
imp 6586 89
all 6587
imp 6588 89
+ 4661 117
= 17 6590
imp 6591 89
all 6592
imp 6593 89
imp 6594 89
imp 6589 6595
imp 6596 89
imp 872 312
imp 4647 6598
all 6599
all 6600
imp 6601 89
imp 6597 6602
imp 6603 89
imp 6604 89
all 6605
imp 6606 89
imp 6607 89
all 6608
imp 6609 89
= 991 960
imp 6611 89
all 6612
imp 6613 89
imp 6614 89
imp 958 6615
imp 6616 89
imp 6617 312
imp 952 6618
all 6619
all 6620
imp 6621 89
imp 948 6622
imp 6623 89
imp 6624 89
all 6625
imp 6626 89
imp 6627 89
all 6628
imp 6629 89
all 6630
all 6631
spec 983 5 1977
spec 6632 1 6633
spec 981 266 6634
spec 6610 5162 6635
imp 4647 1255
all 6637
all 6638
* 382 521
s 6640
+ 6641 1
= 6642 4656
imp 6643 89
all 6644
imp 6645 89
+ 4661 6640
= 17 6647
imp 6648 89
all 6649
imp 6650 89
imp 6651 89
imp 6646 6652
imp 6653 89
imp 6654 89
imp 6639 6655
imp 6656 89
imp 6657 89
imp 377 6658
imp 6659 89
imp 6660 89
all 6661
imp 6662 89
imp 6663 89
all 6664
imp 6665 89
imp 4692 1517
all 6667
all 6668
* 469 991
s 6670
+ 6671 1
= 6672 4698
imp 6673 89
all 6674
imp 6675 89
+ 4703 6670
= 17 6677
imp 6678 89
all 6679
imp 6680 89
imp 6681 89
imp 6676 6682
imp 6683 89
imp 6684 89
imp 6669 6685
imp 6686 89
imp 6687 89
imp 377 6688
imp 6689 89
imp 6690 89
all 6691
imp 6692 89
imp 6693 89
all 6694
imp 6695 89
= 117 370
imp 6697 89
all 6698
imp 6699 89
imp 6700 89
imp 368 6701
imp 6702 89
= 245 305
imp 6704 89
all 6705
imp 6706 89
imp 6707 89
imp 303 6708
imp 6709 89
= 245 1247
imp 6711 89
all 6712
imp 6713 89
imp 6714 89
imp 1246 6715
imp 6716 89
imp 6710 6717
imp 4647 6718
all 6719
all 6720
= 117 6647
imp 6722 89
all 6723
imp 6724 89
imp 6725 89
imp 6646 6726
imp 6727 89
imp 6728 89
imp 6721 6729
imp 6730 89
imp 6731 89
imp 6703 6732
imp 6733 89
imp 6734 89
all 6735
imp 6736 89
spec 6694 5 1977
spec 6735 1 1977
* 51 117
s 6740
= 362 6741
imp 6742 89
all 6743
imp 6744 89
* 1 6741
+ 6746 51
= 132 6747
imp 6748 89
all 6749
imp 6750 89
imp 6751 89
imp 6745 6752
imp 6753 89
= 435 464
imp 6755 89
all 6756
imp 6757 89
= 435 1286
imp 6759 89
all 6760
imp 6761 89
* 51 132
s 6763
= 7 6764
imp 6765 89
all 6766
imp 6767 89
* 1 6764
+ 6769 5
= 245 6770
imp 6771 89
all 6772
imp 6773 89
imp 6774 89
imp 6768 6775
imp 6776 89
* 51 17
s 6778
= 7 6779
imp 6780 89
all 6781
imp 6782 89
* 1 6779
+ 6784 5
= 117 6785
imp 6786 89
all 6787
imp 6788 89
imp 6789 89
imp 6783 6790
imp 6791 89
imp 6777 6792
imp 6762 6793
spec 6576 0 1977
spec 6794 51 6795
spec 439 245 1977
mp 6758 6796 6797
mp 6754 6798 1977
mp 377 1977 6799
= 5 469
imp 6801 89
* 386 245
s 6803
= 1092 6804
imp 6805 89
all 6806
imp 6807 89
* 1 6804
+ 6809 1090
= 382 6810
imp 6811 89
all 6812
imp 6813 89
imp 6814 89
imp 6808 6815
imp 6816 89
+ 386 1
= 6818 1797
imp 6819 89
all 6820
imp 6821 89
s 266
+ 6823 1
= 6824 1876
imp 6825 89
all 6826
imp 6827 89
* 6823 382
s 6829
= 7 6830
imp 6831 89
all 6832
imp 6833 89
* 1 6830
+ 6835 5
= 469 6836
imp 6837 89
all 6838
imp 6839 89
imp 6840 89
imp 6834 6841
imp 6842 89
* 6823 132
s 6844
= 7 6845
imp 6846 89
all 6847
imp 6848 89
* 1 6845
+ 6850 5
= 245 6851
imp 6852 89
all 6853
imp 6854 89
imp 6855 89
imp 6849 6856
imp 6857 89
imp 6843 6858
imp 6828 6859
* 1 521
imp 967 6573
imp 4692 6862
all 6863
spec 6864 6 1977
spec 6860 6861 6865
= 406 5
imp 6867 89
all 6868
imp 6869 89
= 6824 6
imp 6871 89
all 6872
imp 6873 89
imp 6870 6874
spec 180 6 1977
spec 6875 469 6876
mp 1170 6877 1977
mp 6822 6866 6878
= 406 991
imp 6880 89
all 6881
imp 6882 89
* 266 382
s 6884
= 7 6885
imp 6886 89
all 6887
imp 6888 89
* 1 6885
+ 6890 5
= 469 6891
imp 6892 89
all 6893
imp 6894 89
imp 6895 89
imp 6889 6896
imp 6897 89
= 1242 6830
imp 6899 89
all 6900
imp 6901 89
+ 6835 1240
= 469 6903
imp 6904 89
all 6905
imp 6906 89
imp 6907 89
imp 6902 6908
imp 6909 89
imp 6898 6910
imp 6883 6911
* 386 469
s 6913
= 1504 6914
imp 6915 89
all 6916
imp 6917 89
* 1 6914
+ 6919 1502
= 521 6920
imp 6921 89
all 6922
imp 6923 89
imp 6924 89
imp 6918 6925
imp 6926 89
imp 967 6927
imp 1792 6928
all 6929
spec 6930 5 1977
spec 6912 1 6931
mp 1170 6932 1977
all 6864
imp 4750 1001
all 6935
all 6936
= 406 1876
imp 6938 89
all 6939
imp 6940 89
imp 353 6898
imp 6941 6942
imp 6937 6943
s 1856
= 174 6945
imp 6946 89
all 6947
imp 6948 89
* 173 991
s 6950
= 7 6951
imp 6952 89
all 6953
imp 6954 89
* 1 6951
+ 6956 5
= 1239 6957
imp 6958 89
all 6959
imp 6960 89
imp 6961 89
imp 6955 6962
imp 6963 89
imp 6964 967
imp 6949 6965
all 6966
all 6967
imp 6573 967
imp 4692 6969
imp 6968 6970
all 6971
* 173 1239
s 6973
= 7 6974
imp 6975 89
all 6976
imp 6977 89
* 1 6974
+ 6979 5
= 1501 6980
imp 6981 89
all 6982
imp 6983 89
imp 6984 89
imp 6978 6985
imp 6986 89
imp 6987 1000
imp 857 6988
all 6989
all 6990
imp 872 1000
imp 1008 6992
imp 6991 6993
all 6994
all 6995
* 173 1501
s 6997
= 7 6998
imp 6999 89
all 7000
imp 7001 89
* 1 6998
+ 7003 5
= 1856 7004
imp 7005 89
all 7006
imp 7007 89
imp 7008 89
imp 7002 7009
imp 7010 89
= 1239 865
imp 7012 89
all 7013
imp 7014 89
imp 7015 89
imp 863 7016
imp 7017 89
imp 7011 7018
imp 857 7019
all 7020
all 7021
= 521 913
imp 7023 89
all 7024
imp 7025 89
imp 7026 89
imp 911 7027
imp 7028 89
imp 7029 6964
imp 1008 7030
imp 7022 7031
all 7032
all 7033
all 7034
* 173 1856
s 7036
= 7 7037
imp 7038 89
all 7039
imp 7040 89
* 1 7037
+ 7042 5
= 1931 7043
imp 7044 89
all 7045
imp 7046 89
imp 7047 89
imp 7041 7048
imp 7049 89
imp 7050 872
imp 857 7051
all 7052
all 7053
imp 1015 6987
imp 1008 7055
imp 7054 7056
all 7057
all 7058
all 7059
all 7060
= 2205 993
imp 7062 89
all 7063
imp 7064 89
imp 7065 89
imp 990 7066
imp 7067 89
imp 7068 872
imp 857 7069
all 7070
all 7071
= 1856 865
imp 7073 89
all 7074
imp 7075 89
imp 7076 89
imp 863 7077
imp 7078 89
imp 1015 7079
imp 1008 7080
imp 7072 7081
all 7082
all 7083
all 7084
all 7085
all 7086
spec 1024 245 1977
spec 7087 132 7088
spec 7061 117 7089
spec 7035 17 7090
spec 6996 1286 7091
spec 6972 5 7092
spec 6944 1 7093
mp 6934 7094 1977
mp 4602 7095 1977
mp 312 7096 1977
mp 6573 6933 7097
mp 6817 6879 7098
intro 7099
= 25 521
imp 7101 89
all 7102
imp 7103 89
imp 1849 89
imp 7105 6870
imp 126 7106
spec 215 5 1977
spec 7107 469 7108
= 406 6
imp 7110 89
all 7111
imp 7112 89
imp 7113 126
spec 672 5 1977
spec 7114 469 7115
mp 4602 7116 1977
mp 7104 7109 7117
mp 6802 7118 1977
mp 1170 7100 7119
mp 1104 1977 7120
intro 7121
* 17 1239
s 7123
+ 7124 1
s 6
* 7126 132
s 7127
= 7125 7128
imp 7129 89
all 7130
imp 7131 89
* 1 7128
+ 7133 7123
= 245 7134
imp 7135 89
all 7136
imp 7137 89
imp 7138 89
imp 7132 7139
imp 7140 89
subst 1612 5 469 1977 2903
* 4754 132
s 7143
= 1242 7144
imp 7145 89
all 7146
imp 7147 89
* 1 7144
+ 7149 1240
= 245 7150
imp 7151 89
all 7152
imp 7153 89
imp 7154 89
imp 7148 7155
imp 7156 89
* 1797 117
s 7158
= 7 7159
imp 7160 89
all 7161
imp 7162 89
* 1 7159
+ 7164 5
= 132 7165
imp 7166 89
all 7167
imp 7168 89
imp 7169 89
imp 7163 7170
imp 7171 89
= 2103 7159
imp 7173 89
all 7174
imp 7175 89
+ 7164 469
= 132 7177
imp 7178 89
all 7179
imp 7180 89
imp 7181 89
imp 7176 7182
imp 7183 89
+ 1797 1
* 1876 132
s 7186
= 7185 7187
imp 7188 89
all 7189
imp 7190 89
* 1 7187
+ 7192 521
= 245 7193
imp 7194 89
all 7195
imp 7196 89
imp 7197 89
imp 7191 7198
imp 7199 89
= 7 7187
imp 7201 89
all 7202
imp 7203 89
+ 7192 5
= 245 7205
imp 7206 89
all 7207
imp 7208 89
imp 7209 89
imp 7204 7210
imp 7211 89
= 469 1
imp 7212 7213
imp 7200 7214
* 3660 245
s 7216
= 174 7217
imp 7218 89
all 7219
imp 7220 89
* 1 7217
+ 7222 17
= 382 7223
imp 7224 89
all 7225
imp 7226 89
imp 7227 89
imp 7221 7228
imp 7229 89
= 7 7217
imp 7231 89
all 7232
imp 7233 89
+ 7222 5
= 382 7235
imp 7236 89
all 7237
imp 7238 89
imp 7239 89
imp 7234 7240
imp 7241 89
imp 7242 109
imp 7230 7243
all 7244
= 174 6885
imp 7246 89
all 7247
imp 7248 89
+ 6890 17
= 469 7250
imp 7251 89
all 7252
imp 7253 89
imp 7254 89
imp 7249 7255
imp 7256 89
imp 6898 109
imp 7257 7258
all 7259
all 7260
= 521 334
imp 7262 89
all 7263
imp 7264 89
imp 7265 89
imp 332 7266
imp 7267 89
= 521 346
imp 7269 89
all 7270
imp 7271 89
imp 7272 89
imp 345 7273
imp 7274 89
imp 7275 109
imp 7268 7276
all 7277
all 7278
all 7279
spec 359 117 1977
spec 7280 17 7281
spec 7261 469 7282
spec 7245 382 7283
spec 7215 1 7284
* 1797 245
s 7286
= 2103 7287
imp 7288 89
all 7289
imp 7290 89
* 1 7287
+ 7292 469
= 382 7293
imp 7294 89
all 7295
imp 7296 89
imp 7297 89
imp 7291 7298
imp 7299 89
= 7185 1797
imp 7301 89
all 7302
imp 7303 89
+ 1876 1
= 7305 1876
imp 7306 89
all 7307
imp 7308 89
* 1876 382
s 7310
= 7 7311
imp 7312 89
all 7313
imp 7314 89
* 1 7311
+ 7316 5
= 469 7317
imp 7318 89
all 7319
imp 7320 89
imp 7321 89
imp 7315 7322
imp 7323 89
imp 7324 7212
imp 7309 7325
spec 6864 469 1977
spec 7326 382 7327
spec 97 1286 1977
mp 7304 7328 7329
mp 7300 7330 1977
mp 7184 7285 7331
= 174 786
imp 7333 89
all 7334
imp 7335 89
* 1 786
+ 7337 17
= 245 7338
imp 7339 89
all 7340
imp 7341 89
imp 7342 89
imp 7336 7343
imp 7344 89
subst 7345 5 469 1977 1977
mp 7172 7332 7346
subst 7157 382 1 7347 1977
subst 7141 469 5 7142 7348
mp 1104 1977 7349
intro 7350
mp 6802 7122 7351
intro 7352
dne 7353
intro 7354
intro 7355
gen 7356
gen 7357
mp 6533 1977 7358
mp 6548 7359 1977
intro 7360
mp 6551 6800 7361
intro 7362
mp 6554 6739 7363
intro 7364
mp 6737 6738 7365
intro 7366
intro 7367
mp 6577 1977 1977
intro 7369
intro 7370
mp 6579 1977 7371
intro 7372
dne 7373
mp 6577 7368 7374
intro 7375
mp 6548 1977 1977
intro 7377
intro 7378
mp 6579 1977 7379
intro 7380
dne 7381
mp 6548 7376 7382
intro 7383
mp 6580 7384 1977
mp 6696 1977 7385
intro 7386
gen 7387
mp 6582 1977 7388
intro 7389
dne 7390
mp 6666 1977 7391
intro 7392
gen 7393
mp 6585 6636 7394
intro 7395
dne 7396
intro 7397
mp 948 1977 1977
intro 7399
intro 7400
mp 1030 1977 7401
intro 7402
dne 7403
mp 948 7398 7404
intro 7405
mp 1028 1977 1977
intro 7407
intro 7408
mp 1030 1977 7409
intro 7410
dne 7411
mp 1028 7406 7412
intro 7413
mp 1031 1977 1977
intro 7415
intro 7416
mp 1033 1977 7417
intro 7418
dne 7419
mp 1031 7414 7420
intro 7421
mp 377 1977 1977
intro 7423
intro 7424
mp 1033 1977 7425
intro 7426
dne 7427
mp 377 7422 7428
intro 7429
mp 1034 7430 1977
mp 6560 1977 7431
intro 7432
gen 7433
mp 1036 1977 7434
intro 7435
dne 7436
mp 6530 1977 7437
intro 7438
gen 7439
mp 1039 1977 7440
intro 7441
dne 7442
intro 7443
gen 7444
gen 7445
gen 7446
mp 1071 6503 7447
intro 7448
* 266 469
s 7450
= 7 7451
imp 7452 89
all 7453
imp 7454 89
* 1 7451
+ 7456 5
= 521 7457
imp 7458 89
all 7459
imp 7460 89
imp 7461 89
imp 7455 7462
imp 7463 89
imp 7464 89
all 7465
imp 1000 89
all 7467
imp 7468 89
= 1239 305
imp 7470 89
all 7471
imp 7472 89
imp 7473 89
imp 303 7474
imp 7475 89
imp 7476 89
all 7477
imp 7478 89
all 7479
spec 462 382 1977
spec 7480 245 7481
spec 7469 5 7482
= 174 7451
imp 7484 89
all 7485
imp 7486 89
+ 7456 17
= 521 7488
imp 7489 89
all 7490
imp 7491 89
imp 7492 89
imp 7487 7493
imp 7494 89
* 243 521
s 7496
= 7 7497
imp 7498 89
all 7499
imp 7500 89
* 1 7497
+ 7502 5
= 991 7503
imp 7504 89
all 7505
imp 7506 89
imp 7507 89
imp 7501 7508
imp 7509 89
= 174 745
imp 7511 89
all 7512
imp 7513 89
* 1 745
+ 7515 17
= 382 7516
imp 7517 89
all 7518
imp 7519 89
imp 7520 89
imp 7514 7521
imp 7522 89
= 7 745
imp 7524 89
all 7525
imp 7526 89
+ 7515 5
= 382 7528
imp 7529 89
all 7530
imp 7531 89
imp 7532 89
imp 7527 7533
imp 7534 89
* 243 382
s 7536
= 174 7537
imp 7538 89
all 7539
imp 7540 89
* 1 7537
+ 7542 17
= 469 7543
imp 7544 89
all 7545
imp 7546 89
imp 7547 89
imp 7541 7548
imp 7549 89
= 7 7537
imp 7551 89
all 7552
imp 7553 89
+ 7542 5
= 469 7555
imp 7556 89
all 7557
imp 7558 89
imp 7559 89
imp 7554 7560
imp 7561 89
imp 7562 109
imp 7550 7563
* 246 469
s 7565
= 174 7566
imp 7567 89
all 7568
imp 7569 89
* 1 7566
+ 7571 17
= 521 7572
imp 7573 89
all 7574
imp 7575 89
imp 7576 89
imp 7570 7577
imp 7578 89
= 7 7566
imp 7580 89
all 7581
imp 7582 89
+ 7571 5
= 521 7584
imp 7585 89
all 7586
imp 7587 89
imp 7588 89
imp 7583 7589
imp 7590 89
imp 7591 109
imp 7579 7592
all 7593
* 266 521
s 7595
= 174 7596
imp 7597 89
all 7598
imp 7599 89
* 1 7596
+ 7601 17
= 991 7602
imp 7603 89
all 7604
imp 7605 89
imp 7606 89
imp 7600 7607
imp 7608 89
= 7 7596
imp 7610 89
all 7611
imp 7612 89
+ 7601 5
= 991 7614
imp 7615 89
all 7616
imp 7617 89
imp 7618 89
imp 7613 7619
imp 7620 89
imp 7621 109
imp 7609 7622
all 7623
all 7624
= 1239 334
imp 7626 89
all 7627
imp 7628 89
imp 7629 89
imp 332 7630
imp 7631 89
= 1239 346
imp 7633 89
all 7634
imp 7635 89
imp 7636 89
imp 345 7637
imp 7638 89
imp 7639 109
imp 7632 7640
all 7641
all 7642
all 7643
spec 359 245 1977
spec 7644 132 7645
spec 7625 17 7646
spec 7594 1 7647
spec 7564 5 7648
= 406 132
imp 7650 89
all 7651
imp 7652 89
= 244 245
imp 7654 89
all 7655
imp 7656 89
imp 7510 7562
imp 7657 7658
imp 952 6965
all 7660
spec 7661 17 1977
spec 7659 1 7662
mp 7653 7663 1977
mp 7464 7664 1977
mp 7535 7649 7665
mp 7523 7666 1977
subst 7510 1 5 7667 1977
mp 7495 1977 7668
intro 7669
gen 7670
mp 7466 7483 7671
intro 7672
dne 7673
intro 7674
intro 7675
intro 7676
gen 7677
gen 7678
gen 7679
gen 7680
gen 7681
gen 7682
gen 7683
mp 1025 7449 7684
intro 7685
imp 729 688
imp 649 7687
all 7688
+ 245 17
+ 7690 1
= 7691 5
imp 7692 89
all 7693
imp 7694 89
imp 7695 89
imp 7689 7696
imp 7697 89
imp 7698 89
imp 649 7699
imp 7700 89
imp 7701 89
all 7702
+ 382 117
+ 7704 1
= 7705 5
imp 7706 89
all 7707
imp 7708 89
imp 7709 89
imp 691 7710
imp 7711 89
imp 7712 89
imp 649 7713
imp 7714 89
imp 7715 89
all 7716
imp 7717 89
spec 701 118 1977
spec 7718 5 7719
imp 1000 312
imp 520 7721
all 7722
all 7723
imp 7724 89
imp 591 7725
imp 7726 89
imp 7727 89
all 7728
imp 7729 89
imp 7730 89
all 7731
imp 7732 89
imp 967 920
imp 952 7734
all 7735
all 7736
imp 7737 89
all 7738
imp 3588 688
imp 649 7740
all 7741
= 1493 5
imp 7743 89
all 7744
imp 7745 89
imp 1000 920
imp 520 7747
all 7748
all 7749
imp 7750 89
all 7751
imp 7752 89
imp 7746 7753
imp 7742 7754
imp 649 7755
imp 6964 920
imp 857 7757
all 7758
all 7759
imp 7760 89
all 7761
imp 7762 89
imp 3729 7763
imp 691 7764
imp 649 7765
all 7766
= 2139 5
imp 7768 89
all 7769
imp 7770 89
= 1501 865
imp 7772 89
all 7773
imp 7774 89
imp 7775 89
imp 863 7776
imp 7777 89
imp 7778 920
imp 857 7779
all 7780
all 7781
imp 7782 89
all 7783
imp 7784 89
imp 7771 7785
imp 691 7786
imp 649 7787
all 7788
all 7789
spec 933 132 1977
spec 7790 117 7791
spec 7767 17 7792
spec 7756 1 7793
mp 649 7794 1977
mp 7689 7795 1977
= 1334 7690
imp 7797 89
all 7798
imp 7799 89
= 1493 7704
imp 7801 89
all 7802
imp 7803 89
imp 7709 7746
imp 7804 7805
imp 113 3729
imp 3693 7807
all 7808
spec 130 132 1977
spec 7809 6117 7810
spec 7806 1 7811
= 6117 6117
spec 7798 5 1977
refl 6117
law 7815
mp 7813 7814 7816
intro 7817
mp 7800 7812 7818
mp 7695 7819 1977
mp 2983 7796 7820
imp 6964 312
imp 1170 7822
all 7823
all 7824
imp 7825 89
imp 2395 7826
imp 7827 89
imp 7828 89
all 7829
imp 7830 89
imp 7831 89
all 7832
imp 7833 89
* 246 117
s 7835
= 244 7836
imp 7837 89
all 7838
imp 7839 89
* 1 7836
+ 7841 132
= 5 7842
imp 7843 89
all 7844
imp 7845 89
imp 7846 89
imp 7840 7847
imp 7848 89
= 132 6566
imp 7850 89
all 7851
imp 7852 89
imp 7853 89
imp 6564 7854
imp 7855 89
= 117 6566
imp 7857 89
all 7858
imp 7859 89
imp 7860 89
imp 6564 7861
imp 7862 89
imp 7856 7863
imp 520 7864
all 7865
all 7866
imp 7867 89
imp 7849 7868
imp 7869 89
imp 7870 89
all 7871
imp 3588 777
imp 649 7873
all 7874
= 8 382
imp 7876 89
all 7877
imp 7878 89
imp 7879 843
imp 649 7880
all 7881
* 464 132
s 7883
= 174 7884
imp 7885 89
all 7886
imp 7887 89
* 1 7884
+ 7889 17
= 5 7890
imp 7891 89
all 7892
imp 7893 89
imp 7894 89
imp 7888 7895
imp 7896 89
= 245 865
imp 7898 89
all 7899
imp 7900 89
imp 7901 89
imp 863 7902
imp 7903 89
imp 7904 879
imp 1170 7905
all 7906
all 7907
imp 7908 89
imp 7897 7909
imp 7910 89
imp 7911 89
all 7912
imp 7913 89
imp 684 7914
imp 7882 7915
imp 839 7916
imp 684 733
imp 649 7918
all 7919
= 5 7516
imp 7921 89
all 7922
imp 7923 89
imp 7924 89
imp 7514 7925
imp 7926 89
= 382 960
imp 7928 89
all 7929
imp 7930 89
imp 7931 89
imp 958 7932
imp 7933 89
= 117 960
imp 7935 89
all 7936
imp 7937 89
imp 7938 89
imp 958 7939
imp 7940 89
imp 7934 7941
imp 857 7942
all 7943
all 7944
imp 7945 89
imp 7927 7946
imp 7947 89
imp 7948 89
all 7949
imp 7950 89
imp 729 7951
imp 7920 7952
imp 725 7953
all 7954
spec 895 1 1977
spec 894 5 7956
spec 7955 117 7957
spec 7917 17 7958
mp 645 7959 1977
mp 7875 7960 1977
= 7705 17
imp 7962 89
all 7963
imp 7964 89
= 118 7704
imp 7966 89
all 7967
imp 7968 89
+ 469 132
= 133 7970
imp 7971 89
all 7972
imp 7973 89
+ 7970 1
= 7975 5
imp 7976 89
all 7977
imp 7978 89
imp 7979 905
imp 7974 7980
spec 2986 7690 2987
spec 7981 5 7982
+ 17 245
= 7984 7690
spec 7967 245 1977
spec 6065 245 6066
mp 7985 7986 7987
intro 7988
mp 7969 7983 7989
mp 7965 7990 1977
mp 122 7961 7991
imp 6987 312
imp 1282 7993
all 7994
all 7995
imp 7996 89
imp 2090 7997
imp 7998 89
imp 7999 89
all 8000
imp 8001 89
imp 8002 89
all 8003
imp 8004 89
spec 8003 1 1977
imp 1000 7863
imp 520 8007
all 8008
all 8009
imp 8010 89
imp 7849 8011
imp 8012 89
spec 7829 17 1977
mp 7849 1977 1977
= 406 521
imp 8016 89
all 8017
imp 8018 89
= 245 6891
imp 8020 89
all 8021
imp 8022 89
imp 8023 89
imp 6889 8024
imp 8025 89
= 132 6891
imp 8027 89
all 8028
imp 8029 89
imp 8030 89
imp 6889 8031
imp 8032 89
imp 8026 8033
imp 8019 8034
= 245 960
imp 8036 89
all 8037
imp 8038 89
imp 8039 89
imp 958 8040
imp 8041 89
imp 7934 8042
imp 1282 8043
all 8044
spec 8045 5 1977
spec 8035 1 8046
mp 520 8047 1977
* 266 991
s 8049
= 7 8050
imp 8051 89
all 8052
imp 8053 89
* 1 8050
+ 8055 5
= 1239 8056
imp 8057 89
all 8058
imp 8059 89
imp 8060 89
imp 8054 8061
imp 8062 89
imp 8063 8026
imp 8019 8064
imp 6987 7934
imp 1282 8066
all 8067
spec 8068 5 1977
spec 8065 1 8069
mp 520 8070 1977
mp 1000 8071 1977
mp 7856 8048 8072
intro 8073
intro 8074
gen 8075
gen 8076
mp 8010 8015 8077
intro 8078
mp 8013 8014 8079
intro 8080
mp 7831 8006 8081
intro 8082
intro 8083
mp 7867 1977 1977
intro 8085
intro 8086
mp 7869 1977 8087
intro 8088
dne 8089
mp 7867 8084 8090
intro 8091
intro 8015
intro 8093
mp 7869 1977 8094
intro 8095
dne 8096
mp 7849 8092 8097
intro 8098
mp 7870 8099 1977
mp 8005 1977 8100
intro 8101
gen 8102
mp 7872 7992 8103
intro 8104
dne 8105
mp 7834 1977 8106
intro 8107
gen 8108
mp 7739 7821 8109
intro 8110
dne 8111
intro 8112
mp 7695 1977 1977
intro 8114
intro 8115
mp 7697 1977 8116
intro 8117
dne 8118
mp 7695 8113 8119
intro 8120
mp 7689 1977 1977
intro 8122
intro 8123
mp 7697 1977 8124
intro 8125
dne 8126
mp 7689 8121 8127
intro 8128
mp 7698 1977 1977
intro 8130
intro 8131
mp 7700 1977 8132
intro 8133
dne 8134
mp 7698 8129 8135
intro 8136
mp 649 1977 1977
intro 8138
intro 8139
mp 7700 1977 8140
intro 8141
dne 8142
mp 649 8137 8143
intro 8144
mp 7701 8145 1977
mp 7733 1977 8146
intro 8147
gen 8148
mp 7703 7720 8149
intro 8150
dne 8151
gen 8152
gen 8153
gen 8154
gen 8155
mp 984 7686 8156
intro 8157
= 174 132
imp 8159 89
all 8160
imp 8161 89
imp 967 7863
imp 8162 8163
all 8164
all 8165
imp 8166 89
all 8167
imp 8168 89
imp 684 8169
all 8170
= 25 17
imp 8172 89
all 8173
imp 8174 89
spec 8170 5 1977
spec 97 5 1977
mp 8175 8176 8177
intro 8178
= 174 243
imp 8180 89
all 8181
imp 8182 89
imp 8183 8163
all 8184
all 8185
imp 8186 89
all 8187
imp 8188 89
imp 784 8189
imp 8170 8190
all 8191
= 2 17
imp 8193 89
all 8194
imp 8195 89
imp 381 921
all 8197
all 8198
imp 8199 89
all 8200
imp 8201 89
imp 8196 8202
ind 8170
= 0 305
imp 8205 89
all 8206
imp 8207 89
imp 8208 89
imp 303 8209
imp 8210 89
imp 6573 8211
imp 381 8212
all 8213
all 8214
spec 8200 0 1977
= 174 17
imp 8217 89
all 8218
imp 8219 89
spec 186 5 1977
= 406 0
imp 8222 89
all 8223
imp 8224 89
imp 102 6870
imp 8225 8226
= 244 17
imp 8228 89
all 8229
imp 8230 89
= 244 5
imp 8232 89
all 8233
imp 8234 89
imp 113 8235
imp 8231 8236
all 8237
spec 130 6 1977
spec 8238 0 8239
spec 8227 5 8240
mp 381 8241 1977
spec 102 5 1977
mp 8196 8242 8243
mp 8220 8221 8244
intro 8245
dne 8246
intro 8247
intro 8248
gen 8249
gen 8250
mp 8215 8216 8251
intro 8252
intro 8253
mp 8203 8204 8254
mp 684 1977 1977
= 174 246
imp 8257 89
all 8258
imp 8259 89
imp 1000 879
imp 8260 8261
all 8262
all 8263
imp 8264 89
all 8265
imp 8266 89
imp 6898 89
all 8268
imp 967 89
all 8270
imp 8271 89
= 991 305
imp 8273 89
all 8274
imp 8275 89
imp 8276 89
imp 303 8277
imp 8278 89
imp 8279 89
all 8280
imp 8281 89
all 8282
spec 462 245 1977
spec 8283 132 8284
spec 8272 5 8285
imp 6964 7941
imp 468 8287
all 8288
all 8289
imp 8290 89
all 8291
imp 8292 89
* 243 245
s 8294
= 174 8295
imp 8296 89
all 8297
imp 8298 89
* 1 8295
+ 8300 17
= 5 8301
imp 8302 89
all 8303
imp 8304 89
imp 8305 89
imp 8299 8306
imp 8307 89
imp 8042 7941
imp 952 8309
all 8310
all 8311
imp 8312 89
imp 8308 8313
imp 8314 89
imp 8315 89
all 8316
= 435 245
imp 8318 89
all 8319
imp 8320 89
imp 3588 2517
imp 649 8322
all 8323
* 246 382
s 8325
= 174 8326
imp 8327 89
all 8328
imp 8329 89
* 1 8326
+ 8331 17
= 5 8332
imp 8333 89
all 8334
imp 8335 89
imp 8336 89
imp 8330 8337
imp 8338 89
= 382 993
imp 8340 89
all 8341
imp 8342 89
imp 8343 89
imp 990 8344
imp 8345 89
= 117 993
imp 8347 89
all 8348
imp 8349 89
imp 8350 89
imp 990 8351
imp 8352 89
imp 8346 8353
imp 520 8354
all 8355
all 8356
imp 8357 89
imp 8339 8358
imp 8359 89
imp 8360 89
all 8361
imp 8362 89
imp 3588 8363
imp 8324 8364
imp 8321 8365
= 435 382
imp 8367 89
all 8368
imp 8369 89
imp 684 2015
imp 649 8371
all 8372
= 5 7488
imp 8374 89
all 8375
imp 8376 89
imp 8377 89
imp 7487 8378
imp 8379 89
= 469 6957
imp 8381 89
all 8382
imp 8383 89
imp 8384 89
imp 6955 8385
imp 8386 89
= 117 6957
imp 8388 89
all 8389
imp 8390 89
imp 8391 89
imp 6955 8392
imp 8393 89
imp 8387 8394
imp 857 8395
all 8396
all 8397
imp 8398 89
imp 8380 8399
imp 8400 89
imp 8401 89
all 8402
imp 8403 89
imp 7879 8404
imp 8373 8405
imp 8370 8406
all 8407
= 521 865
imp 8409 89
all 8410
imp 8411 89
imp 8412 89
imp 863 8413
imp 8414 89
imp 8415 879
imp 857 8416
all 8417
all 8418
imp 8419 89
imp 853 8420
imp 8421 89
imp 8422 89
all 8423
imp 8424 89
imp 684 8425
imp 846 8426
imp 839 8427
all 8428
all 8429
spec 895 5 1977
spec 8430 117 8431
spec 8408 17 8432
spec 8366 1 8433
mp 725 8434 1977
= 8 469
imp 8436 89
all 8437
imp 8438 89
imp 8439 2517
imp 649 8440
spec 8441 1 1977
mp 649 8442 1977
= 133 382
imp 8444 89
all 8445
imp 8446 89
= 25 245
imp 8448 89
all 8449
imp 8450 89
imp 2983 113
imp 8451 8452
spec 130 1 1977
spec 129 117 8454
spec 8453 245 8455
mp 729 8456 1977
mp 8447 8457 1977
mp 7879 8443 8458
intro 8459
intro 8460
gen 8461
mp 736 8435 8462
= 2023 132
imp 8464 89
all 8465
imp 8466 89
imp 7771 113
imp 7104 8468
spec 129 382 8454
spec 8469 117 8470
* 243 469
s 8472
= 7 8473
imp 8474 89
all 8475
imp 8476 89
* 1 8473
+ 8478 5
= 521 8479
imp 8480 89
all 8481
imp 8482 89
imp 8483 89
imp 8477 8484
imp 8485 89
= 8 521
imp 8487 89
all 8488
imp 8489 89
imp 8486 8490
= 8 991
imp 8492 89
all 8493
imp 8494 89
imp 1000 8495
all 8496
= 8 1239
imp 8498 89
all 8499
imp 8500 89
imp 7476 8501
all 8502
all 8503
spec 900 382 1977
spec 8504 245 8505
spec 8497 17 8506
spec 8491 1 8507
mp 6898 8508 1977
mp 8439 8471 8509
mp 8467 8510 1977
mp 729 8463 8511
imp 6987 8353
imp 3079 8513
all 8514
all 8515
imp 8516 89
all 8517
imp 8518 89
spec 8517 1 1977
= 5 245
imp 8521 89
= 406 469
imp 8523 89
all 8524
imp 8525 89
= 382 7614
imp 8527 89
all 8528
imp 8529 89
imp 8530 89
imp 7613 8531
imp 8532 89
= 132 7614
imp 8534 89
all 8535
imp 8536 89
imp 8537 89
imp 7613 8538
imp 8539 89
imp 8533 8540
imp 8526 8541
= 245 6957
imp 8543 89
all 8544
imp 8545 89
imp 8546 89
imp 6955 8547
imp 8548 89
imp 8387 8549
imp 1170 8550
all 8551
spec 8552 5 1977
spec 8542 1 8553
mp 952 8554 1977
* 266 1239
s 8556
= 7 8557
imp 8558 89
all 8559
imp 8560 89
* 1 8557
+ 8562 5
= 1501 8563
imp 8564 89
all 8565
imp 8566 89
imp 8567 89
imp 8561 8568
imp 8569 89
imp 8570 8533
imp 8526 8571
imp 7011 8387
imp 1170 8573
all 8574
spec 8575 5 1977
spec 8572 1 8576
mp 952 8577 1977
mp 6964 8578 1977
mp 8042 8555 8579
intro 8580
= 25 382
imp 8582 89
all 8583
imp 8584 89
spec 7107 245 7108
spec 7114 245 7115
mp 468 8587 1977
mp 8585 8586 8588
mp 8522 8589 1977
mp 952 8581 8590
mp 7941 1977 8591
intro 8592
* 6 521
s 8594
= 174 8595
imp 8596 89
all 8597
imp 8598 89
* 1 8595
+ 8600 17
= 132 8601
imp 8602 89
all 8603
imp 8604 89
imp 8605 89
imp 8599 8606
imp 8607 89
subst 1612 5 245 1977 2903
* 464 991
s 8610
= 7 8611
imp 8612 89
all 8613
imp 8614 89
* 1 8611
+ 8616 5
= 1239 8617
imp 8618 89
all 8619
imp 8620 89
imp 8621 89
imp 8615 8622
imp 8623 89
* 1286 521
s 8625
= 7 8626
imp 8627 89
all 8628
imp 8629 89
* 1 8626
+ 8631 5
= 132 8632
imp 8633 89
all 8634
imp 8635 89
imp 8636 89
imp 8630 8637
imp 8638 89
= 244 8611
imp 8640 89
all 8641
imp 8642 89
+ 8616 132
= 1239 8644
imp 8645 89
all 8646
imp 8647 89
imp 8648 89
imp 8643 8649
imp 8650 89
* 1286 1239
s 8652
= 1796 8653
imp 8654 89
all 8655
imp 8656 89
* 1 8653
+ 8658 245
= 1501 8659
imp 8660 89
all 8661
imp 8662 89
imp 8663 89
imp 8657 8664
imp 8665 89
= 7 8653
imp 8667 89
all 8668
imp 8669 89
+ 8658 5
= 1501 8671
imp 8672 89
all 8673
imp 8674 89
imp 8675 89
imp 8670 8676
imp 8677 89
imp 8678 3589
imp 8666 8679
* 1797 1501
s 8681
= 174 8682
imp 8683 89
all 8684
imp 8685 89
* 1 8682
+ 8687 17
= 1856 8688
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
= 1856 8700
imp 8701 89
all 8702
imp 8703 89
imp 8704 89
imp 8699 8705
imp 8706 89
imp 8707 109
imp 8695 8708
all 8709
* 266 1856
s 8711
= 174 8712
imp 8713 89
all 8714
imp 8715 89
* 1 8712
+ 8717 17
= 1931 8718
imp 8719 89
all 8720
imp 8721 89
imp 8722 89
imp 8716 8723
imp 8724 89
= 7 8712
imp 8726 89
all 8727
imp 8728 89
+ 8717 5
= 1931 8730
imp 8731 89
all 8732
imp 8733 89
imp 8734 89
imp 8729 8735
imp 8736 89
imp 8737 109
imp 8725 8738
all 8739
all 8740
= 2205 334
imp 8742 89
all 8743
imp 8744 89
imp 8745 89
imp 332 8746
imp 8747 89
= 2205 346
imp 8749 89
all 8750
imp 8751 89
imp 8752 89
imp 345 8753
imp 8754 89
imp 8755 109
imp 8748 8756
all 8757
all 8758
all 8759
spec 359 991 1977
spec 8760 521 8761
spec 8741 245 8762
spec 8710 117 8763
spec 8680 1 8764
mp 8651 8765 1977
mp 8624 8766 1977
subst 8639 117 1 8767 1977
intro 8768
* 6 1239
s 8770
= 174 8771
imp 8772 89
all 8773
imp 8774 89
* 1 8771
+ 8776 17
= 1501 8777
imp 8778 89
all 8779
imp 8780 89
imp 8781 89
imp 8775 8782
imp 8783 89
refl 245
law 8785
subst 2016 245 5 8609 8786
subst 8784 5 245 8787 1977
mp 8624 8769 8788
subst 8608 245 5 8609 8789
mp 7941 1977 8790
intro 8791
mp 8522 8593 8792
intro 8793
dne 8794
intro 8795
intro 8796
gen 8797
gen 8798
mp 8290 8520 8799
intro 8800
intro 8801
mp 8312 1977 1977
intro 8803
intro 8804
mp 8314 1977 8805
intro 8806
dne 8807
mp 8312 8802 8808
intro 8809
mp 8308 1977 1977
intro 8811
intro 8812
mp 8314 1977 8813
intro 8814
dne 8815
mp 8308 8810 8816
intro 8817
mp 8315 8818 1977
mp 8519 1977 8819
intro 8820
gen 8821
mp 8317 8512 8822
intro 8823
dne 8824
mp 8293 1977 8825
intro 8826
gen 8827
mp 8269 8286 8828
intro 8829
dne 8830
mp 8267 1977 8831
intro 8832
gen 8833
mp 8168 8256 8834
intro 8835
dne 8836
intro 8837
= 25 173
imp 8839 89
all 8840
imp 8841 89
imp 191 113
imp 8842 8843
spec 129 198 8454
spec 8844 17 8845
spec 107 1 1977
mp 107 8846 8847
mp 784 8848 1977
mp 684 8838 8849
intro 8850
intro 8851
gen 8852
mp 8192 8255 8853
mp 8171 8179 8854
intro 8855
intro 8856
intro 8857
gen 8858
gen 8859
gen 8860
gen 8861
mp 934 8158 8862
intro 8863
mp 309 1977 1977
intro 8865
intro 8866
mp 311 1977 8867
intro 8868
dne 8869
+ 5 304
= 8871 132
spec 8449 304 1977
* 5 328
+ 17 8874
= 8875 1
refl 132
law 8877
subst 2185 132 305 1977 8878
= 25 42
spec 15 5 1977
spec 8880 304 8881
subst 8876 305 132 8879 8882
mp 8872 8873 8883
intro 8884
mp 8451 1977 8885
intro 8886
gen 8887
mp 308 8870 8888
intro 8889
dne 8890
intro 8891
gen 8892
gen 8893
gen 8894
gen 8895
mp 901 8864 8896
intro 8897
= 7 132
imp 8899 89
all 8900
imp 8901 89
* 6 245
s 8903
* 8904 1
* 8295 17
s 8906
= 8905 8907
imp 8908 89
all 8909
imp 8910 89
imp 8902 8911
all 8912
imp 8913 89
all 8914
imp 209 733
imp 649 8916
all 8917
* 6 382
s 8919
* 8920 1
* 6885 17
s 8922
= 8921 8923
imp 8924 89
all 8925
imp 8926 89
imp 784 8927
all 8928
imp 8929 89
all 8930
imp 8931 89
imp 8918 8932
imp 725 8933
spec 801 17 1977
spec 8934 5 8935
mp 839 8936 1977
mp 846 8937 1977
= 406 8295
imp 8939 89
all 8940
imp 8941 89
+ 8300 117
= 5 8943
imp 8944 89
all 8945
imp 8946 89
imp 8947 89
imp 8942 8948
imp 8949 89
imp 967 7941
imp 952 8951
all 8952
all 8953
imp 8954 89
imp 8950 8955
imp 8956 89
imp 8957 89
all 8958
imp 8959 89
* 328 5
s 8961
* 327 245
+ 8963 17
* 8962 8964
+ 245 8965
= 8966 334
imp 8967 89
all 8968
imp 8969 89
imp 8970 89
imp 332 8971
imp 8972 89
* 8326 117
s 8974
* 8325 469
+ 8976 132
* 8975 8977
+ 469 8978
= 8979 865
imp 8980 89
all 8981
imp 8982 89
imp 8983 89
imp 863 8984
imp 8985 89
imp 872 8986
imp 857 8987
all 8988
all 8989
imp 8990 89
imp 8973 8991
imp 8992 89
s 313
* 298 132
+ 8995 5
* 8994 8996
+ 132 8997
spec 8958 8998 1977
= 25 327
imp 9000 89
all 9001
imp 9002 89
imp 126 7113
spec 180 5 1977
spec 9004 298 9005
= 133 327
imp 9007 89
all 9008
imp 9009 89
imp 2983 126
imp 3818 9011
imp 113 905
imp 1319 9013
all 9014
spec 130 5 1977
spec 9015 117 9016
spec 9012 298 9017
mp 3584 9018 1977
+ 6763 1
= 9020 327
imp 9021 89
all 9022
imp 9023 89
= 133 6763
imp 9025 89
all 9026
imp 9027 89
* 51 245
= 1334 9029
imp 9030 89
all 9031
imp 9032 89
+ 9029 1
= 9034 5
imp 9035 89
all 9036
imp 9037 89
imp 9038 2983
imp 9033 9039
imp 113 7746
imp 3640 9041
all 9042
spec 130 117 1977
spec 9043 6740 9044
spec 9040 298 9045
= 117 6740
imp 3589 2983
spec 115 117 1977
spec 9048 6740 9049
= 1 6763
spec 56 117 1977
refl 6740
law 9053
subst 9051 6740 117 9052 9054
mp 9047 9050 9055
mp 9028 9046 9056
= 133 132
imp 9058 89
all 9059
imp 9060 89
= 435 266
imp 9062 89
all 9063
imp 9064 89
= 435 243
imp 9066 89
all 9067
imp 9068 89
= 9034 251
imp 9070 89
all 9071
imp 9072 89
imp 2983 9073
imp 9069 9074
= 435 246
imp 9076 89
all 9077
imp 9078 89
+ 6778 1
= 9080 541
imp 9081 89
all 9082
imp 9083 89
imp 113 9084
imp 9079 9085
all 9086
= 9080 153
imp 9088 89
all 9089
imp 9090 89
imp 113 9091
imp 839 9092
all 9093
all 9094
spec 162 51 1977
spec 9095 173 9096
spec 9087 117 9097
spec 9075 117 9098
spec 439 17 1977
mp 9065 9099 9100
spec 97 117 1977
mp 9061 9101 9102
mp 9024 9057 9103
mp 9010 9019 9104
mp 9003 9006 9105
mp 332 1977 9106
* 1 8996
+ 9108 132
* 9109 299
+ 9110 5
= 8998 9111
spec 8968 9109 1977
s 816
* 9114 8964
+ 245 9115
* 1 8964
+ 9117 245
* 9118 328
+ 9119 17
= 9116 9120
* 8295 1
s 9122
* 8294 382
+ 9124 5
* 9123 9125
+ 382 9126
* 1 9125
+ 9128 382
* 9129 8295
+ 9130 5
= 9127 9131
all 9132
* 8326 1
s 9134
* 8325 17
+ 9136 5
* 9135 9137
+ 17 9138
* 1 9137
+ 9140 17
* 9141 8326
+ 9142 5
= 9139 9143
all 9144
all 9145
spec 814 298 1977
spec 9146 132 9147
spec 9133 5 9148
spec 9121 1 9149
mp 9112 9113 9150
intro 9151
mp 8970 9107 9152
intro 9153
mp 8973 1977 9154
* 859 1
= 9156 8978
imp 9157 89
all 9158
imp 9159 89
* 7451 1
= 9161 5
imp 9162 89
all 9163
imp 9164 89
+ 521 5
= 9166 7488
imp 9167 89
all 9168
imp 9169 89
imp 9170 89
imp 7487 9171
imp 9172 89
imp 9165 9173
imp 7495 9174
+ 9124 117
* 8907 9176
= 174 7497
imp 9178 89
all 9179
imp 9180 89
+ 7502 17
= 991 9182
imp 9183 89
all 9184
imp 9185 89
imp 9186 89
imp 9181 9187
imp 9188 89
* 7497 1
= 9190 5
imp 9191 89
all 9192
imp 9193 89
+ 991 5
= 9195 9182
imp 9196 89
all 9197
imp 9198 89
imp 9199 89
imp 9181 9200
imp 9201 89
imp 9194 9202
imp 9189 9203
all 9204
= 174 8050
imp 9206 89
all 9207
imp 9208 89
+ 8055 17
= 1239 9210
imp 9211 89
all 9212
imp 9213 89
imp 9214 89
imp 9209 9215
imp 9216 89
* 8050 1
= 9218 5
imp 9219 89
all 9220
imp 9221 89
+ 1239 5
= 9223 9210
imp 9224 89
all 9225
imp 9226 89
imp 9227 89
imp 9209 9228
imp 9229 89
imp 9222 9230
imp 9217 9231
all 9232
all 9233
= 1501 334
imp 9235 89
all 9236
imp 9237 89
imp 9238 89
imp 332 9239
imp 9240 89
+ 1501 5
= 9242 334
imp 9243 89
all 9244
imp 9245 89
imp 9246 89
imp 332 9247
imp 9248 89
imp 820 9249
imp 9241 9250
all 9251
all 9252
all 9253
spec 834 382 1977
spec 9254 245 9255
spec 9234 5 9256
spec 9205 1 9257
spec 9175 9177 9258
mp 872 9259 1977
= 9156 8975
imp 9261 89
all 9262
imp 9263 89
* 464 469
s 9265
* 9266 132
s 9267
= 9161 9268
imp 9269 89
all 9270
imp 9271 89
* 9268 5
= 9161 9273
imp 9274 89
all 9275
imp 9276 89
imp 9272 9277
= 9190 17
imp 9279 89
all 9280
imp 9281 89
= 9190 69
imp 9283 89
all 9284
imp 9285 89
imp 9282 9286
all 9287
spec 669 8904 1977
spec 9288 8907 9289
spec 9278 9176 9290
= 7 382
imp 9292 89
all 9293
imp 9294 89
* 6 469
s 9296
* 9297 1
= 9298 9268
imp 9299 89
all 9300
imp 9301 89
imp 9295 9302
spec 9303 5 1977
mp 857 9304 1977
mp 9264 9291 9305
mp 9160 9260 9306
intro 9307
intro 9308
gen 9309
gen 9310
mp 8990 9155 9311
intro 9312
mp 8993 8999 9313
intro 9314
mp 8960 1977 9315
intro 9316
gen 9317
mp 8915 8938 9318
intro 9319
dne 9320
intro 9321
intro 9322
intro 9323
gen 9324
gen 9325
gen 9326
gen 9327
mp 896 8898 9328
intro 9329
mp 332 1977 1977
intro 9331
intro 9332
mp 340 1977 9333
intro 9334
dne 9335
mp 332 1977 9336
mp 338 1977 1977
intro 9338
intro 9339
mp 340 1977 9340
intro 9341
dne 9342
+ 382 17
= 9344 8943
imp 9345 89
all 9346
imp 9347 89
= 9122 17
imp 9349 89
all 9350
+ 469 117
+ 8331 132
= 9352 9353
imp 9354 89
all 9355
imp 9356 89
* 8 8295
+ 9358 117
= 9344 9359
spec 9355 8 1977
* 18 8326
+ 9362 132
= 6064 9363
* 5 8295
+ 9365 117
refl 382
law 9367
subst 2132 382 9366 1977 9368
* 17 8326
+ 9370 132
+ 9371 1
= 9372 9363
* 8326 5
= 1 9374
refl 9122
law 9376
subst 9375 9122 17 1977 9377
subst 2427 17 9122 9378 2852
+ 9371 9374
= 9380 1
* 1 5174
* 5 5174
+ 610 117
+ 9383 9384
+ 5 9385
+ 3134 9386
+ 9382 9387
+ 1 9388
= 1 9363
= 9363 1
+ 9383 610
+ 5 9392
+ 3134 9393
+ 9382 9394
+ 1 9395
+ 9396 117
* 245 382
* 5 9398
* 17 9398
* 17 382
+ 9400 9401
+ 17 9402
+ 383 9403
+ 9399 9404
+ 5 9405
+ 9406 132
= 9407 1
+ 9395 117
+ 1 9409
+ 9405 132
+ 5 9411
= 9412 8
= 9411 1
+ 9394 117
+ 9382 9415
+ 9404 132
+ 9399 9417
+ 9399 1
= 9418 9419
= 9417 1
+ 9393 117
+ 3134 9422
+ 9403 132
+ 383 9424
+ 383 1
= 9425 9426
= 9424 1
+ 9392 117
+ 5 9429
+ 9402 132
+ 17 9431
= 9432 25
+ 9402 1
+ 9401 1
+ 9400 9435
= 9434 9436
* 382 469
* 117 9438
+ 9439 5
+ 9440 1
+ 9439 8
= 9441 9442
all 9443
spec 23 9383 1977
spec 9444 610 9445
spec 9437 117 9446
refl 9430
law 9448
subst 9433 9429 9385 9447 9449
+ 9403 1
+ 17 9434
= 9451 9452
+ 117 8
= 164 9454
all 9455
spec 23 5 1977
spec 9456 9392 9457
spec 9453 117 9458
subst 9428 9430 9386 9450 9459
refl 9423
law 9461
subst 9427 9422 9386 9460 9462
+ 9404 1
+ 383 9451
= 9464 9465
+ 4520 5
+ 9467 1
+ 4520 8
= 9468 9469
all 9470
spec 23 3134 1977
spec 9471 9393 9472
spec 9466 117 9473
subst 9421 9423 9387 9463 9474
refl 9416
law 9476
subst 9420 9415 9387 9475 9477
+ 9405 1
+ 9399 9464
= 9479 9480
* 17 9438
+ 9482 5
+ 9483 1
+ 9482 8
= 9484 9485
all 9486
spec 23 9382 1977
spec 9487 9394 9488
spec 9481 117 9489
subst 9414 9416 9388 9478 9490
refl 9410
law 9492
subst 9413 9409 9388 9491 9493
+ 9406 1
+ 5 9479
= 9495 9496
spec 23 1 1977
spec 22 9395 9498
spec 9497 117 9499
subst 9408 9410 9389 9494 9500
+ 1 132
= 9363 9502
= 9362 1
+ 5174 245
+ 51 9505
* 13 9506
+ 5 17
+ 9398 382
+ 51 9509
* 9508 9510
= 9511 1
+ 9382 3134
+ 1 9513
+ 9514 9393
+ 9399 383
+ 5 9516
+ 9517 9403
= 9518 1
+ 9513 9393
+ 1 9520
+ 9516 9403
+ 5 9522
= 9523 8
+ 9516 1
+ 9399 9426
= 9525 9526
spec 9487 3134 9488
spec 9527 9393 9528
refl 9521
law 9530
subst 9524 9520 9395 9529 9531
+ 9517 1
+ 5 9525
= 9533 9534
spec 22 9513 9498
spec 9535 9393 9536
subst 9519 9521 9396 9532 9537
* 1 9506
* 5 9506
+ 9539 9540
* 5 9510
* 17 9510
+ 9542 9543
= 9544 1
+ 9514 9540
+ 9517 9543
= 9547 9533
= 9543 1
* 5 51
* 5 9505
+ 9550 9551
* 17 51
* 17 9509
+ 9553 9554
= 9555 1
+ 5 9551
+ 17 9554
= 9558 25
+ 9398 1
* 17 9560
+ 9400 70
= 9561 9562
* 117 8
+ 153 658
= 9564 9565
all 9566
spec 74 5 1977
spec 9567 5174 9568
spec 9563 245 9569
refl 9557
law 9571
subst 9559 9551 9392 9570 9572
+ 1 9554
= 9555 9574
refl 9552
law 9576
subst 9575 9550 5 5801 9577
subst 9556 9557 9393 9573 9578
* 17 435
+ 9553 70
= 9580 9581
spec 9567 51 9568
spec 9582 9505 9583
subst 9549 9552 9393 9579 9584
refl 9546
law 9586
subst 9548 9540 9393 9585 9587
+ 1 9543
= 9544 9589
= 9542 1
* 1 9505
+ 52 9592
* 5 9509
+ 9550 9594
= 9595 1
+ 1 9592
+ 5 9594
= 9598 8
* 5 9560
+ 9399 59
= 9600 9601
spec 74 1 1977
spec 73 5174 9603
spec 9602 245 9604
refl 9597
law 9606
subst 9599 9592 9513 9605 9607
+ 1 9594
= 9595 9609
refl 9593
law 9611
subst 9610 52 1 2837 9612
subst 9596 9597 9514 9608 9613
* 5 435
+ 9550 59
= 9615 9616
spec 73 51 9603
spec 9617 9505 9618
subst 9591 9593 9514 9614 9619
refl 9541
law 9621
subst 9590 9539 9514 9620 9622
subst 9545 9546 9515 9588 9623
* 9508 1
+ 59 70
= 9625 9626
spec 80 1 1977
spec 79 5 9628
spec 9627 9506 9629
subst 9512 9541 9515 9624 9630
subst 9512 9515 9396 9538 9631
* 13 8295
* 9508 8326
= 9634 9625
= 8326 1
+ 9505 51
+ 9509 51
= 9638 1
+ 51 245
+ 5174 9640
+ 9398 435
+ 51 9560
= 9642 9643
+ 9438 8
+ 9438 1
+ 5 9646
= 9645 9647
all 9648
spec 34 5174 1977
spec 9649 51 9650
spec 9644 245 9651
+ 5174 6107
+ 382 51
+ 9398 9654
= 9655 9560
+ 1 382
= 1493 9657
spec 15 245 1977
spec 9658 51 9659
refl 9653
law 9661
subst 9656 6107 9640 9660 9662
+ 9509 1
+ 9398 1493
= 9664 9665
+ 9438 5
+ 9667 1
= 9668 9645
all 9669
spec 23 5174 1977
spec 9670 245 9671
spec 9666 51 9672
subst 9639 9653 9641 9663 9673
subst 9639 9641 9506 9652 9674
s 9505
= 1 9638
+ 9505 0
s 9678
+ 9509 0
s 9680
= 9681 198
add0 9505
law 9683
refl 9679
law 9685
subst 9682 9678 9505 9684 9686
addS 9505 0
law 9688
subst 9639 9679 9676 9687 9689
refl 9637
law 9691
subst 9677 9637 9676 9690 9692
= 8326 198
= 8325 1
* 6093 245
* 9640 382
= 9697 1
+ 245 5174
spec 9658 5174 9659
+ 9029 5174
* 51 382
+ 9702 9398
+ 1 9398
= 9703 9704
spec 56 245 1977
refl 9701
law 9707
subst 9705 9029 245 9706 9708
* 9640 1
+ 55 1273
= 9710 9711
+ 51 5
* 9713 1
+ 55 59
= 9714 9715
all 9716
spec 80 51 1977
spec 9717 132 9718
spec 9712 245 9719
subst 9698 9701 9699 9709 9720
subst 9698 9699 9505 9700 9721
= 8325 5847
= 246 1
= 1 6107
= 6107 1
+ 132 0
s 9727
= 5712 198
add0 132
law 9730
refl 9728
law 9732
subst 9729 9727 132 9731 9733
addS 132 0
law 9735
subst 9726 9728 243 9734 9736
refl 6105
law 9738
subst 9725 6105 243 9737 9739
subst 9724 6105 6093 6110 9740
refl 8294
law 9742
subst 9723 243 6093 9741 9743
subst 9695 9696 9505 9722 9744
refl 8295
law 9746
subst 9694 8294 9505 9745 9747
subst 9636 9676 9637 9693 9748
subst 9636 9637 9506 9675 9749
refl 9633
law 9751
subst 9635 8295 9506 9750 9752
= 9362 8331
spec 8880 1 8881
refl 9358
law 9756
subst 9754 8 13 9755 9757
subst 9504 9633 9507 9753 9758
subst 9504 9507 9396 9632 9759
refl 9359
law 9761
subst 9503 9358 9396 9760 9762
subst 9391 9397 9389 9501 9763
subst 9390 9359 9389 9764 9762
+ 9386 9514
+ 9401 132
+ 9400 9767
+ 17 9768
+ 9769 9517
= 9770 1
+ 3134 9385
+ 9382 9772
+ 1 9773
+ 5 9774
+ 383 9768
+ 9399 9776
+ 5 9777
+ 17 9778
= 9779 1
+ 5 9773
+ 1 9781
+ 17 9777
+ 5 9783
= 9784 8
= 9783 1
+ 5 9772
+ 9382 9787
+ 17 9776
+ 9399 9789
= 9790 9419
+ 17 9426
+ 383 25
= 9792 9793
+ 5 118
= 9454 9795
all 9796
spec 34 5 1977
spec 9797 3134 9798
spec 9794 9385 9799
refl 9788
law 9801
subst 9791 9787 9387 9800 9802
+ 17 9419
+ 9399 25
= 9804 9805
spec 9797 9382 9798
spec 9806 9772 9807
subst 9786 9788 9388 9803 9808
refl 9782
law 9810
subst 9785 9781 9388 9809 9811
spec 9797 1 9798
spec 32 9773 9813
subst 9780 9782 9389 9812 9814
+ 9385 9514
+ 5 9816
+ 9768 9517
+ 17 9818
= 9819 25
= 9818 1
+ 3134 9384
+ 9382 9822
+ 1 9823
+ 9383 9824
+ 383 9767
+ 9399 9826
+ 5 9827
+ 9400 9828
= 9829 1
+ 9383 9823
+ 1 9831
+ 9400 9827
+ 5 9833
= 9834 8
= 9833 1
+ 9383 9822
+ 9382 9837
+ 9400 9826
+ 9399 9839
= 9840 9419
+ 9400 9426
+ 9400 1
+ 383 9843
= 9842 9844
+ 9439 1
+ 5 9846
= 9442 9847
all 9848
spec 34 9383 1977
spec 9849 3134 9850
spec 9845 9384 9851
refl 9838
law 9853
subst 9841 9837 9772 9852 9854
+ 9400 9419
+ 9399 9843
= 9856 9857
spec 9849 9382 9850
spec 9858 9822 9859
subst 9836 9838 9773 9855 9860
refl 9832
law 9862
subst 9835 9831 9773 9861 9863
+ 9400 8
+ 5 9843
= 9865 9866
spec 9849 1 9850
spec 9867 9823 9868
subst 9830 9832 9774 9864 9869
+ 9384 9514
+ 9383 9871
+ 9767 9517
+ 9400 9873
= 9874 9843
= 9873 1
+ 3134 117
+ 9382 9877
+ 1 9878
+ 610 9879
+ 383 132
+ 9399 9881
+ 5 9882
+ 9401 9883
= 9884 1
+ 610 9878
+ 1 9886
+ 9401 9882
+ 5 9888
= 9889 8
= 9888 1
+ 610 9877
+ 9382 9892
+ 9401 9881
+ 9399 9894
= 9895 9419
+ 9401 9426
+ 383 9435
= 9897 9898
+ 6457 8
+ 6457 1
+ 5 9901
= 9900 9902
all 9903
spec 34 610 1977
spec 9904 3134 9905
spec 9899 117 9906
refl 9893
law 9908
subst 9896 9892 9822 9907 9909
+ 9401 9419
+ 9399 9435
= 9911 9912
spec 9904 9382 9905
spec 9913 9877 9914
subst 9891 9893 9823 9910 9915
refl 9887
law 9917
subst 9890 9886 9823 9916 9918
+ 9401 8
+ 5 9435
= 9920 9921
spec 9904 1 9905
spec 9922 9878 9923
subst 9885 9887 9824 9919 9924
+ 117 9514
+ 610 9926
+ 132 9517
+ 9401 9928
= 9929 9435
= 9928 1
+ 117 9513
+ 1 9932
+ 132 9516
+ 5 9934
= 9935 8
= 9934 1
+ 117 3134
+ 9382 9938
+ 132 383
+ 9399 9940
= 9941 9419
= 133 9502
spec 15 117 1977
spec 9943 3134 9944
refl 9939
law 9946
subst 9942 9938 9877 9945 9947
+ 132 9419
+ 9399 133
= 9949 9950
+ 245 8
+ 5 1334
= 9952 9953
all 9954
spec 34 117 1977
spec 9955 9382 9956
spec 9951 3134 9957
subst 9937 9939 9878 9948 9958
refl 9933
law 9960
subst 9936 9932 9878 9959 9961
spec 9955 1 9956
spec 6100 9513 9963
subst 9931 9933 9879 9962 9964
refl 9927
law 9966
subst 9930 9926 9879 9965 9967
+ 9767 1
+ 9401 133
= 9969 9970
+ 6457 5
+ 9972 1
= 9973 9900
all 9974
spec 23 610 1977
spec 9975 117 9976
spec 9971 9514 9977
subst 9876 9927 9880 9968 9978
subst 9876 9880 9824 9925 9979
refl 9872
law 9981
subst 9875 9871 9824 9980 9982
+ 9768 1
+ 9400 9969
= 9984 9985
spec 9444 9384 9445
spec 9986 9514 9987
subst 9821 9872 9825 9983 9988
subst 9821 9825 9774 9870 9989
refl 9817
law 9991
subst 9820 9816 9774 9990 9992
+ 9769 1
+ 17 9984
= 9994 9995
spec 9456 9385 9457
spec 9996 9514 9997
subst 9771 9817 9775 9993 9998
subst 9771 9775 9389 9815 9999
+ 9386 9122
+ 9769 9374
= 10002 9994
= 9374 1
* 9506 1
* 9510 5
= 10006 1
* 9505 1
+ 55 10008
* 9509 5
+ 363 10010
= 10011 1
+ 1 10008
+ 5 10010
= 10014 8
= 10010 1
+ 5224 1273
* 9398 5
+ 10018 6380
= 10019 1
+ 9382 1273
+ 9399 6380
= 10022 9419
= 1544 5847
spec 66 245 1977
spec 10024 1 10025
refl 10021
law 10027
subst 10023 1273 3134 10026 10028
+ 1 6380
= 10019 10030
= 10018 1
* 132 3134
* 245 383
= 10034 1
* 3111 245
* 610 1
* 5 1273
= 10037 10038
spec 85 132 5977
spec 10039 245 10040
* 1418 245
* 5205 382
= 10043 5847
spec 5166 1 5167
refl 10042
law 10046
subst 10044 1418 3111 10045 10047
= 1 10043
spec 6384 1 6385
spec 5208 245 10050
subst 10049 10042 10033 10051 10047
subst 10035 10042 10036 10048 10052
subst 10035 10036 9382 10041 10053
* 245 6380
= 10055 1273
refl 5225
law 10057
subst 10056 1273 3134 10026 10058
* 9398 1
* 245 1544
= 10060 10061
spec 6384 245 6385
spec 10062 1 10063
subst 10032 5225 10033 10059 10064
subst 10032 10033 9382 10054 10065
refl 10017
law 10067
subst 10031 5224 9382 10066 10068
subst 10020 10021 9513 10029 10069
* 9509 1
+ 10060 1544
= 10071 10072
* 9667 1
* 9438 1
+ 10075 59
= 10074 10076
all 10077
spec 80 5174 1977
spec 10078 245 10079
spec 10073 1 10080
subst 10016 10017 9513 10070 10081
refl 10013
law 10083
subst 10015 10008 9513 10082 10084
+ 1 10010
= 10011 10086
spec 56 1 1977
refl 10009
law 10089
subst 10087 55 1 10088 10090
subst 10012 10013 9514 10085 10091
* 9510 1
+ 55 10071
= 10093 10094
spec 9717 9505 9718
spec 10095 1 10096
subst 10007 10009 9514 10092 10097
= 9374 64
subst 10099 8295 9506 9750 9377
subst 10004 10005 9514 10098 10100
refl 10001
law 10102
subst 10003 9122 9514 10101 10103
+ 1 9374
= 9380 10105
= 9371 1
= 9371 9502
= 9370 1
= 9370 70
refl 9365
law 10111
subst 10110 8295 9506 9750 10112
subst 10109 9540 9393 9585 10113
refl 9366
law 10115
subst 10108 9365 9393 10114 10116
subst 10107 9422 9386 9460 10117
+ 9366 9122
refl 10119
law 10120
subst 10106 9366 9386 10118 10121
subst 9381 10001 9766 10104 10122
subst 9381 9766 9389 10000 10123
subst 9381 9389 9359 9765 10124
subst 9373 9122 17 9379 10125
subst 9364 9366 382 9369 10126
mp 9360 9361 10127
intro 10128
mp 9357 1977 10129
intro 10130
gen 10131
mp 9351 1977 10132
intro 10133
dne 10134
mp 9348 1977 10135
intro 10136
gen 10137
mp 337 9343 10138
intro 10139
dne 10140
mp 825 9337 10141
intro 10142
intro 10143
intro 10144
gen 10145
gen 10146
gen 10147
gen 10148
gen 10149
mp 835 9330 10150
intro 10151
+ 5160 17
* 935 10153
+ 117 10154
= 10155 1
* 1 5182
* 1 4530
* 117 117
* 17 10159
* 1 10160
+ 17 4530
+ 5 10162
+ 10161 10163
+ 10158 10164
+ 10157 10165
+ 64 10166
* 5 10153
+ 10168 117
* 10169 243
+ 10170 17
= 1 10171
= 10171 1
+ 10161 10162
+ 10158 10174
+ 10157 10175
+ 64 10176
+ 10177 5
* 5 5162
* 132 132
* 117 10180
* 5 10181
+ 117 5170
+ 10182 10183
+ 5171 10184
+ 10179 10185
+ 4336 10186
+ 10187 17
= 10188 1
+ 10176 5
+ 64 10190
+ 10186 17
+ 4336 10192
+ 4336 1
= 10193 10194
= 10192 1
+ 10175 5
+ 10157 10197
+ 10185 17
+ 10179 10199
+ 10179 1
= 10200 10201
= 10199 1
+ 10174 5
+ 10158 10204
+ 10184 17
+ 5171 10206
+ 5171 1
= 10207 10208
= 10206 1
+ 10162 5
+ 10161 10211
+ 10183 17
+ 10182 10213
+ 10182 1
= 10214 10215
= 10213 1
+ 5 4530
+ 17 10218
+ 117 25
+ 17 118
= 10220 10221
spec 6101 5 6102
spec 10222 4530 10223
+ 4530 5
+ 17 10225
+ 5170 17
+ 117 10227
= 10228 118
+ 5170 1
+ 1 5170
= 10230 10231
spec 15 4530 1977
spec 10232 5 10233
refl 10226
law 10235
subst 10229 10225 10218 10234 10236
+ 10183 1
+ 117 10230
= 10238 10239
spec 6120 4530 6121
spec 10240 5 10241
subst 10217 10226 10219 10237 10242
subst 10217 10219 10163 10224 10243
refl 10212
law 10245
subst 10216 10211 10163 10244 10246
+ 10184 1
+ 10182 10238
= 10248 10249
* 245 245
* 132 10251
* 17 10252
+ 10253 5
+ 10254 1
+ 10253 8
= 10255 10256
all 10257
spec 23 10161 1977
spec 10258 10162 10259
spec 10250 5 10260
subst 10210 10212 10164 10247 10261
refl 10205
law 10263
subst 10209 10204 10164 10262 10264
+ 10185 1
+ 5171 10248
= 10266 10267
* 17 5174
+ 10269 5
+ 10270 1
+ 10269 8
= 10271 10272
all 10273
spec 23 10158 1977
spec 10274 10174 10275
spec 10268 5 10276
subst 10203 10205 10165 10265 10277
refl 10198
law 10279
subst 10202 10197 10165 10278 10280
+ 10186 1
+ 10179 10266
= 10282 10283
* 17 1041
+ 10285 5
+ 10286 1
+ 10285 8
= 10287 10288
all 10289
spec 23 10157 1977
spec 10290 10175 10291
spec 10284 5 10292
subst 10196 10198 10166 10281 10293
refl 10191
law 10295
subst 10195 10190 10166 10294 10296
+ 10187 1
+ 4336 10282
= 10298 10299
+ 10225 1
+ 4530 8
= 10301 10302
all 10303
spec 23 64 1977
spec 10304 10176 10305
spec 10300 5 10306
subst 10189 10191 10167 10297 10307
= 10171 42
= 10170 1
+ 10158 17
+ 64 10311
* 10312 6037
+ 5171 117
+ 4336 10314
* 10315 6093
= 10316 1
+ 64 10157
+ 10318 10175
+ 4336 10179
+ 10320 1
+ 4336 10201
= 10321 10322
spec 10304 10157 10305
spec 10323 10175 10324
* 64 6037
* 10311 6037
+ 10326 10327
* 4336 6093
* 10314 6093
+ 10329 10330
= 10331 1
+ 10318 10327
+ 10320 10330
= 10334 10321
= 10330 1
+ 10158 10161
+ 10337 10162
+ 5171 10182
+ 10339 1
+ 5171 10215
= 10340 10341
spec 10274 10161 10275
spec 10342 10162 10343
* 10158 6037
* 17 6037
+ 10345 10346
* 5171 6093
* 117 6093
+ 10348 10349
= 10350 1
+ 10337 10346
+ 10339 10349
= 10353 10340
= 10349 1
+ 9553 4530
* 117 51
+ 10357 5170
= 10358 10231
spec 53 17 1977
refl 10356
law 10361
subst 10359 9553 17 10360 10362
* 117 435
+ 10357 658
= 10364 10365
* 132 8
+ 2990 1418
= 10367 10368
all 10369
spec 74 17 1977
spec 10370 51 10371
spec 10366 117 10372
subst 10355 10356 10162 10363 10373
refl 10352
law 10375
subst 10354 10346 10162 10374 10376
+ 1 10349
= 10350 10378
= 10348 1
* 10158 51
* 10158 117
+ 10381 10382
* 5171 51
* 5171 132
+ 10384 10385
= 10386 1
+ 10158 10382
+ 5171 10385
= 10389 10208
= 10385 1
* 4530 117
* 1 10392
* 5170 132
* 5 10394
= 10395 59
* 5170 1
* 117 1418
= 10397 10398
all 5988
spec 86 17 1977
spec 10400 117 10401
spec 10399 117 10402
refl 10393
law 10404
subst 10396 10392 10160 10403 10405
* 5171 1
* 5 10397
= 10407 10408
spec 85 4530 5977
spec 10409 117 10410
subst 10391 10393 10161 10406 10411
refl 10388
law 10413
subst 10390 10382 10161 10412 10414
+ 1 10385
= 10386 10416
spec 53 10158 1977
refl 10383
law 10419
subst 10417 10381 10158 10418 10420
subst 10387 10388 10337 10415 10421
* 5171 435
+ 10384 10407
= 10423 10424
* 10269 8
* 10269 5
* 10269 1
+ 10427 10428
= 10426 10429
all 10430
spec 74 10158 1977
spec 10431 51 10432
spec 10425 117 10433
subst 10380 10383 10337 10422 10434
refl 10347
law 10436
subst 10379 10345 10337 10435 10437
subst 10351 10352 10338 10377 10438
* 10314 1
+ 10407 658
= 10440 10441
* 10270 1
+ 10428 59
= 10443 10444
all 10445
spec 80 10158 1977
spec 10446 17 10447
spec 10442 6037 10448
subst 10336 10347 10338 10439 10449
subst 10336 10338 10175 10344 10450
refl 10333
law 10452
subst 10335 10327 10175 10451 10453
+ 1 10330
= 10331 10455
= 10329 1
* 64 51
* 64 117
+ 10458 10459
* 4336 51
* 4336 132
+ 10461 10462
= 10463 1
+ 64 10459
+ 4336 10462
= 10466 10194
* 4336 1
* 5 70
= 10468 10469
spec 85 5 5977
spec 10470 117 10471
refl 10465
law 10473
subst 10467 10459 10157 10472 10474
+ 1 10462
= 10463 10476
spec 53 64 1977
refl 10460
law 10479
subst 10477 10458 64 10478 10480
subst 10464 10465 10318 10475 10481
* 4336 435
+ 10461 10468
= 10483 10484
* 4530 8
* 4530 5
* 4530 1
+ 10487 10488
= 10486 10489
all 10490
spec 74 64 1977
spec 10491 51 10492
spec 10485 117 10493
subst 10457 10460 10318 10482 10494
refl 10328
law 10496
subst 10456 10326 10318 10495 10497
subst 10332 10333 10319 10454 10498
* 10315 1
+ 10468 10440
= 10500 10501
* 10225 1
+ 10488 59
= 10503 10504
all 10505
spec 80 64 1977
spec 10506 10311 10507
spec 10502 6037 10508
subst 10317 10328 10319 10499 10509
subst 10317 10319 10177 10325 10510
* 10312 266
* 10315 243
= 10513 10500
= 243 1
spec 9943 51 9944
= 1 6105
= 6105 1
= 9728 198
add0 117
law 10520
refl 6072
law 10522
subst 10519 5821 117 10521 10523
addS 117 0
law 10525
subst 10518 6072 266 10524 10526
refl 6068
law 10528
subst 10517 6068 266 10527 10529
subst 10515 6068 6037 10516 10530
refl 10512
law 10532
subst 10514 266 6037 10531 10533
* 1 243
= 10170 10535
= 10169 1
+ 64 10158
+ 10538 17
+ 4336 5171
+ 10540 1
+ 4336 10208
= 10541 10542
spec 10304 10158 10305
spec 10543 17 10544
= 10169 6064
= 10168 1
* 1 10218
* 5 25
+ 4336 59
= 10549 10550
spec 73 5 9603
spec 10551 4530 10552
= 10168 59
= 10153 1
= 10153 42
spec 5196 17 5197
refl 804
law 10558
subst 10556 714 4530 10557 10559
subst 10555 10225 10218 10234 10560
refl 807
law 10562
subst 10554 804 10218 10561 10563
subst 10547 10548 10538 10553 10564
refl 808
law 10566
subst 10546 807 10538 10565 10567
subst 10537 10539 10312 10545 10568
refl 809
law 10570
subst 10536 808 10312 10569 10571
subst 10310 10512 10313 10534 10572
subst 10310 10313 10177 10511 10573
refl 810
law 10575
subst 10309 809 10177 10574 10576
subst 10173 10178 10167 10308 10577
subst 10172 810 10167 10578 10576
+ 10161 10218
+ 10158 10580
+ 10157 10581
+ 64 10582
+ 17 10583
+ 17 5170
+ 10182 10585
+ 5171 10586
+ 10179 10587
+ 4336 10588
+ 117 10589
= 10590 1
+ 17 10582
+ 64 10592
+ 117 10588
+ 4336 10594
= 10595 10194
= 10594 1
+ 17 10581
+ 10157 10598
+ 117 10587
+ 10179 10600
= 10601 10201
= 10600 1
+ 17 10580
+ 10158 10604
+ 117 10586
+ 5171 10606
= 10607 10208
= 10606 1
+ 10161 10219
+ 117 10585
+ 10182 10611
= 10612 10215
refl 10610
law 10614
subst 10613 10219 10163 10224 10615
+ 117 10215
+ 10182 118
= 10617 10618
spec 6101 10161 6102
spec 10619 10218 10620
subst 10609 10610 10164 10616 10621
refl 10605
law 10623
subst 10608 10604 10164 10622 10624
+ 117 10208
+ 5171 118
= 10626 10627
spec 6101 10158 6102
spec 10628 10580 10629
subst 10603 10605 10165 10625 10630
refl 10599
law 10632
subst 10602 10598 10165 10631 10633
+ 117 10201
+ 10179 118
= 10635 10636
spec 6101 10157 6102
spec 10637 10581 10638
subst 10597 10599 10166 10634 10639
refl 10593
law 10641
subst 10596 10592 10166 10640 10642
+ 117 10194
+ 4336 118
= 10644 10645
spec 6101 64 6102
spec 10646 10582 10647
subst 10591 10593 10167 10643 10648
= 10155 118
= 10154 1
+ 1 568
+ 51 10652
* 10653 10218
+ 5 5177
+ 51 10655
* 10656 10585
= 10657 1
+ 10157 10337
+ 64 10659
+ 10218 10660
+ 10179 10339
+ 4336 10662
+ 10585 10663
= 10664 1
+ 10161 4530
+ 10158 10666
+ 10157 10667
+ 64 10668
+ 5 10669
+ 10182 5170
+ 5171 10671
+ 10179 10672
+ 4336 10673
+ 17 10674
= 10675 1
+ 5 10668
+ 64 10677
+ 17 10673
+ 4336 10679
= 10680 10194
= 10679 1
+ 5 10667
+ 10157 10683
+ 17 10672
+ 10179 10685
= 10686 10201
= 10685 1
+ 5 10666
+ 10158 10689
+ 17 10671
+ 5171 10691
= 10692 10208
+ 17 10215
+ 10182 25
= 10694 10695
spec 9797 10161 9798
spec 10696 4530 10697
refl 10690
law 10699
subst 10693 10689 10580 10698 10700
+ 17 10208
+ 5171 25
= 10702 10703
spec 9797 10158 9798
spec 10704 10666 10705
subst 10688 10690 10581 10701 10706
refl 10684
law 10708
subst 10687 10683 10581 10707 10709
+ 17 10201
+ 10179 25
= 10711 10712
spec 9797 10157 9798
spec 10713 10667 10714
subst 10682 10684 10582 10710 10715
refl 10678
law 10717
subst 10681 10677 10582 10716 10718
+ 17 10194
+ 4336 25
= 10720 10721
spec 9797 64 9798
spec 10722 10668 10723
subst 10676 10678 10583 10719 10724
+ 4530 10660
+ 5 10726
+ 5170 10663
+ 17 10728
= 10729 25
= 10728 1
+ 4530 10659
+ 64 10732
+ 5170 10662
+ 4336 10734
= 10735 10194
= 10734 1
+ 4530 10337
+ 10157 10738
+ 5170 10339
+ 10179 10740
= 10741 10201
= 10740 1
+ 4530 10161
+ 10158 10744
+ 5170 10182
+ 5171 10746
= 10747 10208
spec 10232 10161 10233
refl 10745
law 10750
subst 10748 10744 10666 10749 10751
+ 5170 10208
+ 5171 10230
= 10753 10754
+ 5174 8
+ 5174 1
+ 5 10757
= 10756 10758
all 10759
spec 34 4530 1977
spec 10760 10158 10761
spec 10755 10161 10762
subst 10743 10745 10667 10752 10763
refl 10739
law 10765
subst 10742 10738 10667 10764 10766
+ 5170 10201
+ 10179 10230
= 10768 10769
spec 10760 10157 10761
spec 10770 10337 10771
subst 10737 10739 10668 10767 10772
refl 10733
law 10774
subst 10736 10732 10668 10773 10775
+ 5170 10194
+ 4336 10230
= 10777 10778
spec 10760 64 10761
spec 10779 10659 10780
subst 10731 10733 10669 10776 10781
refl 10727
law 10783
subst 10730 10726 10669 10782 10784
+ 10585 1
+ 17 10230
= 10786 10787
spec 9456 4530 9457
spec 10788 10660 10789
subst 10665 10727 10670 10785 10790
subst 10665 10670 10583 10725 10791
* 51 10218
* 10652 10218
+ 10793 10794
* 51 10585
* 10655 10585
+ 10796 10797
= 10798 1
+ 10218 10794
+ 10585 10797
= 10801 10786
= 10797 1
+ 10157 10161
+ 10538 10804
+ 10179 10182
+ 10540 10806
= 10807 1
+ 10158 10804
+ 64 10809
+ 5171 10806
+ 4336 10811
= 10812 10194
+ 5171 10201
+ 10179 10208
= 10814 10815
+ 10269 1
+ 5 10817
= 10272 10818
all 10819
spec 34 10158 1977
spec 10820 10157 10821
spec 10816 10161 10822
refl 10810
law 10824
subst 10813 10809 10659 10823 10825
spec 10543 10804 10544
subst 10808 10810 10660 10826 10827
* 568 10218
+ 10548 10829
* 5 10585
* 5177 10585
+ 10831 10832
= 10833 1
+ 10538 10829
+ 10540 10832
= 10836 10541
= 10832 1
* 568 5
* 568 4530
+ 10839 10840
* 5177 17
* 5177 5170
+ 10842 10843
= 10844 1
+ 10157 10840
+ 10179 10843
= 10847 10201
= 10843 1
* 117 4530
* 1 10850
* 132 5170
* 5 10852
= 10853 59
= 10852 1
* 714 117
* 5160 132
= 10857 3111
refl 10856
law 10859
subst 10858 714 4530 10557 10860
= 1 10857
* 5160 1
* 132 658
= 10863 10864
spec 5209 17 5210
spec 10865 117 10866
subst 10862 10856 10850 10867 10860
subst 10855 10856 10392 10861 10868
subst 10855 10392 10160 10403 10869
refl 10851
law 10871
subst 10854 10850 10160 10870 10872
spec 5976 4530 5978
subst 10849 10851 10161 10873 10874
refl 10846
law 10876
subst 10848 10840 10161 10875 10877
+ 1 10843
= 10844 10879
= 10842 1
* 1 153
* 5 151
= 10883 59
refl 10882
law 10885
subst 10884 153 5182 5198 10886
spec 5976 5 5978
subst 10881 10882 10157 10887 10888
refl 10841
law 10890
subst 10880 10839 10157 10889 10891
subst 10845 10846 10804 10878 10892
* 5177 25
+ 10842 5974
= 10894 10895
* 5179 8
* 5179 5
* 5179 1
+ 10898 10899
= 10897 10900
all 10901
spec 74 568 1977
spec 10902 5 10903
spec 10896 4530 10904
subst 10838 10841 10804 10893 10905
refl 10835
law 10907
subst 10837 10829 10804 10906 10908
+ 1 10832
= 10833 10910
refl 10830
law 10912
subst 10911 10548 10538 10553 10913
subst 10834 10835 10805 10909 10914
* 10655 1
+ 59 5974
= 10916 10917
spec 79 568 9628
spec 10918 10218 10919
subst 10803 10830 10805 10915 10920
subst 10803 10805 10660 10828 10921
refl 10800
law 10923
subst 10802 10794 10660 10922 10924
+ 1 10797
= 10798 10926
= 10796 1
* 51 4530
+ 363 10929
* 51 5170
+ 6778 10931
= 10932 1
+ 5 10929
+ 17 10931
= 10935 25
spec 56 4530 1977
refl 10934
law 10938
subst 10936 10929 4530 10937 10939
+ 1 10931
= 10932 10941
spec 56 5 1977
refl 10930
law 10944
subst 10942 363 5 10943 10945
subst 10933 10934 10218 10940 10946
* 51 25
+ 6778 55
= 10948 10949
* 51 8
+ 363 55
= 10951 10952
all 10953
spec 74 51 1977
spec 10954 5 10955
spec 10950 4530 10956
subst 10928 10930 10218 10947 10957
refl 10795
law 10959
subst 10927 10793 10218 10958 10960
subst 10799 10800 10661 10925 10961
* 10656 1
+ 55 10916
= 10963 10964
spec 9717 10652 9718
spec 10965 10218 10966
subst 10658 10795 10661 10962 10967
subst 10658 10661 10583 10792 10968
* 10653 804
* 10656 10153
= 10971 10963
refl 10970
law 10973
subst 10972 804 10218 10561 10974
* 1 10153
= 10154 10976
= 935 1
+ 10652 51
+ 10655 51
= 10980 1
+ 51 568
+ 1 10982
+ 5 435
+ 51 8
= 10984 10985
spec 34 1 1977
spec 33 51 10987
spec 10986 568 10988
+ 568 51
+ 1 10990
+ 5177 51
+ 5 10992
= 10993 8
+ 5177 1
+ 1 5177
= 10995 10996
spec 15 568 1977
spec 10997 51 10998
refl 10991
law 11000
subst 10994 10990 10982 10999 11001
+ 10655 1
+ 5 10995
= 11003 11004
spec 22 568 9498
spec 11005 51 11006
subst 10981 10991 10983 11002 11007
subst 10981 10983 10653 10989 11008
s 10652
= 1 10980
+ 10652 0
s 11012
+ 10655 0
s 11014
= 11015 198
add0 10652
law 11017
refl 11013
law 11019
subst 11016 11012 10652 11018 11020
addS 10652 0
law 11022
subst 10981 11013 11010 11021 11023
refl 10979
law 11025
subst 11011 10979 11010 11024 11026
= 935 198
= 251 1
* 6037 1
* 6093 5
= 11031 1
+ 55 658
+ 363 2990
= 11034 1
+ 1 658
+ 5 2990
= 11037 8
refl 11036
law 11039
subst 11038 658 568 5981 11040
+ 1 2990
= 11034 11042
refl 11033
law 11044
subst 11043 55 1 10088 11045
subst 11035 11036 10652 11041 11046
* 6093 1
+ 55 1418
= 11048 11049
spec 9717 117 9718
spec 11050 1 11051
subst 11032 11033 10652 11047 11052
= 251 64
refl 271
law 11055
subst 11054 266 6037 10531 11056
subst 11029 11030 10652 11053 11057
refl 803
law 11059
subst 11028 271 10652 11058 11060
subst 10978 11010 10979 11027 11061
subst 10978 10979 10653 11009 11062
refl 805
law 11064
subst 10977 803 10653 11063 11065
subst 10651 10970 10654 10975 11066
subst 10651 10654 10583 10969 11067
refl 806
law 11069
subst 10650 805 10583 11068 11070
subst 10156 10584 10167 10649 11071
subst 10156 10167 810 10579 11072
gen 11073
gen 11074
gen 11075
gen 11076
mp 815 10152 11077
intro 11078
imp 784 8911
all 11080
imp 11081 89
all 11082
imp 11083 89
imp 209 11084
all 11085
spec 11085 1 1977
spec 97 1 1977
mp 97 11087 11088
intro 11089
imp 283 8911
all 11091
imp 11092 89
all 11093
imp 11094 89
imp 239 11095
imp 11085 11096
all 11097
= 7 0
imp 11099 89
all 11100
imp 11101 89
imp 11102 793
all 11103
imp 11104 89
all 11105
imp 11106 89
imp 102 11107
ind 11085
* 6 117
s 11110
* 11111 1
* 299 0
s 11113
= 11112 11114
imp 11115 89
all 11116
imp 11117 89
imp 11102 11118
all 11119
spec 11105 0 1977
spec 186 1 1977
imp 102 191
imp 381 11123
= 406 17
imp 11125 89
all 11126
imp 11127 89
imp 113 6870
imp 11128 11129
all 11130
spec 130 198 1977
spec 11131 0 11132
spec 11124 1 11133
mp 11102 11134 1977
mp 102 11135 3002
mp 185 11122 11136
intro 11137
dne 11138
intro 11139
gen 11140
mp 11120 11121 11141
intro 11142
intro 11143
mp 11108 11109 11144
spec 8844 5 8845
mp 107 11146 8847
mp 239 11147 1977
mp 209 1977 11148
= 7 243
imp 11150 89
all 11151
imp 11152 89
* 8326 17
s 11154
= 8921 11155
imp 11156 89
all 11157
imp 11158 89
imp 11153 11159
all 11160
imp 11161 89
all 11162
imp 11163 89
* 745 5
= 11165 9123
imp 11166 89
all 11167
imp 11168 89
imp 11169 89
all 11170
= 118 117
imp 11172 89
all 11173
imp 11174 89
* 859 5
= 11176 9135
imp 11177 89
all 11178
imp 11179 89
imp 11180 89
all 11181
imp 11182 89
imp 8902 11183
imp 9061 11184
imp 8324 11185
imp 8321 11186
imp 7879 2015
imp 649 11188
all 11189
* 954 5
s 9161
= 11191 11192
imp 11193 89
all 11194
imp 11195 89
imp 11196 89
all 11197
imp 11198 89
imp 239 11199
imp 8451 11200
imp 11190 11201
imp 8370 11202
all 11203
= 435 469
imp 11205 89
all 11206
imp 11207 89
imp 729 2131
imp 649 11209
all 11210
* 986 5
* 7596 1
s 11213
= 11212 11214
imp 11215 89
all 11216
imp 11217 89
imp 11218 89
all 11219
imp 11220 89
imp 239 11221
imp 740 11222
imp 11211 11223
imp 11208 11224
all 11225
all 11226
spec 761 117 1977
spec 11227 17 11228
spec 11204 17 11229
spec 11187 5 11230
mp 725 11231 1977
mp 736 11232 1977
spec 97 17 1977
mp 11175 11233 11234
mp 1008 11235 1977
= 7 246
imp 11237 89
all 11238
imp 11239 89
* 9266 17
s 11241
= 9298 11242
imp 11243 89
all 11244
imp 11245 89
imp 11240 11246
all 11247
imp 11248 89
all 11249
imp 11250 89
= 7 464
imp 11252 89
all 11253
imp 11254 89
* 8595 1
* 8626 17
s 11257
= 11256 11258
imp 11259 89
all 11260
imp 11261 89
imp 11255 11262
all 11263
imp 11264 89
all 11265
imp 11266 89
* 132 11242
+ 11268 17
* 9266 11269
s 11270
= 9298 11271
imp 11272 89
all 11273
imp 11274 89
imp 11240 11275
all 11276
* 17 9123
+ 11278 1
spec 11265 11279 1977
* 986 1
= 11281 5
imp 11282 89
all 11283
imp 11284 89
s 9374
* 8975 11286
* 117 11286
+ 11288 5
* 8326 11289
s 11290
= 1 11271
* 9266 1
s 11293
* 132 11294
+ 11295 1
* 9266 11296
s 11297
* 9268 11294
= 11298 11299
* 8626 1
s 11301
* 5 11302
+ 11303 1
* 8626 11304
s 11305
* 8626 5
s 11307
* 11308 11302
= 11306 11309
all 11310
spec 772 8326 1977
spec 11311 117 11312
spec 11300 5 11313
refl 11291
law 11315
subst 11292 11291 11287 11314 11316
imp 1745 89
* 9268 11242
= 9298 11319
imp 11320 89
all 11321
imp 11322 89
* 8626 245
s 11324
= 11281 11325
imp 11326 89
all 11327
imp 11328 89
* 11325 5
= 11281 11330
imp 11331 89
all 11332
imp 11333 89
imp 11329 11334
= 9218 17
imp 11336 89
all 11337
imp 11338 89
= 9218 69
imp 11340 89
all 11341
imp 11342 89
imp 11339 11343
all 11344
* 198 382
s 11346
spec 669 11347 1977
spec 11345 8975 11348
spec 11335 11286 11349
= 7 245
imp 11351 89
all 11352
imp 11353 89
= 11256 11325
imp 11355 89
all 11356
imp 11357 89
imp 9295 11358
spec 11359 1 1977
spec 215 1 1977
spec 214 132 11361
spec 672 1 1977
spec 671 132 11363
mp 11240 11364 1977
mp 3588 11362 11365
mp 11318 11366 1977
mp 11354 11360 11367
mp 9302 11350 11368
mp 11323 1977 11369
intro 11370
* 8626 117
s 11372
* 11325 11373
= 11256 11374
imp 11375 89
all 11376
imp 11377 89
subst 2821 1 132 1977 2823
* 464 521
s 11380
* 11381 1
= 11382 5
imp 11383 89
all 11384
imp 11385 89
* 11286 8975
= 1 11319
* 9268 1
* 1 9268
= 11389 11390
spec 66 8975 1977
spec 11391 11286 11392
refl 11287
law 11394
subst 11388 11287 11387 11393 11395
* 7566 1
= 11397 11242
imp 11398 89
all 11399
imp 11400 89
= 11382 11373
imp 11402 89
all 11403
imp 11404 89
* 11373 5
= 11382 11406
imp 11407 89
all 11408
imp 11409 89
imp 11405 11410
* 1286 991
s 11412
* 11413 1
= 11414 17
imp 11415 89
all 11416
imp 11417 89
= 11414 69
imp 11419 89
all 11420
imp 11421 89
imp 11418 11422
all 11423
spec 669 7537 1977
spec 11424 11286 11425
spec 11411 8975 11426
* 7537 17
= 11428 11286
spec 11399 17 1977
mp 11429 11430 1977
intro 11431
mp 11401 11427 11432
subst 11386 11387 11287 11396 11433
subst 11378 132 1 11379 11434
mp 11323 1977 11435
intro 11436
mp 11318 11371 11437
intro 11438
dne 11439
subst 11285 11287 11291 11317 11440
intro 11441
gen 11442
mp 11277 11280 11443
intro 11444
mp 11267 1977 11445
intro 11446
gen 11447
mp 11168 1977 11448
intro 11449
dne 11450
mp 11251 1977 11451
intro 11452
gen 11453
mp 11171 11236 11454
intro 11455
dne 11456
mp 11164 1977 11457
intro 11458
gen 11459
mp 11083 11149 11460
intro 11461
dne 11462
intro 11463
intro 11464
gen 11465
mp 11098 11145 11466
mp 11086 11090 11467
intro 11468
intro 11469
gen 11470
gen 11471
mp 802 11079 11472
intro 11473
s 153
* 17 11475
+ 11476 5
* 117 11477
s 11478
= 11479 1
* 17 17
* 5 11481
* 1 11482
+ 1369 4336
+ 11483 11484
+ 51 11485
s 714
* 11487 11475
= 1 11488
= 11488 1
+ 51 4336
+ 51 1369
* 11491 11492
+ 51 4530
+ 51 5182
* 11494 11495
= 11496 1
+ 11483 4336
+ 11492 11498
* 5 10160
+ 11500 4530
+ 11495 11501
= 11502 1
+ 1369 11498
+ 51 11504
+ 5182 11501
+ 51 11506
= 11507 435
+ 11500 1
+ 5182 11509
+ 5182 1
+ 11500 11511
= 11510 11512
+ 5162 8
+ 5162 1
+ 5 11515
= 11514 11516
all 11517
spec 34 1369 1977
spec 11518 11483 11519
spec 11513 4336 11520
refl 11505
law 11522
subst 11508 11504 11485 11521 11523
+ 11495 1
+ 51 11511
= 11525 11526
+ 9713 1
= 11528 10985
all 11529
spec 23 51 1977
spec 11530 1369 11531
spec 11527 11498 11532
subst 11503 11505 11486 11524 11533
* 51 11492
* 4336 11492
+ 11535 11536
* 51 11495
* 4530 11495
+ 11538 11539
= 11540 1
+ 11492 11536
+ 11495 11539
= 11543 11525
= 11539 1
+ 4336 11483
+ 4530 1
+ 1 4530
= 11547 11548
spec 15 4336 1977
spec 11549 11483 11550
* 4336 1369
+ 10461 11552
* 4530 51
* 4530 5182
+ 11554 11555
= 11556 1
+ 4336 11552
+ 4530 11555
= 11559 11547
= 11555 1
* 1 11481
* 5 11562
* 5 10159
* 17 11564
= 11565 1
* 64 11481
spec 10470 11481 10471
* 59 11481
* 69 10159
* 1 10159
= 11570 11571
= 70 1369
spec 66 5 1977
spec 11573 1 11574
refl 11569
law 11576
subst 11572 59 64 11575 11577
= 1 11570
spec 5190 1 5191
spec 84 11481 11580
subst 11579 11569 11563 11581 11577
subst 11566 11569 11567 11578 11582
subst 11566 11567 11483 11568 11583
* 17 1369
* 5 11585
* 117 5182
* 17 11587
= 11588 70
= 11587 1
* 1369 17
* 5182 1
* 5 658
= 11592 11593
spec 85 17 5977
spec 11594 17 11595
* 70 17
* 153 117
= 11598 568
= 658 568
spec 66 17 1977
spec 11600 1 11601
refl 11597
law 11603
subst 11599 70 1369 11602 11604
= 1 11598
spec 10400 1 10401
spec 5189 17 11607
subst 11606 11597 11585 11608 11604
subst 11590 11597 11591 11605 11609
subst 11590 11591 11562 11596 11610
refl 11586
law 11612
subst 11589 11585 11562 11611 11613
* 17 658
= 10488 11615
spec 5190 17 5191
spec 11616 1369 11617
subst 11561 11586 11563 11614 11618
subst 11561 11563 11483 11584 11619
refl 11558
law 11621
subst 11560 11552 11483 11620 11622
+ 1 11555
= 11556 11624
spec 53 4336 1977
refl 11553
law 11627
subst 11625 10461 4336 11626 11628
subst 11557 11558 11546 11623 11629
* 4530 435
+ 11554 10488
= 11631 11632
* 5170 8
+ 5173 10397
= 11634 11635
all 11636
spec 74 4336 1977
spec 11637 51 11638
spec 11633 1369 11639
subst 11545 11553 11546 11630 11640
subst 11545 11546 11498 11551 11641
refl 11542
law 11643
subst 11544 11536 11498 11642 11644
+ 1 11539
= 11540 11646
= 11538 1
* 51 51
* 51 1369
+ 11649 11650
* 51 5182
+ 11649 11652
= 11653 1
+ 51 11650
+ 51 11652
= 11656 435
spec 56 1369 1977
refl 11655
law 11659
subst 11657 11650 1369 11658 11660
+ 1 11652
= 11653 11662
spec 56 51 1977
refl 11651
law 11665
subst 11663 11649 51 11664 11666
subst 11654 11655 11492 11661 11667
* 51 435
+ 11649 55
= 11669 11670
spec 10954 51 10955
spec 11671 1369 11672
subst 11648 11651 11492 11668 11673
refl 11537
law 11675
subst 11647 11535 11492 11674 11676
subst 11541 11542 11499 11645 11677
* 11494 1
+ 55 10488
= 11679 11680
spec 9717 4336 9718
spec 11681 11492 11682
subst 11497 11537 11499 11678 11683
subst 11497 11499 11486 11534 11684
* 11491 763
* 11494 11475
= 11687 11679
= 11475 1
+ 1369 51
+ 1 5182
= 11511 11691
spec 15 1369 1977
spec 11692 51 11693
s 1369
+ 5182 51
= 1 11696
= 11696 1
+ 1369 0
s 11699
+ 5182 0
s 11701
= 11702 198
add0 1369
law 11704
refl 11700
law 11706
subst 11703 11699 1369 11705 11707
addS 1369 0
law 11709
subst 11698 11700 11695 11708 11710
refl 11690
law 11712
subst 11697 11690 11695 11711 11713
= 11475 198
refl 763
law 11716
subst 11715 70 1369 11602 11717
subst 11689 11695 11690 11714 11718
subst 11689 11690 11492 11694 11719
refl 11686
law 11721
subst 11688 763 11492 11720 11722
* 1 11475
= 11488 11724
= 11487 1
+ 4336 51
spec 11549 51 11550
s 4336
+ 4530 51
= 1 11730
= 11730 1
+ 4336 0
s 11733
+ 4530 0
s 11735
= 11736 198
add0 4336
law 11738
refl 11734
law 11740
subst 11737 11733 4336 11739 11741
addS 4336 0
law 11743
subst 11732 11734 11729 11742 11744
refl 11727
law 11746
subst 11731 11727 11729 11745 11747
= 11487 198
spec 11600 5 11601
refl 768
law 11751
subst 11749 69 4336 11750 11752
subst 11726 11729 11727 11748 11753
subst 11726 11727 11491 11728 11754
refl 769
law 11756
subst 11725 768 11491 11755 11757
subst 11490 11686 11493 11723 11758
subst 11490 11493 11486 11685 11759
subst 11489 769 11486 11760 11757
+ 11485 51
+ 5182 4530
+ 11500 11763
+ 11764 51
= 11765 1
+ 51 11484
+ 11483 11767
+ 11500 435
+ 51 11509
= 11769 11770
* 17 10181
+ 11772 8
+ 11772 1
+ 5 11774
= 11773 11775
all 11776
spec 34 11483 1977
spec 11777 51 11778
spec 11771 11484 11779
+ 11484 51
+ 11483 11781
+ 11763 51
+ 11500 11783
= 11784 11509
= 11783 1
+ 1369 11491
+ 5182 435
= 11788 11526
spec 11518 51 11519
spec 11789 4336 11790
+ 1369 11727
+ 5182 11730
= 11793 11511
refl 11792
law 11795
subst 11794 11727 11491 11728 11796
+ 11763 1
+ 5182 11547
= 11798 11799
+ 5162 5
+ 11801 1
= 11802 11514
all 11803
spec 23 1369 1977
spec 11804 4336 11805
spec 11800 51 11806
subst 11786 11792 11787 11797 11807
subst 11786 11787 11767 11791 11808
refl 11782
law 11810
subst 11785 11781 11767 11809 11811
+ 11764 1
+ 11500 11798
= 11813 11814
+ 11772 5
+ 11816 1
= 11817 11773
all 11818
spec 23 11483 1977
spec 11819 11484 11820
spec 11815 51 11821
subst 11766 11782 11768 11812 11822
subst 11766 11768 11486 11780 11823
s 11485
= 1 11765
+ 11485 0
s 11827
+ 11764 0
s 11829
= 11830 198
add0 11485
law 11832
refl 11828
law 11834
subst 11831 11827 11485 11833 11835
addS 11485 0
law 11837
subst 11766 11828 11825 11836 11838
refl 11762
law 11840
subst 11826 11762 11825 11839 11841
= 11479 198
= 11478 1
* 1 4336
+ 11845 5
+ 1 11846
* 17 11847
* 5 4530
+ 11849 17
+ 5 11850
* 117 11851
= 11852 1
* 17 11846
+ 70 11854
* 117 11850
+ 153 11856
= 11857 1
+ 1369 11854
+ 5182 11856
= 11860 11511
= 11856 1
* 17 11845
+ 11863 69
* 117 11849
+ 11865 714
= 11866 1
+ 11483 69
+ 11500 714
= 11869 11509
refl 11868
law 11871
subst 11870 69 4336 11750 11872
+ 1 714
= 11866 11874
= 11865 1
* 17 4336
* 1 11877
* 5 10850
= 11879 59
= 10850 1
* 4336 17
spec 11616 17 11617
* 69 17
= 10856 568
refl 11884
law 11886
subst 11885 69 4336 11750 11887
= 1 10856
* 117 70
= 1225 11890
spec 10400 5 10401
spec 11891 17 11892
subst 11889 11884 11877 11893 11887
subst 11881 11884 11882 11888 11894
subst 11881 11882 11482 11883 11895
refl 11878
law 11897
subst 11880 11877 11482 11896 11898
* 1369 4336
spec 11594 4336 11595
* 70 4336
* 153 4530
= 11903 10158
refl 11902
law 11905
subst 11904 70 1369 11602 11906
= 1 11903
spec 5189 4336 11607
subst 11908 11902 11863 11909 11906
subst 11876 11902 11900 11907 11910
subst 11876 11900 11878 11901 11911
subst 11876 11878 11483 11899 11912
refl 11864
law 11914
subst 11875 11863 11483 11913 11915
subst 11867 11868 11498 11873 11916
+ 11849 1
* 117 11918
+ 11865 658
= 11919 11920
spec 10370 11845 10371
spec 11921 5 11922
subst 11862 11864 11498 11917 11923
refl 11859
law 11925
subst 11861 11854 11498 11924 11926
+ 1 11856
= 11857 11928
refl 11855
law 11930
subst 11929 70 1369 11602 11931
subst 11858 11859 11504 11927 11932
spec 10370 1 10371
spec 9566 11846 11934
subst 11853 11855 11504 11933 11935
subst 11853 11504 11485 11521 11936
= 11478 658
= 11477 1
+ 11846 1
+ 11850 5
= 11941 1
+ 11845 13
+ 11849 8
+ 5 11918
= 11944 11945
* 17 5170
+ 11947 8
+ 11947 1
+ 5 11949
= 11948 11950
all 11951
spec 34 11845 1977
spec 11952 1 11953
spec 11946 5 11954
+ 11845 8
+ 11849 18
= 11957 11918
refl 11956
law 11959
subst 11958 8 13 9755 11960
+ 11850 1
+ 11849 25
= 11962 11963
+ 11947 5
+ 11965 1
= 11966 11948
all 11967
spec 23 11845 1977
spec 11968 5 11969
spec 11964 1 11970
subst 11942 11956 11943 11961 11971
subst 11942 11943 11847 11955 11972
= 11477 13
= 11476 1
* 5 11492
* 17 11495
= 11977 1
+ 5 11845
spec 8880 11845 8881
* 5 1369
+ 9550 11981
* 17 5182
+ 9553 11983
= 11984 1
+ 5 11981
+ 17 11983
= 11987 25
= 11983 1
* 64 17
spec 10470 17 10471
* 59 17
* 69 117
= 11993 568
refl 11992
law 11995
subst 11994 59 64 11575 11996
= 1 11993
spec 84 17 11580
subst 11998 11992 11981 11999 11996
subst 11989 11992 11990 11997 12000
subst 11989 11990 11845 11991 12001
refl 11986
law 12003
subst 11988 11981 11845 12002 12004
+ 1 11983
= 11984 12006
refl 11982
law 12008
subst 12007 9550 5 5801 12009
subst 11985 11986 11979 12005 12010
spec 9582 1369 9583
subst 11978 11982 11979 12011 12012
subst 11978 11979 11846 11980 12013
= 11476 70
refl 764
law 12016
subst 12015 763 11492 11720 12017
subst 11975 11976 11846 12014 12018
refl 765
law 12020
subst 11974 764 11846 12019 12021
subst 11939 11940 11847 11973 12022
refl 766
law 12024
subst 11938 765 11847 12023 12025
subst 11844 11848 11485 11937 12026
refl 767
law 12028
subst 11843 766 11485 12027 12029
subst 11480 11825 11762 11842 12030
subst 11480 11762 11486 11824 12031
subst 11480 11486 769 11761 12032
gen 12033
gen 12034
gen 12035
mp 773 11474 12036
intro 12037
* 6885 5
* 7537 1
s 12040
= 12039 12041
imp 12042 89
all 12043
imp 12044 89
imp 12045 89
all 12046
imp 12047 89
= 58 245
imp 12049 89
all 12050
spec 8323 198 1977
spec 439 1 1977
mp 439 12052 12053
= 118 132
imp 12055 89
all 12056
imp 12057 89
imp 905 191
imp 8162 12059
spec 11131 17 11132
spec 12060 117 12061
+ 198 5
= 12063 17
spec 782 5 1977
+ 6 17
= 12066 1
+ 51 13
+ 173 5
= 1 12069
= 12069 1
+ 6035 5
= 12072 1
+ 51 18
= 12074 435
refl 10985
law 12076
subst 12075 8 13 9755 12077
+ 6035 1
+ 51 25
= 12079 12080
spec 11530 5 11531
spec 12081 1 12082
subst 12073 10985 12068 12078 12083
= 12069 13
= 173 1
+ 5 51
spec 8880 51 8881
= 1 6063
= 6063 1
+ 5 0
s 12091
= 6071 198
add0 5
law 12094
refl 12092
law 12096
subst 12093 12091 5 12095 12097
addS 5 0
law 12099
subst 12090 12092 6 12098 12100
refl 12087
law 12102
subst 12089 12087 6 12101 12103
subst 12086 12087 9713 12088 12104
refl 7
law 12106
subst 12085 6 9713 12105 12107
subst 12071 11528 12068 12084 12108
subst 12070 7 12068 12109 12107
+ 435 5
spec 11530 1 11531
spec 11529 5 12112
= 12066 42
= 6 1
+ 1 51
spec 15 1 1977
spec 14 51 12117
= 1 12087
= 12087 1
+ 1 0
s 12121
= 12092 198
add0 1
law 12124
refl 12122
law 12126
subst 12123 12121 1 12125 12127
addS 1 0
law 12129
subst 12120 12122 198 12128 12130
refl 12116
law 12132
subst 12119 12116 198 12131 12133
subst 12115 12116 435 12118 12134
refl 12063
law 12136
subst 12114 198 435 12135 12137
subst 12067 12111 12068 12113 12138
subst 12067 12068 7 12110 12139
subst 12067 7 17 1977 12140
mp 12064 12065 12141
intro 12142
mp 784 12062 12143
mp 12058 12144 1977
mp 8902 12054 12145
* 8473 5
s 11397
= 12147 12148
imp 12149 89
all 12150
imp 12151 89
imp 12152 89
all 12153
imp 12154 89
* 6885 1
* 6884 6884
* 6884 12157
s 12158
= 12156 12159
imp 12160 89
all 12161
= 435 6884
imp 12163 89
all 12164
imp 12165 89
spec 712 741 1977
= 435 251
imp 12168 89
all 12169
imp 12170 89
imp 649 12171
imp 9069 12172
spec 656 173 1977
spec 12173 245 12174
mp 9065 12175 9100
mp 8370 12176 1977
mp 12166 12167 12177
* 246 521
s 12179
* 12180 5
s 11382
= 12181 12182
imp 12183 89
all 12184
imp 12185 89
imp 12186 89
all 12187
imp 12188 89
* 243 17
* 243 8472
* 12190 12191
+ 12192 5
* 8473 12193
= 12194 12148
imp 12195 89
all 12196
imp 12197 89
* 266 6884
* 1985 12199
+ 12200 1
spec 12187 12201 1977
* 6885 12201
* 7537 12200
s 12204
= 12203 12205
spec 12196 12200 1977
= 12194 1
* 6885 12200
+ 12209 12156
* 8473 12192
+ 12211 12147
= 12212 1
+ 12209 12159
* 8472 8472
* 8472 12215
s 12216
+ 12211 12217
= 12218 1
* 858 12200
s 12220
+ 12209 12221
* 7450 12192
s 12223
+ 12211 12224
= 12225 1
+ 6885 858
* 12227 12200
s 12228
+ 8473 7450
* 12230 12192
s 12231
* 1 12192
s 12233
= 12232 12234
= 1 7566
= 7566 1
+ 266 173
* 12238 382
s 12239
+ 243 266
* 12241 469
s 12242
= 12243 1
+ 6884 858
s 12245
= 1 12230
+ 8473 1
+ 8472 1
s 12249
= 12248 12250
spec 11 6884 1977
spec 12251 858 12252
refl 12227
law 12254
subst 12247 12227 12246 12253 12255
= 12243 198
* 12241 1
+ 254 271
= 12258 12259
+ 246 5
* 12261 1
* 246 1
+ 12263 59
= 12262 12264
all 12265
spec 80 266 1977
spec 12266 173 12267
spec 12260 382 12268
refl 12240
law 12270
subst 12257 12239 12245 12269 12271
subst 12244 12246 12227 12256 12272
s 5870
= 7566 12274
+ 266 17
s 12276
= 1 12241
addS 266 17
law 12279
refl 12238
law 12281
subst 12278 12238 12277 12280 12282
= 246 198
+ 243 117
= 1 12285
refl 12276
law 12287
subst 12286 12276 132 1977 12288
refl 243
law 12290
subst 12284 132 12276 12289 12291
subst 9724 12277 12238 12283 12292
refl 7537
law 12294
subst 12275 243 12238 12293 12295
subst 12237 12240 12227 12273 12296
subst 12236 7537 12227 12297 12295
refl 12229
law 12299
subst 12235 12227 7537 12298 12300
+ 12209 12220
s 12302
+ 12211 12223
s 12304
= 12305 198
= 1 12231
* 12230 1
* 8473 1
* 7450 1
+ 12309 12310
= 12308 12311
+ 12180 5
* 12313 1
* 12180 1
+ 12315 59
= 12314 12316
all 12317
spec 80 6885 1977
spec 12318 858 12319
spec 12312 12200 12320
refl 12228
law 12322
subst 12307 12228 12302 12321 12323
refl 12303
law 12325
subst 12306 12302 12228 12324 12326
addS 12209 12220
law 12328
subst 12226 12303 12229 12327 12329
subst 12226 12229 12205 12301 12330
+ 12211 198
= 12218 12332
= 1 12223
= 12223 1
* 173 1985
* 382 12199
* 12336 12337
* 469 12191
* 1 12339
= 12340 12216
* 266 12190
= 1 12342
= 12342 1
* 173 5
* 266 12345
* 266 17
* 243 12347
= 12348 254
refl 12346
law 12350
subst 12349 12345 382 1977 12351
+ 11849 5182
+ 4336 12353
+ 5 12354
= 1 12348
= 12348 1
+ 5 4336
* 6037 12358
* 6093 10162
= 12360 1
+ 12358 12353
+ 10162 1
+ 17 11547
= 12363 12364
spec 9456 4336 9457
spec 12365 12353 12366
* 51 12358
* 117 12358
+ 12368 12369
* 51 10162
* 132 10162
+ 12371 12372
= 12373 1
+ 12358 12369
+ 10162 12372
= 12376 12363
= 12372 1
+ 5182 11849
+ 1 5162
= 11515 12380
spec 15 5182 1977
spec 12381 11849 12382
* 117 4336
+ 153 12384
* 132 4530
+ 151 12386
= 12387 1
+ 5182 12384
+ 5162 12386
= 12390 11515
= 12386 1
* 5 714
* 17 5160
= 12394 70
refl 12393
law 12396
subst 12395 714 4530 10557 12397
* 5182 17
spec 5186 17 5192
* 153 17
* 151 117
= 12402 568
refl 12401
law 12404
subst 12403 153 5182 5198 12405
= 1 12402
spec 5204 17 5211
subst 12407 12401 12384 12408 12405
subst 12392 12401 12399 12406 12409
subst 12392 12399 12393 12400 12410
subst 12392 12393 11849 12398 12411
refl 12389
law 12413
subst 12391 12384 11849 12412 12414
+ 1 12386
= 12387 12416
refl 12385
law 12418
subst 12417 153 5182 5198 12419
subst 12388 12389 12379 12415 12420
* 132 25
+ 151 1418
= 12422 12423
* 245 8
+ 5205 1273
= 12425 12426
all 12427
spec 74 117 1977
spec 12428 5 12429
spec 12424 4336 12430
subst 12378 12385 12379 12421 12431
subst 12378 12379 12353 12383 12432
refl 12375
law 12434
subst 12377 12369 12353 12433 12435
+ 1 12372
= 12373 12437
= 12371 1
* 51 4336
+ 363 12440
+ 6778 10929
= 12442 1
+ 5 12440
+ 17 10929
= 12445 25
spec 56 4336 1977
refl 12444
law 12448
subst 12446 12440 4336 12447 12449
+ 1 10929
= 12442 12451
refl 12441
law 12453
subst 12452 363 5 10943 12454
subst 12443 12444 12358 12450 12455
spec 10950 4336 10956
subst 12439 12441 12358 12456 12457
refl 12370
law 12459
subst 12438 12368 12358 12458 12460
subst 12374 12375 12362 12436 12461
spec 11050 12358 11051
subst 12361 12370 12362 12462 12463
subst 12361 12362 12355 12367 12464
* 6037 12345
* 6093 12347
= 12467 11048
= 12347 1
* 6035 5
* 6037 17
= 12471 1
+ 363 69
+ 6778 714
= 12474 1
+ 5 69
+ 17 714
= 12477 25
refl 12476
law 12479
subst 12478 69 4336 11750 12480
= 12474 11874
refl 12473
law 12483
subst 12482 363 5 10943 12484
subst 12475 12476 12358 12481 12485
= 11030 11033
spec 9717 17 9718
spec 12487 5 12488
subst 12472 12473 12358 12486 12489
= 12347 1369
refl 12345
law 12492
subst 12491 173 6035 6083 12493
subst 12469 12470 12358 12490 12494
refl 12466
law 12496
subst 12468 12345 12358 12495 12497
* 1 12347
= 12348 12499
subst 12500 266 6037 10531 12351
subst 12357 12466 12359 12498 12501
subst 12357 12359 12355 12465 12502
subst 12356 12346 12355 12503 12351
+ 5 5182
* 6035 12505
+ 17 5162
* 6037 12507
= 12508 1
+ 4336 11849
+ 12505 12510
+ 4530 11947
+ 12507 12512
= 12513 1
+ 5182 12510
+ 5 12515
+ 5162 12512
+ 17 12517
= 12518 25
= 12517 1
+ 4336 12379
+ 5162 11947
+ 4530 12522
= 12523 11547
refl 12521
law 12525
subst 12524 12379 12353 12383 12526
+ 5162 11547
+ 4530 11515
= 12528 12529
+ 1041 8
+ 1041 1
+ 5 12532
= 12531 12533
all 12534
spec 34 5182 1977
spec 12535 4336 12536
spec 12530 11849 12537
subst 12520 12521 12354 12527 12538
refl 12516
law 12540
subst 12519 12515 12354 12539 12541
+ 12507 1
+ 17 11515
= 12543 12544
spec 9456 5182 9457
spec 12545 12510 12546
subst 12514 12516 12355 12542 12547
* 51 12505
* 17 12505
+ 12549 12550
* 51 12507
* 117 12507
+ 12552 12553
= 12554 1
+ 12505 12550
+ 12507 12553
= 12557 12543
= 12553 1
+ 69 11983
* 117 5162
+ 714 12561
= 12562 1
+ 4336 11983
+ 4530 12561
= 12565 11547
= 12561 1
* 4336 117
spec 11616 117 11617
* 714 132
= 12570 3111
refl 11993
law 12572
subst 12571 69 4336 11750 12573
= 1 12570
spec 11891 117 11892
subst 12575 11993 11983 12576 12573
subst 12567 11993 12568 12574 12577
subst 12567 12568 11849 12569 12578
refl 12564
law 12580
subst 12566 11983 11849 12579 12581
+ 1 12561
= 12562 12583
refl 12560
law 12585
subst 12584 69 4336 11750 12586
subst 12563 12564 12510 12582 12587
* 117 25
+ 714 658
= 12589 12590
spec 10370 5 10371
spec 12591 5182 12592
subst 12559 12560 12510 12588 12593
refl 12556
law 12595
subst 12558 12550 12510 12594 12596
+ 1 12553
= 12554 12598
= 12552 1
+ 363 11652
* 51 5162
+ 6778 12602
= 12603 1
+ 5 11652
+ 17 12602
= 12606 25
spec 56 5182 1977
refl 12605
law 12609
subst 12607 11652 5182 12608 12610
+ 1 12602
= 12603 12612
refl 12601
law 12614
subst 12613 363 5 10943 12615
subst 12604 12605 12505 12611 12616
spec 10950 5182 10956
subst 12600 12601 12505 12617 12618
refl 12551
law 12620
subst 12599 12549 12505 12619 12621
subst 12555 12556 12511 12597 12622
spec 12487 12505 12488
subst 12509 12551 12511 12623 12624
subst 12509 12511 12355 12548 12625
* 6035 1985
* 6037 12190
= 12628 11030
= 12190 1
* 6037 5
* 6093 17
= 12632 1
+ 363 153
+ 6778 151
= 12635 1
+ 5 153
+ 17 151
= 12638 25
refl 12637
law 12640
subst 12639 153 5182 5198 12641
+ 1 151
= 12635 12643
refl 12634
law 12645
subst 12644 363 5 10943 12646
subst 12636 12637 12505 12642 12647
spec 11050 5 11051
subst 12633 12634 12505 12648 12649
= 12190 1369
refl 1985
law 12652
subst 12651 266 6037 10531 12653
subst 12630 12631 12505 12650 12654
refl 12627
law 12656
subst 12629 1985 12505 12655 12657
* 1 12190
= 12342 12659
refl 12336
law 12661
subst 12660 173 6035 6083 12662
subst 12344 12627 12506 12658 12663
subst 12344 12506 12355 12626 12664
subst 12344 12355 12346 12504 12665
subst 12344 12346 6884 12352 12666
subst 12343 12336 6884 12667 12662
* 8472 1
= 12669 12216
= 1 12339
= 12339 1
* 382 266
* 12673 6884
* 469 243
* 12675 8472
* 1 8472
= 12676 12677
= 2052 5870
spec 66 382 1977
spec 12679 266 12680
refl 12674
law 12682
subst 12678 12673 6884 12681 12683
= 1 12676
* 12675 1
* 469 254
= 12686 12687
* 521 5
* 12689 1
* 521 59
= 12690 12691
all 12692
spec 86 382 1977
spec 12693 266 12694
spec 12688 6884 12695
subst 12685 12674 12337 12696 12683
subst 12672 12674 12157 12684 12697
refl 12337
law 12699
subst 12671 12337 12157 12698 12700
refl 12158
law 12702
subst 12670 12157 12337 12701 12703
subst 12341 6884 12336 12668 12704
* 12190 1
* 7450 12706
* 12342 2052
= 12707 12708
* 7496 59
* 251 2159
= 12710 12711
all 12712
* 246 17
* 12714 59
* 541 70
= 12715 12716
all 12717
all 12718
spec 720 173 1977
spec 12719 382 12720
spec 12713 1985 12721
spec 12709 12199 12722
subst 12335 12338 12158 12705 12723
refl 12220
law 12725
subst 12334 12220 12158 12724 12726
refl 12214
law 12728
subst 12333 12158 12220 12727 12729
subst 12219 12222 12205 12331 12730
+ 12211 1
= 12212 12732
refl 12210
law 12734
subst 12733 12156 12159 1977 12735
subst 12213 12214 12205 12731 12736
+ 12192 1
* 8473 12738
+ 12211 12309
= 12739 12740
* 12180 8
+ 12181 12315
= 12742 12743
all 12744
spec 74 6885 1977
spec 12745 12200 12746
spec 12741 1 12747
subst 12208 12210 12205 12737 12748
mp 12206 12207 12749
intro 12750
mp 12198 12202 12751
intro 12752
mp 12189 1977 12753
intro 12754
gen 12755
mp 12162 12178 12756
intro 12757
dne 12758
mp 12155 1977 12759
intro 12760
gen 12761
mp 12051 12146 12762
intro 12763
dne 12764
mp 12048 1977 12765
intro 12766
gen 12767
mp 238 1977 12768
intro 12769
dne 12770
intro 12771
intro 12772
intro 12773
intro 12774
gen 12775
gen 12776
gen 12777
gen 12778
mp 762 12038 12779
intro 12780
* 5160 69
= 12782 1
* 117 83
* 117 69
* 132 12785
= 12786 1
* 117 10469
* 151 153
= 1 12789
spec 5204 70 5211
refl 716
law 12792
subst 12790 716 12788 12791 12793
= 12786 1418
= 12785 1
* 17 153
= 1 12797
= 12797 1
= 12797 70
refl 10469
law 12801
subst 12800 70 1369 11602 12802
subst 12799 11981 11845 12002 12803
subst 12798 10469 11845 12804 12802
* 17 64
= 12384 1
* 1 69
= 12393 59
refl 12808
law 12810
subst 12809 69 4336 11750 12811
* 1369 5
spec 11594 5 11595
* 70 5
= 12401 1369
refl 12815
law 12817
subst 12816 70 1369 11602 12818
= 1 12401
spec 5189 5 11607
subst 12820 12815 12806 12821 12818
subst 12807 12815 12813 12819 12822
subst 12807 12813 12808 12814 12823
subst 12807 12808 11845 12812 12824
= 12785 658
refl 83
law 12827
subst 12826 59 64 11575 12828
subst 12796 12806 11845 12825 12829
subst 12796 11845 10469 12805 12830
refl 12784
law 12832
subst 12795 83 10469 12831 12833
subst 12787 12788 716 12794 12834
spec 10865 59 10866
subst 12783 12784 716 12835 12836
gen 12837
gen 12838
gen 12839
gen 12840
mp 721 12781 12841
intro 12842
spec 703 1 1977
mp 649 12844 1977
* 173 1
* 17 11481
s 12847
= 12846 12848
imp 12849 89
all 12850
imp 12851 89
s 59
* 6 12853
= 12854 707
spec 12850 12853 1977
s 64
* 198 12857
* 1 1
* 1 12859
s 12860
= 12858 12861
subst 1612 5 198 1977 2903
* 6 5
s 12864
* 7126 12865
= 12866 1
+ 12859 12860
+ 12859 12868
+ 12859 12869
+ 1 12870
+ 1 12871
+ 1 12872
+ 51 12873
+ 51 12874
* 198 198
* 198 12876
s 12877
* 6 6
* 6 12879
s 12880
= 1 12881
= 12881 1
+ 12874 51
+ 705 706
+ 705 12885
+ 705 12886
+ 5 12887
+ 5 12888
+ 5 12889
+ 51 12890
+ 12891 51
= 12892 1
+ 12873 51
+ 51 12894
+ 12890 51
+ 51 12896
= 12897 435
= 12896 1
+ 51 12872
+ 1 12900
spec 10986 12872 10988
+ 12872 51
+ 1 12903
+ 12889 51
+ 5 12905
= 12906 8
= 12905 1
+ 51 12871
+ 1 12909
spec 10986 12871 10988
+ 12871 51
+ 1 12912
+ 12888 51
+ 5 12914
= 12915 8
= 12914 1
+ 51 12870
+ 1 12918
spec 10986 12870 10988
+ 12870 51
+ 1 12921
+ 12887 51
+ 5 12923
= 12924 8
= 12923 1
+ 51 12869
+ 12859 12927
+ 705 435
+ 705 1
+ 51 12930
= 12929 12931
+ 11481 8
+ 11481 1
+ 5 12934
= 12933 12935
all 12936
spec 34 12859 1977
spec 12937 51 12938
spec 12932 12869 12939
+ 12869 51
+ 12859 12941
+ 12886 51
+ 705 12943
= 12944 12930
= 12943 1
+ 51 12868
+ 12859 12947
spec 12932 12868 12939
+ 12868 51
+ 12859 12950
+ 12885 51
+ 705 12952
= 12953 12930
= 12952 1
+ 51 12860
+ 12859 12956
spec 12932 12860 12939
+ 12860 51
+ 12859 12959
+ 706 51
+ 705 12961
= 12962 12930
+ 706 1
+ 1 706
= 12964 12965
spec 15 12860 1977
spec 12966 51 12967
refl 12960
law 12969
subst 12963 12959 12956 12968 12970
+ 12885 1
+ 705 12964
= 12972 12973
+ 11481 5
+ 12975 1
= 12976 12933
all 12977
spec 23 12859 1977
spec 12978 12860 12979
spec 12974 51 12980
subst 12955 12960 12957 12971 12981
subst 12955 12957 12947 12958 12982
refl 12951
law 12984
subst 12954 12950 12947 12983 12985
+ 12886 1
+ 705 12972
= 12987 12988
spec 12978 12868 12979
spec 12989 51 12990
subst 12946 12951 12948 12986 12991
subst 12946 12948 12927 12949 12992
refl 12942
law 12994
subst 12945 12941 12927 12993 12995
+ 12887 1
+ 705 12987
= 12997 12998
spec 12978 12869 12979
spec 12999 51 13000
subst 12926 12942 12928 12996 13001
subst 12926 12928 12918 12940 13002
refl 12922
law 13004
subst 12925 12921 12918 13003 13005
+ 12888 1
+ 5 12997
= 13007 13008
spec 22 12870 9498
spec 13009 51 13010
subst 12917 12922 12919 13006 13011
subst 12917 12919 12909 12920 13012
refl 12913
law 13014
subst 12916 12912 12909 13013 13015
+ 12889 1
+ 5 13007
= 13017 13018
spec 22 12871 9498
spec 13019 51 13020
subst 12908 12913 12910 13016 13021
subst 12908 12910 12900 12911 13022
refl 12904
law 13024
subst 12907 12903 12900 13023 13025
+ 12890 1
+ 5 13017
= 13027 13028
spec 22 12872 9498
spec 13029 51 13030
subst 12899 12904 12901 13026 13031
subst 12899 12901 12874 12902 13032
refl 12895
law 13034
subst 12898 12894 12874 13033 13035
+ 12891 1
+ 51 13027
= 13037 13038
spec 11530 12873 11531
spec 13039 51 13040
subst 12893 12895 12875 13036 13041
s 12874
= 1 12892
+ 12874 0
s 13045
+ 12891 0
s 13047
= 13048 198
add0 12874
law 13050
refl 13046
law 13052
subst 13049 13045 12874 13051 13053
addS 12874 0
law 13055
subst 12893 13046 13043 13054 13056
refl 12884
law 13058
subst 13044 12884 13043 13057 13059
= 12881 198
= 12880 1
+ 1 12859
+ 1 13063
+ 51 13064
* 435 13065
+ 5 705
+ 5 13067
+ 51 13068
* 9713 13069
= 13070 1
+ 1 12869
+ 13065 13072
+ 5 12886
+ 13069 13074
= 13075 1
+ 13064 13072
+ 51 13077
+ 13068 13074
+ 51 13079
= 13080 435
= 13079 1
+ 13063 13072
+ 1 13083
+ 13067 13074
+ 5 13085
= 13086 8
= 13085 1
+ 12859 13072
+ 1 13089
+ 705 13074
+ 5 13091
= 13092 8
+ 705 8
+ 5 12930
= 13094 13095
spec 12937 1 12938
spec 13096 12869 13097
refl 13090
law 13099
subst 13093 13089 12871 13098 13100
+ 13067 1
= 13102 13095
spec 22 12859 9498
spec 13103 13072 13104
subst 13088 13090 12872 13101 13105
refl 13084
law 13107
subst 13087 13083 12872 13106 13108
+ 13068 1
+ 5 13102
= 13110 13111
spec 22 13063 9498
spec 13112 13072 13113
subst 13082 13084 12873 13109 13114
refl 13078
law 13116
subst 13081 13077 12873 13115 13117
+ 13069 1
+ 51 13110
= 13119 13120
spec 11530 13064 11531
spec 13121 13072 13122
subst 13076 13078 12874 13118 13123
* 51 13065
* 1 13065
+ 13125 13126
* 51 13069
* 5 13069
+ 13128 13129
= 13130 1
+ 13065 13126
+ 13069 13129
= 13133 13119
= 13129 1
* 1 13064
+ 52 13136
* 5 13068
+ 9550 13138
= 13139 1
+ 1 13136
+ 5 13138
= 13142 8
= 13138 1
* 1 13063
+ 12859 13145
* 5 13067
+ 705 13147
= 13148 12930
* 5 8
+ 705 59
= 13150 13151
spec 73 1 9603
spec 13152 12859 13153
refl 13146
law 13155
subst 13149 13145 12868 13154 13156
spec 13152 13063 13153
subst 13144 13146 12869 13157 13158
refl 13141
law 13160
subst 13143 13136 12869 13159 13161
+ 1 13138
= 13139 13163
refl 13137
law 13165
subst 13164 52 1 2837 13166
subst 13140 13141 13072 13162 13167
spec 9617 13064 9618
subst 13135 13137 13072 13168 13169
refl 13132
law 13171
subst 13134 13126 13072 13170 13172
+ 1 13129
= 13130 13174
= 13128 1
* 51 13064
+ 11649 13177
* 51 13068
+ 11649 13179
= 13180 1
+ 51 13177
+ 51 13179
= 13183 435
= 13179 1
* 51 13063
+ 55 13186
* 51 13067
+ 363 13188
= 13189 1
+ 1 13186
+ 5 13188
= 13192 8
= 13188 1
* 51 12859
+ 55 13195
* 51 705
+ 363 13197
= 13198 1
+ 1 13195
+ 5 13197
= 13201 8
spec 56 12859 1977
refl 13200
law 13204
subst 13202 13195 12859 13203 13205
+ 1 13197
= 13198 13207
refl 13196
law 13209
subst 13208 55 1 10088 13210
subst 13199 13200 13063 13206 13211
spec 10954 1 10955
spec 10953 12859 13213
subst 13194 13196 13063 13212 13214
refl 13191
law 13216
subst 13193 13186 13063 13215 13217
+ 1 13188
= 13189 13219
refl 13187
law 13221
subst 13220 55 1 10088 13222
subst 13190 13191 13064 13218 13223
spec 10953 13063 13213
subst 13185 13187 13064 13224 13225
refl 13182
law 13227
subst 13184 13177 13064 13226 13228
+ 1 13179
= 13180 13230
refl 13178
law 13232
subst 13231 11649 51 11664 13233
subst 13181 13182 13065 13229 13234
spec 11671 13064 11672
subst 13176 13178 13065 13235 13236
refl 13127
law 13238
subst 13175 13125 13065 13237 13239
subst 13131 13132 13073 13173 13240
spec 9717 1 9718
spec 9716 13065 13242
subst 13071 13127 13073 13241 13243
subst 13071 13073 12874 13124 13244
* 435 12876
* 9713 12879
= 13247 9714
= 12879 1
* 435 435
* 9713 9713
= 13251 1
+ 435 13063
spec 11529 13063 12112
* 1 435
+ 11669 13255
* 51 9713
* 5 9713
+ 13257 13258
= 13259 1
+ 435 13255
+ 9713 13258
= 13262 11528
= 13258 1
+ 52 12859
+ 9550 705
+ 1 705
= 13266 13267
refl 13265
law 13269
subst 13268 52 1 2837 13270
spec 9617 1 9618
subst 13264 13265 13063 13271 13272
refl 13261
law 13274
subst 13263 13255 13063 13273 13275
+ 1 13258
= 13259 13277
= 13257 1
+ 11649 363
= 13280 1
+ 51 55
+ 51 363
= 13283 435
refl 13282
law 13285
subst 13284 55 1 10088 13286
+ 1 363
= 13280 13288
refl 11670
law 13290
subst 13289 11649 51 11664 13291
subst 13281 13282 435 13287 13292
spec 11671 1 11672
subst 13279 11670 435 13293 13294
refl 13256
law 13296
subst 13278 11669 435 13295 13297
subst 13260 13261 13253 13276 13298
spec 9716 435 13242
subst 13252 13256 13253 13299 13300
subst 13252 13253 13065 13254 13301
* 435 198
* 9713 6
= 13304 9714
refl 13303
law 13306
subst 13305 198 435 12135 13307
* 1 6
= 12879 13309
refl 12876
law 13311
subst 13310 198 435 12135 13312
subst 13249 13303 13250 13308 13313
subst 13249 13250 13065 13302 13314
refl 13246
law 13316
subst 13248 12876 13065 13315 13317
* 1 12879
= 12880 13319
refl 12877
law 13321
subst 13320 198 435 12135 13322
subst 13062 13246 13066 13318 13323
subst 13062 13066 12874 13245 13324
refl 12878
law 13326
subst 13061 12877 12874 13325 13327
subst 12883 13043 12884 13060 13328
subst 12883 12884 12875 13042 13329
subst 12882 12878 12875 13330 13327
+ 51 435
+ 51 13063
* 13332 13333
+ 51 9713
+ 51 13067
* 13335 13336
= 13337 1
+ 1 13072
+ 51 13339
+ 13333 13340
+ 5 13074
+ 51 13342
+ 13336 13343
= 13344 1
+ 13063 13340
+ 51 13346
+ 13067 13343
+ 51 13348
= 13349 435
= 13348 1
+ 12859 13340
+ 1 13352
+ 705 13343
+ 5 13354
= 13355 8
= 13354 1
+ 12859 13339
+ 51 13358
+ 705 13342
+ 51 13360
= 13361 435
= 13360 1
spec 13096 13072 13097
subst 13363 13090 12872 13101 13364
refl 13359
law 13366
subst 13362 13358 12872 13365 13367
spec 12932 13339 12939
subst 13357 13359 12900 13368 13369
refl 13353
law 13371
subst 13356 13352 12900 13370 13372
spec 13103 13340 13104
subst 13351 13353 12901 13373 13374
subst 13351 12901 12874 12902 13375
refl 13347
law 13377
subst 13350 13346 12874 13376 13378
+ 13336 1
+ 51 13102
= 13380 13381
spec 11530 13063 11531
spec 13382 13340 13383
subst 13345 13347 12875 13379 13384
* 51 13333
* 435 13333
+ 13386 13387
* 51 13336
* 9713 13336
+ 13389 13390
= 13391 1
+ 13333 13387
+ 13336 13390
= 13394 13380
= 13390 1
+ 1 12868
+ 13333 13397
+ 5 12885
+ 13336 13399
= 13400 1
+ 13063 13397
+ 51 13402
+ 13067 13399
+ 51 13404
= 13405 435
= 13404 1
+ 12859 13397
+ 1 13408
+ 705 13399
+ 5 13410
= 13411 8
spec 13096 12868 13097
refl 13409
law 13414
subst 13412 13408 13072 13413 13415
spec 13103 13397 13104
subst 13407 13409 13339 13416 13417
refl 13403
law 13419
subst 13406 13402 13339 13418 13420
spec 13382 13397 13383
subst 13401 13403 13340 13421 13422
* 1 13333
+ 13386 13424
* 5 13336
+ 13389 13426
= 13427 1
+ 13333 13424
+ 13336 13426
= 13430 13380
= 13426 1
+ 52 13145
+ 9550 13147
= 13434 1
+ 1 13145
+ 5 13147
= 13437 8
refl 13436
law 13439
subst 13438 13145 12868 13154 13440
+ 1 13147
= 13434 13442
refl 13433
law 13444
subst 13443 52 1 2837 13445
subst 13435 13436 13397 13441 13446
spec 9617 13063 9618
subst 13432 13433 13397 13447 13448
refl 13429
law 13450
subst 13431 13424 13397 13449 13451
+ 1 13426
= 13427 13453
= 13389 1
+ 11649 13186
+ 11649 13188
= 13457 1
+ 51 13186
+ 51 13188
= 13460 435
refl 13459
law 13462
subst 13461 13186 13063 13215 13463
= 13457 13219
refl 13456
law 13466
subst 13465 11649 51 11664 13467
subst 13458 13459 13333 13464 13468
spec 11671 13063 11672
subst 13455 13456 13333 13469 13470
refl 13425
law 13472
subst 13454 13386 13333 13471 13473
subst 13428 13429 13398 13452 13474
spec 9716 13333 13242
subst 13396 13425 13398 13475 13476
subst 13396 13398 13340 13423 13477
refl 13393
law 13479
subst 13395 13387 13340 13478 13480
+ 1 13390
= 13391 13482
refl 13388
law 13484
subst 13483 13386 13333 13471 13485
subst 13392 13393 13341 13481 13486
* 13335 1
+ 55 9714
= 13488 13489
spec 9717 435 9718
spec 13490 13333 13491
subst 13338 13388 13341 13487 13492
subst 13338 13341 12875 13385 13493
* 198 1
s 13495
* 13332 13496
* 13335 12865
= 13498 13488
= 12865 1
+ 13063 51
+ 13067 51
= 13502 1
+ 51 12859
+ 1 13504
spec 10986 12859 10988
+ 12859 51
+ 1 13507
+ 705 51
+ 5 13509
= 13510 8
= 12930 13267
spec 15 12859 1977
spec 13512 51 13513
refl 13508
law 13515
subst 13511 13507 13504 13514 13516
spec 13103 51 13104
subst 13503 13508 13505 13517 13518
subst 13503 13505 13333 13506 13519
s 13063
= 1 13502
+ 13063 0
s 13523
+ 13067 0
s 13525
= 13526 198
add0 13063
law 13528
refl 13524
law 13530
subst 13527 13523 13063 13529 13531
addS 13063 0
law 13533
subst 13503 13524 13521 13532 13534
refl 13501
law 13536
subst 13522 13501 13521 13535 13537
= 12865 198
= 12864 1
* 435 1
* 9713 5
= 13542 1
+ 55 12859
+ 363 705
= 13545 13267
refl 13544
law 13547
subst 13546 55 1 10088 13548
spec 9716 1 13242
subst 13543 13544 13063 13549 13550
= 12864 64
refl 13495
law 13553
subst 13552 198 435 12135 13554
subst 13540 13541 13063 13551 13555
refl 13496
law 13557
subst 13539 13495 13063 13556 13558
subst 13500 13521 13501 13538 13559
subst 13500 13501 13333 13520 13560
refl 13497
law 13562
subst 13499 13496 13333 13561 13563
* 1 12865
= 12866 13565
s 198
= 7126 1
+ 435 51
+ 9713 51
= 13570 1
+ 51 12116
+ 51 12087
= 13573 435
refl 13572
law 13575
subst 13574 12116 435 12118 13576
spec 11529 51 12112
subst 13571 13572 13332 13577 13578
s 435
= 1 13570
+ 435 0
s 13582
+ 9713 0
s 13584
= 13585 198
add0 435
law 13587
refl 13583
law 13589
subst 13586 13582 435 13588 13590
addS 435 0
law 13592
subst 13571 13583 13580 13591 13593
refl 13569
law 13595
subst 13581 13569 13580 13594 13596
= 7126 198
refl 13567
law 13599
subst 13598 198 435 12135 13600
subst 13568 13580 13569 13597 13601
subst 13568 13569 13332 13579 13602
* 13567 13496
refl 13604
law 13605
subst 13566 13567 13332 13603 13606
subst 12867 13497 13334 13564 13607
subst 12867 13334 12875 13494 13608
subst 12867 12875 12878 13331 13609
subst 12862 198 5 12863 13610
mp 12855 12856 13611
intro 13612
mp 12852 1977 13613
intro 13614
gen 13615
mp 201 12845 13616
intro 13617
dne 13618
intro 13619
gen 13620
mp 713 12843 13621
intro 13622
spec 203 1 1977
mp 649 2796 1977
mp 2792 13625 2824
intro 13626
mp 197 13624 13627
intro 13628
gen 13629
mp 704 13623 13630
intro 13631
= 8 266
imp 13633 89
all 13634
imp 13635 89
imp 13636 688
imp 649 13637
all 13638
imp 13639 692
imp 13640 89
imp 13641 89
imp 649 13642
imp 13643 89
imp 13644 89
all 13645
imp 13646 89
imp 700 13647
all 13648
imp 221 89
all 13650
imp 13651 89
imp 13652 688
imp 649 13653
all 13654
imp 13655 205
imp 13656 89
imp 13657 89
imp 649 13658
imp 13659 89
imp 13660 89
all 13661
imp 13662 89
ind 700
= 59 173
imp 13665 89
all 13666
imp 13667 89
imp 13652 13668
imp 649 13669
all 13670
imp 107 89
imp 13671 13672
imp 13673 89
imp 13674 89
imp 439 13675
imp 13676 89
spec 13661 198 1977
mp 439 1977 12053
= 435 0
imp 13680 89
all 13681
imp 13682 89
spec 186 0 1977
spec 2809 1 2810
spec 2808 0 13685
mp 649 13686 1977
mp 13652 13687 1977
mp 13683 13684 13688
intro 13689
dne 13690
intro 13691
intro 13692
gen 13693
mp 13671 1977 13694
mp 107 13695 8847
intro 13696
mp 13674 13679 13697
intro 13698
mp 13677 13678 13699
intro 13700
mp 13663 13664 13701
= 8 243
imp 13703 89
all 13704
imp 13705 89
imp 13706 688
imp 649 13707
all 13708
imp 905 89
imp 13709 13710
imp 13711 89
imp 13712 89
imp 649 13713
imp 13714 89
imp 13715 89
all 13716
imp 13717 89
* 5 173
= 435 13719
imp 13720 89
all 13721
imp 13722 89
* 17 266
= 59 13724
imp 13725 89
all 13726
imp 13727 89
imp 13636 13728
imp 649 13729
all 13730
= 118 13719
imp 13732 89
all 13733
imp 13734 89
imp 13735 89
imp 13731 13736
imp 13737 89
imp 13738 89
imp 13723 13739
imp 13740 89
spec 13716 13309 1977
= 435 173
imp 13743 89
all 13744
imp 13745 89
spec 655 6 3155
mp 649 13747 1977
spec 439 5 1977
mp 13746 13748 13749
mp 13723 1977 13750
= 1 173
imp 13752 89
= 70 117
imp 13754 89
all 13755
imp 13756 89
= 70 153
imp 13758 89
all 13759
imp 13760 89
imp 13757 13761
spec 669 1 1977
spec 668 5 13763
spec 13762 173 13764
imp 729 777
imp 649 13766
spec 13767 1 1977
mp 649 13768 1977
spec 671 17 11363
spec 214 173 11361
mp 13636 13771 1977
mp 13753 13772 1977
mp 283 13770 13773
mp 684 13769 13774
mp 688 13765 13775
mp 13728 1977 13776
intro 13777
= 64 13719
spec 13726 5 1977
= 1369 13724
subst 2821 1 173 1977 2823
* 1 266
= 271 13783
spec 66 173 1977
spec 13784 5 13785
subst 13781 173 1 13782 13786
mp 13779 13780 13787
intro 13788
mp 13728 1977 13789
intro 13790
mp 13753 13778 13791
intro 13792
dne 13793
intro 13794
intro 13795
gen 13796
mp 13731 1977 13797
= 8 13719
imp 13799 89
all 13800
imp 13801 89
spec 2986 1 2987
spec 9014 13309 13803
mp 126 13804 1977
spec 679 1 1977
spec 678 6 13806
mp 13746 13807 13749
mp 13802 13805 13808
mp 13735 13798 13809
intro 13810
mp 13738 13751 13811
intro 13812
mp 13741 13742 13813
intro 13814
intro 13815
mp 126 1977 1977
intro 13817
intro 13818
mp 693 1977 13819
intro 13820
dne 13821
mp 126 13816 13822
intro 13823
mp 691 1977 1977
intro 13825
intro 13826
mp 693 1977 13827
intro 13828
dne 13829
mp 691 13824 13830
intro 13831
mp 694 1977 1977
intro 13833
intro 13834
mp 696 1977 13835
intro 13836
dne 13837
mp 694 13832 13838
intro 13839
mp 696 1977 8140
intro 13841
dne 13842
mp 649 13840 13843
intro 13844
mp 697 13845 1977
mp 13718 1977 13846
intro 13847
gen 13848
mp 699 1977 13849
intro 13850
dne 13851
intro 13852
gen 13853
mp 13649 13702 13854
gen 13855
mp 702 13632 13856
intro 13857
+ 9553 1
= 13859 69
imp 13860 89
all 13861
imp 13862 89
= 25 9553
imp 13864 89
all 13865
imp 13866 89
= 118 10357
imp 13868 89
all 13869
imp 13870 89
+ 10357 1
= 13872 5
imp 13873 89
all 13874
imp 13875 89
imp 13876 126
imp 13871 13877
spec 9015 9550 9016
spec 13878 59 13879
= 5 9550
imp 1849 126
spec 115 5 1977
spec 13882 9550 13883
= 1 9553
refl 9550
law 13886
subst 13885 9550 5 5801 13887
mp 13881 13884 13888
mp 13867 13880 13889
= 13872 153
imp 13891 89
all 13892
imp 13893 89
imp 649 13894
imp 11175 13895
= 152 2990
imp 13897 89
all 13898
imp 13899 89
imp 113 13900
imp 9061 13901
all 13902
+ 5217 1
= 13904 153
imp 13905 89
all 13906
imp 13907 89
imp 113 13908
imp 3609 13909
all 13910
all 13911
spec 162 5 1977
spec 13912 5 13913
spec 13903 51 13914
spec 13896 1 13915
mp 8175 13916 8177
mp 649 13917 1977
mp 13863 13890 13918
intro 13919
gen 13920
gen 13921
mp 680 13858 13922
intro 13923
+ 6063 1
= 13925 12087
imp 13926 89
all 13927
imp 13928 89
= 6118 18
imp 13930 89
all 13931
imp 13932 89
imp 13933 1319
all 13934
spec 171 5 1977
spec 13935 1 13936
spec 169 51 13937
= 174 12087
imp 13939 89
all 13940
imp 13941 89
= 13925 173
imp 13943 89
all 13944
imp 13945 89
+ 6068 1
= 13947 266
imp 13948 89
all 13949
imp 13950 89
= 13947 5
imp 13952 89
all 13953
imp 13954 89
imp 6870 13955
imp 13951 13956
+ 6105 1
= 13958 17
imp 13959 89
all 13960
imp 13961 89
= 13958 5
imp 13963 89
all 13964
imp 13965 89
imp 113 13966
imp 13962 13967
all 13968
spec 130 12087 1977
spec 13969 6 13970
spec 13957 12116 13971
= 12087 6
imp 12090 13955
spec 115 12087 1977
spec 13974 6 13975
refl 6
law 13977
subst 13752 6 9713 12105 13978
subst 12090 9713 6 13979 12088
mp 13973 13976 13980
mp 13946 13972 13981
= 7 12087
imp 13983 89
all 13984
imp 13985 89
= 406 173
imp 13987 89
all 13988
imp 13989 89
imp 191 6870
imp 13990 13991
spec 8238 198 8239
spec 13992 12116 13993
mp 178 13994 1977
= 198 12116
imp 12115 191
spec 115 198 1977
spec 13997 12116 13998
subst 12119 12116 435 12118 12133
subst 12115 435 12116 14000 12135
mp 13996 13999 14001
mp 13986 13995 14002
mp 13942 13982 14003
mp 13929 13938 14004
intro 14005
gen 14006
gen 14007
mp 673 13924 14008
intro 14009
= 1418 714
imp 14011 89
all 14012
imp 14013 89
* 117 64
= 14015 69
spec 14012 64 1977
* 132 4336
= 14018 1
* 658 5
* 2990 17
= 14021 1369
refl 14020
law 14023
subst 14022 658 17 1977 14024
= 1 14021
spec 5988 5 5989
subst 14026 14020 14015 14027 14024
subst 14019 14020 69 14025 14028
mp 14016 14017 14029
intro 14030
mp 14014 1977 14031
intro 14032
gen 14033
mp 661 1977 14034
intro 14035
dne 14036
intro 14037
gen 14038
gen 14039
gen 14040
mp 670 14010 14041
intro 14042
+ 11649 1
= 14044 69
imp 14045 89
all 14046
imp 14047 89
= 435 11649
imp 14049 89
all 14050
imp 14051 89
= 14044 5
imp 14053 89
all 14054
imp 14055 89
imp 14056 649
imp 14052 14057
spec 2809 11649 2810
spec 14058 59 14059
= 51 11649
imp 2845 649
spec 115 51 1977
spec 14062 11649 14063
= 1 11649
refl 11649
law 14066
subst 14065 11649 51 11664 14067
mp 14061 14064 14068
mp 14052 14060 14069
= 14044 153
imp 14071 89
all 14072
imp 14073 89
imp 649 14074
imp 839 14075
= 9080 2990
imp 14077 89
all 14078
imp 14079 89
imp 113 14080
imp 725 14081
all 14082
spec 9095 5 9096
spec 14083 51 14084
spec 14076 1 14085
mp 645 14086 1977
mp 649 14087 1977
mp 14048 14070 14088
intro 14089
intro 14090
gen 14091
gen 14092
mp 657 14043 14093
intro 14094
= 51 370
imp 14096 89
all 14097
imp 14098 89
imp 14099 89
imp 368 14100
imp 14101 89
= 51 305
imp 14103 89
all 14104
imp 14105 89
imp 14106 89
imp 303 14107
imp 14108 89
s 5177
+ 14110 1
= 14111 388
imp 14112 89
all 14113
imp 14114 89
+ 393 5177
= 51 14116
imp 14117 89
all 14118
imp 14119 89
imp 14120 89
imp 14115 14121
imp 14122 89
imp 14109 14123
imp 381 14124
all 14125
all 14126
imp 14102 89
imp 14127 14128
imp 14129 89
imp 14130 89
imp 14102 14131
imp 14132 89
imp 14133 89
all 14134
imp 14135 89
spec 638 51 1977
s 11649
= 362 14138
imp 14139 89
all 14140
imp 14141 89
* 1 14138
+ 14143 51
= 51 14144
imp 14145 89
all 14146
imp 14147 89
imp 14148 89
imp 14142 14149
imp 14150 89
* 173 51
s 14152
= 7 14153
imp 14154 89
all 14155
imp 14156 89
* 1 14153
+ 14158 5
= 51 14159
imp 14160 89
all 14161
imp 14162 89
imp 14163 89
imp 14157 14164
imp 14165 89
s 5182
+ 14167 1
* 386 51
s 14169
= 14168 14170
imp 14171 89
all 14172
imp 14173 89
* 1 14170
+ 14175 5182
= 51 14176
imp 14177 89
all 14178
imp 14179 89
imp 14180 89
imp 14174 14181
imp 14182 89
imp 14166 14183
imp 381 14184
all 14185
all 14186
imp 14151 89
imp 14187 14188
imp 14189 89
imp 14190 89
imp 14151 14191
imp 14192 89
spec 14134 51 1977
+ 361 0
= 14195 14138
spec 14140 0 1977
= 14195 1
+ 51 51
= 1 14138
= 14138 1
= 1 14199
= 14199 1
+ 51 0
s 14204
= 14205 198
add0 51
law 14207
refl 14205
law 14209
subst 14206 14204 51 14208 14210
addS 51 0
law 14212
subst 14203 14205 361 14211 14213
refl 14199
law 14215
subst 14202 14199 361 14214 14216
= 14138 198
refl 14138
law 14219
subst 14218 11649 51 11664 14220
subst 14201 361 14199 14217 14221
subst 14200 14138 14199 14222 14220
+ 14199 0
add0 14199
law 14225
= 14195 12121
refl 14195
law 14228
subst 14227 361 14199 14217 14229
subst 14198 14224 14199 14226 14230
subst 14198 14199 14138 14223 14231
mp 14196 14197 14232
intro 14233
mp 14142 1977 14234
* 0 14138
+ 14236 51
= 51 14237
spec 14146 0 1977
= 1 14237
= 14237 1
+ 0 51
spec 3 51 1977
= 14237 12116
= 14236 1
* 0 14199
spec 49 14199 1977
= 14236 48
refl 14236
law 14249
subst 14248 14138 14199 14222 14250
subst 14245 14246 0 14247 14251
refl 14237
law 14253
subst 14244 14236 0 14252 14254
subst 14241 14242 51 14243 14255
subst 14240 14237 51 14256 14254
mp 14238 14239 14257
intro 14258
mp 14148 14235 14259
intro 14260
mp 14151 1977 14261
mp 14187 1977 8251
mp 14151 14263 14261
intro 14264
mp 14190 14262 14265
intro 14266
mp 14193 14194 14267
intro 14268
mp 14136 14137 14269
intro 14270
gen 14271
mp 641 14095 14272
intro 14273
= 244 3085
imp 14275 89
all 14276
imp 14277 89
+ 3090 132
= 17 14279
imp 14280 89
all 14281
imp 14282 89
imp 14283 89
imp 14278 14284
imp 14285 89
imp 14286 89
imp 3082 14287
imp 14288 89
imp 14289 89
imp 377 14290
imp 14291 89
imp 14292 89
all 14293
imp 14294 89
imp 14295 89
all 14296
imp 14297 89
imp 3110 109
imp 14298 14299
all 14300
all 14301
imp 607 14302
all 14303
= 244 364
imp 14305 89
all 14306
imp 14307 89
+ 369 132
= 17 14309
imp 14310 89
all 14311
imp 14312 89
imp 14313 89
imp 14308 14314
imp 14315 89
imp 14316 89
imp 3054 14317
imp 14318 89
imp 14319 89
imp 377 14320
imp 14321 89
imp 14322 89
all 14323
imp 14324 89
imp 14325 89
all 14326
imp 14327 89
imp 3065 109
imp 14328 14329
all 14330
all 14331
ind 607
imp 5700 431
spec 433 17 1977
spec 14334 1 14335
mp 3065 14336 1977
subst 2821 1 51 14337 2823
spec 14334 5 14335
mp 14328 14339 1977
subst 1849 51 1 14338 14340
intro 14341
intro 14342
gen 14343
gen 14344
mp 14332 14333 14345
= 17 3111
imp 14347 89
imp 2598 14348
imp 14349 89
imp 14350 89
all 14351
= 406 4610
imp 14353 89
all 14354
imp 14355 89
+ 4615 117
= 17 14357
imp 14358 89
all 14359
imp 14360 89
imp 14361 89
imp 14356 14362
imp 14363 89
imp 14364 89
imp 6533 14365
imp 14366 89
imp 14367 89
imp 377 14368
imp 14369 89
imp 14370 89
all 14371
imp 14372 89
imp 14373 89
all 14374
imp 14375 89
imp 1313 3136
imp 14377 89
imp 14378 89
all 14379
imp 14380 89
imp 14376 14381
imp 468 1255
all 14383
all 14384
imp 14385 505
imp 14386 89
imp 14387 89
imp 377 14388
imp 14389 89
imp 14390 89
all 14391
imp 14392 89
imp 14393 89
all 14394
imp 14395 89
imp 1576 5849
imp 14397 89
imp 14398 89
all 14399
imp 14400 89
imp 14396 14401
all 14402
spec 578 117 1977
spec 14403 17 14404
spec 14382 5 14405
mp 14298 14406 1977
= 17 3134
imp 14408 89
imp 1313 14409
imp 14410 89
imp 14411 89
all 14412
= 244 4610
imp 14414 89
all 14415
imp 14416 89
+ 4615 132
= 17 14418
imp 14419 89
all 14420
imp 14421 89
imp 14422 89
imp 14417 14423
imp 14424 89
imp 14425 89
imp 6533 14426
imp 14427 89
imp 14428 89
imp 377 14429
imp 14430 89
imp 14431 89
all 14432
imp 14433 89
imp 14434 89
all 14435
imp 14436 89
imp 6597 89
imp 6639 14438
imp 14439 89
imp 14440 89
imp 377 14441
imp 14442 89
imp 14443 89
all 14444
imp 14445 89
imp 14446 89
all 14447
imp 14448 89
imp 1848 5849
imp 14450 89
imp 14451 89
all 14452
imp 14453 89
imp 14449 14454
spec 5879 117 5880
spec 14455 5 14456
mp 14437 14457 1977
= 117 17
= 9401 1
mp 14408 1977 1977
intro 14461
intro 14462
mp 14410 1977 14463
intro 14464
dne 14465
subst 2427 17 3134 14466 2852
= 9401 5847
spec 1930 5 1977
spec 1851 1 14469
= 117 610
imp 14471 89
imp 1788 14472
mp 1788 1977 1977
intro 14474
intro 14475
mp 14473 1977 14476
intro 14477
dne 14478
mp 1788 14470 14479
mp 1313 1977 1977
intro 14481
intro 14482
mp 14410 1977 14483
intro 14484
dne 14485
mp 1313 14480 14486
refl 610
law 14488
subst 14468 5 1 14487 14489
subst 14460 3134 17 14467 14490
mp 14471 1977 1977
intro 14492
intro 14493
mp 14473 1977 14494
intro 14495
dne 14496
subst 3589 610 17 14491 14497
mp 14459 1977 14498
intro 14499
gen 14500
mp 14413 14458 14501
intro 14502
dne 14503
mp 37 1977 14504
intro 14505
gen 14506
mp 14352 14407 14507
intro 14508
dne 14509
intro 14510
intro 14511
gen 14512
gen 14513
intro 14514
gen 14515
mp 14304 14346 14516
gen 14517
mp 609 14274 14518
intro 14519
imp 14352 89
= 117 3134
imp 14522 89
imp 1313 14523
imp 14524 89
imp 14525 89
all 14526
imp 14527 89
s 12714
= 7 14529
imp 14530 89
all 14531
imp 14532 89
* 1 14529
+ 14534 5
= 117 14535
imp 14536 89
all 14537
imp 14538 89
imp 14539 89
imp 14533 14540
imp 14541 89
imp 14542 89
all 14543
imp 6710 89
all 14545
imp 14546 89
all 14547
spec 462 5 1977
spec 14548 1 14549
spec 460 117 14550
= 132 5847
imp 14552 89
imp 1848 14553
imp 14554 89
imp 14555 89
all 14556
imp 14557 89
spec 14556 1 1977
= 132 370
imp 14560 89
all 14561
imp 14562 89
imp 14563 89
imp 368 14564
imp 14565 89
= 382 305
imp 14567 89
all 14568
imp 14569 89
imp 14570 89
imp 303 14571
imp 14572 89
= 382 1097
imp 14574 89
all 14575
imp 14576 89
imp 14577 89
imp 1096 14578
imp 14579 89
imp 14573 14580
imp 1170 14581
all 14582
all 14583
= 174 1175
imp 14585 89
all 14586
imp 14587 89
+ 1180 17
= 132 14589
imp 14590 89
all 14591
imp 14592 89
imp 14593 89
imp 14588 14594
imp 14595 89
imp 14596 89
imp 14584 14597
imp 14598 89
imp 14599 89
imp 14566 14600
imp 14601 89
imp 14602 89
all 14603
imp 14604 89
spec 1311 17 1977
= 362 6779
imp 14607 89
all 14608
imp 14609 89
+ 6784 51
= 117 14611
imp 14612 89
all 14613
imp 14614 89
imp 14615 89
imp 14610 14616
imp 14617 89
* 386 132
s 14619
= 524 14620
imp 14621 89
all 14622
imp 14623 89
* 1 14620
+ 14625 522
= 245 14626
imp 14627 89
all 14628
imp 14629 89
imp 14630 89
imp 14624 14631
imp 14632 89
imp 1015 14633
imp 520 14634
all 14635
all 14636
imp 14637 14543
imp 14638 89
imp 14639 89
imp 14618 14640
imp 14641 89
spec 14603 5 1977
mp 14618 1977 1977
= 406 1797
imp 14645 89
all 14646
imp 14647 89
* 6823 245
s 14649
= 1092 14650
imp 14651 89
all 14652
imp 14653 89
* 1 14650
+ 14655 1090
= 382 14656
imp 14657 89
all 14658
imp 14659 89
imp 14660 89
imp 14654 14661
imp 14662 89
imp 7535 14663
imp 14648 14664
* 386 382
s 14666
= 1242 14667
imp 14668 89
all 14669
imp 14670 89
* 1 14667
+ 14672 1240
= 469 14673
imp 14674 89
all 14675
imp 14676 89
imp 14677 89
imp 14671 14678
imp 14679 89
imp 872 14680
imp 4647 14681
all 14682
spec 14683 5 1977
spec 14665 1 14684
= 2023 1286
imp 14686 89
all 14687
imp 14688 89
imp 7771 6870
imp 8019 14690
spec 8238 382 8239
spec 14691 464 14692
mp 520 14693 1977
spec 107 382 1977
mp 14689 14694 14695
mp 3079 14685 14696
mp 1015 14697 1977
intro 14698
intro 14699
gen 14700
gen 14701
mp 14637 1977 14702
mp 14542 14703 1977
intro 14704
mp 14639 14644 14705
intro 14706
mp 14642 14643 14707
intro 14708
mp 14605 14606 14709
intro 14710
mp 1313 1977 14711
* 3083 17
s 14713
= 385 14714
imp 14715 89
all 14716
imp 14717 89
* 1 14714
+ 14719 383
= 117 14720
imp 14721 89
all 14722
imp 14723 89
imp 14724 89
imp 14718 14725
imp 14726 89
= 244 14714
imp 14728 89
all 14729
imp 14730 89
+ 14719 132
= 117 14732
imp 14733 89
all 14734
imp 14735 89
imp 14736 89
imp 14731 14737
imp 14738 89
* 4608 117
s 14740
= 1796 14741
imp 14742 89
all 14743
imp 14744 89
* 1 14741
+ 14746 245
= 132 14747
imp 14748 89
all 14749
imp 14750 89
imp 14751 89
imp 14745 14752
imp 14753 89
= 7 14741
imp 14755 89
all 14756
imp 14757 89
+ 14746 5
= 132 14759
imp 14760 89
all 14761
imp 14762 89
imp 14763 89
imp 14758 14764
imp 14765 89
imp 14766 3589
imp 14754 14767
* 4654 132
s 14769
= 174 14770
imp 14771 89
all 14772
imp 14773 89
* 1 14770
+ 14775 17
= 245 14776
imp 14777 89
all 14778
imp 14779 89
imp 14780 89
imp 14774 14781
imp 14782 89
= 7 14770
imp 14784 89
all 14785
imp 14786 89
+ 14775 5
= 245 14788
imp 14789 89
all 14790
imp 14791 89
imp 14792 89
imp 14787 14793
imp 14794 89
imp 14795 109
imp 14783 14796
all 14797
imp 7535 109
imp 7523 14799
all 14800
all 14801
= 469 334
imp 14803 89
all 14804
imp 14805 89
imp 14806 89
imp 332 14807
imp 14808 89
= 469 346
imp 14810 89
all 14811
imp 14812 89
imp 14813 89
imp 345 14814
imp 14815 89
imp 14816 109
imp 14809 14817
all 14818
all 14819
all 14820
spec 359 17 1977
spec 14821 5 14822
spec 14802 243 14823
spec 14798 117 14824
spec 14768 3134 14825
mp 14739 14826 1977
= 1796 246
imp 14828 89
all 14829
imp 14830 89
= 2078 464
imp 14832 89
all 14833
imp 14834 89
* 464 117
s 14836
= 7 14837
imp 14838 89
all 14839
imp 14840 89
* 1 14837
+ 14842 5
= 132 14843
imp 14844 89
all 14845
imp 14846 89
imp 14847 89
imp 14841 14848
imp 14849 89
= 472 14741
imp 14851 89
all 14852
imp 14853 89
+ 14746 470
= 132 14855
imp 14856 89
all 14857
imp 14858 89
imp 14859 89
imp 14854 14860
imp 14861 89
imp 14850 14862
imp 14835 14863
imp 3079 14634
all 14865
spec 14866 132 1977
spec 14864 1 14867
spec 97 243 1977
mp 14831 14868 14869
mp 14542 14870 1977
mp 14727 14827 14871
mp 14522 14712 14872
intro 14873
mp 14525 14559 14874
intro 14875
mp 14558 1977 14876
intro 14877
gen 14878
mp 14544 14551 14879
intro 14880
dne 14881
intro 14882
mp 504 1977 1977
intro 14884
intro 14885
mp 506 1977 14886
intro 14887
dne 14888
mp 504 14883 14889
intro 14890
mp 488 1977 1977
intro 14892
intro 14893
mp 506 1977 14894
intro 14895
dne 14896
mp 488 14891 14897
intro 14898
mp 507 1977 1977
intro 14900
intro 14901
mp 509 1977 14902
intro 14903
dne 14904
mp 507 14899 14905
intro 14906
mp 509 1977 7425
intro 14908
dne 14909
mp 377 14907 14910
intro 14911
mp 510 14912 1977
mp 14528 1977 14913
intro 14914
gen 14915
mp 512 1977 14916
intro 14917
dne 14918
mp 14521 1977 14919
intro 14920
gen 14921
mp 515 1977 14922
intro 14923
dne 14924
intro 14925
gen 14926
gen 14927
gen 14928
mp 579 14520 14929
intro 14930
imp 321 89
all 14932
+ 816 5
= 14934 17
imp 14935 89
all 14936
imp 14937 89
imp 14938 89
imp 345 14939
imp 14940 89
imp 14941 89
all 14942
imp 14943 89
* 198 5
spec 451 14945 1977
spec 14944 17 14946
imp 353 89
all 14948
imp 14949 89
spec 14948 1 1977
= 14934 245
imp 14952 89
all 14953
imp 14954 89
imp 14955 89
imp 345 14956
imp 14957 89
imp 14958 353
* 742 1
+ 14960 5
= 14961 382
imp 14962 89
all 14963
imp 14964 89
imp 14965 89
imp 6564 14966
imp 14967 89
imp 14968 6573
all 14969
= 314 469
imp 14971 89
all 14972
imp 14973 89
imp 14974 89
imp 303 14975
imp 14976 89
= 469 305
imp 14978 89
all 14979
imp 14980 89
imp 14981 89
imp 303 14982
imp 14983 89
imp 14977 14984
all 14985
all 14986
spec 456 117 1977
spec 14987 17 14988
spec 14970 5 14989
spec 14959 1 14990
mp 321 14991 1977
mp 312 14951 14992
intro 14993
mp 14950 1977 14994
intro 14995
gen 14996
mp 14933 14947 14997
intro 14998
dne 14999
gen 15000
gen 15001
gen 15002
mp 463 14931 15003
intro 15004
mp 303 1977 1977
intro 15006
intro 15007
mp 320 1977 15008
intro 15009
dne 15010
mp 303 1977 15011
mp 318 1977 1977
intro 15013
intro 15014
mp 320 1977 15015
intro 15016
dne 15017
spec 336 1 1977
+ 8961 17
= 15020 42
= 816 333
spec 66 299 1977
spec 15022 1 15023
refl 314
law 15025
subst 15021 313 304 15024 15026
= 1 15020
subst 15028 314 132 1977 15026
subst 4554 314 305 15027 15029
mp 306 15019 15030
intro 15031
mp 338 1977 15032
intro 15033
gen 15034
mp 317 15018 15035
intro 15036
dne 15037
mp 309 15012 15038
intro 15039
intro 15040
gen 15041
gen 15042
gen 15043
gen 15044
mp 457 15005 15045
intro 15046
= 284 173
imp 15048 89
all 15049
imp 15050 89
imp 15051 89
imp 283 15052
imp 15053 89
imp 15054 89
all 15055
imp 15056 89
imp 450 15057
all 15058
= 7 173
imp 15060 89
all 15061
imp 15062 89
+ 12846 5
= 15064 0
imp 15065 89
all 15066
imp 15067 89
imp 15068 89
imp 15063 15069
imp 15070 89
imp 15071 89
all 15072
imp 15073 89
ind 450
+ 58 0
= 15076 0
imp 15077 89
all 15078
imp 15079 89
imp 15080 89
imp 439 15081
imp 15082 89
spec 15072 0 1977
* 198 0
+ 15085 0
= 15086 0
spec 15078 0 1977
* 6 0
+ 15089 0
= 15090 1
mul0 198
law 15092
add0 15085
law 15094
subst 15091 15085 0 15093 15095
mp 15087 15088 15096
intro 15097
mp 15080 13679 15098
intro 15099
mp 15083 15084 15100
intro 15101
mp 15074 15075 15102
+ 254 5
= 15104 266
imp 15105 89
all 15106
imp 15107 89
imp 15108 89
imp 11153 15109
imp 15110 89
imp 15111 89
all 15112
imp 15113 89
mp 444 1977 1977
intro 15115
intro 15116
mp 446 1977 15117
intro 15118
dne 15119
+ 12263 5
= 15121 243
imp 15122 89
all 15123
imp 15124 89
imp 15125 89
imp 11240 15126
imp 15127 89
imp 15128 89
all 15129
imp 15130 89
= 6 266
imp 15132 89
= 6818 243
imp 15134 89
all 15135
imp 15136 89
+ 254 173
= 15138 266
imp 15139 89
all 15140
imp 15141 89
imp 15142 89
imp 15137 15143
imp 15144 89
spec 15129 6 1977
imp 12086 89
= 6824 5
imp 15148 89
all 15149
imp 15150 89
imp 15147 15151
imp 6870 15152
spec 215 6 1977
spec 15153 266 15154
mp 8183 15155 1977
mp 15133 15156 1977
mp 15137 1977 15157
+ 271 6
= 15159 173
spec 15140 1 1977
+ 251 173
= 15162 1
s 284
+ 251 17
s 15165
= 15166 198
refl 15164
law 15168
subst 15167 284 17 1977 15169
addS 271 5
law 15171
subst 15163 15164 173 15170 15172
mp 15160 15161 15173
intro 15174
mp 15142 15158 15175
intro 15176
mp 15145 15146 15177
intro 15178
mp 15131 1977 15179
intro 15180
+ 254 0
= 15182 266
imp 15183 89
all 15184
imp 15185 89
imp 15186 89
imp 9069 15187
imp 15188 89
spec 15129 0 1977
spec 439 117 1977
mp 9069 1977 15191
* 266 198
+ 15193 0
= 15194 173
spec 15184 198 1977
* 243 6
+ 15197 0
= 15198 1
+ 271 266
+ 251 243
= 15201 1
+ 64 1
+ 64 173
= 15203 15204
= 1 243
subst 13752 6 266 1977 13978
refl 266
law 15208
subst 15206 266 6 15207 15209
+ 58 6
refl 15211
law 15212
subst 15205 6 266 15210 15213
subst 15202 15159 173 15173 15214
mulS 266 1
law 15216
add0 15193
law 15218
subst 15199 15193 15200 15217 15219
subst 15199 15200 173 15215 15220
mp 15195 15196 15221
intro 15222
mp 15186 15192 15223
intro 15224
mp 15189 15190 15225
intro 15226
mp 15131 1977 15227
intro 15228
mp 15133 15181 15229
intro 15230
dne 15231
mp 15131 1977 15232
intro 15233
gen 15234
mp 443 15120 15235
intro 15236
dne 15237
intro 15238
mp 283 1977 1977
intro 15240
intro 15241
mp 446 1977 15242
intro 15243
dne 15244
mp 283 15239 15245
mp 15114 1977 15246
intro 15247
gen 15248
mp 449 1977 15249
intro 15250
dne 15251
intro 15252
gen 15253
mp 15059 15103 15254
gen 15255
mp 452 15047 15256
intro 15257
imp 102 439
spec 180 0 1977
spec 15259 1 15260
mp 102 15261 3002
gen 15262
mp 440 15258 15263
intro 15264
= 5 51
= 244 6779
imp 15267 89
all 15268
imp 15269 89
+ 6784 132
= 117 15271
imp 15272 89
all 15273
imp 15274 89
imp 15275 89
imp 15270 15276
imp 15277 89
= 117 1
imp 6792 15279
imp 15278 15280
= 174 6741
imp 15282 89
all 15283
imp 15284 89
+ 6746 17
= 132 15286
imp 15287 89
all 15288
imp 15289 89
imp 15290 89
imp 15285 15291
imp 15292 89
= 7 6741
imp 15294 89
all 15295
imp 15296 89
+ 6746 5
= 132 15298
imp 15299 89
all 15300
imp 15301 89
imp 15302 89
imp 15297 15303
imp 15304 89
imp 15305 109
imp 15293 15306
all 15307
= 382 334
imp 15309 89
all 15310
imp 15311 89
imp 15312 89
imp 332 15313
imp 15314 89
= 382 346
imp 15316 89
all 15317
imp 15318 89
imp 15319 89
imp 345 15320
imp 15321 89
imp 15322 109
imp 15315 15323
all 15324
all 15325
all 15326
spec 359 5 1977
spec 15327 1 15328
spec 357 0 15329
spec 15308 17 15330
spec 15281 51 15331
mp 418 15332 1977
mp 377 15333 1977
intro 15334
mp 418 1977 1977
intro 15336
intro 15337
mp 420 1977 15338
intro 15339
dne 15340
mp 418 15335 15341
intro 15342
mp 405 1977 1977
intro 15344
intro 15345
mp 420 1977 15346
intro 15347
dne 15348
mp 405 15343 15349
intro 15350
mp 421 1977 1977
intro 15352
intro 15353
mp 423 1977 15354
intro 15355
dne 15356
mp 421 15351 15357
intro 15358
mp 423 1977 7425
intro 15360
dne 15361
mp 377 15359 15362
intro 15363
mp 424 15364 1977
mp 2843 1977 15365
intro 15366
gen 15367
mp 426 1977 15368
intro 15369
dne 15370
mp 15266 1977 15371
intro 15372
gen 15373
mp 429 1977 15374
intro 15375
dne 15376
intro 15377
gen 15378
gen 15379
mp 434 15265 15380
intro 15381
+ 816 17
= 15383 245
imp 15384 89
all 15385
imp 15386 89
imp 15387 89
imp 332 15388
imp 15389 89
+ 9122 117
= 15391 382
imp 15392 89
all 15393
imp 15394 89
imp 15395 89
imp 8942 15396
imp 15397 89
= 7 8295
imp 15399 89
all 15400
imp 15401 89
+ 9122 5
= 15403 382
imp 15404 89
all 15405
imp 15406 89
imp 15407 89
imp 15402 15408
imp 15409 89
imp 15410 1849
imp 15398 15411
+ 9134 17
= 15413 469
imp 15414 89
all 15415
imp 15416 89
imp 15417 89
imp 8330 15418
imp 15419 89
= 7 8326
imp 15421 89
all 15422
imp 15423 89
+ 9134 5
= 15425 469
imp 15426 89
all 15427
imp 15428 89
imp 15429 89
imp 15424 15430
imp 15431 89
imp 15432 109
imp 15420 15433
all 15434
= 272 521
imp 15436 89
all 15437
imp 15438 89
imp 15439 89
imp 270 15440
imp 15441 89
= 284 521
imp 15443 89
all 15444
imp 15445 89
imp 15446 89
imp 283 15447
imp 15448 89
imp 15449 109
imp 15442 15450
all 15451
all 15452
spec 296 132 1977
spec 15453 298 15454
spec 15435 5 15455
spec 15412 1 15456
+ 8300 5
= 382 15458
imp 15459 89
all 15460
imp 15461 89
imp 15462 89
imp 15402 15463
imp 15464 89
imp 15465 15410
+ 9156 5
= 15467 469
imp 15468 89
all 15469
imp 15470 89
imp 15471 89
imp 863 15472
imp 15473 89
imp 872 15474
all 15475
= 521 305
imp 15477 89
all 15478
imp 15479 89
imp 15480 89
imp 303 15481
imp 15482 89
= 314 521
imp 15484 89
all 15485
imp 15486 89
imp 15487 89
imp 303 15488
imp 15489 89
imp 15483 15490
all 15491
all 15492
spec 325 132 1977
spec 15493 117 15494
spec 15476 17 15495
spec 15466 5 15496
mp 341 15497 1977
mp 15390 15457 15498
spec 15466 1 15496
mp 353 15500 1977
mp 14958 15499 15501
intro 15502
intro 15503
gen 15504
gen 15505
gen 15506
gen 15507
gen 15508
mp 360 15382 15509
intro 15510
mp 311 1977 15008
intro 15512
dne 15513
mp 303 1977 15514
spec 15385 1 1977
= 15020 1
subst 15517 305 132 8879 15027
mp 315 15516 15518
intro 15519
mp 15387 1977 15520
intro 15521
gen 15522
mp 308 8870 15523
intro 15524
dne 15525
mp 318 15515 15526
intro 15527
intro 15528
gen 15529
gen 15530
gen 15531
gen 15532
mp 326 15511 15533
intro 15534
imp 256 89
all 15536
= 252 15165
= 9502 6064
= 132 117
imp 15539 15540
= 6043 13
= 245 5
imp 15542 15543
all 15544
spec 46 117 1977
spec 15545 17 15546
spec 15541 251 15547
+ 12714 132
= 15549 1
= 382 1
+ 12263 117
+ 12714 117
= 15552 15553
= 406 246
imp 15555 89
all 15556
imp 15557 89
= 244 464
imp 15559 89
all 15560
imp 15561 89
+ 541 117
= 15563 382
+ 12263 132
= 15565 382
imp 15566 209
imp 15564 15567
imp 15562 15568
= 1796 1286
imp 15570 89
all 15571
imp 15572 89
+ 1174 132
= 15574 469
* 464 1
+ 15576 245
= 15577 469
imp 15578 209
imp 15575 15579
imp 15573 15580
all 15581
= 2078 1797
imp 15583 89
all 15584
imp 15585 89
+ 1287 245
= 15587 521
* 1286 1
+ 15589 17
= 15590 521
imp 15591 209
imp 15588 15592
imp 15586 15593
all 15594
all 15595
= 244 1876
imp 15597 89
all 15598
imp 15599 89
+ 1798 117
= 15601 991
* 1797 1
+ 15603 17
= 15604 991
imp 15605 209
imp 15602 15606
imp 15600 15607
all 15608
all 15609
all 15610
= 252 1239
= 255 1239
imp 15613 209
imp 15612 15614
imp 250 15615
all 15616
all 15617
all 15618
all 15619
spec 264 245 1977
spec 15620 132 15621
spec 15611 17 15622
spec 15596 117 15623
spec 15582 1 15624
spec 15569 5 15625
mp 15558 15626 1977
mp 256 15627 1977
mp 253 15628 1977
mp 113 2887 15629
= 1796 464
imp 15631 89
all 15632
imp 15633 89
= 15549 382
= 15552 382
imp 15636 684
imp 15635 15637
imp 15634 15638
= 2078 1286
imp 15640 89
all 15641
imp 15642 89
+ 1174 245
= 15644 469
+ 15576 132
= 15646 469
imp 15647 209
imp 15645 15648
imp 15643 15649
all 15650
= 2103 1797
imp 15652 89
all 15653
imp 15654 89
+ 1287 382
= 15656 521
imp 15657 15592
imp 15655 15658
all 15659
all 15660
spec 15611 117 15622
spec 15661 17 15662
spec 15651 5 15663
spec 15639 1 15664
mp 250 15665 1977
mp 253 15666 1977
mp 256 15667 1977
mp 209 15630 15668
subst 1612 5 1 15669 2903
subst 2821 1 5 15670 2823
refl 15165
law 15672
subst 15554 5 1 15671 15673
= 1 15563
refl 255
law 15676
subst 15675 255 245 1977 15677
subst 15551 255 15165 15674 15678
subst 15550 245 15165 15679 1977
mp 15538 15548 15680
mp 14459 1977 15681
intro 15682
gen 15683
mp 15537 1977 15684
intro 15685
dne 15686
mp 37 1977 15687
intro 15688
gen 15689
mp 275 1977 15690
intro 15691
dne 15692
intro 15693
mp 288 1977 1977
intro 15695
intro 15696
mp 290 1977 15697
intro 15698
dne 15699
mp 288 15694 15700
intro 15701
mp 290 1977 15242
intro 15703
dne 15704
mp 283 15702 15705
intro 15706
mp 291 15707 1977
intro 15708
mp 276 1977 1977
intro 15710
intro 15711
mp 278 1977 15712
intro 15713
dne 15714
mp 276 15709 15715
intro 15716
mp 270 1977 1977
intro 15718
intro 15719
mp 278 1977 15720
intro 15721
dne 15722
mp 270 15717 15723
intro 15724
mp 279 15725 1977
intro 15726
intro 15727
gen 15728
gen 15729
gen 15730
gen 15731
mp 297 15535 15732
intro 15733
s 15549
+ 15735 1
= 15736 15549
imp 15737 89
all 15738
imp 15739 89
spec 186 252 1977
+ 15563 1
= 15742 15549
imp 15743 89
all 15744
imp 15745 89
= 15736 15563
imp 15747 89
all 15748
imp 15749 89
+ 14836 245
s 15751
+ 15752 1
* 464 17
+ 15754 132
= 15753 15755
imp 15756 89
all 15757
imp 15758 89
+ 15755 1
= 15760 5
imp 15761 89
all 15762
imp 15763 89
= 15753 5
imp 15765 89
all 15766
imp 15767 89
imp 15764 15768
imp 15759 15769
* 1286 132
+ 15771 382
s 15772
+ 15773 1
= 15774 17
imp 15775 89
all 15776
imp 15777 89
= 15774 5
imp 15779 89
all 15780
imp 15781 89
imp 113 15782
imp 15778 15783
all 15784
s 252
spec 130 15786 1977
spec 15785 255 15787
spec 15770 252 15788
+ 12714 246
+ 15790 1
= 15791 15563
imp 15792 89
all 15793
imp 15794 89
= 15736 15790
imp 15796 89
all 15797
imp 15798 89
+ 14836 464
= 15753 15800
imp 15801 89
all 15802
imp 15803 89
+ 15800 1
= 15805 5
imp 15806 89
all 15807
imp 15808 89
imp 15809 15768
imp 15804 15810
spec 15785 15201 15787
spec 15811 255 15812
+ 12714 243
+ 15814 1
= 15815 15790
imp 15816 89
all 15817
imp 15818 89
= 15736 15814
imp 15820 89
all 15821
imp 15822 89
+ 14836 246
= 15753 15824
imp 15825 89
all 15826
imp 15827 89
+ 15824 1
= 15829 5
imp 15830 89
all 15831
imp 15832 89
imp 15833 15768
imp 15828 15834
+ 251 266
spec 15785 15836 15787
spec 15835 15201 15837
= 15786 15836
= 15735 1
imp 15840 15768
spec 115 15786 1977
spec 15841 15836 15842
= 1 15814
addS 251 117
law 15845
refl 15836
law 15847
subst 15844 15836 15786 15846 15848
mp 15839 15843 15849
mp 15823 15838 15850
+ 12714 1
= 15852 12714
imp 15853 89
all 15854
imp 15855 89
+ 14836 1
= 15857 14836
imp 15858 89
all 15859
imp 15860 89
= 1796 5
imp 15862 89
all 15863
imp 15864 89
+ 14836 5
= 15829 15866
imp 15867 89
all 15868
imp 15869 89
imp 15865 15870
imp 15861 15871
+ 15771 1
= 15873 15771
imp 15874 89
all 15875
imp 15876 89
+ 15771 17
+ 15878 1
+ 15771 5
= 15879 15880
imp 15881 89
all 15882
imp 15883 89
imp 113 15884
imp 15877 15885
all 15886
+ 7286 1
= 15888 117
imp 15889 89
all 15890
imp 15891 89
+ 7286 17
+ 15893 1
= 15894 140
imp 15895 89
all 15896
imp 15897 89
imp 113 15898
imp 15892 15899
all 15900
all 15901
spec 149 251 1977
spec 15902 251 15903
spec 15887 266 15904
spec 15872 243 15905
spec 97 251 1977
mp 15856 15906 15907
mp 250 15908 1977
mp 15819 15851 15909
mp 15799 15813 15910
+ 541 1
= 15912 15563
imp 15913 89
all 15914
imp 15915 89
= 15791 541
imp 15917 89
all 15918
imp 15919 89
= 15805 15754
imp 15921 89
all 15922
imp 15923 89
+ 15754 1
= 15925 5
imp 15926 89
all 15927
imp 15928 89
imp 15929 15809
imp 15924 15930
+ 15771 1286
+ 15932 1
= 15933 17
imp 15934 89
all 15935
imp 15936 89
= 15933 5
imp 15938 89
all 15939
imp 15940 89
imp 113 15941
imp 15937 15942
all 15943
spec 130 15201 1977
spec 15944 254 15945
spec 15931 255 15946
* 246 173
+ 15948 1
= 15949 541
imp 15950 89
all 15951
imp 15952 89
= 15791 15948
imp 15954 89
all 15955
imp 15956 89
* 464 266
= 15805 15958
imp 15959 89
all 15960
imp 15961 89
+ 15958 1
= 15963 5
imp 15964 89
all 15965
imp 15966 89
imp 15967 15809
imp 15962 15968
spec 15944 15197 15945
spec 15969 254 15970
= 15201 15197
= 15790 1
imp 15973 15809
spec 115 15201 1977
spec 15974 15197 15975
= 1 15948
mulS 243 5
law 15978
refl 15197
law 15980
subst 15977 15197 15201 15979 15981
mp 15972 15976 15982
mp 15957 15971 15983
= 15963 1174
imp 15985 89
all 15986
imp 15987 89
imp 6870 15988
imp 14835 15989
= 2103 1286
imp 15991 89
all 15992
imp 15993 89
* 1286 17
+ 15995 1
= 15996 1287
imp 15997 89
all 15998
imp 15999 89
imp 113 16000
imp 15994 16001
all 16002
= 7185 117
imp 16004 89
all 16005
imp 16006 89
* 1797 17
+ 16008 1
= 16009 153
imp 16010 89
all 16011
imp 16012 89
imp 113 16013
imp 16007 16014
all 16015
all 16016
spec 162 243 1977
spec 16017 243 16018
spec 16003 6 16019
spec 15990 1 16020
mp 14831 16021 14869
mp 191 16022 1977
mp 15953 15984 16023
mp 15920 15947 16024
= 255 255
spec 15914 17 1977
mp 16026 16027 15677
intro 16028
mp 15916 16025 16029
mp 15795 15911 16030
mp 15750 15789 16031
= 255 252
= 15563 1
imp 16034 15764
spec 115 255 1977
spec 16035 252 16036
= 1 15549
refl 252
law 16039
subst 16038 252 245 1977 16040
subst 16034 245 252 16041 1977
mp 16033 16037 16042
mp 15746 16032 16043
mp 15740 15741 16044
intro 16045
imp 209 89
spec 241 1 1977
spec 240 5 16048
mp 16047 16049 1977
mp 191 16046 16050
intro 16051
dne 16052
intro 16053
intro 16054
intro 16055
gen 16056
gen 16057
gen 16058
gen 16059
gen 16060
gen 16061
mp 265 15734 16062
intro 16063
imp 2821 89
spec 214 5 11361
imp 692 684
spec 211 5 1977
spec 16067 1 16068
mp 205 16069 1977
mp 209 16066 16070
spec 13882 1 13883
subst 2821 1 5 1977 2823
mp 109 16072 16073
mp 113 1977 16074
intro 16075
mp 16065 16071 16076
intro 16077
gen 16078
gen 16079
mp 242 16064 16080
intro 16081
imp 122 89
= 226 225
= 225 5145
= 17 117
imp 16085 16086
imp 12058 16087
= 5145 226
imp 16089 1600
imp 1319 16090
all 16091
spec 231 5 1977
spec 16092 17 16093
spec 16088 1 16094
imp 13710 729
spec 211 17 1977
spec 16096 5 16097
mp 16083 16098 1977
mp 740 16095 16099
* 117 6
= 1 16101
refl 225
law 16103
subst 16102 225 226 1977 16104
mp 16084 16100 16105
subst 1612 5 17 16106 2903
mp 37 1977 16107
intro 16108
= 5145 225
imp 16110 14459
imp 137 16111
* 132 198
= 16113 226
imp 16114 3382
imp 2979 16115
all 16116
spec 231 17 1977
spec 16117 5 16118
spec 16112 1 16119
mp 122 16120 1977
mp 227 16121 1977
mp 37 1977 16122
intro 16123
mp 16083 16109 16124
intro 16125
dne 16126
intro 16127
gen 16128
gen 16129
gen 16130
mp 235 16082 16131
intro 16132
= 13309 0
= 132 133
= 1 9727
refl 5821
law 16137
subst 16136 5821 117 10521 16138
subst 16135 0 1 2824 16139
subst 3589 118 17 1977 16140
intro 16141
= 15203 0
= 10194 0
imp 16144 196
spec 223 64 1977
spec 16145 1 16146
+ 4336 5
= 16148 1
= 1 13719
mulS 1 5
law 16151
refl 13309
law 16153
subst 16150 13309 15203 16152 16154
subst 16149 13309 0 1977 16155
mp 16143 16147 16156
mp 196 16142 16157
intro 16158
+ 16101 13309
+ 16101 0
= 16160 16161
+ 1 13719
= 16163 12121
= 13719 0
imp 16164 16165
+ 1 13724
= 16167 13
= 13724 5
imp 16168 16169
all 16170
spec 46 13309 1977
spec 16171 0 16172
spec 16166 16101 16173
* 132 173
+ 16175 13719
= 16176 1
* 118 6
* 6117 173
= 16179 1
* 17 6
* 117 173
= 16182 1
+ 16175 0
= 1 16184
add0 16101
law 16186
refl 16161
law 16188
subst 16185 16161 16101 16187 16189
= 1 16175
refl 16101
law 16192
subst 16191 16101 16181 1977 16193
subst 16183 16101 16161 16190 16194
* 1 173
= 16179 16196
refl 16178
law 16198
subst 16197 118 17 1977 16199
subst 16180 16181 16161 16195 16200
+ 5182 117
+ 64 16202
+ 1 16203
= 1 16179
* 6064 9713
+ 5 132
* 16207 6035
= 16208 1
+ 1 64
+ 16210 16202
+ 12358 1
+ 5 10194
= 16212 16213
spec 22 64 9498
spec 16214 16202 16215
* 1 9713
* 117 9713
+ 16217 16218
* 5 6035
* 132 6035
+ 16220 16221
= 16222 1
+ 16210 16218
+ 12358 16221
= 16225 16212
= 16221 1
+ 117 5182
spec 9943 5182 9944
+ 10357 153
* 132 51
+ 16231 151
= 16232 1
+ 117 153
+ 132 151
= 16235 133
refl 16234
law 16237
subst 16236 153 5182 5198 16238
= 16232 12643
spec 53 117 1977
refl 16230
law 16242
subst 16240 10357 117 16241 16243
subst 16233 16234 16228 16239 16244
* 132 435
+ 16231 1418
= 16246 16247
spec 12428 51 12429
spec 16248 5 16249
subst 16227 16230 16228 16245 16250
subst 16227 16228 16202 16229 16251
refl 16224
law 16253
subst 16226 16218 16202 16252 16254
+ 1 16221
= 16222 16256
= 16220 1
+ 52 64
+ 9550 4336
+ 1 4336
= 16260 16261
refl 16259
law 16263
subst 16262 52 1 2837 16264
spec 9617 5 9618
subst 16258 16259 16210 16265 16266
refl 16219
law 16268
subst 16257 16217 16210 16267 16269
subst 16223 16224 16211 16255 16270
* 16207 1
+ 59 1418
= 16272 16273
spec 79 117 9628
spec 16274 9713 16275
subst 16209 16219 16211 16271 16276
subst 16209 16211 16204 16216 16277
* 6064 6
* 16207 173
= 16280 16272
refl 16279
law 16282
subst 16281 6 9713 12105 16283
spec 9943 1 9944
subst 16197 118 6064 16285 16199
subst 16180 16279 16206 16284 16286
subst 16180 16206 16204 16278 16287
subst 16205 16178 16204 16288 16199
+ 16202 16210
+ 5162 132
+ 16291 12358
= 16292 1
+ 64 117
+ 1 16294
+ 5182 16295
+ 4336 132
+ 5 16297
+ 5162 16298
= 16299 1
+ 5182 16294
+ 1 16301
+ 5162 16297
+ 5 16303
= 16304 8
+ 5162 10194
+ 4336 11515
= 16306 16307
spec 12535 64 12536
spec 16308 117 16309
refl 16302
law 16311
subst 16305 16301 16203 16310 16312
spec 12535 1 12536
spec 11517 16294 16314
subst 16300 16302 16204 16313 16315
+ 117 16210
+ 5182 16317
+ 132 12358
+ 5162 16319
= 16320 11515
= 16319 1
+ 117 64
+ 1 16323
+ 132 4336
+ 5 16325
= 16326 8
spec 9943 64 9944
refl 16324
law 16329
subst 16327 16323 16294 16328 16330
spec 6100 64 9963
subst 16322 16324 16295 16331 16332
refl 16318
law 16334
subst 16321 16317 16295 16333 16335
+ 16291 1
+ 5162 133
= 16337 16338
+ 1041 5
+ 16340 1
= 16341 12531
all 16342
spec 23 5182 1977
spec 16343 117 16344
spec 16339 16210 16345
subst 16293 16318 16296 16336 16346
subst 16293 16296 16204 16316 16347
+ 16202 13309
+ 16291 13719
= 16350 16337
= 13719 1
= 13719 59
subst 16353 6 9713 12105 16154
subst 16352 16217 16210 16267 16354
refl 16349
law 16356
subst 16351 13309 16210 16355 16357
= 16176 16163
= 16175 1
= 16175 1418
subst 16361 6 9713 12105 16193
subst 16360 16218 16202 16252 16362
refl 16160
law 16364
subst 16359 16101 16202 16363 16365
subst 16177 16349 16290 16358 16366
subst 16177 16290 16204 16348 16367
subst 16177 16204 16178 16289 16368
subst 16177 16178 16161 16201 16369
mp 16162 16174 16370
mp 16134 16159 16371
mp 14459 1977 16372
intro 16373
gen 16374
mp 121 1977 16375
intro 16376
dne 16377
intro 16378
intro 16379
gen 16380
gen 16381
gen 16382
mp 232 16133 16383
intro 16384
+ 5 198
= 16386 0
= 198 0
imp 16387 16388
imp 222 16389
all 16390
= 12121 0
imp 16392 1458
ind 222
intro 3005
mp 16393 16394 16395
= 9 0
nz 8
law 16398
s 18
= 16400 1
+ 17 6
= 1 16402
addS 5 1
law 16404
refl 16386
law 16406
subst 16403 16386 9 16405 16407
subst 16401 16386 0 1977 16408
mp 16397 16399 16409
intro 16410
dne 16411
intro 16412
intro 16413
gen 16414
mp 16391 16396 16415
gen 16416
mp 224 16385 16417
intro 16418
spec 8238 1 8239
spec 11130 5 16420
spec 7107 1 7108
mp 113 16422 1977
mp 192 16423 1977
mp 191 16421 16424
mp 209 16425 1977
mp 8220 8221 16426
intro 16427
dne 16428
intro 16429
intro 16430
gen 16431
gen 16432
mp 220 16419 16433
intro 16434
mp 197 13624 1977
= 244 117
imp 16437 89
all 16438
imp 16439 89
spec 16438 1 1977
+ 243 5
= 16442 1
= 1 138
refl 140
law 16445
subst 16444 140 17 1977 16446
subst 2427 17 140 16447 2852
= 16442 133
+ 51 6064
+ 117 198
+ 132 6
= 1 16452
= 16452 1
+ 132 9713
= 16455 1
+ 51 6117
= 16457 435
refl 6096
law 16459
subst 16458 118 6064 16285 16460
+ 132 435
+ 51 133
= 16462 16463
spec 9955 51 9956
spec 16464 1 16465
subst 16456 6096 16450 16461 16466
= 16452 133
refl 16451
law 16469
subst 16468 198 435 12135 16470
subst 16454 6095 16450 16467 16471
subst 16453 16451 16450 16472 16470
+ 6037 1
+ 6093 5
= 16475 1
+ 6093 1
= 16477 16463
spec 11530 117 11531
spec 16478 1 16479
subst 16476 6096 16450 16461 16480
= 16442 13
refl 406
law 16483
subst 16482 266 6037 10531 16484
subst 16443 16474 16450 16481 16485
subst 16443 16450 16451 16473 16486
subst 16449 198 5 12863 16487
subst 16443 140 17 16448 16488
mp 11125 16441 16489
intro 16490
mp 16440 1977 16491
intro 16492
gen 16493
mp 201 16436 16494
intro 16495
dne 16496
mp 11128 1977 16497
intro 16498
= 117 118
subst 16500 0 1 2824 5827
subst 15279 25 5 1977 16501
mp 37 1977 16502
intro 16503
dne 16504
mp 11128 1977 16505
intro 16506
mp 197 16499 16507
intro 16508
dne 16509
mp 11128 1977 16510
intro 16511
gen 16512
mp 112 1977 16513
intro 16514
dne 16515
intro 16516
intro 16517
gen 16518
gen 16519
mp 216 16435 16520
intro 16521
imp 191 89
= 8 173
imp 16524 89
all 16525
imp 16526 89
imp 16523 16527
all 16528
imp 211 16529
all 16530
imp 102 89
imp 16532 13652
all 16533
ind 211
mp 102 1977 3002
intro 16536
dne 16537
intro 16538
gen 16539
mp 16534 16535 16540
= 25 266
imp 16542 89
all 16543
imp 16544 89
spec 180 1 1977
spec 179 17 16546
spec 16096 1 1977
= 244 6
imp 16549 89
all 16550
imp 16551 89
imp 905 16552
spec 180 17 1977
spec 16553 1 16554
mp 126 16555 1977
subst 8235 198 5 12863 16556
mp 11128 1977 16557
intro 16558
mp 692 16548 16559
mp 684 16547 16560
subst 13706 198 5 12863 16561
mp 16545 1977 16562
intro 16563
gen 16564
mp 201 16436 16565
intro 16566
dne 16567
mp 16527 1977 16568
intro 16569
spec 102 6 1977
subst 13636 0 1 2824 16571
mp 16527 1977 16572
intro 16573
mp 197 16570 16574
intro 16575
dne 16576
intro 16577
gen 16578
intro 16579
gen 16580
mp 16531 16541 16581
mp 212 16522 16582
intro 16583
imp 16388 89
= 6 198
imp 16586 89
all 16587
imp 16588 89
imp 16585 16589
imp 203 16590
all 16591
= 0 198
imp 16593 89
all 16594
imp 16595 89
imp 1471 16596
ind 203
dne 4126
intro 16599
mp 16597 16598 16600
= 198 198
spec 16587 1 1977
refl 198
law 16604
mp 16602 16603 16605
intro 16606
intro 16607
intro 16608
gen 16609
mp 16592 16601 16610
mp 204 16584 16611
intro 16612
mp 191 16421 1977
spec 115 1 1977
spec 114 5 16615
subst 1612 5 1 1977 2903
mp 2821 16616 16617
mp 209 16614 16618
mp 8220 8221 16619
intro 16620
intro 16621
gen 16622
gen 16623
mp 195 16613 16624
intro 16625
nz 1
law 16627
= 16386 12091
+ 1 6
= 16630 12121
= 6 0
imp 16631 16632
+ 1 173
= 16634 13
= 173 5
imp 16635 16636
all 16637
spec 46 198 1977
spec 16638 0 16639
spec 16633 5 16640
= 16402 1
= 1 5820
refl 12091
law 16644
subst 16643 12091 5 12095 16645
subst 12071 5 12091 16646 1977
+ 17 9713
= 16648 1
+ 17 435
= 16650 12080
spec 9797 51 9798
spec 16651 1 16652
subst 16649 10985 12068 12078 16653
= 16402 25
subst 16655 198 435 12135 16407
subst 16642 10984 12068 16654 16656
subst 16642 12068 7 12110 16657
subst 16642 7 12091 16647 16658
mp 16629 16641 16659
mp 16388 16628 16660
mp 89 1977 16661
intro 16662
gen 16663
mp 184 1977 16664
intro 16665
dne 16666
intro 16667
gen 16668
mp 187 16626 16669
intro 16670
spec 13988 1 1977
+ 266 5
= 16673 198
= 1 140
refl 25
law 16676
subst 16675 25 5 1977 16677
subst 1612 5 25 16678 2903
= 16673 1
+ 51 42
s 25
s 140
= 1 16683
= 16683 1
+ 42 51
+ 5 117
+ 16687 51
= 16688 1
+ 1 6035
spec 10986 17 10988
+ 1 6063
+ 5 6068
= 16693 8
refl 16692
law 16695
subst 16694 6063 6035 6067 16696
+ 16687 1
= 16698 9795
spec 22 17 9498
spec 16699 51 16700
subst 16689 16692 16690 16697 16701
subst 16689 16690 16681 16691 16702
s 42
= 1 16688
+ 42 0
s 16706
+ 16687 0
s 16708
= 16709 198
add0 42
law 16711
refl 16707
law 16713
subst 16710 16706 42 16712 16714
addS 42 0
law 16716
subst 16689 16707 16704 16715 16717
refl 16686
law 16719
subst 16705 16686 16704 16718 16720
= 16683 198
spec 6065 1 6066
refl 16682
law 16724
subst 16722 25 42 16723 16725
subst 16685 16704 16686 16721 16726
subst 16685 16686 16681 16703 16727
subst 16684 16682 16681 16728 16725
+ 6037 5
= 16730 1
+ 51 140
= 16732 435
refl 12080
law 16734
subst 16733 25 42 16723 16735
= 16474 6096
spec 11530 17 11531
spec 16737 1 16738
subst 16731 12080 16681 16736 16739
= 16673 13
refl 174
law 16742
subst 16741 173 6035 6083 16743
subst 16680 12079 16681 16740 16744
subst 16680 16681 16682 16729 16745
subst 16674 25 5 16679 16746
mp 175 16672 16747
intro 16748
mp 13990 1977 16749
intro 16750
gen 16751
mp 112 1977 16752
intro 16753
dne 16754
intro 16755
gen 16756
gen 16757
mp 181 16671 16758
intro 16759
spec 135 1 1977
+ 118 5
= 16762 18
= 6118 118
= 6117 117
imp 16764 16765
= 7691 8
= 7690 5
imp 16767 16768
all 16769
spec 40 118 1977
spec 16770 17 16771
spec 16766 5 16772
+ 6117 17
= 16774 1
+ 1 16687
+ 138 5
= 1 16777
= 16777 1
+ 6030 5
= 16780 1
+ 5 6064
spec 32 117 9813
+ 17 6117
= 16784 25
refl 9795
law 16786
subst 16785 118 6064 16285 16787
+ 6030 1
+ 17 133
= 16789 16790
spec 9456 117 9457
spec 16791 1 16792
subst 16781 9795 16782 16788 16793
subst 16781 16782 16776 16783 16794
= 16777 13
spec 9943 5 9944
refl 164
law 16798
subst 16796 140 16687 16797 16799
subst 16779 16698 16776 16795 16800
subst 16778 164 16776 16801 16799
+ 6064 5
+ 16207 17
= 16804 1
+ 1 140
+ 5 138
= 16807 8
refl 16806
law 16809
subst 16808 140 16687 16797 16810
+ 16207 1
= 16812 6099
spec 22 117 9498
spec 16813 5 16814
subst 16805 16806 16776 16811 16815
= 16774 42
refl 16762
law 16818
subst 16817 118 6064 16285 16819
subst 16775 16803 16776 16816 16820
subst 16775 16776 164 16802 16821
subst 16775 164 18 1977 16822
mp 16763 16773 16823
mp 119 16761 16824
intro 16825
mp 137 1977 16826
intro 16827
gen 16828
mp 167 1977 16829
intro 16830
dne 16831
intro 16832
gen 16833
gen 16834
gen 16835
mp 172 16760 16836
intro 16837
+ 1128 1
= 16839 151
imp 16840 89
all 16841
imp 16842 89
+ 5892 1
= 16844 1128
imp 16845 89
all 16846
imp 16847 89
+ 5182 1418
+ 1128 16849
= 16850 151
spec 16846 16849 1977
+ 5162 64
+ 5892 16853
= 16854 568
= 1 9344
refl 821
law 16857
subst 16856 821 132 1977 16858
subst 2185 132 821 16859 8878
* 9344 5
+ 5162 16861
+ 5892 16862
* 9344 1
= 16863 16864
= 1 6117
refl 118
law 16867
subst 16866 118 17 1977 16868
subst 2427 17 118 16869 2852
= 16863 1
+ 5182 1041
+ 3134 16872
+ 64 16873
* 821 118
* 9344 6117
= 1 16876
= 16876 1
+ 5 245
* 16879 6064
+ 17 382
* 16881 16207
= 16882 1
+ 64 5182
+ 3134 1041
+ 16884 16885
+ 4336 5162
+ 383 6504
+ 16887 16888
= 16889 1
+ 5182 16885
+ 64 16891
+ 5162 16888
+ 4336 16893
= 16894 10194
+ 5162 9426
+ 383 11515
= 16896 16897
spec 12535 3134 12536
spec 16898 1041 16899
refl 16892
law 16901
subst 16895 16891 16873 16900 16902
+ 16887 1
= 16904 16307
spec 10304 5182 10305
spec 16905 16885 16906
subst 16890 16892 16874 16903 16907
* 5 6064
* 245 6064
+ 16909 16910
* 17 16207
* 382 16207
+ 16912 16913
= 16914 1
+ 16884 16910
+ 16887 16913
= 16917 16904
= 16913 1
+ 1273 1128
+ 6380 5892
= 16921 1
+ 3134 1128
+ 383 5892
= 16924 9426
spec 10024 117 10025
refl 16923
law 16927
subst 16925 1128 1041 16926 16928
+ 1 5892
= 16921 16930
refl 16920
law 16932
subst 16931 1273 3134 10026 16933
subst 16922 16923 16885 16929 16934
* 382 8
+ 6380 1544
= 16936 16937
* 469 8
* 469 5
+ 16940 2052
= 16939 16941
all 16942
spec 74 245 1977
spec 16943 1 16944
spec 16938 117 16945
subst 16919 16920 16885 16935 16946
refl 16916
law 16948
subst 16918 16910 16885 16947 16949
+ 1 16913
= 16914 16951
= 16912 1
+ 59 5182
+ 69 5162
= 16955 12380
refl 16954
law 16957
subst 16956 59 64 11575 16958
spec 9567 1 9568
spec 72 117 16960
subst 16953 16954 16884 16959 16961
refl 16911
law 16963
subst 16952 16909 16884 16962 16964
subst 16915 16916 16886 16950 16965
* 16881 1
+ 70 1544
= 16967 16968
* 140 1
+ 658 59
= 16970 16971
all 16972
spec 80 5 1977
spec 16973 245 16974
spec 16969 6064 16975
subst 16883 16911 16886 16966 16976
subst 16883 16886 16874 16908 16977
* 16879 118
* 16881 6117
= 16980 16967
refl 16979
law 16982
subst 16981 118 6064 16285 16983
* 1 6117
= 16876 16985
spec 9658 5 9659
refl 16875
law 16988
subst 16986 821 16879 16987 16989
subst 16878 16979 16880 16984 16990
subst 16878 16880 16874 16978 16991
subst 16877 16875 16874 16992 16989
+ 3134 5182
+ 64 16994
+ 1041 16995
+ 383 5162
+ 4336 16997
+ 6504 16998
= 16999 1
+ 1041 16994
+ 64 17001
+ 6504 16997
+ 4336 17003
= 17004 10194
= 17003 1
+ 1041 5182
+ 3134 17007
+ 6504 5162
+ 383 17009
= 17010 9426
+ 6504 1
+ 1 6504
= 17012 17013
spec 15 1041 1977
spec 17014 5182 17015
refl 17008
law 17017
subst 17011 17007 16872 17016 17018
+ 6504 9426
+ 383 17012
= 17020 17021
+ 6534 8
+ 6534 1
+ 5 17024
= 17023 17025
all 17026
spec 34 1041 1977
spec 17027 3134 17028
spec 17022 5182 17029
subst 17006 17008 16873 17019 17030
refl 17002
law 17032
subst 17005 17001 16873 17031 17033
+ 6504 10194
+ 4336 17012
= 17035 17036
spec 17027 64 17028
spec 17037 16994 17038
subst 17000 17002 16874 17034 17039
* 821 1
+ 5182 17041
+ 1041 17042
+ 6504 16862
= 17044 17012
= 16862 1
+ 64 3134
+ 5182 17047
+ 4336 383
+ 5162 17049
= 17050 1
+ 5182 3134
+ 64 17052
+ 5162 383
+ 4336 17054
= 17055 10194
spec 12381 3134 12382
refl 17053
law 17058
subst 17056 17052 16994 17057 17059
spec 16308 3134 16309
subst 17051 17053 16995 17060 17061
= 16862 11515
= 16861 1
* 16879 1
* 16881 5
= 17066 1
+ 59 1273
+ 69 6380
= 17069 1
+ 64 1273
+ 4336 6380
= 17072 10194
refl 17071
law 17074
subst 17073 1273 3134 10026 17075
= 17069 10030
refl 17068
law 17078
subst 17077 59 64 11575 17079
subst 17070 17071 17047 17076 17080
spec 16969 1 16975
subst 17067 17068 17047 17081 17082
= 16861 64
refl 17041
law 17085
subst 17084 821 16879 16987 17086
subst 17064 17065 17047 17083 17087
refl 17042
law 17089
subst 17063 17041 17047 17088 17090
subst 17046 17048 16995 17062 17091
refl 17043
law 17093
subst 17045 17042 16995 17092 17094
+ 1 16862
= 16863 17096
+ 1128 17042
refl 17098
law 17099
subst 17097 1128 1041 16926 17100
subst 16871 17043 16996 17095 17101
subst 16871 16996 16874 17040 17102
subst 16871 16874 16875 16993 17103
subst 16865 118 17 16870 17104
subst 16855 821 132 16860 17105
mp 16851 16852 17106
intro 17107
mp 16848 1977 17108
intro 17109
gen 17110
mp 121 1977 17111
intro 17112
dne 17113
mp 16843 1977 17114
intro 17115
gen 17116
mp 136 1977 17117
intro 17118
dne 17119
intro 17120
intro 17121
gen 17122
gen 17123
gen 17124
gen 17125
mp 163 16838 17126
intro 17127
+ 6027 1
= 17129 138
imp 17130 89
all 17131
imp 17132 89
+ 1131 1
= 17134 6027
imp 17135 89
all 17136
imp 17137 89
+ 6027 8
= 17139 138
spec 17136 8 1977
+ 1131 18
= 17142 6064
+ 9344 1
= 17142 17144
= 17142 1
+ 5 6090
+ 1 17147
+ 821 118
+ 9344 6117
= 1 17150
= 17150 1
+ 16879 6064
+ 16881 16207
= 17154 1
+ 1 6090
+ 5 17156
spec 32 6090 9813
+ 245 6064
+ 5 17159
+ 382 16207
+ 17 17161
= 17162 25
= 17161 1
+ 1 6027
+ 5 1131
= 17166 8
spec 9658 117 9659
refl 17165
law 17169
subst 17167 6027 6090 17168 17170
+ 469 8
+ 5 2023
= 17172 17173
all 17174
spec 34 245 1977
spec 17175 1 17176
spec 6055 117 17177
subst 17164 17165 17156 17171 17178
refl 17160
law 17180
subst 17163 17159 17156 17179 17181
+ 16881 1
+ 17 1493
= 17183 17184
spec 9456 245 9457
spec 17185 6064 17186
subst 17155 17160 17157 17182 17187
subst 17155 17157 17148 17158 17188
+ 16879 118
+ 16881 6117
= 17191 17183
refl 17190
law 17193
subst 17192 118 6064 16285 17194
+ 1 6117
= 17150 17196
refl 17149
law 17198
subst 17197 821 16879 16987 17199
subst 17152 17190 17153 17195 17200
subst 17152 17153 17148 17189 17201
subst 17151 17149 17148 17202 17199
+ 6090 13
+ 132 382
+ 17205 9508
= 17206 1
+ 1 16879
+ 117 17208
+ 5 16881
+ 132 17210
= 17211 1
+ 117 16879
+ 1 17213
+ 132 16881
+ 5 17215
= 17216 8
+ 132 25
= 17218 16790
spec 9955 5 9956
spec 17219 245 17220
refl 17214
law 17222
subst 17217 17213 17147 17221 17223
spec 6100 16879 9963
subst 17212 17214 17148 17224 17225
+ 245 13
+ 117 17227
+ 382 9508
+ 132 17229
= 17230 133
= 17229 1
+ 1 821
+ 5 9344
= 17234 8
refl 17233
law 17236
subst 17235 821 16879 16987 17237
spec 6055 5 17177
subst 17232 17233 17208 17238 17239
refl 17228
law 17241
subst 17231 17227 17208 17240 17242
+ 17205 1
+ 132 1493
= 17244 17245
+ 821 1
= 17247 9952
all 17248
spec 23 117 1977
spec 17249 245 17250
spec 17246 13 17251
subst 17207 17228 17209 17243 17252
subst 17207 17209 17148 17226 17253
+ 6090 8
+ 17205 18
= 17256 17244
refl 17255
law 17258
subst 17257 8 13 9755 17259
+ 1 18
= 17142 17261
refl 17139
law 17263
subst 17262 6027 6090 17168 17264
subst 17146 17255 17204 17260 17265
subst 17146 17204 17148 17254 17266
subst 17146 17148 17149 17203 17267
subst 17145 118 17 16870 17268
subst 17143 821 132 16860 17269
mp 17140 17141 17270
intro 17271
mp 17138 1977 17272
intro 17273
gen 17274
mp 121 1977 17275
intro 17276
dne 17277
mp 17133 1977 17278
intro 17279
gen 17280
mp 136 1977 17281
intro 17282
dne 17283
intro 17284
intro 17285
gen 17286
gen 17287
gen 17288
gen 17289
mp 150 17128 17290
intro 17291
= 6098 17
spec 3607 8 1977
+ 245 18
= 17295 1
= 17295 13
= 1 7690
subst 17298 6117 117 1977 7816
refl 117
law 17300
subst 1745 117 6117 17299 17301
+ 1 16207
+ 7690 5
= 1 17304
= 17304 1
+ 7984 5
= 17307 1
+ 5 9502
spec 32 132 9813
+ 17 821
= 17311 25
spec 6044 1 6045
refl 6099
law 17314
subst 17312 133 9502 17313 17315
+ 7984 1
+ 17 1334
= 17317 17318
spec 9456 132 9457
spec 17319 1 17320
subst 17308 6099 17309 17316 17321
subst 17308 17309 17303 17310 17322
= 17304 13
spec 6044 5 6045
refl 6118
law 17326
subst 17324 6117 16207 17325 17327
subst 17306 16812 17303 17323 17328
subst 17305 6118 17303 17329 17327
+ 132 13
+ 245 9508
= 17332 1
+ 5 7690
= 17334 8
refl 17196
law 17336
subst 17335 6117 16207 17325 17337
spec 6056 1 6057
spec 9954 5 17339
subst 17333 17196 17303 17338 17340
= 17295 1334
refl 6098
law 17343
subst 17342 8 13 9755 17344
subst 17296 17331 17303 17341 17345
subst 17296 17303 6118 17330 17346
subst 17297 6117 117 17302 17347
subst 17296 118 17 16870 17348
mp 17293 17294 17349
intro 17350
mp 3609 1977 17351
intro 17352
gen 17353
mp 121 1977 17354
intro 17355
dne 17356
mp 1319 1977 17357
intro 17358
gen 17359
mp 121 1977 17360
intro 17361
dne 17362
intro 17363
intro 17364
gen 17365
gen 17366
gen 17367
mp 131 17292 17368
intro 17369
= 12091 1
spec 111 0 1977
= 5820 1
subst 17373 5 1 1977 12095
mp 17371 17372 17374
intro 17375
intro 17376
gen 17377
gen 17378
mp 116 17370 17379
intro 17380
= 12116 198
spec 105 51 1977
= 1 6
subst 17384 198 435 12135 16605
subst 12120 435 198 17385 12118
mp 17382 17383 17386
intro 17387
gen 17388
mp 108 17381 17389
intro 17390
spec 100 1 1977
spec 3 1 1977
mp 3 17392 17393
intro 17394
gen 17395
mp 103 17391 17396
intro 17397
= 12121 1
spec 95 0 1977
mp 17399 17400 12125
intro 17401
gen 17402
mp 98 17398 17403
intro 17404
spec 90 1 1977
mp 56 17406 10088
intro 17407
gen 17408
mp 93 17405 17409
intro 17410
* 69 198
* 17 226
= 17412 17413
imp 84 17414
all 17415
* 59 0
* 1 0
* 5 17418
= 17417 17419
ind 84
* 69 0
= 17422 1
* 5 0
= 3019 70
= 1 17424
mul0 1
law 17427
refl 17418
law 17429
subst 17426 17418 0 17428 17430
refl 17424
law 17432
subst 17425 0 17418 17431 17433
= 1 3019
mul0 5
law 17436
subst 17435 17424 0 17437 17433
subst 2792 17424 17419 17434 17438
mul0 59
law 17440
subst 17423 0 17419 17439 17441
mp 17420 17421 17442
* 714 6
= 17444 1
+ 82 69
* 714 5
+ 17447 714
= 17448 1
+ 83 69
+ 12785 714
= 17451 1
+ 59 5
* 17 17453
+ 69 17
* 117 17455
= 17456 658
= 1 16181
mulS 5 1
law 17459
refl 226
law 17461
subst 17458 226 17453 17460 17462
refl 17454
law 17464
subst 17457 17453 226 17463 17465
= 1 17456
+ 69 1
* 117 17468
+ 12785 658
= 17469 17470
spec 10370 59 10371
spec 17471 5 17472
subst 17467 17454 17450 17473 17465
subst 17452 17454 17413 17466 17474
= 17448 11874
refl 17446
law 17477
subst 17476 82 83 1977 17478
subst 17449 17450 17413 17475 17479
mulS 69 1
law 17481
subst 17445 17446 17413 17480 17482
intro 17483
gen 17484
mp 17416 17443 17485
gen 17486
gen 17487
mp 87 17411 17488
intro 17489
+ 117 17
* 17491 5
= 17492 1
* 1 18
* 5 17491
= 17495 1
+ 1369 64
+ 5182 4336
= 17498 1
+ 70 64
+ 153 4336
= 17501 2957
spec 66 1 1977
spec 65 5 17503
refl 17500
law 17505
subst 17502 64 59 17504 17506
= 17498 16261
spec 65 17 17503
refl 17497
law 17510
subst 17508 1369 70 17509 17511
subst 17499 17500 77 17507 17512
* 5 118
+ 5182 59
= 17514 17515
spec 73 17 9603
spec 17516 5 17517
subst 17496 17497 77 17513 17518
* 17491 1
* 1 17491
= 17520 17521
spec 66 18 1977
spec 17522 1 17523
subst 17493 17494 77 17519 17524
gen 17525
gen 17526
gen 17527
mp 81 17490 17528
intro 17529
* 17 16386
+ 69 225
= 17531 17532
imp 72 17533
all 17534
* 5 12121
+ 59 17424
= 17536 17537
ind 72
* 17 12091
= 17540 1
= 69 1
+ 59 0
+ 69 0
= 17544 17468
refl 17543
law 17546
subst 17545 0 17424 17438 17547
= 1 17544
add0 59
law 17550
subst 17549 17543 59 17551 17547
subst 17542 17543 17537 17548 17552
= 17540 70
refl 17536
law 17555
subst 17554 12121 1 12125 17556
subst 17541 59 17537 17553 17557
mp 17538 17539 17558
* 117 16402
= 17560 1
* 17 9
* 117 16400
= 17563 1
+ 68 17
* 117 18
+ 17566 117
= 17567 1
+ 71 17
+ 714 153
+ 17570 117
= 17571 1
+ 70 17
+ 69 17573
+ 153 117
+ 714 17575
+ 714 1
= 17576 17577
mulS 17 1
law 17579
subst 16102 225 17573 17580 16104
refl 17574
law 17582
subst 17578 17573 225 17581 17583
+ 17570 1
+ 714 2957
= 17585 17586
+ 5160 5
+ 17588 1
+ 5160 8
= 17589 17590
all 17591
spec 23 69 1977
spec 17592 70 17593
spec 17587 17 17594
subst 17572 17574 17532 17584 17595
= 17567 6064
refl 17565
law 17598
subst 17597 68 71 1977 17599
subst 17568 17569 17532 17596 17600
mulS 17 8
law 17602
subst 17564 17565 17532 17601 17603
= 17560 658
refl 17531
law 17606
subst 17605 16386 9 16405 17607
subst 17561 17562 17532 17604 17608
intro 17609
gen 17610
mp 17535 17559 17611
gen 17612
gen 17613
mp 75 17530 17614
intro 17615
= 226 14945
imp 65 17617
all 17618
= 17418 48
ind 65
= 17424 1
subst 2942 48 0 2940 2944
subst 17622 0 48 17623 17428
mp 17620 17621 17624
= 16181 1
= 17455 1
+ 64 5
* 6 17
= 1 17629
spec 62 1 1977
spec 61 5 17631
refl 14945
law 17633
subst 17630 14945 17628 17632 17634
= 17455 42
refl 17453
law 17637
subst 17636 59 64 1977 17638
subst 17627 17628 14945 17635 17639
subst 17626 17453 14945 17640 17460
intro 17641
gen 17642
mp 17619 17625 17643
gen 17644
mp 67 17616 17645
intro 17646
* 6 198
+ 226 198
= 17648 17649
imp 61 17650
all 17651
+ 17418 0
= 15085 17653
ind 61
= 15089 1
+ 17424 0
= 1 17657
add0 17418
law 17659
refl 17653
law 17661
subst 17658 17653 17418 17660 17662
subst 2792 17418 17653 17663 17431
subst 17656 0 17653 17664 15093
mp 17654 17655 17665
* 173 6
= 17667 1
+ 12345 173
= 17669 1
+ 60 6
+ 69 5
+ 17672 173
= 17673 1
+ 60 5
s 17675
+ 17672 17
s 17677
= 17678 1
+ 17453 1
s 17680
+ 17455 5
s 17682
= 17683 1
+ 17453 198
+ 17455 6
= 17686 16630
refl 17685
law 17688
subst 17687 17453 226 17463 17689
= 1 17686
addS 17453 1
law 17692
subst 17691 17685 17681 17693 17689
subst 17684 17685 17649 17690 17694
= 17678 198
+ 17672 1
+ 17468 5
= 17697 17698
+ 804 1
+ 17577 5
= 17700 17701
all 17702
spec 29 59 1977
spec 17703 1 17704
spec 17699 5 17705
refl 17676
law 17707
subst 17696 17675 17680 17706 17708
subst 17679 17681 17649 17695 17709
addS 60 5
law 17711
subst 17674 17676 17649 17710 17712
= 17669 16634
subst 17714 58 60 1977 15213
subst 17670 17671 17649 17713 17715
mulS 6 1
law 17717
subst 17668 15211 17649 17716 17718
intro 17719
gen 17720
mp 17652 17666 17721
gen 17722
mp 63 17647 17723
intro 17724
* 51 198
= 17726 198
imp 56 17727
all 17728
* 51 0
= 17730 0
ind 56
mul0 51
law 17733
mp 17731 17732 17734
* 51 6
= 17736 1
+ 55 51
+ 363 51
= 17739 1
+ 55 0
s 17741
+ 363 0
s 17743
= 17744 1
s 55
= 364 198
refl 17746
law 17748
subst 17747 55 1 1977 17749
= 17744 198
add0 55
law 17752
refl 17742
law 17754
subst 17751 17741 55 17753 17755
subst 17745 17746 198 17750 17756
addS 55 0
law 17758
subst 17740 17742 198 17757 17759
mulS 51 1
law 17761
subst 17737 17738 198 17760 17762
intro 17763
gen 17764
mp 17729 17735 17765
mp 57 17725 17766
intro 17767
= 9550 1
+ 17418 1
+ 17424 5
= 17771 1
= 17771 13
refl 17770
law 17774
subst 17773 17418 0 17428 17775
subst 17772 2 1 17393 17776
mulS 1 0
law 17778
subst 17769 17770 1 17777 17779
gen 17780
mp 54 17768 17781
intro 17782
* 0 198
= 17784 0
imp 49 17785
all 17786
* 0 0
= 17788 0
ind 49
mul0 0
law 17791
mp 17789 17790 17792
* 0 6
= 17794 1
+ 48 0
+ 2941 0
= 17797 1
add0 48
law 17799
subst 17798 48 0 1977 17800
mulS 0 1
law 17802
subst 17795 17796 0 17801 17803
intro 17804
gen 17805
mp 17787 17793 17806
mp 50 17783 17807
intro 17808
= 118 25
imp 17810 14459
= 133 8
imp 17812 3382
all 17813
spec 40 17 1977
spec 17814 5 17815
spec 17811 1 17816
= 140 1
= 16687 1
spec 14 5 12117
subst 17819 13 8 17820 1977
subst 17818 42 8 17821 16723
mp 36 17817 17822
intro 17823
gen 17824
gen 17825
gen 17826
mp 47 17809 17827
intro 17828
+ 17 198
= 17830 16386
imp 17831 37
imp 38 17832
all 17833
= 12091 12121
imp 17835 109
ind 38
subst 17373 12121 1 12125 1977
subst 1849 12091 1 17838 16646
intro 17839
mp 17836 17837 17840
= 16682 9
inj 25 8
law 17843
+ 117 6
= 17845 1
subst 17846 16386 9 16405 1977
= 1 17845
addS 17 1
law 17849
refl 17830
law 17851
subst 17848 17830 16682 17850 17852
subst 16685 17830 9 17847 17853
mp 17842 17844 17854
mp 36 1977 17855
intro 17856
intro 17857
gen 17858
mp 17834 17841 17859
gen 17860
gen 17861
mp 41 17829 17862
intro 17863
+ 117 18
= 17865 1
+ 17491 5
= 17867 1
+ 9508 1
+ 17 117
+ 17870 1
= 17871 10221
spec 9456 17 9457
spec 17872 1 17873
= 17867 13
spec 6065 5 6066
refl 19
law 17877
subst 17875 18 9508 17876 17878
subst 17868 17869 31 17874 17879
= 1 17867
+ 17491 1
= 17882 10220
spec 6120 5 6121
spec 17883 1 17884
subst 17881 19 20 17885 17878
subst 17866 19 31 17880 17886
gen 17887
gen 17888
gen 17889
mp 35 17864 17890
intro 17891
+ 17 13
+ 140 17
= 1 17894
spec 6120 1 6121
spec 9455 5 17896
refl 26
law 17898
subst 17895 26 17893 17897 17899
= 17865 118
refl 20
law 17902
subst 17901 8 13 9755 17903
subst 17866 17893 26 17900 17904
subst 17868 20 26 17905 17885
gen 17906
gen 17907
gen 17908
mp 30 17892 17909
intro 17910
+ 18 198
+ 17 16386
= 17912 17913
imp 21 17914
all 17915
+ 8 0
+ 5 12121
= 17917 17918
ind 21
+ 18 0
= 17921 1
= 18 25
= 1 12091
refl 12121
law 17925
subst 17924 12121 1 12125 17926
refl 8
law 17928
subst 17923 1 12121 17927 17929
add0 8
law 17931
subst 17922 8 17918 17930 17932
mp 17919 17920 17933
+ 17491 6
= 17935 1
s 19
s 17867
= 17938 1
s 20
s 17865
= 17941 1
+ 17 9
+ 117 16400
= 17944 118
refl 17943
law 17946
subst 17945 9 16386 16408 17947
= 1 17944
addS 17 8
law 17950
subst 17949 17943 17940 17951 17947
subst 17942 17943 17913 17948 17952
= 17938 198
refl 17937
law 17955
subst 17954 19 20 1977 17956
subst 17939 17940 17913 17953 17957
addS 18 1
law 17959
subst 17936 17937 17913 17958 17960
intro 17961
gen 17962
mp 17916 17934 17963
gen 17964
gen 17965
mp 24 17911 17966
intro 17967
= 16386 12063
imp 14 17969
all 17970
= 12121 2
ind 14
+ 0 5
= 1 17974
refl 2
law 17976
subst 17975 2 1 17393 17977
subst 17371 1 2 17978 12125
mp 17972 17973 17979
s 13
= 1 12066
spec 11 1 1977
spec 10 5 17983
subst 17982 12063 17981 17984 12137
= 16400 198
refl 9
law 17987
subst 17986 8 13 1977 17988
subst 16401 17981 12063 17985 17989
subst 16642 9 12063 17990 16405
intro 17991
gen 17992
mp 17971 17980 17993
gen 17994
mp 16 17968 17995
intro 17996
+ 6 198
s 16386
= 17998 17999
imp 10 18000
all 18001
+ 198 0
= 18003 12122
ind 10
+ 6 0
= 18006 1
subst 16586 1 12121 17927 16605
add0 198
law 18009
subst 18007 198 12122 18008 18010
mp 18004 18005 18011
+ 173 6
= 18013 1
s 7
s 12069
= 18016 1
s 9
s 16400
= 18019 198
refl 18018
law 18021
subst 18020 9 16386 16408 18022
= 18016 198
refl 18015
law 18025
subst 18024 7 9 1977 18026
subst 18017 18018 17999 18023 18027
addS 6 1
law 18029
subst 18014 18015 17999 18028 18030
intro 18031
gen 18032
mp 18002 18012 18033
gen 18034
mp 12 17997 18035
intro 18036
+ 0 198
= 18038 198
imp 3 18039
all 18040
+ 0 0
= 18042 0
ind 3
add0 0
law 18045
mp 18043 18044 18046
+ 0 6
= 18048 1
s 2
s 17974
= 18051 198
refl 18050
law 18053
subst 18052 2 1 1977 18054
addS 0 1
law 18056
subst 18049 18050 198 18055 18057
intro 18058
gen 18059
mp 18041 18047 18060
mp 4 18037 18061"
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
noncomputable def part10 := take Peanis.Theory.pa part9.rest 12
theorem result10 : part10.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part10.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part9.rest 12 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0)))) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n1) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n2) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0)))) → False)) → False) → ((∀ n6 : Nat, ((((((∀ n7 : Nat, (((n0 + n7) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n2 = 0) → (n3 = 0)) → (((((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n3) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n3) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n3) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n7 * n6) = n2) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n0) → False)) → False) → (((n2 = 0) → False) → (((∀ n7 : Nat, (((n0 * n7) = n6) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0)))) → False)) → False) → False) → (n3 = 0)) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n1) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n4 = n5)))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0))))) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n1)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n2) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n2)))))))) → (((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0))))) → (∃ n6 : Nat, (((∃ n7 : Nat, ((n0 + n7) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n2 = 0) → (n3 = 0)) ∧ ((∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n3)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n3) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n3) * n9))) + n7)))))))) ∧ ((n7 * n6) = n2))) ∧ ((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n0)) → (((n2 = 0) → False) → ((∃ n7 : Nat, ((n0 * n7) = n6)) → False)))))))) ∧ ((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0))))) → False) → (n3 = 0))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n4)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n1)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n5)))))))) → (n4 = n5)))))))))))) :=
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
