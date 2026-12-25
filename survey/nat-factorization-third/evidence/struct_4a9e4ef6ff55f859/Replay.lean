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
v n1
* 2 3
s 4
v n0
+ 5 6
v n2
= 7 8
bot
imp 9 10
all 11
imp 12 10
v n3
* 2 14
s 15
+ 16 6
= 17 14
imp 18 10
all 19
imp 20 10
= 3 0
imp 21 22
+ 14 6
= 24 15
imp 25 10
all 26
imp 27 10
v n6
+ 29 14
* 2 29
= 30 31
+ 2 6
* 1 3
s 34
= 33 35
imp 36 10
all 37
imp 38 10
* 6 35
+ 40 1
= 8 41
imp 42 10
all 43
imp 44 10
imp 45 10
imp 39 46
imp 47 10
s 8
+ 49 6
v n11
* 2 51
= 50 52
imp 53 10
all 54
imp 55 10
s 3
+ 57 6
* 49 14
s 59
= 58 60
imp 61 10
all 62
imp 63 10
v n4
* 6 60
+ 66 3
= 65 67
imp 68 10
all 69
imp 70 10
imp 71 10
imp 64 72
imp 73 10
* 49 3
s 75
+ 76 6
s 49
* 78 14
s 79
= 77 80
imp 81 10
all 82
imp 83 10
* 6 80
+ 85 75
= 65 86
imp 87 10
all 88
imp 89 10
imp 90 10
imp 84 91
imp 92 10
imp 74 93
imp 56 94
all 95
all 96
v n5
s 98
+ 99 6
v n9
* 2 101
s 102
* 103 3
s 104
= 100 105
imp 106 10
all 107
imp 108 10
* 6 105
+ 110 98
= 8 111
imp 112 10
all 113
imp 114 10
imp 115 10
imp 109 116
imp 117 10
imp 118 10
imp 97 119
imp 120 10
imp 121 10
imp 48 122
imp 123 10
imp 124 10
all 125
imp 126 10
imp 127 10
all 128
imp 129 10
= 50 51
imp 131 10
all 132
imp 133 10
imp 134 94
all 135
all 136
s 65
+ 138 6
s 101
* 140 3
s 141
= 139 142
imp 143 10
all 144
imp 145 10
* 6 142
+ 147 65
= 8 148
imp 149 10
all 150
imp 151 10
imp 152 10
imp 146 153
imp 154 10
imp 155 10
imp 137 156
imp 157 10
imp 158 10
imp 48 159
imp 160 10
imp 161 10
all 162
imp 163 10
imp 164 10
all 165
imp 166 10
v n8
= 50 168
imp 169 10
all 170
imp 171 10
imp 172 94
all 173
all 174
s 14
+ 176 6
s 29
* 178 3
s 179
= 177 180
imp 181 10
all 182
imp 183 10
* 6 180
+ 185 14
= 8 186
imp 187 10
all 188
imp 189 10
imp 190 10
imp 184 191
imp 192 10
imp 193 10
imp 175 194
imp 195 10
imp 196 10
imp 48 197
imp 198 10
imp 199 10
all 200
imp 201 10
imp 202 10
all 203
imp 204 10
* 3 6
* 206 98
= 207 8
imp 208 10
imp 205 209
imp 210 10
imp 211 10
imp 167 212
imp 213 10
imp 214 10
imp 130 215
imp 216 10
imp 217 10
imp 32 218
imp 219 10
imp 220 10
all 221
imp 222 10
imp 223 10
all 224
imp 225 10
imp 226 10
all 227
imp 228 10
imp 229 10
all 230
imp 231 10
imp 28 232
imp 233 10
imp 23 234
imp 235 10
= 33 65
imp 237 10
all 238
imp 239 10
= 206 98
imp 241 10
all 242
imp 243 10
= 6 1
imp 245 10
= 6 65
imp 246 247
imp 244 248
all 249
imp 250 10
imp 240 251
imp 252 10
+ 98 6
= 254 1
imp 255 10
all 256
imp 257 10
imp 258 22
= 8 0
imp 260 22
v n7
= 50 262
imp 263 10
all 264
imp 265 10
v n10
* 3 267
s 268
+ 269 6
= 270 80
imp 271 10
all 272
imp 273 10
+ 85 268
= 65 275
imp 276 10
all 277
imp 278 10
imp 279 10
imp 274 280
imp 281 10
imp 74 282
imp 266 283
all 284
all 285
* 99 3
s 287
= 177 288
imp 289 10
all 290
imp 291 10
* 6 288
+ 293 14
= 8 294
imp 295 10
all 296
imp 297 10
imp 298 10
imp 292 299
imp 300 10
imp 301 10
imp 286 302
imp 303 10
imp 304 10
imp 48 305
imp 306 10
imp 307 10
all 308
imp 309 10
imp 310 10
all 311
imp 312 10
* 6 3
= 314 14
imp 315 10
imp 313 316
imp 317 10
imp 318 10
all 319
imp 320 10
= 33 98
imp 322 10
all 323
imp 324 10
imp 260 10
* 98 6
= 327 3
imp 328 10
all 329
imp 330 10
imp 331 10
imp 326 332
imp 325 333
imp 334 10
imp 321 335
imp 336 10
imp 337 10
imp 261 338
imp 339 10
imp 340 10
imp 259 341
imp 342 10
imp 343 10
all 344
imp 345 10
imp 253 346
imp 253 10
= 6 0
imp 348 349
imp 350 10
imp 347 351
imp 352 10
imp 353 349
imp 236 354
all 355
all 356
imp 13 357
all 358
all 359"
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
= 7 17
imp 246 89
all 247
imp 248 89
imp 215 249
all 250
all 251
imp 201 89
imp 253 219
all 254
all 255
s 51
+ 257 1
* 51 5
s 259
= 258 260
imp 261 89
all 262
imp 263 89
* 1 260
+ 265 51
= 17 266
imp 267 89
all 268
imp 269 89
imp 270 89
imp 264 271
imp 272 89
= 184 0
imp 274 89
all 275
imp 276 89
* 183 127
s 278
= 7 279
imp 280 89
all 281
imp 282 89
* 1 279
+ 284 5
= 142 285
imp 286 89
all 287
imp 288 89
imp 289 89
imp 283 290
imp 291 89
* 183 5
s 293
+ 294 1
s 183
* 296 127
s 297
= 295 298
imp 299 89
all 300
imp 301 89
* 1 298
+ 303 293
= 142 304
imp 305 89
all 306
imp 307 89
imp 308 89
imp 302 309
imp 310 89
imp 292 311
imp 277 312
all 313
all 314
imp 273 89
imp 315 316
imp 317 89
imp 318 89
imp 273 319
imp 320 89
imp 321 89
all 322
imp 323 89
imp 324 89
all 325
imp 326 89
+ 51 1
= 328 6
imp 329 89
all 330
imp 331 89
all 332
= 328 17
imp 334 89
all 335
imp 336 89
= 328 5
imp 338 89
all 339
imp 340 89
= 328 69
imp 342 89
all 343
imp 344 89
imp 341 345
imp 337 346
all 347
all 348
* 127 1
= 350 17
imp 351 89
all 352
imp 353 89
= 350 69
imp 355 89
all 356
imp 357 89
imp 354 358
all 359
all 360
all 361
imp 188 123
all 363
all 364
= 25 69
imp 366 89
all 367
imp 368 89
imp 341 369
all 370
all 371
= 8 127
imp 373 89
all 374
imp 375 89
= 59 17
imp 377 89
all 378
imp 379 89
imp 376 380
imp 341 381
all 382
imp 136 89
imp 383 384
imp 385 89
imp 386 89
imp 341 387
imp 388 89
imp 389 89
all 390
imp 391 89
all 392
all 393
s 127
= 7 395
imp 396 89
all 397
imp 398 89
* 395 1
+ 400 5
= 401 17
imp 402 89
all 403
imp 404 89
imp 405 89
imp 399 406
imp 407 89
imp 408 89
all 409
imp 410 89
all 411
all 412
* 279 1
+ 414 5
= 415 142
imp 416 89
all 417
imp 418 89
imp 419 89
imp 283 420
imp 421 89
imp 422 292
all 423
all 424
all 425
all 426
imp 292 89
all 428
imp 429 89
all 430
all 431
all 432
imp 341 212
all 434
* 5 5
* 5 436
s 437
= 58 438
imp 439 89
all 440
imp 441 89
imp 341 442
all 443
* 127 17
* 445 59
* 163 70
= 446 447
all 448
all 449
all 450
all 451
= 328 142
imp 453 89
all 454
imp 455 89
= 8 142
imp 457 89
all 458
imp 459 89
v n5
= 59 461
imp 462 89
all 463
imp 464 89
imp 460 465
imp 341 466
all 467
= 25 127
imp 469 89
all 470
imp 471 89
* 183 461
s 473
* 474 5
* 395 461
s 476
* 477 1
s 478
= 475 479
imp 480 89
all 481
imp 482 89
imp 483 89
all 484
imp 485 89
imp 249 486
imp 472 487
imp 468 488
imp 456 489
all 490
all 491
all 492
all 493
s 70
* 5 495
+ 496 1
* 17 497
s 498
s 69
* 500 495
= 499 501
all 502
all 503
all 504
= 59 127
imp 506 89
all 507
imp 508 89
imp 219 509
imp 341 510
all 511
= 7 127
imp 513 89
all 514
imp 515 89
* 6 142
s 517
* 518 1
* 395 142
s 520
* 521 17
s 522
= 519 523
imp 524 89
all 525
imp 526 89
imp 516 527
all 528
imp 529 89
all 530
imp 531 89
imp 512 532
imp 337 533
all 534
all 535
s 400
+ 445 5
* 537 538
+ 17 539
* 1 538
+ 541 17
* 542 395
+ 543 5
= 540 544
all 545
all 546
all 547
all 548
= 184 521
imp 550 89
all 551
imp 552 89
* 1 521
+ 554 17
= 461 555
imp 556 89
all 557
imp 558 89
imp 559 89
imp 553 560
imp 561 89
* 521 1
= 563 5
imp 564 89
all 565
imp 566 89
+ 461 5
= 568 555
imp 569 89
all 570
imp 571 89
imp 572 89
imp 553 573
imp 574 89
imp 567 575
imp 562 576
all 577
all 578
all 579
all 580
all 581
= 328 127
imp 583 89
all 584
imp 585 89
= 59 142
imp 587 89
all 588
imp 589 89
imp 376 590
imp 341 591
all 592
= 5 555
imp 594 89
all 595
imp 596 89
imp 597 89
imp 553 598
imp 599 89
= 184 461
imp 601 89
all 602
imp 603 89
v n6
* 183 605
s 606
= 7 607
imp 608 89
all 609
imp 610 89
v n7
* 1 607
+ 613 5
= 612 614
imp 615 89
all 616
imp 617 89
imp 618 89
imp 611 619
imp 620 89
= 127 614
imp 622 89
all 623
imp 624 89
imp 625 89
imp 611 626
imp 627 89
imp 621 628
imp 604 629
all 630
all 631
imp 632 89
imp 600 633
imp 634 89
imp 635 89
all 636
imp 637 89
imp 376 638
imp 593 639
imp 586 640
all 641
all 642
all 643
all 644
imp 292 460
all 646
all 647
all 648
all 649
s 142
+ 651 1
s 461
= 652 653
imp 654 89
all 655
imp 656 89
* 651 5
+ 658 127
= 659 461
* 651 1
+ 661 17
= 662 461
imp 663 219
imp 660 664
imp 657 665
all 666
all 667
all 668
all 669
all 670
all 671
= 184 395
imp 673 89
all 674
imp 675 89
+ 400 17
= 677 142
imp 678 89
all 679
imp 680 89
imp 681 89
imp 676 682
imp 683 89
= 401 142
imp 685 89
all 686
imp 687 89
imp 688 89
imp 399 689
imp 690 89
imp 691 119
imp 684 692
all 693
all 694
all 695
all 696
imp 292 422
all 698
all 699
all 700
all 701
= 7 521
imp 703 89
all 704
imp 705 89
+ 554 5
= 461 707
imp 708 89
all 709
imp 710 89
imp 711 89
imp 706 712
imp 713 89
imp 714 119
imp 562 715
all 716
all 717
all 718
all 719
all 720
= 143 5
imp 722 89
all 723
imp 724 89
* 183 142
s 726
= 7 727
imp 728 89
all 729
imp 730 89
* 1 727
+ 732 5
= 127 733
imp 734 89
all 735
imp 736 89
imp 737 89
imp 731 738
imp 739 89
imp 621 740
imp 604 741
all 742
all 743
imp 744 89
all 745
imp 746 89
imp 725 747
imp 383 748
imp 341 749
all 750
all 751
all 752
all 753
+ 395 1
s 658
= 755 756
imp 757 89
all 758
imp 759 89
* 1 756
+ 761 127
= 17 762
imp 763 89
all 764
imp 765 89
imp 766 89
imp 760 767
imp 768 89
= 184 605
imp 770 89
all 771
imp 772 89
* 183 612
s 774
= 7 775
imp 776 89
all 777
imp 778 89
v n8
* 1 775
+ 781 5
= 780 782
imp 783 89
all 784
imp 785 89
imp 786 89
imp 779 787
imp 788 89
imp 789 292
imp 773 790
all 791
all 792
imp 793 89
imp 769 794
imp 795 89
imp 796 89
all 797
imp 798 89
imp 799 89
all 800
imp 801 89
all 802
all 803
all 804
all 805
* 183 780
s 807
= 7 808
imp 809 89
all 810
imp 811 89
v n9
* 1 808
+ 814 5
= 813 815
imp 816 89
all 817
imp 818 89
imp 819 89
imp 812 820
imp 821 89
imp 822 621
imp 604 823
all 824
all 825
= 184 127
imp 827 89
all 828
imp 829 89
= 461 733
imp 831 89
all 832
imp 833 89
imp 834 89
imp 731 835
imp 836 89
imp 837 621
imp 830 838
imp 826 839
all 840
all 841
all 842
all 843
all 844
all 845
all 846
imp 773 312
all 848
all 849
imp 769 89
imp 850 851
imp 852 89
imp 853 89
imp 273 854
imp 855 89
imp 856 89
all 857
imp 858 89
imp 859 89
all 860
imp 861 89
s 605
= 184 863
imp 864 89
all 865
imp 866 89
imp 867 312
all 868
all 869
* 651 127
s 871
+ 872 1
s 651
* 874 5
s 875
= 873 876
imp 877 89
all 878
imp 879 89
* 1 876
+ 881 871
= 17 882
imp 883 89
all 884
imp 885 89
imp 886 89
imp 880 887
imp 888 89
imp 889 89
imp 870 890
imp 891 89
imp 892 89
imp 273 893
imp 894 89
imp 895 89
all 896
imp 897 89
imp 898 89
all 899
imp 900 89
imp 862 901
all 902
all 903
imp 862 89
all 905
imp 906 89
all 907
* 5 461
s 909
+ 910 1
= 911 298
imp 912 89
all 913
imp 914 89
+ 303 909
= 142 916
imp 917 89
all 918
imp 919 89
imp 920 89
imp 915 921
imp 922 89
imp 292 923
imp 277 924
all 925
all 926
imp 927 316
imp 928 89
imp 929 89
imp 273 930
imp 931 89
imp 932 89
all 933
imp 934 89
imp 935 89
all 936
imp 937 89
all 938
* 5 612
s 940
+ 941 1
= 942 298
imp 943 89
all 944
imp 945 89
+ 303 940
= 142 947
imp 948 89
all 949
imp 950 89
imp 951 89
imp 946 952
imp 953 89
imp 292 954
imp 773 955
all 956
all 957
imp 958 851
imp 959 89
imp 960 89
imp 273 961
imp 962 89
imp 963 89
all 964
imp 965 89
imp 966 89
all 967
imp 968 89
imp 867 955
all 970
all 971
* 127 461
s 973
+ 974 1
= 975 876
imp 976 89
all 977
imp 978 89
+ 881 973
= 17 980
imp 981 89
all 982
imp 983 89
imp 984 89
imp 979 985
imp 986 89
imp 987 89
imp 972 988
imp 989 89
imp 990 89
imp 273 991
imp 992 89
imp 993 89
all 994
imp 995 89
imp 996 89
all 997
imp 998 89
imp 969 999
all 1000
all 1001
all 1002
imp 969 89
all 1004
imp 1005 89
all 1006
all 1007
= 70 5
imp 1009 89
all 1010
imp 1011 89
= 350 5
imp 1013 89
all 1014
imp 1015 89
imp 1012 1016
imp 354 1017
all 1018
all 1019
all 1020
* 5 605
s 1022
+ 1023 1
= 1024 298
imp 1025 89
all 1026
imp 1027 89
+ 303 1022
= 142 1029
imp 1030 89
all 1031
imp 1032 89
imp 1033 89
imp 1028 1034
imp 1035 89
imp 292 1036
imp 277 1037
all 1038
all 1039
= 755 260
imp 1041 89
all 1042
imp 1043 89
+ 265 127
= 17 1045
imp 1046 89
all 1047
imp 1048 89
imp 1049 89
imp 1044 1050
imp 1051 89
imp 1052 89
imp 1040 1053
imp 1054 89
imp 1055 89
imp 273 1056
imp 1057 89
imp 1058 89
all 1059
imp 1060 89
imp 1061 89
all 1062
imp 1063 89
= 1 51
imp 1064 1065
all 1066
all 1067
= 755 876
imp 1069 89
all 1070
imp 1071 89
+ 881 127
= 17 1073
imp 1074 89
all 1075
imp 1076 89
imp 1077 89
imp 1072 1078
imp 1079 89
imp 1080 89
imp 972 1081
imp 1082 89
imp 1083 89
imp 273 1084
imp 1085 89
imp 1086 89
all 1087
imp 1088 89
imp 1089 89
all 1090
imp 1091 89
= 184 612
imp 1093 89
all 1094
imp 1095 89
* 5 780
s 1097
+ 1098 1
= 1099 298
imp 1100 89
all 1101
imp 1102 89
+ 303 1097
= 142 1104
imp 1105 89
all 1106
imp 1107 89
imp 1108 89
imp 1103 1109
imp 1110 89
imp 292 1111
imp 1096 1112
all 1113
all 1114
* 653 5
s 1116
= 755 1117
imp 1118 89
all 1119
imp 1120 89
* 1 1117
+ 1122 127
= 17 1123
imp 1124 89
all 1125
imp 1126 89
imp 1127 89
imp 1121 1128
imp 1129 89
imp 1130 89
imp 1115 1131
imp 1132 89
imp 1133 89
imp 273 1134
imp 1135 89
imp 1136 89
all 1137
imp 1138 89
imp 1139 89
all 1140
imp 1141 89
* 1 127
= 5 1143
imp 1144 89
imp 1142 1145
imp 1146 89
imp 1147 89
all 1148
imp 1149 89
imp 1092 1150
all 1151
all 1152
all 1153
= 652 1117
imp 1155 89
all 1156
imp 1157 89
+ 1122 142
= 17 1159
imp 1160 89
all 1161
imp 1162 89
imp 1163 89
imp 1158 1164
imp 1165 89
imp 1166 89
imp 1115 1167
imp 1168 89
imp 1169 89
imp 273 1170
imp 1171 89
imp 1172 89
all 1173
imp 1174 89
imp 1175 89
all 1176
imp 1177 89
imp 1142 119
imp 1178 1179
all 1180
all 1181
all 1182
all 1183
* 5 813
s 1185
+ 1186 1
= 1187 298
imp 1188 89
all 1189
imp 1190 89
+ 303 1185
= 142 1192
imp 1193 89
all 1194
imp 1195 89
imp 1196 89
imp 1191 1197
imp 1198 89
imp 292 1199
imp 773 1200
all 1201
all 1202
imp 1203 851
imp 1204 89
imp 1205 89
imp 273 1206
imp 1207 89
imp 1208 89
all 1209
imp 1210 89
imp 1211 89
all 1212
imp 1213 89
+ 780 605
= 184 1215
imp 1216 89
all 1217
imp 1218 89
imp 1219 1200
all 1220
all 1221
* 461 127
s 1223
+ 1224 1
+ 605 142
s 1226
* 1227 5
s 1228
= 1225 1229
imp 1230 89
all 1231
imp 1232 89
* 1 1229
+ 1234 1223
= 17 1235
imp 1236 89
all 1237
imp 1238 89
imp 1239 89
imp 1233 1240
imp 1241 89
imp 1242 89
imp 1222 1243
imp 1244 89
imp 1245 89
imp 273 1246
imp 1247 89
imp 1248 89
all 1249
imp 1250 89
imp 1251 89
all 1252
imp 1253 89
imp 1214 1254
all 1255
all 1256
imp 969 1257
all 1258
all 1259
all 1260
= 184 780
imp 1262 89
all 1263
imp 1264 89
imp 1265 1200
all 1266
all 1267
* 863 5
s 1269
= 652 1270
imp 1271 89
all 1272
imp 1273 89
* 1 1270
+ 1275 142
= 17 1276
imp 1277 89
all 1278
imp 1279 89
imp 1280 89
imp 1274 1281
imp 1282 89
imp 1283 89
imp 1268 1284
imp 1285 89
imp 1286 89
imp 273 1287
imp 1288 89
imp 1289 89
all 1290
imp 1291 89
imp 1292 89
all 1293
imp 1294 89
imp 1096 1200
all 1296
all 1297
imp 1298 1131
imp 1299 89
imp 1300 89
imp 273 1301
imp 1302 89
imp 1303 89
all 1304
imp 1305 89
imp 1306 89
all 1307
imp 1308 89
imp 1309 1012
imp 1295 1310
imp 147 1311
all 1312
all 1313
all 1314
all 1315
all 1316
= 17 0
imp 1318 89
* 445 1
= 1320 163
imp 1321 89
all 1322
imp 1323 89
imp 1324 1012
imp 1319 1325
all 1326
all 1327
all 1328
= 258 461
imp 1330 89
all 1331
imp 1332 89
v n10
* 5 1334
s 1335
+ 1336 1
= 1337 298
imp 1338 89
all 1339
imp 1340 89
+ 303 1335
= 142 1342
imp 1343 89
all 1344
imp 1345 89
imp 1346 89
imp 1341 1347
imp 1348 89
imp 292 1349
imp 1096 1350
all 1351
all 1352
imp 1353 1131
imp 1354 89
imp 1355 89
imp 273 1356
imp 1357 89
imp 1358 89
all 1359
imp 1360 89
imp 1361 89
all 1362
imp 1363 89
= 64 127
imp 1364 1365
all 1366
* 461 1
= 1368 5
imp 1369 89
all 1370
imp 1371 89
imp 1372 89
= 184 813
imp 1374 89
all 1375
imp 1376 89
imp 1377 1350
all 1378
all 1379
s 612
* 1381 5
s 1382
= 755 1383
imp 1384 89
all 1385
imp 1386 89
* 1 1383
+ 1388 127
= 17 1389
imp 1390 89
all 1391
imp 1392 89
imp 1393 89
imp 1387 1394
imp 1395 89
imp 1396 89
imp 1380 1397
imp 1398 89
imp 1399 89
imp 273 1400
imp 1401 89
imp 1402 89
all 1403
imp 1404 89
imp 1405 89
all 1406
imp 1407 89
imp 1408 590
all 1409
= 143 17
imp 1411 89
all 1412
imp 1413 89
imp 1410 1414
imp 1414 1410
imp 1416 89
imp 1415 1417
imp 1418 89
imp 1373 1419
imp 1367 1420
imp 1319 1421
imp 1333 1422
all 1423
all 1424
all 1425
all 1426
all 1427
+ 461 1
= 1429 51
imp 1430 89
all 1431
imp 1432 89
imp 1433 1318
= 127 0
imp 1435 1318
imp 1265 1350
all 1437
all 1438
= 755 1270
imp 1440 89
all 1441
imp 1442 89
+ 1275 127
= 17 1444
imp 1445 89
all 1446
imp 1447 89
imp 1448 89
imp 1443 1449
imp 1450 89
imp 1451 89
imp 1439 1452
imp 1453 89
imp 1454 89
imp 273 1455
imp 1456 89
imp 1457 89
all 1458
imp 1459 89
imp 1460 89
all 1461
imp 1462 89
* 1 17
= 1464 142
imp 1465 89
imp 1463 1466
imp 1467 89
imp 1468 89
all 1469
imp 1470 89
imp 1435 89
= 1368 17
imp 1473 89
all 1474
imp 1475 89
imp 1476 89
imp 1472 1477
imp 1333 1478
imp 1479 89
imp 1471 1480
imp 1481 89
imp 1482 89
imp 1436 1483
imp 1484 89
imp 1485 89
imp 1434 1486
imp 1487 89
imp 1309 1365
imp 1488 1489
all 1490
all 1491
all 1492
all 1493
all 1494
= 143 51
imp 1496 89
all 1497
imp 1498 89
= 5 0
imp 1499 1500
imp 1318 1500
imp 1365 89
imp 1309 1503
imp 1504 89
imp 1505 89
all 1506
imp 1507 89
= 258 142
imp 1509 89
all 1510
imp 1511 89
* 142 1
= 1513 5
imp 1514 89
all 1515
imp 1516 89
imp 1517 89
imp 1319 1518
imp 1512 1519
imp 1520 89
imp 1508 1521
imp 1522 89
imp 1523 89
imp 1502 1524
imp 1525 89
imp 1526 89
imp 1501 1527
imp 1528 89
all 1489
imp 1529 1530
all 1531
all 1532
all 1533
all 1534
imp 1529 1520
all 1536
all 1537
all 1538
all 1539
imp 1309 590
all 1541
imp 1529 1542
all 1543
all 1544
all 1545
all 1546
= 128 51
imp 1548 89
all 1549
imp 1550 89
imp 1551 1500
= 0 0
imp 1553 1500
= 64 0
imp 1555 89
imp 1142 1556
imp 1557 89
imp 1558 89
all 1559
imp 1560 89
= 258 127
imp 1562 89
all 1563
imp 1564 89
imp 1553 89
imp 1016 89
imp 1566 1567
imp 1565 1568
imp 1569 89
imp 1561 1570
imp 1571 89
imp 1572 89
imp 1554 1573
imp 1574 89
imp 1575 89
imp 1552 1576
imp 1577 89
imp 1578 1500
all 1579
all 1580
all 1581
imp 1529 1501
all 1583
all 1584
all 1585
all 1586
+ 605 1
= 1588 51
imp 1589 89
all 1590
imp 1591 89
imp 1592 1435
= 142 0
imp 1594 1435
v n11
* 5 1596
s 1597
+ 1598 1
= 1599 298
imp 1600 89
all 1601
imp 1602 89
+ 303 1597
= 142 1604
imp 1605 89
all 1606
imp 1607 89
imp 1608 89
imp 1603 1609
imp 1610 89
imp 292 1611
imp 1377 1612
all 1613
all 1614
imp 1615 1397
imp 1616 89
imp 1617 89
imp 273 1618
imp 1619 89
imp 1620 89
all 1621
imp 1622 89
imp 1623 89
all 1624
imp 1625 89
= 1143 461
imp 1627 89
imp 1626 1628
imp 1629 89
imp 1630 89
all 1631
imp 1632 89
= 258 605
imp 1634 89
all 1635
imp 1636 89
imp 1594 89
* 605 1
= 1639 127
imp 1640 89
all 1641
imp 1642 89
imp 1643 89
imp 1638 1644
imp 1637 1645
imp 1646 89
imp 1633 1647
imp 1648 89
imp 1649 89
imp 1595 1650
imp 1651 89
imp 1652 89
imp 1593 1653
imp 1654 89
imp 1592 1500
imp 1594 1500
imp 1096 1612
all 1658
all 1659
imp 1660 1131
imp 1661 89
imp 1662 89
imp 273 1663
imp 1664 89
imp 1665 89
all 1666
imp 1667 89
imp 1668 89
all 1669
imp 1670 89
= 64 461
imp 1672 89
imp 1671 1673
imp 1674 89
imp 1675 89
all 1676
imp 1677 89
= 1639 5
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
imp 1638 1683
imp 1637 1684
imp 1685 89
imp 1678 1686
imp 1687 89
imp 1688 89
imp 1657 1689
imp 1690 89
imp 1691 89
imp 1656 1692
imp 1693 89
= 127 5
imp 1694 1695
imp 1655 1696
all 1697
all 1698
all 1699
all 1700
all 1701
all 1702
imp 1012 89
imp 1529 89
all 1705
imp 1706 89
imp 1707 206
all 1708
imp 1704 1709
all 1710
all 1711
imp 380 89
= 258 17
imp 1714 89
all 1715
imp 1716 89
imp 1065 89
= 1 17
imp 1718 1719
imp 509 1720
all 1721
imp 1722 89
imp 1717 1723
imp 1724 89
imp 1435 1500
= 64 142
imp 1727 89
imp 1142 1728
imp 1729 89
imp 1730 89
all 1731
imp 1732 89
imp 1472 1567
imp 1565 1734
imp 1735 89
imp 1733 1736
imp 1737 89
imp 1738 89
imp 1726 1739
imp 1740 89
imp 1741 89
imp 1552 1742
imp 1743 89
imp 1744 89
all 1745
imp 1746 89
imp 1725 1747
imp 1725 89
imp 1749 206
imp 1750 89
imp 1748 1751
imp 1752 89
imp 1753 206
all 1754
imp 1713 1755
all 1756
all 1757
imp 207 123
imp 1012 1759
all 1760
all 1761
= 48 5
imp 1763 89
all 1764
imp 1765 89
imp 1766 206
all 1767
imp 380 119
imp 1012 1769
all 1770
all 1771
= 59 51
imp 1773 89
all 1774
imp 1775 89
imp 1776 1065
all 1777
= 258 5
imp 1779 89
all 1780
imp 1781 89
= 1 5
imp 1718 1783
imp 380 1784
all 1785
imp 1786 89
imp 1782 1787
imp 1788 89
imp 1776 89
imp 1789 1790
all 1791
imp 315 1053
imp 1793 89
imp 1794 89
imp 273 1795
imp 1796 89
imp 1797 89
all 1798
imp 1799 89
imp 1800 89
all 1801
imp 1802 89
imp 1803 1065
all 1804
imp 870 1081
imp 1806 89
imp 1807 89
imp 273 1808
imp 1809 89
imp 1810 89
all 1811
imp 1812 89
imp 1813 89
all 1814
imp 1815 89
imp 1096 312
all 1817
all 1818
imp 1819 1131
imp 1820 89
imp 1821 89
imp 273 1822
imp 1823 89
imp 1824 89
all 1825
imp 1826 89
imp 1827 89
all 1828
imp 1829 89
* 183 1
= 5 1831
imp 1832 89
imp 1830 1833
imp 1834 89
imp 1835 89
all 1836
imp 1837 89
imp 1816 1838
all 1839
all 1840
imp 231 89
all 1842
imp 1843 89
imp 1844 206
all 1845
imp 380 380
imp 102 1847
all 1848
imp 1849 89
imp 92 1850
imp 1851 89
imp 1852 89
imp 102 1853
imp 1854 89
all 1855
+ 69 1
= 1857 127
imp 1858 89
imp 516 1859
imp 1860 89
imp 1861 89
all 1862
imp 1863 89
imp 1864 89
all 1865
imp 1866 89
imp 341 1867
all 1868
all 1869
= 1 127
imp 1318 1871
+ 350 5
= 1873 142
imp 1874 89
all 1875
imp 1876 89
imp 1877 89
imp 516 1878
imp 1879 89
imp 586 1880
imp 1881 89
imp 1872 1882
imp 1883 89
imp 1861 1884
all 1885
all 1886
all 1887
all 1888
imp 1500 1719
+ 70 5
= 1891 127
imp 1892 89
all 1893
imp 1894 89
imp 1895 89
imp 249 1896
imp 1897 89
imp 337 1898
imp 1899 89
imp 1890 1900
imp 1901 89
imp 1902 89
all 1903
imp 1904 89
all 1905
all 1906
imp 509 380
imp 590 1908
all 1909
imp 1910 89
imp 380 1911
imp 1912 89
imp 1913 89
imp 509 1914
imp 1915 89
imp 590 380
imp 509 1917
all 1918
imp 1919 89
imp 509 1920
imp 1921 89
imp 1922 89
imp 380 1923
imp 1924 89
imp 1916 1925
all 1926
all 1927
all 1928
= 350 18
imp 1930 89
all 1931
imp 1932 89
imp 1933 1016
imp 354 1934
all 1935
all 1936
all 1937
imp 1933 354
imp 1016 1939
all 1940
all 1941
all 1942
+ 17 163
+ 0 350
= 1944 1945
imp 1946 89
all 1947
imp 1948 89
imp 1949 89
all 1950
imp 1951 89
imp 1952 1012
all 1953
all 1954
* 461 5
+ 142 1956
+ 127 1368
= 1957 1958
imp 1959 89
all 1960
imp 1961 89
imp 1962 89
all 1963
imp 1964 89
+ 127 1956
+ 17 1368
= 1966 1967
imp 1968 89
all 1969
imp 1970 89
imp 1971 89
all 1972
imp 1973 89
= 1957 1967
imp 1975 89
all 1976
imp 1977 89
imp 1978 89
all 1979
imp 1980 89
imp 1974 1981
imp 1965 1982
all 1983
all 1984
all 1985
all 1986
* 142 5
+ 127 1988
+ 17 1513
= 1989 1990
imp 1991 89
all 1992
imp 1993 89
imp 1994 89
all 1995
imp 1996 89
+ 17 1988
+ 127 1513
= 1998 1999
imp 2000 89
all 2001
imp 2002 89
imp 2003 89
all 2004
imp 2005 89
imp 1997 2006
all 2007
all 2008
all 2009
= 1513 127
imp 2011 89
all 2012
imp 2013 89
imp 1997 1974
imp 2014 2015
all 2016
all 2017
all 2018
all 2019
imp 1012 1952
all 2021
all 2022
imp 465 380
imp 590 2024
all 2025
imp 2026 89
imp 590 2027
imp 2028 89
imp 2029 89
imp 509 2030
imp 2031 89
imp 509 2024
all 2033
imp 2034 89
imp 590 2035
imp 2036 89
imp 2037 89
imp 380 2038
imp 2039 89
imp 2032 2040
imp 1965 2041
all 2042
all 2043
all 2044
all 2045
= 7 142
imp 2047 89
all 2048
imp 2049 89
+ 445 1
= 2051 142
imp 2052 89
imp 2050 2053
imp 2054 89
imp 2055 89
all 2056
imp 2057 89
imp 586 2058
imp 2059 89
imp 1502 2060
imp 2061 89
imp 1861 2062
all 2063
all 2064
all 2065
all 2066
imp 1500 206
imp 337 1864
imp 2069 89
imp 2068 2070
imp 2071 89
imp 2072 89
all 2073
imp 2074 89
all 2075
all 2076
= 755 461
imp 2078 89
all 2079
imp 2080 89
* 142 127
+ 2082 17
= 2083 461
imp 2084 89
imp 2081 2085
imp 2086 89
= 7 461
imp 2088 89
all 2089
imp 2090 89
+ 1988 1
= 2092 461
imp 2093 89
imp 2091 2094
imp 2095 89
= 17 1
imp 2097 89
imp 1695 2098
imp 2099 89
imp 2096 2100
imp 2087 2101
all 2102
all 2103
all 2104
all 2105
all 2106
all 2107
imp 1884 1861
imp 2062 2109
imp 586 2110
all 2111
all 2112
all 2113
all 2114
imp 1884 1858
imp 2062 2116
all 2117
all 2118
all 2119
all 2120
+ 142 350
= 1944 2122
imp 2123 89
all 2124
imp 2125 89
imp 2126 89
all 2127
imp 2128 89
imp 1902 2129
all 2130
all 2131
all 2132
= 5 17
imp 1435 2134
= 184 142
imp 2136 89
all 2137
imp 2138 89
+ 1513 17
= 2140 127
imp 2141 89
all 2142
imp 2143 89
imp 2144 89
imp 2139 2145
imp 2146 89
imp 456 2147
imp 2148 89
imp 2135 2149
imp 2150 89
imp 465 1917
all 2152
imp 2153 89
imp 509 2154
imp 2155 89
imp 2156 89
imp 590 2157
imp 2158 89
imp 2040 2159
imp 2151 2160
all 2161
all 2162
all 2163
all 2164
imp 1916 89
all 2166
imp 2167 89
imp 472 2168
all 2169
all 2170
all 2171
all 2168
all 2173
imp 1012 1324
all 2175
all 2176
all 2177
= 350 461
imp 2179 89
all 2180
imp 2181 89
= 350 142
imp 2183 89
all 2184
imp 2185 89
= 59 605
imp 2187 89
all 2188
imp 2189 89
imp 465 590
imp 2190 2191
all 2192
imp 2193 89
imp 2186 2194
imp 2195 89
imp 2196 89
imp 2182 2197
imp 2198 89
* 17 461
= 59 2200
imp 2201 89
all 2202
imp 2203 89
* 17 142
= 59 2205
imp 2206 89
all 2207
imp 2208 89
* 17 127
= 59 2210
imp 2211 89
all 2212
imp 2213 89
imp 2209 2214
imp 2204 2215
imp 2199 2216
all 2217
all 2218
all 2219
all 2220
all 2221
imp 119 1012
all 2223
all 2224
imp 380 1065
imp 509 2226
all 2227
= 55 17
imp 2229 89
all 2230
imp 2231 89
imp 380 1776
imp 509 2233
all 2234
imp 2235 89
imp 97 2236
imp 2237 89
imp 2238 89
imp 2232 2239
imp 2240 89
imp 2228 2241
all 2242
all 2243
imp 509 1065
imp 380 2245
all 2246
= 59 445
imp 2248 89
all 2249
imp 2250 89
imp 2251 509
imp 509 2251
imp 2253 89
imp 2252 2254
imp 2255 89
imp 2247 2256
all 2257
all 2258
all 2259
imp 590 1065
imp 380 2261
all 2262
imp 2251 380
imp 380 2251
imp 2265 89
imp 2264 2266
imp 2267 89
imp 2263 2268
all 2269
all 2270
all 2271
imp 1016 132
imp 862 2273
all 2274
all 2275
imp 1789 2276
all 2277
imp 862 1012
imp 337 2279
all 2280
all 2281
imp 1819 1167
imp 2283 89
imp 2284 89
imp 273 2285
imp 2286 89
imp 2287 89
all 2288
imp 2289 89
imp 2290 89
all 2291
imp 2292 89
imp 1830 119
imp 2293 2294
all 2295
all 2296
all 2297
imp 1219 312
all 2299
all 2300
= 755 1229
imp 2302 89
all 2303
imp 2304 89
+ 1234 127
= 17 2306
imp 2307 89
all 2308
imp 2309 89
imp 2310 89
imp 2305 2311
imp 2312 89
imp 2313 89
imp 2301 2314
imp 2315 89
imp 2316 89
imp 273 2317
imp 2318 89
imp 2319 89
all 2320
imp 2321 89
imp 2322 89
all 2323
imp 2324 89
imp 2325 1016
all 2326
all 2327
imp 862 2328
all 2329
all 2330
imp 1265 312
all 2332
all 2333
imp 2334 1284
imp 2335 89
imp 2336 89
imp 273 2337
imp 2338 89
imp 2339 89
all 2340
imp 2341 89
imp 2342 89
all 2343
imp 2344 89
imp 1830 1012
imp 2345 2346
all 2347
all 2348
imp 123 2349
all 2350
all 2351
imp 862 1016
all 2353
imp 123 2354
imp 337 2355
all 2356
all 2357
all 2346
imp 2359 219
imp 219 2359
imp 2361 89
imp 2360 2362
imp 2363 89
imp 1789 2364
all 2365
all 2366
+ 1381 1
= 2368 605
imp 2369 89
all 2370
imp 2371 89
imp 2372 1594
= 1588 612
imp 2374 89
all 2375
imp 2376 89
+ 813 127
= 2378 1334
v n15
= 184 2380
imp 2381 89
all 2382
imp 2383 89
imp 2384 312
all 2385
all 2386
+ 653 1
v n13
s 2389
* 2390 5
s 2391
= 2388 2392
imp 2393 89
all 2394
imp 2395 89
* 1 2392
+ 2397 461
= 17 2398
imp 2399 89
all 2400
imp 2401 89
imp 2402 89
imp 2396 2403
imp 2404 89
imp 2405 89
imp 2387 2406
imp 2407 89
imp 2408 89
imp 273 2409
imp 2410 89
imp 2411 89
all 2412
imp 2413 89
imp 2414 89
all 2415
imp 2416 89
v n14
= 184 2418
imp 2419 89
all 2420
imp 2421 89
imp 2422 312
all 2423
all 2424
v n12
s 2426
* 2427 5
s 2428
= 652 2429
imp 2430 89
all 2431
imp 2432 89
* 1 2429
+ 2434 142
= 17 2435
imp 2436 89
all 2437
imp 2438 89
imp 2439 89
imp 2433 2440
imp 2441 89
imp 2442 89
imp 2425 2443
imp 2444 89
imp 2445 89
imp 273 2446
imp 2447 89
imp 2448 89
all 2449
imp 2450 89
imp 2451 89
all 2452
imp 2453 89
imp 2334 1452
imp 2455 89
imp 2456 89
imp 273 2457
imp 2458 89
imp 2459 89
all 2460
imp 2461 89
imp 2462 89
all 2463
imp 2464 89
* 59 780
= 2466 17
imp 2467 89
imp 2465 2468
imp 2469 89
imp 2470 89
imp 2454 2471
imp 2472 89
imp 2473 89
imp 2417 2474
imp 2475 89
imp 2476 89
imp 2379 2477
imp 2478 89
imp 2479 89
all 2480
imp 2481 89
imp 2482 89
all 2483
imp 2484 89
imp 2485 89
all 2486
imp 2487 89
imp 2488 89
all 2489
imp 2490 89
imp 2377 2491
imp 2492 89
imp 2373 2493
imp 2494 89
+ 461 127
= 2496 605
= 184 1596
imp 2498 89
all 2499
imp 2500 89
imp 2501 312
all 2502
all 2503
s 813
* 2505 5
s 2506
= 2388 2507
imp 2508 89
all 2509
imp 2510 89
* 1 2507
+ 2512 461
= 17 2513
imp 2514 89
all 2515
imp 2516 89
imp 2517 89
imp 2511 2518
imp 2519 89
imp 2520 89
imp 2504 2521
imp 2522 89
imp 2523 89
imp 273 2524
imp 2525 89
imp 2526 89
all 2527
imp 2528 89
imp 2529 89
all 2530
imp 2531 89
= 184 1334
imp 2533 89
all 2534
imp 2535 89
imp 2536 312
all 2537
all 2538
s 780
* 2540 5
s 2541
= 652 2542
imp 2543 89
all 2544
imp 2545 89
* 1 2542
+ 2547 142
= 17 2548
imp 2549 89
all 2550
imp 2551 89
imp 2552 89
imp 2546 2553
imp 2554 89
imp 2555 89
imp 2539 2556
imp 2557 89
imp 2558 89
imp 273 2559
imp 2560 89
imp 2561 89
all 2562
imp 2563 89
imp 2564 89
all 2565
imp 2566 89
* 59 142
= 2568 17
imp 2465 2569
imp 2567 2570
imp 2532 2571
imp 2497 2572
imp 2495 2573
all 2574
all 2575
all 2576
all 2577
all 2578
all 2579
all 2580
imp 1578 89
all 2582
imp 2583 89
imp 2584 206
all 2585
all 2586
imp 1725 2584
imp 2588 1751
imp 2589 89
imp 2590 206
all 2591
all 2592
= 755 17
imp 2594 89
all 2595
imp 2596 89
imp 2597 206
imp 2569 89
imp 2465 2599
imp 2600 89
imp 2601 89
imp 2567 2602
imp 2603 89
imp 2604 89
imp 2532 2605
imp 2606 89
imp 2607 89
imp 2497 2608
imp 2609 89
imp 2610 89
all 2611
imp 2612 89
imp 2613 89
all 2614
imp 2615 89
imp 2616 89
all 2617
imp 2618 89
imp 2619 89
all 2620
imp 2621 89
imp 472 2622
imp 2623 89
imp 2598 2624
imp 2625 89
imp 2626 206
imp 2597 2627
all 2628
all 2629
all 2630
= 652 127
imp 2632 89
all 2633
imp 2634 89
imp 2635 1500
= 128 142
imp 2637 89
all 2638
imp 2639 89
+ 605 127
= 2641 612
= 184 2426
imp 2643 89
all 2644
imp 2645 89
imp 2646 312
all 2647
all 2648
s 1334
* 2650 5
s 2651
= 2388 2652
imp 2653 89
all 2654
imp 2655 89
* 1 2652
+ 2657 461
= 17 2658
imp 2659 89
all 2660
imp 2661 89
imp 2662 89
imp 2656 2663
imp 2664 89
imp 2665 89
imp 2649 2666
imp 2667 89
imp 2668 89
imp 273 2669
imp 2670 89
imp 2671 89
all 2672
imp 2673 89
imp 2674 89
all 2675
imp 2676 89
= 652 2507
imp 2678 89
all 2679
imp 2680 89
+ 2512 142
= 17 2682
imp 2683 89
all 2684
imp 2685 89
imp 2686 89
imp 2681 2687
imp 2688 89
imp 2689 89
imp 2504 2690
imp 2691 89
imp 2692 89
imp 273 2693
imp 2694 89
imp 2695 89
all 2696
imp 2697 89
imp 2698 89
all 2699
imp 2700 89
* 59 461
= 2702 17
imp 2703 89
imp 2465 2704
imp 2705 89
imp 2706 89
imp 2701 2707
imp 2708 89
imp 2709 89
imp 2677 2710
imp 2711 89
imp 2712 89
imp 2642 2713
imp 2714 89
imp 2715 89
all 2716
imp 2717 89
imp 2718 89
all 2719
imp 2720 89
imp 2721 89
all 2722
imp 2723 89
imp 2724 89
all 2725
imp 2726 89
imp 2640 2727
imp 2728 89
imp 2636 2729
imp 2730 89
= 1 461
imp 1718 2732
imp 2190 2733
all 2734
imp 2735 89
imp 1333 2736
imp 2737 89
imp 1671 1503
imp 2739 89
imp 2740 89
all 2741
imp 2742 89
imp 1319 1683
imp 1637 2744
imp 2745 89
imp 2743 2746
imp 2747 89
imp 2748 89
imp 1502 2749
imp 2750 89
imp 2751 89
imp 1656 2752
imp 2753 89
imp 2754 89
all 2755
imp 2756 89
imp 2738 2757
imp 2738 89
imp 2759 206
imp 2760 89
imp 2758 2761
imp 2762 89
imp 2763 206
imp 2731 2764
all 2765
all 2766
imp 830 2767
all 2768
all 2769
all 2770
= 1 142
imp 1718 2772
imp 465 2773
all 2774
imp 2775 89
imp 1512 2776
imp 2777 89
imp 1433 1500
imp 1364 1503
imp 2780 89
imp 2781 89
all 2782
imp 2783 89
imp 1319 1373
imp 1333 2785
imp 2786 89
imp 2784 2787
imp 2788 89
imp 2789 89
imp 1502 2790
imp 2791 89
imp 2792 89
imp 2779 2793
imp 2794 89
imp 2795 89
all 2796
imp 2797 89
imp 2778 2798
imp 2778 89
imp 2800 206
imp 2801 89
imp 2799 2802
imp 2803 89
* 257 127
s 2805
+ 2806 1
= 2807 127
imp 2808 89
all 2809
imp 2810 89
imp 2811 1500
= 128 2805
imp 2813 89
all 2814
imp 2815 89
* 257 605
= 2641 2817
* 257 1596
= 184 2819
imp 2820 89
all 2821
imp 2822 89
imp 2823 312
all 2824
all 2825
* 257 813
s 2827
* 2828 5
s 2829
= 2388 2830
imp 2831 89
all 2832
imp 2833 89
* 1 2830
+ 2835 461
= 17 2836
imp 2837 89
all 2838
imp 2839 89
imp 2840 89
imp 2834 2841
imp 2842 89
imp 2843 89
imp 2826 2844
imp 2845 89
imp 2846 89
imp 273 2847
imp 2848 89
imp 2849 89
all 2850
imp 2851 89
imp 2852 89
all 2853
imp 2854 89
imp 2855 2710
imp 2856 89
imp 2857 89
imp 2818 2858
imp 2859 89
imp 2860 89
all 2861
imp 2862 89
imp 2863 89
all 2864
imp 2865 89
imp 2866 89
all 2867
imp 2868 89
imp 2869 89
all 2870
imp 2871 89
imp 2816 2872
imp 2873 89
imp 2812 2874
imp 2875 89
* 257 142
s 2877
+ 2878 1
= 2879 142
imp 2880 89
all 2881
imp 2882 89
imp 2883 1318
= 143 2877
imp 2885 89
all 2886
imp 2887 89
+ 612 127
* 257 612
= 2889 2890
* 257 2426
= 184 2892
imp 2893 89
all 2894
imp 2895 89
imp 2896 312
all 2897
all 2898
* 257 1334
s 2900
* 2901 5
s 2902
= 2388 2903
imp 2904 89
all 2905
imp 2906 89
* 1 2903
+ 2908 461
= 17 2909
imp 2910 89
all 2911
imp 2912 89
imp 2913 89
imp 2907 2914
imp 2915 89
imp 2916 89
imp 2899 2917
imp 2918 89
imp 2919 89
imp 273 2920
imp 2921 89
imp 2922 89
all 2923
imp 2924 89
imp 2925 89
all 2926
imp 2927 89
= 652 2652
imp 2929 89
all 2930
imp 2931 89
+ 2657 142
= 17 2933
imp 2934 89
all 2935
imp 2936 89
imp 2937 89
imp 2932 2938
imp 2939 89
imp 2940 89
imp 2649 2941
imp 2942 89
imp 2943 89
imp 273 2944
imp 2945 89
imp 2946 89
all 2947
imp 2948 89
imp 2949 89
all 2950
imp 2951 89
* 59 605
= 2953 17
imp 2954 89
imp 2465 2955
imp 2956 89
imp 2957 89
imp 2952 2958
imp 2959 89
imp 2960 89
imp 2928 2961
imp 2962 89
imp 2963 89
imp 2891 2964
imp 2965 89
imp 2966 89
all 2967
imp 2968 89
imp 2969 89
all 2970
imp 2971 89
imp 2972 89
all 2973
imp 2974 89
imp 2975 89
all 2976
imp 2977 89
imp 2888 2978
imp 2979 89
imp 2884 2980
imp 2981 89
imp 1671 1728
imp 2983 89
imp 2984 89
all 2985
imp 2986 89
imp 1472 1683
imp 1637 2988
imp 2989 89
imp 2987 2990
imp 2991 89
imp 2992 89
imp 1726 2993
imp 2994 89
imp 2995 89
imp 1656 2996
imp 2997 89
imp 2998 89
all 2999
imp 3000 89
imp 2738 3001
imp 3002 2761
imp 3003 89
imp 3004 206
imp 2982 3005
* 257 461
s 3007
+ 3008 1
= 3009 461
imp 3010 89
all 3011
imp 3012 89
imp 3013 1500
= 1429 3007
imp 3015 89
all 3016
imp 3017 89
+ 780 127
* 257 780
= 3019 3020
* 257 2389
= 184 3022
imp 3023 89
all 3024
imp 3025 89
imp 3026 312
all 3027
all 3028
s 2819
* 3030 5
s 3031
= 2388 3032
imp 3033 89
all 3034
imp 3035 89
* 1 3032
+ 3037 461
= 17 3038
imp 3039 89
all 3040
imp 3041 89
imp 3042 89
imp 3036 3043
imp 3044 89
imp 3045 89
imp 3029 3046
imp 3047 89
imp 3048 89
imp 273 3049
imp 3050 89
imp 3051 89
all 3052
imp 3053 89
imp 3054 89
all 3055
imp 3056 89
= 184 2389
imp 3058 89
all 3059
imp 3060 89
imp 3061 312
all 3062
all 3063
s 1596
* 3065 5
s 3066
= 652 3067
imp 3068 89
all 3069
imp 3070 89
* 1 3067
+ 3072 142
= 17 3073
imp 3074 89
all 3075
imp 3076 89
imp 3077 89
imp 3071 3078
imp 3079 89
imp 3080 89
imp 3064 3081
imp 3082 89
imp 3083 89
imp 273 3084
imp 3085 89
imp 3086 89
all 3087
imp 3088 89
imp 3089 89
all 3090
imp 3091 89
imp 3092 2707
imp 3093 89
imp 3094 89
imp 3057 3095
imp 3096 89
imp 3097 89
imp 3021 3098
imp 3099 89
imp 3100 89
all 3101
imp 3102 89
imp 3103 89
all 3104
imp 3105 89
imp 3106 89
all 3107
imp 3108 89
imp 3109 89
all 3110
imp 3111 89
imp 3018 3112
imp 3113 89
imp 3014 3114
imp 3115 89
= 59 612
imp 3117 89
all 3118
imp 3119 89
= 1 605
imp 1718 3121
imp 3120 3122
all 3123
imp 3124 89
imp 1637 3125
imp 3126 89
+ 612 1
= 3128 51
imp 3129 89
all 3130
imp 3131 89
imp 3132 1500
* 5 2426
s 3134
+ 3135 1
= 3136 298
imp 3137 89
all 3138
imp 3139 89
+ 303 3134
= 142 3141
imp 3142 89
all 3143
imp 3144 89
imp 3145 89
imp 3140 3146
imp 3147 89
imp 292 3148
imp 1096 3149
all 3150
all 3151
imp 3152 1131
imp 3153 89
imp 3154 89
imp 273 3155
imp 3156 89
imp 3157 89
all 3158
imp 3159 89
imp 3160 89
all 3161
imp 3162 89
imp 3163 1503
imp 3164 89
imp 3165 89
all 3166
imp 3167 89
= 258 612
imp 3169 89
all 3170
imp 3171 89
* 612 1
= 3173 5
imp 3174 89
all 3175
imp 3176 89
imp 3177 89
imp 1319 3178
imp 3172 3179
imp 3180 89
imp 3168 3181
imp 3182 89
imp 3183 89
imp 1502 3184
imp 3185 89
imp 3186 89
imp 3133 3187
imp 3188 89
imp 3189 89
all 3190
imp 3191 89
imp 3127 3192
imp 3127 89
imp 3194 206
imp 3195 89
imp 3193 3196
imp 3197 89
imp 3198 206
imp 3116 3199
all 3200
= 2807 142
imp 3202 89
all 3203
imp 3204 89
= 2879 461
imp 3206 89
all 3207
imp 3208 89
s 2817
+ 3210 1
= 3211 127
imp 3212 89
all 3213
imp 3214 89
imp 3215 1500
= 128 2817
imp 3217 89
all 3218
imp 3219 89
= 2641 2827
* 257 2418
= 184 3222
imp 3223 89
all 3224
imp 3225 89
imp 3226 312
all 3227
all 3228
s 2892
* 3230 5
s 3231
= 2388 3232
imp 3233 89
all 3234
imp 3235 89
* 1 3232
+ 3237 461
= 17 3238
imp 3239 89
all 3240
imp 3241 89
imp 3242 89
imp 3236 3243
imp 3244 89
imp 3245 89
imp 3229 3246
imp 3247 89
imp 3248 89
imp 273 3249
imp 3250 89
imp 3251 89
all 3252
imp 3253 89
imp 3254 89
all 3255
imp 3256 89
imp 3257 2710
imp 3258 89
imp 3259 89
imp 3221 3260
imp 3261 89
imp 3262 89
all 3263
imp 3264 89
imp 3265 89
all 3266
imp 3267 89
imp 3268 89
all 3269
imp 3270 89
imp 3271 89
all 3272
imp 3273 89
imp 3220 3274
imp 3275 89
imp 3216 3276
imp 3277 89
= 59 780
imp 3279 89
all 3280
imp 3281 89
= 1 612
imp 1718 3283
imp 3282 3284
all 3285
imp 3286 89
imp 3172 3287
imp 3288 89
+ 780 1
= 3290 51
imp 3291 89
all 3292
imp 3293 89
imp 3294 1500
* 5 2389
s 3296
+ 3297 1
= 3298 298
imp 3299 89
all 3300
imp 3301 89
+ 303 3296
= 142 3303
imp 3304 89
all 3305
imp 3306 89
imp 3307 89
imp 3302 3308
imp 3309 89
imp 292 3310
imp 1096 3311
all 3312
all 3313
imp 3314 1131
imp 3315 89
imp 3316 89
imp 273 3317
imp 3318 89
imp 3319 89
all 3320
imp 3321 89
imp 3322 89
all 3323
imp 3324 89
imp 3325 1503
imp 3326 89
imp 3327 89
all 3328
imp 3329 89
= 258 780
imp 3331 89
all 3332
imp 3333 89
* 780 1
= 3335 5
imp 3336 89
all 3337
imp 3338 89
imp 3339 89
imp 1319 3340
imp 3334 3341
imp 3342 89
imp 3330 3343
imp 3344 89
imp 3345 89
imp 1502 3346
imp 3347 89
imp 3348 89
imp 3295 3349
imp 3350 89
imp 3351 89
all 3352
imp 3353 89
imp 3289 3354
imp 3289 89
imp 3356 206
imp 3357 89
imp 3355 3358
imp 3359 89
imp 3360 206
imp 3278 3361
all 3362
all 3363
imp 3209 3364
= 59 813
imp 3366 89
all 3367
imp 3368 89
= 1 780
imp 1718 3370
imp 3369 3371
all 3372
imp 3373 89
imp 3334 3374
imp 3375 89
+ 813 1
= 3377 51
imp 3378 89
all 3379
imp 3380 89
imp 3381 1500
* 5 2418
s 3383
+ 3384 1
= 3385 298
imp 3386 89
all 3387
imp 3388 89
+ 303 3383
= 142 3390
imp 3391 89
all 3392
imp 3393 89
imp 3394 89
imp 3389 3395
imp 3396 89
imp 292 3397
imp 1096 3398
all 3399
all 3400
imp 3401 1131
imp 3402 89
imp 3403 89
imp 273 3404
imp 3405 89
imp 3406 89
all 3407
imp 3408 89
imp 3409 89
all 3410
imp 3411 89
imp 3412 1503
imp 3413 89
imp 3414 89
all 3415
imp 3416 89
= 258 813
imp 3418 89
all 3419
imp 3420 89
* 813 1
= 3422 5
imp 3423 89
all 3424
imp 3425 89
imp 3426 89
imp 1319 3427
imp 3421 3428
imp 3429 89
imp 3417 3430
imp 3431 89
imp 3432 89
imp 1502 3433
imp 3434 89
imp 3435 89
imp 3382 3436
imp 3437 89
imp 3438 89
all 3439
imp 3440 89
imp 3376 3441
imp 3376 89
imp 3443 206
imp 3444 89
imp 3442 3445
imp 3446 89
imp 3447 206
imp 2731 3448
all 3449
all 3450
imp 773 3451
all 3452
* 257 17
hyp
spec 2770 127 3455
spec 3453 3454 3456
spec 3365 17 3457
mp 3205 3458 3455
spec 3201 5 3459
spec 3006 1 3460
mp 2876 3461 3455
mp 2804 3462 3455
intro 3463
intro 3464
gen 3465
gen 3466
intro 3467
gen 3468
gen 3469
intro 3470
mp 2760 3455 3455
intro 3472
intro 3473
mp 2762 3455 3474
intro 3475
dne 3476
mp 2759 3477 3455
mp 206 3455 3478
intro 3479
imp 2635 89
= 2388 5
imp 3482 89
all 3483
imp 3484 89
imp 3485 89
= 8 461
imp 3487 89
all 3488
imp 3489 89
imp 3486 3490
spec 255 127 3455
spec 3491 17 3492
mp 3481 3493 3455
= 755 2542
imp 3495 89
all 3496
imp 3497 89
+ 2547 127
= 17 3499
imp 3500 89
all 3501
imp 3502 89
imp 3503 89
imp 3498 3504
imp 3505 89
imp 3506 89
imp 2539 3507
imp 3508 89
imp 3509 89
imp 273 3510
imp 3511 89
imp 3512 89
all 3513
imp 3514 89
imp 3515 89
all 3516
imp 3517 89
imp 3518 89
all 3519
spec 907 142 3455
imp 2465 89
all 3522
spec 907 17 3455
= 59 1334
imp 3525 89
all 3526
imp 3527 89
= 1 813
imp 1718 3529
imp 3528 3530
all 3531
imp 3532 89
imp 3421 3533
imp 3534 89
+ 1334 1
= 3536 51
imp 3537 89
all 3538
imp 3539 89
= 461 0
imp 3540 3541
= 605 0
imp 3543 3541
* 5 2380
s 3545
+ 3546 1
= 3547 298
imp 3548 89
all 3549
imp 3550 89
+ 303 3545
= 142 3552
imp 3553 89
all 3554
imp 3555 89
imp 3556 89
imp 3551 3557
imp 3558 89
imp 292 3559
imp 2501 3560
all 3561
all 3562
= 755 2507
imp 3564 89
all 3565
imp 3566 89
+ 2512 127
= 17 3568
imp 3569 89
all 3570
imp 3571 89
imp 3572 89
imp 3567 3573
imp 3574 89
imp 3575 89
imp 3563 3576
imp 3577 89
imp 3578 89
imp 273 3579
imp 3580 89
imp 3581 89
all 3582
imp 3583 89
imp 3584 89
all 3585
imp 3586 89
= 64 612
imp 3588 89
imp 3587 3589
imp 3590 89
imp 3591 89
all 3592
imp 3593 89
= 258 1334
imp 3595 89
all 3596
imp 3597 89
imp 3543 89
* 1334 1
= 3600 5
imp 3601 89
all 3602
imp 3603 89
imp 3604 89
imp 3599 3605
imp 3598 3606
imp 3607 89
imp 3594 3608
imp 3609 89
imp 3610 89
imp 3544 3611
imp 3612 89
imp 3613 89
imp 3542 3614
imp 3615 89
imp 3616 89
all 3617
imp 3618 89
imp 3535 3619
imp 3535 89
imp 3621 1594
imp 3622 89
imp 3620 3623
imp 3624 89
= 59 1596
imp 3626 89
all 3627
imp 3628 89
= 1 1334
imp 1718 3630
imp 3629 3631
all 3632
imp 3633 89
imp 3598 3634
imp 3635 89
+ 1596 1
= 3637 51
imp 3638 89
all 3639
imp 3640 89
imp 3641 1500
= 612 0
imp 3643 1500
v n16
* 5 3645
s 3646
+ 3647 1
= 3648 298
imp 3649 89
all 3650
imp 3651 89
+ 303 3646
= 142 3653
imp 3654 89
all 3655
imp 3656 89
imp 3657 89
imp 3652 3658
imp 3659 89
imp 292 3660
imp 1096 3661
all 3662
all 3663
imp 3664 1131
imp 3665 89
imp 3666 89
imp 273 3667
imp 3668 89
imp 3669 89
all 3670
imp 3671 89
imp 3672 89
all 3673
imp 3674 89
= 64 780
imp 3676 89
imp 3675 3677
imp 3678 89
imp 3679 89
all 3680
imp 3681 89
= 258 1596
imp 3683 89
all 3684
imp 3685 89
imp 3643 89
* 1596 1
= 3688 5
imp 3689 89
all 3690
imp 3691 89
imp 3692 89
imp 3687 3693
imp 3686 3694
imp 3695 89
imp 3682 3696
imp 3697 89
imp 3698 89
imp 3644 3699
imp 3700 89
imp 3701 89
imp 3642 3702
imp 3703 89
imp 3704 89
all 3705
imp 3706 89
imp 3636 3707
imp 3636 89
imp 3709 206
imp 3710 89
imp 3708 3711
imp 3712 89
imp 3713 206
= 3422 605
imp 3715 89
all 3716
imp 3717 89
imp 3718 89
imp 3120 89
= 780 0
imp 3721 1500
= 64 813
imp 3723 89
imp 1142 3724
imp 3725 89
imp 3726 89
all 3727
imp 3728 89
imp 3721 89
imp 3730 1567
imp 1565 3731
imp 3732 89
imp 3729 3733
imp 3734 89
imp 3735 89
imp 3722 3736
imp 3737 89
imp 3738 89
imp 1552 3739
imp 3740 89
imp 3741 89
all 3742
imp 3743 89
imp 1725 3744
imp 3745 1751
imp 3746 89
imp 3747 206
all 3748
imp 3720 3749
spec 1757 461 3455
spec 3750 780 3751
= 3422 127
imp 3753 89
all 3754
imp 3755 89
+ 2540 1
= 3757 780
imp 3758 89
all 3759
imp 3760 89
spec 196 612 3455
= 3377 780
imp 3763 89
all 3764
imp 3765 89
= 3757 813
imp 3767 89
all 3768
imp 3769 89
+ 2505 1
= 3771 1334
imp 3772 89
all 3773
imp 3774 89
= 3536 5
imp 3776 89
all 3777
imp 3778 89
= 3771 5
imp 3780 89
all 3781
imp 3782 89
imp 3779 3783
imp 3775 3784
+ 2650 1
= 3786 17
imp 3787 89
all 3788
imp 3789 89
= 3786 5
imp 3791 89
all 3792
imp 3793 89
imp 123 3794
imp 3790 3795
all 3796
spec 140 1381 3455
spec 3797 780 3798
spec 3785 612 3799
mp 3770 3800 3455
= 755 3067
imp 3802 89
all 3803
imp 3804 89
+ 3072 127
= 17 3806
imp 3807 89
all 3808
imp 3809 89
imp 3810 89
imp 3805 3811
imp 3812 89
imp 3813 89
imp 3064 3814
imp 3815 89
imp 3816 89
imp 273 3817
imp 3818 89
imp 3819 89
all 3820
imp 3821 89
imp 3822 89
all 3823
imp 3824 89
imp 3825 3604
all 3826
imp 3827 3766
imp 3766 3827
imp 3829 89
imp 3828 3830
= 755 2429
imp 3832 89
all 3833
imp 3834 89
+ 2434 127
= 17 3836
imp 3837 89
all 3838
imp 3839 89
imp 3840 89
imp 3835 3841
imp 3842 89
imp 3843 89
imp 2425 3844
imp 3845 89
imp 3846 89
imp 273 3847
imp 3848 89
imp 3849 89
all 3850
imp 3851 89
imp 3852 89
all 3853
imp 3854 89
imp 3855 1012
all 3856
= 8 813
imp 3858 89
all 3859
imp 3860 89
imp 3857 3861
imp 3861 3857
imp 3863 89
imp 3862 3864
imp 3865 89
imp 1789 3866
spec 2366 612 3455
spec 3867 780 3868
mp 3535 3869 3455
mp 3828 3455 3455
intro 3871
intro 3872
mp 3831 3870 3873
intro 3874
dne 3875
+ 863 1
= 3877 3067
imp 3878 89
all 3879
imp 3880 89
+ 3072 605
= 17 3882
imp 3883 89
all 3884
imp 3885 89
imp 3886 89
imp 3881 3887
imp 3888 89
imp 3889 89
imp 3064 3890
imp 3891 89
imp 3892 89
imp 273 3893
imp 3894 89
imp 3895 89
all 3896
imp 3897 89
imp 3898 89
all 3899
imp 3900 89
= 2368 2429
imp 3902 89
all 3903
imp 3904 89
+ 2434 612
= 17 3906
imp 3907 89
all 3908
imp 3909 89
imp 3910 89
imp 3905 3911
imp 3912 89
imp 3913 89
imp 2425 3914
imp 3915 89
imp 3916 89
imp 273 3917
imp 3918 89
imp 3919 89
all 3920
imp 3921 89
imp 3922 89
all 3923
imp 3924 89
= 142 1
imp 3855 3926
imp 3925 3927
= 652 2392
imp 3929 89
all 3930
imp 3931 89
+ 2397 142
= 17 3933
imp 3934 89
all 3935
imp 3936 89
imp 3937 89
imp 3932 3938
imp 3939 89
imp 3940 89
imp 2387 3941
imp 3942 89
imp 3943 89
imp 273 3944
imp 3945 89
imp 3946 89
all 3947
imp 3948 89
imp 3949 89
all 3950
imp 3951 89
= 755 2392
imp 3953 89
all 3954
imp 3955 89
+ 2397 127
= 17 3957
imp 3958 89
all 3959
imp 3960 89
imp 3961 89
imp 3956 3962
imp 3963 89
imp 3964 89
imp 2387 3965
imp 3966 89
imp 3967 89
imp 273 3968
imp 3969 89
imp 3970 89
all 3971
imp 3972 89
imp 3973 89
all 3974
imp 3975 89
imp 3976 119
imp 3952 3977
all 3978
spec 2297 780 3455
spec 3979 127 3980
spec 3928 1 3981
mp 3901 3982 3455
mp 3825 3983 3455
subst 3692 127 1 3984 3455
intro 3985
gen 3986
mp 3827 3876 3987
mp 3766 3801 3988
mp 3761 3762 3989
intro 3990
= 3600 612
imp 3992 89
all 3993
imp 3994 89
imp 3177 3604
imp 3995 3996
= 3688 17
imp 3998 89
all 3999
imp 4000 89
imp 1012 3692
imp 4001 4002
all 4003
spec 1020 780 3455
spec 4004 461 4005
spec 3997 17 4006
mp 3718 4007 3455
* 461 59
= 4009 17
spec 1641 59 3455
* 605 69
= 4012 1
= 3757 612
imp 4014 89
all 4015
imp 4016 89
imp 4017 3541
= 3128 780
imp 4019 89
all 4020
imp 4021 89
+ 1334 127
= 4023 1596
= 184 3645
imp 4025 89
all 4026
imp 4027 89
imp 4028 312
all 4029
all 4030
s 2418
* 4032 5
s 4033
= 2388 4034
imp 4035 89
all 4036
imp 4037 89
* 1 4034
+ 4039 461
= 17 4040
imp 4041 89
all 4042
imp 4043 89
imp 4044 89
imp 4038 4045
imp 4046 89
imp 4047 89
imp 4031 4048
imp 4049 89
imp 4050 89
imp 273 4051
imp 4052 89
imp 4053 89
all 4054
imp 4055 89
imp 4056 89
all 4057
imp 4058 89
* 59 813
= 4060 17
imp 4061 89
imp 2465 4062
imp 4063 89
imp 4064 89
imp 3952 4065
imp 4066 89
imp 4067 89
imp 4059 4068
imp 4069 89
imp 4070 89
imp 4024 4071
imp 4072 89
imp 4073 89
all 4074
imp 4075 89
imp 4076 89
all 4077
imp 4078 89
imp 4079 89
all 4080
imp 4081 89
imp 4082 89
all 4083
imp 4084 89
imp 4022 4085
imp 4086 89
imp 4018 4087
imp 4088 89
= 3771 780
imp 4090 89
all 4091
imp 4092 89
imp 4093 3543
= 3290 813
imp 4095 89
all 4096
imp 4097 89
+ 1596 127
= 4099 2426
v n17
= 184 4101
imp 4102 89
all 4103
imp 4104 89
imp 4105 312
all 4106
all 4107
s 2380
* 4109 5
s 4110
= 2388 4111
imp 4112 89
all 4113
imp 4114 89
* 1 4111
+ 4116 461
= 17 4117
imp 4118 89
all 4119
imp 4120 89
imp 4121 89
imp 4115 4122
imp 4123 89
imp 4124 89
imp 4108 4125
imp 4126 89
imp 4127 89
imp 273 4128
imp 4129 89
imp 4130 89
all 4131
imp 4132 89
imp 4133 89
all 4134
imp 4135 89
= 652 4034
imp 4137 89
all 4138
imp 4139 89
+ 4039 142
= 17 4141
imp 4142 89
all 4143
imp 4144 89
imp 4145 89
imp 4140 4146
imp 4147 89
imp 4148 89
imp 4031 4149
imp 4150 89
imp 4151 89
imp 273 4152
imp 4153 89
imp 4154 89
all 4155
imp 4156 89
imp 4157 89
all 4158
imp 4159 89
* 59 1334
= 4161 17
imp 4162 89
imp 2465 4163
imp 4164 89
imp 4165 89
imp 4160 4166
imp 4167 89
imp 4168 89
imp 4136 4169
imp 4170 89
imp 4171 89
imp 4100 4172
imp 4173 89
imp 4174 89
all 4175
imp 4176 89
imp 4177 89
all 4178
imp 4179 89
imp 4180 89
all 4181
imp 4182 89
imp 4183 89
all 4184
imp 4185 89
imp 4098 4186
imp 4187 89
imp 4094 4188
imp 4189 89
+ 612 142
= 4191 780
imp 1377 312
all 4193
all 4194
imp 4195 1397
imp 4196 89
imp 4197 89
imp 273 4198
imp 4199 89
imp 4200 89
all 4201
imp 4202 89
imp 4203 89
all 4204
imp 4205 89
* 70 605
= 4207 127
imp 4206 4208
imp 2677 4209
imp 3901 4210
imp 4192 4211
imp 4190 4212
= 3786 813
imp 4214 89
all 4215
imp 4216 89
imp 4217 3643
= 3377 1334
imp 4219 89
all 4220
imp 4221 89
+ 2426 127
= 4223 2389
v n18
= 184 4225
imp 4226 89
all 4227
imp 4228 89
imp 4229 312
all 4230
all 4231
s 3645
* 4233 5
s 4234
= 2388 4235
imp 4236 89
all 4237
imp 4238 89
* 1 4235
+ 4240 461
= 17 4241
imp 4242 89
all 4243
imp 4244 89
imp 4245 89
imp 4239 4246
imp 4247 89
imp 4248 89
imp 4232 4249
imp 4250 89
imp 4251 89
imp 273 4252
imp 4253 89
imp 4254 89
all 4255
imp 4256 89
imp 4257 89
all 4258
imp 4259 89
= 652 4111
imp 4261 89
all 4262
imp 4263 89
+ 4116 142
= 17 4265
imp 4266 89
all 4267
imp 4268 89
imp 4269 89
imp 4264 4270
imp 4271 89
imp 4272 89
imp 4108 4273
imp 4274 89
imp 4275 89
imp 273 4276
imp 4277 89
imp 4278 89
all 4279
imp 4280 89
imp 4281 89
all 4282
imp 4283 89
* 59 1596
= 4285 17
imp 4286 89
imp 2465 4287
imp 4288 89
imp 4289 89
imp 4284 4290
imp 4291 89
imp 4292 89
imp 4260 4293
imp 4294 89
imp 4295 89
imp 4224 4296
imp 4297 89
imp 4298 89
all 4299
imp 4300 89
imp 4301 89
all 4302
imp 4303 89
imp 4304 89
all 4305
imp 4306 89
imp 4307 89
all 4308
imp 4309 89
imp 4222 4310
imp 4311 89
imp 4218 4312
imp 4313 89
+ 780 461
= 4315 813
* 59 612
= 4317 142
imp 3518 4318
imp 3092 4319
imp 3925 4320
imp 4316 4321
imp 4314 4322
all 4323
+ 3065 1
= 4325 1334
imp 4326 89
all 4327
imp 4328 89
imp 4329 3721
= 3536 1596
imp 4331 89
all 4332
imp 4333 89
+ 2389 127
= 4335 2418
v n19
= 184 4337
imp 4338 89
all 4339
imp 4340 89
imp 4341 312
all 4342
all 4343
s 4101
* 4345 5
s 4346
= 2388 4347
imp 4348 89
all 4349
imp 4350 89
* 1 4347
+ 4352 461
= 17 4353
imp 4354 89
all 4355
imp 4356 89
imp 4357 89
imp 4351 4358
imp 4359 89
imp 4360 89
imp 4344 4361
imp 4362 89
imp 4363 89
imp 273 4364
imp 4365 89
imp 4366 89
all 4367
imp 4368 89
imp 4369 89
all 4370
imp 4371 89
= 652 4235
imp 4373 89
all 4374
imp 4375 89
+ 4240 142
= 17 4377
imp 4378 89
all 4379
imp 4380 89
imp 4381 89
imp 4376 4382
imp 4383 89
imp 4384 89
imp 4232 4385
imp 4386 89
imp 4387 89
imp 273 4388
imp 4389 89
imp 4390 89
all 4391
imp 4392 89
imp 4393 89
all 4394
imp 4395 89
* 59 2426
= 4397 17
imp 4398 89
imp 2465 4399
imp 4400 89
imp 4401 89
imp 4396 4402
imp 4403 89
imp 4404 89
imp 4372 4405
imp 4406 89
imp 4407 89
imp 4336 4408
imp 4409 89
imp 4410 89
all 4411
imp 4412 89
imp 4413 89
all 4414
imp 4415 89
imp 4416 89
all 4417
imp 4418 89
imp 4419 89
all 4420
imp 4421 89
imp 4334 4422
imp 4423 89
imp 4330 4424
imp 4425 89
+ 813 605
= 4427 1334
imp 2504 3576
imp 4429 89
imp 4430 89
imp 273 4431
imp 4432 89
imp 4433 89
all 4434
imp 4435 89
imp 4436 89
all 4437
imp 4438 89
imp 4439 2467
imp 2454 4440
imp 2417 4441
imp 4428 4442
imp 4426 4443
all 4444
all 4445
+ 2427 1
= 4447 1596
imp 4448 89
all 4449
imp 4450 89
= 813 0
imp 4451 4452
= 3637 2426
imp 4454 89
all 4455
imp 4456 89
+ 2418 127
= 4458 2380
v n20
= 184 4460
imp 4461 89
all 4462
imp 4463 89
imp 4464 312
all 4465
all 4466
s 4225
* 4468 5
s 4469
= 2388 4470
imp 4471 89
all 4472
imp 4473 89
* 1 4470
+ 4475 461
= 17 4476
imp 4477 89
all 4478
imp 4479 89
imp 4480 89
imp 4474 4481
imp 4482 89
imp 4483 89
imp 4467 4484
imp 4485 89
imp 4486 89
imp 273 4487
imp 4488 89
imp 4489 89
all 4490
imp 4491 89
imp 4492 89
all 4493
imp 4494 89
= 652 4347
imp 4496 89
all 4497
imp 4498 89
+ 4352 142
= 17 4500
imp 4501 89
all 4502
imp 4503 89
imp 4504 89
imp 4499 4505
imp 4506 89
imp 4507 89
imp 4344 4508
imp 4509 89
imp 4510 89
imp 273 4511
imp 4512 89
imp 4513 89
all 4514
imp 4515 89
imp 4516 89
all 4517
imp 4518 89
* 59 2389
= 4520 17
imp 4521 89
imp 2465 4522
imp 4523 89
imp 4524 89
imp 4519 4525
imp 4526 89
imp 4527 89
imp 4495 4528
imp 4529 89
imp 4530 89
imp 4459 4531
imp 4532 89
imp 4533 89
all 4534
imp 4535 89
imp 4536 89
all 4537
imp 4538 89
imp 4539 89
all 4540
imp 4541 89
imp 4542 89
all 4543
imp 4544 89
imp 4457 4545
imp 4546 89
imp 4453 4547
imp 4548 89
imp 2465 4061
imp 3952 4550
imp 4059 4551
imp 4024 4552
imp 4549 4553
all 4554
all 4555
all 4556
+ 2390 1
= 4558 2426
imp 4559 89
all 4560
imp 4561 89
imp 4562 1594
+ 2426 1
= 4564 2389
imp 4565 89
all 4566
imp 4567 89
+ 2380 127
= 4569 3645
v n21
= 184 4571
imp 4572 89
all 4573
imp 4574 89
imp 4575 312
all 4576
all 4577
s 4337
* 4579 5
s 4580
= 2388 4581
imp 4582 89
all 4583
imp 4584 89
* 1 4581
+ 4586 461
= 17 4587
imp 4588 89
all 4589
imp 4590 89
imp 4591 89
imp 4585 4592
imp 4593 89
imp 4594 89
imp 4578 4595
imp 4596 89
imp 4597 89
imp 273 4598
imp 4599 89
imp 4600 89
all 4601
imp 4602 89
imp 4603 89
all 4604
imp 4605 89
= 652 4470
imp 4607 89
all 4608
imp 4609 89
+ 4475 142
= 17 4611
imp 4612 89
all 4613
imp 4614 89
imp 4615 89
imp 4610 4616
imp 4617 89
imp 4618 89
imp 4467 4619
imp 4620 89
imp 4621 89
imp 273 4622
imp 4623 89
imp 4624 89
all 4625
imp 4626 89
imp 4627 89
all 4628
imp 4629 89
imp 4630 2471
imp 4631 89
imp 4632 89
imp 4606 4633
imp 4634 89
imp 4635 89
imp 4570 4636
imp 4637 89
imp 4638 89
all 4639
imp 4640 89
imp 4641 89
all 4642
imp 4643 89
imp 4644 89
all 4645
imp 4646 89
imp 4647 89
all 4648
imp 4649 89
imp 4568 4650
imp 4651 89
imp 4563 4652
imp 4653 89
imp 4160 2570
imp 4136 4655
imp 4100 4656
imp 4654 4657
all 4658
all 4659
all 4660
all 4661
+ 4032 1
= 4663 605
imp 4664 89
all 4665
imp 4666 89
imp 4667 1594
= 1588 2418
imp 4669 89
all 4670
imp 4671 89
= 2378 4101
v n22
= 184 4674
imp 4675 89
all 4676
imp 4677 89
imp 4678 312
all 4679
all 4680
s 4460
* 4682 5
s 4683
= 2388 4684
imp 4685 89
all 4686
imp 4687 89
* 1 4684
+ 4689 461
= 17 4690
imp 4691 89
all 4692
imp 4693 89
imp 4694 89
imp 4688 4695
imp 4696 89
imp 4697 89
imp 4681 4698
imp 4699 89
imp 4700 89
imp 273 4701
imp 4702 89
imp 4703 89
all 4704
imp 4705 89
imp 4706 89
all 4707
imp 4708 89
imp 4709 2474
imp 4710 89
imp 4711 89
imp 4673 4712
imp 4713 89
imp 4714 89
all 4715
imp 4716 89
imp 4717 89
all 4718
imp 4719 89
imp 4720 89
all 4721
imp 4722 89
imp 4723 89
all 4724
imp 4725 89
imp 4672 4726
imp 4727 89
imp 4668 4728
imp 4729 89
= 2496 2389
imp 4260 2571
imp 4731 4732
imp 4730 4733
all 4734
all 4735
all 4736
all 4737
all 4738
spec 2580 612 3455
spec 4739 605 4740
spec 4662 461 4741
spec 4557 127 4742
spec 4446 17 4743
spec 4324 5 4744
spec 4213 1 4745
mp 4089 4746 3455
mp 2642 4747 3455
mp 2677 4748 3455
mp 2701 4749 3455
mp 2465 4750 3455
* 1 909
* 69 605
= 1 4753
= 4753 1
* 64 461
* 5 17
* 4757 1
* 5 70
= 4758 4759
spec 86 1 3455
spec 85 5 4761
spec 4760 461 4762
* 1 605
= 4753 4764
= 70 1464
spec 66 5 3455
spec 4766 1 4767
refl 2702
law 4769
subst 4765 59 64 4768 4770
subst 4755 4756 4752 4763 4771
subst 4754 2702 4752 4772 4770
* 461 64
* 605 4757
= 4775 1
* 1 1956
* 605 17
* 5 4778
= 4779 59
= 1639 4764
spec 66 461 3455
spec 4781 5 4782
refl 4777
law 4784
subst 4780 1956 909 4783 4785
* 1 461
* 4787 5
* 1022 1
* 5 1639
= 4789 4790
spec 85 461 4761
spec 4791 5 4792
* 1368 5
* 605 5
* 4795 17
= 4796 1464
spec 4781 1 4782
refl 4794
law 4799
subst 4797 1368 4787 4798 4800
= 1 4796
* 4795 1
* 605 59
= 4803 4804
* 612 5
* 4806 1
* 612 59
= 4807 4808
all 4809
spec 86 461 3455
spec 4810 1 4811
spec 4805 5 4812
subst 4802 4794 4774 4813 4800
subst 4776 4794 4788 4801 4814
subst 4776 4788 4777 4793 4815
subst 4776 4777 4752 4786 4816
= 4012 1639
refl 4009
law 4819
subst 4818 59 64 4768 4820
subst 4013 4774 4752 4817 4821
subst 4013 4752 2702 4773 4822
subst 4013 2702 17 4751 4823
mp 4010 4011 4824
intro 4825
mp 1643 4008 4826
mp 3756 3991 4827
intro 4828
mp 3719 3752 4829
spec 3714 142 4830
mp 3625 4831 3455
mp 1594 3455 4832
intro 4833
gen 4834
mp 3523 3524 4835
intro 4836
dne 4837
mp 1435 3455 4838
intro 4839
gen 4840
mp 3520 3521 4841
intro 4842
dne 4843
mp 1318 3455 4844
intro 4845
gen 4846
mp 3520 3521 4847
intro 4848
dne 4849
mp 1500 3455 4850
intro 4851
gen 4852
mp 2639 3494 4853
intro 4854
dne 4855
mp 206 3455 4856
intro 4857
imp 1671 1556
imp 4859 89
imp 4860 89
all 4861
imp 4862 89
imp 1566 1683
imp 1637 4864
imp 4865 89
imp 4863 4866
imp 4867 89
imp 4868 89
imp 1554 4869
imp 4870 89
imp 4871 89
imp 1656 4872
imp 4873 89
imp 4874 89
all 4875
imp 4876 89
imp 2738 4877
imp 4878 2761
imp 4879 89
imp 3163 1556
imp 4881 89
imp 4882 89
all 4883
imp 4884 89
imp 1566 3178
imp 3172 4886
imp 4887 89
imp 4885 4888
imp 4889 89
imp 4890 89
imp 1554 4891
imp 4892 89
imp 4893 89
imp 3133 4894
imp 4895 89
imp 4896 89
all 4897
imp 4898 89
imp 3127 4899
imp 4900 3196
imp 4901 89
imp 4902 206
spec 2592 142 3455
spec 4903 1 4904
imp 3132 1318
imp 1500 1318
imp 1265 3149
all 4908
all 4909
imp 4910 1452
imp 4911 89
imp 4912 89
imp 273 4913
imp 4914 89
imp 4915 89
all 4916
imp 4917 89
imp 4918 89
all 4919
imp 4920 89
= 64 17
imp 4922 89
imp 4921 4923
imp 4924 89
imp 4925 89
all 4926
imp 4927 89
imp 1500 89
imp 4929 3178
imp 3172 4930
imp 4931 89
imp 4928 4932
imp 4933 89
imp 4934 89
imp 4907 4935
imp 4936 89
imp 4937 89
imp 4906 4938
imp 4939 89
imp 4940 89
all 4941
imp 4942 89
imp 3127 4943
imp 3194 1500
imp 4945 89
imp 4944 4946
imp 4947 89
= 2388 142
imp 4949 89
all 4950
imp 4951 89
imp 4952 206
= 143 461
imp 4954 89
all 4955
imp 4956 89
= 2889 780
= 2388 3067
imp 4959 89
all 4960
imp 4961 89
+ 3072 461
= 17 4963
imp 4964 89
all 4965
imp 4966 89
imp 4967 89
imp 4962 4968
imp 4969 89
imp 4970 89
imp 3064 4971
imp 4972 89
imp 4973 89
imp 273 4974
imp 4975 89
imp 4976 89
all 4977
imp 4978 89
imp 4979 89
all 4980
imp 4981 89
imp 2952 2602
imp 4983 89
imp 4984 89
imp 4982 4985
imp 4986 89
imp 4987 89
imp 4958 4988
imp 4989 89
imp 4990 89
all 4991
imp 4992 89
imp 4993 89
all 4994
imp 4995 89
imp 4996 89
all 4997
imp 4998 89
imp 4999 89
all 5000
imp 5001 89
imp 4957 5002
imp 5003 89
imp 4953 5004
imp 5005 89
imp 5006 206
imp 4952 5007
= 3877 17
imp 5009 89
all 5010
imp 5011 89
imp 5012 206
= 25 605
imp 5014 89
all 5015
imp 5016 89
= 2496 813
= 2388 2429
imp 5019 89
all 5020
imp 5021 89
+ 2434 461
= 17 5023
imp 5024 89
all 5025
imp 5026 89
imp 5027 89
imp 5022 5028
imp 5029 89
imp 5030 89
imp 2425 5031
imp 5032 89
imp 5033 89
imp 273 5034
imp 5035 89
imp 5036 89
all 5037
imp 5038 89
imp 5039 89
all 5040
imp 5041 89
imp 5042 2605
imp 5043 89
imp 5044 89
imp 5018 5045
imp 5046 89
imp 5047 89
all 5048
imp 5049 89
imp 5050 89
all 5051
imp 5052 89
imp 5053 89
all 5054
imp 5055 89
imp 5056 89
all 5057
imp 5058 89
imp 5017 5059
imp 5060 89
imp 5013 5061
imp 5062 89
imp 5063 206
imp 5012 5064
all 5065
spec 2630 127 3455
spec 5066 17 5067
spec 5008 5 5068
mp 2635 5069 3455
mp 2731 5070 3455
subst 4948 5 0 5071 3455
mp 4880 4905 5072
mp 206 3455 5073
intro 5074
mp 3481 4858 5075
intro 5076
dne 5077
mp 206 3455 5078
intro 5079
mp 2759 3480 5080
intro 5081
dne 5082
intro 5083
intro 5084
gen 5085
gen 5086
intro 5087
gen 5088
gen 5089
gen 5090
mp 2771 3471 5091
intro 5092
mp 2598 3455 3455
intro 5094
intro 5095
mp 2625 3455 5096
intro 5097
dne 5098
mp 2597 5099 3455
intro 5100
intro 5101
gen 5102
gen 5103
gen 5104
mp 2631 5093 5105
intro 5106
mp 1750 3455 3455
intro 5108
intro 5109
mp 2589 3455 5110
intro 5111
dne 5112
mp 1749 5113 3455
mp 206 3455 5114
intro 5115
imp 1309 1556
imp 5117 89
imp 5118 89
all 5119
imp 5120 89
imp 1566 1518
imp 1512 5122
imp 5123 89
imp 5121 5124
imp 5125 89
imp 5126 89
imp 1554 5127
imp 5128 89
imp 5129 89
imp 1501 5130
imp 5131 89
imp 5132 89
all 5133
imp 5134 89
imp 5135 206
spec 2586 5 3455
spec 5136 1 5137
mp 2588 3455 3455
intro 5139
intro 5140
mp 2589 3455 5141
intro 5142
dne 5143
mp 1725 5144 3455
mp 2584 5138 5145
mp 206 3455 5146
intro 5147
mp 1749 5116 5148
intro 5149
dne 5150
intro 5151
gen 5152
gen 5153
mp 2593 5107 5154
intro 5155
imp 1499 1318
imp 1553 1318
imp 1268 1452
imp 5159 89
imp 5160 89
imp 273 5161
imp 5162 89
imp 5163 89
all 5164
imp 5165 89
imp 5166 89
all 5167
imp 5168 89
imp 5169 1556
imp 5170 89
imp 5171 89
all 5172
imp 5173 89
imp 5174 5124
imp 5175 89
imp 5176 89
imp 5158 5177
imp 5178 89
imp 5179 89
imp 5157 5180
imp 5181 89
imp 5182 1318
imp 1364 1556
imp 5184 89
imp 5185 89
all 5186
imp 5187 89
imp 1566 1373
imp 1333 5189
imp 5190 89
imp 5188 5191
imp 5192 89
imp 5193 89
imp 1554 5194
imp 5195 89
imp 5196 89
imp 2779 5197
imp 5198 89
imp 5199 1500
all 5200
spec 1581 17 3455
spec 5201 5 5202
spec 5183 1 5203
mp 1578 5204 3455
mp 1500 3455 5205
intro 5206
gen 5207
mp 2583 3455 5208
intro 5209
dne 5210
intro 5211
gen 5212
gen 5213
mp 2587 5156 5214
intro 5215
mp 2492 3455 3455
intro 5217
intro 5218
mp 2494 3455 5219
intro 5220
dne 5221
spec 2375 127 3455
mp 2497 5223 3455
intro 5224
mp 2377 5222 5225
* 69 461
= 5227 127
* 445 605
= 5229 142
* 2082 612
= 5231 461
* 461 142
* 5233 780
= 5234 605
* 605 461
* 5236 813
= 5237 1
= 3771 2392
imp 5239 89
all 5240
imp 5241 89
+ 2397 813
= 17 5243
imp 5244 89
all 5245
imp 5246 89
imp 5247 89
imp 5242 5248
imp 5249 89
imp 5250 89
imp 2387 5251
imp 5252 89
imp 5253 89
imp 273 5254
imp 5255 89
imp 5256 89
all 5257
imp 5258 89
imp 5259 89
all 5260
imp 5261 89
= 3786 4034
imp 5263 89
all 5264
imp 5265 89
+ 4039 1334
= 17 5267
imp 5268 89
all 5269
imp 5270 89
imp 5271 89
imp 5266 5272
imp 5273 89
imp 5274 89
imp 4031 5275
imp 5276 89
imp 5277 89
imp 273 5278
imp 5279 89
imp 5280 89
all 5281
imp 5282 89
imp 5283 89
all 5284
imp 5285 89
= 755 4034
imp 5287 89
all 5288
imp 5289 89
+ 4039 127
= 17 5291
imp 5292 89
all 5293
imp 5294 89
imp 5295 89
imp 5290 5296
imp 5297 89
imp 5298 89
imp 4031 5299
imp 5300 89
imp 5301 89
imp 273 5302
imp 5303 89
imp 5304 89
all 5305
imp 5306 89
imp 5307 89
all 5308
imp 5309 89
= 612 1
imp 5310 5311
imp 5286 5312
= 755 4111
imp 5314 89
all 5315
imp 5316 89
+ 4116 127
= 17 5318
imp 5319 89
all 5320
imp 5321 89
imp 5322 89
imp 5317 5323
imp 5324 89
imp 5325 89
imp 4108 5326
imp 5327 89
imp 5328 89
imp 273 5329
imp 5330 89
imp 5331 89
all 5332
imp 5333 89
imp 5334 89
all 5335
imp 5336 89
imp 5337 119
imp 4284 5338
all 5339
spec 2297 1334 3455
spec 5340 605 5341
spec 5313 17 5342
mp 5262 5343 3455
mp 2417 5344 3455
refl 605
law 5346
subst 3283 605 17 5345 5347
* 4787 813
= 5349 127
= 3757 2429
imp 5351 89
all 5352
imp 5353 89
+ 2434 780
= 17 5355
imp 5356 89
all 5357
imp 5358 89
imp 5359 89
imp 5354 5360
imp 5361 89
imp 5362 89
imp 2425 5363
imp 5364 89
imp 5365 89
imp 273 5366
imp 5367 89
imp 5368 89
all 5369
imp 5370 89
imp 5371 89
all 5372
imp 5373 89
= 605 1
imp 3976 5375
imp 5262 5376
imp 5310 119
imp 4160 5378
all 5379
spec 2297 813 3455
spec 5380 461 5381
spec 5377 5 5382
mp 5374 5383 3455
mp 2454 5384 3455
refl 461
law 5386
subst 3121 461 5 5385 5387
* 70 813
= 5389 127
= 755 2652
imp 5391 89
all 5392
imp 5393 89
+ 2657 127
= 17 5395
imp 5396 89
all 5397
imp 5398 89
imp 5399 89
imp 5394 5400
imp 5401 89
imp 5402 89
imp 2649 5403
imp 5404 89
imp 5405 89
imp 273 5406
imp 5407 89
imp 5408 89
all 5409
imp 5410 89
imp 5411 89
all 5412
imp 5413 89
= 2368 2652
imp 5415 89
all 5416
imp 5417 89
+ 2657 612
= 17 5419
imp 5420 89
all 5421
imp 5422 89
imp 5423 89
imp 5418 5424
imp 5425 89
imp 5426 89
imp 2649 5427
imp 5428 89
imp 5429 89
imp 273 5430
imp 5431 89
imp 5432 89
all 5433
imp 5434 89
imp 5435 89
all 5436
imp 5437 89
= 3757 3067
imp 5439 89
all 5440
imp 5441 89
+ 3072 780
= 17 5443
imp 5444 89
all 5445
imp 5446 89
imp 5447 89
imp 5442 5448
imp 5449 89
imp 5450 89
imp 3064 5451
imp 5452 89
imp 5453 89
imp 273 5454
imp 5455 89
imp 5456 89
all 5457
imp 5458 89
imp 5459 89
all 5460
imp 5461 89
= 461 1
imp 3825 5463
imp 5462 5464
imp 3855 119
imp 2454 5466
all 5467
spec 2297 612 3455
spec 5468 142 5469
spec 5465 1 5470
mp 5438 5471 3455
imp 604 312
all 5473
all 5474
* 395 5
s 5476
= 652 5477
imp 5478 89
all 5479
imp 5480 89
* 1 5477
+ 5482 142
= 17 5483
imp 5484 89
all 5485
imp 5486 89
imp 5487 89
imp 5481 5488
imp 5489 89
imp 5490 89
imp 5475 5491
imp 5492 89
imp 5493 89
imp 273 5494
imp 5495 89
imp 5496 89
all 5497
imp 5498 89
imp 5499 89
all 5500
imp 5501 89
+ 813 612
= 2378 5503
+ 1 142
+ 1 780
= 5505 5506
= 142 780
imp 5507 5508
+ 1 461
= 5510 13
= 461 5
imp 5511 5512
all 5513
spec 46 127 3455
spec 5514 612 5515
spec 5509 813 5516
+ 1334 142
= 5518 1
+ 1334 780
= 1 5520
refl 5503
law 5522
subst 5521 5503 1334 3455 5523
subst 5519 1334 5503 5524 3455
mp 5504 5517 5525
subst 5502 127 612 5526 3455
mp 5414 5472 5527
refl 142
law 5529
subst 2732 142 1 5528 5530
subst 5390 1 142 5531 3455
subst 5350 5 461 5388 5532
subst 5238 17 605 5348 5533
intro 5534
mp 2467 3455 3455
intro 5536
intro 5537
mp 2469 3455 5538
intro 5539
dne 5540
mp 2467 5535 5541
intro 5542
mp 2465 3455 3455
intro 5544
intro 5545
mp 2469 3455 5546
intro 5547
dne 5548
mp 2465 5543 5549
intro 5550
mp 2470 3455 3455
intro 5552
intro 5553
mp 2472 3455 5554
intro 5555
dne 5556
mp 2470 5551 5557
intro 5558
mp 2454 3455 3455
intro 5560
intro 5561
mp 2472 3455 5562
intro 5563
dne 5564
mp 2454 5559 5565
intro 5566
mp 2473 3455 3455
intro 5568
intro 5569
mp 2475 3455 5570
intro 5571
dne 5572
mp 2473 5567 5573
intro 5574
mp 2417 3455 3455
intro 5576
intro 5577
mp 2475 3455 5578
intro 5579
dne 5580
mp 2417 5575 5581
intro 5582
mp 2476 3455 3455
intro 5584
intro 5585
mp 2478 3455 5586
intro 5587
dne 5588
mp 2476 5583 5589
intro 5590
mp 2379 3455 3455
intro 5592
intro 5593
mp 2478 3455 5594
intro 5595
dne 5596
mp 2379 5591 5597
intro 5598
mp 2479 5599 3455
mp 5235 3455 5600
intro 5601
gen 5602
mp 2481 3455 5603
intro 5604
dne 5605
mp 5232 3455 5606
intro 5607
gen 5608
mp 2484 3455 5609
intro 5610
dne 5611
mp 5230 3455 5612
intro 5613
gen 5614
mp 2487 3455 5615
intro 5616
dne 5617
mp 5228 3455 5618
intro 5619
gen 5620
mp 2490 5226 5621
intro 5622
dne 5623
intro 5624
intro 5625
intro 5626
intro 5627
intro 5628
gen 5629
gen 5630
gen 5631
gen 5632
gen 5633
gen 5634
gen 5635
mp 2581 5216 5636
intro 5637
imp 1830 89
all 5639
spec 907 5 3455
imp 1016 2640
imp 2465 5642
imp 1517 1414
imp 862 5644
all 5645
spec 2277 5 3455
mp 1725 5647 3455
spec 5646 17 5648
spec 5643 1 5649
mp 1830 5650 3455
imp 2465 1016
spec 5652 1 3455
mp 1830 5653 3455
mp 1012 5651 5654
mp 472 3455 5655
intro 5656
gen 5657
mp 5640 5641 5658
intro 5659
dne 5660
intro 5661
mp 2360 3455 5662
imp 862 1517
all 5664
imp 136 5665
imp 586 5666
spec 2357 5 3455
spec 5667 17 5668
= 328 257
imp 5670 89
all 5671
imp 5672 89
imp 1782 341
imp 5673 5674
imp 123 341
imp 337 5676
all 5677
spec 140 51 3455
spec 5678 257 5679
spec 5675 5 5680
spec 117 51 3455
mp 5673 5681 5682
mp 1717 3455 3455
intro 5684
intro 5685
mp 1724 3455 5686
intro 5687
dne 5688
mp 1717 5683 5689
mp 337 5669 5690
mp 472 5691 3455
spec 5652 1 5692
mp 1830 5693 3455
intro 5694
gen 5695
intro 5696
mp 2361 5663 5697
intro 5698
intro 5699
gen 5700
gen 5701
mp 2367 5638 5702
intro 5703
= 1513 17
imp 5705 89
all 5706
imp 5707 89
imp 1012 1372
imp 1476 5709
= 1639 17
imp 5711 89
all 5712
imp 5713 89
imp 1012 1682
imp 5714 5715
all 5716
spec 1020 127 3455
spec 5717 1 5718
spec 5710 5 5719
= 328 461
imp 5721 89
all 5722
imp 5723 89
imp 4206 1372
imp 5724 5725
spec 2281 127 3455
spec 5726 1 5727
mp 456 5728 3455
mp 2465 5729 3455
mp 1517 5720 5730
= 652 1383
imp 5732 89
all 5733
imp 5734 89
+ 1388 142
= 17 5736
imp 5737 89
all 5738
imp 5739 89
imp 5740 89
imp 5735 5741
imp 5742 89
imp 5743 89
imp 4195 5744
imp 5745 89
imp 5746 89
imp 273 5747
imp 5748 89
imp 5749 89
all 5750
imp 5751 89
imp 5752 89
all 5753
imp 5754 89
imp 2465 1012
imp 5755 5756
imp 4206 1012
imp 2567 5758
all 5759
= 1429 5
imp 5761 89
all 5762
imp 5763 89
imp 2701 2346
all 5765
all 5766
imp 5764 5767
spec 2351 127 3455
spec 5768 17 5769
mp 147 5770 3455
spec 5760 1 5771
spec 5757 5 5772
mp 2465 5773 3455
mp 2293 5774 3455
mp 380 5731 5775
mp 5708 3455 5776
intro 5777
gen 5778
mp 3523 3524 5779
intro 5780
dne 5781
intro 5782
gen 5783
intro 5784
intro 5785
gen 5786
gen 5787
mp 2358 5704 5788
intro 5789
+ 813 461
= 184 5791
imp 5792 89
all 5793
imp 5794 89
imp 5795 312
all 5796
all 5797
s 2889
* 5799 5
s 5800
= 652 5801
imp 5802 89
all 5803
imp 5804 89
* 1 5801
+ 5806 142
= 17 5807
imp 5808 89
all 5809
imp 5810 89
imp 5811 89
imp 5805 5812
imp 5813 89
imp 5814 89
imp 5798 5815
imp 5816 89
imp 5817 89
imp 273 5818
imp 5819 89
imp 5820 89
all 5821
imp 5822 89
imp 5823 89
all 5824
imp 5825 89
+ 1334 605
= 184 5827
imp 5828 89
all 5829
imp 5830 89
imp 5831 312
all 5832
all 5833
+ 780 142
s 5835
* 5836 5
s 5837
= 755 5838
imp 5839 89
all 5840
imp 5841 89
* 1 5838
+ 5843 127
= 17 5844
imp 5845 89
all 5846
imp 5847 89
imp 5848 89
imp 5842 5849
imp 5850 89
imp 5851 89
imp 5834 5852
imp 5853 89
imp 5854 89
imp 273 5855
imp 5856 89
imp 5857 89
all 5858
imp 5859 89
imp 5860 89
all 5861
imp 5862 89
imp 5863 1517
+ 1596 605
= 184 5865
imp 5866 89
all 5867
imp 5868 89
imp 5869 312
all 5870
all 5871
+ 813 142
s 5873
* 5874 5
s 5875
= 755 5876
imp 5877 89
all 5878
imp 5879 89
* 1 5876
+ 5881 127
= 17 5882
imp 5883 89
all 5884
imp 5885 89
imp 5886 89
imp 5880 5887
imp 5888 89
imp 5889 89
imp 5872 5890
imp 5891 89
imp 5892 89
imp 273 5893
imp 5894 89
imp 5895 89
all 5896
imp 5897 89
imp 5898 89
all 5899
imp 5900 89
imp 5901 1372
all 5902
= 2388 1383
imp 5904 89
all 5905
imp 5906 89
+ 1388 461
= 17 5908
imp 5909 89
all 5910
imp 5911 89
imp 5912 89
imp 5907 5913
imp 5914 89
imp 5915 89
imp 4195 5916
imp 5917 89
imp 5918 89
imp 273 5919
imp 5920 89
imp 5921 89
all 5922
imp 5923 89
imp 5924 89
all 5925
imp 5926 89
+ 2426 605
= 184 5928
imp 5929 89
all 5930
imp 5931 89
imp 5932 312
all 5933
all 5934
s 5518
* 5936 5
s 5937
= 755 5938
imp 5939 89
all 5940
imp 5941 89
* 1 5938
+ 5943 127
= 17 5944
imp 5945 89
all 5946
imp 5947 89
imp 5948 89
imp 5942 5949
imp 5950 89
imp 5951 89
imp 5935 5952
imp 5953 89
imp 5954 89
imp 273 5955
imp 5956 89
imp 5957 89
all 5958
imp 5959 89
imp 5960 89
all 5961
imp 5962 89
imp 5963 1016
all 5964
all 5965
imp 3518 5966
spec 2330 142 3455
spec 5967 17 5968
mp 5927 5969 3455
spec 5903 1 5970
spec 5864 5 5971
= 2388 5477
imp 5973 89
all 5974
imp 5975 89
+ 5482 461
= 17 5977
imp 5978 89
all 5979
imp 5980 89
imp 5981 89
imp 5976 5982
imp 5983 89
imp 5984 89
imp 5475 5985
imp 5986 89
imp 5987 89
imp 273 5988
imp 5989 89
imp 5990 89
all 5991
imp 5992 89
imp 5993 89
all 5994
imp 5995 89
= 1 568
refl 143
law 5998
subst 5997 143 127 3455 5999
subst 5996 127 143 6000 3455
mp 5826 5972 6001
mp 354 3455 6002
intro 6003
gen 6004
mp 146 3455 6005
intro 6006
dne 6007
intro 6008
intro 6009
gen 6010
gen 6011
intro 6012
gen 6013
gen 6014
mp 2352 5790 6015
intro 6016
+ 780 863
= 184 6018
imp 6019 89
all 6020
imp 6021 89
imp 6022 312
all 6023
all 6024
+ 605 651
s 6026
* 6027 5
s 6028
= 755 6029
imp 6030 89
all 6031
imp 6032 89
* 1 6029
+ 6034 127
= 17 6035
imp 6036 89
all 6037
imp 6038 89
imp 6039 89
imp 6033 6040
imp 6041 89
imp 6042 89
imp 6025 6043
imp 6044 89
imp 6045 89
imp 273 6046
imp 6047 89
imp 6048 89
all 6049
imp 6050 89
imp 6051 89
all 6052
imp 6053 89
imp 6054 1016
all 6055
imp 2327 6056
all 6057
+ 612 0
= 184 6059
imp 6060 89
all 6061
imp 6062 89
imp 6063 312
all 6064
all 6065
+ 461 0
s 6067
* 6068 5
s 6069
= 755 6070
imp 6071 89
all 6072
imp 6073 89
* 1 6070
+ 6075 127
= 17 6076
imp 6077 89
all 6078
imp 6079 89
imp 6080 89
imp 6074 6081
imp 6082 89
imp 6083 89
imp 6066 6084
imp 6085 89
imp 6086 89
imp 273 6087
imp 6088 89
imp 6089 89
all 6090
imp 6091 89
imp 6092 89
all 6093
imp 6094 89
imp 6095 1012
all 6096
ind 2327
imp 2097 1016
spec 2224 5 3455
spec 6099 1 6100
= 2388 1270
imp 6102 89
all 6103
imp 6104 89
+ 1275 461
= 17 6106
imp 6107 89
all 6108
imp 6109 89
imp 6110 89
imp 6105 6111
imp 6112 89
imp 6113 89
imp 2334 6114
imp 6115 89
imp 6116 89
imp 273 6117
imp 6118 89
imp 6119 89
all 6120
imp 6121 89
imp 6122 89
all 6123
imp 6124 89
imp 2465 2097
imp 6125 6126
imp 4206 119
imp 5755 6128
all 6129
spec 2297 17 3455
spec 6130 5 6131
spec 6127 1 6132
mp 2293 6133 3455
+ 17 0
add0 17
law 6136
subst 5502 6135 17 6137 3455
mp 1830 6134 6138
mp 119 6101 6139
intro 6140
gen 6141
mp 6097 6098 6142
= 184 5503
imp 6144 89
all 6145
imp 6146 89
imp 6147 312
all 6148
all 6149
+ 612 461
s 6151
* 6152 5
s 6153
= 755 6154
imp 6155 89
all 6156
imp 6157 89
* 1 6154
+ 6159 127
= 17 6160
imp 6161 89
all 6162
imp 6163 89
imp 6164 89
imp 6158 6165
imp 6166 89
imp 6167 89
imp 6150 6168
imp 6169 89
imp 6170 89
imp 273 6171
imp 6172 89
imp 6173 89
all 6174
imp 6175 89
imp 6176 89
all 6177
imp 6178 89
s 148
* 6180 1
= 5 6181
imp 6182 89
imp 6179 6183
imp 6184 89
imp 6185 89
all 6186
s 1215
= 184 6188
imp 6189 89
all 6190
imp 6191 89
imp 6192 312
all 6193
all 6194
s 1227
* 6196 5
s 6197
= 755 6198
imp 6199 89
all 6200
imp 6201 89
* 1 6198
+ 6203 127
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
imp 273 6215
imp 6216 89
imp 6217 89
all 6218
imp 6219 89
imp 6220 89
all 6221
imp 6222 89
s 5503
= 184 6224
imp 6225 89
all 6226
imp 6227 89
imp 6228 312
all 6229
all 6230
s 6152
* 6232 5
s 6233
= 755 6234
imp 6235 89
all 6236
imp 6237 89
* 1 6234
+ 6239 127
= 17 6240
imp 6241 89
all 6242
imp 6243 89
imp 6244 89
imp 6238 6245
imp 6246 89
imp 6247 89
imp 6231 6248
imp 6249 89
imp 6250 89
imp 273 6251
imp 6252 89
imp 6253 89
all 6254
imp 6255 89
imp 6256 89
all 6257
imp 6258 89
= 184 5520
imp 6260 89
all 6261
imp 6262 89
imp 6263 312
all 6264
all 6265
* 6188 5
s 6267
= 755 6268
imp 6269 89
all 6270
imp 6271 89
* 1 6268
+ 6273 127
= 17 6274
imp 6275 89
all 6276
imp 6277 89
imp 6278 89
imp 6272 6279
imp 6280 89
imp 6281 89
imp 6266 6282
imp 6283 89
imp 6284 89
imp 273 6285
imp 6286 89
imp 6287 89
all 6288
imp 6289 89
imp 6290 89
all 6291
imp 6292 89
s 2496
* 6294 1
= 5 6295
imp 6296 89
imp 6293 6297
imp 6298 89
imp 6299 89
all 6300
imp 6301 89
imp 6259 6302
spec 1840 150 3455
spec 6303 1 6304
+ 127 6
s 150
+ 142 183
= 6308 1
+ 5 127
+ 51 6310
= 1 6180
= 6180 1
+ 6310 51
+ 17 142
+ 6315 51
= 6316 1
+ 51 127
+ 5 6318
+ 17 328
+ 51 25
= 6320 6321
+ 127 8
+ 5 128
= 6323 6324
all 6325
spec 34 5 3455
spec 6326 51 6327
spec 6322 127 6328
+ 127 51
+ 5 6330
+ 142 51
+ 17 6332
= 6333 25
= 143 5505
spec 15 127 3455
spec 6335 51 6336
refl 6331
law 6338
subst 6334 6330 6318 6337 6339
+ 6315 1
+ 17 143
= 6341 6342
= 174 6323
all 6344
spec 23 5 3455
spec 6345 127 6346
spec 6343 51 6347
subst 6317 6331 6319 6340 6348
subst 6317 6319 6311 6329 6349
s 6310
= 1 6316
+ 6310 0
s 6353
+ 6315 0
s 6355
= 6356 208
add0 6310
law 6358
refl 6354
law 6360
subst 6357 6353 6310 6359 6361
addS 6310 0
law 6363
subst 6317 6354 6351 6362 6364
refl 6314
law 6366
subst 6352 6314 6351 6365 6367
= 6180 208
spec 6335 5 6336
refl 6307
law 6371
subst 6369 150 6310 6370 6372
subst 6313 6351 6314 6368 6373
subst 6313 6314 6311 6350 6374
subst 6312 6307 6311 6375 6372
+ 51 5
+ 127 6377
+ 51 17
+ 142 6379
= 6380 1
+ 51 150
+ 51 148
= 6383 328
refl 6382
law 6385
subst 6384 150 6310 6370 6386
+ 142 328
+ 51 143
= 6388 6389
+ 461 8
+ 5 1429
= 6391 6392
all 6393
spec 34 127 3455
spec 6394 51 6395
spec 6390 5 6396
subst 6381 6382 6311 6387 6397
= 6308 143
= 183 1
+ 5 51
= 25 42
spec 15 5 3455
spec 6402 51 6403
+ 17 51
= 1 6405
= 6405 1
+ 5 0
s 6408
s 6135
= 6410 208
add0 5
law 6412
refl 6409
law 6414
subst 6411 6408 5 6413 6415
addS 5 0
law 6417
subst 6407 6409 6 6416 6418
refl 6401
law 6420
subst 6406 6401 6 6419 6421
subst 6400 6401 6377 6404 6422
refl 6306
law 6424
subst 6399 6 6377 6423 6425
subst 6309 6378 6311 6398 6426
subst 6309 6311 6307 6376 6427
subst 5502 6306 6307 6428 3455
mp 6223 6305 6429
refl 5
law 6431
subst 1719 5 6181 3455 6432
* 1 6180
* 5 6294
= 6435 1
* 1 142
+ 1464 6437
+ 1 6438
* 6294 5
= 1 6440
= 6440 1
+ 51 6315
* 6443 1
+ 127 461
+ 51 6445
* 6446 5
= 6447 1
* 6315 1
+ 55 6449
* 6445 5
+ 259 6451
= 6452 1
+ 1 6449
+ 5 6451
= 6455 8
= 6451 1
+ 70 1513
+ 163 1956
= 6459 1
+ 1464 1513
* 5 127
+ 6462 1956
+ 6462 1
= 6463 6464
= 1368 4787
spec 66 142 3455
spec 6466 1 6467
refl 6461
law 6469
subst 6465 1513 6437 6468 6470
+ 1 1956
= 6459 6472
= 350 1143
spec 66 17 3455
spec 6474 1 6475
refl 6458
law 6477
subst 6473 70 1464 6476 6478
subst 6460 6461 6438 6471 6479
* 6445 1
+ 350 1368
= 6481 6482
+ 142 5
* 6484 1
+ 1513 59
= 6485 6486
all 6487
spec 80 17 3455
spec 6488 142 6489
spec 6483 1 6490
subst 6457 6458 6438 6480 6491
refl 6454
law 6493
subst 6456 6449 6438 6492 6494
+ 1 6451
= 6452 6496
spec 56 1 3455
refl 6450
law 6499
subst 6497 55 1 6498 6500
subst 6453 6454 6439 6495 6501
* 6446 1
+ 55 6481
= 6503 6504
* 6377 1
+ 55 59
= 6506 6507
all 6508
spec 80 51 3455
spec 6509 6315 6510
spec 6505 1 6511
subst 6448 6450 6439 6502 6512
= 6440 64
= 6294 1
+ 6445 51
= 6516 1
+ 51 142
+ 17 6518
+ 127 328
+ 51 128
= 6520 6521
+ 142 8
+ 5 143
= 6523 6524
all 6525
spec 34 17 3455
spec 6526 51 6527
spec 6522 142 6528
+ 461 51
+ 127 6530
= 6531 128
= 1429 5510
spec 15 142 3455
spec 6533 51 6534
refl 6333
law 6536
subst 6532 6332 6518 6535 6537
+ 6445 1
+ 127 1429
= 6539 6540
+ 6484 1
= 6542 6523
all 6543
spec 23 17 3455
spec 6544 142 6545
spec 6541 51 6546
subst 6517 6333 6519 6538 6547
subst 6517 6519 6443 6529 6548
s 6315
= 1 6516
+ 6445 0
s 6552
= 6553 208
add0 6315
law 6555
refl 6356
law 6557
subst 6554 6355 6315 6556 6558
addS 6315 0
law 6560
subst 6517 6356 6550 6559 6561
refl 6316
law 6563
subst 6551 6316 6550 6562 6564
= 6294 208
spec 6533 17 6534
refl 6180
law 6568
subst 6566 148 6315 6567 6569
subst 6515 6550 6316 6565 6570
subst 6515 6316 6443 6549 6571
refl 6181
law 6573
subst 6514 6180 6443 6572 6574
subst 6442 6444 6439 6513 6575
subst 6441 6181 6439 6576 6574
* 1 6443
* 5 6446
= 6579 1
* 1 6315
+ 52 6581
* 5 51
* 5 6445
+ 6583 6584
= 6585 1
+ 1 6581
+ 5 6584
= 6588 8
* 5 128
+ 6462 59
= 6590 6591
spec 74 1 3455
spec 73 17 6593
spec 6592 142 6594
refl 6587
law 6596
subst 6589 6581 6438 6595 6597
+ 1 6584
= 6585 6599
spec 53 1 3455
refl 6582
law 6602
subst 6600 52 1 6601 6603
subst 6586 6587 6439 6598 6604
* 5 328
+ 6583 59
= 6606 6607
spec 73 51 6593
spec 6608 6315 6609
subst 6580 6582 6439 6605 6610
= 6435 59
refl 6434
law 6613
subst 6612 6180 6443 6572 6614
subst 6436 6578 6439 6611 6615
subst 6436 6439 6181 6577 6616
= 1368 69
imp 6618 89
all 6619
imp 6620 89
imp 1476 6621
= 1639 69
imp 6623 89
all 6624
imp 6625 89
imp 5714 6626
all 6627
spec 361 127 3455
spec 6628 1 6629
spec 6622 6180 6630
imp 6293 1372
spec 6632 1 3455
mp 6179 6633 3455
mp 1517 6631 6634
subst 1372 6434 6181 6617 6635
subst 1372 6181 5 6433 6636
intro 6637
mp 6182 3455 3455
intro 6639
intro 6640
mp 6184 3455 6641
intro 6642
dne 6643
mp 6182 6638 6644
intro 6645
mp 6179 3455 3455
intro 6647
intro 6648
mp 6184 3455 6649
intro 6650
dne 6651
mp 6179 6646 6652
intro 6653
mp 6185 6654 3455
mp 5708 3455 6655
intro 6656
gen 6657
mp 6187 6430 6658
intro 6659
dne 6660
intro 6661
gen 6662
intro 6663
gen 6664
mp 6058 6143 6665
intro 6666
gen 6667
gen 6668
mp 2331 6017 6669
intro 6670
= 184 1381
imp 6672 89
all 6673
imp 6674 89
imp 6675 312
all 6676
all 6677
s 653
* 6679 5
s 6680
= 652 6681
imp 6682 89
all 6683
imp 6684 89
* 1 6681
+ 6686 142
= 17 6687
imp 6688 89
all 6689
imp 6690 89
imp 6691 89
imp 6685 6692
imp 6693 89
imp 6694 89
imp 6678 6695
imp 6696 89
imp 6697 89
imp 273 6698
imp 6699 89
imp 6700 89
all 6701
imp 6702 89
imp 6703 89
all 6704
imp 6705 89
= 755 6681
imp 6707 89
all 6708
imp 6709 89
+ 6686 127
= 17 6711
imp 6712 89
all 6713
imp 6714 89
imp 6715 89
imp 6710 6716
imp 6717 89
imp 6718 89
imp 6678 6719
imp 6720 89
imp 6721 89
imp 273 6722
imp 6723 89
imp 6724 89
all 6725
imp 6726 89
imp 6727 89
all 6728
imp 6729 89
imp 6730 119
imp 6706 6731
all 6732
all 6733
imp 2297 6734
all 6735
= 652 260
imp 6737 89
all 6738
imp 6739 89
+ 265 142
= 17 6741
imp 6742 89
all 6743
imp 6744 89
imp 6745 89
imp 6740 6746
imp 6747 89
imp 6748 89
imp 315 6749
imp 6750 89
imp 6751 89
imp 273 6752
imp 6753 89
imp 6754 89
all 6755
imp 6756 89
imp 6757 89
all 6758
imp 6759 89
imp 1803 119
imp 6760 6761
all 6762
all 6763
ind 2297
spec 1804 1 3455
mp 1803 6766 3455
refl 1
law 6768
subst 1783 1 51 6767 6769
spec 1804 5 3455
mp 6760 6771 3455
subst 2097 51 1 6770 6772
intro 6773
intro 6774
gen 6775
gen 6776
mp 6764 6765 6777
= 17 400
imp 6779 89
imp 2465 6780
imp 6781 89
imp 6782 89
all 6783
= 184 2540
imp 6785 89
all 6786
imp 6787 89
imp 6788 312
all 6789
all 6790
s 863
* 6792 5
s 6793
= 755 6794
imp 6795 89
all 6796
imp 6797 89
* 1 6794
+ 6799 127
= 17 6800
imp 6801 89
all 6802
imp 6803 89
imp 6804 89
imp 6798 6805
imp 6806 89
imp 6807 89
imp 6791 6808
imp 6809 89
imp 6810 89
imp 273 6811
imp 6812 89
imp 6813 89
all 6814
imp 6815 89
imp 6816 89
all 6817
imp 6818 89
= 5 661
imp 6820 89
imp 4206 6821
imp 6822 89
imp 6823 89
all 6824
imp 6825 89
imp 6819 6826
spec 1840 17 3455
spec 6827 5 6828
mp 6706 6829 3455
= 17 661
imp 6831 89
imp 4206 6832
imp 6833 89
imp 6834 89
all 6835
= 652 6794
imp 6837 89
all 6838
imp 6839 89
+ 6799 142
= 17 6841
imp 6842 89
all 6843
imp 6844 89
imp 6845 89
imp 6840 6846
imp 6847 89
imp 6848 89
imp 6791 6849
imp 6850 89
imp 6851 89
imp 273 6852
imp 6853 89
imp 6854 89
all 6855
imp 6856 89
imp 6857 89
all 6858
imp 6859 89
= 184 2505
imp 6861 89
all 6862
imp 6863 89
imp 6864 312
all 6865
all 6866
s 1381
* 6868 5
s 6869
= 755 6870
imp 6871 89
all 6872
imp 6873 89
* 1 6870
+ 6875 127
= 17 6876
imp 6877 89
all 6878
imp 6879 89
imp 6880 89
imp 6874 6881
imp 6882 89
imp 6883 89
imp 6867 6884
imp 6885 89
imp 6886 89
imp 273 6887
imp 6888 89
imp 6889 89
all 6890
imp 6891 89
imp 6892 89
all 6893
imp 6894 89
* 653 1
= 5 6896
imp 6897 89
imp 3518 6898
imp 6899 89
imp 6900 89
all 6901
imp 6902 89
imp 6895 6903
spec 1840 127 3455
spec 6904 5 6905
mp 6860 6906 3455
= 127 17
* 653 17
= 6909 1
mp 6831 3455 3455
intro 6911
intro 6912
mp 6833 3455 6913
intro 6914
dne 6915
refl 17
law 6917
subst 1871 17 661 6916 6918
= 6909 6896
= 2388 2542
imp 6921 89
all 6922
imp 6923 89
+ 2547 461
= 17 6925
imp 6926 89
all 6927
imp 6928 89
imp 6929 89
imp 6924 6930
imp 6931 89
imp 6932 89
imp 2539 6933
imp 6934 89
imp 6935 89
imp 273 6936
imp 6937 89
imp 6938 89
all 6939
imp 6940 89
imp 6941 89
all 6942
imp 6943 89
imp 3518 2097
imp 6944 6945
imp 4439 119
imp 2701 6947
all 6948
spec 6949 5 3455
spec 6946 1 6950
= 127 658
imp 6952 89
imp 5755 6953
mp 5755 3455 3455
intro 6955
intro 6956
mp 6954 3455 6957
intro 6958
dne 6959
mp 5755 6951 6960
mp 4206 3455 3455
intro 6962
intro 6963
mp 6833 3455 6964
intro 6965
dne 6966
mp 4206 6961 6967
refl 658
law 6969
subst 6920 5 1 6968 6970
subst 6910 661 17 6919 6971
mp 6952 3455 3455
intro 6973
intro 6974
mp 6954 3455 6975
intro 6976
dne 6977
subst 3926 658 17 6972 6978
mp 6908 3455 6979
intro 6980
gen 6981
mp 6836 6907 6982
intro 6983
dne 6984
mp 37 3455 6985
intro 6986
gen 6987
mp 6784 6830 6988
intro 6989
dne 6990
intro 6991
intro 6992
gen 6993
gen 6994
intro 6995
gen 6996
mp 6736 6778 6997
mp 2298 6671 6998
intro 6999
= 17 208
imp 7001 89
all 7002
spec 434 5 3455
mp 337 7004 3455
= 17 58
imp 7006 89
imp 862 7007
imp 7008 89
imp 7009 89
all 7010
= 184 653
imp 7012 89
all 7013
imp 7014 89
imp 7015 312
all 7016
all 7017
s 395
* 7019 5
s 7020
= 652 7021
imp 7022 89
all 7023
imp 7024 89
* 1 7021
+ 7026 142
= 17 7027
imp 7028 89
all 7029
imp 7030 89
imp 7031 89
imp 7025 7032
imp 7033 89
imp 7034 89
imp 7018 7035
imp 7036 89
imp 7037 89
imp 273 7038
imp 7039 89
imp 7040 89
all 7041
imp 7042 89
imp 7043 89
all 7044
imp 7045 89
spec 1840 1 3455
spec 1839 5 7047
subst 5996 17 208 3455 3455
mp 7046 7048 7049
spec 2012 1 3455
= 1988 1
subst 1871 17 58 3455 6918
= 1988 64
refl 350
law 7055
subst 7054 127 6 3455 7056
subst 7052 58 17 7053 7057
mp 351 7051 7058
intro 7059
intro 7060
mp 7006 3455 3455
intro 7062
intro 7063
mp 7008 3455 7064
intro 7065
dne 7066
mp 7006 7061 7067
intro 7068
mp 862 3455 3455
intro 7070
intro 7071
mp 7008 3455 7072
intro 7073
dne 7074
mp 862 7069 7075
intro 7076
mp 7009 7077 3455
mp 2014 3455 7078
intro 7079
gen 7080
mp 7011 7050 7081
intro 7082
dne 7083
mp 354 3455 7084
intro 7085
gen 7086
mp 7003 7005 7087
intro 7088
dne 7089
intro 7090
intro 7091
gen 7092
gen 7093
mp 2282 7000 7094
intro 7095
= 128 183
imp 7097 89
all 7098
imp 7099 89
imp 1016 7100
imp 1816 7101
all 7102
imp 2275 7103
all 7104
= 25 0
imp 7106 89
all 7107
imp 7108 89
imp 1012 7109
imp 1803 7110
all 7111
ind 2275
= 70 51
imp 7114 89
all 7115
imp 7116 89
spec 1791 5 3455
mp 1725 7118 3455
subst 1016 1 51 6767 3455
mp 7117 7119 7120
intro 7121
dne 7122
intro 7123
intro 7124
gen 7125
mp 7112 7113 7126
= 5 400
imp 7128 89
imp 2465 7129
imp 7130 89
imp 7131 89
all 7132
imp 7133 89
imp 6730 7134
spec 1840 5 3455
spec 7135 1 7136
mp 1816 7137 3455
= 143 395
imp 7139 89
all 7140
imp 7141 89
= 1513 395
imp 7143 89
all 7144
imp 7145 89
imp 7146 89
= 128 395
imp 7148 89
all 7149
imp 7150 89
= 1429 142
imp 7152 89
all 7153
imp 7154 89
imp 725 5764
imp 7155 7156
= 1588 17
imp 7158 89
all 7159
imp 7160 89
= 1588 5
imp 7162 89
all 7163
imp 7164 89
imp 123 7165
imp 7161 7166
all 7167
spec 140 127 3455
spec 7168 17 7169
spec 7157 183 7170
imp 1372 7155
imp 2465 7172
spec 7173 1 3455
mp 1830 7174 3455
= 1513 5476
imp 7176 89
all 7177
imp 7178 89
imp 7179 1517
imp 1517 7179
imp 7181 89
imp 7180 7182
= 59 651
imp 7184 89
all 7185
imp 7186 89
imp 7187 1065
imp 465 7188
all 7189
= 59 653
imp 7191 89
all 7192
imp 7193 89
imp 7194 1065
imp 380 7195
all 7196
* 651 17
= 59 7198
imp 7199 89
all 7200
imp 7201 89
imp 7202 380
imp 380 7202
imp 7204 89
imp 7203 7205
imp 7206 89
imp 7197 7207
= 59 863
imp 7209 89
all 7210
imp 7211 89
imp 7212 1065
imp 380 7213
all 7214
= 59 6909
imp 7216 89
all 7217
imp 7218 89
imp 7219 380
imp 380 7219
imp 7221 89
imp 7220 7222
imp 7223 89
imp 7215 7224
all 7225
spec 2271 183 3455
spec 7226 1 7227
spec 7208 127 7228
= 1368 651
imp 7230 89
all 7231
imp 7232 89
mp 2735 3455 3455
intro 7234
intro 7235
mp 2737 3455 7236
intro 7237
dne 7238
spec 2734 1 7239
mp 465 7240 3455
mp 1718 7241 3455
subst 7194 1 142 7242 3455
mp 7233 3455 7243
intro 7244
dne 7245
intro 7246
intro 7247
gen 7248
mp 7190 7229 7249
mp 7180 3455 3455
intro 7251
intro 7252
mp 7183 7250 7253
intro 7254
dne 7255
subst 1372 5 1831 3455 3455
mp 7179 7256 7257
mp 1517 7175 7258
mp 147 7171 7259
spec 117 17 3455
mp 7151 7260 7261
mp 7142 3455 7262
intro 7263
= 183 0
imp 7265 89
imp 207 5764
imp 1372 7267
spec 1761 127 3455
spec 7268 183 7269
mp 7146 7270 3455
nz 17
law 7272
mp 7266 7271 7273
mp 7142 3455 7274
intro 7275
mp 7147 7264 7276
intro 7277
dne 7278
intro 7279
mp 1832 3455 3455
intro 7281
intro 7282
mp 1834 3455 7283
intro 7284
dne 7285
mp 1832 7280 7286
intro 7287
mp 1830 3455 3455
intro 7289
intro 7290
mp 1834 3455 7291
intro 7292
dne 7293
mp 1830 7288 7294
intro 7295
mp 1835 7296 3455
mp 7142 3455 7297
intro 7298
gen 7299
mp 1837 7138 7300
intro 7301
dne 7302
intro 7303
intro 7304
gen 7305
intro 7306
gen 7307
mp 7105 7127 7308
intro 7309
gen 7310
mp 2278 7096 7311
intro 7312
imp 2214 380
imp 380 2214
imp 7315 89
imp 7314 7316
imp 465 1065
imp 380 7318
all 7319
* 127 142
= 59 7321
imp 7322 89
all 7323
imp 7324 89
imp 7325 509
imp 509 7325
imp 7327 89
imp 7326 7328
imp 7329 89
imp 7320 7330
= 59 161
imp 7332 89
all 7333
imp 7334 89
imp 7335 590
imp 590 7335
imp 7337 89
imp 7336 7338
imp 7339 89
imp 2247 7340
all 7341
spec 2259 5 3455
spec 7342 17 7343
spec 7331 1 7344
mp 2263 7345 3455
mp 7314 3455 3455
intro 7347
intro 7348
mp 7317 7346 7349
intro 7350
dne 7351
spec 6474 5 6475
subst 1012 69 4757 7353 3455
mp 2214 7352 7354
intro 7355
mp 2264 3455 7356
= 1 445
refl 69
law 7359
subst 7358 69 4757 7353 7360
= 70 127
imp 7362 89
all 7363
imp 7364 89
= 70 163
imp 7366 89
all 7367
imp 7368 89
imp 7365 7369
spec 361 1 3455
spec 360 5 7371
spec 7370 17 7372
mp 380 7373 3455
subst 1012 4757 69 7361 7374
intro 7375
mp 2265 7357 7376
intro 7377
intro 7378
gen 7379
gen 7380
gen 7381
mp 2272 7313 7382
intro 7383
* 17 51
spec 53 17 3455
= 59 163
imp 7387 89
all 7388
imp 7389 89
imp 509 1776
imp 380 7391
all 7392
imp 7393 89
imp 2232 7394
imp 7395 89
imp 7396 89
imp 97 7397
imp 7398 89
= 55 127
imp 7400 89
all 7401
imp 7402 89
imp 590 1776
imp 509 7404
all 7405
imp 7406 89
imp 7403 7407
imp 7408 89
imp 7409 89
imp 2232 7410
imp 7411 89
= 59 2082
imp 7413 89
all 7414
imp 7415 89
* 142 51
= 59 7417
imp 7418 89
all 7419
imp 7420 89
imp 7416 7421
imp 7335 7422
imp 7412 7423
= 55 142
imp 7425 89
all 7426
imp 7427 89
imp 465 1776
imp 590 7429
all 7430
imp 7431 89
imp 7428 7432
imp 7433 89
imp 7434 89
imp 7403 7435
imp 7436 89
= 59 7385
imp 7438 89
all 7439
imp 7440 89
imp 2209 7441
imp 2214 7442
imp 7437 7443
all 7444
imp 2190 590
imp 465 7446
all 7447
imp 7448 89
imp 2182 7449
imp 7450 89
imp 7451 89
imp 2186 7452
imp 7453 89
imp 2204 2214
imp 2209 7455
imp 7454 7456
all 7457
all 7458
spec 2221 1 3455
spec 2220 5 7460
spec 7459 51 7461
spec 7445 17 7462
spec 7424 1 7463
spec 2243 1 3455
spec 2242 5 7465
mp 2247 7466 3455
mp 7399 7464 7467
= 1464 70
spec 7388 17 3455
= 1 163
refl 70
law 7472
subst 7471 70 1464 6476 7473
mp 7469 7470 7474
intro 7475
mp 7390 7468 7476
mp 2251 7477 3455
subst 1012 7385 17 7386 7478
intro 7479
mp 2252 3455 7480
= 70 142
imp 7482 89
all 7483
imp 7484 89
= 70 1988
imp 7486 89
all 7487
imp 7488 89
imp 7485 7489
spec 360 17 7371
spec 7490 5 7491
mp 509 7492 3455
intro 7493
mp 2253 7481 7494
intro 7495
intro 7496
gen 7497
gen 7498
gen 7499
mp 2260 7384 7500
intro 7501
spec 97 5 3455
mp 2232 3455 7503
spec 97 1 3455
mp 97 3455 7505
spec 2224 1 3455
spec 2223 51 7507
imp 590 2245
spec 7509 1 3455
mp 509 7510 3455
mp 380 7511 3455
mp 1065 7508 7512
intro 7513
intro 7514
gen 7515
mp 2235 7506 7516
intro 7517
mp 2238 7504 7518
intro 7519
intro 7520
gen 7521
gen 7522
mp 2244 7502 7523
intro 7524
spec 92 5 3455
subst 1016 5 1 3455 7526
intro 7527
gen 7528
gen 7529
mp 2225 7525 7530
intro 7531
* 127 605
= 59 7533
imp 7534 89
all 7535
imp 7536 89
= 59 973
imp 7538 89
all 7539
imp 7540 89
* 142 612
= 59 7542
imp 7543 89
all 7544
imp 7545 89
* 142 605
= 59 7547
imp 7548 89
all 7549
imp 7550 89
imp 7551 380
imp 7546 7552
all 7553
imp 7554 89
imp 7541 7555
imp 7556 89
imp 7557 89
imp 7537 7558
imp 7559 89
imp 7560 89
all 7561
* 461 780
= 59 7563
imp 7564 89
all 7565
imp 7566 89
imp 7567 1908
all 7568
imp 7569 89
imp 380 7570
imp 7571 89
imp 7572 89
imp 7546 7573
imp 7574 89
imp 7575 89
all 7576
imp 7577 89
* 5 142
spec 2173 7579 3455
spec 7578 6462 7580
= 70 7321
imp 7582 89
all 7583
imp 7584 89
= 350 973
imp 7586 89
all 7587
imp 7588 89
= 350 7533
imp 7590 89
all 7591
imp 7592 89
mp 7557 3455 3455
intro 7594
intro 7595
mp 7559 3455 7596
intro 7597
dne 7598
mp 7554 3455 3455
intro 7600
intro 7601
mp 7556 7599 7602
intro 7603
dne 7604
spec 7553 17 7605
= 2200 2200
spec 7591 461 3455
refl 2200
law 7609
mp 7607 7608 7610
intro 7611
mp 7593 7606 7612
= 2205 2205
spec 7587 142 3455
refl 2205
law 7616
mp 7614 7615 7617
intro 7618
mp 7589 7613 7619
* 142 461
= 350 7621
imp 7622 89
all 7623
imp 7624 89
= 70 7621
imp 7626 89
all 7627
imp 7628 89
imp 1016 1517
imp 2014 7630
all 5710
spec 1020 17 3455
spec 7632 5 7633
spec 7631 7321 7634
= 350 7547
imp 7636 89
all 7637
imp 7638 89
= 350 7542
imp 7640 89
all 7641
imp 7642 89
* 461 612
= 59 7644
imp 7645 89
all 7646
imp 7647 89
imp 7648 509
imp 7567 7649
= 70 7547
imp 7651 89
all 7652
imp 7653 89
all 7650
imp 7655 89
imp 7654 7656
= 70 7542
imp 7658 89
all 7659
imp 7660 89
imp 7657 89
imp 7662 89
imp 7661 7663
mp 7662 3455 3455
intro 7665
intro 7666
mp 7664 3455 7667
intro 7668
dne 7669
mp 7655 3455 3455
intro 7671
intro 7672
mp 7657 7670 7673
intro 7674
dne 7675
spec 7650 17 7676
mp 7643 7677 3455
mp 7639 7678 3455
mp 354 7635 7679
* 461 605
= 59 7681
imp 7682 89
all 7683
imp 7684 89
* 461 17
* 7686 1
= 7687 1956
imp 7688 89
all 7689
imp 7690 89
imp 1012 7691
* 4778 1
= 7693 4795
imp 7694 89
all 7695
imp 7696 89
imp 1012 7697
all 7698
spec 2177 127 3455
spec 7699 1 7700
spec 7692 142 7701
imp 3120 2190
imp 3282 7703
= 1368 605
imp 7705 89
all 7706
imp 7707 89
all 7704
imp 7709 89
imp 7708 7710
= 1368 612
imp 7712 89
all 7713
imp 7714 89
imp 7711 89
imp 7716 89
imp 7715 7717
mp 7716 3455 3455
intro 7719
intro 7720
mp 7718 3455 7721
intro 7722
dne 7723
mp 7709 3455 3455
intro 7725
intro 7726
mp 7711 7724 7727
intro 7728
dne 7729
spec 7704 1 7730
* 1988 1
= 7732 7542
imp 7733 89
all 7734
imp 7735 89
imp 7691 1012
imp 1638 7737
imp 3541 89
imp 7697 1012
imp 7739 7740
all 7741
spec 1328 127 3455
spec 7742 1 7743
spec 7738 605 7744
mp 1472 7745 3455
= 1 1988
subst 7747 350 5 3455 7056
mp 7661 3455 3455
intro 7749
intro 7750
mp 7664 3455 7751
intro 7752
dne 7753
subst 7567 5 350 7748 7754
mp 7736 7746 7755
mp 3120 7731 7756
= 7732 7547
imp 7758 89
all 7759
imp 7760 89
spec 7738 461 7744
mp 1472 7762 3455
mp 7654 3455 3455
intro 7764
intro 7765
mp 7657 7670 7766
intro 7767
dne 7768
subst 7648 5 350 7748 7769
mp 7761 7763 7770
mp 2190 7757 7771
mp 465 7702 7772
subst 7685 350 5 3455 7773
mp 7629 7680 7774
mp 7625 3455 7775
intro 7776
gen 7777
mp 1015 7620 7778
intro 7779
dne 7780
mp 7585 3455 7781
intro 7782
gen 7783
mp 7562 7581 7784
intro 7785
dne 7786
mp 2214 3455 7787
intro 7788
= 1 2210
= 1143 0
subst 1719 5 0 3455 6432
spec 49 17 3455
subst 7791 0 5 7792 7793
refl 4757
law 7795
subst 7790 4757 0 7794 7796
spec 102 1 3455
subst 1012 0 4757 7797 7798
mp 2214 3455 7799
intro 7800
mp 4929 7789 7801
intro 7802
dne 7803
intro 7804
intro 7805
intro 7806
gen 7807
gen 7808
gen 7809
gen 7810
gen 7811
mp 2222 7532 7812
intro 7813
* 2082 1
= 7815 161
imp 7816 89
all 7817
imp 7818 89
spec 7817 1 3455
* 2082 5
= 7821 1
* 127 70
* 142 163
= 7824 1513
refl 7823
law 7826
subst 7825 70 5 3455 7827
* 1 2210
= 1 7824
= 7824 1
* 127 1464
* 142 6462
= 7833 1
* 1 445
* 5 2082
= 7836 59
= 1513 6437
spec 66 127 3455
spec 7838 17 7839
refl 7835
law 7841
subst 7837 445 2210 7840 7842
* 1143 17
* 7579 1
* 5 1513
= 7845 7846
spec 85 127 4761
spec 7847 17 7848
* 350 17
* 1988 127
= 7851 1143
spec 7838 1 7839
refl 7850
law 7854
subst 7852 350 1143 7853 7855
= 1 7851
* 142 59
= 7732 7858
* 1956 1
= 7860 4009
all 7861
spec 86 127 3455
spec 7862 1 7863
spec 7859 17 7864
subst 7857 7850 7832 7865 7855
subst 7834 7850 7844 7856 7866
subst 7834 7844 7835 7849 7867
subst 7834 7835 7829 7843 7868
subst 7825 70 1464 6476 7827
subst 7831 7832 7829 7869 7870
subst 7830 7823 7829 7871 7827
* 2210 1
* 7321 5
= 7874 1
* 17 1143
* 127 7579
= 7877 1
* 1464 127
* 6462 1
* 5 350
= 7880 7881
spec 85 17 4761
spec 7882 127 7883
* 70 127
* 163 142
= 7886 6437
refl 7885
law 7888
subst 7887 70 1464 6476 7889
= 1 7886
* 163 1
* 127 59
= 7892 7893
all 7859
spec 86 17 3455
spec 7895 1 7896
spec 7894 127 7897
subst 7891 7885 7876 7898 7889
subst 7878 7885 7879 7890 7899
subst 7878 7879 7829 7884 7900
* 17 350
* 127 1988
= 7903 350
refl 7902
law 7905
subst 7904 350 1143 7853 7906
* 7321 1
* 127 1513
= 7908 7909
spec 7895 127 7896
spec 7910 1 7911
subst 7875 7902 7876 7907 7912
subst 7875 7876 7829 7901 7913
= 7821 64
refl 1320
law 7916
subst 7915 445 2210 7840 7917
subst 7822 7873 7829 7914 7918
subst 7822 7829 7823 7872 7919
subst 7822 7823 163 7828 7920
mp 1321 7820 7921
intro 7922
mp 7819 3455 7923
intro 7924
gen 7925
mp 1011 3455 7926
intro 7927
dne 7928
intro 7929
gen 7930
gen 7931
gen 7932
mp 2178 7814 7933
intro 7934
= 25 17
imp 7936 89
all 7937
imp 7938 89
= 128 127
imp 7940 89
all 7941
imp 7942 89
imp 465 1908
all 7944
imp 7945 89
imp 380 7946
imp 7947 89
imp 7948 89
imp 590 7949
imp 7950 89
imp 7951 89
all 7952
imp 7953 89
imp 7943 7954
= 25 142
imp 7956 89
all 7957
imp 7958 89
imp 7959 2168
all 7960
spec 2171 5 3455
spec 7961 5 7962
spec 7955 1 7963
spec 107 5 3455
mp 7939 7964 7965
gen 7966
gen 7967
mp 2174 7935 7968
intro 7969
= 25 395
imp 7971 89
all 7972
imp 7973 89
imp 7974 2168
all 7975
all 7976
imp 2171 7977
all 7978
imp 7109 2168
all 7980
all 7981
ind 2171
imp 509 1847
all 7984
imp 7985 89
imp 92 7986
imp 7987 89
imp 7988 89
imp 380 7989
imp 7990 89
spec 2166 1 3455
= 70 17
imp 7993 89
all 7994
imp 7995 89
imp 509 509
imp 380 7997
all 7998
imp 7999 89
imp 7996 8000
imp 8001 89
imp 8002 89
imp 1012 8003
imp 8004 89
spec 1845 5 3455
mp 7109 8006 3455
subst 1719 5 0 8007 6432
spec 1855 1 3455
subst 8005 0 5 8008 8009
mp 7991 7992 8010
intro 8011
intro 8012
gen 8013
gen 8014
mp 7982 7983 8015
imp 1318 1783
= 1873 17
imp 8018 89
all 8019
imp 8020 89
imp 8021 89
imp 516 8022
imp 8023 89
imp 586 8024
imp 8025 89
imp 8017 8026
imp 8027 89
imp 8028 89
all 8029
spec 1906 1 3455
spec 1905 5 8031
imp 2159 89
all 8033
imp 8034 89
imp 2040 89
all 8036
= 25 461
imp 8038 89
all 8039
imp 8040 89
imp 8041 2168
imp 5017 2168
all 8043
spec 8044 1 3455
spec 8042 17 8045
= 7 651
imp 8047 89
all 8048
imp 8049 89
spec 364 1 3455
spec 363 127 8051
= 128 651
imp 8053 89
all 8054
imp 8055 89
imp 725 201
imp 2139 8057
= 755 5
imp 8059 89
all 8060
imp 8061 89
imp 123 8062
imp 2597 8063
all 8064
spec 140 208 3455
spec 8065 17 8066
spec 8058 395 8067
mp 8025 3455 3455
intro 8069
intro 8070
mp 8027 3455 8071
intro 8072
dne 8073
= 0 17
imp 8075 89
= 2 127
imp 8077 89
all 8078
imp 8079 89
= 0 1
imp 8081 89
imp 8082 341
imp 112 8083
spec 225 0 3455
spec 8084 17 8085
spec 112 17 3455
mp 8080 8086 8087
refl 0
law 8089
subst 206 0 17 3455 8090
mp 1318 3455 8091
intro 8092
mp 8076 8088 8093
mp 586 8074 8094
mp 516 3455 3455
intro 8096
intro 8097
mp 8023 8095 8098
intro 8099
dne 8100
mp 516 8068 8101
mp 8056 8102 3455
mp 8050 8052 8103
mp 460 8046 8104
imp 2190 2024
all 8106
imp 8107 89
imp 590 8108
imp 8109 89
imp 8110 89
imp 465 8111
imp 8112 89
imp 8113 89
all 8114
imp 8115 89
spec 8114 1 3455
= 17 127
imp 1594 8118
+ 1368 127
= 8120 142
imp 8121 89
all 8122
imp 8123 89
imp 8124 89
imp 2081 8125
imp 8126 89
imp 5724 8127
imp 8128 89
imp 8119 8129
imp 8130 89
imp 2190 380
imp 590 8132
all 8133
imp 8134 89
imp 465 8135
imp 8136 89
imp 8137 89
imp 509 8138
imp 8139 89
imp 8140 8113
imp 8131 8141
= 5 142
imp 3541 8143
= 328 605
imp 8145 89
all 8146
imp 8147 89
+ 1639 17
= 8149 461
imp 8150 89
all 8151
imp 8152 89
imp 8153 89
imp 773 8154
imp 8155 89
imp 8148 8156
imp 8157 89
imp 8144 8158
imp 8159 89
imp 3120 380
imp 509 8161
all 8162
imp 8163 89
imp 2190 8164
imp 8165 89
imp 8166 89
imp 380 8167
imp 8168 89
imp 3120 8132
all 8170
imp 8171 89
imp 465 8172
imp 8173 89
imp 8174 89
imp 2190 8175
imp 8176 89
imp 8169 8177
imp 8160 8178
all 8179
imp 3543 2134
= 328 612
imp 8182 89
all 8183
imp 8184 89
+ 3173 17
= 8186 127
imp 8187 89
all 8188
imp 8189 89
imp 8190 89
imp 1096 8191
imp 8192 89
imp 8185 8193
imp 8194 89
imp 8181 8195
imp 8196 89
imp 3282 380
imp 509 8198
all 8199
imp 8200 89
imp 3120 8201
imp 8202 89
imp 8203 89
imp 380 8204
imp 8205 89
imp 3282 1917
all 8207
imp 8208 89
imp 509 8209
imp 8210 89
imp 8211 89
imp 3120 8212
imp 8213 89
imp 8206 8214
imp 8197 8215
all 8216
all 8217
spec 2164 127 3455
spec 8218 17 8219
spec 8180 5 8220
spec 8142 1 8221
mp 2151 8222 3455
mp 2040 8223 3455
mp 2159 8117 8224
intro 8225
mp 8116 3455 8226
intro 8227
gen 8228
mp 8037 8105 8229
intro 8230
dne 8231
mp 8035 3455 8232
intro 8233
gen 8234
mp 8030 8032 8235
intro 8236
dne 8237
mp 2168 3455 8238
intro 8239
subst 8005 0 5 7792 8009
mp 7991 7992 8241
intro 8242
mp 2168 3455 8243
intro 8244
mp 4929 8240 8245
intro 8246
dne 8247
intro 8248
gen 8249
gen 8250
intro 8251
gen 8252
mp 7979 8016 8253
mp 2172 7970 8254
intro 8255
imp 465 8132
all 8257
imp 8258 89
imp 465 8259
imp 8260 89
imp 8261 89
imp 590 8262
imp 8263 89
imp 8264 8113
imp 2190 1908
all 8266
imp 8267 89
imp 380 8268
imp 8269 89
imp 8270 89
imp 465 8271
imp 8272 89
imp 509 8132
all 8274
imp 8275 89
imp 465 8276
imp 8277 89
imp 8278 89
imp 380 8279
imp 8280 89
imp 8273 8281
all 8282
spec 1928 17 3455
spec 8283 127 8284
spec 8265 1 8285
+ 142 1368
= 1966 8287
imp 8288 89
all 8289
imp 8290 89
imp 8291 89
all 8292
imp 8293 89
+ 142 4795
+ 461 1639
= 8295 8296
imp 8297 89
all 8298
imp 8299 89
imp 8300 89
all 8301
imp 8302 89
imp 8140 8264
imp 8303 8304
+ 461 4806
+ 127 3173
= 8306 8307
imp 8308 89
all 8309
imp 8310 89
imp 8311 89
all 8312
imp 8313 89
imp 465 8161
all 8315
imp 8316 89
imp 2190 8317
imp 8318 89
imp 8319 89
imp 590 8320
imp 8321 89
imp 8322 8169
imp 8314 8323
all 8324
* 780 5
+ 142 8326
+ 127 3335
= 8327 8328
imp 8329 89
all 8330
imp 8331 89
imp 8332 89
all 8333
imp 8334 89
imp 590 8198
all 8336
imp 8337 89
imp 3120 8338
imp 8339 89
imp 8340 89
imp 509 8341
imp 8342 89
imp 8343 8206
imp 8335 8344
all 8345
all 8346
spec 2045 127 3455
spec 8347 5 8348
spec 8325 17 8349
spec 8305 1 8350
imp 1594 1871
+ 1368 5
= 8353 142
imp 8354 89
all 8355
imp 8356 89
imp 8357 89
imp 2091 8358
imp 8359 89
imp 5724 8360
imp 8361 89
imp 8352 8362
imp 8363 89
+ 17 4795
= 8365 8296
imp 8366 89
all 8367
imp 8368 89
imp 8369 89
all 8370
imp 8371 89
imp 8364 8372
imp 1500 2772
= 1891 461
imp 8375 89
all 8376
imp 8377 89
imp 8378 89
imp 249 8379
imp 8380 89
imp 337 8381
imp 8382 89
imp 8374 8383
imp 8384 89
+ 605 350
= 1944 8386
imp 8387 89
all 8388
imp 8389 89
imp 8390 89
all 8391
imp 8392 89
imp 8385 8393
all 8394
spec 2132 17 3455
spec 8395 127 8396
spec 8373 5 8397
mp 2151 8398 3455
mp 8294 8351 8399
mp 2040 8400 3455
mp 2032 8286 8401
intro 8402
intro 8403
gen 8404
gen 8405
gen 8406
gen 8407
mp 2165 8256 8408
intro 8409
imp 1318 206
+ 163 1
= 8412 142
imp 8413 89
imp 2050 8414
imp 8415 89
imp 8416 89
all 8417
imp 8418 89
imp 586 8419
imp 8420 89
imp 8411 8421
imp 8422 89
imp 8423 89
all 8424
= 1857 461
imp 8426 89
imp 516 8427
imp 8428 89
imp 8429 89
all 8430
imp 8431 89
imp 337 8432
imp 8433 89
imp 2068 8434
imp 8435 89
imp 8436 89
all 8437
imp 8438 89
spec 2076 17 3455
spec 8439 5 8440
+ 461 1513
= 1989 8442
imp 8443 89
all 8444
imp 8445 89
imp 8446 89
all 8447
imp 8448 89
spec 8447 1 3455
+ 5 70
* 17 0
+ 127 8452
= 8451 8453
spec 2124 0 3455
= 1944 1
+ 163 17
= 8457 1
* 127 0
+ 142 8459
= 1 8460
= 8460 1
+ 127 0
add0 127
law 8464
= 8460 143
mul0 17
law 8467
refl 8453
law 8469
subst 8466 8452 0 8468 8470
subst 8462 8463 127 8465 8471
subst 8461 8453 127 8472 8470
= 5 127
imp 1318 8474
+ 350 17
= 8476 142
imp 8477 89
all 8478
imp 8479 89
imp 8480 89
imp 830 8481
imp 8482 89
imp 586 8483
imp 8484 89
imp 8475 8485
imp 8486 89
= 162 461
imp 8488 89
imp 2091 8489
imp 8490 89
imp 8491 89
all 8492
imp 8493 89
imp 456 8494
imp 8495 89
imp 1726 8496
imp 8497 89
imp 1435 2772
+ 1513 5
= 8500 461
imp 8501 89
all 8502
imp 8503 89
imp 8504 89
imp 2050 8505
imp 8506 89
imp 456 8507
imp 8508 89
imp 8499 8509
imp 8510 89
imp 8511 8413
imp 8498 8512
= 7 605
imp 8514 89
all 8515
imp 8516 89
+ 7686 1
= 8518 605
imp 8519 89
imp 8517 8520
imp 8521 89
imp 8522 89
all 8523
imp 8524 89
imp 5724 8525
imp 8526 89
imp 1657 8527
imp 8528 89
imp 1594 2732
= 8353 605
imp 8531 89
all 8532
imp 8533 89
imp 8534 89
imp 2091 8535
imp 8536 89
imp 5724 8537
imp 8538 89
imp 8530 8539
imp 8540 89
imp 8541 2093
imp 8529 8542
all 8543
= 2051 612
imp 8545 89
imp 2050 8546
imp 8547 89
imp 8548 89
all 8549
imp 8550 89
imp 586 8551
imp 8552 89
imp 1502 8553
imp 8554 89
imp 1318 3121
= 1873 612
imp 8557 89
all 8558
imp 8559 89
imp 8560 89
imp 516 8561
imp 8562 89
imp 586 8563
imp 8564 89
imp 8556 8565
imp 8566 89
= 1857 605
imp 8567 8568
imp 8555 8569
all 8570
all 8571
spec 2120 127 3455
spec 8572 17 8573
spec 8544 1 8574
spec 8513 5 8575
mp 8423 8576 3455
mp 8487 8577 3455
subst 8458 127 8453 8473 8578
+ 1464 5
= 1 8457
= 8457 42
refl 1891
law 8583
subst 8582 70 1464 6476 8584
subst 8581 1891 8580 8585 8584
+ 5 1464
spec 6402 1464 6403
= 1944 25
refl 8451
law 8590
subst 8589 70 1464 6476 8591
subst 8456 8587 8580 8588 8592
subst 8456 8580 1891 8586 8593
subst 8456 1891 8453 8579 8594
mp 8454 8455 8595
intro 8596
mp 2126 8450 8597
intro 8598
mp 8449 3455 8599
intro 8600
gen 8601
mp 8425 8441 8602
intro 8603
dne 8604
intro 8605
gen 8606
gen 8607
gen 8608
mp 2133 8410 8609
intro 8610
+ 2082 1
= 8612 461
imp 8613 89
imp 2091 8614
imp 8615 89
imp 8616 89
all 8617
imp 8618 89
imp 456 8619
imp 8620 89
imp 1436 8621
imp 8622 89
imp 8511 2055
imp 8623 8624
imp 456 8625
imp 8541 2096
imp 8529 8627
imp 5724 8628
all 8629
imp 8568 89
imp 516 8631
imp 8632 89
imp 8567 8633
imp 8555 8634
imp 586 8635
all 8636
all 8637
spec 2114 127 3455
spec 8638 17 8639
spec 8630 5 8640
spec 8626 1 8641
mp 586 8642 8094
mp 2062 8643 3455
mp 1884 8644 3455
mp 1858 3455 3455
intro 8646
intro 8647
mp 1860 8645 8648
intro 8649
dne 8650
mp 1858 3455 8651
intro 8652
= 538 1
mp 1872 3455 3455
intro 8655
intro 8656
mp 1883 3455 8657
intro 8658
dne 8659
mp 1318 8660 3455
spec 3 1 3455
= 538 13
= 445 1
* 0 5
spec 49 5 3455
= 445 1464
subst 8667 17 0 3455 7360
subst 8664 8665 0 8666 8668
refl 1857
law 8670
subst 8663 69 0 8669 8671
subst 8654 2 1 8662 8672
subst 8654 1 127 8661 8673
mp 1858 3455 8674
intro 8675
mp 1319 8653 8676
intro 8677
dne 8678
intro 8679
intro 8680
gen 8681
gen 8682
gen 8683
gen 8684
mp 2121 8611 8685
intro 8686
mp 2059 3455 3455
intro 8688
intro 8689
mp 2061 3455 8690
intro 8691
dne 8692
mp 586 8693 3455
= 538 142
imp 8695 89
imp 2139 8696
imp 8697 89
= 2140 461
imp 8699 89
all 8700
imp 8701 89
imp 8702 89
imp 2139 8703
imp 8704 89
imp 2081 8700
imp 8706 89
+ 5233 1
= 8708 605
imp 8709 89
imp 8517 8710
imp 8711 89
= 127 1
imp 2134 89
imp 8713 8714
+ 2082 5
= 8716 461
imp 8717 89
imp 604 8718
imp 8719 89
= 755 605
imp 8721 89
all 8722
imp 8723 89
+ 5233 17
= 8725 605
imp 8726 89
imp 8724 8727
imp 8728 89
+ 1956 1
= 8730 605
imp 8731 89
imp 8517 8732
imp 8733 89
= 142 5
imp 8735 2098
imp 8736 89
imp 8734 8737
imp 8729 8738
= 652 612
imp 8740 89
all 8741
imp 8742 89
+ 5236 127
= 8744 612
imp 8745 89
imp 8743 8746
imp 8747 89
= 7 612
imp 8749 89
all 8750
imp 8751 89
+ 4795 1
= 8753 612
imp 8754 89
imp 8752 8755
imp 8756 89
imp 8713 89
imp 5512 8758
imp 8759 89
imp 8757 8760
imp 8748 8761
all 8762
= 755 780
imp 8764 89
all 8765
imp 8766 89
* 612 605
+ 8768 17
= 8769 780
imp 8770 89
imp 8767 8771
imp 8772 89
= 7 780
imp 8774 89
all 8775
imp 8776 89
+ 4806 1
= 8778 780
imp 8779 89
imp 8777 8780
imp 8781 89
= 605 5
imp 8783 2098
imp 8784 89
imp 8782 8785
imp 8773 8786
all 8787
all 8788
= 755 813
imp 8790 89
all 8791
imp 8792 89
* 780 127
+ 8794 17
= 8795 813
imp 8796 89
imp 8793 8797
imp 8798 89
= 7 813
imp 8800 89
all 8801
imp 8802 89
+ 8326 1
= 8804 813
imp 8805 89
imp 8803 8806
imp 8807 89
imp 8808 2100
imp 8799 8809
all 8810
all 8811
all 8812
= 2083 1334
imp 8814 89
imp 2081 8815
imp 8816 89
= 2092 1334
imp 8818 89
imp 2091 8819
imp 8820 89
imp 8821 2100
imp 8817 8822
all 8823
all 8824
all 8825
all 8826
spec 2107 461 3455
spec 8827 142 8828
spec 8813 127 8829
spec 8789 5 8830
spec 8763 1 8831
spec 8739 17 8832
mp 8720 8833 3455
mp 8707 8834 3455
mp 2134 3455 3455
intro 8836
intro 8837
mp 8715 8835 8838
intro 8839
dne 8840
subst 8712 5 17 8841 3455
intro 8842
mp 2081 3455 3455
mp 8699 8844 3455
intro 8845
mp 8707 8843 8846
mp 2087 3455 8847
intro 8848
gen 8849
mp 8701 3455 8850
intro 8851
dne 8852
intro 8853
mp 8702 3455 3455
intro 8855
intro 8856
mp 8704 3455 8857
intro 8858
dne 8859
mp 8702 8854 8860
intro 8861
mp 2139 3455 3455
intro 8863
intro 8864
mp 8704 3455 8865
intro 8866
dne 8867
mp 2139 8862 8868
intro 8869
imp 1435 8143
imp 456 8705
imp 8872 89
imp 8871 8873
mp 8872 3455 3455
intro 8875
intro 8876
mp 8874 3455 8877
intro 8878
dne 8879
mp 456 8880 3455
mp 8705 8870 8881
intro 8882
mp 2052 3455 3455
intro 8884
intro 8885
mp 2054 3455 8886
intro 8887
dne 8888
mp 2052 8883 8889
intro 8890
mp 2050 3455 3455
intro 8892
intro 8893
mp 2054 3455 8894
intro 8895
dne 8896
mp 2050 8891 8897
intro 8898
mp 2055 8899 3455
mp 8698 3455 8900
intro 8901
gen 8902
mp 2057 8694 8903
intro 8904
dne 8905
intro 8906
intro 8907
intro 8908
gen 8909
gen 8910
gen 8911
gen 8912
mp 2115 8687 8913
intro 8914
= 461 208
imp 8916 89
all 8917
spec 434 142 3455
= 328 395
imp 8920 89
all 8921
imp 8922 89
= 328 651
imp 8924 89
all 8925
imp 8926 89
= 652 5
imp 8928 89
all 8929
imp 8930 89
imp 8931 341
imp 8927 8932
spec 5678 183 5679
spec 8933 142 8934
imp 112 332
spec 190 0 3455
spec 8936 17 8937
mp 8080 8938 8087
mp 8923 8935 8939
intro 8844
intro 8941
mp 2086 3455 8942
intro 8943
dne 8944
mp 2081 8940 8945
mp 5724 8919 8946
= 142 17
imp 1695 89
imp 8948 8949
imp 8950 89
= 652 6
imp 8952 89
all 8953
imp 8954 89
* 208 142
+ 8956 127
= 8957 605
imp 8958 89
imp 8955 8959
imp 8960 89
* 208 17
+ 8962 5
= 8963 605
imp 8964 89
imp 188 8965
imp 8966 89
= 128 461
imp 8968 89
all 8969
imp 8970 89
= 1429 127
imp 8972 89
all 8973
imp 8974 89
= 8 605
imp 8976 89
all 8977
imp 8978 89
imp 8979 5463
imp 7165 8980
spec 229 142 3455
spec 8981 17 8982
= 755 183
imp 8984 89
all 8985
imp 8986 89
* 6 127
+ 8988 17
= 8989 612
+ 58 142
= 8991 612
imp 8992 460
imp 8990 8993
imp 8987 8994
= 652 395
imp 8996 89
all 8997
imp 8998 89
+ 293 127
= 9000 780
+ 1831 461
= 9002 780
imp 9003 219
imp 9001 9004
imp 8999 9005
all 9006
= 2388 651
imp 9008 89
all 9009
imp 9010 89
+ 5476 142
= 9012 813
= 677 813
imp 9014 219
imp 9013 9015
imp 9011 9016
all 9017
all 9018
= 659 1334
= 662 1334
imp 9021 219
imp 9020 9022
imp 657 9023
all 9024
all 9025
all 9026
= 659 1596
= 662 1596
imp 9029 219
imp 9028 9030
imp 657 9031
all 9032
all 9033
all 9034
all 9035
spec 671 605 3455
spec 9036 1 9037
spec 9027 5 9038
spec 9019 127 9039
spec 9007 17 9040
spec 8995 142 9041
mp 188 9042 3455
mp 8964 9043 3455
mp 8958 9044 3455
mp 8975 8983 9045
= 2388 183
imp 9047 89
all 9048
imp 9049 89
* 6 461
+ 9051 142
= 9052 612
+ 58 17
= 9054 612
imp 9055 8979
imp 9053 9056
imp 9050 9057
= 3877 395
imp 9059 89
all 9060
imp 9061 89
+ 293 461
= 9063 780
+ 1831 127
= 9065 780
imp 9066 219
imp 9064 9067
imp 9062 9068
all 9069
= 2368 651
imp 9071 89
all 9072
imp 9073 89
+ 5476 605
= 9075 813
imp 9076 9015
imp 9074 9077
all 9078
all 9079
spec 9027 127 9038
spec 9080 5 9081
spec 9070 142 9082
spec 9058 17 9083
mp 8955 9084 3455
mp 8958 9085 3455
mp 8964 9086 3455
mp 8971 9046 9087
mp 8948 3455 9088
+ 8956 5
= 8957 9090
= 5505 42
imp 9092 8948
spec 5514 5 5515
spec 9093 8956 9094
= 9052 1
= 8989 9054
subst 2732 142 17 9088 5530
refl 8963
law 9099
subst 9097 17 142 9098 9100
= 1 8989
subst 9102 8963 605 3455 9100
subst 5311 8963 9090 9101 9103
subst 9096 605 9090 9104 3455
mp 9091 9095 9105
mp 1695 9089 9106
intro 9107
intro 9108
mp 8964 3455 3455
intro 9110
intro 9111
mp 8966 3455 9112
intro 9113
dne 9114
mp 8964 9109 9115
intro 9116
mp 188 3455 3455
intro 9118
intro 9119
mp 8966 3455 9120
intro 9121
dne 9122
mp 188 9117 9123
intro 9124
+ 1143 17
= 9126 612
imp 9127 89
imp 8062 9128
imp 9129 89
subst 9130 461 208 3455 3455
mp 8967 9125 9131
intro 9132
mp 8958 3455 3455
intro 9134
intro 9135
mp 8960 3455 9136
intro 9137
dne 9138
mp 8958 9133 9139
intro 9140
mp 8955 3455 3455
intro 9142
intro 9143
mp 8960 3455 9144
intro 9145
dne 9146
mp 8955 9141 9147
intro 9148
+ 4787 142
= 9150 612
imp 9151 89
imp 3485 9152
imp 9153 89
subst 9154 461 208 3455 3455
mp 8961 9149 9155
mp 8951 3455 9156
intro 9157
gen 9158
mp 8918 8947 9159
intro 9160
dne 9161
intro 9162
intro 9163
gen 9164
gen 9165
gen 9166
gen 9167
gen 9168
gen 9169
mp 2108 8915 9170
intro 9171
= 1857 142
imp 9173 89
imp 516 9174
imp 9175 89
imp 9176 89
all 9177
imp 9178 89
imp 9179 89
all 9180
imp 9181 89
imp 341 9182
spec 1869 5 3455
spec 9183 1 9184
spec 8084 1 8085
spec 112 1 3455
mp 112 9186 9187
subst 206 0 1 3455 8090
mp 206 3455 9189
intro 9190
mp 8082 9188 9191
mp 341 9185 9192
imp 8425 89
imp 1435 206
imp 2096 89
all 9196
imp 9197 89
imp 456 9198
imp 9199 89
imp 9195 9200
imp 9201 89
imp 9202 89
all 9203
imp 9204 89
spec 9203 5 3455
imp 2055 8623
imp 2096 8529
all 9208
imp 8633 8555
all 9210
all 9211
spec 2066 127 3455
spec 9212 17 9213
spec 9209 5 9214
spec 9207 1 9215
mp 1861 9216 3455
mp 2062 9206 9217
intro 9218
mp 9205 3455 9219
intro 9220
gen 9221
mp 1863 3455 9222
intro 9223
dne 9224
mp 9194 3455 9225
intro 9226
gen 9227
mp 1866 9193 9228
intro 9229
dne 9230
mp 2075 3455 9231
intro 9232
imp 206 1553
* 5 0
+ 9235 1
= 9236 17
imp 9237 89
imp 249 9238
imp 9239 89
imp 9240 89
all 9241
imp 9242 89
imp 341 9243
imp 9244 89
imp 9234 9245
imp 9246 89
spec 2073 0 3455
intro 8090
mp 9234 3455 9249
imp 341 8082
spec 204 0 3455
spec 9251 1 9252
mp 341 9253 3455
subst 1783 1 0 3455 6769
mp 8081 9254 9255
intro 9256
dne 9257
intro 9258
mp 9244 9250 9259
intro 9260
mp 9247 9248 9261
intro 9262
mp 2075 3455 9263
intro 9264
mp 207 9233 9265
intro 9266
dne 9267
gen 9268
gen 9269
mp 2077 9172 9270
intro 9271
spec 9251 17 9252
= 328 183
imp 9274 89
all 9275
imp 9276 89
imp 201 341
imp 9277 9278
spec 5678 208 5679
spec 9279 17 9280
spec 8936 1 8937
mp 112 9282 9187
mp 332 9281 9283
mp 1860 3455 8098
intro 9285
dne 9286
mp 516 9284 9287
mp 586 9273 9288
subst 1871 17 0 3455 6918
mp 8075 9289 9290
intro 9291
dne 9292
intro 9293
mp 1502 3455 9294
spec 2056 1 3455
mp 1861 9296 3455
intro 9297
intro 9298
mp 2059 9295 9299
intro 9300
intro 9301
gen 9302
gen 9303
gen 9304
gen 9305
mp 2067 9272 9306
intro 9307
+ 127 69
+ 0 70
= 9309 9310
imp 9311 89
all 9312
imp 9313 89
imp 9314 89
all 9315
imp 9316 89
spec 1954 1 3455
spec 1953 5 9318
+ 142 69
= 9320 9310
imp 9321 89
all 9322
imp 9323 89
imp 9324 89
all 9325
imp 9326 89
+ 142 70
= 9309 9328
imp 9329 89
all 9330
imp 9331 89
imp 9332 89
all 9333
imp 9334 89
+ 142 163
+ 461 350
= 9336 9337
imp 9338 89
all 9339
imp 9340 89
imp 9341 89
all 9342
imp 9343 89
+ 461 163
+ 17 350
= 9345 9346
imp 9347 89
all 9348
imp 9349 89
imp 9350 89
all 9351
imp 9352 89
= 9336 9346
imp 9354 89
all 9355
imp 9356 89
imp 9357 89
all 9358
imp 9359 89
imp 9353 9360
imp 9344 9361
+ 461 1988
= 9363 1999
imp 9364 89
all 9365
imp 9366 89
imp 9367 89
all 9368
imp 9369 89
= 9363 1990
imp 9371 89
all 9372
imp 9373 89
imp 9374 89
all 9375
imp 9376 89
imp 1997 9377
imp 9370 9378
all 9379
spec 1986 1 3455
spec 1985 5 9381
spec 9380 17 9382
spec 9362 0 9383
+ 127 70
= 9320 9385
imp 9386 89
all 9387
imp 9388 89
imp 9389 89
all 9390
imp 9391 89
= 1944 9337
imp 9393 89
all 9394
imp 9395 89
imp 9396 89
all 9397
imp 9398 89
imp 9353 9399
spec 2009 1 3455
spec 2008 17 9401
spec 9400 5 9402
= 70 461
imp 9404 89
all 9405
imp 9406 89
+ 461 4795
+ 17 1639
= 9408 9409
imp 9410 89
all 9411
imp 9412 89
imp 9413 89
all 9414
imp 9415 89
imp 9416 9353
imp 9407 9417
= 350 605
imp 9419 89
all 9420
imp 9421 89
+ 127 4806
+ 17 3173
= 9423 9424
imp 9425 89
all 9426
imp 9427 89
imp 9428 89
all 9429
imp 9430 89
imp 9431 1997
imp 9422 9432
all 9433
spec 2019 1 3455
spec 2018 127 9435
spec 9434 17 9436
spec 9418 5 9437
mp 2029 3455 3455
intro 9439
intro 9440
mp 2031 3455 9441
intro 9442
dne 9443
mp 590 3455 3455
intro 9445
intro 9446
mp 2028 9444 9447
intro 9448
dne 9449
mp 590 9438 9450
mp 1965 9451 3455
mp 9392 9403 9452
mp 9335 9384 9453
spec 2022 1 3455
spec 2021 17 9455
mp 509 3455 3455
intro 9457
intro 9458
mp 2031 3455 9459
intro 9460
dne 9461
mp 509 9456 9462
mp 9327 9454 9463
mp 9317 9319 9464
mp 380 3455 9465
mp 590 3455 9450
imp 2190 509
imp 465 9468
all 9469
imp 9470 89
imp 9407 9471
imp 9472 89
imp 9473 89
imp 7485 9474
mp 9473 3455 3455
intro 9476
intro 9477
mp 9475 3455 9478
intro 9479
dne 9480
mp 9470 3455 3455
intro 9482
intro 9483
mp 9472 9481 9484
intro 9485
dne 9486
spec 9469 1 9487
+ 461 69
= 9489 9310
imp 9490 89
all 9491
imp 9492 89
imp 9493 89
all 9494
imp 9495 89
spec 1953 127 9318
= 9489 9328
imp 9498 89
all 9499
imp 9500 89
imp 9501 89
all 9502
imp 9503 89
+ 605 163
= 9505 9337
imp 9506 89
all 9507
imp 9508 89
imp 9509 89
all 9510
imp 9511 89
= 9505 9346
imp 9513 89
all 9514
imp 9515 89
imp 9516 89
all 9517
imp 9518 89
imp 9353 9519
imp 9512 9520
+ 612 1988
= 9522 1999
imp 9523 89
all 9524
imp 9525 89
imp 9526 89
all 9527
imp 9528 89
= 9522 1990
imp 9530 89
all 9531
imp 9532 89
imp 9533 89
all 9534
imp 9535 89
imp 1997 9536
imp 9529 9537
all 9538
spec 1985 127 9381
spec 9539 17 9540
spec 9521 0 9541
+ 461 70
= 9320 9543
imp 9544 89
all 9545
imp 9546 89
imp 9547 89
all 9548
imp 9549 89
spec 9400 127 9402
= 70 605
imp 9552 89
all 9553
imp 9554 89
= 8306 9424
imp 9556 89
all 9557
imp 9558 89
imp 9559 89
all 9560
imp 9561 89
imp 9562 9353
imp 9555 9563
= 350 612
imp 9565 89
all 9566
imp 9567 89
+ 127 8326
+ 17 3335
= 9569 9570
imp 9571 89
all 9572
imp 9573 89
imp 9574 89
all 9575
imp 9576 89
imp 9577 1997
imp 9568 9578
all 9579
spec 2018 142 9435
spec 9580 17 9581
spec 9564 127 9582
mp 465 9583 3455
+ 142 1639
= 9408 9585
imp 9586 89
all 9587
imp 9588 89
imp 9589 89
all 9590
imp 9591 89
+ 605 4806
= 9593 9424
imp 9594 89
all 9595
imp 9596 89
imp 9597 89
all 9598
imp 9599 89
+ 17 4806
+ 605 3173
= 9601 9602
imp 9603 89
all 9604
imp 9605 89
imp 9606 89
all 9607
imp 9608 89
imp 9600 9609
+ 17 8326
= 9611 8328
imp 9612 89
all 9613
imp 9614 89
imp 9615 89
all 9616
imp 9617 89
imp 9577 9618
all 9619
spec 2009 142 3455
spec 9620 127 9621
spec 9610 17 9622
mp 9592 9623 3455
mp 8303 9584 9624
mp 9550 9551 9625
mp 9504 9542 9626
mp 509 9456 3455
mp 9327 9627 9628
mp 9496 9497 9629
mp 590 9488 9630
mp 465 9631 3455
intro 9632
intro 9633
gen 9634
mp 2034 9467 9635
intro 9636
mp 2037 9466 9637
intro 9638
intro 9639
intro 9640
gen 9641
gen 9642
gen 9643
gen 9644
mp 2046 9308 9645
intro 9646
+ 0 1513
= 1989 9648
imp 9649 89
all 9650
imp 9651 89
imp 9652 89
all 9653
imp 9654 89
+ 17 8459
= 9656 1945
imp 9657 89
all 9658
imp 9659 89
spec 9653 0 3455
+ 5 8452
= 9662 9310
spec 9658 1 3455
= 9656 1
= 163 1
+ 0 163
= 1 9667
= 9667 1
+ 0 1464
spec 3 1464 3455
= 9667 2
refl 9310
law 9673
subst 9672 70 1464 6476 9674
subst 9669 9670 1464 9671 9675
subst 9668 9310 1464 9676 9674
subst 9666 1464 9310 9677 6476
subst 7471 70 5 3455 7473
subst 2097 70 9310 9678 9679
= 9656 25
refl 9662
law 9682
subst 9681 8452 0 8468 9683
subst 9665 6408 5 6413 9684
subst 9665 5 9310 9680 9685
mp 9663 9664 9686
intro 9687
mp 9660 9661 9688
intro 9689
mp 9655 3455 9690
intro 9691
gen 9692
mp 1011 3455 9693
intro 9694
dne 9695
intro 9696
gen 9697
gen 9698
mp 2023 9647 9699
intro 9700
+ 127 1639
= 8295 9702
imp 9703 89
all 9704
imp 9705 89
imp 9706 89
all 9707
imp 9708 89
+ 142 3173
= 8306 9710
imp 9711 89
all 9712
imp 9713 89
imp 9714 89
all 9715
imp 9716 89
+ 605 8326
+ 461 3335
= 9718 9719
imp 9720 89
all 9721
imp 9722 89
imp 9723 89
all 9724
imp 9725 89
* 612 445
+ 461 9727
= 9728 9710
imp 9729 89
all 9730
imp 9731 89
spec 9724 69 3455
+ 142 4012
* 605 70
+ 127 9735
= 9734 9736
spec 9730 70 3455
= 9728 1
* 4778 5
+ 142 9740
* 612 127
* 9742 17
+ 461 9743
= 9744 1
+ 461 4778
= 9746 1
= 8295 1
+ 127 7693
* 9742 5
+ 142 9750
= 9751 1
* 17 605
* 1 9753
+ 9754 127
* 612 163
+ 142 9756
= 1 9757
= 9757 1
+ 127 9754
spec 6335 9754 6336
= 9757 143
= 9756 1
* 605 1464
* 612 6462
= 9765 1
* 1 4778
* 5 9742
= 9768 59
* 1 612
= 3173 9770
spec 66 605 3455
spec 9771 17 9772
refl 9767
law 9774
subst 9769 4778 9753 9773 9775
* 4764 17
* 940 1
* 5 3173
= 9778 9779
spec 85 605 4761
spec 9780 17 9781
* 1639 17
* 4806 127
= 9784 1143
spec 9771 1 9772
refl 9783
law 9787
subst 9785 1639 4764 9786 9788
= 1 9784
* 8326 1
* 780 59
= 9791 9792
all 9793
spec 86 605 3455
spec 9794 1 9795
spec 4809 17 9796
subst 9790 9783 9764 9797 9788
subst 9766 9783 9777 9789 9798
subst 9766 9777 9767 9782 9799
subst 9766 9767 9754 9776 9800
= 9756 3173
refl 9735
law 9803
subst 9802 70 1464 6476 9804
subst 9763 9764 9754 9801 9805
refl 9736
law 9807
subst 9762 9735 9754 9806 9808
subst 9759 9760 9755 9761 9809
subst 9758 9736 9755 9810 9808
= 9751 143
= 9750 1
* 9753 1
* 127 612
* 9815 5
= 9816 1
* 17 4764
* 127 940
= 9819 1
* 1464 605
spec 7882 605 7883
* 163 612
= 9823 9770
refl 4207
law 9825
subst 9824 70 1464 6476 9826
= 1 9823
spec 7894 605 7897
subst 9828 4207 9818 9829 9826
subst 9820 4207 9821 9827 9830
subst 9820 9821 9754 9822 9831
* 17 1639
* 127 4806
= 9834 350
refl 9833
law 9836
subst 9835 1639 4764 9786 9837
* 9815 1
* 127 3173
= 9839 9840
spec 7895 605 7896
spec 9841 1 9842
subst 9817 9833 9818 9838 9843
subst 9817 9818 9754 9832 9844
= 9750 64
refl 7693
law 9847
subst 9846 4778 9753 9773 9848
subst 9813 9814 9754 9845 9849
refl 9749
law 9851
subst 9812 7693 9754 9850 9852
subst 9752 9760 9755 9761 9853
subst 9752 9755 9736 9811 9854
+ 142 64
= 8295 9856
= 1 9742
refl 4778
law 9859
subst 9858 4778 461 3455 9860
refl 1958
law 9862
subst 9857 461 4778 9861 9863
subst 9748 9749 9736 9855 9864
subst 9747 1958 9736 9865 3455
+ 461 1464
= 9744 9867
refl 9741
law 9869
subst 9868 4778 461 3455 9870
subst 9745 1957 9736 9866 9871
* 5 9753
+ 9873 142
= 1 9744
+ 142 9873
spec 6533 9873 6534
= 9744 1429
= 9743 1
* 9753 5
* 9815 17
= 9881 1
* 17 1022
* 17 612
* 127 9884
= 9885 1
* 4757 605
= 7873 7902
all 7894
spec 86 5 3455
spec 9889 17 9890
spec 9888 605 9891
* 445 612
= 9893 9770
refl 4753
law 9895
subst 9894 69 4757 7353 9896
= 1 9893
= 1320 7823
spec 7895 5 7896
spec 9899 605 9900
subst 9898 4753 9883 9901 9896
subst 9886 4753 9887 9897 9902
subst 9886 9887 9873 9892 9903
* 17 4795
* 612 17
* 127 9906
= 9907 350
spec 9771 5 9772
refl 9905
law 9910
subst 9908 4795 1022 9909 9911
spec 9841 5 9842
subst 9882 9905 9883 9912 9913
subst 9882 9883 9873 9904 9914
= 9743 1464
refl 9740
law 9917
subst 9916 4778 9753 9773 9918
subst 9879 9880 9873 9915 9919
subst 9878 9740 9873 9920 9870
subst 9745 9876 9874 9877 9921
subst 9875 9741 9874 9922 9870
= 9728 1429
= 9727 1
* 612 2210
= 9926 1
* 17 9742
= 9928 70
refl 4779
law 9930
subst 9929 4778 9753 9773 9931
* 1022 17
* 9884 1
* 17 3173
= 9934 9935
spec 9889 605 9890
spec 9936 17 9937
* 9906 127
= 9939 1143
refl 4796
law 9941
subst 9940 4795 1022 9909 9942
= 1 9939
* 9906 1
* 612 70
= 9945 9946
spec 9794 5 9795
spec 9947 17 9948
subst 9944 4796 4775 9949 9942
subst 9927 4796 9933 9943 9950
subst 9927 9933 4779 9938 9951
subst 9927 4779 9873 9932 9952
= 9727 3173
refl 4012
law 9955
subst 9954 69 4757 7353 9956
subst 9925 4775 9873 9953 9957
refl 9734
law 9959
subst 9924 4012 9873 9958 9960
subst 9739 9876 9874 9877 9961
subst 9739 9874 9741 9923 9962
subst 9739 9741 9736 9872 9963
mp 9737 9738 9964
intro 9965
mp 9732 9733 9966
intro 9967
mp 9726 3455 9968
intro 9969
gen 9970
mp 1961 3455 9971
intro 9972
dne 9973
mp 9717 3455 9974
intro 9975
gen 9976
mp 1964 3455 9977
intro 9978
dne 9979
mp 9709 3455 9980
intro 9981
gen 9982
mp 2013 3455 9983
intro 9984
dne 9985
intro 9986
intro 9987
gen 9988
gen 9989
gen 9990
gen 9991
mp 2020 9701 9992
intro 9993
spec 8301 1 3455
= 1990 1989
spec 8289 5 3455
+ 142 7686
= 1 9998
refl 1989
law 10000
subst 9999 1989 1990 3455 10001
mp 9996 9997 10002
intro 10003
mp 8291 9995 10004
intro 10005
mp 8303 3455 10006
intro 10007
gen 10008
mp 1993 3455 10009
intro 10010
dne 10011
mp 8294 3455 10012
intro 10013
gen 10014
mp 1996 3455 10015
intro 10016
dne 10017
intro 10018
gen 10019
gen 10020
gen 10021
mp 2010 9994 10022
intro 10023
= 9408 9702
imp 10025 89
all 10026
imp 10027 89
imp 10028 89
all 10029
imp 10030 89
= 9593 9710
imp 10032 89
all 10033
imp 10034 89
imp 10035 89
all 10036
imp 10037 89
+ 612 8326
= 10039 9719
imp 10040 89
all 10041
imp 10042 89
imp 10043 89
all 10044
imp 10045 89
* 813 5
+ 780 10047
+ 605 3422
= 10048 10049
imp 10050 89
all 10051
imp 10052 89
imp 10053 89
all 10054
imp 10055 89
* 780 148
+ 612 10057
= 10058 9719
imp 10059 89
all 10060
imp 10061 89
spec 10054 150 3455
* 612 150
+ 605 10064
* 612 25
+ 142 10066
= 10065 10067
spec 10060 25 3455
= 10058 1
+ 605 9742
+ 10071 4806
* 780 142
+ 612 10073
* 780 17
+ 10074 10075
= 10076 1
+ 461 9906
+ 10078 4806
+ 605 8794
+ 10080 10075
= 10081 1
+ 8306 9906
+ 605 10075
+ 10084 8794
= 10085 1
+ 9710 9906
+ 461 8326
+ 10088 8794
= 10089 1
+ 9884 142
+ 9770 10091
* 780 150
+ 461 10093
= 1 10094
= 10094 1
+ 9770 9884
+ 142 10097
* 127 780
+ 1097 10099
+ 461 10100
= 10101 1
+ 142 9884
+ 9770 10103
+ 461 10099
+ 1097 10105
+ 1097 1
= 10106 10107
spec 6533 9884 6534
refl 10104
law 10110
subst 10108 10103 10091 10109 10111
+ 461 10107
+ 1097 1429
= 10113 10114
+ 605 8
+ 5 1588
= 10116 10117
all 10118
spec 34 142 3455
spec 10119 9770 10120
spec 10115 9884 10121
subst 10102 10104 10092 10112 10122
= 10094 1429
= 10093 1
* 612 42
* 780 6310
= 10127 1
+ 3173 9906
+ 8326 8794
= 10130 1
+ 9770 9906
+ 1097 8794
= 10133 10107
* 1 780
= 3335 10135
spec 66 612 3455
spec 10136 17 10137
refl 10132
law 10139
subst 10134 9906 9884 10138 10140
+ 1 8794
= 10130 10142
spec 10136 1 10137
refl 10129
law 10145
subst 10143 3173 9770 10144 10146
subst 10131 10132 10097 10141 10147
* 780 8
+ 8326 3335
= 10149 10150
* 813 8
+ 10047 3422
= 10152 10153
all 10154
spec 74 612 3455
spec 10155 1 10156
spec 10151 17 10157
subst 10128 10129 10097 10148 10158
= 10093 3335
+ 1 127
= 128 10161
spec 15 17 3455
spec 10162 1 10163
refl 10066
law 10165
subst 10160 25 42 10164 10166
subst 10125 10126 10097 10159 10167
refl 10067
law 10169
subst 10124 10066 10097 10168 10170
subst 10096 10098 10092 10123 10171
subst 10095 10067 10092 10172 10170
+ 9770 142
+ 10174 9884
+ 1097 461
+ 10176 10099
= 10177 1
+ 10176 1
= 10179 10114
* 17 813
+ 10181 5
+ 10182 1
+ 10181 8
= 10183 10184
all 10185
spec 23 9770 3455
spec 10186 142 10187
spec 10180 9884 10188
subst 10178 10104 10092 10112 10189
+ 10174 9906
+ 10176 8794
= 10192 10179
refl 10191
law 10194
subst 10193 9906 9884 10138 10195
= 10089 10142
= 10088 1
+ 142 9770
spec 6533 9770 6534
= 10088 1429
refl 9710
law 10202
subst 10201 3173 9770 10144 10203
subst 10198 10199 10174 10200 10204
refl 10087
law 10206
subst 10197 9710 10174 10205 10207
subst 10090 10191 10175 10196 10208
subst 10090 10175 10092 10190 10209
subst 10090 10092 10067 10173 10210
= 10085 10142
refl 10083
law 10213
subst 10212 8306 9710 3455 10214
subst 10086 10087 10067 10211 10215
+ 9884 461
+ 940 10217
= 1 10085
+ 940 461
+ 10220 9884
* 17 780
+ 10222 605
+ 10223 10099
= 10224 1
+ 461 9884
+ 940 10226
+ 605 10099
+ 10222 10228
+ 10222 1
= 10229 10230
+ 1 605
= 1588 10232
spec 15 461 3455
spec 10233 9884 10234
refl 10227
law 10236
subst 10231 10226 10217 10235 10237
+ 10223 1
+ 10222 1588
= 10239 10240
* 127 813
+ 10242 5
+ 10243 1
+ 10242 8
= 10244 10245
all 10246
spec 23 940 3455
spec 10247 461 10248
spec 10241 9884 10249
subst 10225 10227 10218 10238 10250
+ 10220 9906
+ 10223 8794
= 10253 10239
refl 10252
law 10255
subst 10254 9906 9884 10138 10256
= 10084 1
+ 461 940
spec 10233 940 10234
= 10084 1588
spec 10136 5 10137
refl 8306
law 10263
subst 10261 4806 940 10262 10264
subst 10258 10259 10220 10260 10265
subst 10212 8306 10220 10266 10214
subst 10086 10252 10221 10257 10267
subst 10086 10221 10218 10251 10268
subst 10219 10083 10218 10269 10214
+ 10217 940
+ 10099 605
+ 10272 10222
= 10273 1
+ 9884 10220
+ 10099 10230
+ 10099 1
+ 10222 10277
= 10276 10278
* 142 813
+ 10280 8
+ 10280 1
+ 5 10282
= 10281 10283
all 10284
spec 34 9884 3455
spec 10285 940 10286
spec 10279 461 10287
+ 9884 10259
+ 605 10222
+ 10099 10290
= 10291 10277
refl 10289
law 10293
subst 10292 10259 10220 10260 10294
+ 10272 1
+ 10099 1588
= 10296 10297
+ 10280 5
+ 10299 1
= 10300 10281
all 10301
spec 23 9884 3455
spec 10302 461 10303
spec 10298 940 10304
subst 10274 10289 10275 10295 10305
subst 10274 10275 10218 10288 10306
+ 10217 4806
+ 10272 10075
= 10309 10296
refl 10308
law 10311
subst 10310 4806 940 10262 10312
+ 1 10075
= 10081 10314
= 10080 1
= 10080 1588
refl 10078
law 10318
subst 10317 9906 9884 10138 10319
subst 10316 10226 10217 10235 10320
refl 10079
law 10322
subst 10315 10078 10217 10321 10323
subst 10082 10308 10271 10313 10324
subst 10082 10271 10218 10307 10325
subst 10082 10218 10083 10270 10326
subst 10082 10083 10067 10216 10327
= 10076 10314
refl 10072
law 10330
subst 10329 10071 10078 3455 10331
subst 10077 10079 10067 10328 10332
+ 9815 605
+ 940 10334
= 1 10076
+ 10334 940
* 142 780
+ 10338 612
+ 10339 10222
= 10340 1
+ 940 605
+ 9815 10342
+ 10338 10230
+ 10338 1
+ 10222 10345
= 10344 10346
* 461 813
+ 10348 8
+ 10348 1
+ 5 10350
= 10349 10351
all 10352
spec 34 9815 3455
spec 10353 940 10354
spec 10347 605 10355
+ 605 940
+ 9815 10357
+ 612 10222
+ 10338 10359
= 10360 10345
+ 1 612
= 3128 10362
spec 15 605 3455
spec 10363 940 10364
refl 10358
law 10366
subst 10361 10357 10342 10365 10367
+ 10339 1
+ 10338 3128
= 10369 10370
+ 10348 5
+ 10372 1
= 10373 10349
all 10374
spec 23 9815 3455
spec 10375 605 10376
spec 10371 940 10377
subst 10341 10358 10343 10368 10378
subst 10341 10343 10335 10356 10379
+ 10334 4806
+ 10339 10075
= 10382 10369
refl 10381
law 10384
subst 10383 4806 940 10262 10385
= 10074 1
+ 605 9815
spec 10363 9815 10364
= 10074 3128
spec 10136 127 10137
refl 10071
law 10392
subst 10390 9742 9815 10391 10393
subst 10387 10388 10334 10389 10394
subst 10329 10071 10334 10395 10331
subst 10077 10381 10337 10386 10396
subst 10077 10337 10335 10380 10397
subst 10336 10072 10335 10398 10331
+ 940 9815
+ 605 10400
+ 10222 10338
+ 612 10402
= 10403 1
+ 940 10388
+ 612 10338
+ 10222 10406
= 10407 10230
refl 10405
law 10409
subst 10408 10388 10334 10389 10410
+ 612 10230
+ 10222 3128
= 10412 10413
+ 780 8
+ 5 3290
= 10415 10416
all 10417
spec 34 605 3455
spec 10418 940 10419
spec 10414 9815 10420
subst 10404 10405 10335 10411 10421
= 10058 3128
= 10057 1
* 612 6310
* 780 6315
= 10426 1
+ 4806 9742
+ 10075 10073
= 10429 1
+ 940 9742
+ 10222 10073
= 10432 10230
refl 10431
law 10434
subst 10433 9742 9815 10391 10435
+ 1 10073
= 10429 10437
refl 10428
law 10439
subst 10438 4806 940 10262 10440
subst 10430 10431 10400 10436 10441
* 780 25
+ 10075 3335
= 10443 10444
spec 10155 5 10156
spec 10445 127 10446
subst 10427 10428 10400 10442 10447
= 10057 3335
refl 10064
law 10450
subst 10449 150 6310 6370 10451
subst 10424 10425 10400 10448 10452
refl 10065
law 10454
subst 10423 10064 10400 10453 10455
subst 10070 10401 10335 10422 10456
subst 10070 10335 10072 10399 10457
subst 10070 10072 10067 10333 10458
mp 10068 10069 10459
intro 10460
mp 10062 10063 10461
intro 10462
mp 10056 3455 10463
intro 10464
gen 10465
mp 9713 3455 10466
intro 10467
dne 10468
mp 10046 3455 10469
intro 10470
gen 10471
mp 9716 3455 10472
intro 10473
dne 10474
mp 10038 3455 10475
intro 10476
gen 10477
mp 1961 3455 10478
intro 10479
dne 10480
mp 10031 3455 10481
intro 10482
gen 10483
mp 1964 3455 10484
intro 10485
dne 10486
intro 10487
intro 10488
gen 10489
gen 10490
gen 10491
gen 10492
mp 1987 10024 10493
intro 10494
+ 127 161
= 1513 10496
imp 10497 89
all 10498
imp 10499 89
= 1513 161
imp 10501 89
all 10502
imp 10503 89
= 1368 6484
imp 10505 89
all 10506
imp 10507 89
= 1368 142
imp 10509 89
all 10510
imp 10511 89
imp 10508 10512
imp 1372 10513
= 1639 18
imp 10515 89
all 10516
imp 10517 89
imp 10518 5714
imp 1682 10519
all 10520
spec 1942 127 3455
spec 10521 17 10522
spec 10514 163 10523
= 163 163
spec 10502 5 3455
refl 163
law 10527
mp 10525 10526 10528
intro 10529
mp 10504 10524 10530
= 350 1944
spec 10498 1 3455
= 1 10496
refl 1944
law 10535
subst 10534 1944 1945 3455 10536
+ 0 1988
= 1 10538
= 10538 1
+ 0 1143
spec 3 1143 3455
= 10538 2
refl 1945
law 10544
subst 10543 350 1143 7853 10545
subst 10540 10541 1143 10542 10546
subst 10539 1945 1143 10547 10545
subst 7052 1143 1945 10548 7853
subst 7052 1945 1944 10537 10549
mp 10532 10533 10550
intro 10551
mp 10500 10531 10552
mp 2014 3455 10553
intro 10554
gen 10555
mp 1948 3455 10556
intro 10557
dne 10558
mp 354 3455 10559
intro 10560
gen 10561
mp 1951 3455 10562
intro 10563
dne 10564
intro 10565
gen 10566
gen 10567
mp 1955 10495 10568
intro 10569
+ 5 17
= 350 10571
imp 10572 89
all 10573
imp 10574 89
= 1513 18
imp 10576 89
all 10577
imp 10578 89
imp 10579 1517
imp 5708 10580
= 1368 18
imp 10582 89
all 10583
imp 10584 89
imp 10585 1372
imp 1476 10586
all 10587
spec 1937 17 3455
spec 10588 1 10589
spec 10581 5 10590
mp 1016 10591 3455
spec 6402 1 6403
subst 1517 8 13 10593 3455
mp 10575 10592 10594
intro 10595
intro 10596
gen 10597
gen 10598
gen 10599
mp 1943 10570 10600
intro 10601
+ 127 17
= 1513 10603
imp 10604 89
all 10605
= 1368 127
imp 10607 89
all 10608
imp 10609 89
+ 142 127
+ 10611 1
= 10612 142
imp 10613 89
all 10614
imp 10615 89
spec 102 142 3455
subst 1682 0 17 9290 10617
intro 10618
= 128 0
imp 10620 89
all 10621
imp 10622 89
spec 1845 17 3455
+ 127 142
+ 10625 1
+ 0 142
= 10626 10627
imp 10628 89
all 10629
imp 10630 89
+ 0 5
= 6542 10632
imp 10633 89
all 10634
imp 10635 89
= 143 0
imp 10637 89
all 10638
imp 10639 89
imp 10636 10640
+ 568 1
= 10642 18
imp 10643 89
all 10644
imp 10645 89
= 1429 17
imp 10647 89
all 10648
imp 10649 89
imp 10646 10650
all 10651
spec 181 17 3455
spec 10652 0 10653
spec 10641 127 10654
= 10612 10627
imp 10656 89
all 10657
imp 10658 89
= 10626 10611
imp 10660 89
all 10661
imp 10662 89
+ 142 461
+ 10664 1
+ 461 142
= 10665 10666
imp 10667 89
all 10668
imp 10669 89
+ 10666 1
= 10671 5
imp 10672 89
all 10673
imp 10674 89
= 10665 5
imp 10676 89
all 10677
imp 10678 89
imp 10675 10679
imp 10670 10680
+ 0 127
+ 461 605
+ 10683 1
= 10684 17
imp 10685 89
all 10686
imp 10687 89
= 10684 5
imp 10689 89
all 10690
imp 10691 89
imp 123 10692
imp 10688 10693
all 10694
+ 17 127
spec 140 10696 3455
spec 10695 10603 10697
spec 10681 10682 10698
= 10696 10603
= 10625 1
imp 10701 10679
spec 125 10696 3455
spec 10702 10603 10703
= 1 10611
spec 6335 17 6336
refl 10603
law 10707
subst 10705 10603 10696 10706 10708
mp 10700 10704 10709
mp 10663 10699 10710
= 143 10627
imp 10712 89
all 10713
imp 10714 89
= 10671 461
imp 10716 89
all 10717
imp 10718 89
imp 5764 10675
imp 10719 10720
+ 605 461
+ 10722 1
= 10723 17
imp 10724 89
all 10725
imp 10726 89
= 10723 5
imp 10728 89
all 10729
imp 10730 89
imp 123 10731
imp 10727 10732
all 10733
spec 140 10603 3455
spec 10734 127 10735
spec 10721 10682 10736
mp 10616 10737 3455
= 127 10682
imp 3926 5764
spec 125 127 3455
spec 10740 10682 10741
= 1 10627
spec 3 127 3455
refl 10682
law 10745
subst 10743 10682 127 10744 10746
mp 10739 10742 10747
mp 10715 10738 10748
mp 10659 10711 10749
mp 10631 10655 10750
mp 10623 10624 10751
mp 1318 10619 10752
intro 10753
= 8730 142
imp 10755 89
all 10756
imp 10757 89
= 10612 1956
imp 10759 89
all 10760
imp 10761 89
= 10671 4778
imp 10763 89
all 10764
imp 10765 89
+ 4778 1
= 10767 5
imp 10768 89
all 10769
imp 10770 89
imp 10771 10675
imp 10766 10772
spec 10734 1513 10735
spec 10773 127 10774
= 10603 1513
= 10611 1
imp 10777 10675
spec 125 10603 3455
spec 10778 1513 10779
= 1 1956
refl 1513
law 10782
subst 10781 1513 10603 3455 10783
mp 10776 10780 10784
mp 10762 10775 10785
= 8518 142
imp 10787 89
all 10788
imp 10789 89
= 8730 7686
imp 10791 89
all 10792
imp 10793 89
* 605 127
= 10767 10795
imp 10796 89
all 10797
imp 10798 89
+ 10795 1
= 10800 5
imp 10801 89
all 10802
imp 10803 89
imp 10804 10771
imp 10799 10805
+ 9742 1
= 10807 17
imp 10808 89
all 10809
imp 10810 89
= 10807 5
imp 10812 89
all 10813
imp 10814 89
imp 123 10815
imp 10811 10816
all 10817
spec 140 1513 3455
spec 10818 1988 10819
spec 10806 127 10820
= 1429 461
imp 10822 89
all 10823
imp 10824 89
= 1588 605
imp 10826 89
all 10827
imp 10828 89
= 10767 4795
imp 10830 89
all 10831
imp 10832 89
imp 123 10833
imp 10829 10834
= 3128 612
imp 10836 89
all 10837
imp 10838 89
+ 9906 1
= 10840 4806
imp 10841 89
all 10842
imp 10843 89
imp 123 10844
imp 10839 10845
all 10846
= 3290 127
imp 10848 89
all 10849
imp 10850 89
+ 10075 1
= 10852 163
imp 10853 89
all 10854
imp 10855 89
imp 123 10856
imp 10851 10857
all 10858
all 10859
spec 172 142 3455
spec 10860 142 10861
spec 10847 1 10862
spec 10835 5 10863
spec 107 142 3455
mp 10825 10864 10865
imp 384 376
spec 221 5 3455
spec 10867 1 10868
mp 215 10869 3455
mp 219 10866 10870
mp 10794 10821 10871
= 1988 127
= 7686 1
imp 10874 10804
spec 125 1988 3455
spec 10875 127 10876
mp 10873 10877 3455
mp 10790 10872 10878
mp 10758 10786 10879
mp 10616 10754 10880
mp 10610 3455 10881
intro 10882
= 1639 142
imp 10884 89
all 10885
imp 10886 89
spec 10885 1 3455
= 8287 10611
+ 1 4795
= 10890 5505
= 4795 142
imp 10891 10892
+ 1 9906
= 10894 13
= 9906 5
imp 10895 10896
all 10897
spec 46 1368 3455
spec 10898 127 10899
spec 10893 142 10900
= 9408 1
+ 7686 1368
+ 10795 4795
= 10904 1
* 461 25
* 605 150
= 10907 1
= 10907 1639
refl 10906
law 10910
subst 10909 25 5 3455 10911
subst 10908 1956 10611 3455 10912
= 1 10907
* 605 128
+ 10795 1639
= 10915 10916
* 612 8
+ 4806 3173
= 10918 10919
all 10920
spec 74 461 3455
spec 10921 17 10922
spec 10917 1 10923
subst 10914 10906 10903 10924 10911
subst 10905 10906 10611 10913 10925
= 9408 10890
= 1 10795
refl 7686
law 10929
subst 10928 7686 142 3455 10930
refl 8287
law 10932
subst 10927 142 7686 10931 10933
subst 10902 10903 10611 10926 10934
mp 10889 10901 10935
mp 10607 10888 10936
intro 10937
mp 10887 3455 10938
intro 10939
gen 10940
mp 122 3455 10941
intro 10942
dne 10943
mp 10610 3455 10944
intro 10945
mp 215 10883 10946
intro 10947
dne 10948
mp 10610 3455 10949
intro 10950
gen 10951
mp 10606 3455 10952
intro 10953
dne 10954
mp 5708 3455 10955
intro 10956
gen 10957
mp 353 3455 10958
intro 10959
dne 10960
intro 10961
intro 10962
gen 10963
gen 10964
gen 10965
mp 1938 10602 10966
intro 10967
mp 1913 3455 3455
intro 10969
intro 10970
mp 1915 3455 10971
intro 10972
dne 10973
mp 380 3455 3455
intro 10975
intro 10976
mp 1912 10974 10977
intro 10978
dne 10979
mp 380 3455 10980
mp 1915 3455 9459
intro 10982
dne 10983
mp 509 3455 10984
imp 590 509
imp 465 10986
all 10987
imp 10988 89
imp 7365 10989
imp 10990 89
imp 10991 89
imp 7485 10992
mp 10991 3455 3455
intro 10994
intro 10995
mp 10993 3455 10996
intro 10997
dne 10998
mp 10988 3455 3455
intro 11000
intro 11001
mp 10990 10999 11002
intro 11003
dne 11004
spec 10987 1 11005
mp 590 11006 3455
mp 509 11007 3455
intro 11008
intro 11009
gen 11010
mp 1919 10985 11011
intro 11012
mp 1922 10981 11013
intro 11014
intro 11015
gen 11016
gen 11017
gen 11018
mp 1929 10968 11019
intro 11020
imp 1884 89
all 11022
imp 11023 89
imp 8511 89
all 11025
imp 11026 89
spec 11025 1 3455
imp 2055 8511
imp 2096 8541
all 11030
imp 8633 8567
all 11032
all 11033
spec 1888 127 3455
spec 11034 17 11035
spec 11031 5 11036
spec 11029 1 11037
mp 1861 11038 3455
mp 1884 11028 11039
intro 11040
mp 11027 3455 11041
intro 11042
gen 11043
mp 1863 3455 11044
intro 11045
dne 11046
mp 11024 3455 11047
intro 11048
gen 11049
mp 1866 9193 11050
intro 11051
dne 11052
mp 1905 3455 11053
intro 11054
= 5 5
imp 206 11056
+ 59 17
= 11058 17
imp 11059 89
all 11060
imp 11061 89
imp 11062 89
imp 201 11063
imp 11064 89
imp 341 11065
imp 11066 89
imp 11057 11067
imp 11068 89
spec 1903 5 3455
intro 6432
mp 11057 3455 11071
mp 11066 11072 9259
intro 11073
mp 11069 11070 11074
intro 11075
mp 1905 3455 11076
intro 11077
mp 207 11055 11078
intro 11079
dne 11080
gen 11081
gen 11082
mp 1907 11021 11083
intro 11084
mp 1872 3455 9294
mp 516 3455 9287
spec 1875 5 3455
mp 1860 3455 8648
intro 11089
dne 11090
mp 1858 11088 11091
intro 11092
mp 1877 11087 11093
intro 11094
intro 11095
mp 1881 11086 11096
intro 11097
intro 11098
gen 11099
gen 11100
gen 11101
gen 11102
mp 1889 11085 11103
intro 11104
spec 434 1 3455
mp 341 11106 3455
imp 8419 89
all 11108
imp 11109 89
imp 8432 89
all 11111
imp 11112 89
subst 1719 5 208 3455 6432
= 7 183
imp 11115 89
all 11116
imp 11117 89
+ 1831 5
= 11119 142
imp 11120 89
all 11121
imp 11122 89
imp 11123 89
imp 11118 11124
imp 11125 89
imp 11126 89
all 11127
spec 412 1 3455
spec 411 17 11129
+ 5476 1
= 11131 461
imp 11132 89
imp 8050 11133
imp 11134 89
imp 11135 89
all 11136
imp 11137 89
imp 11138 89
all 11139
imp 11140 89
= 7 653
imp 11142 89
all 11143
imp 11144 89
+ 658 1
= 11146 605
imp 11147 89
imp 11145 11148
imp 11149 89
imp 11150 89
all 11151
imp 11152 89
imp 11153 89
all 11154
imp 11155 89
spec 11154 1 3455
imp 676 11121
imp 11158 89
spec 11136 5 3455
mp 676 3455 3455
mp 11120 11161 3455
intro 11162
mp 11159 11160 11163
intro 11164
mp 11138 11157 11165
intro 11166
mp 11156 3455 11167
intro 11168
gen 11169
mp 11122 3455 11170
intro 11171
dne 11172
intro 11173
mp 11123 3455 3455
intro 11175
intro 11176
mp 11125 3455 11177
intro 11178
dne 11179
mp 11123 11174 11180
intro 11181
mp 11118 3455 3455
intro 11183
intro 11184
mp 11125 3455 11185
intro 11186
dne 11187
mp 11118 11182 11188
intro 11189
mp 11126 11190 3455
mp 11141 3455 11191
intro 11192
gen 11193
mp 11128 11130 11194
intro 11195
dne 11196
subst 11113 208 5 11114 11197
mp 11110 3455 11198
intro 11199
gen 11200
mp 211 11107 11201
intro 11202
dne 11203
intro 11204
gen 11205
gen 11206
mp 1870 11105 11207
intro 11208
mp 102 3455 7798
spec 92 1 3455
mp 92 3455 11211
intro 3455
intro 11213
gen 11214
mp 1849 11212 11215
intro 11216
mp 1852 11210 11217
intro 11218
gen 11219
mp 1856 11209 11220
intro 11221
spec 229 1 3455
spec 228 0 11223
mp 1844 11224 3455
mp 112 11225 9187
intro 11226
gen 11227
mp 1846 11222 11228
intro 11229
imp 6784 89
= 127 661
imp 11232 89
imp 4206 11233
imp 11234 89
imp 11235 89
all 11236
imp 11237 89
s 6909
= 7 11239
imp 11240 89
all 11241
imp 11242 89
* 1 11239
+ 11244 5
= 127 11245
imp 11246 89
all 11247
imp 11248 89
imp 11249 89
imp 11243 11250
imp 11251 89
imp 11252 89
all 11253
= 461 285
imp 11255 89
all 11256
imp 11257 89
imp 11258 89
imp 283 11259
imp 11260 89
imp 11261 89
all 11262
imp 11263 89
all 11264
spec 432 5 3455
spec 11265 1 11266
spec 430 127 11267
= 142 6896
imp 11269 89
imp 3518 11270
imp 11271 89
imp 11272 89
all 11273
imp 11274 89
spec 11273 1 3455
= 142 266
imp 11277 89
all 11278
imp 11279 89
imp 11280 89
imp 264 11281
imp 11282 89
= 605 285
imp 11284 89
all 11285
imp 11286 89
imp 11287 89
imp 283 11288
imp 11289 89
= 605 304
imp 11291 89
all 11292
imp 11293 89
imp 11294 89
imp 302 11295
imp 11296 89
imp 11290 11297
imp 1265 11298
all 11299
all 11300
= 184 1270
imp 11302 89
all 11303
imp 11304 89
+ 1275 17
= 142 11306
imp 11307 89
all 11308
imp 11309 89
imp 11310 89
imp 11305 11311
imp 11312 89
imp 11313 89
imp 11301 11314
imp 11315 89
imp 11316 89
imp 11283 11317
imp 11318 89
imp 11319 89
all 11320
imp 11321 89
spec 4204 17 3455
* 51 17
s 11324
= 258 11325
imp 11326 89
all 11327
imp 11328 89
* 1 11325
+ 11330 51
= 127 11331
imp 11332 89
all 11333
imp 11334 89
imp 11335 89
imp 11329 11336
imp 11337 89
* 296 142
s 11339
= 295 11340
imp 11341 89
all 11342
imp 11343 89
* 1 11340
+ 11345 293
= 461 11346
imp 11347 89
all 11348
imp 11349 89
imp 11350 89
imp 11344 11351
imp 11352 89
imp 837 11353
imp 1096 11354
all 11355
all 11356
imp 11357 11253
imp 11358 89
imp 11359 89
imp 11338 11360
imp 11361 89
spec 11320 5 3455
mp 11338 3455 3455
= 755 2540
imp 11365 89
all 11366
imp 11367 89
= 7 477
imp 11369 89
all 11370
imp 11371 89
* 1 477
+ 11373 5
= 605 11374
imp 11375 89
all 11376
imp 11377 89
imp 11378 89
imp 11372 11379
imp 11380 89
+ 5477 1
* 7019 461
s 11383
= 11382 11384
imp 11385 89
all 11386
imp 11387 89
* 1 11384
+ 11389 5476
= 605 11390
imp 11391 89
all 11392
imp 11393 89
imp 11394 89
imp 11388 11395
imp 11396 89
imp 11381 11397
imp 11368 11398
* 296 605
s 11400
= 295 11401
imp 11402 89
all 11403
imp 11404 89
* 1 11401
+ 11406 293
= 612 11407
imp 11408 89
all 11409
imp 11410 89
imp 11411 89
imp 11405 11412
imp 11413 89
imp 621 11414
imp 6864 11415
all 11416
spec 11417 5 3455
spec 11399 1 11418
= 3128 1381
imp 11420 89
all 11421
imp 11422 89
= 3290 5
imp 11424 89
all 11425
imp 11426 89
imp 11427 8062
imp 8767 11428
= 652 17
imp 11430 89
all 11431
imp 11432 89
imp 123 8931
imp 11433 11434
all 11435
spec 140 6 3455
spec 11436 605 11437
spec 11429 863 11438
mp 1096 11439 3455
spec 117 605 3455
mp 11423 11440 11441
mp 6675 11419 11442
mp 837 11443 3455
intro 11444
intro 11445
gen 11446
gen 11447
mp 11357 3455 11448
mp 11252 11449 3455
intro 11450
mp 11359 11364 11451
intro 11452
mp 11362 11363 11453
intro 11454
mp 11322 11323 11455
intro 11456
mp 4206 3455 11457
+ 1117 1
* 6679 17
s 11460
= 11459 11461
imp 11462 89
all 11463
imp 11464 89
* 1 11461
+ 11466 1116
= 127 11467
imp 11468 89
all 11469
imp 11470 89
imp 11471 89
imp 11465 11472
imp 11473 89
= 652 11461
imp 11475 89
all 11476
imp 11477 89
+ 11466 142
= 127 11479
imp 11480 89
all 11481
imp 11482 89
imp 11483 89
imp 11478 11484
imp 11485 89
* 6792 127
s 11487
= 2388 11488
imp 11489 89
all 11490
imp 11491 89
* 1 11488
+ 11493 461
= 142 11494
imp 11495 89
all 11496
imp 11497 89
imp 11498 89
imp 11492 11499
imp 11500 89
= 7 11488
imp 11502 89
all 11503
imp 11504 89
+ 11493 5
= 142 11506
imp 11507 89
all 11508
imp 11509 89
imp 11510 89
imp 11505 11511
imp 11512 89
imp 11513 3926
imp 11501 11514
* 6868 142
s 11516
= 184 11517
imp 11518 89
all 11519
imp 11520 89
* 1 11517
+ 11522 17
= 461 11523
imp 11524 89
all 11525
imp 11526 89
imp 11527 89
imp 11521 11528
imp 11529 89
= 7 11517
imp 11531 89
all 11532
imp 11533 89
+ 11522 5
= 461 11535
imp 11536 89
all 11537
imp 11538 89
imp 11539 89
imp 11534 11540
imp 11541 89
imp 11542 119
imp 11530 11543
all 11544
= 184 477
imp 11546 89
all 11547
imp 11548 89
+ 11373 17
= 605 11550
imp 11551 89
all 11552
imp 11553 89
imp 11554 89
imp 11549 11555
imp 11556 89
imp 11381 119
imp 11557 11558
all 11559
all 11560
= 612 555
imp 11562 89
all 11563
imp 11564 89
imp 11565 89
imp 553 11566
imp 11567 89
= 612 707
imp 11569 89
all 11570
imp 11571 89
imp 11572 89
imp 706 11573
imp 11574 89
imp 11575 119
imp 11568 11576
all 11577
all 11578
all 11579
spec 720 17 3455
spec 11580 5 11581
spec 11561 651 11582
spec 11545 127 11583
spec 11515 661 11584
mp 11486 11585 3455
= 2388 653
imp 11587 89
all 11588
imp 11589 89
= 3877 863
imp 11591 89
all 11592
imp 11593 89
* 863 127
s 11595
= 7 11596
imp 11597 89
all 11598
imp 11599 89
* 1 11596
+ 11601 5
= 142 11602
imp 11603 89
all 11604
imp 11605 89
imp 11606 89
imp 11600 11607
imp 11608 89
+ 1270 1
= 11610 11488
imp 11611 89
all 11612
imp 11613 89
+ 11493 1269
= 142 11615
imp 11616 89
all 11617
imp 11618 89
imp 11619 89
imp 11614 11620
imp 11621 89
imp 11609 11622
imp 11594 11623
imp 6675 11354
all 11625
spec 11626 142 3455
spec 11624 1 11627
spec 107 651 3455
mp 11590 11628 11629
mp 11252 11630 3455
mp 11474 11586 11631
mp 11232 11458 11632
intro 11633
mp 11235 11276 11634
intro 11635
mp 11275 3455 11636
intro 11637
gen 11638
mp 11254 11268 11639
intro 11640
dne 11641
intro 11642
mp 1080 3455 3455
intro 11644
intro 11645
mp 1806 3455 11646
intro 11647
dne 11648
mp 1080 11643 11649
intro 11650
mp 870 3455 3455
intro 11652
intro 11653
mp 1806 3455 11654
intro 11655
dne 11656
mp 870 11651 11657
intro 11658
mp 1807 3455 3455
intro 11660
intro 11661
mp 1809 3455 11662
intro 11663
dne 11664
mp 1807 11659 11665
intro 11666
mp 273 3455 3455
intro 11668
intro 11669
mp 1809 3455 11670
intro 11671
dne 11672
mp 273 11667 11673
intro 11674
mp 1810 11675 3455
mp 11238 3455 11676
intro 11677
gen 11678
mp 1812 3455 11679
intro 11680
dne 11681
mp 11231 3455 11682
intro 11683
gen 11684
mp 1815 3455 11685
intro 11686
dne 11687
intro 11688
gen 11689
gen 11690
mp 1841 11230 11691
intro 11692
= 5 51
= 17 51
= 652 11325
imp 11696 89
all 11697
imp 11698 89
+ 11330 142
= 127 11700
imp 11701 89
all 11702
imp 11703 89
imp 11704 89
imp 11699 11705
imp 11706 89
= 7 11325
imp 11708 89
all 11709
imp 11710 89
+ 11330 5
= 127 11712
imp 11713 89
all 11714
imp 11715 89
imp 11716 89
imp 11711 11717
imp 11718 89
imp 11719 8713
imp 11707 11720
* 51 127
s 11722
= 184 11723
imp 11724 89
all 11725
imp 11726 89
* 1 11723
+ 11728 17
= 142 11729
imp 11730 89
all 11731
imp 11732 89
imp 11733 89
imp 11727 11734
imp 11735 89
= 7 11723
imp 11737 89
all 11738
imp 11739 89
+ 11728 5
= 142 11741
imp 11742 89
all 11743
imp 11744 89
imp 11745 89
imp 11740 11746
imp 11747 89
imp 11748 119
imp 11736 11749
all 11750
= 605 555
imp 11752 89
all 11753
imp 11754 89
imp 11755 89
imp 553 11756
imp 11757 89
= 605 707
imp 11759 89
all 11760
imp 11761 89
imp 11762 89
imp 706 11763
imp 11764 89
imp 11765 119
imp 11758 11766
all 11767
all 11768
all 11769
spec 720 5 3455
spec 11770 1 11771
spec 718 0 11772
spec 11751 17 11773
spec 11721 51 11774
mp 1052 11775 3455
mp 273 11776 3455
intro 11777
mp 1052 3455 3455
intro 11779
intro 11780
mp 1793 3455 11781
intro 11782
dne 11783
mp 1052 11778 11784
intro 11785
mp 315 3455 3455
intro 11787
intro 11788
mp 1793 3455 11789
intro 11790
dne 11791
mp 315 11786 11792
intro 11793
mp 1794 3455 3455
intro 11795
intro 11796
mp 1796 3455 11797
intro 11798
dne 11799
mp 1794 11794 11800
intro 11801
mp 1796 3455 11670
intro 11803
dne 11804
mp 273 11802 11805
intro 11806
mp 1797 11807 3455
mp 11695 3455 11808
intro 11809
gen 11810
mp 1799 3455 11811
intro 11812
dne 11813
mp 11694 3455 11814
intro 11815
gen 11816
mp 1802 3455 11817
intro 11818
dne 11819
intro 11820
gen 11821
mp 1805 11693 11822
intro 11823
= 51 1
imp 11825 89
imp 1782 11826
spec 204 51 3455
spec 11827 1 11828
mp 1782 3455 3455
intro 11830
intro 11831
mp 1788 3455 11832
intro 11833
dne 11834
mp 1782 11829 11835
subst 1783 1 51 3455 6769
mp 11825 11836 11837
intro 11838
spec 1777 1 3455
mp 1776 11840 3455
mp 1065 11839 11841
intro 11842
intro 11843
gen 11844
mp 1792 11824 11845
intro 11846
spec 1771 1 3455
spec 1770 51 11848
mp 1776 11849 3455
mp 97 11850 7505
intro 11851
gen 11852
mp 1778 11847 11853
intro 11854
imp 376 2097
imp 136 11856
spec 229 5 3455
spec 11857 1 11858
imp 207 136
imp 1016 11860
spec 1761 5 3455
spec 11861 1 11862
mp 1012 11863 3455
mp 207 11864 3455
mp 123 11859 11865
spec 1761 1 3455
spec 1760 5 11867
mp 380 11868 3455
mp 4929 11869 3455
mp 219 11866 11870
mp 119 3455 11871
intro 11872
subst 119 0 5 7792 3455
intro 11874
= 48 17
imp 11876 89
all 11877
imp 11878 89
spec 1767 5 3455
subst 509 1 0 3455 3455
mp 11879 11880 11881
mp 1500 11875 11882
subst 1783 1 5 11883 6769
mp 119 3455 11884
intro 11885
mp 207 11873 11886
intro 11887
dne 11888
mp 119 3455 11889
intro 11890
subst 2097 0 1 9255 3455
intro 11892
spec 1767 1 3455
subst 380 5 0 3455 3455
mp 1766 11894 11895
mp 206 11893 11896
mp 119 3455 11897
intro 11898
mp 4929 11891 11899
intro 11900
dne 11901
intro 11902
intro 11903
gen 11904
gen 11905
mp 1772 11855 11906
intro 11907
spec 49 1 3455
= 1 8665
refl 48
law 11911
subst 11910 48 5 3455 11912
subst 2097 48 0 11909 11913
mp 1500 3455 11914
intro 11915
gen 11916
mp 1765 3455 11917
intro 11918
dne 11919
intro 11920
gen 11921
mp 1768 11908 11922
intro 11923
= 8412 17
imp 11925 89
all 11926
imp 11927 89
= 128 163
imp 11929 89
all 11930
imp 11931 89
= 143 161
imp 11933 89
all 11934
imp 11935 89
= 162 5
imp 11937 89
all 11938
imp 11939 89
imp 11940 725
imp 11936 11941
imp 123 5764
imp 10650 11943
all 11944
spec 140 17 3455
spec 11945 70 11946
spec 11942 5 11947
= 143 1988
imp 11949 89
all 11950
imp 11951 89
imp 341 11952
spec 371 17 3455
spec 11953 1 11954
mp 341 11955 9192
mp 11932 11948 11956
imp 9666 11940
spec 125 70 3455
spec 11958 5 11959
mp 1009 11960 3455
mp 11928 11957 11961
intro 11962
= 163 350
subst 11964 1 0 3455 7473
subst 9666 8452 0 8468 11965
subst 2097 70 0 11966 9679
mp 1500 3455 11967
intro 11968
mp 207 11963 11969
mp 132 3455 11970
intro 11971
gen 11972
mp 1011 3455 11973
intro 11974
dne 11975
intro 11976
intro 11977
gen 11978
gen 11979
mp 1762 11924 11980
intro 11981
mp 1752 3455 5110
intro 11983
dne 11984
mp 1749 11985 3455
mp 206 3455 11986
intro 11987
imp 1309 1673
imp 11989 89
imp 11990 89
all 11991
imp 11992 89
imp 1638 1518
imp 1512 11994
imp 11995 89
imp 11993 11996
imp 11997 89
imp 11998 89
imp 1657 11999
imp 12000 89
imp 12001 89
imp 1501 12002
imp 12003 89
imp 12004 89
all 12005
imp 12006 89
imp 12007 206
imp 7365 89
imp 2798 206
all 12010
imp 1567 12011
spec 1711 5 3455
spec 12012 17 12013
mp 12009 12014 3455
spec 12008 1 12015
mp 1748 3455 3455
intro 12017
intro 12018
mp 1752 3455 12019
intro 12020
dne 12021
mp 1725 12022 3455
mp 1747 12016 12023
mp 206 3455 12024
intro 12025
mp 1749 11988 12026
intro 12027
dne 12028
intro 12029
gen 12030
intro 12031
gen 12032
gen 12033
mp 1758 11982 12034
intro 12035
imp 1499 1553
imp 1318 1553
imp 277 1200
all 12039
all 12040
imp 12041 1053
imp 12042 89
imp 12043 89
imp 273 12044
imp 12045 89
imp 12046 89
all 12047
imp 12048 89
imp 12049 89
all 12050
imp 12051 89
= 1143 127
imp 12053 89
imp 12052 12054
imp 12055 89
imp 12056 89
all 12057
imp 12058 89
imp 2014 89
imp 1319 12060
imp 1512 12061
imp 12062 89
imp 12059 12063
imp 12064 89
imp 12065 89
imp 12038 12066
imp 12067 89
imp 12068 89
imp 12037 12069
imp 12070 89
imp 1433 1553
imp 1435 1553
imp 277 1350
all 12074
all 12075
imp 12076 1053
imp 12077 89
imp 12078 89
imp 273 12079
imp 12080 89
imp 12081 89
all 12082
imp 12083 89
imp 12084 89
all 12085
imp 12086 89
imp 12087 1728
imp 12088 89
imp 12089 89
all 12090
imp 12091 89
imp 1472 1373
imp 1333 12093
imp 12094 89
imp 12092 12095
imp 12096 89
imp 12097 89
imp 12073 12098
imp 12099 89
imp 12100 89
imp 12072 12101
imp 12102 89
imp 12103 1318
imp 1488 12104
imp 3132 1594
imp 3541 1594
imp 2536 3149
all 12108
all 12109
imp 12110 3507
imp 12111 89
imp 12112 89
imp 273 12113
imp 12114 89
imp 12115 89
all 12116
imp 12117 89
imp 12118 89
all 12119
imp 12120 89
= 1143 605
imp 12122 89
imp 12121 12123
imp 12124 89
imp 12125 89
all 12126
imp 12127 89
= 3173 127
imp 12129 89
all 12130
imp 12131 89
imp 12132 89
imp 7739 12133
imp 3172 12134
imp 12135 89
imp 12128 12136
imp 12137 89
imp 12138 89
imp 12107 12139
imp 12140 89
imp 12141 89
imp 12106 12142
imp 12143 89
imp 3541 1500
= 64 605
imp 12146 89
imp 3163 12147
imp 12148 89
imp 12149 89
all 12150
imp 12151 89
imp 7739 3178
imp 3172 12153
imp 12154 89
imp 12152 12155
imp 12156 89
imp 12157 89
imp 12145 12158
imp 12159 89
imp 12160 89
imp 3133 12161
imp 12162 89
imp 12163 8735
imp 12144 12164
all 12165
all 12166
imp 3294 1435
imp 3543 1435
imp 1377 3311
all 12170
all 12171
imp 12172 1397
imp 12173 89
imp 12174 89
imp 273 12175
imp 12176 89
imp 12177 89
all 12178
imp 12179 89
imp 12180 89
all 12181
imp 12182 89
= 1143 612
imp 12184 89
imp 12183 12185
imp 12186 89
imp 12187 89
all 12188
imp 12189 89
= 3335 127
imp 12191 89
all 12192
imp 12193 89
imp 12194 89
imp 3599 12195
imp 3334 12196
imp 12197 89
imp 12190 12198
imp 12199 89
imp 12200 89
imp 12169 12201
imp 12202 89
imp 12203 89
imp 12168 12204
imp 12205 89
imp 3543 1500
imp 3325 3589
imp 12208 89
imp 12209 89
all 12210
imp 12211 89
imp 3599 3340
imp 3334 12213
imp 12214 89
imp 12212 12215
imp 12216 89
imp 12217 89
imp 12207 12218
imp 12219 89
imp 12220 89
imp 3295 12221
imp 12222 89
imp 12223 1695
imp 12206 12224
all 12225
all 12226
all 12227
imp 3381 1435
imp 1377 3398
all 12230
all 12231
imp 12232 1397
imp 12233 89
imp 12234 89
imp 273 12235
imp 12236 89
imp 12237 89
all 12238
imp 12239 89
imp 12240 89
all 12241
imp 12242 89
imp 12243 1628
imp 12244 89
imp 12245 89
all 12246
imp 12247 89
imp 3756 89
imp 1638 12249
imp 3421 12250
imp 12251 89
imp 12248 12252
imp 12253 89
imp 12254 89
imp 1595 12255
imp 12256 89
imp 12257 89
imp 12229 12258
imp 12259 89
imp 3412 1673
imp 12261 89
imp 12262 89
all 12263
imp 12264 89
imp 1638 3427
imp 3421 12266
imp 12267 89
imp 12265 12268
imp 12269 89
imp 12270 89
imp 1657 12271
imp 12272 89
imp 12273 89
imp 3382 12274
imp 12275 89
imp 12276 1695
imp 12260 12277
all 12278
all 12279
all 12280
all 12281
spec 1702 127 3455
spec 12282 17 12283
spec 12228 5 12284
spec 12167 1 12285
spec 1698 0 12286
spec 12105 17 12287
mp 1529 12288 3455
mp 12037 3455 9249
mp 12038 3455 9249
imp 277 1112
all 12292
all 12293
imp 12294 316
imp 12295 89
imp 12296 89
imp 273 12297
imp 12298 89
imp 12299 89
all 12300
imp 12301 89
imp 12302 89
all 12303
imp 12304 89
= 11324 17
imp 12306 89
imp 12305 12307
imp 12308 89
spec 12057 51 3455
spec 938 127 3455
mp 12305 3455 12311
spec 56 17 3455
mp 12306 12312 12313
intro 12314
mp 12309 12310 12315
intro 12316
mp 12059 3455 12317
mp 12062 12318 11214
intro 12319
mp 12065 12291 12320
intro 12321
mp 12068 12290 12322
intro 12323
mp 12071 12289 12324
mp 1500 3455 12325
intro 12326
gen 12327
mp 1706 3455 12328
intro 12329
dne 12330
intro 12331
gen 12332
intro 12333
gen 12334
gen 12335
mp 1712 12036 12336
intro 12337
imp 1592 89
imp 3490 3926
imp 5764 12340
spec 229 127 3455
spec 12341 5 12342
imp 1626 2190
all 12344
imp 12345 1414
imp 1414 12345
imp 12347 89
imp 12346 12348
imp 1671 1672
all 12350
imp 4921 12146
all 12352
imp 12121 3120
all 12354
imp 12355 8975
imp 8975 12355
imp 12357 89
imp 12356 12358
imp 12359 89
imp 3178 12360
imp 12353 12361
imp 7739 12362
imp 3172 12363
imp 3325 3588
all 12365
imp 2501 3311
all 12367
all 12368
imp 12369 3576
imp 12370 89
imp 12371 89
imp 273 12372
imp 12373 89
imp 12374 89
all 12375
imp 12376 89
imp 12377 89
all 12378
imp 12379 89
imp 12380 3282
all 12381
imp 12382 7161
imp 7161 12382
imp 12384 89
imp 12383 12385
imp 12386 89
imp 3340 12387
imp 12366 12388
imp 3599 12389
imp 3334 12390
all 12391
imp 3412 1365
all 12393
imp 2646 3398
all 12395
all 12396
imp 12397 5403
imp 12398 89
imp 12399 89
imp 273 12400
imp 12401 89
imp 12402 89
all 12403
imp 12404 89
imp 12405 89
all 12406
imp 12407 89
imp 12408 590
all 12409
= 3128 17
imp 12411 89
all 12412
imp 12413 89
imp 12410 12414
imp 12414 12410
imp 12416 89
imp 12415 12417
imp 12418 89
imp 3427 12419
imp 12394 12420
imp 1319 12421
imp 3421 12422
all 12423
all 12424
imp 1096 3560
all 12426
all 12427
imp 12428 1131
imp 12429 89
imp 12430 89
imp 273 12431
imp 12432 89
imp 12433 89
all 12434
imp 12435 89
imp 12436 89
all 12437
imp 12438 89
imp 12439 1365
all 12440
imp 1377 3560
all 12442
all 12443
imp 12444 1397
imp 12445 89
imp 12446 89
imp 273 12447
imp 12448 89
imp 12449 89
all 12450
imp 12451 89
imp 12452 89
all 12453
imp 12454 89
imp 12455 590
all 12456
imp 12457 1414
imp 1414 12457
imp 12459 89
imp 12458 12460
imp 12461 89
imp 3605 12462
imp 12441 12463
imp 1319 12464
imp 3598 12465
all 12466
all 12467
all 12468
spec 1427 461 3455
spec 12469 127 12470
spec 12425 142 12471
spec 12392 5 12472
spec 12364 1 12473
= 3128 5
imp 12475 89
all 12476
imp 12477 89
imp 12478 89
imp 12479 8752
spec 251 461 3455
spec 12480 51 12481
mp 12339 12482 3455
mp 1637 12474 12483
mp 1638 12484 3455
imp 3541 1318
imp 4921 12147
imp 12487 89
imp 12488 89
all 12489
imp 12490 89
imp 12491 12155
imp 12492 89
imp 12493 89
imp 12486 12494
imp 12495 89
imp 12496 89
imp 4906 12497
imp 12498 89
imp 12499 12353
imp 12223 12366
all 12501
imp 3438 12394
all 12503
all 12504
spec 1534 461 3455
spec 12505 142 12506
spec 12502 5 12507
spec 12500 1 12508
mp 1694 12509 3455
mp 12351 12485 12510
imp 12499 12154
imp 12223 12214
all 12513
imp 3438 3429
all 12515
all 12516
spec 1539 461 3455
spec 12517 142 12518
spec 12514 5 12519
spec 12512 1 12520
mp 1694 12521 3455
mp 1637 12522 12483
mp 1638 12523 3455
mp 1683 12511 12524
mp 12346 3455 3455
intro 12526
intro 12527
mp 12349 12525 12528
intro 12529
dne 12530
imp 12121 12147
imp 12532 89
imp 12533 89
all 12534
imp 12535 89
imp 12536 12155
imp 12537 89
imp 12538 89
imp 12107 12539
imp 12540 89
imp 12541 89
imp 12106 12542
imp 12543 89
imp 12544 12355
imp 3325 3282
all 12546
imp 12223 12547
all 12548
imp 3412 590
all 12550
imp 3438 12551
all 12552
all 12553
spec 1546 461 3455
spec 12554 142 12555
spec 12549 127 12556
spec 12545 17 12557
mp 1655 12558 3455
mp 12345 12531 12559
mp 1414 12343 12560
imp 1671 2190
all 12562
imp 12563 7959
imp 7959 12563
imp 12565 89
imp 12564 12566
imp 1626 1627
all 12568
imp 12121 12146
all 12570
imp 4921 3120
all 12572
imp 12573 8971
imp 8971 12573
imp 12575 89
imp 12574 12576
imp 12577 89
imp 3178 12578
imp 12571 12579
imp 7739 12580
imp 3172 12581
imp 12183 3282
all 12583
imp 12584 1414
imp 1414 12584
imp 12586 89
imp 12585 12587
imp 12588 89
imp 3340 12589
imp 12366 12590
imp 3599 12591
imp 3334 12592
all 12593
imp 2536 3398
all 12595
all 12596
imp 12597 3507
imp 12598 89
imp 12599 89
imp 273 12600
imp 12601 89
imp 12602 89
all 12603
imp 12604 89
imp 12605 89
all 12606
imp 12607 89
imp 12608 590
all 12609
imp 12610 10650
imp 10650 12610
imp 12612 89
imp 12611 12613
imp 12614 89
imp 3427 12615
imp 12394 12616
imp 1319 12617
imp 3421 12618
all 12619
all 12620
spec 12469 5 12470
spec 12621 142 12622
spec 12594 127 12623
spec 12582 17 12624
mp 1637 12625 12483
mp 1638 12626 3455
imp 12544 12571
spec 12502 127 12507
spec 12628 17 12629
mp 1655 12630 3455
mp 12569 12627 12631
imp 12544 12154
spec 12514 127 12519
spec 12633 17 12634
mp 1655 12635 3455
mp 1637 12636 12483
mp 1638 12637 3455
mp 1644 12632 12638
mp 12564 3455 3455
intro 12640
intro 12641
mp 12567 12639 12642
intro 12643
dne 12644
imp 12499 12573
spec 12549 5 12556
spec 12646 1 12647
mp 1694 12648 3455
mp 12563 12645 12649
mp 7959 12561 12650
mp 1695 3455 12651
intro 12652
imp 4921 1556
imp 12654 89
imp 12655 89
all 12656
imp 12657 89
imp 12658 4888
imp 12659 89
imp 12660 89
imp 5158 12661
imp 12662 89
imp 12663 89
imp 4906 12664
imp 12665 89
imp 12666 1318
imp 3325 1556
imp 12668 89
imp 12669 89
all 12670
imp 12671 89
imp 1566 3340
imp 3334 12673
imp 12674 89
imp 12672 12675
imp 12676 89
imp 12677 89
imp 1554 12678
imp 12679 89
imp 12680 89
imp 3295 12681
imp 12682 89
imp 12683 1500
all 12684
spec 1581 461 3455
spec 12685 5 12686
spec 12667 1 12687
imp 206 1318
= 1464 5
imp 12690 89
imp 4921 12691
imp 12692 89
imp 12693 89
all 12694
imp 12695 89
= 3173 17
imp 12697 89
all 12698
imp 12699 89
imp 12700 89
imp 207 12701
imp 3172 12702
imp 12703 89
imp 12696 12704
imp 12705 89
imp 12706 89
imp 12689 12707
imp 12708 89
imp 12709 89
imp 4906 12710
imp 12711 89
subst 12712 142 0 3455 3455
mp 4874 12688 12713
subst 1719 5 0 12714 6432
imp 1553 1435
imp 7791 89
imp 1626 12717
imp 12718 89
imp 12719 89
all 12720
imp 12721 89
imp 1566 1644
imp 1637 12723
imp 12724 89
imp 12722 12725
imp 12726 89
imp 12727 89
imp 12716 12728
imp 12729 89
imp 12730 89
imp 1593 12731
imp 12732 89
imp 1553 1594
imp 12121 1556
imp 12735 89
imp 12736 89
all 12737
imp 12738 89
imp 12739 4888
imp 12740 89
imp 12741 89
imp 12734 12742
imp 12743 89
imp 12744 89
imp 12106 12745
imp 12746 89
imp 12747 1594
spec 12685 127 12686
spec 12748 17 12749
imp 206 1594
= 6437 5
imp 12752 89
imp 12121 12753
imp 12754 89
imp 12755 89
all 12756
imp 12757 89
= 3173 142
imp 12759 89
all 12760
imp 12761 89
imp 12762 89
imp 207 12763
imp 3172 12764
imp 12765 89
imp 12758 12766
imp 12767 89
imp 12768 89
imp 12751 12769
imp 12770 89
imp 12771 89
imp 12106 12772
imp 12773 89
subst 12774 142 0 3455 3455
mp 12733 12750 12775
subst 3926 0 5 12715 12776
mp 1695 3455 12777
intro 12778
mp 1638 12653 12779
intro 12780
dne 12781
mp 1695 3455 12782
intro 12783
imp 12499 4906
imp 12223 3295
all 12786
imp 3438 3382
all 12788
all 12789
spec 1586 461 3455
spec 12790 142 12791
spec 12787 5 12792
spec 12785 1 12793
mp 1694 12794 3455
mp 1592 12795 3455
subst 1719 5 0 12796 6432
imp 12544 12106
spec 12787 127 12792
spec 12798 17 12799
mp 1655 12800 3455
mp 1592 12801 3455
subst 3926 0 5 12797 12802
mp 1695 3455 12803
intro 12804
mp 12339 12784 12805
intro 12806
dne 12807
intro 12808
intro 12809
gen 12810
gen 12811
gen 12812
gen 12813
gen 12814
gen 12815
mp 1703 12338 12816
intro 12817
mp 1499 3455 3455
intro 12819
mp 1520 3455 3455
intro 12821
intro 12822
mp 1522 3455 12823
intro 12824
dne 12825
mp 1520 12820 12826
intro 12827
mp 1508 3455 3455
intro 12829
intro 12830
mp 1522 3455 12831
intro 12832
dne 12833
mp 1508 12828 12834
intro 12835
mp 1523 3455 3455
intro 12837
intro 12838
mp 1525 3455 12839
intro 12840
dne 12841
mp 1523 12836 12842
intro 12843
mp 1502 3455 3455
intro 12845
intro 12846
mp 1525 3455 12847
intro 12848
dne 12849
mp 1502 12844 12850
intro 12851
mp 1526 3455 3455
intro 12853
intro 12854
mp 1528 3455 12855
intro 12856
dne 12857
mp 1526 12852 12858
intro 12859
mp 1501 3455 3455
intro 12861
intro 12862
mp 1528 3455 12863
intro 12864
dne 12865
mp 1501 12860 12866
intro 12867
mp 1529 12868 3455
intro 12869
intro 12870
gen 12871
gen 12872
gen 12873
gen 12874
mp 1587 12818 12875
intro 12876
mp 1553 3455 8090
intro 12878
mp 1569 3455 3455
intro 12880
intro 12881
mp 1571 3455 12882
intro 12883
dne 12884
mp 1569 12879 12885
intro 12886
mp 1561 3455 3455
intro 12888
intro 12889
mp 1571 3455 12890
intro 12891
dne 12892
mp 1561 12887 12893
intro 12894
mp 1572 3455 3455
intro 12896
intro 12897
mp 1574 3455 12898
intro 12899
dne 12900
mp 1572 12895 12901
intro 12902
mp 1554 3455 3455
intro 12904
intro 12905
mp 1574 3455 12906
intro 12907
dne 12908
mp 1554 12903 12909
intro 12910
mp 1575 3455 3455
intro 12912
intro 12913
mp 1577 3455 12914
intro 12915
dne 12916
mp 1575 12911 12917
intro 12918
mp 1552 3455 3455
intro 12920
intro 12921
mp 1577 3455 12922
intro 12923
dne 12924
mp 1552 12919 12925
intro 12926
mp 1578 12927 3455
intro 12928
gen 12929
gen 12930
gen 12931
mp 1582 12877 12932
intro 12933
spec 588 5 3455
imp 1463 1465
imp 1655 12936
= 1464 605
imp 12938 89
imp 12121 12939
imp 12940 89
imp 12941 89
all 12942
imp 12943 89
imp 7739 12701
imp 3172 12945
imp 12946 89
imp 12944 12947
imp 12948 89
imp 12949 89
imp 12107 12950
imp 12951 89
imp 12952 89
imp 12106 12953
imp 12954 89
imp 1626 1672
imp 12955 12956
all 12957
imp 3294 1318
imp 3543 1318
imp 1265 3311
all 12961
all 12962
imp 12963 1452
imp 12964 89
imp 12965 89
imp 273 12966
imp 12967 89
imp 12968 89
all 12969
imp 12970 89
imp 12971 89
all 12972
imp 12973 89
= 1464 612
imp 12975 89
imp 12974 12976
imp 12977 89
imp 12978 89
all 12979
imp 12980 89
= 3335 17
imp 12982 89
all 12983
imp 12984 89
imp 12985 89
imp 3599 12986
imp 3334 12987
imp 12988 89
imp 12981 12989
imp 12990 89
imp 12991 89
imp 12960 12992
imp 12993 89
imp 12994 89
imp 12959 12995
imp 12996 89
imp 3163 12146
imp 12997 12998
all 12999
all 13000
imp 3381 1318
imp 1265 3398
all 13003
all 13004
imp 13005 1452
imp 13006 89
imp 13007 89
imp 273 13008
imp 13009 89
imp 13010 89
all 13011
imp 13012 89
imp 13013 89
all 13014
imp 13015 89
imp 13016 1466
imp 13017 89
imp 13018 89
all 13019
imp 13020 89
= 3422 17
imp 13022 89
all 13023
imp 13024 89
imp 13025 89
imp 1472 13026
imp 3421 13027
imp 13028 89
imp 13021 13029
imp 13030 89
imp 13031 89
imp 1436 13032
imp 13033 89
imp 13034 89
imp 13002 13035
imp 13036 89
imp 3325 1365
imp 13037 13038
all 13039
all 13040
all 13041
spec 1494 142 3455
spec 13042 127 13043
spec 13001 17 13044
spec 12958 5 13045
spec 12937 1 13046
mp 1488 13047 3455
mp 1309 13048 3455
mp 1365 12935 13049
intro 13050
intro 13051
gen 13052
intro 13053
gen 13054
gen 13055
gen 13056
gen 13057
mp 1547 12934 13058
intro 13059
mp 1512 3455 3455
mp 1319 13061 3455
intro 13062
mp 1520 13063 12826
intro 13064
mp 1508 13065 12834
intro 13066
mp 1523 13067 12842
intro 13068
mp 1502 13069 12850
intro 13070
mp 1526 13071 12858
intro 13072
mp 1501 13073 12866
intro 13074
mp 1529 13075 3455
intro 13076
intro 13077
intro 13078
gen 13079
gen 13080
gen 13081
gen 13082
mp 1540 13060 13083
intro 13084
intro 13049
gen 13086
intro 13087
gen 13088
gen 13089
gen 13090
gen 13091
mp 1535 13085 13092
intro 13093
= 4757 142
imp 1439 1284
imp 13096 89
imp 13097 89
imp 273 13098
imp 13099 89
imp 13100 89
all 13101
imp 13102 89
imp 13103 89
all 13104
imp 13105 89
imp 1615 5744
imp 13107 89
imp 13108 89
imp 273 13109
imp 13110 89
imp 13111 89
all 13112
imp 13113 89
imp 13114 89
all 13115
imp 13116 89
imp 1626 119
imp 13117 13118
imp 12110 2556
imp 13120 89
imp 13121 89
imp 273 13122
imp 13123 89
imp 13124 89
all 13125
imp 13126 89
imp 13127 89
all 13128
imp 13129 89
imp 12121 119
imp 13130 13131
all 13132
imp 3314 1167
imp 13134 89
imp 13135 89
imp 273 13136
imp 13137 89
imp 13138 89
all 13139
imp 13140 89
imp 13141 89
all 13142
imp 13143 89
imp 3325 119
imp 13144 13145
all 13146
all 13147
spec 1183 461 3455
spec 13148 127 13149
spec 13133 1 13150
spec 13119 5 13151
mp 1463 13152 3455
mp 13106 13153 3455
subst 1627 1 5 13154 3455
intro 13155
mp 1465 3455 3455
intro 13157
intro 13158
mp 1467 3455 13159
intro 13160
dne 13161
mp 1465 13156 13162
intro 13163
mp 1463 3455 3455
intro 13165
intro 13166
mp 1467 3455 13167
intro 13168
dne 13169
mp 1463 13164 13170
intro 13171
mp 1468 13172 3455
mp 13095 3455 13173
intro 13174
gen 13175
mp 1470 3455 13176
intro 13177
dne 13178
intro 13179
mp 1479 3455 3455
intro 13181
intro 13182
mp 1481 3455 13183
intro 13184
dne 13185
mp 1479 13180 13186
intro 13187
mp 1471 3455 3455
intro 13189
intro 13190
mp 1481 3455 13191
intro 13192
dne 13193
mp 1471 13188 13194
intro 13195
mp 1482 3455 3455
intro 13197
intro 13198
mp 1484 3455 13199
intro 13200
dne 13201
mp 1482 13196 13202
intro 13203
mp 1436 3455 3455
intro 13205
intro 13206
mp 1484 3455 13207
intro 13208
dne 13209
mp 1436 13204 13210
intro 13211
mp 1485 3455 3455
intro 13213
intro 13214
mp 1487 3455 13215
intro 13216
dne 13217
mp 1485 13212 13218
intro 13219
mp 1434 3455 3455
intro 13221
intro 13222
mp 1487 3455 13223
intro 13224
dne 13225
mp 1434 13220 13226
intro 13227
mp 1488 13228 3455
intro 13229
intro 13230
gen 13231
gen 13232
gen 13233
gen 13234
gen 13235
mp 1495 13094 13236
intro 13237
imp 1364 89
all 13239
imp 773 1612
all 13241
all 13242
imp 13243 851
imp 13244 89
imp 13245 89
imp 273 13246
imp 13247 89
imp 13248 89
all 13249
imp 13250 89
imp 13251 89
all 13252
imp 13253 89
imp 13254 89
all 13255
imp 13256 89
spec 1007 142 3455
spec 13257 5 13258
imp 2536 1612
all 13260
all 13261
imp 13262 3507
imp 13263 89
imp 13264 89
imp 273 13265
imp 13266 89
imp 13267 89
all 13268
imp 13269 89
imp 13270 89
all 13271
imp 13272 89
imp 13273 89
all 13274
imp 773 3149
all 13276
all 13277
imp 13278 851
imp 13279 89
imp 13280 89
imp 273 13281
imp 13282 89
imp 13283 89
all 13284
imp 13285 89
imp 13286 89
all 13287
imp 13288 89
imp 13289 89
all 13290
imp 13291 89
spec 1007 461 3455
spec 13292 142 13293
= 9934 461
imp 13295 89
all 13296
imp 13297 89
= 9934 2210
imp 13299 89
all 13300
imp 13301 89
* 10099 1
= 13303 163
imp 13304 89
all 13305
imp 13306 89
imp 13307 3339
imp 1319 13308
* 161 1
= 13310 1988
imp 13311 89
all 13312
imp 13313 89
imp 13314 1012
imp 1472 13315
all 13316
spec 1328 5 3455
spec 13317 605 13318
spec 13309 17 13319
subst 7790 4757 142 3455 7796
subst 5463 4757 0 7794 13321
mp 1594 3455 13322
intro 13323
mp 4929 13320 13324
= 13303 5
imp 13326 89
all 13327
imp 13328 89
subst 13329 142 4757 13321 3455
mp 13302 13325 13330
mp 12132 3455 13331
intro 13332
= 9934 5
imp 13334 89
all 13335
imp 13336 89
= 13303 17
imp 13338 89
all 13339
imp 13340 89
imp 1012 13329
imp 13341 13342
* 10280 1
= 13344 17
imp 13345 89
all 13346
imp 13347 89
= 13344 5
imp 13349 89
all 13350
imp 13351 89
imp 1012 13352
imp 13348 13353
all 13354
spec 1020 1022 3455
spec 13355 1 13356
spec 13343 142 13357
imp 6788 1612
all 13359
all 13360
s 10280
+ 13362 1
= 13363 6794
imp 13364 89
all 13365
imp 13366 89
+ 6799 10280
= 17 13368
imp 13369 89
all 13370
imp 13371 89
imp 13372 89
imp 13367 13373
imp 13374 89
imp 13375 89
imp 13361 13376
imp 13377 89
imp 13378 89
imp 273 13379
imp 13380 89
imp 13381 89
all 13382
imp 13383 89
imp 13384 89
all 13385
imp 13386 89
= 652 605
imp 13388 89
all 13389
imp 13390 89
= 2388 612
imp 13392 89
all 13393
imp 13394 89
imp 6864 3149
all 13396
all 13397
* 461 1334
s 13399
+ 13400 1
= 13401 6870
imp 13402 89
all 13403
imp 13404 89
+ 6875 13399
= 17 13406
imp 13407 89
all 13408
imp 13409 89
imp 13410 89
imp 13405 13411
imp 13412 89
imp 13413 89
imp 13398 13414
imp 13415 89
imp 13416 89
imp 273 13417
imp 13418 89
imp 13419 89
all 13420
imp 13421 89
imp 13422 89
all 13423
imp 13424 89
imp 2501 3149
all 13426
all 13427
imp 13428 3576
imp 13429 89
imp 13430 89
imp 273 13431
imp 13432 89
imp 13433 89
all 13434
imp 13435 89
imp 13436 89
all 13437
imp 13438 89
imp 13439 13329
imp 13425 13440
imp 13395 13441
= 3877 780
imp 13443 89
all 13444
imp 13445 89
= 184 2650
imp 13447 89
all 13448
imp 13449 89
imp 13450 3311
all 13451
all 13452
s 2540
* 13454 5
s 13455
= 652 13456
imp 13457 89
all 13458
imp 13459 89
* 1 13456
+ 13461 142
= 17 13462
imp 13463 89
all 13464
imp 13465 89
imp 13466 89
imp 13460 13467
imp 13468 89
imp 13469 89
imp 13453 13470
imp 13471 89
imp 13472 89
imp 273 13473
imp 13474 89
imp 13475 89
all 13476
imp 13477 89
imp 13478 89
all 13479
imp 13480 89
imp 2646 3311
all 13482
all 13483
imp 13484 5403
imp 13485 89
imp 13486 89
imp 273 13487
imp 13488 89
imp 13489 89
all 13490
imp 13491 89
imp 13492 89
all 13493
imp 13494 89
imp 13495 1012
imp 13481 13496
imp 13446 13497
all 13498
= 2368 127
imp 13500 89
all 13501
imp 13502 89
= 184 3065
imp 13504 89
all 13505
imp 13506 89
imp 13507 3398
all 13508
all 13509
s 2505
* 13511 5
s 13512
= 652 13513
imp 13514 89
all 13515
imp 13516 89
* 1 13513
+ 13518 142
= 17 13519
imp 13520 89
all 13521
imp 13522 89
imp 13523 89
imp 13517 13524
imp 13525 89
imp 13526 89
imp 13510 13527
imp 13528 89
imp 13529 89
imp 273 13530
imp 13531 89
imp 13532 89
all 13533
imp 13534 89
imp 13535 89
all 13536
imp 13537 89
imp 3412 1012
imp 13538 13539
imp 13503 13540
all 13541
all 13542
imp 1265 3560
all 13544
all 13545
imp 13546 1284
imp 13547 89
imp 13548 89
imp 273 13549
imp 13550 89
imp 13551 89
all 13552
imp 13553 89
imp 13554 89
all 13555
imp 13556 89
imp 12439 1012
imp 13557 13558
imp 147 13559
all 13560
all 13561
all 13562
spec 1316 605 3455
spec 13563 395 13564
spec 13543 461 13565
spec 13499 1022 13566
spec 13442 1 13567
= 1588 142
imp 13569 89
all 13570
imp 13571 89
imp 13572 89
spec 12480 127 12481
mp 13573 13574 3455
mp 13391 13568 13575
imp 1265 1612
all 13577
all 13578
imp 13579 1284
imp 13580 89
imp 13581 89
imp 273 13582
imp 13583 89
imp 13584 89
all 13585
imp 13586 89
imp 13587 89
all 13588
imp 13589 89
imp 1377 3149
all 13591
all 13592
imp 13593 1397
imp 13594 89
imp 13595 89
imp 273 13596
imp 13597 89
imp 13598 89
all 13599
imp 13600 89
imp 13601 89
all 13602
imp 13603 89
* 127 1334
s 13605
+ 13606 1
= 13607 6870
imp 13608 89
all 13609
imp 13610 89
+ 6875 13605
= 17 13612
imp 13613 89
all 13614
imp 13615 89
imp 13616 89
imp 13611 13617
imp 13618 89
imp 13619 89
imp 13398 13620
imp 13621 89
imp 13622 89
imp 273 13623
imp 13624 89
imp 13625 89
all 13626
imp 13627 89
imp 13628 89
all 13629
imp 13630 89
imp 13604 13631
imp 773 3311
all 13633
all 13634
imp 13635 851
imp 13636 89
imp 13637 89
imp 273 13638
imp 13639 89
imp 13640 89
all 13641
imp 13642 89
imp 13643 89
all 13644
imp 13645 89
imp 867 3311
all 13647
all 13648
* 127 1596
s 13650
+ 13651 1
= 13652 876
imp 13653 89
all 13654
imp 13655 89
+ 881 13650
= 17 13657
imp 13658 89
all 13659
imp 13660 89
imp 13661 89
imp 13656 13662
imp 13663 89
imp 13664 89
imp 13649 13665
imp 13666 89
imp 13667 89
imp 273 13668
imp 13669 89
imp 13670 89
all 13671
imp 13672 89
imp 13673 89
all 13674
imp 13675 89
imp 13646 13676
all 13677
spec 1002 605 3455
spec 13678 127 13679
spec 13632 5 13680
mp 13590 13681 3455
mp 13387 13576 13682
mp 13273 13683 3455
mp 13337 13358 13684
imp 13439 2190
spec 13686 1 3455
mp 13273 13687 3455
mp 465 13685 13688
mp 13298 13333 13689
intro 13690
imp 13604 1627
spec 13692 5 3455
mp 13590 13693 3455
mp 13095 13691 13694
mp 89 3455 13695
intro 13696
gen 13697
mp 13275 13294 13698
intro 13699
dne 13700
mp 89 3455 13701
intro 13702
gen 13703
mp 13240 13259 13704
intro 13705
dne 13706
intro 13707
dne 13708
intro 13709
mp 1415 3455 13710
imp 13579 1452
imp 13712 89
imp 13713 89
imp 273 13714
imp 13715 89
imp 13716 89
all 13717
imp 13718 89
imp 13719 89
all 13720
imp 13721 89
imp 13722 89
all 13723
spec 13292 17 13293
imp 1012 1517
imp 5708 13726
all 13727
spec 1020 5 3455
spec 13728 1 13729
spec 1018 142 13730
imp 13262 2556
imp 13732 89
imp 13733 89
imp 273 13734
imp 13735 89
imp 13736 89
all 13737
imp 13738 89
imp 13739 89
all 13740
imp 13741 89
= 3128 461
imp 13743 89
all 13744
imp 13745 89
imp 13428 2521
imp 13747 89
imp 13748 89
imp 273 13749
imp 13750 89
imp 13751 89
all 13752
imp 13753 89
imp 13754 89
all 13755
imp 13756 89
imp 13604 1016
imp 13757 13758
imp 13746 13759
= 3290 605
imp 13761 89
all 13762
imp 13763 89
imp 13484 2941
imp 13765 89
imp 13766 89
imp 273 13767
imp 13768 89
imp 13769 89
all 13770
imp 13771 89
imp 13772 89
all 13773
imp 13774 89
imp 2536 3311
all 13776
all 13777
imp 13778 3507
imp 13779 89
imp 13780 89
imp 273 13781
imp 13782 89
imp 13783 89
all 13784
imp 13785 89
imp 13786 89
all 13787
imp 13788 89
imp 13789 1012
imp 13775 13790
imp 13764 13791
all 13792
= 3377 127
imp 13794 89
all 13795
imp 13796 89
imp 3061 3398
all 13798
all 13799
imp 13800 3081
imp 13801 89
imp 13802 89
imp 273 13803
imp 13804 89
imp 13805 89
all 13806
imp 13807 89
imp 13808 89
all 13809
imp 13810 89
imp 13811 13539
imp 13797 13812
all 13813
all 13814
spec 13563 461 13564
spec 13815 127 13816
spec 13793 5 13817
spec 13760 1 13818
mp 13572 13819 3455
mp 13742 13820 3455
mp 13722 13821 3455
mp 1012 13731 13822
spec 463 17 3455
spec 13692 1 3455
mp 13722 13825 3455
mp 1465 13824 13826
intro 13827
mp 465 13823 13828
mp 9407 3455 13829
intro 13830
gen 13831
mp 13724 13725 13832
intro 13833
dne 13834
intro 13835
gen 13836
intro 13837
mp 1416 13711 13838
intro 13839
intro 13840
intro 13841
intro 13842
intro 13843
gen 13844
gen 13845
gen 13846
gen 13847
gen 13848
mp 1428 13238 13849
intro 13850
spec 352 1 3455
= 142 208
imp 13853 89
all 13854
spec 213 127 3455
mp 1472 13856 3455
= 163 17
* 163 208
= 13859 235
* 161 208
* 127 208
= 13861 13862
= 161 127
imp 13863 13864
* 1223 208
= 13866 236
= 1223 5
imp 13867 13868
all 13869
spec 244 163 3455
spec 13870 17 13871
spec 13865 1 13872
= 13310 350
* 161 461
= 13875 1
* 5233 17
= 13877 1
spec 6466 17 6467
subst 13878 161 2205 13879 3455
* 5 7321
= 1 13877
* 7621 17
= 13883 1
* 142 2200
= 13885 1
* 6462 142
* 2205 1
* 17 1513
= 13888 13889
spec 9889 127 9890
spec 13890 142 13891
= 13875 4787
spec 7838 5 7839
refl 7886
law 13895
subst 13893 163 6462 13894 13896
= 1 13875
* 142 70
= 13310 13899
spec 7862 5 7863
spec 13900 142 13901
subst 13898 7886 7877 13902 13896
subst 13886 7886 13887 13897 13903
subst 13886 13887 13881 13892 13904
* 142 7686
= 13906 1513
spec 6466 5 6467
refl 7903
law 13909
subst 13907 1988 7579 13908 13910
* 7621 1
* 142 1368
= 13912 13913
spec 7862 142 7863
spec 13914 5 13915
subst 13884 7903 7877 13911 13916
subst 13884 7877 13881 13905 13917
= 13877 1464
spec 6466 127 6467
refl 7821
law 13921
subst 13919 2082 7321 13920 13922
subst 13878 7874 13881 13918 13923
subst 13882 7821 13881 13924 13922
subst 13876 13887 13881 13892 13897
subst 13876 13881 7821 13925 13926
subst 13876 7821 2205 13880 13927
subst 13874 142 208 3455 13928
mp 13860 13873 13929
mp 13858 3455 13930
intro 13931
gen 13932
mp 13855 13857 13933
intro 13934
dne 13935
mp 1009 13852 13936
intro 13937
mp 354 3455 13938
intro 13939
gen 13940
mp 1323 3455 13941
intro 13942
dne 13943
intro 13944
intro 13945
gen 13946
gen 13947
gen 13948
mp 1329 13851 13949
intro 13950
spec 13292 1 13293
imp 1615 5916
imp 13953 89
imp 13954 89
imp 273 13955
imp 13956 89
imp 13957 89
all 13958
imp 13959 89
imp 13960 89
all 13961
imp 13962 89
s 10795
+ 13964 1
= 13965 1383
imp 13966 89
all 13967
imp 13968 89
+ 1388 10795
= 17 13970
imp 13971 89
all 13972
imp 13973 89
imp 13974 89
imp 13969 13975
imp 13976 89
imp 13977 89
imp 1615 13978
imp 13979 89
imp 13980 89
imp 273 13981
imp 13982 89
imp 13983 89
all 13984
imp 13985 89
imp 13986 89
all 13987
imp 13988 89
* 612 142
s 13990
+ 13991 1
= 13992 2542
imp 13993 89
all 13994
imp 13995 89
+ 2547 13990
= 17 13997
imp 13998 89
all 13999
imp 14000 89
imp 14001 89
imp 13996 14002
imp 14003 89
imp 14004 89
imp 12110 14005
imp 14006 89
imp 14007 89
imp 273 14008
imp 14009 89
imp 14010 89
all 14011
imp 14012 89
imp 14013 89
all 14014
imp 14015 89
imp 12121 7052
imp 14016 14017
imp 12369 2690
imp 14019 89
imp 14020 89
imp 273 14021
imp 14022 89
imp 14023 89
all 14024
imp 14025 89
imp 14026 89
all 14027
imp 14028 89
imp 12380 119
imp 14029 14030
all 14031
imp 3401 1167
imp 14033 89
imp 14034 89
imp 273 14035
imp 14036 89
imp 14037 89
all 14038
imp 14039 89
imp 14040 89
all 14041
imp 14042 89
imp 3412 119
imp 14043 14044
all 14045
all 14046
spec 1183 605 3455
spec 14047 142 14048
spec 14032 350 14049
spec 14018 17 14050
imp 604 3149
all 14052
all 14053
= 13992 5477
imp 14055 89
all 14056
imp 14057 89
+ 5482 13990
= 17 14059
imp 14060 89
all 14061
imp 14062 89
imp 14063 89
imp 14058 14064
imp 14065 89
imp 14066 89
imp 14054 14067
imp 14068 89
imp 14069 89
imp 273 14070
imp 14071 89
imp 14072 89
all 14073
imp 14074 89
imp 14075 89
all 14076
imp 14077 89
+ 1596 612
= 184 14079
imp 14080 89
all 14081
imp 14082 89
imp 14083 3149
all 14084
all 14085
s 9742
+ 14087 1
s 5791
* 14089 5
s 14090
= 14088 14091
imp 14092 89
all 14093
imp 14094 89
* 1 14091
+ 14096 9742
= 17 14097
imp 14098 89
all 14099
imp 14100 89
imp 14101 89
imp 14095 14102
imp 14103 89
imp 14104 89
imp 14086 14105
imp 14106 89
imp 14107 89
imp 273 14108
imp 14109 89
imp 14110 89
all 14111
imp 14112 89
imp 14113 89
all 14114
imp 14115 89
imp 3163 14116
imp 5932 3311
all 14118
all 14119
s 8794
+ 14121 1
= 14122 5938
imp 14123 89
all 14124
imp 14125 89
+ 5943 8794
= 17 14127
imp 14128 89
all 14129
imp 14130 89
imp 14131 89
imp 14126 14132
imp 14133 89
imp 14134 89
imp 14120 14135
imp 14136 89
imp 14137 89
imp 273 14138
imp 14139 89
imp 14140 89
all 14141
imp 14142 89
imp 14143 89
all 14144
imp 14145 89
imp 13646 14146
all 14147
= 3877 2542
imp 14149 89
all 14150
imp 14151 89
+ 2547 605
= 17 14153
imp 14154 89
all 14155
imp 14156 89
imp 14157 89
imp 14152 14158
imp 14159 89
imp 14160 89
imp 13262 14161
imp 14162 89
imp 14163 89
imp 273 14164
imp 14165 89
imp 14166 89
all 14167
imp 14168 89
imp 14169 89
all 14170
imp 14171 89
imp 773 3398
all 14173
all 14174
imp 14175 851
imp 14176 89
imp 14177 89
imp 273 14178
imp 14179 89
imp 14180 89
all 14181
imp 14182 89
imp 14183 89
all 14184
imp 14185 89
+ 2389 605
= 184 14187
imp 14188 89
all 14189
imp 14190 89
imp 14191 3398
all 14192
all 14193
+ 1596 142
s 14195
* 14196 5
s 14197
= 1225 14198
imp 14199 89
all 14200
imp 14201 89
* 1 14198
+ 14203 1223
= 17 14204
imp 14205 89
all 14206
imp 14207 89
imp 14208 89
imp 14202 14209
imp 14210 89
imp 14211 89
imp 14194 14212
imp 14213 89
imp 14214 89
imp 273 14215
imp 14216 89
imp 14217 89
all 14218
imp 14219 89
imp 14220 89
all 14221
imp 14222 89
imp 14186 14223
all 14224
all 14225
imp 13439 14226
imp 773 3560
all 14228
all 14229
imp 14230 851
imp 14231 89
imp 14232 89
imp 273 14233
imp 14234 89
imp 14235 89
all 14236
imp 14237 89
imp 14238 89
all 14239
imp 14240 89
imp 1219 3560
all 14242
all 14243
imp 14244 1243
imp 14245 89
imp 14246 89
imp 273 14247
imp 14248 89
imp 14249 89
all 14250
imp 14251 89
imp 14252 89
all 14253
imp 14254 89
imp 14241 14255
all 14256
all 14257
imp 13646 14258
all 14259
spec 1260 605 3455
spec 14260 461 14261
spec 14227 127 14262
mp 14172 14263 3455
spec 14148 5 14264
spec 14117 1 14265
mp 13254 14266 3455
subst 14078 568 142 3455 14267
mp 13989 14051 14268
mp 13963 14269 3455
= 350 350
= 1513 1988
imp 14272 89
spec 14273 1 3455
mp 14271 14274 7056
intro 14275
subst 1372 350 17 14270 14276
mp 2014 3455 14277
intro 14278
gen 14279
mp 13256 13952 14280
intro 14281
dne 14282
mp 354 3455 14283
intro 14284
gen 14285
mp 146 3455 14286
intro 14287
dne 14288
intro 14289
intro 14290
intro 14291
gen 14292
gen 14293
gen 14294
gen 14295
gen 14296
mp 1317 13951 14297
intro 14298
imp 867 1200
all 14300
all 14301
imp 14302 1081
imp 14303 89
imp 14304 89
imp 273 14305
imp 14306 89
imp 14307 89
all 14308
imp 14309 89
imp 14310 89
all 14311
imp 14312 89
imp 6022 1200
all 14314
all 14315
= 1225 6029
imp 14317 89
all 14318
imp 14319 89
+ 6034 1223
= 17 14321
imp 14322 89
all 14323
imp 14324 89
imp 14325 89
imp 14320 14326
imp 14327 89
imp 14328 89
imp 14316 14329
imp 14330 89
imp 14331 89
imp 273 14332
imp 14333 89
imp 14334 89
all 14335
imp 14336 89
imp 14337 89
all 14338
imp 14339 89
imp 14313 14340
all 14341
imp 1256 14342
all 14343
imp 12294 1053
imp 14345 89
imp 14346 89
imp 273 14347
imp 14348 89
imp 14349 89
all 14350
imp 14351 89
imp 14352 89
all 14353
imp 14354 89
imp 6063 1112
all 14356
all 14357
s 2082
+ 14359 1
= 14360 6070
imp 14361 89
all 14362
imp 14363 89
+ 6075 2082
= 17 14365
imp 14366 89
all 14367
imp 14368 89
imp 14369 89
imp 14364 14370
imp 14371 89
imp 14372 89
imp 14358 14373
imp 14374 89
imp 14375 89
imp 273 14376
imp 14377 89
imp 14378 89
all 14379
imp 14380 89
imp 14381 89
all 14382
imp 14383 89
imp 14355 14384
all 14385
ind 1256
+ 780 0
= 184 14388
imp 14389 89
all 14390
imp 14391 89
imp 14392 1200
all 14393
all 14394
+ 605 0
s 14396
* 14397 5
s 14398
= 755 14399
imp 14400 89
all 14401
imp 14402 89
* 1 14399
+ 14404 127
= 17 14405
imp 14406 89
all 14407
imp 14408 89
imp 14409 89
imp 14403 14410
imp 14411 89
imp 14412 89
imp 14395 14413
imp 14414 89
imp 14415 89
imp 273 14416
imp 14417 89
imp 14418 89
all 14419
imp 14420 89
imp 14421 89
all 14422
imp 14423 89
= 1 69
imp 12052 1065
spec 1067 127 3455
spec 14426 1 14427
mp 14355 14428 3455
subst 1783 1 51 14429 6769
spec 53 5 3455
subst 7993 51 1 14430 14431
refl 59
law 14433
subst 14425 59 5 14432 14434
imp 604 1200
all 14436
all 14437
imp 14438 5985
imp 14439 89
imp 14440 89
imp 273 14441
imp 14442 89
imp 14443 89
all 14444
imp 14445 89
imp 14446 89
all 14447
imp 14448 89
= 1 8463
refl 6135
law 14451
subst 14450 6135 17 6137 14452
subst 14449 17 6135 14453 3455
subst 14424 5 59 14435 14454
intro 14455
gen 14456
mp 14386 14387 14457
= 5 4787
imp 14459 89
imp 1364 14460
imp 14461 89
imp 14462 89
all 14463
imp 6675 1350
all 14465
all 14466
imp 14467 6719
imp 14468 89
imp 14469 89
imp 273 14470
imp 14471 89
imp 14472 89
all 14473
imp 14474 89
imp 14475 89
all 14476
imp 14477 89
= 5 4764
imp 14479 89
imp 13722 14480
imp 14481 89
imp 14482 89
all 14483
imp 14484 89
imp 14478 14485
imp 867 1612
all 14487
all 14488
imp 14489 1081
imp 14490 89
imp 14491 89
imp 273 14492
imp 14493 89
imp 14494 89
all 14495
imp 14496 89
imp 14497 89
all 14498
imp 14499 89
= 5 9770
imp 14501 89
imp 3163 14502
imp 14503 89
imp 14504 89
all 14505
imp 14506 89
imp 14500 14507
all 14508
spec 1153 142 3455
spec 14509 5 14510
spec 14486 1 14511
mp 14313 14512 3455
+ 813 1381
= 184 14514
imp 14515 89
all 14516
imp 14517 89
imp 14518 1350
all 14519
all 14520
* 605 142
s 14522
+ 14523 1
+ 612 653
s 14525
* 14526 5
s 14527
= 14524 14528
imp 14529 89
all 14530
imp 14531 89
* 1 14528
+ 14533 14522
= 17 14534
imp 14535 89
all 14536
imp 14537 89
imp 14538 89
imp 14532 14539
imp 14540 89
imp 14541 89
imp 14521 14542
imp 14543 89
imp 14544 89
imp 273 14545
imp 14546 89
imp 14547 89
all 14548
imp 14549 89
imp 14550 89
all 14551
imp 14552 89
+ 1334 2540
= 184 14554
imp 14555 89
all 14556
imp 14557 89
imp 14558 1612
all 14559
all 14560
s 6018
* 14562 5
s 14563
= 755 14564
imp 14565 89
all 14566
imp 14567 89
* 1 14564
+ 14569 127
= 17 14570
imp 14571 89
all 14572
imp 14573 89
imp 14574 89
imp 14568 14575
imp 14576 89
imp 14577 89
imp 14561 14578
imp 14579 89
imp 14580 89
imp 273 14581
imp 14582 89
imp 14583 89
all 14584
imp 14585 89
imp 14586 89
all 14587
imp 14588 89
* 350 461
* 1988 605
= 14591 1
* 127 4787
* 142 1022
= 14594 1513
subst 1719 5 4787 3455 6432
refl 14593
law 14597
subst 14595 4787 5 14596 14598
* 1 973
= 1 14594
= 14594 1
* 1143 461
spec 7847 461 7848
= 14591 4764
refl 14590
law 14606
subst 14605 350 1143 7853 14607
= 1 14591
spec 7859 461 7864
subst 14609 14590 14593 14610 14607
subst 14602 14590 14603 14608 14611
subst 14602 14603 14600 14604 14612
subst 14601 14593 14600 14613 14598
subst 14592 14603 14600 14604 14608
subst 14592 14600 14593 14614 14615
subst 14592 14593 163 14599 14616
imp 604 1612
all 14618
all 14619
* 13990 813
s 14621
+ 14622 1
= 14623 5477
imp 14624 89
all 14625
imp 14626 89
+ 5482 14621
= 17 14628
imp 14629 89
all 14630
imp 14631 89
imp 14632 89
imp 14627 14633
imp 14634 89
imp 14635 89
imp 14620 14636
imp 14637 89
imp 14638 89
imp 273 14639
imp 14640 89
imp 14641 89
all 14642
imp 14643 89
imp 14644 89
all 14645
imp 14646 89
+ 461 395
= 1 14648
= 14648 1
+ 461 6318
= 14651 1
+ 51 2496
= 14653 328
refl 6383
law 14655
subst 14654 148 6315 6567 14656
+ 461 328
+ 51 1429
= 14658 14659
spec 10119 51 10120
spec 14660 17 14661
subst 14652 6383 6443 14657 14662
= 14648 1429
= 395 1
spec 10162 51 10163
= 1 6330
= 6330 1
s 8463
= 14669 208
refl 6410
law 14671
subst 14670 6135 17 6137 14672
addS 17 0
law 14674
subst 14668 6410 183 14673 14675
refl 6405
law 14677
subst 14667 6405 183 14676 14678
subst 14665 6405 6379 14666 14679
refl 6308
law 14681
subst 14664 183 6379 14680 14682
subst 14650 6380 6443 14663 14683
subst 14649 6308 6443 14684 14682
subst 6515 6443 6308 14685 6572
imp 6147 1350
all 14687
all 14688
= 13965 6154
imp 14690 89
all 14691
imp 14692 89
+ 6159 10795
= 17 14694
imp 14695 89
all 14696
imp 14697 89
imp 14698 89
imp 14693 14699
imp 14700 89
imp 14701 89
imp 14689 14702
imp 14703 89
imp 14704 89
imp 273 14705
imp 14706 89
imp 14707 89
all 14708
imp 14709 89
imp 14710 89
all 14711
imp 14712 89
imp 6263 1612
all 14714
all 14715
imp 14716 6282
imp 14717 89
imp 14718 89
imp 273 14719
imp 14720 89
imp 14721 89
all 14722
imp 14723 89
imp 14724 89
all 14725
imp 14726 89
s 5520
= 184 14728
imp 14729 89
all 14730
imp 14731 89
imp 14732 1612
all 14733
all 14734
s 10242
+ 14736 1
s 6188
* 14738 5
s 14739
= 14737 14740
imp 14741 89
all 14742
imp 14743 89
* 1 14740
+ 14745 10242
= 17 14746
imp 14747 89
all 14748
imp 14749 89
imp 14750 89
imp 14744 14751
imp 14752 89
imp 14753 89
imp 14735 14754
imp 14755 89
imp 14756 89
imp 273 14757
imp 14758 89
imp 14759 89
all 14760
imp 14761 89
imp 14762 89
all 14763
imp 14764 89
imp 14727 14765
imp 867 3149
all 14767
all 14768
= 13607 876
imp 14770 89
all 14771
imp 14772 89
+ 881 13605
= 17 14774
imp 14775 89
all 14776
imp 14777 89
imp 14778 89
imp 14773 14779
imp 14780 89
imp 14781 89
imp 14769 14782
imp 14783 89
imp 14784 89
imp 273 14785
imp 14786 89
imp 14787 89
all 14788
imp 14789 89
imp 14790 89
all 14791
imp 14792 89
imp 13289 14793
all 14794
spec 1002 461 3455
spec 14795 148 14796
spec 14766 350 14797
= 14088 6268
imp 14799 89
all 14800
imp 14801 89
+ 6273 9742
= 17 14803
imp 14804 89
all 14805
imp 14806 89
imp 14807 89
imp 14802 14808
imp 14809 89
imp 14810 89
imp 14716 14811
imp 14812 89
imp 14813 89
imp 273 14814
imp 14815 89
imp 14816 89
all 14817
imp 14818 89
imp 14819 89
all 14820
imp 14821 89
imp 13722 14822
spec 14823 1 3455
mp 1364 14824 3455
mp 14713 14798 14825
subst 14647 6180 6308 14686 14826
subst 14589 14590 163 14617 14827
intro 14828
mp 14459 3455 3455
intro 14830
intro 14831
mp 14461 3455 14832
intro 14833
dne 14834
mp 14459 14829 14835
intro 14836
mp 1364 3455 3455
intro 14838
intro 14839
mp 14461 3455 14840
intro 14841
dne 14842
mp 1364 14837 14843
intro 14844
mp 14462 14845 3455
mp 14553 3455 14846
intro 14847
gen 14848
mp 14464 14513 14849
intro 14850
dne 14851
intro 14852
gen 14853
intro 14854
gen 14855
mp 14344 14458 14856
intro 14857
gen 14858
gen 14859
gen 14860
mp 1261 14299 14861
intro 14862
imp 6675 1112
all 14864
all 14865
imp 14866 6695
imp 14867 89
imp 14868 89
imp 273 14869
imp 14870 89
imp 14871 89
all 14872
imp 14873 89
imp 14874 89
all 14875
imp 14876 89
imp 14866 6719
imp 14878 89
imp 14879 89
imp 273 14880
imp 14881 89
imp 14882 89
all 14883
imp 14884 89
imp 14885 89
all 14886
imp 14887 89
imp 14888 119
imp 14877 14889
all 14890
all 14891
imp 1182 14892
all 14893
imp 277 955
all 14895
all 14896
imp 14897 6749
imp 14898 89
imp 14899 89
imp 273 14900
imp 14901 89
imp 14902 89
all 14903
imp 14904 89
imp 14905 89
all 14906
imp 14907 89
imp 14897 1053
imp 14909 89
imp 14910 89
imp 273 14911
imp 14912 89
imp 14913 89
all 14914
imp 14915 89
imp 14916 89
all 14917
imp 14918 89
imp 14919 119
imp 14908 14920
all 14921
all 14922
ind 1182
imp 14355 1065
spec 1067 17 3455
spec 14925 1 14926
mp 14919 14927 3455
subst 1783 1 51 14928 6769
spec 14925 5 14926
mp 14908 14930 3455
subst 2097 51 1 14929 14931
intro 14932
intro 14933
gen 14934
gen 14935
mp 14923 14924 14936
= 17 6437
imp 14938 89
imp 5169 14939
imp 14940 89
imp 14941 89
all 14942
imp 6788 1200
all 14944
all 14945
imp 14946 6808
imp 14947 89
imp 14948 89
imp 273 14949
imp 14950 89
imp 14951 89
all 14952
imp 14953 89
imp 14954 89
all 14955
imp 14956 89
imp 1408 14460
imp 14958 89
imp 14959 89
all 14960
imp 14961 89
imp 14957 14962
imp 867 1350
all 14964
all 14965
imp 14966 1081
imp 14967 89
imp 14968 89
imp 273 14969
imp 14970 89
imp 14971 89
all 14972
imp 14973 89
imp 14974 89
all 14975
imp 14976 89
imp 1671 14480
imp 14978 89
imp 14979 89
all 14980
imp 14981 89
imp 14977 14982
all 14983
spec 1153 127 3455
spec 14984 17 14985
spec 14963 5 14986
mp 14877 14987 3455
= 17 4787
imp 14989 89
imp 1408 14990
imp 14991 89
imp 14992 89
all 14993
imp 14946 6849
imp 14995 89
imp 14996 89
imp 273 14997
imp 14998 89
imp 14999 89
all 15000
imp 15001 89
imp 15002 89
all 15003
imp 15004 89
imp 6864 1350
all 15006
all 15007
imp 15008 6884
imp 15009 89
imp 15010 89
imp 273 15011
imp 15012 89
imp 15013 89
all 15014
imp 15015 89
imp 15016 89
all 15017
imp 15018 89
imp 13273 14480
imp 15020 89
imp 15021 89
all 15022
imp 15023 89
imp 15019 15024
spec 14509 127 14510
spec 15025 5 15026
mp 15005 15027 3455
= 9753 1
mp 14989 3455 3455
intro 15030
intro 15031
mp 14991 3455 15032
intro 15033
dne 15034
subst 1871 17 4787 15035 6918
= 9753 4764
imp 1380 5744
imp 15038 89
imp 15039 89
imp 273 15040
imp 15041 89
imp 15042 89
all 15043
imp 15044 89
imp 15045 89
all 15046
imp 15047 89
imp 13262 6933
imp 15049 89
imp 15050 89
imp 273 15051
imp 15052 89
imp 15053 89
all 15054
imp 15055 89
imp 15056 89
all 15057
imp 15058 89
imp 13273 2097
imp 15059 15060
imp 13428 2690
imp 15062 89
imp 15063 89
imp 273 15064
imp 15065 89
imp 15066 89
all 15067
imp 15068 89
imp 15069 89
all 15070
imp 15071 89
imp 13439 119
imp 15072 15073
all 15074
spec 15075 5 3455
spec 15061 1 15076
= 127 909
imp 15078 89
imp 15048 15079
mp 15048 3455 3455
intro 15081
intro 15082
mp 15080 3455 15083
intro 15084
dne 15085
mp 15048 15077 15086
mp 1408 3455 3455
intro 15088
intro 15089
mp 14991 3455 15090
intro 15091
dne 15092
mp 1408 15087 15093
refl 909
law 15095
subst 15037 5 1 15094 15096
subst 15029 4787 17 15036 15097
mp 15078 3455 3455
intro 15099
intro 15100
mp 15080 3455 15101
intro 15102
dne 15103
subst 3926 909 17 15098 15104
mp 6908 3455 15105
intro 15106
gen 15107
mp 14994 15028 15108
intro 15109
dne 15110
mp 37 3455 15111
intro 15112
gen 15113
mp 14943 14988 15114
intro 15115
dne 15116
intro 15117
intro 15118
gen 15119
gen 15120
intro 15121
gen 15122
mp 14894 14937 15123
gen 15124
mp 1184 14863 15125
intro 15126
imp 14943 89
= 127 4787
imp 15129 89
imp 1408 15130
imp 15131 89
imp 15132 89
all 15133
imp 15134 89
= 142 4764
imp 15136 89
imp 13273 15137
imp 15138 89
imp 15139 89
all 15140
imp 15141 89
spec 15140 1 3455
= 605 1192
imp 15144 89
all 15145
imp 15146 89
imp 15147 89
imp 1191 15148
imp 15149 89
imp 11290 15150
imp 1265 15151
all 15152
all 15153
imp 15154 11314
imp 15155 89
imp 15156 89
imp 11283 15157
imp 15158 89
imp 15159 89
all 15160
imp 15161 89
spec 1406 17 3455
= 1099 11340
imp 15164 89
all 15165
imp 15166 89
+ 11345 1097
= 461 15168
imp 15169 89
all 15170
imp 15171 89
imp 15172 89
imp 15167 15173
imp 15174 89
imp 837 15175
imp 1096 15176
all 15177
all 15178
imp 15179 11253
imp 15180 89
imp 15181 89
imp 11338 15182
imp 15183 89
spec 15160 5 3455
= 1187 11384
imp 15186 89
all 15187
imp 15188 89
+ 11389 1185
= 605 15190
imp 15191 89
all 15192
imp 15193 89
imp 15194 89
imp 15189 15195
imp 15196 89
imp 11381 15197
imp 11368 15198
= 1337 11401
imp 15200 89
all 15201
imp 15202 89
+ 11406 1335
= 612 15204
imp 15205 89
all 15206
imp 15207 89
imp 15208 89
imp 15203 15209
imp 15210 89
imp 621 15211
imp 6864 15212
all 15213
spec 15214 5 3455
spec 15199 1 15215
mp 6675 15216 11442
mp 837 15217 3455
intro 15218
intro 15219
gen 15220
gen 15221
mp 15179 3455 15222
mp 11252 15223 3455
intro 15224
mp 15181 11364 15225
intro 15226
mp 15184 15185 15227
intro 15228
mp 15162 15163 15229
intro 15230
mp 1408 3455 15231
= 1024 11461
imp 15233 89
all 15234
imp 15235 89
+ 11466 1022
= 127 15237
imp 15238 89
all 15239
imp 15240 89
imp 15241 89
imp 15236 15242
imp 15243 89
spec 11515 4787 11584
mp 11486 15245 3455
= 942 11488
imp 15247 89
all 15248
imp 15249 89
+ 11493 940
= 142 15251
imp 15252 89
all 15253
imp 15254 89
imp 15255 89
imp 15250 15256
imp 15257 89
imp 11609 15258
imp 11594 15259
imp 6675 15176
all 15261
spec 15262 142 3455
spec 15260 1 15263
mp 11590 15264 11629
mp 11252 15265 3455
mp 15244 15246 15266
mp 15129 15232 15267
intro 15268
mp 15132 15143 15269
intro 15270
mp 15142 3455 15271
intro 15272
gen 15273
mp 11254 11268 15274
intro 15275
dne 15276
intro 15277
mp 1082 3455 11646
intro 15279
dne 15280
mp 1080 15278 15281
intro 15282
mp 972 3455 3455
intro 15284
intro 15285
mp 1082 3455 15286
intro 15287
dne 15288
mp 972 15283 15289
intro 15290
mp 1083 3455 3455
intro 15292
intro 15293
mp 1085 3455 15294
intro 15295
dne 15296
mp 1083 15291 15297
intro 15298
mp 1085 3455 11670
intro 15300
dne 15301
mp 273 15299 15302
intro 15303
mp 1086 15304 3455
mp 15135 3455 15305
intro 15306
gen 15307
mp 1088 3455 15308
intro 15309
dne 15310
mp 15128 3455 15311
intro 15312
gen 15313
mp 1091 3455 15314
intro 15315
dne 15316
intro 15317
gen 15318
gen 15319
gen 15320
mp 1154 15127 15321
intro 15322
mp 1054 3455 11781
intro 15324
dne 15325
mp 1052 11778 15326
intro 15327
mp 1040 3455 3455
intro 15329
intro 15330
mp 1054 3455 15331
intro 15332
dne 15333
mp 1040 15328 15334
intro 15335
mp 1055 3455 3455
intro 15337
intro 15338
mp 1057 3455 15339
intro 15340
dne 15341
mp 1055 15336 15342
intro 15343
mp 1057 3455 11670
intro 15345
dne 15346
mp 273 15344 15347
intro 15348
mp 1058 15349 3455
mp 11695 3455 15350
intro 15351
gen 15352
mp 1060 3455 15353
intro 15354
dne 15355
mp 11694 3455 15356
intro 15357
gen 15358
mp 1063 3455 15359
intro 15360
dne 15361
intro 15362
gen 15363
gen 15364
mp 1068 15323 15365
intro 15366
= 7858 17
spec 10608 59 3455
* 461 69
= 15370 1
* 7686 5
= 15372 1
= 15372 64
refl 7732
law 15375
subst 15374 1988 127 3455 15376
subst 15373 350 17 3455 15377
= 1 15372
* 461 70
= 7687 15380
all 4805
spec 86 142 3455
spec 15382 5 15383
spec 15381 1 15384
subst 15379 7732 7858 15385 15376
subst 15371 7732 17 15378 15386
mp 15368 15369 15387
intro 15388
mp 10610 3455 15389
intro 15390
gen 15391
mp 353 3455 15392
intro 15393
dne 15394
mp 5708 3455 15395
intro 15396
gen 15397
mp 353 3455 15398
intro 15399
dne 15400
intro 15401
intro 15402
gen 15403
gen 15404
gen 15405
mp 1021 15367 15406
intro 15407
imp 1092 89
all 15409
imp 15410 89
imp 1006 15411
all 15412
imp 1064 89
all 15414
imp 15415 89
ind 1006
spec 15414 51 3455
spec 938 1 3455
mp 938 15418 15419
intro 15420
mp 15416 15417 15421
imp 14888 89
all 15423
imp 15424 89
spec 15423 1464 3455
s 7533
+ 15427 1
= 15428 6681
imp 15429 89
all 15430
imp 15431 89
+ 6686 7533
= 17 15433
imp 15434 89
all 15435
imp 15436 89
imp 15437 89
imp 15432 15438
imp 15439 89
imp 15440 89
imp 14866 15441
imp 15442 89
imp 15443 89
imp 273 15444
imp 15445 89
imp 15446 89
all 15447
imp 15448 89
imp 15449 89
all 15450
imp 15451 89
imp 1142 15452
s 9815
+ 15454 1
= 15455 876
imp 15456 89
all 15457
imp 15458 89
+ 881 9815
= 17 15460
imp 15461 89
all 15462
imp 15463 89
imp 15464 89
imp 15459 15465
imp 15466 89
imp 15467 89
imp 14302 15468
imp 15469 89
imp 15470 89
imp 273 15471
imp 15472 89
imp 15473 89
all 15474
imp 15475 89
imp 15476 89
all 15477
imp 15478 89
imp 1214 15479
all 15480
spec 1002 17 3455
spec 15481 5 15482
spec 15453 1 15483
mp 969 15484 3455
mp 999 15426 15485
intro 15486
mp 15425 3455 15487
intro 15488
gen 15489
mp 1005 3455 15490
intro 15491
dne 15492
intro 15493
gen 15494
mp 15413 15422 15495
gen 15496
mp 1008 15408 15497
intro 15498
s 7547
+ 15500 1
= 15501 6681
imp 15502 89
all 15503
imp 15504 89
+ 6686 7547
= 17 15506
imp 15507 89
all 15508
imp 15509 89
imp 15510 89
imp 15505 15511
imp 15512 89
imp 15513 89
imp 14866 15514
imp 15515 89
imp 15516 89
imp 273 15517
imp 15518 89
imp 15519 89
all 15520
imp 15521 89
imp 15522 89
all 15523
imp 15524 89
s 7644
+ 15526 1
= 15527 6794
imp 15528 89
all 15529
imp 15530 89
+ 6799 7644
= 17 15532
imp 15533 89
all 15534
imp 15535 89
imp 15536 89
imp 15531 15537
imp 15538 89
imp 15539 89
imp 14946 15540
imp 15541 89
imp 15542 89
imp 273 15543
imp 15544 89
imp 15545 89
all 15546
imp 15547 89
imp 15548 89
all 15549
imp 15550 89
= 7 474
imp 15552 89
all 15553
imp 15554 89
* 1 474
+ 15556 5
= 605 15557
imp 15558 89
all 15559
imp 15560 89
imp 15561 89
imp 15555 15562
imp 15563 89
imp 15564 292
imp 6788 15565
all 15566
all 15567
imp 15568 89
imp 15539 15569
imp 15570 89
imp 15571 89
all 15572
imp 15573 89
imp 15574 89
all 15575
imp 621 292
imp 6864 15577
all 15578
all 15579
imp 15580 89
imp 6883 15581
imp 15582 89
imp 15583 89
all 15584
imp 15585 89
imp 15586 89
all 15587
imp 15588 89
= 813 782
imp 15590 89
all 15591
imp 15592 89
imp 15593 89
imp 779 15594
imp 15595 89
imp 15596 292
imp 773 15597
all 15598
all 15599
imp 15600 89
imp 769 15601
imp 15602 89
imp 15603 89
all 15604
imp 15605 89
imp 15606 89
all 15607
imp 15608 89
all 15609
all 15610
spec 805 5 3455
spec 15611 1 15612
spec 803 395 15613
spec 15589 2205 15614
* 605 780
s 15616
+ 15617 1
= 15618 6870
imp 15619 89
all 15620
imp 15621 89
+ 6875 15616
= 17 15623
imp 15624 89
all 15625
imp 15626 89
imp 15627 89
imp 15622 15628
imp 15629 89
imp 15630 89
imp 15008 15631
imp 15632 89
imp 15633 89
imp 273 15634
imp 15635 89
imp 15636 89
all 15637
imp 15638 89
imp 15639 89
all 15640
imp 15641 89
imp 13450 1612
all 15643
all 15644
* 612 813
s 15646
+ 15647 1
= 15648 13456
imp 15649 89
all 15650
imp 15651 89
+ 13461 15646
= 17 15653
imp 15654 89
all 15655
imp 15656 89
imp 15657 89
imp 15652 15658
imp 15659 89
imp 15660 89
imp 15645 15661
imp 15662 89
imp 15663 89
imp 273 15664
imp 15665 89
imp 15666 89
all 15667
imp 15668 89
imp 15669 89
all 15670
imp 15671 89
= 127 266
imp 15673 89
all 15674
imp 15675 89
imp 15676 89
imp 264 15677
imp 15678 89
= 461 1342
imp 15680 89
all 15681
imp 15682 89
imp 15683 89
imp 1341 15684
imp 15685 89
imp 11261 15686
imp 6864 15687
all 15688
all 15689
= 127 15623
imp 15691 89
all 15692
imp 15693 89
imp 15694 89
imp 15622 15695
imp 15696 89
imp 15697 89
imp 15690 15698
imp 15699 89
imp 15700 89
imp 15679 15701
imp 15702 89
imp 15703 89
all 15704
imp 15705 89
spec 15670 5 3455
spec 15704 1 3455
= 258 11723
imp 15709 89
all 15710
imp 15711 89
+ 11728 51
= 142 15713
imp 15714 89
all 15715
imp 15716 89
imp 15717 89
imp 15712 15718
imp 15719 89
= 328 863
imp 15721 89
all 15722
imp 15723 89
= 328 1381
imp 15725 89
all 15726
imp 15727 89
* 51 142
s 15729
= 7 15730
imp 15731 89
all 15732
imp 15733 89
* 1 15730
+ 15735 5
= 461 15736
imp 15737 89
all 15738
imp 15739 89
imp 15740 89
imp 15734 15741
imp 15742 89
imp 15743 11719
imp 15728 15744
spec 15567 0 3455
spec 15745 51 15746
spec 332 461 3455
mp 15724 15747 15748
mp 15720 15749 3455
mp 273 3455 15750
= 5 612
imp 15752 89
* 296 461
s 15754
= 1187 15755
imp 15756 89
all 15757
imp 15758 89
* 1 15755
+ 15760 1185
= 605 15761
imp 15762 89
all 15763
imp 15764 89
imp 15765 89
imp 15759 15766
imp 15767 89
+ 296 1
= 15769 2540
imp 15770 89
all 15771
imp 15772 89
+ 7019 1
= 15774 2505
imp 15775 89
all 15776
imp 15777 89
* 7019 605
s 15779
= 7 15780
imp 15781 89
all 15782
imp 15783 89
* 1 15780
+ 15785 5
= 612 15786
imp 15787 89
all 15788
imp 15789 89
imp 15790 89
imp 15784 15791
imp 15792 89
* 7019 142
s 15794
= 7 15795
imp 15796 89
all 15797
imp 15798 89
* 1 15795
+ 15800 5
= 461 15801
imp 15802 89
all 15803
imp 15804 89
imp 15805 89
imp 15799 15806
imp 15807 89
imp 15793 15808
imp 15778 15809
imp 789 15564
imp 13450 15811
all 15812
spec 15813 6 3455
spec 15810 10135 15814
= 15774 6
imp 15816 89
all 15817
imp 15818 89
imp 8062 15819
spec 190 6 3455
spec 15820 612 15821
mp 1265 15822 3455
mp 15773 15815 15823
* 395 605
s 15825
= 7 15826
imp 15827 89
all 15828
imp 15829 89
* 1 15826
+ 15831 5
= 612 15832
imp 15833 89
all 15834
imp 15835 89
imp 15836 89
imp 15830 15837
imp 15838 89
= 1337 15780
imp 15840 89
all 15841
imp 15842 89
+ 15785 1335
= 612 15844
imp 15845 89
all 15846
imp 15847 89
imp 15848 89
imp 15843 15849
imp 15850 89
imp 15839 15851
imp 8793 15852
* 296 612
s 15854
= 1599 15855
imp 15856 89
all 15857
imp 15858 89
* 1 15855
+ 15860 1597
= 780 15861
imp 15862 89
all 15863
imp 15864 89
imp 15865 89
imp 15859 15866
imp 15867 89
imp 789 15868
imp 2536 15869
all 15870
spec 15871 5 3455
spec 15853 1 15872
mp 1265 15873 3455
all 15813
imp 13507 823
all 15876
all 15877
= 755 2505
imp 15879 89
all 15880
imp 15881 89
imp 714 15839
imp 15882 15883
imp 15878 15884
= 184 2427
imp 15886 89
all 15887
imp 15888 89
* 183 813
s 15890
= 7 15891
imp 15892 89
all 15893
imp 15894 89
* 1 15891
+ 15896 5
= 1334 15897
imp 15898 89
all 15899
imp 15900 89
imp 15901 89
imp 15895 15902
imp 15903 89
imp 15904 789
imp 15889 15905
all 15906
all 15907
imp 15564 789
imp 13450 15909
imp 15908 15910
all 15911
* 183 1334
s 15913
= 7 15914
imp 15915 89
all 15916
imp 15917 89
* 1 15914
+ 15919 5
= 1596 15920
imp 15921 89
all 15922
imp 15923 89
imp 15924 89
imp 15918 15925
imp 15926 89
imp 15927 822
imp 604 15928
all 15929
all 15930
imp 621 822
imp 830 15932
imp 15931 15933
all 15934
all 15935
* 183 1596
s 15937
= 7 15938
imp 15939 89
all 15940
imp 15941 89
* 1 15938
+ 15943 5
= 2426 15944
imp 15945 89
all 15946
imp 15947 89
imp 15948 89
imp 15942 15949
imp 15950 89
= 1334 614
imp 15952 89
all 15953
imp 15954 89
imp 15955 89
imp 611 15956
imp 15957 89
imp 15951 15958
imp 604 15959
all 15960
all 15961
= 780 733
imp 15963 89
all 15964
imp 15965 89
imp 15966 89
imp 731 15967
imp 15968 89
imp 15969 15904
imp 830 15970
imp 15962 15971
all 15972
all 15973
all 15974
* 183 2426
s 15976
= 7 15977
imp 15978 89
all 15979
imp 15980 89
* 1 15977
+ 15982 5
= 2389 15983
imp 15984 89
all 15985
imp 15986 89
imp 15987 89
imp 15981 15988
imp 15989 89
imp 15990 621
imp 604 15991
all 15992
all 15993
imp 837 15927
imp 830 15995
imp 15994 15996
all 15997
all 15998
all 15999
all 16000
= 2418 815
imp 16002 89
all 16003
imp 16004 89
imp 16005 89
imp 812 16006
imp 16007 89
imp 16008 621
imp 604 16009
all 16010
all 16011
= 2426 614
imp 16013 89
all 16014
imp 16015 89
imp 16016 89
imp 611 16017
imp 16018 89
imp 837 16019
imp 830 16020
imp 16012 16021
all 16022
all 16023
all 16024
all 16025
all 16026
spec 846 461 3455
spec 16027 142 16028
spec 16001 127 16029
spec 15975 17 16030
spec 15936 1381 16031
spec 15912 5 16032
spec 15885 1 16033
mp 15875 16034 3455
mp 6788 16035 3455
mp 292 16036 3455
mp 15564 15874 16037
mp 15768 15824 16038
intro 16039
= 25 780
imp 16041 89
all 16042
imp 16043 89
imp 2098 8062
imp 136 16045
spec 225 5 3455
spec 16046 612 16047
= 755 6
imp 16049 89
all 16050
imp 16051 89
imp 16052 136
spec 364 5 3455
spec 16053 612 16054
mp 6788 16055 3455
mp 16044 16048 16056
mp 15753 16057 3455
mp 1265 16040 16058
mp 1199 3455 16059
intro 16060
* 17 1334
s 16062
+ 16063 1
s 6
* 16065 142
s 16066
= 16064 16067
imp 16068 89
all 16069
imp 16070 89
* 1 16067
+ 16072 16062
= 461 16073
imp 16074 89
all 16075
imp 16076 89
imp 16077 89
imp 16071 16078
imp 16079 89
subst 1719 5 612 3455 6432
* 13511 142
s 16082
= 1337 16083
imp 16084 89
all 16085
imp 16086 89
* 1 16083
+ 16088 1335
= 461 16089
imp 16090 89
all 16091
imp 16092 89
imp 16093 89
imp 16087 16094
imp 16095 89
* 2540 127
s 16097
= 7 16098
imp 16099 89
all 16100
imp 16101 89
* 1 16098
+ 16103 5
= 142 16104
imp 16105 89
all 16106
imp 16107 89
imp 16108 89
imp 16102 16109
imp 16110 89
= 2368 16098
imp 16112 89
all 16113
imp 16114 89
+ 16103 612
= 142 16116
imp 16117 89
all 16118
imp 16119 89
imp 16120 89
imp 16115 16121
imp 16122 89
* 2505 142
s 16124
= 3757 16125
imp 16126 89
all 16127
imp 16128 89
* 1 16125
+ 16130 780
= 461 16131
imp 16132 89
all 16133
imp 16134 89
imp 16135 89
imp 16129 16136
imp 16137 89
= 7 16125
imp 16139 89
all 16140
imp 16141 89
+ 16130 5
= 461 16143
imp 16144 89
all 16145
imp 16146 89
imp 16147 89
imp 16142 16148
imp 16149 89
imp 16150 5311
imp 16138 16151
* 2650 461
s 16153
= 184 16154
imp 16155 89
all 16156
imp 16157 89
* 1 16154
+ 16159 17
= 605 16160
imp 16161 89
all 16162
imp 16163 89
imp 16164 89
imp 16158 16165
imp 16166 89
= 7 16154
imp 16168 89
all 16169
imp 16170 89
+ 16159 5
= 605 16172
imp 16173 89
all 16174
imp 16175 89
imp 16176 89
imp 16171 16177
imp 16178 89
imp 16179 119
imp 16167 16180
all 16181
= 184 15826
imp 16183 89
all 16184
imp 16185 89
+ 15831 17
= 612 16187
imp 16188 89
all 16189
imp 16190 89
imp 16191 89
imp 16186 16192
imp 16193 89
imp 15839 119
imp 16194 16195
all 16196
all 16197
= 780 555
imp 16199 89
all 16200
imp 16201 89
imp 16202 89
imp 553 16203
imp 16204 89
= 780 707
imp 16206 89
all 16207
imp 16208 89
imp 16209 89
imp 706 16210
imp 16211 89
imp 16212 119
imp 16205 16213
all 16214
all 16215
all 16216
spec 720 127 3455
spec 16217 17 16218
spec 16198 612 16219
spec 16182 605 16220
spec 16152 1 16221
* 2540 461
s 16223
= 2368 16224
imp 16225 89
all 16226
imp 16227 89
* 1 16224
+ 16229 612
= 605 16230
imp 16231 89
all 16232
imp 16233 89
imp 16234 89
imp 16228 16235
imp 16236 89
= 3757 2540
imp 16238 89
all 16239
imp 16240 89
= 3771 2505
imp 16242 89
all 16243
imp 16244 89
* 2505 605
s 16246
= 7 16247
imp 16248 89
all 16249
imp 16250 89
* 1 16247
+ 16252 5
= 612 16253
imp 16254 89
all 16255
imp 16256 89
imp 16257 89
imp 16251 16258
imp 16259 89
imp 16260 16150
imp 16245 16261
spec 15813 612 3455
spec 16262 605 16263
spec 107 1381 3455
mp 16241 16264 16265
mp 16237 16266 3455
mp 16123 16222 16267
= 184 518
imp 16269 89
all 16270
imp 16271 89
* 1 518
+ 16273 17
= 461 16274
imp 16275 89
all 16276
imp 16277 89
imp 16278 89
imp 16272 16279
imp 16280 89
subst 16281 5 612 3455 3455
mp 16111 16268 16282
subst 16096 605 1 16283 3455
subst 16080 612 5 16081 16284
mp 1199 3455 16285
intro 16286
mp 15753 16061 16287
intro 16288
dne 16289
intro 16290
intro 16291
gen 16292
gen 16293
mp 14946 3455 16294
mp 15539 16295 3455
intro 16296
mp 15542 15751 16297
intro 16298
mp 15545 15708 16299
intro 16300
mp 15706 15707 16301
intro 16302
intro 16303
mp 15568 3455 3455
intro 16305
intro 16306
mp 15570 3455 16307
intro 16308
dne 16309
mp 15568 16304 16310
intro 16311
mp 15539 3455 3455
intro 16313
intro 16314
mp 15570 3455 16315
intro 16316
dne 16317
mp 15539 16312 16318
intro 16319
mp 15571 16320 3455
mp 15672 3455 16321
intro 16322
gen 16323
mp 15573 3455 16324
intro 16325
dne 16326
mp 15642 3455 16327
intro 16328
gen 16329
mp 15576 15615 16330
intro 16331
dne 16332
intro 16333
mp 769 3455 3455
intro 16335
intro 16336
mp 959 3455 16337
intro 16338
dne 16339
mp 769 16334 16340
intro 16341
mp 958 3455 3455
intro 16343
intro 16344
mp 959 3455 16345
intro 16346
dne 16347
mp 958 16342 16348
intro 16349
mp 960 3455 3455
intro 16351
intro 16352
mp 962 3455 16353
intro 16354
dne 16355
mp 960 16350 16356
intro 16357
mp 962 3455 11670
intro 16359
dne 16360
mp 273 16358 16361
intro 16362
mp 963 16363 3455
mp 15551 3455 16364
intro 16365
gen 16366
mp 965 3455 16367
intro 16368
dne 16369
mp 15525 3455 16370
intro 16371
gen 16372
mp 968 3455 16373
intro 16374
dne 16375
intro 16376
gen 16377
gen 16378
gen 16379
mp 1003 15499 16380
intro 16381
= 51 266
imp 16383 89
all 16384
imp 16385 89
imp 16386 89
imp 264 16387
imp 16388 89
= 51 285
imp 16390 89
all 16391
imp 16392 89
imp 16393 89
imp 283 16394
imp 16395 89
s 7579
+ 16397 1
= 16398 298
imp 16399 89
all 16400
imp 16401 89
+ 303 7579
= 51 16403
imp 16404 89
all 16405
imp 16406 89
imp 16407 89
imp 16402 16408
imp 16409 89
imp 16396 16410
imp 277 16411
all 16412
all 16413
imp 16389 89
imp 16414 16415
imp 16416 89
imp 16417 89
imp 16389 16418
imp 16419 89
imp 16420 89
all 16421
imp 16422 89
spec 936 51 3455
* 51 51
s 16425
= 258 16426
imp 16427 89
all 16428
imp 16429 89
* 1 16426
+ 16431 51
= 51 16432
imp 16433 89
all 16434
imp 16435 89
imp 16436 89
imp 16430 16437
imp 16438 89
* 183 51
s 16440
= 7 16441
imp 16442 89
all 16443
imp 16444 89
* 1 16441
+ 16446 5
= 51 16447
imp 16448 89
all 16449
imp 16450 89
imp 16451 89
imp 16445 16452
imp 16453 89
s 6462
+ 16455 1
* 296 51
s 16457
= 16456 16458
imp 16459 89
all 16460
imp 16461 89
* 1 16458
+ 16463 6462
= 51 16464
imp 16465 89
all 16466
imp 16467 89
imp 16468 89
imp 16462 16469
imp 16470 89
imp 16454 16471
imp 277 16472
all 16473
all 16474
imp 16439 89
imp 16475 16476
imp 16477 89
imp 16478 89
imp 16439 16479
imp 16480 89
spec 16421 51 3455
+ 257 0
= 16483 16426
spec 16428 0 3455
= 16483 1
+ 51 51
= 1 16426
= 16426 1
= 1 16487
= 16487 1
+ 51 0
s 16492
= 16493 208
add0 51
law 16495
refl 16493
law 16497
subst 16494 16492 51 16496 16498
addS 51 0
law 16500
subst 16491 16493 257 16499 16501
refl 16487
law 16503
subst 16490 16487 257 16502 16504
= 16426 208
spec 56 51 3455
refl 16426
law 16508
subst 16506 16425 51 16507 16509
subst 16489 257 16487 16505 16510
subst 16488 16426 16487 16511 16509
+ 16487 0
add0 16487
law 16514
+ 1 0
= 16483 16516
refl 16483
law 16518
subst 16517 257 16487 16505 16519
subst 16486 16513 16487 16515 16520
subst 16486 16487 16426 16512 16521
mp 16484 16485 16522
intro 16523
mp 16430 3455 16524
* 0 16426
+ 16526 51
= 51 16527
spec 16434 0 3455
= 1 16527
= 16527 1
+ 0 51
spec 3 51 3455
+ 1 51
= 16527 16534
= 16526 1
* 0 16487
spec 49 16487 3455
= 16526 48
refl 16526
law 16540
subst 16539 16426 16487 16511 16541
subst 16536 16537 0 16538 16542
refl 16527
law 16544
subst 16535 16526 0 16543 16545
subst 16531 16532 51 16533 16546
subst 16530 16527 51 16547 16545
mp 16528 16529 16548
intro 16549
mp 16436 16525 16550
intro 16551
mp 16439 3455 16552
= 184 17
imp 16554 89
all 16555
imp 16556 89
spec 196 5 3455
= 2 17
imp 16559 89
all 16560
imp 16561 89
= 755 0
imp 16563 89
all 16564
imp 16565 89
imp 112 8062
imp 16566 16567
spec 11436 0 11437
spec 16568 5 16569
mp 277 16570 3455
spec 112 5 3455
mp 16562 16571 16572
mp 16557 16558 16573
intro 16574
dne 16575
intro 16576
intro 16577
gen 16578
gen 16579
mp 16475 3455 16580
mp 16439 16581 16552
intro 16582
mp 16478 16553 16583
intro 16584
mp 16481 16482 16585
intro 16586
mp 16423 16424 16587
intro 16588
gen 16589
mp 939 16382 16590
intro 16591
imp 1816 89
all 16593
imp 16594 89
imp 907 16595
all 16596
imp 1803 89
all 16598
imp 16599 89
ind 907
spec 16598 51 3455
mp 327 16602 3455
intro 16603
mp 16600 16601 16604
imp 6730 89
all 16606
imp 16607 89
spec 16606 58 3455
* 653 127
s 16610
+ 16611 1
= 16612 6681
imp 16613 89
all 16614
imp 16615 89
+ 6686 16610
= 17 16617
imp 16618 89
all 16619
imp 16620 89
imp 16621 89
imp 16616 16622
imp 16623 89
imp 16624 89
imp 6678 16625
imp 16626 89
imp 16627 89
imp 273 16628
imp 16629 89
imp 16630 89
all 16631
imp 16632 89
imp 16633 89
all 16634
imp 16635 89
imp 1830 16636
spec 903 5 3455
spec 16637 1 16638
mp 862 16639 3455
mp 901 16609 16640
intro 16641
mp 16608 3455 16642
intro 16643
gen 16644
mp 906 3455 16645
intro 16646
dne 16647
intro 16648
gen 16649
mp 16597 16605 16650
mp 908 16592 16651
intro 16652
* 653 142
s 16654
+ 16655 1
= 16656 6681
imp 16657 89
all 16658
imp 16659 89
+ 6686 16654
= 17 16661
imp 16662 89
all 16663
imp 16664 89
imp 16665 89
imp 16660 16666
imp 16667 89
imp 16668 89
imp 6678 16669
imp 16670 89
imp 16671 89
imp 273 16672
imp 16673 89
imp 16674 89
all 16675
imp 16676 89
imp 16677 89
all 16678
imp 16679 89
* 863 461
s 16681
+ 16682 1
= 16683 6794
imp 16684 89
all 16685
imp 16686 89
+ 6799 16681
= 17 16688
imp 16689 89
all 16690
imp 16691 89
imp 16692 89
imp 16687 16693
imp 16694 89
imp 16695 89
imp 6791 16696
imp 16697 89
imp 16698 89
imp 273 16699
imp 16700 89
imp 16701 89
all 16702
imp 16703 89
imp 16704 89
all 16705
imp 16706 89
imp 16695 15569
imp 16708 89
imp 16709 89
all 16710
imp 16711 89
imp 16712 89
all 16713
* 395 17
spec 15589 16715 15614
* 1381 605
s 16717
+ 16718 1
= 16719 6870
imp 16720 89
all 16721
imp 16722 89
+ 6875 16717
= 17 16724
imp 16725 89
all 16726
imp 16727 89
imp 16728 89
imp 16723 16729
imp 16730 89
imp 16731 89
imp 6867 16732
imp 16733 89
imp 16734 89
imp 273 16735
imp 16736 89
imp 16737 89
all 16738
imp 16739 89
imp 16740 89
all 16741
imp 16742 89
imp 13450 312
all 16744
all 16745
* 2540 612
s 16747
+ 16748 1
= 16749 13456
imp 16750 89
all 16751
imp 16752 89
+ 13461 16747
= 17 16754
imp 16755 89
all 16756
imp 16757 89
imp 16758 89
imp 16753 16759
imp 16760 89
imp 16761 89
imp 16746 16762
imp 16763 89
imp 16764 89
imp 273 16765
imp 16766 89
imp 16767 89
all 16768
imp 16769 89
imp 16770 89
all 16771
imp 16772 89
= 461 304
imp 16774 89
all 16775
imp 16776 89
imp 16777 89
imp 302 16778
imp 16779 89
imp 11261 16780
imp 6864 16781
all 16782
all 16783
= 127 16724
imp 16785 89
all 16786
imp 16787 89
imp 16788 89
imp 16723 16789
imp 16790 89
imp 16791 89
imp 16784 16792
imp 16793 89
imp 16794 89
imp 15679 16795
imp 16796 89
imp 16797 89
all 16798
imp 16799 89
spec 16771 5 3455
spec 16798 1 3455
= 295 15755
imp 16803 89
all 16804
imp 16805 89
+ 15760 293
= 605 16807
imp 16808 89
all 16809
imp 16810 89
imp 16811 89
imp 16806 16812
imp 16813 89
spec 15810 58 15814
mp 15773 16815 15823
= 11382 15780
imp 16817 89
all 16818
imp 16819 89
+ 15785 5476
= 612 16821
imp 16822 89
all 16823
imp 16824 89
imp 16825 89
imp 16820 16826
imp 16827 89
imp 15839 16828
imp 8793 16829
= 295 15855
imp 16831 89
all 16832
imp 16833 89
+ 15860 293
= 780 16835
imp 16836 89
all 16837
imp 16838 89
imp 16839 89
imp 16834 16840
imp 16841 89
imp 789 16842
imp 2536 16843
all 16844
spec 16845 5 3455
spec 16830 1 16846
mp 1265 16847 3455
mp 15564 16848 16037
mp 16814 16816 16849
intro 16850
mp 1265 16851 16058
mp 311 3455 16852
intro 16853
* 6 17
s 16855
+ 16856 1
= 16857 16067
imp 16858 89
all 16859
imp 16860 89
+ 16072 16855
= 461 16862
imp 16863 89
all 16864
imp 16865 89
imp 16866 89
imp 16861 16867
imp 16868 89
+ 2507 1
= 16870 16083
imp 16871 89
all 16872
imp 16873 89
+ 16088 2506
= 461 16875
imp 16876 89
all 16877
imp 16878 89
imp 16879 89
imp 16874 16880
imp 16881 89
subst 16882 605 1 16283 3455
subst 16869 612 5 16081 16883
mp 311 3455 16884
intro 16885
mp 15753 16854 16886
intro 16887
dne 16888
intro 16889
intro 16890
gen 16891
gen 16892
mp 6791 3455 16893
mp 16695 16894 3455
intro 16895
mp 16698 15751 16896
intro 16897
mp 16701 16802 16898
intro 16899
mp 16800 16801 16900
intro 16901
intro 16902
mp 16708 3455 16307
intro 16904
dne 16905
mp 15568 16903 16906
intro 16907
mp 16695 3455 3455
intro 16909
intro 16910
mp 16708 3455 16911
intro 16912
dne 16913
mp 16695 16908 16914
intro 16915
mp 16709 16916 3455
mp 16773 3455 16917
intro 16918
gen 16919
mp 16711 3455 16920
intro 16921
dne 16922
mp 16743 3455 16923
intro 16924
gen 16925
mp 16714 16716 16926
intro 16927
dne 16928
intro 16929
mp 852 3455 16337
intro 16931
dne 16932
mp 769 16930 16933
intro 16934
mp 850 3455 3455
intro 16936
intro 16937
mp 852 3455 16938
intro 16939
dne 16940
mp 850 16935 16941
intro 16942
mp 853 3455 3455
intro 16944
intro 16945
mp 855 3455 16946
intro 16947
dne 16948
mp 853 16943 16949
intro 16950
mp 855 3455 11670
intro 16952
dne 16953
mp 273 16951 16954
intro 16955
mp 856 16956 3455
mp 16707 3455 16957
intro 16958
gen 16959
mp 858 3455 16960
intro 16961
dne 16962
mp 16680 3455 16963
intro 16964
gen 16965
mp 861 3455 16966
intro 16967
dne 16968
intro 16969
gen 16970
gen 16971
mp 904 16653 16972
intro 16973
* 395 612
s 16975
= 7 16976
imp 16977 89
all 16978
imp 16979 89
* 1 16976
+ 16981 5
= 780 16982
imp 16983 89
all 16984
imp 16985 89
imp 16986 89
imp 16980 16987
imp 16988 89
imp 16989 89
all 16990
imp 822 89
all 16992
imp 16993 89
= 1334 285
imp 16995 89
all 16996
imp 16997 89
imp 16998 89
imp 283 16999
imp 17000 89
imp 17001 89
all 17002
imp 17003 89
all 17004
spec 432 605 3455
spec 17005 461 17006
spec 16994 5 17007
= 184 16976
imp 17009 89
all 17010
imp 17011 89
+ 16981 17
= 780 17013
imp 17014 89
all 17015
imp 17016 89
imp 17017 89
imp 17012 17018
imp 17019 89
* 651 780
s 17021
= 7 17022
imp 17023 89
all 17024
imp 17025 89
* 1 17022
+ 17027 5
= 813 17028
imp 17029 89
all 17030
imp 17031 89
imp 17032 89
imp 17026 17033
imp 17034 89
* 651 605
s 17036
= 184 17037
imp 17038 89
all 17039
imp 17040 89
* 1 17037
+ 17042 17
= 612 17043
imp 17044 89
all 17045
imp 17046 89
imp 17047 89
imp 17041 17048
imp 17049 89
= 7 17037
imp 17051 89
all 17052
imp 17053 89
+ 17042 5
= 612 17055
imp 17056 89
all 17057
imp 17058 89
imp 17059 89
imp 17054 17060
imp 17061 89
imp 17062 119
imp 17050 17063
* 653 612
s 17065
= 184 17066
imp 17067 89
all 17068
imp 17069 89
* 1 17066
+ 17071 17
= 780 17072
imp 17073 89
all 17074
imp 17075 89
imp 17076 89
imp 17070 17077
imp 17078 89
= 7 17066
imp 17080 89
all 17081
imp 17082 89
+ 17071 5
= 780 17084
imp 17085 89
all 17086
imp 17087 89
imp 17088 89
imp 17083 17089
imp 17090 89
imp 17091 119
imp 17079 17092
all 17093
* 395 780
s 17095
= 184 17096
imp 17097 89
all 17098
imp 17099 89
* 1 17096
+ 17101 17
= 813 17102
imp 17103 89
all 17104
imp 17105 89
imp 17106 89
imp 17100 17107
imp 17108 89
= 7 17096
imp 17110 89
all 17111
imp 17112 89
+ 17101 5
= 813 17114
imp 17115 89
all 17116
imp 17117 89
imp 17118 89
imp 17113 17119
imp 17120 89
imp 17121 119
imp 17109 17122
all 17123
all 17124
= 1334 555
imp 17126 89
all 17127
imp 17128 89
imp 17129 89
imp 553 17130
imp 17131 89
= 1334 707
imp 17133 89
all 17134
imp 17135 89
imp 17136 89
imp 706 17137
imp 17138 89
imp 17139 119
imp 17132 17140
all 17141
all 17142
all 17143
spec 720 461 3455
spec 17144 142 17145
spec 17125 17 17146
spec 17094 1 17147
spec 17064 5 17148
= 755 142
imp 17150 89
all 17151
imp 17152 89
= 652 461
imp 17154 89
all 17155
imp 17156 89
imp 17035 17062
imp 17157 17158
imp 773 15905
all 17160
spec 17161 17 3455
spec 17159 1 17162
mp 17153 17163 3455
mp 16989 17164 3455
mp 11381 17149 17165
mp 11557 17166 3455
subst 17035 1 5 17167 3455
mp 17020 3455 17168
intro 17169
gen 17170
mp 16991 17008 17171
intro 17172
dne 17173
intro 17174
intro 17175
intro 17176
gen 17177
gen 17178
gen 17179
gen 17180
gen 17181
gen 17182
gen 17183
mp 847 16974 17184
intro 17185
imp 460 380
imp 341 17187
all 17188
+ 461 17
+ 17190 1
= 17191 5
imp 17192 89
all 17193
imp 17194 89
imp 17195 89
imp 17189 17196
imp 17197 89
imp 17198 89
imp 341 17199
imp 17200 89
imp 17201 89
all 17202
+ 2641 1
= 17204 5
imp 17205 89
all 17206
imp 17207 89
imp 17208 89
imp 383 17209
imp 17210 89
imp 17211 89
imp 341 17212
imp 17213 89
imp 17214 89
all 17215
imp 17216 89
spec 393 128 3455
spec 17217 5 17218
imp 822 292
imp 1096 17220
all 17221
all 17222
imp 17223 89
imp 1166 17224
imp 17225 89
imp 17226 89
all 17227
imp 17228 89
imp 17229 89
all 17230
imp 17231 89
imp 789 740
imp 773 17233
all 17234
all 17235
imp 17236 89
all 17237
imp 3490 380
imp 341 17239
all 17240
imp 822 740
imp 1096 17242
all 17243
all 17244
imp 17245 89
all 17246
imp 17247 89
imp 7165 17248
imp 17241 17249
imp 341 17250
imp 15904 740
imp 604 17252
all 17253
all 17254
imp 17255 89
all 17256
imp 17257 89
imp 12478 17258
imp 383 17259
imp 341 17260
all 17261
= 1596 614
imp 17263 89
all 17264
imp 17265 89
imp 17266 89
imp 611 17267
imp 17268 89
imp 17269 740
imp 604 17270
all 17271
all 17272
imp 17273 89
all 17274
imp 17275 89
imp 11427 17276
imp 383 17277
imp 341 17278
all 17279
all 17280
spec 753 142 3455
spec 17281 127 17282
spec 17262 17 17283
spec 17251 1 17284
mp 341 17285 3455
mp 17189 17286 3455
= 1429 17190
imp 17288 89
all 17289
imp 17290 89
= 1588 2641
imp 17292 89
all 17293
imp 17294 89
imp 17208 7165
imp 17295 17296
imp 123 12478
imp 12414 17298
all 17299
spec 140 142 3455
spec 17300 6484 17301
spec 17297 1 17302
= 6484 6484
spec 17289 5 3455
refl 6484
law 17306
mp 17304 17305 17307
intro 17308
mp 17291 17303 17309
mp 17195 17310 3455
mp 5764 17287 17311
imp 15904 292
imp 1265 17313
all 17314
all 17315
imp 17316 89
imp 6113 17317
imp 17318 89
imp 17319 89
all 17320
imp 17321 89
imp 17322 89
all 17323
imp 17324 89
= 652 16611
imp 17326 89
all 17327
imp 17328 89
* 1 16611
+ 17330 142
= 5 17331
imp 17332 89
all 17333
imp 17334 89
imp 17335 89
imp 17329 17336
imp 17337 89
= 142 15557
imp 17339 89
all 17340
imp 17341 89
imp 17342 89
imp 15555 17343
imp 17344 89
= 127 15557
imp 17346 89
all 17347
imp 17348 89
imp 17349 89
imp 15555 17350
imp 17351 89
imp 17345 17352
imp 1096 17353
all 17354
all 17355
imp 17356 89
imp 17338 17357
imp 17358 89
imp 17359 89
all 17360
imp 3490 509
imp 341 17362
all 17363
imp 8979 590
imp 341 17365
all 17366
* 863 142
s 17368
= 184 17369
imp 17370 89
all 17371
imp 17372 89
* 1 17369
+ 17374 17
= 5 17375
imp 17376 89
all 17377
imp 17378 89
imp 17379 89
imp 17373 17380
imp 17381 89
= 461 614
imp 17383 89
all 17384
imp 17385 89
imp 17386 89
imp 611 17387
imp 17388 89
imp 17389 628
imp 1265 17390
all 17391
all 17392
imp 17393 89
imp 17382 17394
imp 17395 89
imp 17396 89
all 17397
imp 17398 89
imp 376 17399
imp 17367 17400
imp 586 17401
imp 376 465
imp 341 17403
all 17404
= 5 11550
imp 17406 89
all 17407
imp 17408 89
imp 17409 89
imp 11549 17410
imp 17411 89
= 605 782
imp 17413 89
all 17414
imp 17415 89
imp 17416 89
imp 779 17417
imp 17418 89
= 127 782
imp 17420 89
all 17421
imp 17422 89
imp 17423 89
imp 779 17424
imp 17425 89
imp 17419 17426
imp 604 17427
all 17428
all 17429
imp 17430 89
imp 17412 17431
imp 17432 89
imp 17433 89
all 17434
imp 17435 89
imp 460 17436
imp 17405 17437
imp 456 17438
all 17439
spec 644 1 3455
spec 643 5 17441
spec 17440 127 17442
spec 17402 17 17443
mp 337 17444 3455
mp 17364 17445 3455
= 17204 17
imp 17447 89
all 17448
imp 17449 89
= 128 2641
imp 17451 89
all 17452
imp 17453 89
= 143 4191
imp 17455 89
all 17456
imp 17457 89
+ 4191 1
= 17459 5
imp 17460 89
all 17461
imp 17462 89
imp 17463 725
imp 17458 17464
spec 11945 17190 11946
spec 17465 5 17466
+ 17 461
= 17468 17190
spec 17452 461 3455
spec 10162 461 10163
mp 17469 17470 17471
intro 17472
mp 17454 17467 17473
mp 17450 17474 3455
mp 132 17446 17475
= 3877 1383
imp 17477 89
all 17478
imp 17479 89
+ 1388 605
= 17 17481
imp 17482 89
all 17483
imp 17484 89
imp 17485 89
imp 17480 17486
imp 17487 89
imp 15927 292
imp 1377 17489
all 17490
all 17491
imp 17492 89
imp 17488 17493
imp 17494 89
imp 17495 89
all 17496
imp 17497 89
imp 17498 89
all 17499
imp 17500 89
spec 17499 1 3455
imp 822 17352
imp 1096 17503
all 17504
all 17505
imp 17506 89
imp 17338 17507
imp 17508 89
spec 17320 17 3455
mp 17338 3455 3455
= 461 15832
imp 17512 89
all 17513
imp 17514 89
imp 17515 89
imp 15830 17516
imp 17517 89
= 142 15832
imp 17519 89
all 17520
imp 17521 89
imp 17522 89
imp 15830 17523
imp 17524 89
imp 17518 17525
imp 8767 17526
= 461 782
imp 17528 89
all 17529
imp 17530 89
imp 17531 89
imp 779 17532
imp 17533 89
imp 17419 17534
imp 1377 17535
all 17536
spec 17537 5 3455
spec 17527 1 17538
mp 1096 17539 3455
* 395 813
s 17541
= 7 17542
imp 17543 89
all 17544
imp 17545 89
* 1 17542
+ 17547 5
= 1334 17548
imp 17549 89
all 17550
imp 17551 89
imp 17552 89
imp 17546 17553
imp 17554 89
imp 17555 17518
imp 8767 17556
imp 15927 17419
imp 1377 17558
all 17559
spec 17560 5 3455
spec 17557 1 17561
mp 1096 17562 3455
mp 822 17563 3455
mp 17345 17540 17564
intro 17565
intro 17566
gen 17567
gen 17568
mp 17506 17511 17569
intro 17570
mp 17509 17510 17571
intro 17572
mp 17322 17502 17573
intro 17574
intro 17575
mp 17356 3455 3455
intro 17577
intro 17578
mp 17358 3455 17579
intro 17580
dne 17581
mp 17356 17576 17582
intro 17583
intro 17511
intro 17585
mp 17358 3455 17586
intro 17587
dne 17588
mp 17338 17584 17589
intro 17590
mp 17359 17591 3455
mp 17501 3455 17592
intro 17593
gen 17594
mp 17361 17476 17595
intro 17596
dne 17597
mp 17325 3455 17598
intro 17599
gen 17600
mp 17238 17312 17601
intro 17602
dne 17603
intro 17604
mp 17195 3455 3455
intro 17606
intro 17607
mp 17197 3455 17608
intro 17609
dne 17610
mp 17195 17605 17611
intro 17612
mp 17189 3455 3455
intro 17614
intro 17615
mp 17197 3455 17616
intro 17617
dne 17618
mp 17189 17613 17619
intro 17620
mp 17198 3455 3455
intro 17622
intro 17623
mp 17200 3455 17624
intro 17625
dne 17626
mp 17198 17621 17627
intro 17628
mp 341 3455 3455
intro 17630
intro 17631
mp 17200 3455 17632
intro 17633
dne 17634
mp 341 17629 17635
intro 17636
mp 17201 17637 3455
mp 17232 3455 17638
intro 17639
gen 17640
mp 17203 17219 17641
intro 17642
dne 17643
gen 17644
gen 17645
gen 17646
gen 17647
mp 806 17186 17648
intro 17649
imp 789 17352
imp 2139 17651
all 17652
all 17653
imp 17654 89
all 17655
imp 17656 89
imp 376 17657
all 17658
spec 17658 5 3455
mp 7939 17660 7965
intro 17661
= 184 651
imp 17663 89
all 17664
imp 17665 89
imp 17666 17651
all 17667
all 17668
imp 17669 89
all 17670
imp 17671 89
imp 516 17672
imp 17658 17673
all 17674
imp 277 741
all 17676
all 17677
imp 17678 89
all 17679
imp 17680 89
imp 16562 17681
ind 17658
= 0 285
imp 17684 89
all 17685
imp 17686 89
imp 17687 89
imp 283 17688
imp 17689 89
imp 15564 17690
imp 277 17691
all 17692
all 17693
spec 17679 0 3455
mp 17694 17695 16580
intro 17696
intro 17697
mp 17682 17683 17698
mp 376 3455 3455
imp 822 628
imp 7015 17701
all 17702
all 17703
imp 17704 89
all 17705
imp 17706 89
imp 15839 89
all 17708
imp 789 89
all 17710
imp 17711 89
= 813 285
imp 17713 89
all 17714
imp 17715 89
imp 17716 89
imp 283 17717
imp 17718 89
imp 17719 89
all 17720
imp 17721 89
all 17722
spec 432 461 3455
spec 17723 142 17724
spec 17712 5 17725
imp 15904 17426
imp 867 17727
all 17728
all 17729
imp 17730 89
all 17731
imp 17732 89
* 651 461
s 17734
= 184 17735
imp 17736 89
all 17737
imp 17738 89
* 1 17735
+ 17740 17
= 5 17741
imp 17742 89
all 17743
imp 17744 89
imp 17745 89
imp 17739 17746
imp 17747 89
imp 17534 17426
imp 773 17749
all 17750
all 17751
imp 17752 89
imp 17748 17753
imp 17754 89
imp 17755 89
all 17756
imp 3490 2190
imp 341 17758
all 17759
* 653 605
s 17761
= 184 17762
imp 17763 89
all 17764
imp 17765 89
* 1 17762
+ 17767 17
= 5 17768
imp 17769 89
all 17770
imp 17771 89
imp 17772 89
imp 17766 17773
imp 17774 89
= 605 815
imp 17776 89
all 17777
imp 17778 89
imp 17779 89
imp 812 17780
imp 17781 89
= 127 815
imp 17783 89
all 17784
imp 17785 89
imp 17786 89
imp 812 17787
imp 17788 89
imp 17782 17789
imp 1096 17790
all 17791
all 17792
imp 17793 89
imp 17775 17794
imp 17795 89
imp 17796 89
all 17797
imp 17798 89
imp 3490 17799
imp 17760 17800
imp 5724 17801
imp 376 3120
imp 341 17803
all 17804
= 5 17013
imp 17806 89
all 17807
imp 17808 89
imp 17809 89
imp 17012 17810
imp 17811 89
= 612 15897
imp 17813 89
all 17814
imp 17815 89
imp 17816 89
imp 15895 17817
imp 17818 89
= 127 15897
imp 17820 89
all 17821
imp 17822 89
imp 17823 89
imp 15895 17824
imp 17825 89
imp 17819 17826
imp 604 17827
all 17828
all 17829
imp 17830 89
imp 17812 17831
imp 17832 89
imp 17833 89
all 17834
imp 17835 89
imp 8979 17836
imp 17805 17837
imp 8148 17838
all 17839
= 780 614
imp 17841 89
all 17842
imp 17843 89
imp 17844 89
imp 611 17845
imp 17846 89
imp 17847 628
imp 604 17848
all 17849
all 17850
imp 17851 89
imp 600 17852
imp 17853 89
imp 17854 89
all 17855
imp 17856 89
imp 376 17857
imp 593 17858
imp 586 17859
all 17860
all 17861
spec 644 5 3455
spec 17862 127 17863
spec 17840 17 17864
spec 17802 1 17865
mp 456 17866 3455
= 8 612
imp 17868 89
all 17869
imp 17870 89
imp 17871 2190
imp 341 17872
spec 17873 1 3455
mp 341 17874 3455
= 143 605
imp 17876 89
all 17877
imp 17878 89
imp 5764 123
imp 8041 17880
spec 140 1 3455
spec 139 127 17882
spec 17881 461 17883
mp 460 17884 3455
mp 17879 17885 3455
mp 8979 17875 17886
intro 17887
intro 17888
gen 17889
mp 468 17867 17890
= 3128 142
imp 17892 89
all 17893
imp 17894 89
imp 11427 123
imp 16044 17896
spec 139 605 17882
spec 17897 127 17898
* 651 612
s 17900
= 7 17901
imp 17902 89
all 17903
imp 17904 89
* 1 17901
+ 17906 5
= 780 17907
imp 17908 89
all 17909
imp 17910 89
imp 17911 89
imp 17905 17912
imp 17913 89
= 8 780
imp 17915 89
all 17916
imp 17917 89
imp 17914 17918
imp 822 3861
all 17920
= 8 1334
imp 17922 89
all 17923
imp 17924 89
imp 17001 17925
all 17926
all 17927
spec 649 605 3455
spec 17928 461 17929
spec 17921 17 17930
spec 17919 1 17931
mp 15839 17932 3455
mp 17871 17899 17933
mp 17895 17934 3455
mp 460 17891 17935
imp 15927 17789
imp 6675 17937
all 17938
all 17939
imp 17940 89
all 17941
imp 17942 89
spec 17941 1 3455
= 5 461
imp 17945 89
= 755 612
imp 17947 89
all 17948
imp 17949 89
= 605 17114
imp 17951 89
all 17952
imp 17953 89
imp 17954 89
imp 17113 17955
imp 17956 89
= 142 17114
imp 17958 89
all 17959
imp 17960 89
imp 17961 89
imp 17113 17962
imp 17963 89
imp 17957 17964
imp 17950 17965
= 461 15897
imp 17967 89
all 17968
imp 17969 89
imp 17970 89
imp 15895 17971
imp 17972 89
imp 17819 17973
imp 1265 17974
all 17975
spec 17976 5 3455
spec 17966 1 17977
mp 773 17978 3455
* 395 1334
s 17980
= 7 17981
imp 17982 89
all 17983
imp 17984 89
* 1 17981
+ 17986 5
= 1596 17987
imp 17988 89
all 17989
imp 17990 89
imp 17991 89
imp 17985 17992
imp 17993 89
imp 17994 17957
imp 17950 17995
imp 15951 17819
imp 1265 17997
all 17998
spec 17999 5 3455
spec 17996 1 18000
mp 773 18001 3455
mp 15904 18002 3455
mp 17534 17979 18003
intro 18004
spec 16046 461 16047
spec 16053 461 16054
mp 867 18007 3455
mp 5017 18006 18008
mp 17946 18009 3455
mp 773 18005 18010
mp 17426 3455 18011
intro 18012
* 6 780
s 18014
= 184 18015
imp 18016 89
all 18017
imp 18018 89
* 1 18015
+ 18020 17
= 142 18021
imp 18022 89
all 18023
imp 18024 89
imp 18025 89
imp 18019 18026
imp 18027 89
subst 1719 5 461 3455 6432
* 863 813
s 18030
= 7 18031
imp 18032 89
all 18033
imp 18034 89
* 1 18031
+ 18036 5
= 1334 18037
imp 18038 89
all 18039
imp 18040 89
imp 18041 89
imp 18035 18042
imp 18043 89
* 1381 780
s 18045
= 7 18046
imp 18047 89
all 18048
imp 18049 89
* 1 18046
+ 18051 5
= 142 18052
imp 18053 89
all 18054
imp 18055 89
imp 18056 89
imp 18050 18057
imp 18058 89
= 652 18031
imp 18060 89
all 18061
imp 18062 89
+ 18036 142
= 1334 18064
imp 18065 89
all 18066
imp 18067 89
imp 18068 89
imp 18063 18069
imp 18070 89
* 1381 1334
s 18072
= 2388 18073
imp 18074 89
all 18075
imp 18076 89
* 1 18073
+ 18078 461
= 1596 18079
imp 18080 89
all 18081
imp 18082 89
imp 18083 89
imp 18077 18084
imp 18085 89
= 7 18073
imp 18087 89
all 18088
imp 18089 89
+ 18078 5
= 1596 18091
imp 18092 89
all 18093
imp 18094 89
imp 18095 89
imp 18090 18096
imp 18097 89
imp 18098 3926
imp 18086 18099
* 2540 1596
s 18101
= 184 18102
imp 18103 89
all 18104
imp 18105 89
* 1 18102
+ 18107 17
= 2426 18108
imp 18109 89
all 18110
imp 18111 89
imp 18112 89
imp 18106 18113
imp 18114 89
= 7 18102
imp 18116 89
all 18117
imp 18118 89
+ 18107 5
= 2426 18120
imp 18121 89
all 18122
imp 18123 89
imp 18124 89
imp 18119 18125
imp 18126 89
imp 18127 119
imp 18115 18128
all 18129
* 395 2426
s 18131
= 184 18132
imp 18133 89
all 18134
imp 18135 89
* 1 18132
+ 18137 17
= 2389 18138
imp 18139 89
all 18140
imp 18141 89
imp 18142 89
imp 18136 18143
imp 18144 89
= 7 18132
imp 18146 89
all 18147
imp 18148 89
+ 18137 5
= 2389 18150
imp 18151 89
all 18152
imp 18153 89
imp 18154 89
imp 18149 18155
imp 18156 89
imp 18157 119
imp 18145 18158
all 18159
all 18160
= 2418 555
imp 18162 89
all 18163
imp 18164 89
imp 18165 89
imp 553 18166
imp 18167 89
= 2418 707
imp 18169 89
all 18170
imp 18171 89
imp 18172 89
imp 706 18173
imp 18174 89
imp 18175 119
imp 18168 18176
all 18177
all 18178
all 18179
spec 720 813 3455
spec 18180 780 18181
spec 18161 461 18182
spec 18130 127 18183
spec 18100 1 18184
mp 18071 18185 3455
mp 18044 18186 3455
subst 18059 127 1 18187 3455
intro 18188
* 6 1334
s 18190
= 184 18191
imp 18192 89
all 18193
imp 18194 89
* 1 18191
+ 18196 17
= 1596 18197
imp 18198 89
all 18199
imp 18200 89
imp 18201 89
imp 18195 18202
imp 18203 89
subst 3121 461 5 18029 5387
subst 18204 5 461 18205 3455
mp 18044 18189 18206
subst 18028 461 5 18029 18207
mp 17426 3455 18208
intro 18209
mp 17946 18013 18210
intro 18211
dne 18212
intro 18213
intro 18214
gen 18215
gen 18216
mp 17730 17944 18217
intro 18218
intro 18219
mp 17752 3455 3455
intro 18221
intro 18222
mp 17754 3455 18223
intro 18224
dne 18225
mp 17752 18220 18226
intro 18227
mp 17748 3455 3455
intro 18229
intro 18230
mp 17754 3455 18231
intro 18232
dne 18233
mp 17748 18228 18234
intro 18235
mp 17755 18236 3455
mp 17943 3455 18237
intro 18238
gen 18239
mp 17757 17936 18240
intro 18241
dne 18242
mp 17733 3455 18243
intro 18244
gen 18245
mp 17709 17726 18246
intro 18247
dne 18248
mp 17707 3455 18249
intro 18250
gen 18251
mp 17656 17700 18252
intro 18253
dne 18254
intro 18255
= 25 183
imp 18257 89
all 18258
imp 18259 89
imp 201 123
imp 18260 18261
spec 139 208 17882
spec 18262 17 18263
spec 117 1 3455
mp 117 18264 18265
mp 516 18266 3455
mp 376 18256 18267
intro 18268
intro 18269
gen 18270
mp 17675 17699 18271
mp 17659 17662 18272
intro 18273
intro 18274
intro 18275
gen 18276
gen 18277
gen 18278
gen 18279
mp 754 17650 18280
intro 18281
+ 563 5
= 18283 461
imp 18284 89
all 18285
imp 18286 89
imp 18287 89
imp 706 18288
imp 18289 89
+ 563 17
= 18291 461
imp 18292 89
all 18293
imp 18294 89
imp 18295 89
imp 553 18296
imp 18297 89
= 755 17735
imp 18299 89
all 18300
imp 18301 89
* 17735 1
+ 18303 127
= 18304 605
imp 18305 89
all 18306
imp 18307 89
imp 18308 89
imp 18302 18309
imp 18310 89
= 7 17735
imp 18312 89
all 18313
imp 18314 89
+ 18303 5
= 18316 605
imp 18317 89
all 18318
imp 18319 89
imp 18320 89
imp 18315 18321
imp 18322 89
imp 18323 2097
imp 18311 18324
* 17762 1
+ 18326 17
= 18327 612
imp 18328 89
all 18329
imp 18330 89
imp 18331 89
imp 17766 18332
imp 18333 89
= 7 17762
imp 18335 89
all 18336
imp 18337 89
+ 18326 5
= 18339 612
imp 18340 89
all 18341
imp 18342 89
imp 18343 89
imp 18338 18344
imp 18345 89
imp 18346 119
imp 18334 18347
all 18348
= 677 780
imp 18350 89
all 18351
imp 18352 89
imp 18353 89
imp 676 18354
imp 18355 89
= 401 780
imp 18357 89
all 18358
imp 18359 89
imp 18360 89
imp 399 18361
imp 18362 89
imp 18363 119
imp 18356 18364
all 18365
all 18366
spec 696 142 3455
spec 18367 278 18368
spec 18349 5 18369
spec 18325 1 18370
+ 17740 5
= 605 18372
imp 18373 89
all 18374
imp 18375 89
imp 18376 89
imp 18315 18377
imp 18378 89
imp 18379 18323
* 607 1
+ 18381 5
= 18382 612
imp 18383 89
all 18384
imp 18385 89
imp 18386 89
imp 611 18387
imp 18388 89
imp 621 18389
all 18390
= 780 285
imp 18392 89
all 18393
imp 18394 89
imp 18395 89
imp 283 18396
imp 18397 89
= 415 780
imp 18399 89
all 18400
imp 18401 89
imp 18402 89
imp 283 18403
imp 18404 89
imp 18398 18405
all 18406
all 18407
spec 701 142 3455
spec 18408 127 18409
spec 18391 17 18410
spec 18380 5 18411
mp 562 18412 3455
mp 18298 18371 18413
spec 18380 1 18411
mp 714 18415 3455
mp 18290 18414 18416
intro 18417
intro 18418
gen 18419
gen 18420
gen 18421
gen 18422
gen 18423
mp 721 18282 18424
intro 18425
mp 283 3455 3455
intro 18427
intro 18428
mp 291 3455 18429
intro 18430
dne 18431
mp 283 3455 18432
mp 289 3455 3455
intro 18434
intro 18435
mp 291 3455 18436
intro 18437
dne 18438
spec 18293 1 3455
* 521 5
+ 18441 17
= 18442 1
subst 2732 142 285 3455 5530
= 18442 42
= 563 554
spec 66 279 3455
spec 18446 1 18447
refl 415
law 18449
subst 18445 414 284 18448 18450
subst 18443 285 142 18444 18451
mp 416 18440 18452
intro 18453
mp 18295 3455 18454
intro 18455
gen 18456
mp 288 18439 18457
intro 18458
dne 18459
mp 419 18433 18460
intro 18461
intro 18462
gen 18463
gen 18464
gen 18465
gen 18466
mp 702 18426 18467
intro 18468
imp 663 89
all 18470
+ 658 17
= 659 18472
= 5505 10161
= 142 127
imp 18474 18475
spec 5514 17 5515
spec 18476 658 18477
+ 6909 142
= 18479 1
+ 6896 127
+ 6909 127
= 18481 18482
= 755 653
imp 18484 89
all 18485
imp 18486 89
= 652 863
imp 18488 89
all 18489
imp 18490 89
+ 1116 127
= 18492 605
+ 6896 142
= 18494 605
imp 18495 219
imp 18493 18496
imp 18491 18497
= 2388 1381
imp 18499 89
all 18500
imp 18501 89
+ 1269 142
= 18503 612
* 863 1
+ 18505 461
= 18506 612
imp 18507 219
imp 18504 18508
imp 18502 18509
all 18510
= 3877 2540
imp 18512 89
all 18513
imp 18514 89
+ 1382 461
= 18516 780
* 1381 1
+ 18518 17
= 18519 780
imp 18520 219
imp 18517 18521
imp 18515 18522
all 18523
all 18524
= 652 2505
imp 18526 89
all 18527
imp 18528 89
+ 2541 127
= 18530 813
* 2540 1
+ 18532 17
= 18533 813
imp 18534 219
imp 18531 18535
imp 18529 18536
all 18537
all 18538
all 18539
all 9027
spec 671 461 3455
spec 18541 142 18542
spec 18540 17 18543
spec 18525 127 18544
spec 18511 1 18545
spec 18498 5 18546
mp 18487 18547 3455
mp 663 18548 3455
mp 660 18549 3455
mp 123 11859 18550
= 2388 863
imp 18552 89
all 18553
imp 18554 89
= 18479 605
= 18481 605
imp 18557 376
imp 18556 18558
imp 18555 18559
= 3877 1381
imp 18561 89
all 18562
imp 18563 89
+ 1269 461
= 18565 612
+ 18505 142
= 18567 612
imp 18568 219
imp 18566 18569
imp 18564 18570
all 18571
= 2368 2540
imp 18573 89
all 18574
imp 18575 89
+ 1382 605
= 18577 780
imp 18578 18521
imp 18576 18579
all 18580
all 18581
spec 18540 127 18543
spec 18582 17 18583
spec 18572 5 18584
spec 18560 1 18585
mp 657 18586 3455
mp 660 18587 3455
mp 663 18588 3455
mp 219 18551 18589
subst 1719 5 1 18590 6432
subst 1783 1 5 18591 6769
refl 18472
law 18593
subst 18483 5 1 18592 18594
= 1 18492
refl 662
law 18597
subst 18596 662 461 3455 18598
subst 5375 662 18472 18595 18599
subst 18480 461 18472 18600 3455
mp 18473 18478 18601
mp 6908 3455 18602
intro 18603
gen 18604
mp 18471 3455 18605
intro 18606
dne 18607
mp 37 3455 18608
intro 18609
gen 18610
mp 680 3455 18611
intro 18612
dne 18613
intro 18614
mp 688 3455 3455
intro 18616
intro 18617
mp 690 3455 18618
intro 18619
dne 18620
mp 688 18615 18621
intro 18622
mp 399 3455 3455
intro 18624
intro 18625
mp 690 3455 18626
intro 18627
dne 18628
mp 399 18623 18629
intro 18630
mp 691 18631 3455
intro 18632
mp 681 3455 3455
intro 18634
intro 18635
mp 683 3455 18636
intro 18637
dne 18638
mp 681 18633 18639
intro 18640
intro 11161
intro 18642
mp 683 3455 18643
intro 18644
dne 18645
mp 676 18641 18646
intro 18647
mp 684 18648 3455
intro 18649
intro 18650
gen 18651
gen 18652
gen 18653
gen 18654
mp 697 18469 18655
intro 18656
s 18479
+ 18658 1
= 18659 18479
imp 18660 89
all 18661
imp 18662 89
spec 196 659 3455
+ 18492 1
= 18665 18479
imp 18666 89
all 18667
imp 18668 89
= 18659 18492
imp 18670 89
all 18671
imp 18672 89
+ 11595 461
s 18674
+ 18675 1
* 863 17
+ 18677 142
= 18676 18678
imp 18679 89
all 18680
imp 18681 89
+ 18678 1
= 18683 5
imp 18684 89
all 18685
imp 18686 89
= 18676 5
imp 18688 89
all 18689
imp 18690 89
imp 18687 18691
imp 18682 18692
* 1381 142
+ 18694 605
s 18695
+ 18696 1
= 18697 17
imp 18698 89
all 18699
imp 18700 89
= 18697 5
imp 18702 89
all 18703
imp 18704 89
imp 123 18705
imp 18701 18706
all 18707
s 659
spec 140 18709 3455
spec 18708 662 18710
spec 18693 659 18711
+ 6909 653
+ 18713 1
= 18714 18492
imp 18715 89
all 18716
imp 18717 89
= 18659 18713
imp 18719 89
all 18720
imp 18721 89
+ 11595 863
= 18676 18723
imp 18724 89
all 18725
imp 18726 89
+ 18723 1
= 18728 5
imp 18729 89
all 18730
imp 18731 89
imp 18732 18691
imp 18727 18733
+ 658 651
spec 18708 18735 18710
spec 18734 662 18736
+ 6909 651
+ 18738 1
= 18739 18713
imp 18740 89
all 18741
imp 18742 89
= 18659 18738
imp 18744 89
all 18745
imp 18746 89
+ 11595 653
= 18676 18748
imp 18749 89
all 18750
imp 18751 89
+ 18748 1
= 18753 5
imp 18754 89
all 18755
imp 18756 89
imp 18757 18691
imp 18752 18758
+ 658 395
spec 18708 18760 18710
spec 18759 18735 18761
= 18709 18760
= 18658 1
imp 18764 18691
spec 125 18709 3455
spec 18765 18760 18766
= 1 18738
addS 658 127
law 18769
refl 18760
law 18771
subst 18768 18760 18709 18770 18772
mp 18763 18767 18773
mp 18747 18762 18774
+ 6909 1
= 18776 6909
imp 18777 89
all 18778
imp 18779 89
+ 11595 1
= 18781 11595
imp 18782 89
all 18783
imp 18784 89
+ 11595 5
= 18753 18786
imp 18787 89
all 18788
imp 18789 89
imp 3485 18790
imp 18785 18791
+ 18694 1
= 18793 18694
imp 18794 89
all 18795
imp 18796 89
+ 18694 17
+ 18798 1
+ 18694 5
= 18799 18800
imp 18801 89
all 18802
imp 18803 89
imp 123 18804
imp 18797 18805
all 18806
+ 16223 1
= 18808 127
imp 18809 89
all 18810
imp 18811 89
+ 16223 17
+ 18813 1
= 18814 150
imp 18815 89
all 18816
imp 18817 89
imp 123 18818
imp 18812 18819
all 18820
all 18821
spec 159 658 3455
spec 18822 658 18823
spec 18807 395 18824
spec 18792 651 18825
spec 107 658 3455
mp 18780 18826 18827
mp 657 18828 3455
mp 18743 18775 18829
mp 18722 18737 18830
+ 1116 1
= 18832 18492
imp 18833 89
all 18834
imp 18835 89
= 18714 1116
imp 18837 89
all 18838
imp 18839 89
= 18728 18677
imp 18841 89
all 18842
imp 18843 89
+ 18677 1
= 18845 5
imp 18846 89
all 18847
imp 18848 89
imp 18849 18732
imp 18844 18850
+ 18694 1381
+ 18852 1
= 18853 17
imp 18854 89
all 18855
imp 18856 89
= 18853 5
imp 18858 89
all 18859
imp 18860 89
imp 123 18861
imp 18857 18862
all 18863
spec 140 18735 3455
spec 18864 661 18865
spec 18851 662 18866
* 653 183
+ 18868 1
= 18869 1116
imp 18870 89
all 18871
imp 18872 89
= 18714 18868
imp 18874 89
all 18875
imp 18876 89
* 863 395
= 18728 18878
imp 18879 89
all 18880
imp 18881 89
+ 18878 1
= 18883 5
imp 18884 89
all 18885
imp 18886 89
imp 18887 18732
imp 18882 18888
* 651 6
spec 18864 18890 18865
spec 18889 661 18891
= 18735 18890
= 18713 1
imp 18894 18732
spec 125 18735 3455
spec 18895 18890 18896
= 1 18868
mulS 651 5
law 18899
refl 18890
law 18901
subst 18898 18890 18735 18900 18902
mp 18893 18897 18903
mp 18877 18892 18904
= 18883 1269
imp 18906 89
all 18907
imp 18908 89
imp 8062 18909
imp 11594 18910
= 2368 1381
imp 18912 89
all 18913
imp 18914 89
* 1381 17
+ 18916 1
= 18917 1382
imp 18918 89
all 18919
imp 18920 89
imp 123 18921
imp 18915 18922
all 18923
= 3757 127
imp 18925 89
all 18926
imp 18927 89
* 2540 17
+ 18929 1
= 18930 163
imp 18931 89
all 18932
imp 18933 89
imp 123 18934
imp 18928 18935
all 18936
all 18937
spec 172 651 3455
spec 18938 651 18939
spec 18924 6 18940
spec 18911 1 18941
mp 11590 18942 11629
mp 201 18943 3455
mp 18873 18905 18944
mp 18840 18867 18945
= 662 662
spec 18834 17 3455
mp 18947 18948 18598
intro 18949
mp 18836 18946 18950
mp 18718 18831 18951
mp 18673 18712 18952
= 662 659
= 18492 1
imp 18955 18687
spec 125 662 3455
spec 18956 659 18957
= 1 18479
refl 659
law 18960
subst 18959 659 461 3455 18961
subst 18955 461 659 18962 3455
mp 18954 18958 18963
mp 18669 18953 18964
mp 18663 18664 18965
intro 18966
imp 219 89
spec 251 1 3455
spec 250 5 18969
mp 18968 18970 3455
mp 201 18967 18971
intro 18972
dne 18973
intro 18974
intro 18975
intro 18976
gen 18977
gen 18978
gen 18979
gen 18980
gen 18981
gen 18982
mp 672 18657 18983
intro 18984
+ 5 284
= 18986 142
spec 8039 284 3455
* 5 521
+ 17 18989
= 18990 1
spec 6402 284 6403
subst 18991 285 142 18444 18992
mp 18987 18988 18993
intro 18994
mp 8041 3455 18995
intro 18996
gen 18997
mp 288 18439 18998
intro 18999
dne 19000
intro 19001
gen 19002
gen 19003
gen 19004
gen 19005
mp 650 18985 19006
intro 19007
s 9051
* 19009 1
* 17735 17
s 19011
= 19010 19012
imp 19013 89
all 19014
imp 19015 89
imp 2050 19016
all 19017
imp 19018 89
all 19019
imp 219 465
imp 341 19021
all 19022
* 6 605
s 19024
* 19025 1
* 15826 17
s 19027
= 19026 19028
imp 19029 89
all 19030
imp 19031 89
imp 516 19032
all 19033
imp 19034 89
all 19035
imp 19036 89
imp 19023 19037
imp 456 19038
spec 535 17 3455
spec 19039 5 19040
mp 586 19041 3455
mp 593 19042 3455
+ 17740 127
= 5 19044
imp 19045 89
all 19046
imp 19047 89
imp 19048 89
imp 18302 19049
imp 19050 89
imp 789 17426
imp 773 19052
all 19053
all 19054
imp 19055 89
imp 19051 19056
imp 19057 89
imp 19058 89
all 19059
imp 19060 89
s 18441
* 520 461
+ 19063 17
* 19062 19064
+ 461 19065
= 19066 555
imp 19067 89
all 19068
imp 19069 89
imp 19070 89
imp 553 19071
imp 19072 89
* 17762 127
s 19074
* 17761 612
+ 19076 142
* 19075 19077
+ 612 19078
= 19079 614
imp 19080 89
all 19081
imp 19082 89
imp 19083 89
imp 611 19084
imp 19085 89
imp 621 19086
imp 604 19087
all 19088
all 19089
imp 19090 89
imp 19073 19091
imp 19092 89
s 414
* 278 142
+ 19095 5
* 19094 19096
+ 142 19097
spec 19059 19098 3455
= 25 520
imp 19100 89
all 19101
imp 19102 89
imp 136 16052
spec 190 5 3455
spec 19104 278 19105
= 143 520
imp 19107 89
all 19108
imp 19109 89
imp 5764 136
imp 8971 19111
imp 123 725
imp 1414 19113
all 19114
spec 140 5 3455
spec 19115 127 19116
spec 19112 278 19117
mp 7959 19118 3455
+ 15729 1
= 19120 520
imp 19121 89
all 19122
imp 19123 89
= 143 15729
imp 19125 89
all 19126
imp 19127 89
* 51 461
= 1429 19129
imp 19130 89
all 19131
imp 19132 89
+ 19129 1
= 19134 5
imp 19135 89
all 19136
imp 19137 89
imp 19138 5764
imp 19133 19139
spec 7168 11722 7169
spec 19140 278 19141
= 127 11722
spec 10740 11722 10741
= 1 15729
spec 56 127 3455
refl 11722
law 19147
subst 19145 11722 127 19146 19148
mp 19143 19144 19149
mp 19128 19142 19150
= 143 142
imp 19152 89
all 19153
imp 19154 89
= 19134 658
imp 19156 89
all 19157
imp 19158 89
imp 5764 19159
imp 8927 19160
= 328 653
imp 19162 89
all 19163
imp 19164 89
+ 11324 1
= 19166 1116
imp 19167 89
all 19168
imp 19169 89
imp 123 19170
imp 19165 19171
all 19172
= 19166 163
imp 19174 89
all 19175
imp 19176 89
imp 123 19177
imp 586 19178
all 19179
all 19180
spec 172 51 3455
spec 19181 183 19182
spec 19173 127 19183
spec 19161 127 19184
spec 332 17 3455
mp 8923 19185 19186
spec 107 127 3455
mp 19155 19187 19188
mp 19124 19151 19189
mp 19110 19119 19190
mp 19103 19106 19191
mp 553 3455 19192
* 1 19096
+ 19194 142
* 19195 279
+ 19196 5
= 19098 19197
spec 19068 19195 3455
s 563
* 19200 19064
+ 461 19201
* 1 19064
+ 19203 461
* 19204 521
+ 19205 17
= 19202 19206
s 18303
* 17734 605
+ 19209 5
* 19208 19210
+ 605 19211
* 1 19210
+ 19213 605
* 19214 17735
+ 19215 5
= 19212 19216
all 19217
s 18326
* 17761 17
+ 19220 5
* 19219 19221
+ 17 19222
* 1 19221
+ 19224 17
* 19225 17762
+ 19226 5
= 19223 19227
all 19228
all 19229
spec 548 278 3455
spec 19230 142 19231
spec 19218 5 19232
spec 19207 1 19233
mp 19198 19199 19234
intro 19235
mp 19070 19193 19236
intro 19237
mp 19073 3455 19238
= 18381 19078
imp 19240 89
all 19241
imp 19242 89
* 16976 1
= 19244 5
imp 19245 89
all 19246
imp 19247 89
+ 780 5
= 19249 17013
imp 19250 89
all 19251
imp 19252 89
imp 19253 89
imp 17012 19254
imp 19255 89
imp 19248 19256
imp 17020 19257
+ 19209 127
* 19012 19259
= 184 17022
imp 19261 89
all 19262
imp 19263 89
+ 17027 17
= 813 19265
imp 19266 89
all 19267
imp 19268 89
imp 19269 89
imp 19264 19270
imp 19271 89
* 17022 1
= 19273 5
imp 19274 89
all 19275
imp 19276 89
+ 813 5
= 19278 19265
imp 19279 89
all 19280
imp 19281 89
imp 19282 89
imp 19264 19283
imp 19284 89
imp 19277 19285
imp 19272 19286
all 19287
= 184 17542
imp 19289 89
all 19290
imp 19291 89
+ 17547 17
= 1334 19293
imp 19294 89
all 19295
imp 19296 89
imp 19297 89
imp 19292 19298
imp 19299 89
* 17542 1
= 19301 5
imp 19302 89
all 19303
imp 19304 89
+ 1334 5
= 19306 19293
imp 19307 89
all 19308
imp 19309 89
imp 19310 89
imp 19292 19311
imp 19312 89
imp 19305 19313
imp 19300 19314
all 19315
all 19316
= 1596 555
imp 19318 89
all 19319
imp 19320 89
imp 19321 89
imp 553 19322
imp 19323 89
+ 1596 5
= 19325 555
imp 19326 89
all 19327
imp 19328 89
imp 19329 89
imp 553 19330
imp 19331 89
imp 567 19332
imp 19324 19333
all 19334
all 19335
all 19336
spec 581 605 3455
spec 19337 461 19338
spec 19317 5 19339
spec 19288 1 19340
spec 19258 19260 19341
mp 621 19342 3455
= 18381 19075
imp 19344 89
all 19345
imp 19346 89
* 863 612
s 19348
* 19349 142
s 19350
= 19244 19351
imp 19352 89
all 19353
imp 19354 89
* 19351 5
= 19244 19356
imp 19357 89
all 19358
imp 19359 89
imp 19355 19360
= 19273 17
imp 19362 89
all 19363
imp 19364 89
= 19273 69
imp 19366 89
all 19367
imp 19368 89
imp 19365 19369
all 19370
spec 361 19009 3455
spec 19371 19012 19372
spec 19361 19259 19373
* 6 612
s 19375
* 19376 1
= 19377 19351
imp 19378 89
all 19379
imp 19380 89
imp 8517 19381
spec 19382 5 3455
mp 604 19383 3455
mp 19347 19374 19384
mp 19243 19343 19385
intro 19386
intro 19387
gen 19388
gen 19389
mp 19090 19239 19390
intro 19391
mp 19093 19099 19392
intro 19393
mp 19061 3455 19394
intro 19395
gen 19396
mp 19020 19043 19397
intro 19398
dne 19399
intro 19400
intro 19401
intro 19402
gen 19403
gen 19404
gen 19405
gen 19406
mp 645 19008 19407
intro 19408
mp 553 3455 3455
intro 19410
intro 19411
mp 561 3455 19412
intro 19413
dne 19414
mp 553 3455 19415
mp 559 3455 3455
intro 19417
intro 19418
mp 561 3455 19419
intro 19420
dne 19421
+ 605 17
= 19423 19044
imp 19424 89
all 19425
imp 19426 89
= 18303 17
imp 19428 89
all 19429
+ 17767 142
= 2889 19431
imp 19432 89
all 19433
imp 19434 89
* 8 17735
+ 19436 127
= 19423 19437
spec 19433 8 3455
* 18 17762
+ 19440 142
= 10161 19441
* 5 17735
+ 19443 127
subst 3283 605 19444 3455 5347
* 17 17762
+ 19446 142
+ 19447 1
= 19448 19441
* 17762 5
= 1 19450
refl 18303
law 19452
subst 19451 18303 17 3455 19453
subst 1871 17 18303 19454 6918
+ 19447 19450
= 19456 1
* 1 7621
* 5 7621
+ 909 127
+ 19459 19460
+ 5 19461
+ 4787 19462
+ 19458 19463
+ 1 19464
= 1 19441
= 19441 1
+ 19459 909
+ 5 19468
+ 4787 19469
+ 19458 19470
+ 1 19471
+ 19472 127
* 5 7681
* 17 7681
+ 19475 9753
+ 17 19476
+ 1022 19477
+ 19474 19478
+ 5 19479
+ 19480 142
= 19481 1
+ 19471 127
+ 1 19483
+ 19479 142
+ 5 19485
= 19486 8
= 19485 1
+ 19470 127
+ 19458 19489
+ 19478 142
+ 19474 19491
+ 19474 1
= 19492 19493
= 19491 1
+ 19469 127
+ 4787 19496
+ 19477 142
+ 1022 19498
+ 1022 1
= 19499 19500
= 19498 1
+ 19468 127
+ 5 19503
+ 19476 142
+ 17 19505
= 19506 25
+ 19476 1
+ 9753 1
+ 19475 19509
= 19508 19510
* 605 612
* 127 19512
+ 19513 5
+ 19514 1
+ 19513 8
= 19515 19516
all 19517
spec 23 19459 3455
spec 19518 909 19519
spec 19511 127 19520
refl 19504
law 19522
subst 19507 19503 19461 19521 19523
+ 19477 1
+ 17 19508
= 19525 19526
spec 6345 19468 6346
spec 19527 127 19528
subst 19502 19504 19462 19524 19529
refl 19497
law 19531
subst 19501 19496 19462 19530 19532
+ 19478 1
+ 1022 19525
= 19534 19535
+ 9884 5
+ 19537 1
+ 9884 8
= 19538 19539
all 19540
spec 23 4787 3455
spec 19541 19469 19542
spec 19536 127 19543
subst 19495 19497 19463 19533 19544
refl 19490
law 19546
subst 19494 19489 19463 19545 19547
+ 19479 1
+ 19474 19534
= 19549 19550
* 17 19512
+ 19552 5
+ 19553 1
+ 19552 8
= 19554 19555
all 19556
spec 23 19458 3455
spec 19557 19470 19558
spec 19551 127 19559
subst 19488 19490 19464 19548 19560
refl 19484
law 19562
subst 19487 19483 19464 19561 19563
+ 19480 1
+ 5 19549
= 19565 19566
spec 23 1 3455
spec 22 19471 19568
spec 19567 127 19569
subst 19482 19484 19465 19564 19570
= 19441 5505
= 19440 1
+ 7621 461
+ 51 19574
* 13 19575
+ 7681 605
+ 51 19577
* 10571 19578
= 19579 1
+ 19458 4787
+ 1 19581
+ 19582 19469
+ 19474 1022
+ 5 19584
+ 19585 19477
= 19586 1
+ 19581 19469
+ 1 19588
+ 19584 19477
+ 5 19590
= 19591 8
+ 19584 1
+ 19474 19500
= 19593 19594
spec 19557 4787 19558
spec 19595 19469 19596
refl 19589
law 19598
subst 19592 19588 19471 19597 19599
+ 19585 1
+ 5 19593
= 19601 19602
spec 22 19581 19568
spec 19603 19469 19604
subst 19587 19589 19472 19600 19605
* 1 19575
* 5 19575
+ 19607 19608
* 5 19578
* 17 19578
+ 19610 19611
= 19612 1
+ 19582 19608
+ 19585 19611
= 19615 19601
= 19611 1
* 5 19574
+ 6583 19618
* 17 19577
+ 7385 19620
= 19621 1
+ 5 19618
+ 17 19620
= 19624 25
+ 7681 1
* 17 19626
+ 19475 70
= 19627 19628
* 127 8
+ 163 350
= 19630 19631
all 19632
spec 74 5 3455
spec 19633 7621 19634
spec 19629 461 19635
refl 19623
law 19637
subst 19625 19618 19468 19636 19638
+ 1 19620
= 19621 19640
refl 19619
law 19642
subst 19641 6583 5 14431 19643
subst 19622 19623 19469 19639 19644
* 17 328
+ 7385 70
= 19646 19647
spec 19633 51 19634
spec 19648 19574 19649
subst 19617 19619 19469 19645 19650
refl 19614
law 19652
subst 19616 19608 19469 19651 19653
+ 1 19611
= 19612 19655
= 19610 1
* 1 19574
+ 52 19658
* 5 19577
+ 6583 19660
= 19661 1
+ 1 19658
+ 5 19660
= 19664 8
* 5 19626
+ 19474 59
= 19666 19667
spec 73 7621 6593
spec 19668 461 19669
refl 19663
law 19671
subst 19665 19658 19581 19670 19672
+ 1 19660
= 19661 19674
refl 19659
law 19676
subst 19675 52 1 6601 19677
subst 19662 19663 19582 19673 19678
spec 6608 19574 6609
subst 19657 19659 19582 19679 19680
refl 19609
law 19682
subst 19656 19607 19582 19681 19683
subst 19613 19614 19583 19654 19684
* 10571 1
+ 59 70
= 19686 19687
spec 80 1 3455
spec 79 5 19689
spec 19688 19575 19690
subst 19580 19609 19583 19685 19691
subst 19580 19583 19472 19606 19692
* 13 17735
* 10571 17762
= 19695 19686
= 17762 1
+ 19574 51
+ 19577 51
= 19699 1
+ 51 461
+ 7621 19701
+ 7681 328
+ 51 19626
= 19703 19704
+ 19512 8
+ 19512 1
+ 5 19707
= 19706 19708
all 19709
spec 34 7621 3455
spec 19710 51 19711
spec 19705 461 19712
+ 7621 6530
+ 605 51
+ 7681 19715
= 19716 19626
spec 10233 51 10234
refl 19714
law 19719
subst 19717 6530 19701 19718 19720
+ 19577 1
+ 7681 1588
= 19722 19723
+ 19512 5
+ 19725 1
= 19726 19706
all 19727
spec 23 7621 3455
spec 19728 461 19729
spec 19724 51 19730
subst 19700 19714 19702 19721 19731
subst 19700 19702 19575 19713 19732
s 19574
= 1 19699
+ 19574 0
s 19736
+ 19577 0
s 19738
= 19739 208
add0 19574
law 19741
refl 19737
law 19743
subst 19740 19736 19574 19742 19744
addS 19574 0
law 19746
subst 19700 19737 19734 19745 19747
refl 19698
law 19749
subst 19735 19698 19734 19748 19750
= 17762 208
= 17761 1
* 6518 461
* 19701 605
= 19755 1
+ 461 7621
spec 10233 7621 10234
+ 19129 7621
* 51 605
+ 19760 7681
+ 1 7681
= 19761 19762
spec 56 461 3455
refl 19759
law 19765
subst 19763 19129 461 19764 19766
* 19701 1
+ 55 1368
= 19768 19769
spec 6509 142 6510
spec 19770 461 19771
subst 19756 19759 19757 19767 19772
subst 19756 19757 19574 19758 19773
= 17761 4764
= 653 1
= 1 6530
= 6530 1
+ 142 0
s 19779
= 6068 208
add0 142
law 19782
refl 19780
law 19784
subst 19781 19779 142 19783 19785
addS 142 0
law 19787
subst 19778 19780 651 19786 19788
refl 6332
law 19790
subst 19777 6332 651 19789 19791
subst 19776 6332 6518 6535 19792
refl 17734
law 19794
subst 19775 651 6518 19793 19795
subst 19753 19754 19574 19774 19796
refl 17735
law 19798
subst 19752 17734 19574 19797 19799
subst 19697 19734 19698 19751 19800
subst 19697 19698 19575 19733 19801
refl 19694
law 19803
subst 19696 17735 19575 19802 19804
= 19440 17767
refl 19436
law 19807
subst 19806 8 13 10593 19808
subst 19573 19694 19576 19805 19809
subst 19573 19576 19472 19693 19810
refl 19437
law 19812
subst 19572 19436 19472 19811 19813
subst 19467 19473 19465 19571 19814
subst 19466 19437 19465 19815 19813
+ 19462 19582
+ 9753 142
+ 19475 19818
+ 17 19819
+ 19820 19585
= 19821 1
+ 4787 19461
+ 19458 19823
+ 1 19824
+ 5 19825
+ 1022 19819
+ 19474 19827
+ 5 19828
+ 17 19829
= 19830 1
+ 5 19824
+ 1 19832
+ 17 19828
+ 5 19834
= 19835 8
= 19834 1
+ 5 19823
+ 19458 19838
+ 17 19827
+ 19474 19840
= 19841 19493
+ 17 19500
+ 1022 25
= 19843 19844
spec 6326 4787 6327
spec 19845 19461 19846
refl 19839
law 19848
subst 19842 19838 19463 19847 19849
+ 17 19493
+ 19474 25
= 19851 19852
spec 6326 19458 6327
spec 19853 19823 19854
subst 19837 19839 19464 19850 19855
refl 19833
law 19857
subst 19836 19832 19464 19856 19858
spec 6326 1 6327
spec 32 19824 19860
subst 19831 19833 19465 19859 19861
+ 19461 19582
+ 5 19863
+ 19819 19585
+ 17 19865
= 19866 25
= 19865 1
+ 4787 19460
+ 19458 19869
+ 1 19870
+ 19459 19871
+ 1022 19818
+ 19474 19873
+ 5 19874
+ 19475 19875
= 19876 1
+ 19459 19870
+ 1 19878
+ 19475 19874
+ 5 19880
= 19881 8
= 19880 1
+ 19459 19869
+ 19458 19884
+ 19475 19873
+ 19474 19886
= 19887 19493
+ 19475 19500
+ 19475 1
+ 1022 19890
= 19889 19891
+ 19513 1
+ 5 19893
= 19516 19894
all 19895
spec 34 19459 3455
spec 19896 4787 19897
spec 19892 19460 19898
refl 19885
law 19900
subst 19888 19884 19823 19899 19901
+ 19475 19493
+ 19474 19890
= 19903 19904
spec 19896 19458 19897
spec 19905 19869 19906
subst 19883 19885 19824 19902 19907
refl 19879
law 19909
subst 19882 19878 19824 19908 19910
+ 19475 8
+ 5 19890
= 19912 19913
spec 19896 1 19897
spec 19914 19870 19915
subst 19877 19879 19825 19911 19916
+ 19460 19582
+ 19459 19918
+ 19818 19585
+ 19475 19920
= 19921 19890
= 19920 1
+ 4787 127
+ 19458 19924
+ 1 19925
+ 909 19926
+ 1022 142
+ 19474 19928
+ 5 19929
+ 9753 19930
= 19931 1
+ 909 19925
+ 1 19933
+ 9753 19929
+ 5 19935
= 19936 8
= 19935 1
+ 909 19924
+ 19458 19939
+ 9753 19928
+ 19474 19941
= 19942 19493
+ 9753 19500
+ 1022 19509
= 19944 19945
+ 9815 8
+ 9815 1
+ 5 19948
= 19947 19949
all 19950
spec 34 909 3455
spec 19951 4787 19952
spec 19946 127 19953
refl 19940
law 19955
subst 19943 19939 19869 19954 19956
+ 9753 19493
+ 19474 19509
= 19958 19959
spec 19951 19458 19952
spec 19960 19924 19961
subst 19938 19940 19870 19957 19962
refl 19934
law 19964
subst 19937 19933 19870 19963 19965
+ 9753 8
+ 5 19509
= 19967 19968
spec 19951 1 19952
spec 19969 19925 19970
subst 19932 19934 19871 19966 19971
+ 127 19582
+ 909 19973
+ 142 19585
+ 9753 19975
= 19976 19509
= 19975 1
+ 127 19581
+ 1 19979
+ 142 19584
+ 5 19981
= 19982 8
= 19981 1
+ 127 4787
+ 19458 19985
+ 142 1022
+ 19474 19987
= 19988 19493
spec 6335 4787 6336
refl 19986
law 19991
subst 19989 19985 19924 19990 19992
+ 142 19493
+ 19474 143
= 19994 19995
spec 6394 19458 6395
spec 19996 4787 19997
subst 19984 19986 19925 19993 19998
refl 19980
law 20000
subst 19983 19979 19925 19999 20001
spec 6394 1 6395
spec 6525 19581 20003
subst 19978 19980 19926 20002 20004
refl 19974
law 20006
subst 19977 19973 19926 20005 20007
+ 19818 1
+ 9753 143
= 20009 20010
+ 9815 5
+ 20012 1
= 20013 19947
all 20014
spec 23 909 3455
spec 20015 127 20016
spec 20011 19582 20017
subst 19923 19974 19927 20008 20018
subst 19923 19927 19871 19972 20019
refl 19919
law 20021
subst 19922 19918 19871 20020 20022
+ 19819 1
+ 19475 20009
= 20024 20025
spec 19518 19460 19519
spec 20026 19582 20027
subst 19868 19919 19872 20023 20028
subst 19868 19872 19825 19917 20029
refl 19864
law 20031
subst 19867 19863 19825 20030 20032
+ 19820 1
+ 17 20024
= 20034 20035
spec 6345 19461 6346
spec 20036 19582 20037
subst 19822 19864 19826 20033 20038
subst 19822 19826 19465 19862 20039
+ 19462 18303
+ 19820 19450
= 20042 20034
= 19450 1
* 19575 1
* 19578 5
= 20046 1
* 19574 1
+ 55 20048
* 19577 5
+ 259 20050
= 20051 1
+ 1 20048
+ 5 20050
= 20054 8
= 20050 1
+ 13912 1368
* 7681 5
+ 20058 4795
= 20059 1
+ 19458 1368
+ 19474 4795
= 20062 19493
refl 20061
law 20064
subst 20063 1368 4787 4798 20065
= 20059 10890
= 20058 1
* 142 4787
* 461 1022
= 20070 1
* 6437 461
* 909 1
* 5 1368
= 20073 20074
spec 85 142 4761
spec 20075 461 20076
* 1513 461
* 1956 605
= 20079 4764
refl 20078
law 20081
subst 20080 1513 6437 6468 20082
= 1 20079
spec 15382 1 15383
spec 7861 461 20085
subst 20084 20078 20069 20086 20082
subst 20071 20078 20072 20083 20087
subst 20071 20072 19458 20077 20088
* 461 4795
= 20090 1368
refl 13913
law 20092
subst 20091 1368 4787 4798 20093
* 7681 1
* 461 1639
= 20095 20096
spec 15382 461 15383
spec 20097 1 20098
subst 20068 13913 20069 20094 20099
subst 20068 20069 19458 20089 20100
refl 20057
law 20102
subst 20067 13912 19458 20101 20103
subst 20060 20061 19581 20066 20104
* 19577 1
+ 20095 1639
= 20106 20107
* 19725 1
* 19512 1
+ 20110 59
= 20109 20111
all 20112
spec 80 7621 3455
spec 20113 461 20114
spec 20108 1 20115
subst 20056 20057 19581 20105 20116
refl 20053
law 20118
subst 20055 20048 19581 20117 20119
+ 1 20050
= 20051 20121
refl 20049
law 20123
subst 20122 55 1 6498 20124
subst 20052 20053 19582 20120 20125
* 19578 1
+ 55 20106
= 20127 20128
spec 6509 19574 6510
spec 20129 1 20130
subst 20047 20049 19582 20126 20131
= 19450 64
subst 20133 17735 19575 19802 19453
subst 20044 20045 19582 20132 20134
refl 20041
law 20136
subst 20043 18303 19582 20135 20137
+ 1 19450
= 19456 20139
= 19447 1
= 19447 5505
= 19446 1
= 19446 70
refl 19443
law 20145
subst 20144 17735 19575 19802 20146
subst 20143 19608 19469 19651 20147
refl 19444
law 20149
subst 20142 19443 19469 20148 20150
subst 20141 19496 19462 19530 20151
+ 19444 18303
refl 20153
law 20154
subst 20140 19444 19462 20152 20155
subst 19457 20041 19817 20138 20156
subst 19457 19817 19465 20040 20157
subst 19457 19465 19437 19816 20158
subst 19449 18303 17 19455 20159
subst 19442 19444 605 19445 20160
mp 19438 19439 20161
intro 20162
mp 19435 3455 20163
intro 20164
gen 20165
mp 19430 3455 20166
intro 20167
dne 20168
mp 19427 3455 20169
intro 20170
gen 20171
mp 558 19422 20172
intro 20173
dne 20174
mp 572 19416 20175
intro 20176
intro 20177
intro 20178
gen 20179
gen 20180
gen 20181
gen 20182
gen 20183
mp 582 19409 20184
intro 20185
* 756 2083
+ 127 20187
= 20188 1
* 1 6462
* 127 127
* 17 20191
* 1 20192
+ 17 2210
+ 5 20194
+ 20193 20195
+ 7829 20196
+ 20190 20197
+ 64 20198
* 5 2083
+ 20200 127
* 20201 651
+ 20202 17
= 1 20203
= 20203 1
+ 20193 20194
+ 7829 20206
+ 20190 20207
+ 64 20208
+ 20209 5
* 5 2205
* 142 142
* 127 20212
* 5 20213
+ 127 7321
+ 20214 20215
+ 13881 20216
+ 20211 20217
+ 4757 20218
+ 20219 17
= 20220 1
+ 20208 5
+ 64 20222
+ 20218 17
+ 4757 20224
+ 4757 1
= 20225 20226
= 20224 1
+ 20207 5
+ 20190 20229
+ 20217 17
+ 20211 20231
+ 20211 1
= 20232 20233
= 20231 1
+ 20206 5
+ 7829 20236
+ 20216 17
+ 13881 20238
+ 13881 1
= 20239 20240
= 20238 1
+ 20194 5
+ 20193 20243
+ 20215 17
+ 20214 20245
+ 20214 1
= 20246 20247
= 20245 1
+ 5 2210
+ 17 20250
+ 127 25
+ 17 128
= 20252 20253
spec 6526 5 6527
spec 20254 2210 20255
+ 2210 5
+ 17 20257
+ 7321 17
+ 127 20259
= 20260 128
+ 7321 1
+ 1 7321
= 20262 20263
spec 15 2210 3455
spec 20264 5 20265
refl 20258
law 20267
subst 20261 20257 20250 20266 20268
+ 20215 1
+ 127 20262
= 20270 20271
spec 6544 2210 6545
spec 20272 5 20273
subst 20249 20258 20251 20269 20274
subst 20249 20251 20195 20256 20275
refl 20244
law 20277
subst 20248 20243 20195 20276 20278
+ 20216 1
+ 20214 20270
= 20280 20281
* 461 461
* 142 20283
* 17 20284
+ 20285 5
+ 20286 1
+ 20285 8
= 20287 20288
all 20289
spec 23 20193 3455
spec 20290 20194 20291
spec 20282 5 20292
subst 20242 20244 20196 20279 20293
refl 20237
law 20295
subst 20241 20236 20196 20294 20296
+ 20217 1
+ 13881 20280
= 20298 20299
* 17 7621
+ 20301 5
+ 20302 1
+ 20301 8
= 20303 20304
all 20305
spec 23 7829 3455
spec 20306 20206 20307
spec 20300 5 20308
subst 20235 20237 20197 20297 20309
refl 20230
law 20311
subst 20234 20229 20197 20310 20312
+ 20218 1
+ 20211 20298
= 20314 20315
* 17 973
+ 20317 5
+ 20318 1
+ 20317 8
= 20319 20320
all 20321
spec 23 20190 3455
spec 20322 20207 20323
spec 20316 5 20324
subst 20228 20230 20198 20313 20325
refl 20223
law 20327
subst 20227 20222 20198 20326 20328
+ 20219 1
+ 4757 20314
= 20330 20331
+ 20257 1
+ 2210 8
= 20333 20334
all 20335
spec 23 64 3455
spec 20336 20208 20337
spec 20332 5 20338
subst 20221 20223 20199 20329 20339
= 20203 42
= 20202 1
+ 7829 17
+ 64 20343
* 20344 6318
+ 13881 127
+ 4757 20346
* 20347 6518
= 20348 1
+ 64 20190
+ 20350 20207
+ 4757 20211
+ 20352 1
+ 4757 20233
= 20353 20354
spec 20336 20190 20337
spec 20355 20207 20356
* 64 6318
* 20343 6318
+ 20358 20359
* 4757 6518
* 20346 6518
+ 20361 20362
= 20363 1
+ 20350 20359
+ 20352 20362
= 20366 20353
= 20362 1
+ 7829 20193
+ 20369 20194
+ 13881 20214
+ 20371 1
+ 13881 20247
= 20372 20373
spec 20306 20193 20307
spec 20374 20194 20375
* 7829 6318
* 17 6318
+ 20377 20378
* 13881 6518
* 127 6518
+ 20380 20381
= 20382 1
+ 20369 20378
+ 20371 20381
= 20385 20372
= 20381 1
+ 7385 2210
* 127 51
+ 20389 7321
= 20390 20263
refl 20388
law 20392
subst 20391 7385 17 7386 20393
* 127 328
+ 20389 350
= 20395 20396
* 142 8
+ 1988 1513
= 20398 20399
all 20400
spec 74 17 3455
spec 20401 51 20402
spec 20397 127 20403
subst 20387 20388 20194 20394 20404
refl 20384
law 20406
subst 20386 20378 20194 20405 20407
+ 1 20381
= 20382 20409
= 20380 1
* 7829 51
* 7829 127
+ 20412 20413
* 13881 51
* 13881 142
+ 20415 20416
= 20417 1
+ 7829 20413
+ 13881 20416
= 20420 20240
= 20416 1
* 2210 127
* 1 20423
* 7321 142
* 5 20425
= 20426 59
spec 7910 127 7911
refl 20424
law 20429
subst 20427 20423 20192 20428 20430
* 13881 1
* 5 7908
= 20432 20433
spec 85 2210 4761
spec 20434 127 20435
subst 20422 20424 20193 20431 20436
refl 20419
law 20438
subst 20421 20413 20193 20437 20439
+ 1 20416
= 20417 20441
spec 53 7829 3455
refl 20414
law 20444
subst 20442 20412 7829 20443 20445
subst 20418 20419 20369 20440 20446
* 13881 328
+ 20415 20432
= 20448 20449
* 20301 8
* 20301 5
* 20301 1
+ 20452 20453
= 20451 20454
all 20455
spec 74 7829 3455
spec 20456 51 20457
spec 20450 127 20458
subst 20411 20414 20369 20447 20459
refl 20379
law 20461
subst 20410 20377 20369 20460 20462
subst 20383 20384 20370 20408 20463
* 20346 1
+ 20432 350
= 20465 20466
* 20302 1
+ 20453 59
= 20468 20469
all 20470
spec 80 7829 3455
spec 20471 17 20472
spec 20467 6318 20473
subst 20368 20379 20370 20464 20474
subst 20368 20370 20207 20376 20475
refl 20365
law 20477
subst 20367 20359 20207 20476 20478
+ 1 20362
= 20363 20480
= 20361 1
* 64 51
* 64 127
+ 20483 20484
* 4757 51
* 4757 142
+ 20486 20487
= 20488 1
+ 64 20484
+ 4757 20487
= 20491 20226
spec 4760 127 4762
refl 20490
law 20494
subst 20492 20484 20190 20493 20495
+ 1 20487
= 20488 20497
spec 53 64 3455
refl 20485
law 20500
subst 20498 20483 64 20499 20501
subst 20489 20490 20350 20496 20502
* 4757 328
+ 20486 4758
= 20504 20505
* 2210 8
* 2210 5
+ 20508 7873
= 20507 20509
all 20510
spec 74 64 3455
spec 20511 51 20512
spec 20506 127 20513
subst 20482 20485 20350 20503 20514
refl 20360
law 20516
subst 20481 20358 20350 20515 20517
subst 20364 20365 20351 20479 20518
* 20347 1
+ 4758 20465
= 20520 20521
* 20257 1
+ 7873 59
= 20523 20524
all 20525
spec 80 64 3455
spec 20526 20343 20527
spec 20522 6318 20528
subst 20349 20360 20351 20519 20529
subst 20349 20351 20209 20357 20530
* 20344 395
* 20347 651
= 20533 20520
= 651 1
= 1 6332
= 6332 1
= 19780 208
refl 14669
law 20539
subst 20538 8463 127 8465 20540
addS 127 0
law 20542
subst 20537 14669 395 20541 20543
refl 6330
law 20545
subst 20536 6330 395 20544 20546
subst 20535 6330 6318 6337 20547
refl 20532
law 20549
subst 20534 395 6318 20548 20550
* 1 651
= 20202 20552
= 20201 1
+ 64 7829
+ 20555 17
+ 4757 13881
+ 20557 1
+ 4757 20240
= 20558 20559
spec 20336 7829 20337
spec 20560 17 20561
= 20201 10161
= 20200 1
* 1 20250
* 5 25
+ 4757 59
= 20566 20567
spec 73 5 6593
spec 20568 2210 20569
= 20200 59
= 2083 1
= 2083 42
refl 538
law 20574
subst 20573 445 2210 7840 20575
subst 20572 20257 20250 20266 20576
refl 541
law 20578
subst 20571 538 20250 20577 20579
subst 20564 20565 20555 20570 20580
refl 542
law 20582
subst 20563 541 20555 20581 20583
subst 20554 20556 20344 20562 20584
refl 543
law 20586
subst 20553 542 20344 20585 20587
subst 20342 20532 20345 20551 20588
subst 20342 20345 20209 20531 20589
refl 544
law 20591
subst 20341 543 20209 20590 20592
subst 20205 20210 20199 20340 20593
subst 20204 544 20199 20594 20592
+ 20193 20250
+ 7829 20596
+ 20190 20597
+ 64 20598
+ 17 20599
+ 17 7321
+ 20214 20601
+ 13881 20602
+ 20211 20603
+ 4757 20604
+ 127 20605
= 20606 1
+ 17 20598
+ 64 20608
+ 127 20604
+ 4757 20610
= 20611 20226
= 20610 1
+ 17 20597
+ 20190 20614
+ 127 20603
+ 20211 20616
= 20617 20233
= 20616 1
+ 17 20596
+ 7829 20620
+ 127 20602
+ 13881 20622
= 20623 20240
= 20622 1
+ 20193 20251
+ 127 20601
+ 20214 20627
= 20628 20247
refl 20626
law 20630
subst 20629 20251 20195 20256 20631
+ 127 20247
+ 20214 128
= 20633 20634
spec 6526 20193 6527
spec 20635 20250 20636
subst 20625 20626 20196 20632 20637
refl 20621
law 20639
subst 20624 20620 20196 20638 20640
+ 127 20240
+ 13881 128
= 20642 20643
spec 6526 7829 6527
spec 20644 20596 20645
subst 20619 20621 20197 20641 20646
refl 20615
law 20648
subst 20618 20614 20197 20647 20649
+ 127 20233
+ 20211 128
= 20651 20652
spec 6526 20190 6527
spec 20653 20597 20654
subst 20613 20615 20198 20650 20655
refl 20609
law 20657
subst 20612 20608 20198 20656 20658
+ 127 20226
+ 4757 128
= 20660 20661
spec 6526 64 6527
spec 20662 20598 20663
subst 20607 20609 20199 20659 20664
= 20188 128
= 20187 1
+ 1 1143
+ 51 20668
* 20669 20250
+ 5 7579
+ 51 20671
* 20672 20601
= 20673 1
+ 20190 20369
+ 64 20675
+ 20250 20676
+ 20211 20371
+ 4757 20678
+ 20601 20679
= 20680 1
+ 20193 2210
+ 7829 20682
+ 20190 20683
+ 64 20684
+ 5 20685
+ 20214 7321
+ 13881 20687
+ 20211 20688
+ 4757 20689
+ 17 20690
= 20691 1
+ 5 20684
+ 64 20693
+ 17 20689
+ 4757 20695
= 20696 20226
= 20695 1
+ 5 20683
+ 20190 20699
+ 17 20688
+ 20211 20701
= 20702 20233
= 20701 1
+ 5 20682
+ 7829 20705
+ 17 20687
+ 13881 20707
= 20708 20240
+ 17 20247
+ 20214 25
= 20710 20711
spec 6326 20193 6327
spec 20712 2210 20713
refl 20706
law 20715
subst 20709 20705 20596 20714 20716
+ 17 20240
+ 13881 25
= 20718 20719
spec 6326 7829 6327
spec 20720 20682 20721
subst 20704 20706 20597 20717 20722
refl 20700
law 20724
subst 20703 20699 20597 20723 20725
+ 17 20233
+ 20211 25
= 20727 20728
spec 6326 20190 6327
spec 20729 20683 20730
subst 20698 20700 20598 20726 20731
refl 20694
law 20733
subst 20697 20693 20598 20732 20734
+ 17 20226
+ 4757 25
= 20736 20737
spec 6326 64 6327
spec 20738 20684 20739
subst 20692 20694 20599 20735 20740
+ 2210 20676
+ 5 20742
+ 7321 20679
+ 17 20744
= 20745 25
= 20744 1
+ 2210 20675
+ 64 20748
+ 7321 20678
+ 4757 20750
= 20751 20226
= 20750 1
+ 2210 20369
+ 20190 20754
+ 7321 20371
+ 20211 20756
= 20757 20233
= 20756 1
+ 2210 20193
+ 7829 20760
+ 7321 20214
+ 13881 20762
= 20763 20240
spec 20264 20193 20265
refl 20761
law 20766
subst 20764 20760 20682 20765 20767
+ 7321 20240
+ 13881 20262
= 20769 20770
+ 7621 8
+ 7621 1
+ 5 20773
= 20772 20774
all 20775
spec 34 2210 3455
spec 20776 7829 20777
spec 20771 20193 20778
subst 20759 20761 20683 20768 20779
refl 20755
law 20781
subst 20758 20754 20683 20780 20782
+ 7321 20233
+ 20211 20262
= 20784 20785
spec 20776 20190 20777
spec 20786 20369 20787
subst 20753 20755 20684 20783 20788
refl 20749
law 20790
subst 20752 20748 20684 20789 20791
+ 7321 20226
+ 4757 20262
= 20793 20794
spec 20776 64 20777
spec 20795 20675 20796
subst 20747 20749 20685 20792 20797
refl 20743
law 20799
subst 20746 20742 20685 20798 20800
+ 20601 1
+ 17 20262
= 20802 20803
spec 6345 2210 6346
spec 20804 20676 20805
subst 20681 20743 20686 20801 20806
subst 20681 20686 20599 20741 20807
* 51 20250
* 20668 20250
+ 20809 20810
* 51 20601
* 20671 20601
+ 20812 20813
= 20814 1
+ 20250 20810
+ 20601 20813
= 20817 20802
= 20813 1
+ 20190 20193
+ 20555 20820
+ 20211 20214
+ 20557 20822
= 20823 1
+ 7829 20820
+ 64 20825
+ 13881 20822
+ 4757 20827
= 20828 20226
+ 13881 20233
+ 20211 20240
= 20830 20831
+ 20301 1
+ 5 20833
= 20304 20834
all 20835
spec 34 7829 3455
spec 20836 20190 20837
spec 20832 20193 20838
refl 20826
law 20840
subst 20829 20825 20675 20839 20841
spec 20560 20820 20561
subst 20824 20826 20676 20842 20843
* 1143 20250
+ 20565 20845
* 5 20601
* 7579 20601
+ 20847 20848
= 20849 1
+ 20555 20845
+ 20557 20848
= 20852 20558
= 20848 1
* 1143 5
* 1143 2210
+ 20855 20856
* 7579 17
* 7579 7321
+ 20858 20859
= 20860 1
+ 20190 20856
+ 20211 20859
= 20863 20233
= 20859 1
* 127 2210
* 1 20866
* 142 7321
* 5 20868
= 20869 59
= 20868 1
* 445 127
* 2082 142
= 20873 6437
refl 20872
law 20875
subst 20874 445 2210 7840 20876
= 1 20873
* 142 350
= 7815 20879
spec 7862 17 7863
spec 20880 127 20881
subst 20878 20872 20866 20882 20876
subst 20871 20872 20423 20877 20883
subst 20871 20423 20192 20428 20884
refl 20867
law 20886
subst 20870 20866 20192 20885 20887
spec 7847 2210 7848
subst 20865 20867 20193 20888 20889
refl 20862
law 20891
subst 20864 20856 20193 20890 20892
+ 1 20859
= 20860 20894
= 20858 1
* 1 163
* 5 161
= 20898 59
refl 20897
law 20900
subst 20899 163 6462 13894 20901
spec 7847 5 7848
subst 20896 20897 20190 20902 20903
refl 20857
law 20905
subst 20895 20855 20190 20904 20906
subst 20861 20862 20820 20893 20907
* 7579 25
+ 20858 7845
= 20909 20910
* 2200 8
* 2200 5
* 2200 1
+ 20913 20914
= 20912 20915
all 20916
spec 74 1143 3455
spec 20917 5 20918
spec 20911 2210 20919
subst 20854 20857 20820 20908 20920
refl 20851
law 20922
subst 20853 20845 20820 20921 20923
+ 1 20848
= 20849 20925
refl 20846
law 20927
subst 20926 20565 20555 20570 20928
subst 20850 20851 20821 20924 20929
* 20671 1
+ 59 7845
= 20931 20932
spec 79 1143 19689
spec 20933 20250 20934
subst 20819 20846 20821 20930 20935
subst 20819 20821 20676 20844 20936
refl 20816
law 20938
subst 20818 20810 20676 20937 20939
+ 1 20813
= 20814 20941
= 20812 1
* 51 2210
+ 259 20944
* 51 7321
+ 11324 20946
= 20947 1
+ 5 20944
+ 17 20946
= 20950 25
spec 56 2210 3455
refl 20949
law 20953
subst 20951 20944 2210 20952 20954
+ 1 20946
= 20947 20956
spec 56 5 3455
refl 20945
law 20959
subst 20957 259 5 20958 20960
subst 20948 20949 20250 20955 20961
* 51 25
+ 11324 55
= 20963 20964
* 51 8
+ 259 55
= 20966 20967
all 20968
spec 74 51 3455
spec 20969 5 20970
spec 20965 2210 20971
subst 20943 20945 20250 20962 20972
refl 20811
law 20974
subst 20942 20809 20250 20973 20975
subst 20815 20816 20677 20940 20976
* 20672 1
+ 55 20931
= 20978 20979
spec 6509 20668 6510
spec 20980 20250 20981
subst 20674 20811 20677 20977 20982
subst 20674 20677 20599 20808 20983
* 20669 538
* 20672 2083
= 20986 20978
refl 20985
law 20988
subst 20987 538 20250 20577 20989
* 1 2083
= 20187 20991
= 756 1
+ 20668 51
+ 20671 51
= 20995 1
+ 51 1143
+ 1 20997
+ 5 328
+ 51 8
= 20999 21000
spec 34 1 3455
spec 33 51 21002
spec 21001 1143 21003
+ 1143 51
+ 1 21005
+ 7579 51
+ 5 21007
= 21008 8
+ 7579 1
+ 1 7579
= 21010 21011
spec 15 1143 3455
spec 21012 51 21013
refl 21006
law 21015
subst 21009 21005 20997 21014 21016
+ 20671 1
+ 5 21010
= 21018 21019
spec 22 1143 19568
spec 21020 51 21021
subst 20996 21006 20998 21017 21022
subst 20996 20998 20669 21004 21023
s 20668
= 1 20995
+ 20668 0
s 21027
+ 20671 0
s 21029
= 21030 208
add0 20668
law 21032
refl 21028
law 21034
subst 21031 21027 20668 21033 21035
addS 20668 0
law 21037
subst 20996 21028 21025 21036 21038
refl 20994
law 21040
subst 21026 20994 21025 21039 21041
= 756 208
= 658 1
* 6318 1
* 6518 5
= 21046 1
+ 55 350
+ 259 1988
= 21049 1
+ 1 350
+ 5 1988
= 21052 8
refl 21051
law 21054
subst 21053 350 1143 7853 21055
+ 1 1988
= 21049 21057
refl 21048
law 21059
subst 21058 55 1 6498 21060
subst 21050 21051 20668 21056 21061
* 6518 1
+ 55 1513
= 21063 21064
spec 6509 127 6510
spec 21065 1 21066
subst 21047 21048 20668 21062 21067
= 658 64
refl 400
law 21070
subst 21069 395 6318 20548 21071
subst 21044 21045 20668 21068 21072
refl 537
law 21074
subst 21043 400 20668 21073 21075
subst 20993 21025 20994 21042 21076
subst 20993 20994 20669 21024 21077
refl 539
law 21079
subst 20992 537 20669 21078 21080
subst 20667 20985 20670 20990 21081
subst 20667 20670 20599 20984 21082
refl 540
law 21084
subst 20666 539 20599 21083 21085
subst 20189 20600 20199 20665 21086
subst 20189 20199 544 20595 21087
gen 21088
gen 21089
gen 21090
gen 21091
mp 549 20186 21092
intro 21093
imp 516 19016
all 21095
imp 21096 89
all 21097
imp 21098 89
imp 219 21099
all 21100
spec 21100 1 3455
spec 107 1 3455
mp 107 21102 21103
intro 21104
imp 399 19016
all 21106
imp 21107 89
all 21108
imp 21109 89
imp 249 21110
imp 21100 21111
all 21112
= 7 0
imp 21114 89
all 21115
imp 21116 89
imp 21117 527
all 21118
imp 21119 89
all 21120
imp 21121 89
imp 112 21122
ind 21100
s 8988
* 21125 1
* 279 0
s 21127
= 21126 21128
imp 21129 89
all 21130
imp 21131 89
imp 21117 21132
all 21133
spec 21120 0 3455
spec 196 1 3455
imp 112 201
imp 277 21137
spec 8065 0 8066
spec 21138 1 21139
mp 21117 21140 3455
mp 112 21141 9187
mp 195 21136 21142
intro 21143
dne 21144
intro 21145
gen 21146
mp 21134 21135 21147
intro 21148
intro 21149
mp 21123 21124 21150
spec 18262 5 18263
mp 117 21152 18265
mp 249 21153 3455
mp 219 3455 21154
* 17762 17
s 21156
= 19026 21157
imp 21158 89
all 21159
imp 21160 89
imp 8050 21161
all 21162
imp 21163 89
all 21164
imp 21165 89
* 477 5
= 21167 19208
imp 21168 89
all 21169
imp 21170 89
imp 21171 89
all 21172
* 607 5
= 21174 19219
imp 21175 89
all 21176
imp 21177 89
imp 21178 89
all 21179
imp 21180 89
imp 2050 21181
imp 19155 21182
imp 17760 21183
imp 5724 21184
imp 8979 3120
imp 341 21186
all 21187
* 775 5
s 19244
= 21189 21190
imp 21191 89
all 21192
imp 21193 89
imp 21194 89
all 21195
imp 21196 89
imp 249 21197
imp 8041 21198
imp 21188 21199
imp 8148 21200
all 21201
imp 460 3282
imp 341 21203
all 21204
* 808 5
* 17096 1
s 21207
= 21206 21208
imp 21209 89
all 21210
imp 21211 89
imp 21212 89
all 21213
imp 21214 89
imp 249 21215
imp 472 21216
imp 21205 21217
imp 8185 21218
all 21219
all 21220
spec 493 127 3455
spec 21221 17 21222
spec 21202 17 21223
spec 21185 5 21224
mp 456 21225 3455
mp 468 21226 3455
spec 107 17 3455
mp 7943 21227 21228
mp 830 21229 3455
* 19349 17
s 21231
= 19377 21232
imp 21233 89
all 21234
imp 21235 89
imp 11145 21236
all 21237
imp 21238 89
all 21239
imp 21240 89
= 7 863
imp 21242 89
all 21243
imp 21244 89
* 18015 1
* 18046 17
s 21247
= 21246 21248
imp 21249 89
all 21250
imp 21251 89
imp 21245 21252
all 21253
imp 21254 89
all 21255
imp 21256 89
* 142 21232
+ 21258 17
* 19349 21259
s 21260
= 19377 21261
imp 21262 89
all 21263
imp 21264 89
imp 11145 21265
all 21266
* 17 19208
+ 21268 1
spec 21255 21269 3455
* 808 1
= 21271 5
imp 21272 89
all 21273
imp 21274 89
s 19450
* 19075 21276
* 127 21276
+ 21278 5
* 17762 21279
s 21280
= 1 21261
* 19349 1
s 21283
* 142 21284
+ 21285 1
* 19349 21286
s 21287
* 19351 21284
= 21288 21289
* 18046 1
s 21291
* 5 21292
+ 21293 1
* 18046 21294
s 21295
* 18046 5
s 21297
* 21298 21292
= 21296 21299
all 21300
spec 504 17762 3455
spec 21301 127 21302
spec 21290 5 21303
refl 21281
law 21305
subst 21282 21281 21277 21304 21306
imp 2772 89
* 19351 21232
= 19377 21309
imp 21310 89
all 21311
imp 21312 89
* 18046 461
s 21314
= 21271 21315
imp 21316 89
all 21317
imp 21318 89
* 21315 5
= 21271 21320
imp 21321 89
all 21322
imp 21323 89
imp 21319 21324
= 19301 17
imp 21326 89
all 21327
imp 21328 89
= 19301 69
imp 21330 89
all 21331
imp 21332 89
imp 21329 21333
all 21334
* 208 605
s 21336
spec 361 21337 3455
spec 21335 19075 21338
spec 21325 21276 21339
= 21246 21315
imp 21341 89
all 21342
imp 21343 89
imp 8517 21344
spec 21345 1 3455
spec 225 1 3455
spec 224 142 21347
spec 363 142 8051
mp 11145 21349 3455
mp 3490 21348 21350
mp 21308 21351 3455
mp 2091 21346 21352
mp 19381 21340 21353
mp 21313 3455 21354
intro 21355
* 18046 127
s 21357
* 21315 21358
= 21246 21359
imp 21360 89
all 21361
imp 21362 89
subst 1783 1 142 3455 6769
* 863 780
s 21365
* 21366 1
= 21367 5
imp 21368 89
all 21369
imp 21370 89
* 21276 19075
= 1 21309
* 19351 1
* 1 19351
= 21374 21375
spec 66 19075 3455
spec 21376 21276 21377
refl 21277
law 21379
subst 21373 21277 21372 21378 21380
* 17066 1
= 21382 21232
imp 21383 89
all 21384
imp 21385 89
= 21367 21358
imp 21387 89
all 21388
imp 21389 89
* 21358 5
= 21367 21391
imp 21392 89
all 21393
imp 21394 89
imp 21390 21395
* 1381 813
s 21397
* 21398 1
= 21399 17
imp 21400 89
all 21401
imp 21402 89
= 21399 69
imp 21404 89
all 21405
imp 21406 89
imp 21403 21407
all 21408
spec 361 17037 3455
spec 21409 21276 21410
spec 21396 19075 21411
* 17037 17
= 21413 21276
spec 21384 17 3455
mp 21414 21415 3455
intro 21416
mp 21386 21412 21417
subst 21371 21372 21277 21381 21418
subst 21363 142 1 21364 21419
mp 21313 3455 21420
intro 21421
mp 21308 21356 21422
intro 21423
dne 21424
subst 21275 21277 21281 21307 21425
intro 21426
gen 21427
mp 21267 21270 21428
intro 21429
mp 21257 3455 21430
intro 21431
gen 21432
mp 21170 3455 21433
intro 21434
dne 21435
mp 21241 3455 21436
intro 21437
gen 21438
mp 21173 21230 21439
intro 21440
dne 21441
mp 21166 3455 21442
intro 21443
gen 21444
mp 21098 21155 21445
intro 21446
dne 21447
intro 21448
intro 21449
gen 21450
mp 21113 21151 21451
mp 21101 21105 21452
intro 21453
intro 21454
gen 21455
gen 21456
mp 536 21094 21457
intro 21458
s 163
* 17 21460
+ 21461 5
* 127 21462
s 21463
= 21464 1
* 17 17
* 5 21466
* 1 21467
+ 1464 4757
+ 21468 21469
+ 51 21470
s 445
* 21472 21460
= 1 21473
= 21473 1
+ 51 4757
+ 51 1464
* 21476 21477
+ 51 2210
+ 51 6462
* 21479 21480
= 21481 1
+ 21468 4757
+ 21477 21483
* 5 20192
+ 21485 2210
+ 21480 21486
= 21487 1
+ 1464 21483
+ 51 21489
+ 6462 21486
+ 51 21491
= 21492 328
+ 21485 1
+ 6462 21494
+ 21485 6464
= 21495 21496
+ 2205 8
+ 2205 1
+ 5 21499
= 21498 21500
all 21501
spec 34 1464 3455
spec 21502 21468 21503
spec 21497 4757 21504
refl 21490
law 21506
subst 21493 21489 21470 21505 21507
+ 21480 1
+ 51 6464
= 21509 21510
+ 6377 1
= 21512 21000
all 21513
spec 23 51 3455
spec 21514 1464 21515
spec 21511 21483 21516
subst 21488 21490 21471 21508 21517
* 51 21477
* 4757 21477
+ 21519 21520
* 51 21480
* 2210 21480
+ 21522 21523
= 21524 1
+ 21477 21520
+ 21480 21523
= 21527 21509
= 21523 1
+ 4757 21468
+ 2210 1
+ 1 2210
= 21531 21532
spec 15 4757 3455
spec 21533 21468 21534
* 4757 1464
+ 20486 21536
* 2210 51
* 2210 6462
+ 21538 21539
= 21540 1
+ 4757 21536
+ 2210 21539
= 21543 21531
= 21539 1
* 1 21466
* 5 21546
* 5 20191
* 17 21548
= 21549 1
* 64 21466
spec 4760 21466 4762
* 59 21466
* 69 20191
* 1 20191
= 21554 21555
refl 21553
law 21557
subst 21556 59 64 4768 21558
= 1 21554
spec 9889 1 9890
spec 84 21466 21561
subst 21560 21553 21547 21562 21558
subst 21550 21553 21551 21559 21563
subst 21550 21551 21468 21552 21564
* 17 1464
* 5 21566
* 127 6462
* 17 21568
= 21569 70
= 21568 1
* 1464 17
spec 7882 17 7883
* 70 17
* 163 127
= 21575 1143
refl 21574
law 21577
subst 21576 70 1464 6476 21578
= 1 21575
spec 7894 17 7897
subst 21580 21574 21566 21581 21578
subst 21571 21574 21572 21579 21582
subst 21571 21572 21546 21573 21583
refl 21567
law 21585
subst 21570 21566 21546 21584 21586
spec 9888 1464 9891
subst 21545 21567 21547 21587 21588
subst 21545 21547 21468 21565 21589
refl 21542
law 21591
subst 21544 21536 21468 21590 21592
+ 1 21539
= 21540 21594
spec 53 4757 3455
refl 21537
law 21597
subst 21595 20486 4757 21596 21598
subst 21541 21542 21530 21593 21599
* 2210 328
+ 21538 7873
= 21601 21602
* 7321 8
+ 7874 7908
= 21604 21605
all 21606
spec 74 4757 3455
spec 21607 51 21608
spec 21603 1464 21609
subst 21529 21537 21530 21600 21610
subst 21529 21530 21483 21535 21611
refl 21526
law 21613
subst 21528 21520 21483 21612 21614
+ 1 21523
= 21524 21616
= 21522 1
* 51 1464
+ 16425 21619
* 51 6462
+ 16425 21621
= 21622 1
+ 51 21619
+ 51 21621
= 21625 328
spec 56 1464 3455
refl 21624
law 21628
subst 21626 21619 1464 21627 21629
+ 1 21621
= 21622 21631
refl 21620
law 21633
subst 21632 16425 51 16507 21634
subst 21623 21624 21477 21630 21635
* 51 328
+ 16425 55
= 21637 21638
spec 20969 51 20970
spec 21639 1464 21640
subst 21618 21620 21477 21636 21641
refl 21521
law 21643
subst 21617 21519 21477 21642 21644
subst 21525 21526 21484 21615 21645
* 21479 1
+ 55 7873
= 21647 21648
spec 6509 4757 6510
spec 21649 21477 21650
subst 21482 21521 21484 21646 21651
subst 21482 21484 21471 21518 21652
* 21476 495
* 21479 21460
= 21655 21647
= 21460 1
+ 1464 51
+ 1 6462
= 6464 21659
spec 15 1464 3455
spec 21660 51 21661
s 1464
+ 6462 51
= 1 21664
= 21664 1
+ 1464 0
s 21667
+ 6462 0
s 21669
= 21670 208
add0 1464
law 21672
refl 21668
law 21674
subst 21671 21667 1464 21673 21675
addS 1464 0
law 21677
subst 21666 21668 21663 21676 21678
refl 21658
law 21680
subst 21665 21658 21663 21679 21681
= 21460 208
refl 495
law 21684
subst 21683 70 1464 6476 21685
subst 21657 21663 21658 21682 21686
subst 21657 21658 21477 21662 21687
refl 21654
law 21689
subst 21656 495 21477 21688 21690
* 1 21460
= 21473 21692
= 21472 1
+ 4757 51
spec 21533 51 21534
s 4757
+ 2210 51
= 1 21698
= 21698 1
+ 4757 0
s 21701
+ 2210 0
s 21703
= 21704 208
add0 4757
law 21706
refl 21702
law 21708
subst 21705 21701 4757 21707 21709
addS 4757 0
law 21711
subst 21700 21702 21697 21710 21712
refl 21695
law 21714
subst 21699 21695 21697 21713 21715
= 21472 208
refl 500
law 21718
subst 21717 69 4757 7353 21719
subst 21694 21697 21695 21716 21720
subst 21694 21695 21476 21696 21721
refl 501
law 21723
subst 21693 500 21476 21722 21724
subst 21475 21654 21478 21691 21725
subst 21475 21478 21471 21653 21726
subst 21474 501 21471 21727 21724
+ 21470 51
+ 6462 2210
+ 21485 21730
+ 21731 51
= 21732 1
+ 51 21469
+ 21468 21734
+ 21485 328
+ 51 21494
= 21736 21737
* 17 20213
+ 21739 8
+ 21739 1
+ 5 21741
= 21740 21742
all 21743
spec 34 21468 3455
spec 21744 51 21745
spec 21738 21469 21746
+ 21469 51
+ 21468 21748
+ 21730 51
+ 21485 21750
= 21751 21494
= 21750 1
+ 1464 21476
+ 6462 328
= 21755 21510
spec 21502 51 21503
spec 21756 4757 21757
+ 1464 21695
+ 6462 21698
= 21760 6464
refl 21759
law 21762
subst 21761 21695 21476 21696 21763
+ 21730 1
+ 6462 21531
= 21765 21766
+ 2205 5
+ 21768 1
= 21769 21498
all 21770
spec 23 1464 3455
spec 21771 4757 21772
spec 21767 51 21773
subst 21753 21759 21754 21764 21774
subst 21753 21754 21734 21758 21775
refl 21749
law 21777
subst 21752 21748 21734 21776 21778
+ 21731 1
+ 21485 21765
= 21780 21781
+ 21739 5
+ 21783 1
= 21784 21740
all 21785
spec 23 21468 3455
spec 21786 21469 21787
spec 21782 51 21788
subst 21733 21749 21735 21779 21789
subst 21733 21735 21471 21747 21790
s 21470
= 1 21732
+ 21470 0
s 21794
+ 21731 0
s 21796
= 21797 208
add0 21470
law 21799
refl 21795
law 21801
subst 21798 21794 21470 21800 21802
addS 21470 0
law 21804
subst 21733 21795 21792 21803 21805
refl 21729
law 21807
subst 21793 21729 21792 21806 21808
= 21464 208
= 21463 1
* 1 4757
+ 21812 5
+ 1 21813
* 17 21814
* 5 2210
+ 21816 17
+ 5 21817
* 127 21818
= 21819 1
* 17 21813
+ 70 21821
* 127 21817
+ 163 21823
= 21824 1
+ 1464 21821
+ 6462 21823
= 21827 6464
= 21823 1
* 17 21812
+ 21830 69
* 127 21816
+ 21832 445
= 21833 1
+ 21468 69
+ 21485 445
= 21836 21494
refl 21835
law 21838
subst 21837 69 4757 7353 21839
+ 1 445
= 21833 21841
= 21832 1
* 17 4757
* 1 21844
* 5 20866
= 21846 59
= 20866 1
* 4757 17
spec 9888 17 9891
* 69 17
= 20872 1143
refl 21851
law 21853
subst 21852 69 4757 7353 21854
= 1 20872
spec 9899 17 9900
subst 21856 21851 21844 21857 21854
subst 21848 21851 21849 21855 21858
subst 21848 21849 21467 21850 21859
refl 21845
law 21861
subst 21847 21844 21467 21860 21862
* 1464 4757
spec 7882 4757 7883
* 70 4757
* 163 2210
= 21867 7829
refl 21866
law 21869
subst 21868 70 1464 6476 21870
= 1 21867
spec 7894 4757 7897
subst 21872 21866 21830 21873 21870
subst 21843 21866 21864 21871 21874
subst 21843 21864 21845 21865 21875
subst 21843 21845 21468 21863 21876
refl 21831
law 21878
subst 21842 21830 21468 21877 21879
subst 21834 21835 21483 21840 21880
+ 21816 1
* 127 21882
+ 21832 350
= 21883 21884
spec 20401 21812 20402
spec 21885 5 21886
subst 21829 21831 21483 21881 21887
refl 21826
law 21889
subst 21828 21821 21483 21888 21890
+ 1 21823
= 21824 21892
refl 21822
law 21894
subst 21893 70 1464 6476 21895
subst 21825 21826 21489 21891 21896
spec 20401 1 20402
spec 19632 21813 21898
subst 21820 21822 21489 21897 21899
subst 21820 21489 21470 21505 21900
= 21463 350
= 21462 1
+ 21813 1
+ 21817 5
= 21905 1
+ 21812 13
+ 21816 8
+ 5 21882
= 21908 21909
* 17 7321
+ 21911 8
+ 21911 1
+ 5 21913
= 21912 21914
all 21915
spec 34 21812 3455
spec 21916 1 21917
spec 21910 5 21918
+ 21812 8
+ 21816 18
= 21921 21882
refl 21920
law 21923
subst 21922 8 13 10593 21924
+ 21817 1
+ 21816 25
= 21926 21927
+ 21911 5
+ 21929 1
= 21930 21912
all 21931
spec 23 21812 3455
spec 21932 5 21933
spec 21928 1 21934
subst 21906 21920 21907 21925 21935
subst 21906 21907 21814 21919 21936
= 21462 13
= 21461 1
* 5 21477
* 17 21480
= 21941 1
+ 5 21812
spec 6402 21812 6403
* 5 1464
+ 6583 21945
* 17 6462
+ 7385 21947
= 21948 1
+ 5 21945
+ 17 21947
= 21951 25
= 21947 1
* 64 17
spec 4760 17 4762
* 59 17
* 69 127
= 21957 1143
refl 21956
law 21959
subst 21958 59 64 4768 21960
= 1 21957
spec 84 17 21561
subst 21962 21956 21945 21963 21960
subst 21953 21956 21954 21961 21964
subst 21953 21954 21812 21955 21965
refl 21950
law 21967
subst 21952 21945 21812 21966 21968
+ 1 21947
= 21948 21970
refl 21946
law 21972
subst 21971 6583 5 14431 21973
subst 21949 21950 21943 21969 21974
spec 19648 1464 19649
subst 21942 21946 21943 21975 21976
subst 21942 21943 21813 21944 21977
= 21461 70
refl 496
law 21980
subst 21979 495 21477 21688 21981
subst 21939 21940 21813 21978 21982
refl 497
law 21984
subst 21938 496 21813 21983 21985
subst 21903 21904 21814 21937 21986
refl 498
law 21988
subst 21902 497 21814 21987 21989
subst 21811 21815 21470 21901 21990
refl 499
law 21992
subst 21810 498 21470 21991 21993
subst 21465 21792 21729 21809 21994
subst 21465 21729 21471 21791 21995
subst 21465 21471 501 21728 21996
gen 21997
gen 21998
gen 21999
mp 505 21459 22000
intro 22001
* 15826 5
* 17037 1
s 22004
= 22003 22005
imp 22006 89
all 22007
imp 22008 89
imp 22009 89
all 22010
imp 22011 89
= 58 461
imp 22013 89
all 22014
spec 17759 208 3455
spec 332 1 3455
mp 332 22016 22017
spec 8058 127 8067
+ 208 5
= 22020 17
spec 514 5 3455
+ 6 17
= 22023 1
+ 51 13
+ 183 5
= 1 22026
= 22026 1
+ 6379 5
= 22029 1
+ 51 18
= 22031 328
refl 21000
law 22033
subst 22032 8 13 10593 22034
+ 6379 1
= 22036 6321
spec 21514 5 21515
spec 22037 1 22038
subst 22030 21000 22025 22035 22039
= 22026 13
refl 7
law 22042
subst 22041 6 6377 6423 22043
subst 22028 21512 22025 22040 22044
subst 22027 7 22025 22045 22043
+ 328 5
spec 21514 1 21515
spec 21513 5 22048
= 22023 42
= 6 1
spec 15 1 3455
spec 14 51 22052
= 1 6401
= 6401 1
s 16516
= 6409 208
add0 1
law 22058
refl 22056
law 22060
subst 22057 16516 1 22059 22061
addS 1 0
law 22063
subst 22055 22056 208 22062 22064
refl 16534
law 22066
subst 22054 16534 208 22065 22067
subst 22051 16534 328 22053 22068
refl 22020
law 22070
subst 22050 208 328 22069 22071
subst 22024 22047 22025 22049 22072
subst 22024 22025 7 22046 22073
subst 22024 7 17 3455 22074
mp 22021 22022 22075
intro 22076
mp 516 22019 22077
mp 2640 22078 3455
mp 2050 22018 22079
* 17901 5
s 21382
= 22081 22082
imp 22083 89
all 22084
imp 22085 89
imp 22086 89
all 22087
imp 22088 89
* 15826 1
* 15825 15825
* 15825 22091
s 22092
= 22090 22093
imp 22094 89
all 22095
= 328 15825
imp 22097 89
all 22098
imp 22099 89
spec 443 473 3455
= 328 658
imp 22102 89
all 22103
imp 22104 89
imp 341 22105
imp 8927 22106
spec 348 183 3455
spec 22107 461 22108
mp 8923 22109 19186
mp 8148 22110 3455
mp 22100 22101 22111
* 653 780
s 22113
* 22114 5
s 21367
= 22115 22116
imp 22117 89
all 22118
imp 22119 89
imp 22120 89
all 22121
imp 22122 89
* 651 17900
* 7198 22124
+ 22125 5
* 17901 22126
= 22127 22082
imp 22128 89
all 22129
imp 22130 89
* 395 15825
* 5476 22132
+ 22133 1
spec 22121 22134 3455
* 15826 22134
* 17037 22133
s 22137
= 22136 22138
spec 22129 22133 3455
= 22127 1
* 15826 22133
+ 22142 22090
* 17901 22125
+ 22144 22081
= 22145 1
+ 22142 22093
* 17900 17900
* 17900 22148
s 22149
+ 22144 22150
= 22151 1
* 606 22133
s 22153
+ 22142 22154
* 16975 22125
s 22156
+ 22144 22157
= 22158 1
+ 15826 606
* 22160 22133
s 22161
+ 17901 16975
* 22163 22125
s 22164
* 1 22125
s 22166
= 22165 22167
= 1 17066
= 17066 1
+ 395 183
* 22171 605
s 22172
+ 651 395
* 22174 612
s 22175
= 22176 1
+ 15825 606
s 22178
= 1 22163
+ 17901 1
+ 17900 1
s 22182
= 22181 22183
spec 11 15825 3455
spec 22184 606 22185
refl 22160
law 22187
subst 22180 22160 22179 22186 22188
= 22176 208
* 22174 1
+ 661 400
= 22191 22192
+ 653 5
* 22194 1
+ 6896 59
= 22195 22196
all 22197
spec 80 395 3455
spec 22198 183 22199
spec 22193 605 22200
refl 22173
law 22202
subst 22190 22172 22178 22201 22203
subst 22177 22179 22160 22189 22204
s 9770
= 17066 22206
+ 395 17
s 22208
= 1 22174
addS 395 17
law 22211
refl 22171
law 22213
subst 22210 22171 22209 22212 22214
= 653 208
+ 651 127
= 1 22217
refl 22208
law 22219
subst 22218 22208 142 3455 22220
refl 651
law 22222
subst 22216 142 22208 22221 22223
subst 19776 22209 22171 22215 22224
refl 17037
law 22226
subst 22207 651 22171 22225 22227
subst 22170 22173 22160 22205 22228
subst 22169 17037 22160 22229 22227
refl 22162
law 22231
subst 22168 22160 17037 22230 22232
+ 22142 22153
s 22234
+ 22144 22156
s 22236
= 22237 208
= 1 22164
* 22163 1
* 17901 1
* 16975 1
+ 22241 22242
= 22240 22243
+ 22114 5
* 22245 1
* 22114 1
+ 22247 59
= 22246 22248
all 22249
spec 80 15826 3455
spec 22250 606 22251
spec 22244 22133 22252
refl 22161
law 22254
subst 22239 22161 22234 22253 22255
refl 22235
law 22257
subst 22238 22234 22161 22256 22258
addS 22142 22153
law 22260
subst 22159 22235 22162 22259 22261
subst 22159 22162 22138 22233 22262
+ 22144 208
= 22151 22264
= 1 22156
= 22156 1
* 183 5476
* 605 22132
* 22268 22269
* 612 22124
* 1 22271
= 22272 22149
* 395 7198
= 1 22274
= 22274 1
* 395 293
* 651 16715
= 22278 661
refl 22277
law 22280
subst 22279 293 605 3455 22281
+ 21816 6462
+ 4757 22283
+ 5 22284
= 1 22278
= 22278 1
+ 5 4757
* 6318 22288
* 6518 20194
= 22290 1
+ 22288 22283
+ 20194 1
+ 17 21531
= 22293 22294
spec 6345 4757 6346
spec 22295 22283 22296
* 51 22288
* 127 22288
+ 22298 22299
* 51 20194
* 142 20194
+ 22301 22302
= 22303 1
+ 22288 22299
+ 20194 22302
= 22306 22293
= 22302 1
+ 6462 21816
+ 1 2205
= 21499 22310
spec 15 6462 3455
spec 22311 21816 22312
* 127 4757
+ 163 22314
* 142 2210
+ 161 22316
= 22317 1
+ 6462 22314
+ 2205 22316
= 22320 21499
= 22316 1
* 5 445
* 17 2082
= 22324 70
refl 22323
law 22326
subst 22325 445 2210 7840 22327
* 6462 17
spec 13890 17 13891
* 163 17
* 161 127
= 22332 1143
refl 22331
law 22334
subst 22333 163 6462 13894 22335
= 1 22332
spec 13900 17 13901
subst 22337 22331 22314 22338 22335
subst 22322 22331 22329 22336 22339
subst 22322 22329 22323 22330 22340
subst 22322 22323 21816 22328 22341
refl 22319
law 22343
subst 22321 22314 21816 22342 22344
+ 1 22316
= 22317 22346
refl 22315
law 22348
subst 22347 163 6462 13894 22349
subst 22318 22319 22309 22345 22350
* 142 25
+ 161 1513
= 22352 22353
* 461 8
+ 1956 1368
= 22355 22356
all 22357
spec 74 127 3455
spec 22358 5 22359
spec 22354 4757 22360
subst 22308 22315 22309 22351 22361
subst 22308 22309 22283 22313 22362
refl 22305
law 22364
subst 22307 22299 22283 22363 22365
+ 1 22302
= 22303 22367
= 22301 1
* 51 4757
+ 259 22370
+ 11324 20944
= 22372 1
+ 5 22370
+ 17 20944
= 22375 25
spec 56 4757 3455
refl 22374
law 22378
subst 22376 22370 4757 22377 22379
+ 1 20944
= 22372 22381
refl 22371
law 22383
subst 22382 259 5 20958 22384
subst 22373 22374 22288 22380 22385
spec 20965 4757 20971
subst 22369 22371 22288 22386 22387
refl 22300
law 22389
subst 22368 22298 22288 22388 22390
subst 22304 22305 22292 22366 22391
spec 21065 22288 21066
subst 22291 22300 22292 22392 22393
subst 22291 22292 22285 22297 22394
* 6318 293
* 6518 16715
= 22397 21063
= 16715 1
* 6379 5
* 6318 17
= 22401 1
+ 259 69
+ 11324 445
= 22404 1
+ 5 69
+ 17 445
= 22407 25
refl 22406
law 22409
subst 22408 69 4757 7353 22410
= 22404 21841
refl 22403
law 22413
subst 22412 259 5 20958 22414
subst 22405 22406 22288 22411 22415
= 21045 21048
spec 6509 17 6510
spec 22417 5 22418
subst 22402 22403 22288 22416 22419
= 16715 1464
refl 293
law 22422
subst 22421 183 6379 14680 22423
subst 22399 22400 22288 22420 22424
refl 22396
law 22426
subst 22398 293 22288 22425 22427
* 1 16715
= 22278 22429
subst 22430 395 6318 20548 22281
subst 22287 22396 22289 22428 22431
subst 22287 22289 22285 22395 22432
subst 22286 22277 22285 22433 22281
+ 5 6462
* 6379 22435
+ 17 2205
* 6318 22437
= 22438 1
+ 4757 21816
+ 22435 22440
+ 2210 21911
+ 22437 22442
= 22443 1
+ 6462 22440
+ 5 22445
+ 2205 22442
+ 17 22447
= 22448 25
= 22447 1
+ 4757 22309
+ 2205 21911
+ 2210 22452
= 22453 21531
refl 22451
law 22455
subst 22454 22309 22283 22313 22456
+ 2205 21531
+ 2210 21499
= 22458 22459
+ 973 8
+ 973 1
+ 5 22462
= 22461 22463
all 22464
spec 34 6462 3455
spec 22465 4757 22466
spec 22460 21816 22467
subst 22450 22451 22284 22457 22468
refl 22446
law 22470
subst 22449 22445 22284 22469 22471
+ 22437 1
+ 17 21499
= 22473 22474
spec 6345 6462 6346
spec 22475 22440 22476
subst 22444 22446 22285 22472 22477
* 51 22435
* 17 22435
+ 22479 22480
* 51 22437
* 127 22437
+ 22482 22483
= 22484 1
+ 22435 22480
+ 22437 22483
= 22487 22473
= 22483 1
+ 69 21947
* 127 2205
+ 445 22491
= 22492 1
+ 4757 21947
+ 2210 22491
= 22495 21531
= 22491 1
* 4757 127
spec 9888 127 9891
* 445 142
= 22500 6437
refl 21957
law 22502
subst 22501 69 4757 7353 22503
= 1 22500
spec 9899 127 9900
subst 22505 21957 21947 22506 22503
subst 22497 21957 22498 22504 22507
subst 22497 22498 21816 22499 22508
refl 22494
law 22510
subst 22496 21947 21816 22509 22511
+ 1 22491
= 22492 22513
refl 22490
law 22515
subst 22514 69 4757 7353 22516
subst 22493 22494 22440 22512 22517
* 127 25
+ 445 350
= 22519 22520
spec 20401 5 20402
spec 22521 6462 22522
subst 22489 22490 22440 22518 22523
refl 22486
law 22525
subst 22488 22480 22440 22524 22526
+ 1 22483
= 22484 22528
= 22482 1
+ 259 21621
* 51 2205
+ 11324 22532
= 22533 1
+ 5 21621
+ 17 22532
= 22536 25
spec 56 6462 3455
refl 22535
law 22539
subst 22537 21621 6462 22538 22540
+ 1 22532
= 22533 22542
refl 22531
law 22544
subst 22543 259 5 20958 22545
subst 22534 22535 22435 22541 22546
spec 20965 6462 20971
subst 22530 22531 22435 22547 22548
refl 22481
law 22550
subst 22529 22479 22435 22549 22551
subst 22485 22486 22441 22527 22552
spec 22417 22435 22418
subst 22439 22481 22441 22553 22554
subst 22439 22441 22285 22478 22555
* 6379 5476
* 6318 7198
= 22558 21045
= 7198 1
* 6318 5
* 6518 17
= 22562 1
+ 259 163
+ 11324 161
= 22565 1
+ 5 163
+ 17 161
= 22568 25
refl 22567
law 22570
subst 22569 163 6462 13894 22571
+ 1 161
= 22565 22573
refl 22564
law 22575
subst 22574 259 5 20958 22576
subst 22566 22567 22435 22572 22577
spec 21065 5 21066
subst 22563 22564 22435 22578 22579
= 7198 1464
refl 5476
law 22582
subst 22581 395 6318 20548 22583
subst 22560 22561 22435 22580 22584
refl 22557
law 22586
subst 22559 5476 22435 22585 22587
* 1 7198
= 22274 22589
refl 22268
law 22591
subst 22590 183 6379 14680 22592
subst 22276 22557 22436 22588 22593
subst 22276 22436 22285 22556 22594
subst 22276 22285 22277 22434 22595
subst 22276 22277 15825 22282 22596
subst 22275 22268 15825 22597 22592
* 17900 1
= 22599 22149
= 1 22271
= 22271 1
* 605 395
* 22603 15825
* 612 651
* 22605 17900
* 1 17900
= 22606 22607
spec 9771 395 9772
refl 22604
law 22610
subst 22608 22603 15825 22609 22611
= 1 22606
* 22605 1
* 612 661
= 22614 22615
spec 9794 395 9795
spec 22616 15825 22617
subst 22613 22604 22269 22618 22611
subst 22602 22604 22091 22612 22619
refl 22269
law 22621
subst 22601 22269 22091 22620 22622
refl 22092
law 22624
subst 22600 22091 22269 22623 22625
subst 22273 15825 22268 22598 22626
* 7198 1
* 16975 22628
* 22274 3173
= 22629 22630
* 17021 59
* 658 3335
= 22632 22633
all 22634
* 6909 59
* 1116 70
= 22636 22637
all 22638
all 22639
spec 451 183 3455
spec 22640 605 22641
spec 22635 5476 22642
spec 22631 22132 22643
subst 22267 22270 22092 22627 22644
refl 22153
law 22646
subst 22266 22153 22092 22645 22647
refl 22147
law 22649
subst 22265 22092 22153 22648 22650
subst 22152 22155 22138 22263 22651
+ 22144 1
= 22145 22653
refl 22143
law 22655
subst 22654 22090 22093 3455 22656
subst 22146 22147 22138 22652 22657
+ 22125 1
* 17901 22659
+ 22144 22241
= 22660 22661
* 22114 8
+ 22115 22247
= 22663 22664
all 22665
spec 74 15826 3455
spec 22666 22133 22667
spec 22662 1 22668
subst 22141 22143 22138 22658 22669
mp 22139 22140 22670
intro 22671
mp 22131 22135 22672
intro 22673
mp 22123 3455 22674
intro 22675
gen 22676
mp 22096 22112 22677
intro 22678
dne 22679
mp 22089 3455 22680
intro 22681
gen 22682
mp 22015 22080 22683
intro 22684
dne 22685
mp 22012 3455 22686
intro 22687
gen 22688
mp 248 3455 22689
intro 22690
dne 22691
intro 22692
intro 22693
intro 22694
intro 22695
gen 22696
gen 22697
gen 22698
gen 22699
mp 494 22002 22700
intro 22701
* 2082 69
= 22703 1
* 127 83
* 127 69
* 142 22706
= 22707 1
* 127 4759
* 161 163
= 1 22710
spec 13900 70 13901
refl 447
law 22713
subst 22711 447 22709 22712 22714
= 22707 1513
= 22706 1
* 17 163
= 1 22718
= 22718 1
= 22718 70
refl 4759
law 22722
subst 22721 70 1464 6476 22723
subst 22720 21945 21812 21966 22724
subst 22719 4759 21812 22725 22723
* 17 64
= 22314 1
* 1 69
= 22323 59
refl 22729
law 22731
subst 22730 69 4757 7353 22732
* 1464 5
spec 7882 5 7883
* 70 5
= 22331 1464
refl 22736
law 22738
subst 22737 70 1464 6476 22739
= 1 22331
spec 7894 5 7897
subst 22741 22736 22727 22742 22739
subst 22728 22736 22734 22740 22743
subst 22728 22734 22729 22735 22744
subst 22728 22729 21812 22733 22745
= 22706 350
refl 83
law 22748
subst 22747 59 64 4768 22749
subst 22717 22727 21812 22746 22750
subst 22717 21812 4759 22726 22751
refl 22705
law 22753
subst 22716 83 4759 22752 22754
subst 22708 22709 447 22715 22755
spec 20880 59 20881
subst 22704 22705 447 22756 22757
gen 22758
gen 22759
gen 22760
gen 22761
mp 452 22702 22762
intro 22763
* 17 21466
s 22765
= 1831 22766
imp 22767 89
all 22768
imp 22769 89
s 59
* 6 22771
= 22772 438
spec 22768 22771 3455
s 64
* 208 22775
* 1 1
* 1 22777
s 22778
= 22776 22779
* 6 5
s 22781
* 16065 22782
= 22783 1
+ 22777 22778
+ 22777 22785
+ 22777 22786
+ 1 22787
+ 1 22788
+ 1 22789
+ 51 22790
+ 51 22791
* 208 208
* 208 22793
s 22794
* 6 6
* 6 22796
s 22797
= 1 22798
= 22798 1
+ 22791 51
+ 436 437
+ 436 22802
+ 436 22803
+ 5 22804
+ 5 22805
+ 5 22806
+ 51 22807
+ 22808 51
= 22809 1
+ 22790 51
+ 51 22811
+ 22807 51
+ 51 22813
= 22814 328
= 22813 1
+ 51 22789
+ 1 22817
spec 21001 22789 21003
+ 22789 51
+ 1 22820
+ 22806 51
+ 5 22822
= 22823 8
= 22822 1
+ 51 22788
+ 1 22826
spec 21001 22788 21003
+ 22788 51
+ 1 22829
+ 22805 51
+ 5 22831
= 22832 8
= 22831 1
+ 51 22787
+ 1 22835
spec 21001 22787 21003
+ 22787 51
+ 1 22838
+ 22804 51
+ 5 22840
= 22841 8
= 22840 1
+ 51 22786
+ 22777 22844
+ 436 328
+ 436 1
+ 51 22847
= 22846 22848
+ 21466 8
+ 21466 1
+ 5 22851
= 22850 22852
all 22853
spec 34 22777 3455
spec 22854 51 22855
spec 22849 22786 22856
+ 22786 51
+ 22777 22858
+ 22803 51
+ 436 22860
= 22861 22847
= 22860 1
+ 51 22785
+ 22777 22864
spec 22849 22785 22856
+ 22785 51
+ 22777 22867
+ 22802 51
+ 436 22869
= 22870 22847
= 22869 1
+ 51 22778
+ 22777 22873
spec 22849 22778 22856
+ 22778 51
+ 22777 22876
+ 437 51
+ 436 22878
= 22879 22847
+ 437 1
+ 1 437
= 22881 22882
spec 15 22778 3455
spec 22883 51 22884
refl 22877
law 22886
subst 22880 22876 22873 22885 22887
+ 22802 1
+ 436 22881
= 22889 22890
+ 21466 5
+ 22892 1
= 22893 22850
all 22894
spec 23 22777 3455
spec 22895 22778 22896
spec 22891 51 22897
subst 22872 22877 22874 22888 22898
subst 22872 22874 22864 22875 22899
refl 22868
law 22901
subst 22871 22867 22864 22900 22902
+ 22803 1
+ 436 22889
= 22904 22905
spec 22895 22785 22896
spec 22906 51 22907
subst 22863 22868 22865 22903 22908
subst 22863 22865 22844 22866 22909
refl 22859
law 22911
subst 22862 22858 22844 22910 22912
+ 22804 1
+ 436 22904
= 22914 22915
spec 22895 22786 22896
spec 22916 51 22917
subst 22843 22859 22845 22913 22918
subst 22843 22845 22835 22857 22919
refl 22839
law 22921
subst 22842 22838 22835 22920 22922
+ 22805 1
+ 5 22914
= 22924 22925
spec 22 22787 19568
spec 22926 51 22927
subst 22834 22839 22836 22923 22928
subst 22834 22836 22826 22837 22929
refl 22830
law 22931
subst 22833 22829 22826 22930 22932
+ 22806 1
+ 5 22924
= 22934 22935
spec 22 22788 19568
spec 22936 51 22937
subst 22825 22830 22827 22933 22938
subst 22825 22827 22817 22828 22939
refl 22821
law 22941
subst 22824 22820 22817 22940 22942
+ 22807 1
+ 5 22934
= 22944 22945
spec 22 22789 19568
spec 22946 51 22947
subst 22816 22821 22818 22943 22948
subst 22816 22818 22791 22819 22949
refl 22812
law 22951
subst 22815 22811 22791 22950 22952
+ 22808 1
+ 51 22944
= 22954 22955
spec 21514 22790 21515
spec 22956 51 22957
subst 22810 22812 22792 22953 22958
s 22791
= 1 22809
+ 22791 0
s 22962
+ 22808 0
s 22964
= 22965 208
add0 22791
law 22967
refl 22963
law 22969
subst 22966 22962 22791 22968 22970
addS 22791 0
law 22972
subst 22810 22963 22960 22971 22973
refl 22801
law 22975
subst 22961 22801 22960 22974 22976
= 22798 208
= 22797 1
+ 1 22777
+ 1 22980
+ 51 22981
* 328 22982
+ 5 436
+ 5 22984
+ 51 22985
* 6377 22986
= 22987 1
+ 1 22786
+ 22982 22989
+ 5 22803
+ 22986 22991
= 22992 1
+ 22981 22989
+ 51 22994
+ 22985 22991
+ 51 22996
= 22997 328
= 22996 1
+ 22980 22989
+ 1 23000
+ 22984 22991
+ 5 23002
= 23003 8
= 23002 1
+ 22777 22989
+ 1 23006
+ 436 22991
+ 5 23008
= 23009 8
+ 436 8
+ 5 22847
= 23011 23012
spec 22854 1 22855
spec 23013 22786 23014
refl 23007
law 23016
subst 23010 23006 22788 23015 23017
+ 22984 1
= 23019 23012
spec 22 22777 19568
spec 23020 22989 23021
subst 23005 23007 22789 23018 23022
refl 23001
law 23024
subst 23004 23000 22789 23023 23025
+ 22985 1
+ 5 23019
= 23027 23028
spec 22 22980 19568
spec 23029 22989 23030
subst 22999 23001 22790 23026 23031
refl 22995
law 23033
subst 22998 22994 22790 23032 23034
+ 22986 1
+ 51 23027
= 23036 23037
spec 21514 22981 21515
spec 23038 22989 23039
subst 22993 22995 22791 23035 23040
* 51 22982
* 1 22982
+ 23042 23043
* 51 22986
* 5 22986
+ 23045 23046
= 23047 1
+ 22982 23043
+ 22986 23046
= 23050 23036
= 23046 1
* 1 22981
+ 52 23053
* 5 22985
+ 6583 23055
= 23056 1
+ 1 23053
+ 5 23055
= 23059 8
= 23055 1
* 1 22980
+ 22777 23062
* 5 22984
+ 436 23064
= 23065 22847
* 5 8
+ 436 59
= 23067 23068
spec 73 1 6593
spec 23069 22777 23070
refl 23063
law 23072
subst 23066 23062 22785 23071 23073
spec 23069 22980 23070
subst 23061 23063 22786 23074 23075
refl 23058
law 23077
subst 23060 23053 22786 23076 23078
+ 1 23055
= 23056 23080
refl 23054
law 23082
subst 23081 52 1 6601 23083
subst 23057 23058 22989 23079 23084
spec 6608 22981 6609
subst 23052 23054 22989 23085 23086
refl 23049
law 23088
subst 23051 23043 22989 23087 23089
+ 1 23046
= 23047 23091
= 23045 1
* 51 22981
+ 16425 23094
* 51 22985
+ 16425 23096
= 23097 1
+ 51 23094
+ 51 23096
= 23100 328
= 23096 1
* 51 22980
+ 55 23103
* 51 22984
+ 259 23105
= 23106 1
+ 1 23103
+ 5 23105
= 23109 8
= 23105 1
* 51 22777
+ 55 23112
* 51 436
+ 259 23114
= 23115 1
+ 1 23112
+ 5 23114
= 23118 8
spec 56 22777 3455
refl 23117
law 23121
subst 23119 23112 22777 23120 23122
+ 1 23114
= 23115 23124
refl 23113
law 23126
subst 23125 55 1 6498 23127
subst 23116 23117 22980 23123 23128
spec 20969 1 20970
spec 20968 22777 23130
subst 23111 23113 22980 23129 23131
refl 23108
law 23133
subst 23110 23103 22980 23132 23134
+ 1 23105
= 23106 23136
refl 23104
law 23138
subst 23137 55 1 6498 23139
subst 23107 23108 22981 23135 23140
spec 20968 22980 23130
subst 23102 23104 22981 23141 23142
refl 23099
law 23144
subst 23101 23094 22981 23143 23145
+ 1 23096
= 23097 23147
refl 23095
law 23149
subst 23148 16425 51 16507 23150
subst 23098 23099 22982 23146 23151
spec 21639 22981 21640
subst 23093 23095 22982 23152 23153
refl 23044
law 23155
subst 23092 23042 22982 23154 23156
subst 23048 23049 22990 23090 23157
spec 6509 1 6510
spec 6508 22982 23159
subst 22988 23044 22990 23158 23160
subst 22988 22990 22791 23041 23161
* 328 22793
* 6377 22796
= 23164 6506
= 22796 1
* 328 328
* 6377 6377
= 23168 1
+ 328 22980
spec 21513 22980 22048
* 1 328
+ 21637 23172
* 51 6377
* 5 6377
+ 23174 23175
= 23176 1
+ 328 23172
+ 6377 23175
= 23179 21512
= 23175 1
+ 52 22777
+ 6583 436
+ 1 436
= 23183 23184
refl 23182
law 23186
subst 23185 52 1 6601 23187
spec 6608 1 6609
subst 23181 23182 22980 23188 23189
refl 23178
law 23191
subst 23180 23172 22980 23190 23192
+ 1 23175
= 23176 23194
= 23174 1
+ 16425 259
= 23197 1
+ 51 55
+ 51 259
= 23200 328
refl 23199
law 23202
subst 23201 55 1 6498 23203
+ 1 259
= 23197 23205
refl 21638
law 23207
subst 23206 16425 51 16507 23208
subst 23198 23199 328 23204 23209
spec 21639 1 21640
subst 23196 21638 328 23210 23211
refl 23173
law 23213
subst 23195 21637 328 23212 23214
subst 23177 23178 23170 23193 23215
spec 6508 328 23159
subst 23169 23173 23170 23216 23217
subst 23169 23170 22982 23171 23218
* 328 208
* 6377 6
= 23221 6506
refl 23220
law 23223
subst 23222 208 328 22069 23224
* 1 6
= 22796 23226
refl 22793
law 23228
subst 23227 208 328 22069 23229
subst 23166 23220 23167 23225 23230
subst 23166 23167 22982 23219 23231
refl 23163
law 23233
subst 23165 22793 22982 23232 23234
* 1 22796
= 22797 23236
refl 22794
law 23238
subst 23237 208 328 22069 23239
subst 22979 23163 22983 23235 23240
subst 22979 22983 22791 23162 23241
refl 22795
law 23243
subst 22978 22794 22791 23242 23244
subst 22800 22960 22801 22977 23245
subst 22800 22801 22792 22959 23246
subst 22799 22795 22792 23247 23244
+ 51 328
+ 51 22980
* 23249 23250
+ 51 6377
+ 51 22984
* 23252 23253
= 23254 1
+ 1 22989
+ 51 23256
+ 23250 23257
+ 5 22991
+ 51 23259
+ 23253 23260
= 23261 1
+ 22980 23257
+ 51 23263
+ 22984 23260
+ 51 23265
= 23266 328
= 23265 1
+ 22777 23257
+ 1 23269
+ 436 23260
+ 5 23271
= 23272 8
= 23271 1
+ 22777 23256
+ 51 23275
+ 436 23259
+ 51 23277
= 23278 328
= 23277 1
spec 23013 22989 23014
subst 23280 23007 22789 23018 23281
refl 23276
law 23283
subst 23279 23275 22789 23282 23284
spec 22849 23256 22856
subst 23274 23276 22817 23285 23286
refl 23270
law 23288
subst 23273 23269 22817 23287 23289
spec 23020 23257 23021
subst 23268 23270 22818 23290 23291
subst 23268 22818 22791 22819 23292
refl 23264
law 23294
subst 23267 23263 22791 23293 23295
+ 23253 1
+ 51 23019
= 23297 23298
spec 21514 22980 21515
spec 23299 23257 23300
subst 23262 23264 22792 23296 23301
* 51 23250
* 328 23250
+ 23303 23304
* 51 23253
* 6377 23253
+ 23306 23307
= 23308 1
+ 23250 23304
+ 23253 23307
= 23311 23297
= 23307 1
+ 1 22785
+ 23250 23314
+ 5 22802
+ 23253 23316
= 23317 1
+ 22980 23314
+ 51 23319
+ 22984 23316
+ 51 23321
= 23322 328
= 23321 1
+ 22777 23314
+ 1 23325
+ 436 23316
+ 5 23327
= 23328 8
spec 23013 22785 23014
refl 23326
law 23331
subst 23329 23325 22989 23330 23332
spec 23020 23314 23021
subst 23324 23326 23256 23333 23334
refl 23320
law 23336
subst 23323 23319 23256 23335 23337
spec 23299 23314 23300
subst 23318 23320 23257 23338 23339
* 1 23250
+ 23303 23341
* 5 23253
+ 23306 23343
= 23344 1
+ 23250 23341
+ 23253 23343
= 23347 23297
= 23343 1
+ 52 23062
+ 6583 23064
= 23351 1
+ 1 23062
+ 5 23064
= 23354 8
refl 23353
law 23356
subst 23355 23062 22785 23071 23357
+ 1 23064
= 23351 23359
refl 23350
law 23361
subst 23360 52 1 6601 23362
subst 23352 23353 23314 23358 23363
spec 6608 22980 6609
subst 23349 23350 23314 23364 23365
refl 23346
law 23367
subst 23348 23341 23314 23366 23368
+ 1 23343
= 23344 23370
= 23306 1
+ 16425 23103
+ 16425 23105
= 23374 1
+ 51 23103
+ 51 23105
= 23377 328
refl 23376
law 23379
subst 23378 23103 22980 23132 23380
= 23374 23136
refl 23373
law 23383
subst 23382 16425 51 16507 23384
subst 23375 23376 23250 23381 23385
spec 21639 22980 21640
subst 23372 23373 23250 23386 23387
refl 23342
law 23389
subst 23371 23303 23250 23388 23390
subst 23345 23346 23315 23369 23391
spec 6508 23250 23159
subst 23313 23342 23315 23392 23393
subst 23313 23315 23257 23340 23394
refl 23310
law 23396
subst 23312 23304 23257 23395 23397
+ 1 23307
= 23308 23399
refl 23305
law 23401
subst 23400 23303 23250 23388 23402
subst 23309 23310 23258 23398 23403
* 23252 1
+ 55 6506
= 23405 23406
spec 6509 328 6510
spec 23407 23250 23408
subst 23255 23305 23258 23404 23409
subst 23255 23258 22792 23302 23410
* 208 1
s 23412
* 23249 23413
* 23252 22782
= 23415 23405
= 22782 1
+ 22980 51
+ 22984 51
= 23419 1
+ 51 22777
+ 1 23421
spec 21001 22777 21003
+ 22777 51
+ 1 23424
+ 436 51
+ 5 23426
= 23427 8
= 22847 23184
spec 15 22777 3455
spec 23429 51 23430
refl 23425
law 23432
subst 23428 23424 23421 23431 23433
spec 23020 51 23021
subst 23420 23425 23422 23434 23435
subst 23420 23422 23250 23423 23436
s 22980
= 1 23419
+ 22980 0
s 23440
+ 22984 0
s 23442
= 23443 208
add0 22980
law 23445
refl 23441
law 23447
subst 23444 23440 22980 23446 23448
addS 22980 0
law 23450
subst 23420 23441 23438 23449 23451
refl 23418
law 23453
subst 23439 23418 23438 23452 23454
= 22782 208
= 22781 1
* 328 1
* 6377 5
= 23459 1
+ 55 22777
+ 259 436
= 23462 23184
refl 23461
law 23464
subst 23463 55 1 6498 23465
spec 6508 1 23159
subst 23460 23461 22980 23466 23467
= 22781 64
refl 23412
law 23470
subst 23469 208 328 22069 23471
subst 23457 23458 22980 23468 23472
refl 23413
law 23474
subst 23456 23412 22980 23473 23475
subst 23417 23438 23418 23455 23476
subst 23417 23418 23250 23437 23477
refl 23414
law 23479
subst 23416 23413 23250 23478 23480
* 1 22782
= 22783 23482
s 208
= 16065 1
+ 328 51
+ 6377 51
= 23487 1
+ 51 16534
+ 51 6401
= 23490 328
refl 23489
law 23492
subst 23491 16534 328 22053 23493
spec 21513 51 22048
subst 23488 23489 23249 23494 23495
s 328
= 1 23487
+ 328 0
s 23499
+ 6377 0
s 23501
= 23502 208
add0 328
law 23504
refl 23500
law 23506
subst 23503 23499 328 23505 23507
addS 328 0
law 23509
subst 23488 23500 23497 23508 23510
refl 23486
law 23512
subst 23498 23486 23497 23511 23513
= 16065 208
refl 23484
law 23516
subst 23515 208 328 22069 23517
subst 23485 23497 23486 23514 23518
subst 23485 23486 23249 23496 23519
* 23484 23413
refl 23521
law 23522
subst 23483 23484 23249 23520 23523
subst 22784 23414 23251 23481 23524
subst 22784 23251 22792 23411 23525
subst 22784 22792 22795 23248 23526
subst 22780 208 5 11114 23527
mp 22773 22774 23528
intro 23529
mp 22770 3455 23530
intro 23531
gen 23532
mp 211 11107 23533
intro 23534
dne 23535
intro 23536
gen 23537
mp 444 22764 23538
intro 23539
spec 213 1 3455
mp 207 23541 9257
intro 23542
gen 23543
mp 435 23540 23544
intro 23545
imp 422 89
all 23547
= 18283 17
imp 23549 89
all 23550
imp 23551 89
imp 23552 89
imp 706 23553
imp 23554 89
imp 23555 89
all 23556
imp 23557 89
* 208 5
spec 412 23559 3455
spec 23558 17 23560
imp 714 89
all 23562
imp 23563 89
spec 23562 1 3455
imp 18290 714
* 474 1
+ 23567 5
= 23568 605
imp 23569 89
all 23570
imp 23571 89
imp 23572 89
imp 15555 23573
imp 23574 89
imp 23575 15564
all 23576
= 415 612
imp 23578 89
all 23579
imp 23580 89
imp 23581 89
imp 283 23582
imp 23583 89
= 612 285
imp 23585 89
all 23586
imp 23587 89
imp 23588 89
imp 283 23589
imp 23590 89
imp 23584 23591
all 23592
all 23593
spec 426 127 3455
spec 23594 17 23595
spec 23577 5 23596
spec 23566 1 23597
mp 422 23598 3455
mp 292 23565 23599
intro 23600
mp 23564 3455 23601
intro 23602
gen 23603
mp 23548 23561 23604
intro 23605
dne 23606
gen 23607
gen 23608
gen 23609
mp 433 23546 23610
intro 23611
mp 421 3455 18429
intro 23613
dne 23614
mp 283 3455 23615
mp 419 3455 3455
intro 23617
intro 23618
mp 421 3455 23619
intro 23620
dne 23621
spec 557 1 3455
= 1 18442
subst 23624 415 142 3455 18450
subst 5463 415 285 18451 23625
mp 286 23623 23626
intro 23627
mp 559 3455 23628
intro 23629
gen 23630
mp 418 23622 23631
intro 23632
dne 23633
mp 289 23616 23634
intro 23635
intro 23636
gen 23637
gen 23638
gen 23639
gen 23640
mp 427 23612 23641
intro 23642
= 401 183
imp 23644 89
all 23645
imp 23646 89
imp 23647 89
imp 399 23648
imp 23649 89
imp 23650 89
all 23651
imp 23652 89
imp 411 23653
all 23654
= 11119 0
imp 23656 89
all 23657
imp 23658 89
imp 23659 89
imp 11118 23660
imp 23661 89
imp 23662 89
all 23663
imp 23664 89
ind 411
+ 58 0
= 23667 0
imp 23668 89
all 23669
imp 23670 89
imp 23671 89
imp 332 23672
imp 23673 89
spec 23663 0 3455
mp 332 3455 22017
* 208 0
+ 23677 0
= 23678 0
spec 23669 0 3455
* 6 0
+ 23681 0
= 23682 1
mul0 208
law 23684
add0 23677
law 23686
subst 23683 23677 0 23685 23687
mp 23679 23680 23688
intro 23689
mp 23671 23676 23690
intro 23691
mp 23674 23675 23692
intro 23693
mp 23665 23666 23694
+ 661 5
= 23696 395
imp 23697 89
all 23698
imp 23699 89
imp 23700 89
imp 8050 23701
imp 23702 89
imp 23703 89
all 23704
imp 23705 89
mp 405 3455 3455
intro 23707
intro 23708
mp 407 3455 23709
intro 23710
dne 23711
+ 6896 5
= 23713 651
imp 23714 89
all 23715
imp 23716 89
imp 23717 89
imp 11145 23718
imp 23719 89
imp 23720 89
all 23721
imp 23722 89
= 6 395
imp 23724 89
= 15769 651
imp 23726 89
all 23727
imp 23728 89
+ 661 183
= 23730 395
imp 23731 89
all 23732
imp 23733 89
imp 23734 89
imp 23729 23735
imp 23736 89
spec 23721 6 3455
imp 6400 89
= 15774 5
imp 23740 89
all 23741
imp 23742 89
imp 23739 23743
imp 8062 23744
spec 225 6 3455
spec 23745 395 23746
mp 17666 23747 3455
mp 23725 23748 3455
mp 23729 3455 23749
+ 400 6
= 23751 183
spec 23732 1 3455
+ 658 183
= 23754 1
s 401
s 18472
= 23757 208
refl 23756
law 23759
subst 23758 401 17 3455 23760
addS 400 5
law 23762
subst 23755 23756 183 23761 23763
mp 23752 23753 23764
intro 23765
mp 23734 23750 23766
intro 23767
mp 23737 23738 23768
intro 23769
mp 23723 3455 23770
intro 23771
+ 661 0
= 23773 395
imp 23774 89
all 23775
imp 23776 89
imp 23777 89
imp 8927 23778
imp 23779 89
spec 23721 0 3455
spec 332 127 3455
mp 8927 3455 23782
* 395 208
+ 23784 0
= 23785 183
spec 23775 208 3455
+ 18890 0
= 23788 1
+ 400 395
= 18735 1
+ 64 1
+ 64 183
= 23792 23793
= 1 651
= 1 183
refl 6
law 23797
subst 23796 6 395 3455 23798
refl 395
law 23800
subst 23795 395 6 23799 23801
+ 58 6
refl 23803
law 23804
subst 23794 6 395 23802 23805
subst 23791 23751 183 23764 23806
mulS 395 1
law 23808
add0 23784
law 23810
subst 23789 23784 23790 23809 23811
subst 23789 23790 183 23807 23812
mp 23786 23787 23813
intro 23814
mp 23777 23783 23815
intro 23816
mp 23780 23781 23817
intro 23818
mp 23723 3455 23819
intro 23820
mp 23725 23772 23821
intro 23822
dne 23823
mp 23723 3455 23824
intro 23825
gen 23826
mp 404 23712 23827
intro 23828
dne 23829
intro 23830
mp 407 3455 18626
intro 23832
dne 23833
mp 399 23831 23834
mp 23706 3455 23835
intro 23836
gen 23837
mp 410 3455 23838
intro 23839
dne 23840
intro 23841
gen 23842
mp 23655 23695 23843
gen 23844
mp 413 23643 23845
intro 23846
= 8 395
imp 23848 89
all 23849
imp 23850 89
imp 23851 380
imp 341 23852
all 23853
imp 23854 384
imp 23855 89
imp 23856 89
imp 341 23857
imp 23858 89
imp 23859 89
all 23860
imp 23861 89
imp 392 23862
all 23863
imp 1844 380
imp 341 23865
all 23866
imp 23867 215
imp 23868 89
imp 23869 89
imp 341 23870
imp 23871 89
imp 23872 89
all 23873
imp 23874 89
ind 392
= 59 183
imp 23877 89
all 23878
imp 23879 89
imp 1844 23880
imp 341 23881
all 23882
imp 117 89
imp 23883 23884
imp 23885 89
imp 23886 89
imp 332 23887
imp 23888 89
spec 23873 208 3455
= 328 0
imp 23891 89
all 23892
imp 23893 89
spec 196 0 3455
spec 5678 1 5679
spec 5677 0 23896
mp 341 23897 3455
mp 1844 23898 3455
mp 23894 23895 23899
intro 23900
dne 23901
intro 23902
intro 23903
gen 23904
mp 23883 3455 23905
mp 117 23906 18265
intro 23907
mp 23886 23676 23908
intro 23909
mp 23889 23890 23910
intro 23911
mp 23875 23876 23912
= 8 651
imp 23914 89
all 23915
imp 23916 89
imp 23917 380
imp 341 23918
all 23919
imp 725 89
imp 23920 23921
imp 23922 89
imp 23923 89
imp 341 23924
imp 23925 89
imp 23926 89
all 23927
imp 23928 89
* 5 183
= 328 23930
imp 23931 89
all 23932
imp 23933 89
* 17 395
= 59 23935
imp 23936 89
all 23937
imp 23938 89
imp 23851 23939
imp 341 23940
all 23941
= 128 23930
imp 23943 89
all 23944
imp 23945 89
imp 23946 89
imp 23942 23947
imp 23948 89
imp 23949 89
imp 23934 23950
imp 23951 89
spec 23927 23226 3455
spec 348 1 3455
spec 347 6 23954
mp 341 23955 3455
spec 332 5 3455
mp 9277 23956 23957
mp 23934 3455 23958
imp 23796 89
spec 7370 183 7372
imp 460 509
imp 341 23962
spec 23963 1 3455
mp 341 23964 3455
spec 363 17 8051
spec 224 183 21347
mp 23851 23967 3455
mp 23960 23968 3455
mp 399 23966 23969
mp 376 23965 23970
mp 380 23961 23971
mp 23939 3455 23972
intro 23973
= 64 23930
spec 23937 5 3455
= 1464 23935
subst 1783 1 183 3455 6769
* 1 395
= 400 23979
spec 66 183 3455
spec 23980 5 23981
subst 23977 183 1 23978 23982
mp 23975 23976 23983
intro 23984
mp 23939 3455 23985
intro 23986
mp 23960 23974 23987
intro 23988
dne 23989
intro 23990
intro 23991
gen 23992
mp 23942 3455 23993
= 8 23930
imp 23995 89
all 23996
imp 23997 89
spec 11945 1 11946
spec 19114 23226 23999
mp 136 24000 3455
spec 371 1 3455
spec 370 6 24002
mp 9277 24003 23957
mp 23998 24001 24004
mp 23946 23994 24005
intro 24006
mp 23949 23959 24007
intro 24008
mp 23952 23953 24009
intro 24010
intro 24011
mp 136 3455 3455
intro 24013
intro 24014
mp 385 3455 24015
intro 24016
dne 24017
mp 136 24012 24018
intro 24019
mp 383 3455 3455
intro 24021
intro 24022
mp 385 3455 24023
intro 24024
dne 24025
mp 383 24020 24026
intro 24027
mp 386 3455 3455
intro 24029
intro 24030
mp 388 3455 24031
intro 24032
dne 24033
mp 386 24028 24034
intro 24035
mp 388 3455 17632
intro 24037
dne 24038
mp 341 24036 24039
intro 24040
mp 389 24041 3455
mp 23929 3455 24042
intro 24043
gen 24044
mp 391 3455 24045
intro 24046
dne 24047
intro 24048
gen 24049
mp 23864 23913 24050
gen 24051
mp 394 23847 24052
intro 24053
+ 7385 1
= 24055 69
imp 24056 89
all 24057
imp 24058 89
= 25 7385
imp 24060 89
all 24061
imp 24062 89
= 128 20389
imp 24064 89
all 24065
imp 24066 89
+ 20389 1
= 24068 5
imp 24069 89
all 24070
imp 24071 89
imp 24072 136
imp 24067 24073
spec 19115 6583 19116
spec 24074 59 24075
= 5 6583
imp 2097 136
spec 125 5 3455
spec 24078 6583 24079
= 1 7385
refl 6583
law 24082
subst 24081 6583 5 14431 24083
mp 24077 24080 24084
mp 24063 24076 24085
= 24068 163
imp 24087 89
all 24088
imp 24089 89
imp 341 24090
imp 7943 24091
= 162 1988
imp 24093 89
all 24094
imp 24095 89
imp 123 24096
imp 19155 24097
all 24098
= 8518 163
imp 24100 89
all 24101
imp 24102 89
imp 123 24103
imp 8975 24104
all 24105
all 24106
spec 172 5 3455
spec 24107 5 24108
spec 24099 51 24109
spec 24092 1 24110
mp 7939 24111 7965
mp 341 24112 3455
mp 24059 24086 24113
intro 24114
gen 24115
gen 24116
mp 372 24054 24117
intro 24118
+ 6405 1
= 24120 6401
imp 24121 89
all 24122
imp 24123 89
= 6542 18
imp 24125 89
all 24126
imp 24127 89
imp 24128 1414
all 24129
spec 181 5 3455
spec 24130 1 24131
spec 179 51 24132
= 184 6401
imp 24134 89
all 24135
imp 24136 89
= 24120 183
imp 24138 89
all 24139
imp 24140 89
+ 6330 1
= 24142 395
imp 24143 89
all 24144
imp 24145 89
= 24142 5
imp 24147 89
all 24148
imp 24149 89
imp 8062 24150
imp 24146 24151
+ 6332 1
= 24153 17
imp 24154 89
all 24155
imp 24156 89
= 24153 5
imp 24158 89
all 24159
imp 24160 89
imp 123 24161
imp 24157 24162
all 24163
spec 140 6401 3455
spec 24164 6 24165
spec 24152 16534 24166
= 6401 6
imp 6407 24150
spec 125 6401 3455
spec 24169 6 24170
subst 23796 6 6377 6423 23798
subst 6407 6377 6 24172 6404
mp 24168 24171 24173
mp 24141 24167 24174
= 7 6401
imp 24176 89
all 24177
imp 24178 89
imp 201 8062
imp 8987 24180
spec 11436 208 11437
spec 24181 16534 24182
mp 188 24183 3455
= 208 16534
imp 22051 201
spec 125 208 3455
spec 24186 16534 24187
subst 22054 16534 328 22053 22067
subst 22051 328 16534 24189 22069
mp 24185 24188 24190
mp 24179 24184 24191
mp 24137 24175 24192
mp 24124 24133 24193
intro 24194
gen 24195
gen 24196
mp 365 24119 24197
intro 24198
= 1513 445
imp 24200 89
all 24201
imp 24202 89
* 127 64
= 24204 69
spec 24201 64 3455
* 142 4757
= 24207 1
* 350 5
* 1988 17
= 24210 1464
refl 24209
law 24212
subst 24211 350 17 3455 24213
= 1 24210
spec 7859 5 7864
subst 24215 24209 24204 24216 24213
subst 24208 24209 69 24214 24217
mp 24205 24206 24218
intro 24219
mp 24203 3455 24220
intro 24221
gen 24222
mp 353 3455 24223
intro 24224
dne 24225
intro 24226
gen 24227
gen 24228
gen 24229
mp 362 24199 24230
intro 24231
+ 16425 1
= 24233 69
imp 24234 89
all 24235
imp 24236 89
= 328 16425
imp 24238 89
all 24239
imp 24240 89
= 24233 5
imp 24242 89
all 24243
imp 24244 89
imp 24245 341
imp 24241 24246
spec 5678 16425 5679
spec 24247 59 24248
= 51 16425
imp 11825 341
spec 125 51 3455
spec 24251 16425 24252
= 1 16425
refl 16425
law 24255
subst 24254 16425 51 16507 24256
mp 24250 24253 24257
mp 24241 24249 24258
= 24233 163
imp 24260 89
all 24261
imp 24262 89
imp 341 24263
imp 586 24264
= 19166 1988
imp 24266 89
all 24267
imp 24268 89
imp 123 24269
imp 456 24270
all 24271
spec 19181 5 19182
spec 24272 51 24273
spec 24265 1 24274
mp 337 24275 3455
mp 341 24276 3455
mp 24237 24259 24277
intro 24278
intro 24279
gen 24280
gen 24281
mp 349 24232 24282
intro 24283
gen 9283
mp 333 24284 24285
intro 24286
= 51 304
imp 24288 89
all 24289
imp 24290 89
imp 24291 89
imp 302 24292
imp 24293 89
imp 16396 24294
imp 277 24295
all 24296
all 24297
imp 24298 16415
imp 24299 89
imp 24300 89
imp 16389 24301
imp 24302 89
imp 24303 89
all 24304
imp 24305 89
spec 325 51 3455
= 295 16458
imp 24308 89
all 24309
imp 24310 89
+ 16463 293
= 51 24312
imp 24313 89
all 24314
imp 24315 89
imp 24316 89
imp 24311 24317
imp 24318 89
imp 16454 24319
imp 277 24320
all 24321
all 24322
imp 24323 16476
imp 24324 89
imp 24325 89
imp 16439 24326
imp 24327 89
spec 24304 51 3455
mp 24323 3455 16580
mp 16439 24330 16552
intro 24331
mp 24325 16553 24332
intro 24333
mp 24328 24329 24334
intro 24335
mp 24306 24307 24336
intro 24337
mp 327 24287 24338
intro 24339
mp 201 3455 18971
intro 24341
dne 24342
intro 24343
gen 24344
gen 24345
mp 256 24340 24346
intro 24347
imp 1783 89
spec 224 5 21347
mp 219 24350 10870
spec 24078 1 24079
subst 1783 1 5 3455 6769
mp 119 24352 24353
mp 123 3455 24354
intro 24355
mp 24349 24351 24356
intro 24357
gen 24358
gen 24359
mp 252 24348 24360
intro 24361
imp 132 89
= 236 235
= 235 13862
imp 24365 8118
imp 2640 24366
= 13862 236
imp 24368 1695
imp 1414 24369
all 24370
spec 241 5 3455
spec 24371 17 24372
spec 24367 1 24373
imp 23921 460
spec 221 17 3455
spec 24375 5 24376
mp 24363 24377 3455
mp 472 24374 24378
* 127 6
= 1 24380
refl 235
law 24382
subst 24381 235 236 3455 24383
mp 24364 24379 24384
subst 1719 5 17 24385 6432
mp 37 3455 24386
intro 24387
= 13862 235
imp 24389 6908
imp 147 24390
* 142 208
= 24392 236
imp 24393 8735
imp 10650 24394
all 24395
spec 241 17 3455
spec 24396 5 24397
spec 24391 1 24398
mp 132 24399 3455
mp 237 24400 3455
mp 37 3455 24401
intro 24402
mp 24363 24388 24403
intro 24404
dne 24405
intro 24406
gen 24407
gen 24408
gen 24409
mp 245 24362 24410
intro 24411
= 23226 0
= 142 143
= 1 19779
refl 8463
law 24416
subst 24415 8463 127 8465 24417
subst 24414 0 1 9255 24418
subst 3926 128 17 3455 24419
intro 24420
= 23792 0
= 20226 0
imp 24423 206
spec 233 64 3455
spec 24424 1 24425
+ 4757 5
= 24427 1
= 1 23930
mulS 1 5
law 24430
refl 23226
law 24432
subst 24429 23226 23792 24431 24433
subst 24428 23226 0 3455 24434
mp 24422 24426 24435
mp 206 24421 24436
intro 24437
+ 24380 23226
+ 24380 0
= 24439 24440
+ 1 23930
= 24442 16516
= 23930 0
imp 24443 24444
+ 1 23935
= 24446 13
= 23935 5
imp 24447 24448
all 24449
spec 46 23226 3455
spec 24450 0 24451
spec 24445 24380 24452
* 142 183
+ 24454 23930
= 24455 1
* 128 6
* 6484 183
= 24458 1
* 17 6
* 127 183
= 24461 1
+ 24454 0
= 1 24463
add0 24380
law 24465
refl 24440
law 24467
subst 24464 24440 24380 24466 24468
= 1 24454
refl 24380
law 24471
subst 24470 24380 24460 3455 24472
subst 24462 24380 24440 24469 24473
* 1 183
= 24458 24475
refl 24457
law 24477
subst 24476 128 17 3455 24478
subst 24459 24460 24440 24474 24479
+ 6462 127
+ 64 24481
+ 1 24482
= 1 24458
* 10161 6377
+ 5 142
* 24486 6379
= 24487 1
+ 1 64
+ 24489 24481
+ 22288 1
+ 5 20226
= 24491 24492
spec 22 64 19568
spec 24493 24481 24494
* 1 6377
* 127 6377
+ 24496 24497
* 5 6379
* 142 6379
+ 24499 24500
= 24501 1
+ 24489 24497
+ 22288 24500
= 24504 24491
= 24500 1
+ 127 6462
spec 6335 6462 6336
+ 20389 163
+ 7417 161
= 24510 1
+ 127 163
+ 142 161
= 24513 143
refl 24512
law 24515
subst 24514 163 6462 13894 24516
= 24510 22573
spec 53 127 3455
refl 24509
law 24520
subst 24518 20389 127 24519 24521
subst 24511 24512 24507 24517 24522
* 142 328
+ 7417 1513
= 24524 24525
spec 22358 51 22359
spec 24526 5 24527
subst 24506 24509 24507 24523 24528
subst 24506 24507 24481 24508 24529
refl 24503
law 24531
subst 24505 24497 24481 24530 24532
+ 1 24500
= 24501 24534
= 24499 1
+ 52 64
+ 6583 4757
+ 1 4757
= 24538 24539
refl 24537
law 24541
subst 24540 52 1 6601 24542
spec 6608 5 6609
subst 24536 24537 24489 24543 24544
refl 24498
law 24546
subst 24535 24496 24489 24545 24547
subst 24502 24503 24490 24533 24548
* 24486 1
+ 59 1513
= 24550 24551
spec 79 127 19689
spec 24552 6377 24553
subst 24488 24498 24490 24549 24554
subst 24488 24490 24483 24495 24555
* 10161 6
* 24486 183
= 24558 24550
refl 24557
law 24560
subst 24559 6 6377 6423 24561
spec 6335 1 6336
subst 24476 128 10161 24563 24478
subst 24459 24557 24485 24562 24564
subst 24459 24485 24483 24556 24565
subst 24484 24457 24483 24566 24478
+ 24481 24489
+ 2205 142
+ 24569 22288
= 24570 1
+ 64 127
+ 1 24572
+ 6462 24573
+ 4757 142
+ 5 24575
+ 2205 24576
= 24577 1
+ 6462 24572
+ 1 24579
+ 2205 24575
+ 5 24581
= 24582 8
+ 2205 20226
+ 4757 21499
= 24584 24585
spec 22465 64 22466
spec 24586 127 24587
refl 24580
law 24589
subst 24583 24579 24482 24588 24590
spec 22465 1 22466
spec 21501 24572 24592
subst 24578 24580 24483 24591 24593
+ 127 24489
+ 6462 24595
+ 142 22288
+ 2205 24597
= 24598 21499
= 24597 1
+ 127 64
+ 1 24601
+ 142 4757
+ 5 24603
= 24604 8
spec 6335 64 6336
refl 24602
law 24607
subst 24605 24601 24572 24606 24608
spec 6525 64 20003
subst 24600 24602 24573 24609 24610
refl 24596
law 24612
subst 24599 24595 24573 24611 24613
+ 24569 1
+ 2205 143
= 24615 24616
+ 973 5
+ 24618 1
= 24619 22461
all 24620
spec 23 6462 3455
spec 24621 127 24622
spec 24617 24489 24623
subst 24571 24596 24574 24614 24624
subst 24571 24574 24483 24594 24625
+ 24481 23226
+ 24569 23930
= 24628 24615
= 23930 1
= 23930 59
subst 24631 6 6377 6423 24433
subst 24630 24496 24489 24545 24632
refl 24627
law 24634
subst 24629 23226 24489 24633 24635
= 24455 24442
= 24454 1
= 24454 1513
subst 24639 6 6377 6423 24472
subst 24638 24497 24481 24530 24640
refl 24439
law 24642
subst 24637 24380 24481 24641 24643
subst 24456 24627 24568 24636 24644
subst 24456 24568 24483 24626 24645
subst 24456 24483 24457 24567 24646
subst 24456 24457 24440 24480 24647
mp 24441 24453 24648
mp 24413 24438 24649
mp 6908 3455 24650
intro 24651
gen 24652
mp 131 3455 24653
intro 24654
dne 24655
intro 24656
intro 24657
gen 24658
gen 24659
gen 24660
mp 242 24412 24661
intro 24662
+ 5 208
= 24664 0
= 208 0
imp 24665 24666
imp 232 24667
all 24668
= 16516 0
imp 24670 1553
ind 232
mp 24671 24672 9249
= 9 0
nz 8
law 24675
s 18
= 24677 1
+ 17 6
= 1 24679
addS 5 1
law 24681
refl 24664
law 24683
subst 24680 24664 9 24682 24684
subst 24678 24664 0 3455 24685
mp 24674 24676 24686
intro 24687
dne 24688
intro 24689
intro 24690
gen 24691
mp 24669 24673 24692
gen 24693
mp 234 24663 24694
intro 24695
spec 11436 1 11437
spec 8064 5 24697
spec 16046 1 16047
mp 123 24699 3455
mp 202 24700 3455
mp 201 24698 24701
mp 219 24702 3455
mp 16557 16558 24703
intro 24704
dne 24705
intro 24706
intro 24707
gen 24708
gen 24709
mp 230 24696 24710
intro 24711
mp 207 23541 3455
spec 2633 1 3455
+ 651 5
= 24715 1
= 1 148
refl 150
law 24718
subst 24717 150 17 3455 24719
subst 1871 17 150 24720 6918
= 24715 143
+ 51 10161
+ 127 208
+ 142 6
= 1 24725
= 24725 1
+ 142 6377
= 24728 1
+ 51 6484
= 24730 328
refl 6521
law 24732
subst 24731 128 10161 24563 24733
spec 6390 1 6396
subst 24729 6521 24723 24734 24735
= 24725 143
refl 24724
law 24738
subst 24737 208 328 22069 24739
subst 24727 6520 24723 24736 24740
subst 24726 24724 24723 24741 24739
+ 6318 1
+ 6518 5
= 24744 1
+ 6518 1
= 24746 6389
spec 21514 127 21515
spec 24747 1 24748
subst 24745 6521 24723 24734 24749
= 24715 13
refl 755
law 24752
subst 24751 395 6318 20548 24753
subst 24716 24743 24723 24750 24754
subst 24716 24723 24724 24742 24755
subst 24722 208 5 11114 24756
subst 24716 150 17 24721 24757
mp 2594 24714 24758
intro 24759
mp 2635 3455 24760
intro 24761
gen 24762
mp 211 24713 24763
intro 24764
dne 24765
mp 2597 3455 24766
intro 24767
= 127 128
subst 24769 0 1 9255 14453
subst 8713 25 5 3455 24770
mp 37 3455 24771
intro 24772
dne 24773
mp 2597 3455 24774
intro 24775
mp 207 24768 24776
intro 24777
dne 24778
mp 2597 3455 24779
intro 24780
gen 24781
mp 122 3455 24782
intro 24783
dne 24784
intro 24785
intro 24786
gen 24787
gen 24788
mp 226 24712 24789
intro 24790
= 8 183
imp 24792 89
all 24793
imp 24794 89
imp 253 24795
all 24796
imp 221 24797
all 24798
imp 112 89
imp 24800 1844
all 24801
ind 221
mp 112 3455 9187
intro 24804
dne 24805
intro 24806
gen 24807
mp 24802 24803 24808
spec 190 1 3455
spec 189 17 24810
spec 24375 1 3455
imp 725 8955
spec 190 17 3455
spec 24813 1 24814
mp 136 24815 3455
subst 8931 208 5 11114 24816
mp 2597 3455 24817
intro 24818
mp 384 24812 24819
mp 376 24811 24820
subst 23917 208 5 11114 24821
mp 7974 3455 24822
intro 24823
gen 24824
mp 211 24713 24825
intro 24826
dne 24827
mp 24795 3455 24828
intro 24829
spec 112 6 3455
subst 23851 0 1 9255 24831
mp 24795 3455 24832
intro 24833
mp 207 24830 24834
intro 24835
dne 24836
intro 24837
gen 24838
intro 24839
gen 24840
mp 24799 24809 24841
mp 222 24791 24842
intro 24843
imp 24666 89
= 6 208
imp 24846 89
all 24847
imp 24848 89
imp 24845 24849
imp 213 24850
all 24851
= 0 208
imp 24853 89
all 24854
imp 24855 89
imp 1566 24856
ind 213
dne 12879
intro 24859
mp 24857 24858 24860
= 208 208
spec 24847 1 3455
refl 208
law 24864
mp 24862 24863 24865
intro 24866
intro 24867
intro 24868
gen 24869
mp 24852 24861 24870
mp 214 24844 24871
intro 24872
mp 201 24698 3455
spec 125 1 3455
spec 124 5 24875
subst 1719 5 1 3455 6432
mp 1783 24876 24877
mp 219 24874 24878
mp 16557 16558 24879
intro 24880
intro 24881
gen 24882
gen 24883
mp 205 24873 24884
intro 24885
nz 1
law 24887
= 24664 6408
+ 1 6
= 24890 16516
= 6 0
imp 24891 24892
+ 1 183
= 24894 13
= 183 5
imp 24895 24896
all 24897
spec 46 208 3455
spec 24898 0 24899
spec 24893 5 24900
= 24679 1
= 1 6135
refl 6408
law 24904
subst 24903 6408 5 6413 24905
subst 22028 5 6408 24906 3455
+ 17 6377
= 24908 1
spec 6322 1 6328
subst 24909 21000 22025 22035 24910
= 24679 25
subst 24912 208 328 22069 24684
subst 24902 20999 22025 24911 24913
subst 24902 22025 7 22046 24914
subst 24902 7 6408 24907 24915
mp 24889 24901 24916
mp 24666 24888 24917
mp 89 3455 24918
intro 24919
gen 24920
mp 194 3455 24921
intro 24922
dne 24923
intro 24924
gen 24925
mp 197 24886 24926
intro 24927
spec 8985 1 3455
+ 395 5
= 24930 208
= 1 150
refl 25
law 24933
subst 24932 25 5 3455 24934
subst 1719 5 25 24935 6432
= 24930 1
+ 51 42
s 25
= 1 6307
= 6307 1
+ 42 51
= 6314 1
+ 1 6379
spec 21001 17 21003
+ 1 6405
= 6331 8
refl 24946
law 24948
subst 24947 6405 6379 14666 24949
+ 6310 1
= 24951 6324
spec 22 17 19568
spec 24952 51 24953
subst 24943 24946 24944 24950 24954
subst 24943 24944 24938 24945 24955
s 42
= 1 6314
+ 42 0
s 24959
= 6354 208
add0 42
law 24962
refl 24960
law 24964
subst 24961 24959 42 24963 24965
addS 42 0
law 24967
subst 24943 24960 24957 24966 24968
refl 24942
law 24970
subst 24958 24942 24957 24969 24971
= 6307 208
refl 24939
law 24974
subst 24973 25 42 10164 24975
subst 24941 24957 24942 24972 24976
subst 24941 24942 24938 24956 24977
subst 24940 24939 24938 24978 24975
+ 6318 5
= 24980 1
= 6382 328
refl 6321
law 24983
subst 24982 25 42 10164 24984
= 24743 6521
spec 21514 17 21515
spec 24986 1 24987
subst 24981 6321 24938 24985 24988
= 24930 13
refl 184
law 24991
subst 24990 183 6379 14680 24992
subst 24937 22036 24938 24989 24993
subst 24937 24938 24939 24979 24994
subst 24931 25 5 24936 24995
mp 185 24929 24996
intro 24997
mp 8987 3455 24998
intro 24999
gen 25000
mp 122 3455 25001
intro 25002
dne 25003
intro 25004
gen 25005
gen 25006
mp 191 24928 25007
intro 25008
spec 145 1 3455
+ 128 5
= 25011 18
= 6542 128
= 6484 127
imp 25013 25014
= 17191 8
= 17190 5
imp 25016 25017
all 25018
spec 40 128 3455
spec 25019 17 25020
spec 25015 5 25021
+ 6484 17
= 25023 1
+ 1 6310
+ 148 5
= 1 25026
= 25026 1
+ 6315 5
= 25029 1
+ 5 10161
spec 32 127 19860
+ 17 6484
= 25033 25
refl 6324
law 25035
subst 25034 128 10161 24563 25036
spec 6343 1 6347
subst 25030 6324 25031 25037 25038
subst 25030 25031 25025 25032 25039
= 25026 13
refl 174
law 25042
subst 25041 150 6310 6370 25043
subst 25028 24951 25025 25040 25044
subst 25027 174 25025 25045 25043
+ 10161 5
+ 24486 17
= 25048 1
+ 1 150
+ 5 148
= 25051 8
refl 25050
law 25053
subst 25052 150 6310 6370 25054
+ 24486 1
= 25056 6524
spec 22 127 19568
spec 25057 5 25058
subst 25049 25050 25025 25055 25059
= 25023 42
refl 25011
law 25062
subst 25061 128 10161 24563 25063
subst 25024 25047 25025 25060 25064
subst 25024 25025 174 25046 25065
subst 25024 174 18 3455 25066
mp 25012 25022 25067
mp 129 25010 25068
intro 25069
mp 147 3455 25070
intro 25071
gen 25072
mp 177 3455 25073
intro 25074
dne 25075
intro 25076
gen 25077
gen 25078
gen 25079
mp 182 25009 25080
intro 25081
+ 1223 1
= 25083 161
imp 25084 89
all 25085
imp 25086 89
+ 14522 1
= 25088 1223
imp 25089 89
all 25090
imp 25091 89
+ 6462 1513
+ 1223 25093
= 25094 161
spec 25090 25093 3455
+ 2205 64
+ 14522 25097
= 25098 1143
= 1 19423
refl 568
law 25101
subst 25100 568 142 3455 25102
subst 2732 142 568 25103 5530
* 19423 5
+ 2205 25105
+ 14522 25106
* 19423 1
= 25107 25108
= 1 6484
refl 128
law 25111
subst 25110 128 17 3455 25112
subst 1871 17 128 25113 6918
= 25107 1
+ 6462 973
+ 4787 25116
+ 64 25117
* 568 128
* 19423 6484
= 1 25120
= 25120 1
+ 5 461
* 25123 10161
+ 17 605
* 25125 24486
= 25126 1
+ 64 6462
+ 4787 973
+ 25128 25129
+ 4757 2205
+ 1022 7547
+ 25131 25132
= 25133 1
+ 6462 25129
+ 64 25135
+ 2205 25132
+ 4757 25137
= 25138 20226
+ 2205 19500
+ 1022 21499
= 25140 25141
spec 22465 4787 22466
spec 25142 973 25143
refl 25136
law 25145
subst 25139 25135 25117 25144 25146
+ 25131 1
= 25148 24585
spec 20336 6462 20337
spec 25149 25129 25150
subst 25134 25136 25118 25147 25151
* 5 10161
* 461 10161
+ 25153 25154
* 17 24486
* 605 24486
+ 25156 25157
= 25158 1
+ 25128 25154
+ 25131 25157
= 25161 25148
= 25157 1
+ 1368 1223
+ 4795 14522
= 25165 1
+ 4787 1223
+ 1022 14522
= 25168 19500
spec 4781 127 4782
refl 25167
law 25171
subst 25169 1223 973 25170 25172
+ 1 14522
= 25165 25174
refl 25164
law 25176
subst 25175 1368 4787 4798 25177
subst 25166 25167 25129 25173 25178
* 605 8
+ 4795 1639
= 25180 25181
spec 10921 1 10922
spec 25182 127 25183
subst 25163 25164 25129 25179 25184
refl 25160
law 25186
subst 25162 25154 25129 25185 25187
+ 1 25157
= 25158 25189
= 25156 1
+ 59 6462
+ 69 2205
= 25193 22310
refl 25192
law 25195
subst 25194 59 64 4768 25196
spec 19633 1 19634
spec 72 127 25198
subst 25191 25192 25128 25197 25199
refl 25155
law 25201
subst 25190 25153 25128 25200 25202
subst 25159 25160 25130 25188 25203
* 25125 1
+ 70 1639
= 25205 25206
* 150 1
+ 350 59
= 25208 25209
all 25210
spec 80 5 3455
spec 25211 461 25212
spec 25207 10161 25213
subst 25127 25155 25130 25204 25214
subst 25127 25130 25118 25152 25215
* 25123 128
* 25125 6484
= 25218 25205
refl 25217
law 25220
subst 25219 128 10161 24563 25221
* 1 6484
= 25120 25223
spec 10233 5 10234
refl 25119
law 25226
subst 25224 568 25123 25225 25227
subst 25122 25217 25124 25222 25228
subst 25122 25124 25118 25216 25229
subst 25121 25119 25118 25230 25227
+ 4787 6462
+ 64 25232
+ 973 25233
+ 1022 2205
+ 4757 25235
+ 7547 25236
= 25237 1
+ 973 25232
+ 64 25239
+ 7547 25235
+ 4757 25241
= 25242 20226
= 25241 1
+ 973 6462
+ 4787 25245
+ 7547 2205
+ 1022 25247
= 25248 19500
+ 7547 1
+ 1 7547
= 25250 25251
spec 15 973 3455
spec 25252 6462 25253
refl 25246
law 25255
subst 25249 25245 25116 25254 25256
+ 7547 19500
+ 1022 25250
= 25258 25259
+ 7644 8
+ 7644 1
+ 5 25262
= 25261 25263
all 25264
spec 34 973 3455
spec 25265 4787 25266
spec 25260 6462 25267
subst 25244 25246 25117 25257 25268
refl 25240
law 25270
subst 25243 25239 25117 25269 25271
+ 7547 20226
+ 4757 25250
= 25273 25274
spec 25265 64 25266
spec 25275 25232 25276
subst 25238 25240 25118 25272 25277
* 568 1
+ 6462 25279
+ 973 25280
+ 7547 25106
= 25282 25250
= 25106 1
+ 64 4787
+ 6462 25285
+ 4757 1022
+ 2205 25287
= 25288 1
+ 6462 4787
+ 64 25290
+ 2205 1022
+ 4757 25292
= 25293 20226
spec 22311 4787 22312
refl 25291
law 25296
subst 25294 25290 25232 25295 25297
spec 24586 4787 24587
subst 25289 25291 25233 25298 25299
= 25106 21499
= 25105 1
* 25123 1
* 25125 5
= 25304 1
+ 59 1368
+ 69 4795
= 25307 1
+ 64 1368
+ 4757 4795
= 25310 20226
refl 25309
law 25312
subst 25311 1368 4787 4798 25313
= 25307 10890
refl 25306
law 25316
subst 25315 59 64 4768 25317
subst 25308 25309 25285 25314 25318
spec 25207 1 25213
subst 25305 25306 25285 25319 25320
= 25105 64
refl 25279
law 25323
subst 25322 568 25123 25225 25324
subst 25302 25303 25285 25321 25325
refl 25280
law 25327
subst 25301 25279 25285 25326 25328
subst 25284 25286 25233 25300 25329
refl 25281
law 25331
subst 25283 25280 25233 25330 25332
+ 1 25106
= 25107 25334
+ 1223 25280
refl 25336
law 25337
subst 25335 1223 973 25170 25338
subst 25115 25281 25234 25333 25339
subst 25115 25234 25118 25278 25340
subst 25115 25118 25119 25231 25341
subst 25109 128 17 25114 25342
subst 25099 568 142 25104 25343
mp 25095 25096 25344
intro 25345
mp 25092 3455 25346
intro 25347
gen 25348
mp 131 3455 25349
intro 25350
dne 25351
mp 25087 3455 25352
intro 25353
gen 25354
mp 146 3455 25355
intro 25356
dne 25357
intro 25358
intro 25359
gen 25360
gen 25361
gen 25362
gen 25363
mp 173 25082 25364
intro 25365
+ 2496 1
= 25367 148
imp 25368 89
all 25369
imp 25370 89
+ 1226 1
= 25372 2496
imp 25373 89
all 25374
imp 25375 89
+ 2496 8
= 25377 148
spec 25374 8 3455
+ 1226 18
= 25380 10161
+ 19423 1
= 25380 25382
= 25380 1
+ 5 6445
+ 1 25385
+ 568 128
+ 19423 6484
= 1 25388
= 25388 1
+ 25123 10161
+ 25125 24486
= 25392 1
+ 1 6445
+ 5 25394
spec 32 6445 19860
+ 461 10161
+ 5 25397
+ 605 24486
+ 17 25399
= 25400 25
= 25399 1
+ 1 2496
+ 5 1226
= 25404 8
spec 10233 127 10234
refl 25403
law 25407
subst 25405 2496 6445 25406 25408
+ 612 8
+ 5 3128
= 25410 25411
all 25412
spec 34 461 3455
spec 25413 1 25414
spec 10118 127 25415
subst 25402 25403 25394 25409 25416
refl 25398
law 25418
subst 25401 25397 25394 25417 25419
+ 25125 1
+ 17 1588
= 25421 25422
spec 6345 461 6346
spec 25423 10161 25424
subst 25393 25398 25395 25420 25425
subst 25393 25395 25386 25396 25426
+ 25123 128
+ 25125 6484
= 25429 25421
refl 25428
law 25431
subst 25430 128 10161 24563 25432
+ 1 6484
= 25388 25434
refl 25387
law 25436
subst 25435 568 25123 25225 25437
subst 25390 25428 25391 25433 25438
subst 25390 25391 25386 25427 25439
subst 25389 25387 25386 25440 25437
+ 6445 13
+ 142 605
+ 25443 10571
= 25444 1
+ 1 25123
+ 127 25446
+ 5 25125
+ 142 25448
= 25449 1
+ 127 25123
+ 1 25451
+ 142 25125
+ 5 25453
= 25454 8
+ 142 25
= 25456 6342
spec 6394 5 6395
spec 25457 461 25458
refl 25452
law 25460
subst 25455 25451 25385 25459 25461
spec 6525 25123 20003
subst 25450 25452 25386 25462 25463
+ 461 13
+ 127 25465
+ 605 10571
+ 142 25467
= 25468 143
= 25467 1
+ 1 568
+ 5 19423
= 25472 8
refl 25471
law 25474
subst 25473 568 25123 25225 25475
spec 10118 5 25415
subst 25470 25471 25446 25476 25477
refl 25466
law 25479
subst 25469 25465 25446 25478 25480
+ 25443 1
+ 142 1588
= 25482 25483
= 10642 6391
all 25485
spec 23 127 3455
spec 25486 461 25487
spec 25484 13 25488
subst 25445 25466 25447 25481 25489
subst 25445 25447 25386 25464 25490
+ 6445 8
+ 25443 18
= 25493 25482
refl 25492
law 25495
subst 25494 8 13 10593 25496
+ 1 18
= 25380 25498
refl 25377
law 25500
subst 25499 2496 6445 25406 25501
subst 25384 25492 25442 25497 25502
subst 25384 25442 25386 25491 25503
subst 25384 25386 25387 25441 25504
subst 25383 128 17 25114 25505
subst 25381 568 142 25104 25506
mp 25378 25379 25507
intro 25508
mp 25376 3455 25509
intro 25510
gen 25511
mp 131 3455 25512
intro 25513
dne 25514
mp 25371 3455 25515
intro 25516
gen 25517
mp 146 3455 25518
intro 25519
dne 25520
intro 25521
intro 25522
gen 25523
gen 25524
gen 25525
gen 25526
mp 160 25366 25527
intro 25528
= 6523 17
spec 8973 8 3455
+ 461 18
= 25532 1
= 25532 13
= 1 17190
subst 25535 6484 127 3455 17307
refl 127
law 25537
subst 2772 127 6484 25536 25538
+ 1 24486
+ 17190 5
= 1 25541
= 25541 1
+ 17468 5
= 25544 1
+ 5 5505
spec 32 142 19860
+ 17 568
= 25548 25
spec 6533 1 6534
refl 6524
law 25551
subst 25549 143 5505 25550 25552
+ 17468 1
+ 17 1429
= 25554 25555
spec 6345 142 6346
spec 25556 1 25557
subst 25545 6524 25546 25553 25558
subst 25545 25546 25540 25547 25559
= 25541 13
spec 6533 5 6534
refl 6542
law 25563
subst 25561 6484 24486 25562 25564
subst 25543 25056 25540 25560 25565
subst 25542 6542 25540 25566 25564
+ 142 13
+ 461 10571
= 25569 1
+ 5 17190
= 25571 8
refl 25434
law 25573
subst 25572 6484 24486 25562 25574
spec 10119 1 10120
spec 6393 5 25576
subst 25570 25434 25540 25575 25577
= 25532 1429
refl 6523
law 25580
subst 25579 8 13 10593 25581
subst 25533 25568 25540 25578 25582
subst 25533 25540 6542 25567 25583
subst 25534 6484 127 25539 25584
subst 25533 128 17 25114 25585
mp 25530 25531 25586
intro 25587
mp 8975 3455 25588
intro 25589
gen 25590
mp 131 3455 25591
intro 25592
dne 25593
mp 1414 3455 25594
intro 25595
gen 25596
mp 131 3455 25597
intro 25598
dne 25599
intro 25600
intro 25601
gen 25602
gen 25603
gen 25604
mp 141 25529 25605
intro 25606
= 6408 1
spec 121 0 3455
= 6135 1
subst 25610 5 1 3455 6413
mp 25608 25609 25611
intro 25612
intro 25613
gen 25614
gen 25615
mp 126 25607 25616
intro 25617
= 16534 208
spec 115 51 3455
= 1 6
subst 25621 208 328 22069 24865
subst 22055 328 208 25622 22053
mp 25619 25620 25623
intro 25624
gen 25625
mp 118 25618 25626
intro 25627
spec 110 1 3455
mp 3 25629 8662
intro 25630
gen 25631
mp 113 25628 25632
intro 25633
= 16516 1
spec 105 0 3455
mp 25635 25636 22059
intro 25637
gen 25638
mp 108 25634 25639
intro 25640
* 1 0
= 25642 0
spec 100 0 3455
mul0 1
law 25645
mp 25643 25644 25646
intro 25647
gen 25648
mp 103 25641 25649
intro 25650
spec 95 1 3455
mp 56 25652 6498
intro 25653
gen 25654
mp 98 25651 25655
intro 25656
spec 90 51 3455
mp 53 25658 6601
intro 25659
gen 25660
mp 93 25657 25661
intro 25662
* 69 208
* 17 236
= 25664 25665
imp 84 25666
all 25667
* 59 0
* 5 25642
= 25669 25670
ind 84
* 69 0
= 25673 1
= 8452 70
= 1 9235
refl 25642
law 25677
subst 25676 25642 0 25646 25678
refl 9235
law 25680
subst 25675 0 25642 25679 25681
= 1 8452
mul0 5
law 25684
subst 25683 9235 0 25685 25681
subst 8081 9235 25670 25682 25686
mul0 59
law 25688
subst 25674 0 25670 25687 25689
mp 25671 25672 25690
* 445 6
= 25692 1
+ 82 69
* 445 5
+ 25695 445
= 25696 1
+ 83 69
+ 22706 445
= 25699 1
+ 59 5
* 17 25701
+ 69 17
* 127 25703
= 25704 350
= 1 24460
mulS 5 1
law 25707
refl 236
law 25709
subst 25706 236 25701 25708 25710
refl 25702
law 25712
subst 25705 25701 236 25711 25713
= 1 25704
* 127 1857
+ 22706 350
= 25716 25717
spec 20401 59 20402
spec 25718 5 25719
subst 25715 25702 25698 25720 25713
subst 25700 25702 25665 25714 25721
= 25696 21841
refl 25694
law 25724
subst 25723 82 83 3455 25725
subst 25697 25698 25665 25722 25726
mulS 69 1
law 25728
subst 25693 25694 25665 25727 25729
intro 25730
gen 25731
mp 25668 25691 25732
gen 25733
gen 25734
mp 87 25663 25735
intro 25736
* 10603 5
= 25738 1
* 1 18
* 5 10603
= 25741 1
+ 1464 64
+ 6462 4757
= 25744 1
+ 70 64
+ 163 4757
= 25747 8412
spec 66 1 3455
spec 65 5 25749
refl 25746
law 25751
subst 25748 64 59 25750 25752
= 25744 24539
spec 65 17 25749
refl 25743
law 25756
subst 25754 1464 70 25755 25757
subst 25745 25746 77 25753 25758
spec 6592 5 6594
subst 25742 25743 77 25759 25760
* 10603 1
* 1 10603
= 25762 25763
spec 66 18 3455
spec 25764 1 25765
subst 25739 25740 77 25761 25766
gen 25767
gen 25768
gen 25769
mp 81 25737 25770
intro 25771
* 17 24664
+ 69 235
= 25773 25774
imp 72 25775
all 25776
* 5 16516
+ 59 9235
= 25778 25779
ind 72
* 17 6408
= 25782 1
= 69 1
+ 59 0
+ 69 0
= 25786 1857
refl 25785
law 25788
subst 25787 0 9235 25686 25789
= 1 25786
add0 59
law 25792
subst 25791 25785 59 25793 25789
subst 25784 25785 25779 25790 25794
= 25782 70
refl 25778
law 25797
subst 25796 16516 1 22059 25798
subst 25783 59 25779 25795 25799
mp 25780 25781 25800
* 127 24679
= 25802 1
* 17 9
* 127 24677
= 25805 1
+ 68 17
* 127 18
+ 25808 127
= 25809 1
+ 71 17
+ 445 163
+ 25812 127
= 25813 1
+ 70 17
+ 69 25815
+ 163 127
+ 445 25817
= 25818 2051
mulS 17 1
law 25820
subst 24381 235 25815 25821 24383
refl 25816
law 25823
subst 25819 25815 235 25822 25824
+ 25812 1
+ 445 8412
= 25826 25827
+ 8716 1
+ 2082 8
= 25829 25830
all 25831
spec 23 69 3455
spec 25832 70 25833
spec 25828 17 25834
subst 25814 25816 25774 25825 25835
= 25809 10161
refl 25807
law 25838
subst 25837 68 71 3455 25839
subst 25810 25811 25774 25836 25840
mulS 17 8
law 25842
subst 25806 25807 25774 25841 25843
= 25802 350
refl 25773
law 25846
subst 25845 24664 9 24682 25847
subst 25803 25804 25774 25844 25848
intro 25849
gen 25850
mp 25777 25801 25851
gen 25852
gen 25853
mp 75 25772 25854
intro 25855
= 236 23559
imp 65 25857
all 25858
= 25642 48
ind 65
= 9235 1
subst 11910 48 0 11909 11912
subst 25862 0 48 25863 25646
mp 25860 25861 25864
= 24460 1
= 25703 1
+ 64 5
= 1 16855
spec 62 1 3455
spec 61 5 25870
refl 23559
law 25872
subst 25869 23559 25868 25871 25873
= 25703 42
refl 25701
law 25876
subst 25875 59 64 3455 25877
subst 25867 25868 23559 25874 25878
subst 25866 25701 23559 25879 25708
intro 25880
gen 25881
mp 25859 25865 25882
gen 25883
mp 67 25856 25884
intro 25885
* 6 208
+ 236 208
= 25887 25888
imp 61 25889
all 25890
+ 25642 0
= 23677 25892
ind 61
= 23681 1
+ 9235 0
= 1 25896
add0 25642
law 25898
refl 25892
law 25900
subst 25897 25892 25642 25899 25901
subst 8081 25642 25892 25902 25679
subst 25895 0 25892 25903 23685
mp 25893 25894 25904
* 183 6
= 25906 1
+ 293 183
= 25908 1
+ 60 6
+ 69 5
+ 25911 183
= 25912 1
+ 60 5
s 25914
+ 25911 17
s 25916
= 25917 1
+ 25701 1
s 25919
+ 25703 5
s 25921
= 25922 1
+ 25701 208
+ 25703 6
= 25925 24890
refl 25924
law 25927
subst 25926 25701 236 25711 25928
= 1 25925
addS 25701 1
law 25931
subst 25930 25924 25920 25932 25928
subst 25923 25924 25888 25929 25933
= 25917 208
+ 25911 1
+ 1857 5
= 25936 25937
+ 538 1
+ 2051 5
= 25939 25940
all 25941
spec 29 59 3455
spec 25942 1 25943
spec 25938 5 25944
refl 25915
law 25946
subst 25935 25914 25919 25945 25947
subst 25918 25920 25888 25934 25948
addS 60 5
law 25950
subst 25913 25915 25888 25949 25951
= 25908 24894
subst 25953 58 60 3455 23805
subst 25909 25910 25888 25952 25954
mulS 6 1
law 25956
subst 25907 23803 25888 25955 25957
intro 25958
gen 25959
mp 25891 25905 25960
gen 25961
mp 63 25886 25962
intro 25963
* 51 208
= 25965 208
imp 56 25966
all 25967
* 51 0
= 25969 0
ind 56
mul0 51
law 25972
mp 25970 25971 25973
* 51 6
= 25975 1
+ 55 51
+ 259 51
= 25978 1
+ 55 0
s 25980
+ 259 0
s 25982
= 25983 1
s 55
= 260 208
refl 25985
law 25987
subst 25986 55 1 3455 25988
= 25983 208
add0 55
law 25991
refl 25981
law 25993
subst 25990 25980 55 25992 25994
subst 25984 25985 208 25989 25995
addS 55 0
law 25997
subst 25979 25981 208 25996 25998
mulS 51 1
law 26000
subst 25976 25977 208 25999 26001
intro 26002
gen 26003
mp 25968 25974 26004
mp 57 25964 26005
intro 26006
= 6583 1
+ 25642 1
+ 9235 5
= 26010 1
= 26010 13
refl 26009
law 26013
subst 26012 25642 0 25646 26014
subst 26011 2 1 8662 26015
mulS 1 0
law 26017
subst 26008 26009 1 26016 26018
gen 26019
mp 54 26007 26020
intro 26021
* 0 208
= 26023 0
imp 49 26024
all 26025
* 0 0
= 26027 0
ind 49
mul0 0
law 26030
mp 26028 26029 26031
* 0 6
= 26033 1
+ 48 0
+ 8665 0
= 26036 1
add0 48
law 26038
subst 26037 48 0 3455 26039
mulS 0 1
law 26041
subst 26034 26035 0 26040 26042
intro 26043
gen 26044
mp 26026 26032 26045
mp 50 26022 26046
intro 26047
= 128 25
imp 26049 6908
= 143 8
imp 26051 8735
all 26052
spec 40 17 3455
spec 26053 5 26054
spec 26050 1 26055
= 150 1
= 6310 1
spec 14 5 22052
subst 26058 13 8 26059 3455
subst 26057 42 8 26060 10164
mp 36 26056 26061
intro 26062
gen 26063
gen 26064
gen 26065
mp 47 26048 26066
intro 26067
+ 17 208
= 26069 24664
imp 26070 37
imp 38 26071
all 26072
= 6408 16516
imp 26074 119
ind 38
subst 25610 16516 1 22059 3455
subst 2097 6408 1 26077 24906
intro 26078
mp 26075 26076 26079
= 24939 9
inj 25 8
law 26082
= 6306 1
subst 26084 24664 9 24682 3455
= 1 6306
addS 17 1
law 26087
refl 26069
law 26089
subst 26086 26069 24939 26088 26090
subst 24941 26069 9 26085 26091
mp 26081 26083 26092
mp 36 3455 26093
intro 26094
intro 26095
gen 26096
mp 26073 26080 26097
gen 26098
gen 26099
mp 41 26068 26100
intro 26101
+ 127 18
= 26103 1
+ 10603 5
= 26105 1
+ 10571 1
+ 10696 1
= 26108 20253
spec 6345 17 6346
spec 26109 1 26110
= 26105 13
spec 10162 5 10163
refl 19
law 26114
subst 26112 18 10571 26113 26115
subst 26106 26107 31 26111 26116
= 1 26105
+ 10603 1
= 26119 20252
spec 6544 5 6545
spec 26120 1 26121
subst 26118 19 20 26122 26115
subst 26104 19 31 26117 26123
gen 26124
gen 26125
gen 26126
mp 35 26102 26127
intro 26128
+ 17 13
+ 150 17
= 1 26131
spec 6544 1 6545
spec 6344 5 26133
refl 26
law 26135
subst 26132 26 26130 26134 26136
= 26103 128
refl 20
law 26139
subst 26138 8 13 10593 26140
subst 26104 26130 26 26137 26141
subst 26106 20 26 26142 26122
gen 26143
gen 26144
gen 26145
mp 30 26129 26146
intro 26147
+ 18 208
+ 17 24664
= 26149 26150
imp 21 26151
all 26152
+ 8 0
+ 5 16516
= 26154 26155
ind 21
+ 18 0
= 26158 1
= 18 25
= 1 6408
refl 16516
law 26162
subst 26161 16516 1 22059 26163
refl 8
law 26165
subst 26160 1 16516 26164 26166
add0 8
law 26168
subst 26159 8 26155 26167 26169
mp 26156 26157 26170
+ 10603 6
= 26172 1
s 19
s 26105
= 26175 1
s 20
s 26103
= 26178 1
+ 17 9
+ 127 24677
= 26181 128
refl 26180
law 26183
subst 26182 9 24664 24685 26184
= 1 26181
addS 17 8
law 26187
subst 26186 26180 26177 26188 26184
subst 26179 26180 26150 26185 26189
= 26175 208
refl 26174
law 26192
subst 26191 19 20 3455 26193
subst 26176 26177 26150 26190 26194
addS 18 1
law 26196
subst 26173 26174 26150 26195 26197
intro 26198
gen 26199
mp 26153 26171 26200
gen 26201
gen 26202
mp 24 26148 26203
intro 26204
= 24664 22020
imp 14 26206
all 26207
= 16516 2
ind 14
= 1 10632
refl 2
law 26212
subst 26211 2 1 8662 26213
subst 25608 1 2 26214 22059
mp 26209 26210 26215
s 13
= 1 22023
spec 11 1 3455
spec 10 5 26219
subst 26218 22020 26217 26220 22071
= 24677 208
refl 9
law 26223
subst 26222 8 13 3455 26224
subst 24678 26217 22020 26221 26225
subst 24902 9 22020 26226 24682
intro 26227
gen 26228
mp 26208 26216 26229
gen 26230
mp 16 26205 26231
intro 26232
+ 6 208
s 24664
= 26234 26235
imp 10 26236
all 26237
+ 208 0
= 26239 22056
ind 10
+ 6 0
= 26242 1
subst 24846 1 16516 26164 24865
add0 208
law 26245
subst 26243 208 22056 26244 26246
mp 26240 26241 26247
+ 183 6
= 26249 1
s 7
s 22026
= 26252 1
s 9
s 24677
= 26255 208
refl 26254
law 26257
subst 26256 9 24664 24685 26258
= 26252 208
refl 26251
law 26261
subst 26260 7 9 3455 26262
subst 26253 26254 26235 26259 26263
addS 6 1
law 26265
subst 26250 26251 26235 26264 26266
intro 26267
gen 26268
mp 26238 26248 26269
gen 26270
mp 12 26233 26271
intro 26272
+ 0 208
= 26274 208
imp 3 26275
all 26276
+ 0 0
= 26278 0
ind 3
add0 0
law 26281
mp 26279 26280 26282
+ 0 6
= 26284 1
s 2
s 10632
= 26287 208
refl 26286
law 26289
subst 26288 2 1 3455 26290
addS 0 1
law 26292
subst 26285 26286 208 26291 26293
intro 26294
gen 26295
mp 26277 26283 26296
mp 4 26273 26297"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 5
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 1
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 4
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 7
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 6
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 11
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 13
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 7
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 9
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 8
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 8
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 1
theorem result17 : part17.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part17.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 5 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 1 result6
    (link Peanis.Theory.pa target part6.rest 4 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 7 result9
    (link Peanis.Theory.pa target part9.rest 6 result10
    (link Peanis.Theory.pa target part10.rest 11 result11
    (link Peanis.Theory.pa target part11.rest 13 result12
    (link Peanis.Theory.pa target part12.rest 7 result13
    (link Peanis.Theory.pa target part13.rest 9 result14
    (link Peanis.Theory.pa target part14.rest 8 result15
    (link Peanis.Theory.pa target part15.rest 8 result16
    (link Peanis.Theory.pa target part16.rest 1 result17 bodyOk))))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * n1)) + n2) = n0) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * n1)) + n4) = n1) → False)) → False) → (n2 = 0)) → ((((∀ n4 : Nat, (((n1 + n4) = ((Nat.succ (Nat.succ 0)) * n1)) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((n1 + n4) = ((Nat.succ (Nat.succ 0)) * n1)) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = ((Nat.succ (Nat.succ 0)) * n1)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n1)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n1)) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n2) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n0)))) → False)) → False) → ((∀ n4 : Nat, ((((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n2 = 0) → (n3 = 0)) → (((((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n5 * n4) = n2) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((n2 = 0) → False) → (((∀ n5 : Nat, (((n0 * n5) = n4) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n0)))) → False)) → False) → False) → (n3 = 0)) → False)) → False) → (n3 = 0)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * n1)) + n2) = n0)) → (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * n1)) + n4) = n1)) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((n1 + n4) = ((Nat.succ (Nat.succ 0)) * n1))) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n1 + n4) = ((Nat.succ (Nat.succ 0)) * n1)) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = ((Nat.succ (Nat.succ 0)) * n1))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n1)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n1)) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n2) = n5))))))))))) → (((((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n0))))) → (∃ n4 : Nat, (((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n2 = 0) → (n3 = 0)) ∧ ((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)))))))) ∧ ((n5 * n4) = n2))) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → (((n2 = 0) → False) → ((∃ n5 : Nat, ((n0 * n5) = n4)) → False)))))))) ∧ ((((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n0))))) → False) → (n3 = 0))) → (n3 = 0)))))))) :=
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
