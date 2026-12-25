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
s 0
v n0
+ 1 2
v n2
= 3 4
bot
imp 5 6
all 7
imp 8 6
z
s 10
s 11
+ 12 2
* 11 0
s 14
= 13 15
imp 16 6
all 17
imp 18 6
* 2 15
+ 20 11
= 4 21
imp 22 6
all 23
imp 24 6
imp 25 6
imp 19 26
imp 27 6
s 4
+ 29 2
v n7
= 30 31
imp 32 6
all 33
imp 34 6
v n3
* 29 36
s 37
= 3 38
imp 39 6
all 40
imp 41 6
v n4
* 2 38
+ 44 0
= 43 45
imp 46 6
all 47
imp 48 6
imp 49 6
imp 42 50
imp 51 6
* 29 0
s 53
+ 54 2
s 29
* 56 36
s 57
= 55 58
imp 59 6
all 60
imp 61 6
* 2 58
+ 63 53
= 43 64
imp 65 6
all 66
imp 67 6
imp 68 6
imp 62 69
imp 70 6
imp 52 71
imp 35 72
all 73
all 74
s 43
+ 76 2
v n5
s 78
* 79 0
s 80
= 77 81
imp 82 6
all 83
imp 84 6
* 2 81
+ 86 43
= 4 87
imp 88 6
all 89
imp 90 6
imp 91 6
imp 85 92
imp 93 6
imp 94 6
imp 75 95
imp 96 6
imp 97 6
imp 28 98
imp 99 6
imp 100 6
all 101
imp 102 6
imp 103 6
all 104
imp 105 6
= 13 43
imp 107 6
all 108
imp 109 6
* 0 2
= 111 78
imp 112 6
all 113
imp 114 6
= 2 11
imp 116 6
= 2 43
imp 117 118
imp 115 119
all 120
imp 121 6
imp 110 122
imp 123 6
+ 78 2
= 125 11
imp 126 6
all 127
imp 128 6
= 0 10
imp 129 130
= 4 10
imp 132 130
v n10
* 0 134
s 135
+ 136 2
= 137 58
imp 138 6
all 139
imp 140 6
+ 63 135
= 43 142
imp 143 6
all 144
imp 145 6
imp 146 6
imp 141 147
imp 148 6
imp 52 149
imp 35 150
all 151
all 152
s 36
+ 154 2
= 155 81
imp 156 6
all 157
imp 158 6
+ 86 36
= 4 160
imp 161 6
all 162
imp 163 6
imp 164 6
imp 159 165
imp 166 6
imp 167 6
imp 153 168
imp 169 6
imp 170 6
imp 28 171
imp 172 6
imp 173 6
all 174
imp 175 6
imp 176 6
all 177
imp 178 6
* 2 0
= 180 36
imp 181 6
imp 179 182
imp 183 6
imp 184 6
all 185
imp 186 6
= 13 78
imp 188 6
all 189
imp 190 6
imp 132 6
* 78 2
= 193 0
imp 194 6
all 195
imp 196 6
imp 197 6
imp 192 198
imp 191 199
imp 200 6
imp 187 201
imp 202 6
imp 203 6
imp 133 204
imp 205 6
imp 206 6
imp 131 207
imp 208 6
imp 209 6
all 210
imp 211 6
imp 124 212
imp 124 6
= 2 10
imp 214 215
imp 216 6
imp 213 217
imp 218 6
imp 219 215
imp 106 220
all 221
all 222
imp 9 223
all 224
all 225"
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
s 51
+ 246 1
* 51 5
s 248
= 247 249
imp 250 89
all 251
imp 252 89
* 1 249
+ 254 51
= 17 255
imp 256 89
all 257
imp 258 89
imp 259 89
imp 253 260
imp 261 89
= 184 0
imp 263 89
all 264
imp 265 89
* 183 127
s 267
= 7 268
imp 269 89
all 270
imp 271 89
* 1 268
+ 273 5
= 142 274
imp 275 89
all 276
imp 277 89
imp 278 89
imp 272 279
imp 280 89
v n5
* 5 282
s 283
+ 284 1
s 183
* 286 127
s 287
= 285 288
imp 289 89
all 290
imp 291 89
* 1 288
+ 293 283
= 142 294
imp 295 89
all 296
imp 297 89
imp 298 89
imp 292 299
imp 300 89
imp 281 301
imp 266 302
all 303
all 304
imp 262 89
imp 305 306
imp 307 89
imp 308 89
imp 262 309
imp 310 89
imp 311 89
all 312
imp 313 89
imp 314 89
all 315
imp 316 89
all 317
+ 51 1
= 319 6
imp 320 89
all 321
imp 322 89
all 323
= 319 17
imp 325 89
all 326
imp 327 89
= 319 5
imp 329 89
all 330
imp 331 89
= 319 69
imp 333 89
all 334
imp 335 89
imp 332 336
imp 328 337
all 338
all 339
* 127 1
= 341 17
imp 342 89
all 343
imp 344 89
= 341 69
imp 346 89
all 347
imp 348 89
imp 345 349
all 350
all 351
all 352
imp 188 123
all 354
all 355
= 25 69
imp 357 89
all 358
imp 359 89
imp 332 360
all 361
all 362
= 8 127
imp 364 89
all 365
imp 366 89
= 59 17
imp 368 89
all 369
imp 370 89
imp 367 371
imp 332 372
all 373
imp 136 89
imp 374 375
imp 376 89
imp 377 89
imp 332 378
imp 379 89
imp 380 89
all 381
imp 382 89
all 383
all 384
s 127
= 7 386
imp 387 89
all 388
imp 389 89
* 386 1
+ 391 5
= 392 17
imp 393 89
all 394
imp 395 89
imp 396 89
imp 390 397
imp 398 89
imp 399 89
all 400
imp 401 89
all 402
all 403
* 268 1
+ 405 5
= 406 142
imp 407 89
all 408
imp 409 89
imp 410 89
imp 272 411
imp 412 89
imp 413 281
all 414
all 415
all 416
all 417
imp 281 89
all 419
imp 420 89
all 421
all 422
all 423
imp 332 212
all 425
* 5 5
* 5 427
s 428
= 58 429
imp 430 89
all 431
imp 432 89
imp 332 433
all 434
* 127 17
* 436 59
* 163 70
= 437 438
all 439
all 440
all 441
all 442
= 319 142
imp 444 89
all 445
imp 446 89
= 8 142
imp 448 89
all 449
imp 450 89
= 59 282
imp 452 89
all 453
imp 454 89
imp 451 455
imp 332 456
all 457
= 25 127
imp 459 89
all 460
imp 461 89
= 7 17
imp 463 89
all 464
imp 465 89
* 183 282
s 467
* 468 5
* 386 282
s 470
* 471 1
s 472
= 469 473
imp 474 89
all 475
imp 476 89
imp 477 89
all 478
imp 479 89
imp 466 480
imp 462 481
imp 458 482
imp 447 483
all 484
all 485
all 486
all 487
s 70
* 5 489
+ 490 1
* 17 491
s 492
s 69
* 494 489
= 493 495
all 496
all 497
all 498
= 59 127
imp 500 89
all 501
imp 502 89
imp 219 503
imp 332 504
all 505
= 7 127
imp 507 89
all 508
imp 509 89
* 6 142
s 511
* 512 1
* 386 142
s 514
* 515 17
s 516
= 513 517
imp 518 89
all 519
imp 520 89
imp 510 521
all 522
imp 523 89
all 524
imp 525 89
imp 506 526
imp 328 527
all 528
all 529
s 391
+ 436 5
* 531 532
+ 17 533
* 1 532
+ 535 17
* 536 386
+ 537 5
= 534 538
all 539
all 540
all 541
all 542
= 184 515
imp 544 89
all 545
imp 546 89
* 1 515
+ 548 17
= 282 549
imp 550 89
all 551
imp 552 89
imp 553 89
imp 547 554
imp 555 89
* 515 1
= 557 5
imp 558 89
all 559
imp 560 89
+ 282 5
= 562 549
imp 563 89
all 564
imp 565 89
imp 566 89
imp 547 567
imp 568 89
imp 561 569
imp 556 570
all 571
all 572
all 573
all 574
all 575
= 319 127
imp 577 89
all 578
imp 579 89
= 59 142
imp 581 89
all 582
imp 583 89
imp 367 584
imp 332 585
all 586
= 5 549
imp 588 89
all 589
imp 590 89
imp 591 89
imp 547 592
imp 593 89
= 184 282
imp 595 89
all 596
imp 597 89
v n6
* 183 599
s 600
= 7 601
imp 602 89
all 603
imp 604 89
v n7
* 1 601
+ 607 5
= 606 608
imp 609 89
all 610
imp 611 89
imp 612 89
imp 605 613
imp 614 89
= 127 608
imp 616 89
all 617
imp 618 89
imp 619 89
imp 605 620
imp 621 89
imp 615 622
imp 598 623
all 624
all 625
imp 626 89
imp 594 627
imp 628 89
imp 629 89
all 630
imp 631 89
imp 367 632
imp 587 633
imp 580 634
all 635
all 636
all 637
all 638
imp 281 451
all 640
all 641
all 642
all 643
imp 215 466
all 645
all 646
s 142
+ 648 1
s 282
= 649 650
imp 651 89
all 652
imp 653 89
* 648 5
+ 655 127
= 656 282
* 648 1
+ 658 17
= 659 282
imp 660 219
imp 657 661
imp 654 662
all 663
all 664
all 665
all 666
all 667
all 668
= 184 386
imp 670 89
all 671
imp 672 89
+ 391 17
= 674 142
imp 675 89
all 676
imp 677 89
imp 678 89
imp 673 679
imp 680 89
= 392 142
imp 682 89
all 683
imp 684 89
imp 685 89
imp 390 686
imp 687 89
imp 688 119
imp 681 689
all 690
all 691
all 692
all 693
imp 281 413
all 695
all 696
all 697
all 698
= 7 515
imp 700 89
all 701
imp 702 89
+ 548 5
= 282 704
imp 705 89
all 706
imp 707 89
imp 708 89
imp 703 709
imp 710 89
imp 711 119
imp 556 712
all 713
all 714
all 715
all 716
all 717
= 143 5
imp 719 89
all 720
imp 721 89
* 183 142
s 723
= 7 724
imp 725 89
all 726
imp 727 89
* 1 724
+ 729 5
= 127 730
imp 731 89
all 732
imp 733 89
imp 734 89
imp 728 735
imp 736 89
imp 615 737
imp 598 738
all 739
all 740
imp 741 89
all 742
imp 743 89
imp 722 744
imp 374 745
imp 332 746
all 747
all 748
all 749
all 750
+ 386 1
s 655
= 752 753
imp 754 89
all 755
imp 756 89
* 1 753
+ 758 127
= 17 759
imp 760 89
all 761
imp 762 89
imp 763 89
imp 757 764
imp 765 89
= 184 599
imp 767 89
all 768
imp 769 89
* 183 606
s 771
= 7 772
imp 773 89
all 774
imp 775 89
v n8
* 1 772
+ 778 5
= 777 779
imp 780 89
all 781
imp 782 89
imp 783 89
imp 776 784
imp 785 89
imp 786 281
imp 770 787
all 788
all 789
imp 790 89
imp 766 791
imp 792 89
imp 793 89
all 794
imp 795 89
imp 796 89
all 797
imp 798 89
all 799
all 800
all 801
all 802
* 183 777
s 804
= 7 805
imp 806 89
all 807
imp 808 89
v n9
* 1 805
+ 811 5
= 810 812
imp 813 89
all 814
imp 815 89
imp 816 89
imp 809 817
imp 818 89
imp 819 615
imp 598 820
all 821
all 822
= 184 127
imp 824 89
all 825
imp 826 89
= 282 730
imp 828 89
all 829
imp 830 89
imp 831 89
imp 728 832
imp 833 89
imp 834 615
imp 827 835
imp 823 836
all 837
all 838
all 839
all 840
all 841
all 842
all 843
* 5 606
s 845
+ 846 1
= 847 288
imp 848 89
all 849
imp 850 89
+ 293 845
= 142 852
imp 853 89
all 854
imp 855 89
imp 856 89
imp 851 857
imp 858 89
imp 281 859
imp 770 860
all 861
all 862
imp 766 89
imp 863 864
imp 865 89
imp 866 89
imp 262 867
imp 868 89
imp 869 89
all 870
imp 871 89
imp 872 89
all 873
imp 874 89
s 599
= 184 876
imp 877 89
all 878
imp 879 89
imp 880 860
all 881
all 882
* 127 282
s 884
+ 885 1
s 648
* 887 5
s 888
= 886 889
imp 890 89
all 891
imp 892 89
* 1 889
+ 894 884
= 17 895
imp 896 89
all 897
imp 898 89
imp 899 89
imp 893 900
imp 901 89
imp 902 89
imp 883 903
imp 904 89
imp 905 89
imp 262 906
imp 907 89
imp 908 89
all 909
imp 910 89
imp 911 89
all 912
imp 913 89
imp 875 914
all 915
all 916
all 917
imp 875 89
all 919
imp 920 89
all 921
all 922
= 70 5
imp 924 89
all 925
imp 926 89
= 341 5
imp 928 89
all 929
imp 930 89
imp 927 931
imp 345 932
all 933
all 934
all 935
* 5 599
s 937
+ 938 1
= 939 288
imp 940 89
all 941
imp 942 89
+ 293 937
= 142 944
imp 945 89
all 946
imp 947 89
imp 948 89
imp 943 949
imp 950 89
imp 281 951
imp 266 952
all 953
all 954
= 752 249
imp 956 89
all 957
imp 958 89
+ 254 127
= 17 960
imp 961 89
all 962
imp 963 89
imp 964 89
imp 959 965
imp 966 89
imp 967 89
imp 955 968
imp 969 89
imp 970 89
imp 262 971
imp 972 89
imp 973 89
all 974
imp 975 89
imp 976 89
all 977
imp 978 89
= 1 51
imp 979 980
all 981
all 982
= 752 889
imp 984 89
all 985
imp 986 89
+ 894 127
= 17 988
imp 989 89
all 990
imp 991 89
imp 992 89
imp 987 993
imp 994 89
imp 995 89
imp 883 996
imp 997 89
imp 998 89
imp 262 999
imp 1000 89
imp 1001 89
all 1002
imp 1003 89
imp 1004 89
all 1005
imp 1006 89
= 184 606
imp 1008 89
all 1009
imp 1010 89
* 5 777
s 1012
+ 1013 1
= 1014 288
imp 1015 89
all 1016
imp 1017 89
+ 293 1012
= 142 1019
imp 1020 89
all 1021
imp 1022 89
imp 1023 89
imp 1018 1024
imp 1025 89
imp 281 1026
imp 1011 1027
all 1028
all 1029
* 650 5
s 1031
= 752 1032
imp 1033 89
all 1034
imp 1035 89
* 1 1032
+ 1037 127
= 17 1038
imp 1039 89
all 1040
imp 1041 89
imp 1042 89
imp 1036 1043
imp 1044 89
imp 1045 89
imp 1030 1046
imp 1047 89
imp 1048 89
imp 262 1049
imp 1050 89
imp 1051 89
all 1052
imp 1053 89
imp 1054 89
all 1055
imp 1056 89
* 1 127
= 5 1058
imp 1059 89
imp 1057 1060
imp 1061 89
imp 1062 89
all 1063
imp 1064 89
imp 1007 1065
all 1066
all 1067
all 1068
= 649 1032
imp 1070 89
all 1071
imp 1072 89
+ 1037 142
= 17 1074
imp 1075 89
all 1076
imp 1077 89
imp 1078 89
imp 1073 1079
imp 1080 89
imp 1081 89
imp 1030 1082
imp 1083 89
imp 1084 89
imp 262 1085
imp 1086 89
imp 1087 89
all 1088
imp 1089 89
imp 1090 89
all 1091
imp 1092 89
imp 1057 119
imp 1093 1094
all 1095
all 1096
all 1097
all 1098
* 5 810
s 1100
+ 1101 1
= 1102 288
imp 1103 89
all 1104
imp 1105 89
+ 293 1100
= 142 1107
imp 1108 89
all 1109
imp 1110 89
imp 1111 89
imp 1106 1112
imp 1113 89
imp 281 1114
imp 770 1115
all 1116
all 1117
imp 1118 864
imp 1119 89
imp 1120 89
imp 262 1121
imp 1122 89
imp 1123 89
all 1124
imp 1125 89
imp 1126 89
all 1127
imp 1128 89
+ 777 599
= 184 1130
imp 1131 89
all 1132
imp 1133 89
imp 1134 1115
all 1135
all 1136
* 282 127
s 1138
+ 1139 1
+ 599 142
s 1141
* 1142 5
s 1143
= 1140 1144
imp 1145 89
all 1146
imp 1147 89
* 1 1144
+ 1149 1138
= 17 1150
imp 1151 89
all 1152
imp 1153 89
imp 1154 89
imp 1148 1155
imp 1156 89
imp 1157 89
imp 1137 1158
imp 1159 89
imp 1160 89
imp 262 1161
imp 1162 89
imp 1163 89
all 1164
imp 1165 89
imp 1166 89
all 1167
imp 1168 89
imp 1129 1169
all 1170
all 1171
imp 875 1172
all 1173
all 1174
all 1175
= 184 777
imp 1177 89
all 1178
imp 1179 89
imp 1180 1115
all 1181
all 1182
* 876 5
s 1184
= 649 1185
imp 1186 89
all 1187
imp 1188 89
* 1 1185
+ 1190 142
= 17 1191
imp 1192 89
all 1193
imp 1194 89
imp 1195 89
imp 1189 1196
imp 1197 89
imp 1198 89
imp 1183 1199
imp 1200 89
imp 1201 89
imp 262 1202
imp 1203 89
imp 1204 89
all 1205
imp 1206 89
imp 1207 89
all 1208
imp 1209 89
imp 1011 1115
all 1211
all 1212
imp 1213 1046
imp 1214 89
imp 1215 89
imp 262 1216
imp 1217 89
imp 1218 89
all 1219
imp 1220 89
imp 1221 89
all 1222
imp 1223 89
imp 1224 927
imp 1210 1225
imp 147 1226
all 1227
all 1228
all 1229
all 1230
all 1231
= 17 0
imp 1233 89
* 436 1
= 1235 163
imp 1236 89
all 1237
imp 1238 89
imp 1239 927
imp 1234 1240
all 1241
all 1242
all 1243
= 247 282
imp 1245 89
all 1246
imp 1247 89
v n10
* 5 1249
s 1250
+ 1251 1
= 1252 288
imp 1253 89
all 1254
imp 1255 89
+ 293 1250
= 142 1257
imp 1258 89
all 1259
imp 1260 89
imp 1261 89
imp 1256 1262
imp 1263 89
imp 281 1264
imp 1011 1265
all 1266
all 1267
imp 1268 1046
imp 1269 89
imp 1270 89
imp 262 1271
imp 1272 89
imp 1273 89
all 1274
imp 1275 89
imp 1276 89
all 1277
imp 1278 89
= 64 127
imp 1279 1280
all 1281
* 282 1
= 1283 5
imp 1284 89
all 1285
imp 1286 89
imp 1287 89
= 184 810
imp 1289 89
all 1290
imp 1291 89
imp 1292 1265
all 1293
all 1294
s 606
* 1296 5
s 1297
= 752 1298
imp 1299 89
all 1300
imp 1301 89
* 1 1298
+ 1303 127
= 17 1304
imp 1305 89
all 1306
imp 1307 89
imp 1308 89
imp 1302 1309
imp 1310 89
imp 1311 89
imp 1295 1312
imp 1313 89
imp 1314 89
imp 262 1315
imp 1316 89
imp 1317 89
all 1318
imp 1319 89
imp 1320 89
all 1321
imp 1322 89
imp 1323 584
all 1324
= 143 17
imp 1326 89
all 1327
imp 1328 89
imp 1325 1329
imp 1329 1325
imp 1331 89
imp 1330 1332
imp 1333 89
imp 1288 1334
imp 1282 1335
imp 1234 1336
imp 1248 1337
all 1338
all 1339
all 1340
all 1341
all 1342
+ 282 1
= 1344 51
imp 1345 89
all 1346
imp 1347 89
imp 1348 1233
= 127 0
imp 1350 1233
imp 1180 1265
all 1352
all 1353
= 752 1185
imp 1355 89
all 1356
imp 1357 89
+ 1190 127
= 17 1359
imp 1360 89
all 1361
imp 1362 89
imp 1363 89
imp 1358 1364
imp 1365 89
imp 1366 89
imp 1354 1367
imp 1368 89
imp 1369 89
imp 262 1370
imp 1371 89
imp 1372 89
all 1373
imp 1374 89
imp 1375 89
all 1376
imp 1377 89
* 1 17
= 1379 142
imp 1380 89
imp 1378 1381
imp 1382 89
imp 1383 89
all 1384
imp 1385 89
imp 1350 89
= 1283 17
imp 1388 89
all 1389
imp 1390 89
imp 1391 89
imp 1387 1392
imp 1248 1393
imp 1394 89
imp 1386 1395
imp 1396 89
imp 1397 89
imp 1351 1398
imp 1399 89
imp 1400 89
imp 1349 1401
imp 1402 89
imp 1224 1280
imp 1403 1404
all 1405
all 1406
all 1407
all 1408
all 1409
= 143 51
imp 1411 89
all 1412
imp 1413 89
= 5 0
imp 1414 1415
imp 1233 1415
imp 1280 89
imp 1224 1418
imp 1419 89
imp 1420 89
all 1421
imp 1422 89
= 247 142
imp 1424 89
all 1425
imp 1426 89
* 142 1
= 1428 5
imp 1429 89
all 1430
imp 1431 89
imp 1432 89
imp 1234 1433
imp 1427 1434
imp 1435 89
imp 1423 1436
imp 1437 89
imp 1438 89
imp 1417 1439
imp 1440 89
imp 1441 89
imp 1416 1442
imp 1443 89
all 1404
imp 1444 1445
all 1446
all 1447
all 1448
all 1449
imp 1444 1435
all 1451
all 1452
all 1453
all 1454
imp 1224 584
all 1456
imp 1444 1457
all 1458
all 1459
all 1460
all 1461
= 128 51
imp 1463 89
all 1464
imp 1465 89
imp 1466 1415
= 0 0
imp 1468 1415
= 64 0
imp 1470 89
imp 1057 1471
imp 1472 89
imp 1473 89
all 1474
imp 1475 89
= 247 127
imp 1477 89
all 1478
imp 1479 89
imp 1468 89
imp 931 89
imp 1481 1482
imp 1480 1483
imp 1484 89
imp 1476 1485
imp 1486 89
imp 1487 89
imp 1469 1488
imp 1489 89
imp 1490 89
imp 1467 1491
imp 1492 89
imp 1493 1415
all 1494
all 1495
all 1496
imp 1444 1416
all 1498
all 1499
all 1500
all 1501
+ 599 1
= 1503 51
imp 1504 89
all 1505
imp 1506 89
imp 1507 1350
= 142 0
imp 1509 1350
v n11
* 5 1511
s 1512
+ 1513 1
= 1514 288
imp 1515 89
all 1516
imp 1517 89
+ 293 1512
= 142 1519
imp 1520 89
all 1521
imp 1522 89
imp 1523 89
imp 1518 1524
imp 1525 89
imp 281 1526
imp 1292 1527
all 1528
all 1529
imp 1530 1312
imp 1531 89
imp 1532 89
imp 262 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
imp 1538 89
all 1539
imp 1540 89
= 1058 282
imp 1542 89
imp 1541 1543
imp 1544 89
imp 1545 89
all 1546
imp 1547 89
= 247 599
imp 1549 89
all 1550
imp 1551 89
imp 1509 89
* 599 1
= 1554 127
imp 1555 89
all 1556
imp 1557 89
imp 1558 89
imp 1553 1559
imp 1552 1560
imp 1561 89
imp 1548 1562
imp 1563 89
imp 1564 89
imp 1510 1565
imp 1566 89
imp 1567 89
imp 1508 1568
imp 1569 89
imp 1507 1415
imp 1509 1415
imp 1011 1527
all 1573
all 1574
imp 1575 1046
imp 1576 89
imp 1577 89
imp 262 1578
imp 1579 89
imp 1580 89
all 1581
imp 1582 89
imp 1583 89
all 1584
imp 1585 89
= 64 282
imp 1587 89
imp 1586 1588
imp 1589 89
imp 1590 89
all 1591
imp 1592 89
= 1554 5
imp 1594 89
all 1595
imp 1596 89
imp 1597 89
imp 1553 1598
imp 1552 1599
imp 1600 89
imp 1593 1601
imp 1602 89
imp 1603 89
imp 1572 1604
imp 1605 89
imp 1606 89
imp 1571 1607
imp 1608 89
= 127 5
imp 1609 1610
imp 1570 1611
all 1612
all 1613
all 1614
all 1615
all 1616
all 1617
imp 927 89
imp 1444 89
all 1620
imp 1621 89
imp 1622 206
all 1623
imp 1619 1624
all 1625
all 1626
imp 371 89
= 247 17
imp 1629 89
all 1630
imp 1631 89
imp 980 89
= 1 17
imp 1633 1634
imp 503 1635
all 1636
imp 1637 89
imp 1632 1638
imp 1639 89
imp 1350 1415
= 64 142
imp 1642 89
imp 1057 1643
imp 1644 89
imp 1645 89
all 1646
imp 1647 89
imp 1387 1482
imp 1480 1649
imp 1650 89
imp 1648 1651
imp 1652 89
imp 1653 89
imp 1641 1654
imp 1655 89
imp 1656 89
imp 1467 1657
imp 1658 89
imp 1659 89
all 1660
imp 1661 89
imp 1640 1662
imp 1640 89
imp 1664 206
imp 1665 89
imp 1663 1666
imp 1667 89
imp 1668 206
all 1669
imp 1628 1670
all 1671
all 1672
* 183 5
s 1674
+ 1675 1
= 1676 288
imp 1677 89
all 1678
imp 1679 89
+ 293 1674
= 142 1681
imp 1682 89
all 1683
imp 1684 89
imp 1685 89
imp 1680 1686
imp 1687 89
imp 281 1688
imp 266 1689
all 1690
all 1691
imp 1692 306
imp 1693 89
imp 1694 89
imp 262 1695
imp 1696 89
imp 1697 89
all 1698
imp 1699 89
imp 1700 89
all 1701
imp 1702 89
imp 770 1689
all 1704
all 1705
imp 1706 864
imp 1707 89
imp 1708 89
imp 262 1709
imp 1710 89
imp 1711 89
all 1712
imp 1713 89
imp 1714 89
all 1715
imp 1716 89
imp 880 1689
all 1718
all 1719
* 648 127
s 1721
+ 1722 1
= 1723 889
imp 1724 89
all 1725
imp 1726 89
+ 894 1721
= 17 1728
imp 1729 89
all 1730
imp 1731 89
imp 1732 89
imp 1727 1733
imp 1734 89
imp 1735 89
imp 1720 1736
imp 1737 89
imp 1738 89
imp 262 1739
imp 1740 89
imp 1741 89
all 1742
imp 1743 89
imp 1744 89
all 1745
imp 1746 89
imp 1717 1747
all 1748
all 1749
imp 1717 89
all 1751
imp 1752 89
all 1753
imp 207 123
imp 927 1755
all 1756
all 1757
= 48 5
imp 1759 89
all 1760
imp 1761 89
imp 1762 206
all 1763
imp 371 119
imp 927 1765
all 1766
all 1767
= 59 51
imp 1769 89
all 1770
imp 1771 89
imp 1772 980
all 1773
= 247 5
imp 1775 89
all 1776
imp 1777 89
= 1 5
imp 1633 1779
imp 371 1780
all 1781
imp 1782 89
imp 1778 1783
imp 1784 89
imp 1772 89
imp 1785 1786
all 1787
imp 1692 968
imp 1789 89
imp 1790 89
imp 262 1791
imp 1792 89
imp 1793 89
all 1794
imp 1795 89
imp 1796 89
all 1797
imp 1798 89
imp 1799 980
all 1800
imp 1720 996
imp 1802 89
imp 1803 89
imp 262 1804
imp 1805 89
imp 1806 89
all 1807
imp 1808 89
imp 1809 89
all 1810
imp 1811 89
imp 1011 1689
all 1813
all 1814
imp 1815 1046
imp 1816 89
imp 1817 89
imp 262 1818
imp 1819 89
imp 1820 89
all 1821
imp 1822 89
imp 1823 89
all 1824
imp 1825 89
* 183 1
= 5 1827
imp 1828 89
imp 1826 1829
imp 1830 89
imp 1831 89
all 1832
imp 1833 89
imp 1812 1834
all 1835
all 1836
imp 231 89
all 1838
imp 1839 89
imp 1840 206
all 1841
imp 371 371
imp 102 1843
all 1844
imp 1845 89
imp 92 1846
imp 1847 89
imp 1848 89
imp 102 1849
imp 1850 89
all 1851
+ 69 1
= 1853 127
imp 1854 89
imp 510 1855
imp 1856 89
imp 1857 89
all 1858
imp 1859 89
imp 1860 89
all 1861
imp 1862 89
imp 332 1863
all 1864
all 1865
= 1 127
imp 1233 1867
+ 341 5
= 1869 142
imp 1870 89
all 1871
imp 1872 89
imp 1873 89
imp 510 1874
imp 1875 89
imp 580 1876
imp 1877 89
imp 1868 1878
imp 1879 89
imp 1857 1880
all 1881
all 1882
all 1883
all 1884
imp 1415 1634
+ 70 5
= 1887 127
imp 1888 89
all 1889
imp 1890 89
imp 1891 89
imp 466 1892
imp 1893 89
imp 328 1894
imp 1895 89
imp 1886 1896
imp 1897 89
imp 1898 89
all 1899
imp 1900 89
all 1901
all 1902
imp 503 371
imp 584 1904
all 1905
imp 1906 89
imp 371 1907
imp 1908 89
imp 1909 89
imp 503 1910
imp 1911 89
imp 584 371
imp 503 1913
all 1914
imp 1915 89
imp 503 1916
imp 1917 89
imp 1918 89
imp 371 1919
imp 1920 89
imp 1912 1921
all 1922
all 1923
all 1924
= 341 18
imp 1926 89
all 1927
imp 1928 89
imp 1929 931
imp 345 1930
all 1931
all 1932
all 1933
imp 1929 345
imp 931 1935
all 1936
all 1937
all 1938
+ 17 163
+ 0 341
= 1940 1941
imp 1942 89
all 1943
imp 1944 89
imp 1945 89
all 1946
imp 1947 89
imp 1948 927
all 1949
all 1950
* 282 5
+ 142 1952
+ 127 1283
= 1953 1954
imp 1955 89
all 1956
imp 1957 89
imp 1958 89
all 1959
imp 1960 89
+ 127 1952
+ 17 1283
= 1962 1963
imp 1964 89
all 1965
imp 1966 89
imp 1967 89
all 1968
imp 1969 89
= 1953 1963
imp 1971 89
all 1972
imp 1973 89
imp 1974 89
all 1975
imp 1976 89
imp 1970 1977
imp 1961 1978
all 1979
all 1980
all 1981
all 1982
* 142 5
+ 127 1984
+ 17 1428
= 1985 1986
imp 1987 89
all 1988
imp 1989 89
imp 1990 89
all 1991
imp 1992 89
+ 17 1984
+ 127 1428
= 1994 1995
imp 1996 89
all 1997
imp 1998 89
imp 1999 89
all 2000
imp 2001 89
imp 1993 2002
all 2003
all 2004
all 2005
= 1428 127
imp 2007 89
all 2008
imp 2009 89
imp 1993 1970
imp 2010 2011
all 2012
all 2013
all 2014
all 2015
imp 927 1948
all 2017
all 2018
imp 455 371
imp 584 2020
all 2021
imp 2022 89
imp 584 2023
imp 2024 89
imp 2025 89
imp 503 2026
imp 2027 89
imp 503 2020
all 2029
imp 2030 89
imp 584 2031
imp 2032 89
imp 2033 89
imp 371 2034
imp 2035 89
imp 2028 2036
imp 1961 2037
all 2038
all 2039
all 2040
all 2041
= 7 142
imp 2043 89
all 2044
imp 2045 89
+ 436 1
= 2047 142
imp 2048 89
imp 2046 2049
imp 2050 89
imp 2051 89
all 2052
imp 2053 89
imp 580 2054
imp 2055 89
imp 1417 2056
imp 2057 89
imp 1857 2058
all 2059
all 2060
all 2061
all 2062
imp 1415 206
imp 328 1860
imp 2065 89
imp 2064 2066
imp 2067 89
imp 2068 89
all 2069
imp 2070 89
all 2071
all 2072
= 752 282
imp 2074 89
all 2075
imp 2076 89
* 142 127
+ 2078 17
= 2079 282
imp 2080 89
imp 2077 2081
imp 2082 89
= 7 282
imp 2084 89
all 2085
imp 2086 89
+ 1984 1
= 2088 282
imp 2089 89
imp 2087 2090
imp 2091 89
= 17 1
imp 2093 89
imp 1610 2094
imp 2095 89
imp 2092 2096
imp 2083 2097
all 2098
all 2099
all 2100
all 2101
all 2102
all 2103
imp 1880 1857
imp 2058 2105
imp 580 2106
all 2107
all 2108
all 2109
all 2110
imp 1880 1854
imp 2058 2112
all 2113
all 2114
all 2115
all 2116
+ 142 341
= 1940 2118
imp 2119 89
all 2120
imp 2121 89
imp 2122 89
all 2123
imp 2124 89
imp 1898 2125
all 2126
all 2127
all 2128
= 5 17
imp 1350 2130
= 184 142
imp 2132 89
all 2133
imp 2134 89
+ 1428 17
= 2136 127
imp 2137 89
all 2138
imp 2139 89
imp 2140 89
imp 2135 2141
imp 2142 89
imp 447 2143
imp 2144 89
imp 2131 2145
imp 2146 89
imp 455 1913
all 2148
imp 2149 89
imp 503 2150
imp 2151 89
imp 2152 89
imp 584 2153
imp 2154 89
imp 2036 2155
imp 2147 2156
all 2157
all 2158
all 2159
all 2160
imp 1912 89
all 2162
imp 2163 89
imp 462 2164
all 2165
all 2166
all 2167
all 2164
all 2169
imp 927 1239
all 2171
all 2172
all 2173
= 341 282
imp 2175 89
all 2176
imp 2177 89
= 341 142
imp 2179 89
all 2180
imp 2181 89
= 59 599
imp 2183 89
all 2184
imp 2185 89
imp 455 584
imp 2186 2187
all 2188
imp 2189 89
imp 2182 2190
imp 2191 89
imp 2192 89
imp 2178 2193
imp 2194 89
* 17 282
= 59 2196
imp 2197 89
all 2198
imp 2199 89
* 17 142
= 59 2201
imp 2202 89
all 2203
imp 2204 89
* 17 127
= 59 2206
imp 2207 89
all 2208
imp 2209 89
imp 2205 2210
imp 2200 2211
imp 2195 2212
all 2213
all 2214
all 2215
all 2216
all 2217
imp 119 927
all 2219
all 2220
imp 371 980
imp 503 2222
all 2223
= 55 17
imp 2225 89
all 2226
imp 2227 89
imp 371 1772
imp 503 2229
all 2230
imp 2231 89
imp 97 2232
imp 2233 89
imp 2234 89
imp 2228 2235
imp 2236 89
imp 2224 2237
all 2238
all 2239
imp 503 980
imp 371 2241
all 2242
= 59 436
imp 2244 89
all 2245
imp 2246 89
imp 2247 503
imp 503 2247
imp 2249 89
imp 2248 2250
imp 2251 89
imp 2243 2252
all 2253
all 2254
all 2255
imp 584 980
imp 371 2257
all 2258
imp 2247 371
imp 371 2247
imp 2261 89
imp 2260 2262
imp 2263 89
imp 2259 2264
all 2265
all 2266
all 2267
imp 931 132
imp 1717 2269
all 2270
all 2271
imp 1785 2272
all 2273
imp 1717 927
imp 328 2275
all 2276
all 2277
imp 1815 1082
imp 2279 89
imp 2280 89
imp 262 2281
imp 2282 89
imp 2283 89
all 2284
imp 2285 89
imp 2286 89
all 2287
imp 2288 89
imp 1826 119
imp 2289 2290
all 2291
all 2292
all 2293
imp 1134 1689
all 2295
all 2296
= 752 1144
imp 2298 89
all 2299
imp 2300 89
+ 1149 127
= 17 2302
imp 2303 89
all 2304
imp 2305 89
imp 2306 89
imp 2301 2307
imp 2308 89
imp 2309 89
imp 2297 2310
imp 2311 89
imp 2312 89
imp 262 2313
imp 2314 89
imp 2315 89
all 2316
imp 2317 89
imp 2318 89
all 2319
imp 2320 89
imp 2321 931
all 2322
all 2323
imp 1717 2324
all 2325
all 2326
imp 1180 1689
all 2328
all 2329
imp 2330 1199
imp 2331 89
imp 2332 89
imp 262 2333
imp 2334 89
imp 2335 89
all 2336
imp 2337 89
imp 2338 89
all 2339
imp 2340 89
imp 1826 927
imp 2341 2342
all 2343
all 2344
imp 123 2345
all 2346
all 2347
imp 1717 931
all 2349
imp 123 2350
imp 328 2351
all 2352
all 2353
all 2342
imp 2355 219
imp 219 2355
imp 2357 89
imp 2356 2358
imp 2359 89
imp 1785 2360
all 2361
all 2362
= 1 142
imp 1633 2364
imp 455 2365
all 2366
imp 2367 89
imp 1427 2368
imp 2369 89
imp 2370 89
hyp
imp 1348 1415
imp 1279 1418
imp 2374 89
imp 2375 89
all 2376
imp 2377 89
imp 1234 1288
imp 1248 2379
imp 2380 89
imp 2378 2381
imp 2382 89
imp 2383 89
imp 1417 2384
imp 2385 89
imp 2386 89
imp 2373 2387
imp 2388 89
imp 2389 89
all 2390
imp 2391 89
imp 2370 2392
imp 2371 206
imp 2394 89
imp 2393 2395
mp 2394 2372 2372
intro 2397
intro 2398
mp 2396 2372 2399
intro 2400
dne 2401
mp 2371 2402 2372
mp 206 2372 2403
intro 2404
imp 2396 89
= 1 282
imp 1633 2407
imp 2186 2408
all 2409
imp 2410 89
imp 1248 2411
imp 2412 89
imp 1586 1643
imp 2414 89
imp 2415 89
all 2416
imp 2417 89
imp 1387 1598
imp 1552 2419
imp 2420 89
imp 2418 2421
imp 2422 89
imp 2423 89
imp 1641 2424
imp 2425 89
imp 2426 89
imp 1571 2427
imp 2428 89
imp 2429 89
all 2430
imp 2431 89
imp 2413 2432
imp 2413 89
imp 2434 206
imp 2435 89
imp 2433 2436
imp 2437 89
imp 2438 206
= 1428 17
imp 2440 89
all 2441
imp 2442 89
imp 2443 89
imp 503 89
imp 1057 1588
imp 2446 89
imp 2447 89
all 2448
imp 2449 89
imp 1553 1482
imp 1480 2451
imp 2452 89
imp 2450 2453
imp 2454 89
imp 2455 89
imp 1572 2456
imp 2457 89
imp 2458 89
imp 1467 2459
imp 2460 89
imp 2461 89
all 2462
imp 2463 89
imp 1640 2464
imp 2465 1666
imp 2466 89
imp 2467 206
all 2468
imp 2445 2469
spec 1672 5 2372
spec 2470 127 2471
= 752 127
imp 2473 89
all 2474
imp 2475 89
spec 196 17 2372
= 752 142
imp 2478 89
all 2479
imp 2480 89
= 649 282
imp 2482 89
all 2483
imp 2484 89
= 1344 5
imp 2486 89
all 2487
imp 2488 89
= 649 5
imp 2490 89
all 2491
imp 2492 89
imp 2489 2493
imp 2485 2494
+ 650 1
= 2496 17
imp 2497 89
all 2498
imp 2499 89
= 2496 5
imp 2501 89
all 2502
imp 2503 89
imp 123 2504
imp 2500 2505
all 2506
spec 140 183 2372
spec 2507 127 2508
spec 2495 17 2509
mp 2481 2510 2372
imp 2330 1367
imp 2512 89
imp 2513 89
imp 262 2514
imp 2515 89
imp 2516 89
all 2517
imp 2518 89
imp 2519 89
all 2520
imp 2521 89
imp 2522 1287
all 2523
imp 2524 147
imp 147 2524
imp 2526 89
imp 2525 2527
imp 1292 1689
all 2529
all 2530
imp 2531 1312
imp 2532 89
imp 2533 89
imp 262 2534
imp 2535 89
imp 2536 89
all 2537
imp 2538 89
imp 2539 89
all 2540
imp 2541 89
imp 2542 927
all 2543
imp 2544 451
imp 451 2544
imp 2546 89
imp 2545 2547
imp 2548 89
imp 1785 2549
spec 2362 17 2372
spec 2550 127 2551
mp 2370 2552 2372
mp 2525 2372 2372
intro 2554
intro 2555
mp 2528 2553 2556
intro 2557
dne 2558
= 2496 1185
imp 2560 89
all 2561
imp 2562 89
+ 1190 282
= 17 2564
imp 2565 89
all 2566
imp 2567 89
imp 2568 89
imp 2563 2569
imp 2570 89
imp 2571 89
imp 2330 2572
imp 2573 89
imp 2574 89
imp 262 2575
imp 2576 89
imp 2577 89
all 2578
imp 2579 89
imp 2580 89
all 2581
imp 2582 89
+ 876 1
= 2584 1298
imp 2585 89
all 2586
imp 2587 89
+ 1303 599
= 17 2589
imp 2590 89
all 2591
imp 2592 89
imp 2593 89
imp 2588 2594
imp 2595 89
imp 2596 89
imp 2531 2597
imp 2598 89
imp 2599 89
imp 262 2600
imp 2601 89
imp 2602 89
all 2603
imp 2604 89
imp 2605 89
all 2606
imp 2607 89
= 127 1
imp 2542 2609
imp 2608 2610
= 184 1249
imp 2612 89
all 2613
imp 2614 89
imp 2615 1689
all 2616
all 2617
s 777
* 2619 5
s 2620
= 649 2621
imp 2622 89
all 2623
imp 2624 89
* 1 2621
+ 2626 142
= 17 2627
imp 2628 89
all 2629
imp 2630 89
imp 2631 89
imp 2625 2632
imp 2633 89
imp 2634 89
imp 2618 2635
imp 2636 89
imp 2637 89
imp 262 2638
imp 2639 89
imp 2640 89
all 2641
imp 2642 89
imp 2643 89
all 2644
imp 2645 89
= 752 2621
imp 2647 89
all 2648
imp 2649 89
+ 2626 127
= 17 2651
imp 2652 89
all 2653
imp 2654 89
imp 2655 89
imp 2650 2656
imp 2657 89
imp 2658 89
imp 2618 2659
imp 2660 89
imp 2661 89
imp 262 2662
imp 2663 89
imp 2664 89
all 2665
imp 2666 89
imp 2667 89
all 2668
imp 2669 89
imp 2670 119
imp 2646 2671
all 2672
spec 2293 127 2372
spec 2673 17 2674
spec 2611 1 2675
mp 2583 2676 2372
mp 2522 2677 2372
subst 1597 17 1 2678 2372
intro 2679
gen 2680
mp 2524 2559 2681
mp 147 2511 2682
mp 2476 2477 2683
intro 2684
mp 2444 2472 2685
spec 2439 1 2686
mp 2406 2687 2372
mp 206 2372 2688
intro 2689
mp 2371 2405 2690
intro 2691
dne 2692
intro 2693
intro 2694
gen 2695
gen 2696
intro 2697
gen 2698
gen 2699
intro 2700
imp 1826 89
all 2702
spec 1753 5 2372
= 128 142
imp 2705 89
all 2706
imp 2707 89
imp 931 2708
imp 2522 2709
imp 1432 1329
imp 1717 2711
all 2712
spec 2273 5 2372
mp 1640 2714 2372
spec 2713 17 2715
spec 2710 1 2716
mp 1826 2717 2372
imp 2522 931
spec 2719 1 2372
mp 1826 2720 2372
mp 927 2718 2721
mp 462 2372 2722
intro 2723
gen 2724
mp 2703 2704 2725
intro 2726
dne 2727
intro 2728
mp 2356 2372 2729
imp 1717 1432
all 2731
imp 136 2732
imp 580 2733
spec 2353 5 2372
spec 2734 17 2735
= 319 246
imp 2737 89
all 2738
imp 2739 89
imp 1778 332
imp 2740 2741
imp 123 332
imp 328 2743
all 2744
spec 140 51 2372
spec 2745 246 2746
spec 2742 5 2747
spec 117 51 2372
mp 2740 2748 2749
mp 1632 2372 2372
intro 2751
intro 2752
mp 1639 2372 2753
intro 2754
dne 2755
mp 1632 2750 2756
mp 328 2736 2757
mp 462 2758 2372
spec 2719 1 2759
mp 1826 2760 2372
intro 2761
gen 2762
intro 2763
mp 2357 2730 2764
intro 2765
intro 2766
gen 2767
gen 2768
mp 2363 2701 2769
intro 2770
imp 2522 89
all 2772
spec 1753 17 2372
imp 927 1287
imp 1391 2775
= 1554 17
imp 2777 89
all 2778
imp 2779 89
imp 927 1597
imp 2780 2781
all 2782
spec 935 127 2372
spec 2783 1 2784
spec 2776 5 2785
= 319 282
imp 2787 89
all 2788
imp 2789 89
imp 2542 1287
imp 2790 2791
spec 2277 127 2372
spec 2792 1 2793
mp 447 2794 2372
mp 2522 2795 2372
mp 1432 2786 2796
= 649 1298
imp 2798 89
all 2799
imp 2800 89
+ 1303 142
= 17 2802
imp 2803 89
all 2804
imp 2805 89
imp 2806 89
imp 2801 2807
imp 2808 89
imp 2809 89
imp 2531 2810
imp 2811 89
imp 2812 89
imp 262 2813
imp 2814 89
imp 2815 89
all 2816
imp 2817 89
imp 2818 89
all 2819
imp 2820 89
imp 2522 927
imp 2821 2822
imp 2646 2543
all 2824
= 184 1511
imp 2826 89
all 2827
imp 2828 89
imp 2829 1689
all 2830
all 2831
s 810
* 2833 5
s 2834
= 649 2835
imp 2836 89
all 2837
imp 2838 89
* 1 2835
+ 2840 142
= 17 2841
imp 2842 89
all 2843
imp 2844 89
imp 2845 89
imp 2839 2846
imp 2847 89
imp 2848 89
imp 2832 2849
imp 2850 89
imp 2851 89
imp 262 2852
imp 2853 89
imp 2854 89
all 2855
imp 2856 89
imp 2857 89
all 2858
imp 2859 89
imp 2860 2342
all 2861
all 2862
imp 2489 2863
spec 2347 127 2372
spec 2864 17 2865
mp 147 2866 2372
spec 2825 1 2867
spec 2823 5 2868
mp 2522 2869 2372
mp 2289 2870 2372
mp 371 2797 2871
mp 2443 2372 2872
intro 2873
gen 2874
mp 2773 2774 2875
intro 2876
dne 2877
intro 2878
gen 2879
intro 2880
intro 2881
gen 2882
gen 2883
mp 2354 2771 2884
intro 2885
+ 810 282
= 184 2887
imp 2888 89
all 2889
imp 2890 89
imp 2891 1689
all 2892
all 2893
+ 606 127
s 2895
* 2896 5
s 2897
= 649 2898
imp 2899 89
all 2900
imp 2901 89
* 1 2898
+ 2903 142
= 17 2904
imp 2905 89
all 2906
imp 2907 89
imp 2908 89
imp 2902 2909
imp 2910 89
imp 2911 89
imp 2894 2912
imp 2913 89
imp 2914 89
imp 262 2915
imp 2916 89
imp 2917 89
all 2918
imp 2919 89
imp 2920 89
all 2921
imp 2922 89
+ 1249 599
= 184 2924
imp 2925 89
all 2926
imp 2927 89
imp 2928 1689
all 2929
all 2930
+ 777 142
s 2932
* 2933 5
s 2934
= 752 2935
imp 2936 89
all 2937
imp 2938 89
* 1 2935
+ 2940 127
= 17 2941
imp 2942 89
all 2943
imp 2944 89
imp 2945 89
imp 2939 2946
imp 2947 89
imp 2948 89
imp 2931 2949
imp 2950 89
imp 2951 89
imp 262 2952
imp 2953 89
imp 2954 89
all 2955
imp 2956 89
imp 2957 89
all 2958
imp 2959 89
imp 2960 1432
+ 1511 599
= 184 2962
imp 2963 89
all 2964
imp 2965 89
imp 2966 1689
all 2967
all 2968
+ 810 142
s 2970
* 2971 5
s 2972
= 752 2973
imp 2974 89
all 2975
imp 2976 89
* 1 2973
+ 2978 127
= 17 2979
imp 2980 89
all 2981
imp 2982 89
imp 2983 89
imp 2977 2984
imp 2985 89
imp 2986 89
imp 2969 2987
imp 2988 89
imp 2989 89
imp 262 2990
imp 2991 89
imp 2992 89
all 2993
imp 2994 89
imp 2995 89
all 2996
imp 2997 89
imp 2998 1287
all 2999
= 2496 1298
imp 3001 89
all 3002
imp 3003 89
+ 1303 282
= 17 3005
imp 3006 89
all 3007
imp 3008 89
imp 3009 89
imp 3004 3010
imp 3011 89
imp 3012 89
imp 2531 3013
imp 3014 89
imp 3015 89
imp 262 3016
imp 3017 89
imp 3018 89
all 3019
imp 3020 89
imp 3021 89
all 3022
imp 3023 89
v n12
+ 3025 599
= 184 3026
imp 3027 89
all 3028
imp 3029 89
imp 3030 1689
all 3031
all 3032
+ 1249 142
s 3034
* 3035 5
s 3036
= 752 3037
imp 3038 89
all 3039
imp 3040 89
* 1 3037
+ 3042 127
= 17 3043
imp 3044 89
all 3045
imp 3046 89
imp 3047 89
imp 3041 3048
imp 3049 89
imp 3050 89
imp 3033 3051
imp 3052 89
imp 3053 89
imp 262 3054
imp 3055 89
imp 3056 89
all 3057
imp 3058 89
imp 3059 89
all 3060
imp 3061 89
imp 3062 931
all 3063
all 3064
imp 2670 3065
spec 2326 142 2372
spec 3066 17 3067
mp 3024 3068 2372
spec 3000 1 3069
spec 2961 5 3070
imp 598 1689
all 3072
all 3073
* 386 5
s 3075
= 2496 3076
imp 3077 89
all 3078
imp 3079 89
* 1 3076
+ 3081 282
= 17 3082
imp 3083 89
all 3084
imp 3085 89
imp 3086 89
imp 3080 3087
imp 3088 89
imp 3089 89
imp 3074 3090
imp 3091 89
imp 3092 89
imp 262 3093
imp 3094 89
imp 3095 89
all 3096
imp 3097 89
imp 3098 89
all 3099
imp 3100 89
= 1 562
refl 143
law 3103
subst 3102 143 127 2372 3104
subst 3101 127 143 3105 2372
mp 2923 3071 3106
mp 345 2372 3107
intro 3108
gen 3109
mp 146 2372 3110
intro 3111
dne 3112
intro 3113
intro 3114
gen 3115
gen 3116
intro 3117
gen 3118
gen 3119
mp 2348 2886 3120
intro 3121
+ 777 876
= 184 3123
imp 3124 89
all 3125
imp 3126 89
imp 3127 1689
all 3128
all 3129
+ 599 648
s 3131
* 3132 5
s 3133
= 752 3134
imp 3135 89
all 3136
imp 3137 89
* 1 3134
+ 3139 127
= 17 3140
imp 3141 89
all 3142
imp 3143 89
imp 3144 89
imp 3138 3145
imp 3146 89
imp 3147 89
imp 3130 3148
imp 3149 89
imp 3150 89
imp 262 3151
imp 3152 89
imp 3153 89
all 3154
imp 3155 89
imp 3156 89
all 3157
imp 3158 89
imp 3159 931
all 3160
imp 2323 3161
all 3162
+ 606 0
= 184 3164
imp 3165 89
all 3166
imp 3167 89
imp 3168 1689
all 3169
all 3170
+ 282 0
s 3172
* 3173 5
s 3174
= 752 3175
imp 3176 89
all 3177
imp 3178 89
* 1 3175
+ 3180 127
= 17 3181
imp 3182 89
all 3183
imp 3184 89
imp 3185 89
imp 3179 3186
imp 3187 89
imp 3188 89
imp 3171 3189
imp 3190 89
imp 3191 89
imp 262 3192
imp 3193 89
imp 3194 89
all 3195
imp 3196 89
imp 3197 89
all 3198
imp 3199 89
imp 3200 927
all 3201
ind 2323
imp 2093 931
spec 2220 5 2372
spec 3204 1 3205
imp 2522 2093
imp 2583 3207
imp 2542 119
imp 2821 3209
all 3210
spec 2293 17 2372
spec 3211 5 3212
spec 3208 1 3213
mp 2289 3214 2372
= 649 3076
imp 3216 89
all 3217
imp 3218 89
+ 3081 142
= 17 3220
imp 3221 89
all 3222
imp 3223 89
imp 3224 89
imp 3219 3225
imp 3226 89
imp 3227 89
imp 3074 3228
imp 3229 89
imp 3230 89
imp 262 3231
imp 3232 89
imp 3233 89
all 3234
imp 3235 89
imp 3236 89
all 3237
imp 3238 89
+ 17 0
add0 17
law 3241
subst 3239 3240 17 3242 2372
mp 1826 3215 3243
mp 119 3206 3244
intro 3245
gen 3246
mp 3202 3203 3247
+ 810 606
= 184 3249
imp 3250 89
all 3251
imp 3252 89
imp 3253 1689
all 3254
all 3255
+ 606 282
s 3257
* 3258 5
s 3259
= 752 3260
imp 3261 89
all 3262
imp 3263 89
* 1 3260
+ 3265 127
= 17 3266
imp 3267 89
all 3268
imp 3269 89
imp 3270 89
imp 3264 3271
imp 3272 89
imp 3273 89
imp 3256 3274
imp 3275 89
imp 3276 89
imp 262 3277
imp 3278 89
imp 3279 89
all 3280
imp 3281 89
imp 3282 89
all 3283
imp 3284 89
s 148
* 3286 1
= 5 3287
imp 3288 89
imp 3285 3289
imp 3290 89
imp 3291 89
all 3292
s 1130
= 184 3294
imp 3295 89
all 3296
imp 3297 89
imp 3298 1689
all 3299
all 3300
s 1142
* 3302 5
s 3303
= 752 3304
imp 3305 89
all 3306
imp 3307 89
* 1 3304
+ 3309 127
= 17 3310
imp 3311 89
all 3312
imp 3313 89
imp 3314 89
imp 3308 3315
imp 3316 89
imp 3317 89
imp 3301 3318
imp 3319 89
imp 3320 89
imp 262 3321
imp 3322 89
imp 3323 89
all 3324
imp 3325 89
imp 3326 89
all 3327
imp 3328 89
s 3249
= 184 3330
imp 3331 89
all 3332
imp 3333 89
imp 3334 1689
all 3335
all 3336
s 3258
* 3338 5
s 3339
= 752 3340
imp 3341 89
all 3342
imp 3343 89
* 1 3340
+ 3345 127
= 17 3346
imp 3347 89
all 3348
imp 3349 89
imp 3350 89
imp 3344 3351
imp 3352 89
imp 3353 89
imp 3337 3354
imp 3355 89
imp 3356 89
imp 262 3357
imp 3358 89
imp 3359 89
all 3360
imp 3361 89
imp 3362 89
all 3363
imp 3364 89
+ 1249 777
= 184 3366
imp 3367 89
all 3368
imp 3369 89
imp 3370 1689
all 3371
all 3372
* 3294 5
s 3374
= 752 3375
imp 3376 89
all 3377
imp 3378 89
* 1 3375
+ 3380 127
= 17 3381
imp 3382 89
all 3383
imp 3384 89
imp 3385 89
imp 3379 3386
imp 3387 89
imp 3388 89
imp 3373 3389
imp 3390 89
imp 3391 89
imp 262 3392
imp 3393 89
imp 3394 89
all 3395
imp 3396 89
imp 3397 89
all 3398
imp 3399 89
+ 282 127
s 3401
* 3402 1
= 5 3403
imp 3404 89
imp 3400 3405
imp 3406 89
imp 3407 89
all 3408
imp 3409 89
imp 3365 3410
spec 1836 150 2372
spec 3411 1 3412
+ 127 6
s 150
+ 142 183
= 3416 1
+ 5 127
+ 51 3418
= 1 3286
= 3286 1
+ 3418 51
+ 17 142
+ 3423 51
= 3424 1
+ 51 127
+ 5 3426
+ 17 319
+ 51 25
= 3428 3429
+ 127 8
+ 5 128
= 3431 3432
all 3433
spec 34 5 2372
spec 3434 51 3435
spec 3430 127 3436
+ 127 51
+ 5 3438
+ 142 51
+ 17 3440
= 3441 25
+ 1 142
= 143 3443
spec 15 127 2372
spec 3444 51 3445
refl 3439
law 3447
subst 3442 3438 3426 3446 3448
+ 3423 1
+ 17 143
= 3450 3451
= 174 3431
all 3453
spec 23 5 2372
spec 3454 127 3455
spec 3452 51 3456
subst 3425 3439 3427 3449 3457
subst 3425 3427 3419 3437 3458
s 3418
= 1 3424
+ 3418 0
s 3462
+ 3423 0
s 3464
= 3465 208
add0 3418
law 3467
refl 3463
law 3469
subst 3466 3462 3418 3468 3470
addS 3418 0
law 3472
subst 3425 3463 3460 3471 3473
refl 3422
law 3475
subst 3461 3422 3460 3474 3476
= 3286 208
spec 3444 5 3445
refl 3415
law 3480
subst 3478 150 3418 3479 3481
subst 3421 3460 3422 3477 3482
subst 3421 3422 3419 3459 3483
subst 3420 3415 3419 3484 3481
+ 51 5
+ 127 3486
+ 51 17
+ 142 3488
= 3489 1
+ 51 150
+ 51 148
= 3492 319
refl 3491
law 3494
subst 3493 150 3418 3479 3495
+ 142 319
+ 51 143
= 3497 3498
+ 282 8
+ 5 1344
= 3500 3501
all 3502
spec 34 127 2372
spec 3503 51 3504
spec 3499 5 3505
subst 3490 3491 3419 3496 3506
= 3416 143
= 183 1
+ 5 51
= 25 42
spec 15 5 2372
spec 3511 51 3512
+ 17 51
= 1 3514
= 3514 1
+ 5 0
s 3517
s 3240
= 3519 208
add0 5
law 3521
refl 3518
law 3523
subst 3520 3517 5 3522 3524
addS 5 0
law 3526
subst 3516 3518 6 3525 3527
refl 3510
law 3529
subst 3515 3510 6 3528 3530
subst 3509 3510 3486 3513 3531
refl 3414
law 3533
subst 3508 6 3486 3532 3534
subst 3417 3487 3419 3507 3535
subst 3417 3419 3415 3485 3536
subst 3239 3414 3415 3537 2372
mp 3329 3413 3538
refl 5
law 3540
subst 1634 5 3287 2372 3541
* 1 3286
* 5 3402
= 3544 1
* 1 142
+ 1379 3546
+ 1 3547
* 3402 5
= 1 3549
= 3549 1
+ 51 3423
* 3552 1
+ 127 282
+ 51 3554
* 3555 5
= 3556 1
* 3423 1
+ 55 3558
* 3554 5
+ 248 3560
= 3561 1
+ 1 3558
+ 5 3560
= 3564 8
= 3560 1
+ 70 1428
+ 163 1952
= 3568 1
+ 1379 1428
* 5 127
+ 3571 1952
+ 3571 1
= 3572 3573
* 1 282
= 1283 3575
spec 66 142 2372
spec 3576 1 3577
refl 3570
law 3579
subst 3574 1428 3546 3578 3580
+ 1 1952
= 3568 3582
= 341 1058
spec 66 17 2372
spec 3584 1 3585
refl 3567
law 3587
subst 3583 70 1379 3586 3588
subst 3569 3570 3547 3581 3589
* 3554 1
+ 341 1283
= 3591 3592
+ 142 5
* 3594 1
+ 1428 59
= 3595 3596
all 3597
spec 80 17 2372
spec 3598 142 3599
spec 3593 1 3600
subst 3566 3567 3547 3590 3601
refl 3563
law 3603
subst 3565 3558 3547 3602 3604
+ 1 3560
= 3561 3606
spec 56 1 2372
refl 3559
law 3609
subst 3607 55 1 3608 3610
subst 3562 3563 3548 3605 3611
* 3555 1
+ 55 3591
= 3613 3614
* 3486 1
+ 55 59
= 3616 3617
all 3618
spec 80 51 2372
spec 3619 3423 3620
spec 3615 1 3621
subst 3557 3559 3548 3612 3622
= 3549 64
= 3402 1
+ 3554 51
= 3626 1
+ 51 142
+ 17 3628
+ 127 319
+ 51 128
= 3630 3631
+ 142 8
+ 5 143
= 3633 3634
all 3635
spec 34 17 2372
spec 3636 51 3637
spec 3632 142 3638
+ 282 51
+ 127 3640
= 3641 128
+ 1 282
= 1344 3643
spec 15 142 2372
spec 3644 51 3645
refl 3441
law 3647
subst 3642 3440 3628 3646 3648
+ 3554 1
+ 127 1344
= 3650 3651
+ 3594 1
= 3653 3633
all 3654
spec 23 17 2372
spec 3655 142 3656
spec 3652 51 3657
subst 3627 3441 3629 3649 3658
subst 3627 3629 3552 3639 3659
s 3423
= 1 3626
+ 3554 0
s 3663
= 3664 208
add0 3423
law 3666
refl 3465
law 3668
subst 3665 3464 3423 3667 3669
addS 3423 0
law 3671
subst 3627 3465 3661 3670 3672
refl 3424
law 3674
subst 3662 3424 3661 3673 3675
= 3402 208
spec 3644 17 3645
refl 3286
law 3679
subst 3677 148 3423 3678 3680
subst 3625 3661 3424 3676 3681
subst 3625 3424 3552 3660 3682
refl 3287
law 3684
subst 3624 3286 3552 3683 3685
subst 3551 3553 3548 3623 3686
subst 3550 3287 3548 3687 3685
* 1 3552
* 5 3555
= 3690 1
* 1 3423
+ 52 3692
* 5 51
* 5 3554
+ 3694 3695
= 3696 1
+ 1 3692
+ 5 3695
= 3699 8
* 5 128
+ 3571 59
= 3701 3702
spec 74 1 2372
spec 73 17 3704
spec 3703 142 3705
refl 3698
law 3707
subst 3700 3692 3547 3706 3708
+ 1 3695
= 3696 3710
spec 53 1 2372
refl 3693
law 3713
subst 3711 52 1 3712 3714
subst 3697 3698 3548 3709 3715
* 5 319
+ 3694 59
= 3717 3718
spec 73 51 3704
spec 3719 3423 3720
subst 3691 3693 3548 3716 3721
= 3544 59
refl 3543
law 3724
subst 3723 3286 3552 3683 3725
subst 3545 3689 3548 3722 3726
subst 3545 3548 3287 3688 3727
= 1283 69
imp 3729 89
all 3730
imp 3731 89
imp 1391 3732
= 1554 69
imp 3734 89
all 3735
imp 3736 89
imp 2780 3737
all 3738
spec 352 127 2372
spec 3739 1 3740
spec 3733 3286 3741
imp 3400 1287
spec 3743 1 2372
mp 3285 3744 2372
mp 1432 3742 3745
subst 1287 3543 3287 3728 3746
subst 1287 3287 5 3542 3747
intro 3748
mp 3288 2372 2372
intro 3750
intro 3751
mp 3290 2372 3752
intro 3753
dne 3754
mp 3288 3749 3755
intro 3756
mp 3285 2372 2372
intro 3758
intro 3759
mp 3290 2372 3760
intro 3761
dne 3762
mp 3285 3757 3763
intro 3764
mp 3291 3765 2372
mp 2443 2372 3766
intro 3767
gen 3768
mp 3293 3539 3769
intro 3770
dne 3771
intro 3772
gen 3773
intro 3774
gen 3775
mp 3163 3248 3776
intro 3777
gen 3778
gen 3779
mp 2327 3122 3780
intro 3781
= 184 1296
imp 3783 89
all 3784
imp 3785 89
imp 3786 1689
all 3787
all 3788
s 650
* 3790 5
s 3791
= 649 3792
imp 3793 89
all 3794
imp 3795 89
* 1 3792
+ 3797 142
= 17 3798
imp 3799 89
all 3800
imp 3801 89
imp 3802 89
imp 3796 3803
imp 3804 89
imp 3805 89
imp 3789 3806
imp 3807 89
imp 3808 89
imp 262 3809
imp 3810 89
imp 3811 89
all 3812
imp 3813 89
imp 3814 89
all 3815
imp 3816 89
= 752 3792
imp 3818 89
all 3819
imp 3820 89
+ 3797 127
= 17 3822
imp 3823 89
all 3824
imp 3825 89
imp 3826 89
imp 3821 3827
imp 3828 89
imp 3829 89
imp 3789 3830
imp 3831 89
imp 3832 89
imp 262 3833
imp 3834 89
imp 3835 89
all 3836
imp 3837 89
imp 3838 89
all 3839
imp 3840 89
imp 3841 119
imp 3817 3842
all 3843
all 3844
imp 2293 3845
all 3846
= 649 249
imp 3848 89
all 3849
imp 3850 89
+ 254 142
= 17 3852
imp 3853 89
all 3854
imp 3855 89
imp 3856 89
imp 3851 3857
imp 3858 89
imp 3859 89
imp 1692 3860
imp 3861 89
imp 3862 89
imp 262 3863
imp 3864 89
imp 3865 89
all 3866
imp 3867 89
imp 3868 89
all 3869
imp 3870 89
imp 1799 119
imp 3871 3872
all 3873
all 3874
ind 2293
spec 1800 1 2372
mp 1799 3877 2372
refl 1
law 3879
subst 1779 1 51 3878 3880
spec 1800 5 2372
mp 3871 3882 2372
subst 2093 51 1 3881 3883
intro 3884
intro 3885
gen 3886
gen 3887
mp 3875 3876 3888
= 17 391
imp 3890 89
imp 2522 3891
imp 3892 89
imp 3893 89
all 3894
= 184 2619
imp 3896 89
all 3897
imp 3898 89
imp 3899 1689
all 3900
all 3901
s 876
* 3903 5
s 3904
= 752 3905
imp 3906 89
all 3907
imp 3908 89
* 1 3905
+ 3910 127
= 17 3911
imp 3912 89
all 3913
imp 3914 89
imp 3915 89
imp 3909 3916
imp 3917 89
imp 3918 89
imp 3902 3919
imp 3920 89
imp 3921 89
imp 262 3922
imp 3923 89
imp 3924 89
all 3925
imp 3926 89
imp 3927 89
all 3928
imp 3929 89
= 5 658
imp 3931 89
imp 2542 3932
imp 3933 89
imp 3934 89
all 3935
imp 3936 89
imp 3930 3937
spec 1836 17 2372
spec 3938 5 3939
mp 3817 3940 2372
= 17 658
imp 3942 89
imp 2542 3943
imp 3944 89
imp 3945 89
all 3946
= 649 3905
imp 3948 89
all 3949
imp 3950 89
+ 3910 142
= 17 3952
imp 3953 89
all 3954
imp 3955 89
imp 3956 89
imp 3951 3957
imp 3958 89
imp 3959 89
imp 3902 3960
imp 3961 89
imp 3962 89
imp 262 3963
imp 3964 89
imp 3965 89
all 3966
imp 3967 89
imp 3968 89
all 3969
imp 3970 89
= 184 2833
imp 3972 89
all 3973
imp 3974 89
imp 3975 1689
all 3976
all 3977
s 1296
* 3979 5
s 3980
= 752 3981
imp 3982 89
all 3983
imp 3984 89
* 1 3981
+ 3986 127
= 17 3987
imp 3988 89
all 3989
imp 3990 89
imp 3991 89
imp 3985 3992
imp 3993 89
imp 3994 89
imp 3978 3995
imp 3996 89
imp 3997 89
imp 262 3998
imp 3999 89
imp 4000 89
all 4001
imp 4002 89
imp 4003 89
all 4004
imp 4005 89
* 650 1
= 5 4007
imp 4008 89
imp 2670 4009
imp 4010 89
imp 4011 89
all 4012
imp 4013 89
imp 4006 4014
spec 1836 127 2372
spec 4015 5 4016
mp 3971 4017 2372
= 127 17
= 142 1
* 650 17
= 4021 1
mp 3942 2372 2372
intro 4023
intro 4024
mp 3944 2372 4025
intro 4026
dne 4027
refl 17
law 4029
subst 1867 17 658 4028 4030
= 4021 4007
= 2496 2621
imp 4033 89
all 4034
imp 4035 89
+ 2626 282
= 17 4037
imp 4038 89
all 4039
imp 4040 89
imp 4041 89
imp 4036 4042
imp 4043 89
imp 4044 89
imp 2618 4045
imp 4046 89
imp 4047 89
imp 262 4048
imp 4049 89
imp 4050 89
all 4051
imp 4052 89
imp 4053 89
all 4054
imp 4055 89
imp 2670 2093
imp 4056 4057
= 752 2835
imp 4059 89
all 4060
imp 4061 89
+ 2840 127
= 17 4063
imp 4064 89
all 4065
imp 4066 89
imp 4067 89
imp 4062 4068
imp 4069 89
imp 4070 89
imp 2832 4071
imp 4072 89
imp 4073 89
imp 262 4074
imp 4075 89
imp 4076 89
all 4077
imp 4078 89
imp 4079 89
all 4080
imp 4081 89
imp 4082 119
imp 2860 4083
all 4084
spec 4085 5 2372
spec 4058 1 4086
= 127 655
imp 4088 89
imp 2821 4089
mp 2821 2372 2372
intro 4091
intro 4092
mp 4090 2372 4093
intro 4094
dne 4095
mp 2821 4087 4096
mp 2542 2372 2372
intro 4098
intro 4099
mp 3944 2372 4100
intro 4101
dne 4102
mp 2542 4097 4103
refl 655
law 4105
subst 4032 5 1 4104 4106
subst 4022 658 17 4031 4107
mp 4088 2372 2372
intro 4109
intro 4110
mp 4090 2372 4111
intro 4112
dne 4113
subst 4020 655 17 4108 4114
mp 4019 2372 4115
intro 4116
gen 4117
mp 3947 4018 4118
intro 4119
dne 4120
mp 37 2372 4121
intro 4122
gen 4123
mp 3895 3941 4124
intro 4125
dne 4126
intro 4127
intro 4128
gen 4129
gen 4130
intro 4131
gen 4132
mp 3847 3889 4133
mp 2294 3782 4134
intro 4135
= 17 208
imp 4137 89
all 4138
spec 425 5 2372
mp 328 4140 2372
= 17 58
imp 4142 89
imp 1717 4143
imp 4144 89
imp 4145 89
all 4146
= 184 650
imp 4148 89
all 4149
imp 4150 89
imp 4151 1689
all 4152
all 4153
s 386
* 4155 5
s 4156
= 649 4157
imp 4158 89
all 4159
imp 4160 89
* 1 4157
+ 4162 142
= 17 4163
imp 4164 89
all 4165
imp 4166 89
imp 4167 89
imp 4161 4168
imp 4169 89
imp 4170 89
imp 4154 4171
imp 4172 89
imp 4173 89
imp 262 4174
imp 4175 89
imp 4176 89
all 4177
imp 4178 89
imp 4179 89
all 4180
imp 4181 89
spec 1836 1 2372
spec 1835 5 4183
subst 3101 17 208 2372 2372
mp 4182 4184 4185
spec 2008 1 2372
= 1984 1
subst 1867 17 58 2372 4030
= 1984 64
refl 341
law 4191
subst 4190 127 6 2372 4192
subst 4188 58 17 4189 4193
mp 342 4187 4194
intro 4195
intro 4196
mp 4142 2372 2372
intro 4198
intro 4199
mp 4144 2372 4200
intro 4201
dne 4202
mp 4142 4197 4203
intro 4204
mp 1717 2372 2372
intro 4206
intro 4207
mp 4144 2372 4208
intro 4209
dne 4210
mp 1717 4205 4211
intro 4212
mp 4145 4213 2372
mp 2010 2372 4214
intro 4215
gen 4216
mp 4147 4186 4217
intro 4218
dne 4219
mp 345 2372 4220
intro 4221
gen 4222
mp 4139 4141 4223
intro 4224
dne 4225
intro 4226
intro 4227
gen 4228
gen 4229
mp 2278 4136 4230
intro 4231
= 128 183
imp 4233 89
all 4234
imp 4235 89
imp 931 4236
imp 1812 4237
all 4238
imp 2271 4239
all 4240
= 25 0
imp 4242 89
all 4243
imp 4244 89
imp 927 4245
imp 1799 4246
all 4247
ind 2271
= 70 51
imp 4250 89
all 4251
imp 4252 89
spec 1787 5 2372
mp 1640 4254 2372
subst 931 1 51 3878 2372
mp 4253 4255 4256
intro 4257
dne 4258
intro 4259
intro 4260
gen 4261
mp 4248 4249 4262
= 5 391
imp 4264 89
imp 2522 4265
imp 4266 89
imp 4267 89
all 4268
imp 4269 89
imp 3841 4270
spec 1836 5 2372
spec 4271 1 4272
mp 1812 4273 2372
= 143 386
imp 4275 89
all 4276
imp 4277 89
= 1428 386
imp 4279 89
all 4280
imp 4281 89
imp 4282 89
= 128 386
imp 4284 89
all 4285
imp 4286 89
= 1344 142
imp 4288 89
all 4289
imp 4290 89
imp 722 2489
imp 4291 4292
= 1503 17
imp 4294 89
all 4295
imp 4296 89
= 1503 5
imp 4298 89
all 4299
imp 4300 89
imp 123 4301
imp 4297 4302
all 4303
spec 140 127 2372
spec 4304 17 4305
spec 4293 183 4306
imp 1287 4291
imp 2522 4308
spec 4309 1 2372
mp 1826 4310 2372
= 1428 3075
imp 4312 89
all 4313
imp 4314 89
imp 4315 1432
imp 1432 4315
imp 4317 89
imp 4316 4318
= 59 648
imp 4320 89
all 4321
imp 4322 89
imp 4323 980
imp 455 4324
all 4325
= 59 650
imp 4327 89
all 4328
imp 4329 89
imp 4330 980
imp 371 4331
all 4332
* 648 17
= 59 4334
imp 4335 89
all 4336
imp 4337 89
imp 4338 371
imp 371 4338
imp 4340 89
imp 4339 4341
imp 4342 89
imp 4333 4343
= 59 876
imp 4345 89
all 4346
imp 4347 89
imp 4348 980
imp 371 4349
all 4350
= 59 4021
imp 4352 89
all 4353
imp 4354 89
imp 4355 371
imp 371 4355
imp 4357 89
imp 4356 4358
imp 4359 89
imp 4351 4360
all 4361
spec 2267 183 2372
spec 4362 1 4363
spec 4344 127 4364
= 1283 648
imp 4366 89
all 4367
imp 4368 89
mp 2410 2372 2372
intro 4370
intro 4371
mp 2412 2372 4372
intro 4373
dne 4374
spec 2409 1 4375
mp 455 4376 2372
mp 1633 4377 2372
subst 4330 1 142 4378 2372
mp 4369 2372 4379
intro 4380
dne 4381
intro 4382
intro 4383
gen 4384
mp 4326 4365 4385
mp 4316 2372 2372
intro 4387
intro 4388
mp 4319 4386 4389
intro 4390
dne 4391
subst 1287 5 1827 2372 2372
mp 4315 4392 4393
mp 1432 4311 4394
mp 147 4307 4395
spec 117 17 2372
mp 4287 4396 4397
mp 4278 2372 4398
intro 4399
= 183 0
imp 4401 89
imp 207 2489
imp 1287 4403
spec 1757 127 2372
spec 4404 183 4405
mp 4282 4406 2372
nz 17
law 4408
mp 4402 4407 4409
mp 4278 2372 4410
intro 4411
mp 4283 4400 4412
intro 4413
dne 4414
intro 4415
mp 1828 2372 2372
intro 4417
intro 4418
mp 1830 2372 4419
intro 4420
dne 4421
mp 1828 4416 4422
intro 4423
mp 1826 2372 2372
intro 4425
intro 4426
mp 1830 2372 4427
intro 4428
dne 4429
mp 1826 4424 4430
intro 4431
mp 1831 4432 2372
mp 4278 2372 4433
intro 4434
gen 4435
mp 1833 4274 4436
intro 4437
dne 4438
intro 4439
intro 4440
gen 4441
intro 4442
gen 4443
mp 4241 4263 4444
intro 4445
gen 4446
mp 2274 4232 4447
intro 4448
imp 2210 371
imp 371 2210
imp 4451 89
imp 4450 4452
imp 455 980
imp 371 4454
all 4455
* 127 142
= 59 4457
imp 4458 89
all 4459
imp 4460 89
imp 4461 503
imp 503 4461
imp 4463 89
imp 4462 4464
imp 4465 89
imp 4456 4466
= 59 161
imp 4468 89
all 4469
imp 4470 89
imp 4471 584
imp 584 4471
imp 4473 89
imp 4472 4474
imp 4475 89
imp 2243 4476
all 4477
spec 2255 5 2372
spec 4478 17 4479
spec 4467 1 4480
mp 2259 4481 2372
mp 4450 2372 2372
intro 4483
intro 4484
mp 4453 4482 4485
intro 4486
dne 4487
* 5 17
spec 3584 5 3585
subst 927 69 4489 4490 2372
mp 2210 4488 4491
intro 4492
mp 2260 2372 4493
= 1 436
refl 69
law 4496
subst 4495 69 4489 4490 4497
= 70 127
imp 4499 89
all 4500
imp 4501 89
= 70 163
imp 4503 89
all 4504
imp 4505 89
imp 4502 4506
spec 352 1 2372
spec 351 5 4508
spec 4507 17 4509
mp 371 4510 2372
subst 927 4489 69 4498 4511
intro 4512
mp 2261 4494 4513
intro 4514
intro 4515
gen 4516
gen 4517
gen 4518
mp 2268 4449 4519
intro 4520
* 17 51
spec 53 17 2372
= 59 163
imp 4524 89
all 4525
imp 4526 89
imp 503 1772
imp 371 4528
all 4529
imp 4530 89
imp 2228 4531
imp 4532 89
imp 4533 89
imp 97 4534
imp 4535 89
= 55 127
imp 4537 89
all 4538
imp 4539 89
imp 584 1772
imp 503 4541
all 4542
imp 4543 89
imp 4540 4544
imp 4545 89
imp 4546 89
imp 2228 4547
imp 4548 89
= 59 2078
imp 4550 89
all 4551
imp 4552 89
* 142 51
= 59 4554
imp 4555 89
all 4556
imp 4557 89
imp 4553 4558
imp 4471 4559
imp 4549 4560
= 55 142
imp 4562 89
all 4563
imp 4564 89
imp 455 1772
imp 584 4566
all 4567
imp 4568 89
imp 4565 4569
imp 4570 89
imp 4571 89
imp 4540 4572
imp 4573 89
= 59 4522
imp 4575 89
all 4576
imp 4577 89
imp 2205 4578
imp 2210 4579
imp 4574 4580
all 4581
imp 2186 584
imp 455 4583
all 4584
imp 4585 89
imp 2178 4586
imp 4587 89
imp 4588 89
imp 2182 4589
imp 4590 89
imp 2200 2210
imp 2205 4592
imp 4591 4593
all 4594
all 4595
spec 2217 1 2372
spec 2216 5 4597
spec 4596 51 4598
spec 4582 17 4599
spec 4561 1 4600
spec 2239 1 2372
spec 2238 5 4602
mp 2243 4603 2372
mp 4536 4601 4604
= 1379 70
spec 4525 17 2372
= 1 163
refl 70
law 4609
subst 4608 70 1379 3586 4610
mp 4606 4607 4611
intro 4612
mp 4527 4605 4613
mp 2247 4614 2372
subst 927 4522 17 4523 4615
intro 4616
mp 2248 2372 4617
= 70 142
imp 4619 89
all 4620
imp 4621 89
= 70 1984
imp 4623 89
all 4624
imp 4625 89
imp 4622 4626
spec 351 17 4508
spec 4627 5 4628
mp 503 4629 2372
intro 4630
mp 2249 4618 4631
intro 4632
intro 4633
gen 4634
gen 4635
gen 4636
mp 2256 4521 4637
intro 4638
spec 97 5 2372
mp 2228 2372 4640
spec 97 1 2372
mp 97 2372 4642
spec 2220 1 2372
spec 2219 51 4644
imp 584 2241
spec 4646 1 2372
mp 503 4647 2372
mp 371 4648 2372
mp 980 4645 4649
intro 4650
intro 4651
gen 4652
mp 2231 4643 4653
intro 4654
mp 2234 4641 4655
intro 4656
intro 4657
gen 4658
gen 4659
mp 2240 4639 4660
intro 4661
spec 92 5 2372
subst 931 5 1 2372 4663
intro 4664
gen 4665
gen 4666
mp 2221 4662 4667
intro 4668
imp 1415 89
* 127 599
= 59 4671
imp 4672 89
all 4673
imp 4674 89
= 59 884
imp 4676 89
all 4677
imp 4678 89
* 142 606
= 59 4680
imp 4681 89
all 4682
imp 4683 89
* 142 599
= 59 4685
imp 4686 89
all 4687
imp 4688 89
imp 4689 371
imp 4684 4690
all 4691
imp 4692 89
imp 4679 4693
imp 4694 89
imp 4695 89
imp 4675 4696
imp 4697 89
imp 4698 89
all 4699
* 282 777
= 59 4701
imp 4702 89
all 4703
imp 4704 89
imp 4705 1904
all 4706
imp 4707 89
imp 371 4708
imp 4709 89
imp 4710 89
imp 4684 4711
imp 4712 89
imp 4713 89
all 4714
imp 4715 89
* 5 142
spec 2169 4717 2372
spec 4716 3571 4718
= 70 4457
imp 4720 89
all 4721
imp 4722 89
= 341 884
imp 4724 89
all 4725
imp 4726 89
= 341 4671
imp 4728 89
all 4729
imp 4730 89
mp 4695 2372 2372
intro 4732
intro 4733
mp 4697 2372 4734
intro 4735
dne 4736
mp 4692 2372 2372
intro 4738
intro 4739
mp 4694 4737 4740
intro 4741
dne 4742
spec 4691 17 4743
= 2196 2196
spec 4729 282 2372
refl 2196
law 4747
mp 4745 4746 4748
intro 4749
mp 4731 4744 4750
= 2201 2201
spec 4725 142 2372
refl 2201
law 4754
mp 4752 4753 4755
intro 4756
mp 4727 4751 4757
* 142 282
= 341 4759
imp 4760 89
all 4761
imp 4762 89
= 70 4759
imp 4764 89
all 4765
imp 4766 89
imp 931 1432
imp 2010 4768
all 2776
spec 935 17 2372
spec 4770 5 4771
spec 4769 4457 4772
= 341 4685
imp 4774 89
all 4775
imp 4776 89
= 341 4680
imp 4778 89
all 4779
imp 4780 89
* 282 606
= 59 4782
imp 4783 89
all 4784
imp 4785 89
imp 4786 503
imp 4705 4787
= 70 4685
imp 4789 89
all 4790
imp 4791 89
all 4788
imp 4793 89
imp 4792 4794
= 70 4680
imp 4796 89
all 4797
imp 4798 89
imp 4795 89
imp 4800 89
imp 4799 4801
mp 4800 2372 2372
intro 4803
intro 4804
mp 4802 2372 4805
intro 4806
dne 4807
mp 4793 2372 2372
intro 4809
intro 4810
mp 4795 4808 4811
intro 4812
dne 4813
spec 4788 17 4814
mp 4781 4815 2372
mp 4777 4816 2372
mp 345 4773 4817
* 282 599
= 59 4819
imp 4820 89
all 4821
imp 4822 89
* 282 17
* 4824 1
= 4825 1952
imp 4826 89
all 4827
imp 4828 89
imp 927 4829
* 599 17
* 4831 1
* 599 5
= 4832 4833
imp 4834 89
all 4835
imp 4836 89
imp 927 4837
all 4838
spec 2173 127 2372
spec 4839 1 4840
spec 4830 142 4841
= 59 606
imp 4843 89
all 4844
imp 4845 89
= 59 777
imp 4847 89
all 4848
imp 4849 89
imp 4846 2186
imp 4850 4851
= 1283 599
imp 4853 89
all 4854
imp 4855 89
all 4852
imp 4857 89
imp 4856 4858
= 1283 606
imp 4860 89
all 4861
imp 4862 89
imp 4859 89
imp 4864 89
imp 4863 4865
mp 4864 2372 2372
intro 4867
intro 4868
mp 4866 2372 4869
intro 4870
dne 4871
mp 4857 2372 2372
intro 4873
intro 4874
mp 4859 4872 4875
intro 4876
dne 4877
spec 4852 1 4878
* 1984 1
= 4880 4680
imp 4881 89
all 4882
imp 4883 89
imp 4829 927
imp 1553 4885
= 282 0
imp 4887 89
imp 4837 927
imp 4888 4889
all 4890
spec 1243 127 2372
spec 4891 1 4892
spec 4886 599 4893
mp 1387 4894 2372
= 1 1984
subst 4896 341 5 2372 4192
mp 4799 2372 2372
intro 4898
intro 4899
mp 4802 2372 4900
intro 4901
dne 4902
subst 4705 5 341 4897 4903
mp 4884 4895 4904
mp 4846 4879 4905
= 4880 4685
imp 4907 89
all 4908
imp 4909 89
spec 4886 282 4893
mp 1387 4911 2372
mp 4792 2372 2372
intro 4913
intro 4914
mp 4795 4808 4915
intro 4916
dne 4917
subst 4786 5 341 4897 4918
mp 4910 4912 4919
mp 2186 4906 4920
mp 455 4842 4921
subst 4823 341 5 2372 4922
mp 4767 4818 4923
mp 4763 2372 4924
intro 4925
gen 4926
mp 930 4758 4927
intro 4928
dne 4929
mp 4723 2372 4930
intro 4931
gen 4932
mp 4700 4719 4933
intro 4934
dne 4935
mp 2210 2372 4936
intro 4937
= 1 2206
= 1058 0
subst 1634 5 0 2372 3541
spec 49 17 2372
subst 4940 0 5 4941 4942
refl 4489
law 4944
subst 4939 4489 0 4943 4945
spec 102 1 2372
subst 927 0 4489 4946 4947
mp 2210 2372 4948
intro 4949
mp 4670 4938 4950
intro 4951
dne 4952
intro 4953
intro 4954
intro 4955
gen 4956
gen 4957
gen 4958
gen 4959
gen 4960
mp 2218 4669 4961
intro 4962
* 2078 1
= 4964 161
imp 4965 89
all 4966
imp 4967 89
spec 4966 1 2372
* 2078 5
= 4970 1
* 127 70
* 142 163
= 4973 1428
refl 4972
law 4975
subst 4974 70 5 2372 4976
* 1 2206
= 1 4973
= 4973 1
* 127 1379
* 142 3571
= 4982 1
* 1 436
* 5 2078
= 4985 59
= 1428 3546
spec 66 127 2372
spec 4987 17 4988
refl 4984
law 4990
subst 4986 436 2206 4989 4991
* 1058 17
* 4717 1
* 5 1428
= 4994 4995
spec 86 1 2372
spec 85 127 4997
spec 4996 17 4998
* 341 17
* 1984 127
= 5001 1058
spec 4987 1 4988
refl 5000
law 5004
subst 5002 341 1058 5003 5005
= 1 5001
* 142 59
= 4880 5008
* 1952 1
* 282 59
= 5010 5011
all 5012
spec 86 127 2372
spec 5013 1 5014
spec 5009 17 5015
subst 5007 5000 4981 5016 5005
subst 4983 5000 4993 5006 5017
subst 4983 4993 4984 4999 5018
subst 4983 4984 4978 4992 5019
subst 4974 70 1379 3586 4976
subst 4980 4981 4978 5020 5021
subst 4979 4972 4978 5022 4976
* 2206 1
* 4457 5
= 5025 1
* 17 1058
* 127 4717
= 5028 1
* 1379 127
* 3571 1
* 5 341
= 5031 5032
spec 85 17 4997
spec 5033 127 5034
* 70 127
* 163 142
= 5037 3546
refl 5036
law 5039
subst 5038 70 1379 3586 5040
= 1 5037
* 163 1
* 127 59
= 5043 5044
all 5009
spec 86 17 2372
spec 5046 1 5047
spec 5045 127 5048
subst 5042 5036 5027 5049 5040
subst 5029 5036 5030 5041 5050
subst 5029 5030 4978 5035 5051
* 17 341
* 127 1984
= 5054 341
refl 5053
law 5056
subst 5055 341 1058 5003 5057
* 4457 1
* 127 1428
= 5059 5060
spec 5046 127 5047
spec 5061 1 5062
subst 5026 5053 5027 5058 5063
subst 5026 5027 4978 5052 5064
= 4970 64
refl 1235
law 5067
subst 5066 436 2206 4989 5068
subst 4971 5024 4978 5065 5069
subst 4971 4978 4972 5023 5070
subst 4971 4972 163 4977 5071
mp 1236 4969 5072
intro 5073
mp 4968 2372 5074
intro 5075
gen 5076
mp 926 2372 5077
intro 5078
dne 5079
intro 5080
gen 5081
gen 5082
gen 5083
mp 2174 4963 5084
intro 5085
= 25 17
imp 5087 89
all 5088
imp 5089 89
= 128 127
imp 5091 89
all 5092
imp 5093 89
imp 455 1904
all 5095
imp 5096 89
imp 371 5097
imp 5098 89
imp 5099 89
imp 584 5100
imp 5101 89
imp 5102 89
all 5103
imp 5104 89
imp 5094 5105
= 25 142
imp 5107 89
all 5108
imp 5109 89
imp 5110 2164
all 5111
spec 2167 5 2372
spec 5112 5 5113
spec 5106 1 5114
spec 107 5 2372
mp 5090 5115 5116
gen 5117
gen 5118
mp 2170 5086 5119
intro 5120
= 25 386
imp 5122 89
all 5123
imp 5124 89
imp 5125 2164
all 5126
all 5127
imp 2167 5128
all 5129
imp 4245 2164
all 5131
all 5132
ind 2167
imp 503 1843
all 5135
imp 5136 89
imp 92 5137
imp 5138 89
imp 5139 89
imp 371 5140
imp 5141 89
spec 2162 1 2372
= 70 17
imp 5144 89
all 5145
imp 5146 89
imp 503 503
imp 371 5148
all 5149
imp 5150 89
imp 5147 5151
imp 5152 89
imp 5153 89
imp 927 5154
imp 5155 89
spec 1841 5 2372
mp 4245 5157 2372
subst 1634 5 0 5158 3541
spec 1851 1 2372
subst 5156 0 5 5159 5160
mp 5142 5143 5161
intro 5162
intro 5163
gen 5164
gen 5165
mp 5133 5134 5166
imp 1233 1779
= 1869 17
imp 5169 89
all 5170
imp 5171 89
imp 5172 89
imp 510 5173
imp 5174 89
imp 580 5175
imp 5176 89
imp 5168 5177
imp 5178 89
imp 5179 89
all 5180
spec 1902 1 2372
spec 1901 5 5182
imp 2155 89
all 5184
imp 5185 89
imp 2036 89
all 5187
= 25 282
imp 5189 89
all 5190
imp 5191 89
imp 5192 2164
= 25 599
imp 5194 89
all 5195
imp 5196 89
imp 5197 2164
all 5198
spec 5199 1 2372
spec 5193 17 5200
= 7 648
imp 5202 89
all 5203
imp 5204 89
spec 355 1 2372
spec 354 127 5206
= 128 648
imp 5208 89
all 5209
imp 5210 89
imp 722 201
imp 2135 5212
= 752 17
imp 5214 89
all 5215
imp 5216 89
= 752 5
imp 5218 89
all 5219
imp 5220 89
imp 123 5221
imp 5217 5222
all 5223
spec 140 208 2372
spec 5224 17 5225
spec 5213 386 5226
mp 5176 2372 2372
intro 5228
intro 5229
mp 5178 2372 5230
intro 5231
dne 5232
= 0 17
imp 5234 89
= 2 127
imp 5236 89
all 5237
imp 5238 89
= 0 1
imp 5240 89
imp 5241 332
imp 112 5242
spec 225 0 2372
spec 5243 17 5244
spec 112 17 2372
mp 5239 5245 5246
refl 0
law 5248
subst 206 0 17 2372 5249
mp 1233 2372 5250
intro 5251
mp 5235 5247 5252
mp 580 5233 5253
mp 510 2372 2372
intro 5255
intro 5256
mp 5174 5254 5257
intro 5258
dne 5259
mp 510 5227 5260
mp 5211 5261 2372
mp 5205 5207 5262
mp 451 5201 5263
imp 2186 2020
all 5265
imp 5266 89
imp 584 5267
imp 5268 89
imp 5269 89
imp 455 5270
imp 5271 89
imp 5272 89
all 5273
imp 5274 89
spec 5273 1 2372
= 17 127
imp 1509 5277
+ 1283 127
= 5279 142
imp 5280 89
all 5281
imp 5282 89
imp 5283 89
imp 2077 5284
imp 5285 89
imp 2790 5286
imp 5287 89
imp 5278 5288
imp 5289 89
imp 2186 371
imp 584 5291
all 5292
imp 5293 89
imp 455 5294
imp 5295 89
imp 5296 89
imp 503 5297
imp 5298 89
imp 5299 5272
imp 5290 5300
= 5 142
imp 4887 5302
= 319 599
imp 5304 89
all 5305
imp 5306 89
+ 1554 17
= 5308 282
imp 5309 89
all 5310
imp 5311 89
imp 5312 89
imp 770 5313
imp 5314 89
imp 5307 5315
imp 5316 89
imp 5303 5317
imp 5318 89
imp 4846 371
imp 503 5320
all 5321
imp 5322 89
imp 2186 5323
imp 5324 89
imp 5325 89
imp 371 5326
imp 5327 89
imp 4846 5291
all 5329
imp 5330 89
imp 455 5331
imp 5332 89
imp 5333 89
imp 2186 5334
imp 5335 89
imp 5328 5336
imp 5319 5337
all 5338
= 599 0
imp 5340 2130
= 319 606
imp 5342 89
all 5343
imp 5344 89
* 606 1
+ 5346 17
= 5347 127
imp 5348 89
all 5349
imp 5350 89
imp 5351 89
imp 1011 5352
imp 5353 89
imp 5345 5354
imp 5355 89
imp 5341 5356
imp 5357 89
imp 4850 371
imp 503 5359
all 5360
imp 5361 89
imp 4846 5362
imp 5363 89
imp 5364 89
imp 371 5365
imp 5366 89
imp 4850 1913
all 5368
imp 5369 89
imp 503 5370
imp 5371 89
imp 5372 89
imp 4846 5373
imp 5374 89
imp 5367 5375
imp 5358 5376
all 5377
all 5378
spec 2160 127 2372
spec 5379 17 5380
spec 5339 5 5381
spec 5301 1 5382
mp 2147 5383 2372
mp 2036 5384 2372
mp 2155 5276 5385
intro 5386
mp 5275 2372 5387
intro 5388
gen 5389
mp 5188 5264 5390
intro 5391
dne 5392
mp 5186 2372 5393
intro 5394
gen 5395
mp 5181 5183 5396
intro 5397
dne 5398
mp 2164 2372 5399
intro 5400
subst 5156 0 5 4941 5160
mp 5142 5143 5402
intro 5403
mp 2164 2372 5404
intro 5405
mp 4670 5401 5406
intro 5407
dne 5408
intro 5409
gen 5410
gen 5411
intro 5412
gen 5413
mp 5130 5167 5414
mp 2168 5121 5415
intro 5416
imp 455 5291
all 5418
imp 5419 89
imp 455 5420
imp 5421 89
imp 5422 89
imp 584 5423
imp 5424 89
imp 5425 5272
imp 2186 1904
all 5427
imp 5428 89
imp 371 5429
imp 5430 89
imp 5431 89
imp 455 5432
imp 5433 89
imp 503 5291
all 5435
imp 5436 89
imp 455 5437
imp 5438 89
imp 5439 89
imp 371 5440
imp 5441 89
imp 5434 5442
all 5443
spec 1924 17 2372
spec 5444 127 5445
spec 5426 1 5446
+ 142 1283
= 1962 5448
imp 5449 89
all 5450
imp 5451 89
imp 5452 89
all 5453
imp 5454 89
+ 142 4833
+ 282 1554
= 5456 5457
imp 5458 89
all 5459
imp 5460 89
imp 5461 89
all 5462
imp 5463 89
imp 5299 5425
imp 5464 5465
* 606 5
+ 282 5467
+ 127 5346
= 5468 5469
imp 5470 89
all 5471
imp 5472 89
imp 5473 89
all 5474
imp 5475 89
imp 455 5320
all 5477
imp 5478 89
imp 2186 5479
imp 5480 89
imp 5481 89
imp 584 5482
imp 5483 89
imp 5484 5328
imp 5476 5485
all 5486
* 777 5
+ 142 5488
* 777 1
+ 127 5490
= 5489 5491
imp 5492 89
all 5493
imp 5494 89
imp 5495 89
all 5496
imp 5497 89
imp 584 5359
all 5499
imp 5500 89
imp 4846 5501
imp 5502 89
imp 5503 89
imp 503 5504
imp 5505 89
imp 5506 5367
imp 5498 5507
all 5508
all 5509
spec 2041 127 2372
spec 5510 5 5511
spec 5487 17 5512
spec 5466 1 5513
imp 1509 1867
+ 1283 5
= 5516 142
imp 5517 89
all 5518
imp 5519 89
imp 5520 89
imp 2087 5521
imp 5522 89
imp 2790 5523
imp 5524 89
imp 5515 5525
imp 5526 89
+ 17 4833
= 5528 5457
imp 5529 89
all 5530
imp 5531 89
imp 5532 89
all 5533
imp 5534 89
imp 5527 5535
imp 1415 2364
= 1887 282
imp 5538 89
all 5539
imp 5540 89
imp 5541 89
imp 466 5542
imp 5543 89
imp 328 5544
imp 5545 89
imp 5537 5546
imp 5547 89
+ 599 341
= 1940 5549
imp 5550 89
all 5551
imp 5552 89
imp 5553 89
all 5554
imp 5555 89
imp 5548 5556
all 5557
spec 2128 17 2372
spec 5558 127 5559
spec 5536 5 5560
mp 2147 5561 2372
mp 5455 5514 5562
mp 2036 5563 2372
mp 2028 5447 5564
intro 5565
intro 5566
gen 5567
gen 5568
gen 5569
gen 5570
mp 2161 5417 5571
intro 5572
imp 1233 206
+ 163 1
= 5575 142
imp 5576 89
imp 2046 5577
imp 5578 89
imp 5579 89
all 5580
imp 5581 89
imp 580 5582
imp 5583 89
imp 5574 5584
imp 5585 89
imp 5586 89
all 5587
= 1853 282
imp 5589 89
imp 510 5590
imp 5591 89
imp 5592 89
all 5593
imp 5594 89
imp 328 5595
imp 5596 89
imp 2064 5597
imp 5598 89
imp 5599 89
all 5600
imp 5601 89
spec 2072 17 2372
spec 5602 5 5603
+ 282 1428
= 1985 5605
imp 5606 89
all 5607
imp 5608 89
imp 5609 89
all 5610
imp 5611 89
spec 5610 1 2372
+ 5 70
* 17 0
+ 127 5615
= 5614 5616
spec 2120 0 2372
= 1940 1
+ 163 17
= 5620 1
* 127 0
+ 142 5622
= 1 5623
= 5623 1
+ 127 0
add0 127
law 5627
= 5623 143
mul0 17
law 5630
refl 5616
law 5632
subst 5629 5615 0 5631 5633
subst 5625 5626 127 5628 5634
subst 5624 5616 127 5635 5633
= 5 127
imp 1233 5637
+ 341 17
= 5639 142
imp 5640 89
all 5641
imp 5642 89
imp 5643 89
imp 827 5644
imp 5645 89
imp 580 5646
imp 5647 89
imp 5638 5648
imp 5649 89
= 162 282
imp 5651 89
imp 2087 5652
imp 5653 89
imp 5654 89
all 5655
imp 5656 89
imp 447 5657
imp 5658 89
imp 1641 5659
imp 5660 89
imp 1350 2364
+ 1428 5
= 5663 282
imp 5664 89
all 5665
imp 5666 89
imp 5667 89
imp 2046 5668
imp 5669 89
imp 447 5670
imp 5671 89
imp 5662 5672
imp 5673 89
imp 5674 5576
imp 5661 5675
= 7 599
imp 5677 89
all 5678
imp 5679 89
+ 4824 1
= 5681 599
imp 5682 89
imp 5680 5683
imp 5684 89
imp 5685 89
all 5686
imp 5687 89
imp 2790 5688
imp 5689 89
imp 1572 5690
imp 5691 89
imp 1509 2407
= 5516 599
imp 5694 89
all 5695
imp 5696 89
imp 5697 89
imp 2087 5698
imp 5699 89
imp 2790 5700
imp 5701 89
imp 5693 5702
imp 5703 89
imp 5704 2089
imp 5692 5705
all 5706
= 2047 606
imp 5708 89
imp 2046 5709
imp 5710 89
imp 5711 89
all 5712
imp 5713 89
imp 580 5714
imp 5715 89
imp 1417 5716
imp 5717 89
= 1 599
imp 1233 5719
= 1869 606
imp 5721 89
all 5722
imp 5723 89
imp 5724 89
imp 510 5725
imp 5726 89
imp 580 5727
imp 5728 89
imp 5720 5729
imp 5730 89
= 1853 599
imp 5731 5732
imp 5718 5733
all 5734
all 5735
spec 2116 127 2372
spec 5736 17 5737
spec 5707 1 5738
spec 5676 5 5739
mp 5586 5740 2372
mp 5650 5741 2372
subst 5621 127 5616 5636 5742
+ 1379 5
= 1 5620
= 5620 42
refl 1887
law 5747
subst 5746 70 1379 3586 5748
subst 5745 1887 5744 5749 5748
+ 5 1379
spec 3511 1379 3512
= 1940 25
refl 5614
law 5754
subst 5753 70 1379 3586 5755
subst 5619 5751 5744 5752 5756
subst 5619 5744 1887 5750 5757
subst 5619 1887 5616 5743 5758
mp 5617 5618 5759
intro 5760
mp 2122 5613 5761
intro 5762
mp 5612 2372 5763
intro 5764
gen 5765
mp 5588 5604 5766
intro 5767
dne 5768
intro 5769
gen 5770
gen 5771
gen 5772
mp 2129 5573 5773
intro 5774
+ 2078 1
= 5776 282
imp 5777 89
imp 2087 5778
imp 5779 89
imp 5780 89
all 5781
imp 5782 89
imp 447 5783
imp 5784 89
imp 1351 5785
imp 5786 89
imp 5674 2051
imp 5787 5788
imp 447 5789
imp 5704 2092
imp 5692 5791
imp 2790 5792
all 5793
imp 5732 89
imp 510 5795
imp 5796 89
imp 5731 5797
imp 5718 5798
imp 580 5799
all 5800
all 5801
spec 2110 127 2372
spec 5802 17 5803
spec 5794 5 5804
spec 5790 1 5805
mp 580 5806 5253
mp 2058 5807 2372
mp 1880 5808 2372
mp 1854 2372 2372
intro 5810
intro 5811
mp 1856 5809 5812
intro 5813
dne 5814
mp 1854 2372 5815
intro 5816
= 532 1
mp 1868 2372 2372
intro 5819
intro 5820
mp 1879 2372 5821
intro 5822
dne 5823
mp 1233 5824 2372
spec 3 1 2372
= 532 13
= 436 1
* 0 5
spec 49 5 2372
= 436 1379
subst 5831 17 0 2372 4497
subst 5828 5829 0 5830 5832
refl 1853
law 5834
subst 5827 69 0 5833 5835
subst 5818 2 1 5826 5836
subst 5818 1 127 5825 5837
mp 1854 2372 5838
intro 5839
mp 1234 5817 5840
intro 5841
dne 5842
intro 5843
intro 5844
gen 5845
gen 5846
gen 5847
gen 5848
mp 2117 5775 5849
intro 5850
mp 2055 2372 2372
intro 5852
intro 5853
mp 2057 2372 5854
intro 5855
dne 5856
mp 580 5857 2372
= 532 142
imp 5859 89
imp 2135 5860
imp 5861 89
= 2136 282
imp 5863 89
all 5864
imp 5865 89
imp 5866 89
imp 2135 5867
imp 5868 89
imp 2077 5864
imp 5870 89
* 282 142
+ 5872 1
= 5873 599
imp 5874 89
imp 5680 5875
imp 5876 89
imp 2130 89
imp 2609 5878
+ 2078 5
= 5880 282
imp 5881 89
imp 598 5882
imp 5883 89
= 752 599
imp 5885 89
all 5886
imp 5887 89
+ 5872 17
= 5889 599
imp 5890 89
imp 5888 5891
imp 5892 89
+ 1952 1
= 5894 599
imp 5895 89
imp 5680 5896
imp 5897 89
= 142 5
imp 5899 2094
imp 5900 89
imp 5898 5901
imp 5893 5902
= 649 606
imp 5904 89
all 5905
imp 5906 89
* 599 282
+ 5908 127
= 5909 606
imp 5910 89
imp 5907 5911
imp 5912 89
= 7 606
imp 5914 89
all 5915
imp 5916 89
+ 4833 1
= 5918 606
imp 5919 89
imp 5917 5920
imp 5921 89
= 282 5
imp 2609 89
imp 5923 5924
imp 5925 89
imp 5922 5926
imp 5913 5927
all 5928
= 752 777
imp 5930 89
all 5931
imp 5932 89
* 606 599
+ 5934 17
= 5935 777
imp 5936 89
imp 5933 5937
imp 5938 89
= 7 777
imp 5940 89
all 5941
imp 5942 89
+ 5467 1
= 5944 777
imp 5945 89
imp 5943 5946
imp 5947 89
= 599 5
imp 5949 2094
imp 5950 89
imp 5948 5951
imp 5939 5952
all 5953
all 5954
= 752 810
imp 5956 89
all 5957
imp 5958 89
* 777 127
+ 5960 17
= 5961 810
imp 5962 89
imp 5959 5963
imp 5964 89
= 7 810
imp 5966 89
all 5967
imp 5968 89
+ 5488 1
= 5970 810
imp 5971 89
imp 5969 5972
imp 5973 89
imp 5974 2096
imp 5965 5975
all 5976
all 5977
all 5978
= 2079 1249
imp 5980 89
imp 2077 5981
imp 5982 89
= 2088 1249
imp 5984 89
imp 2087 5985
imp 5986 89
imp 5987 2096
imp 5983 5988
all 5989
all 5990
all 5991
all 5992
spec 2103 282 2372
spec 5993 142 5994
spec 5979 127 5995
spec 5955 5 5996
spec 5929 1 5997
spec 5903 17 5998
mp 5884 5999 2372
mp 5871 6000 2372
mp 2130 2372 2372
intro 6002
intro 6003
mp 5879 6001 6004
intro 6005
dne 6006
subst 5877 5 17 6007 2372
intro 6008
mp 2077 2372 2372
mp 5863 6010 2372
intro 6011
mp 5871 6009 6012
mp 2083 2372 6013
intro 6014
gen 6015
mp 5865 2372 6016
intro 6017
dne 6018
intro 6019
mp 5866 2372 2372
intro 6021
intro 6022
mp 5868 2372 6023
intro 6024
dne 6025
mp 5866 6020 6026
intro 6027
mp 2135 2372 2372
intro 6029
intro 6030
mp 5868 2372 6031
intro 6032
dne 6033
mp 2135 6028 6034
intro 6035
imp 1350 5302
imp 447 5869
imp 6038 89
imp 6037 6039
mp 6038 2372 2372
intro 6041
intro 6042
mp 6040 2372 6043
intro 6044
dne 6045
mp 447 6046 2372
mp 5869 6036 6047
intro 6048
mp 2048 2372 2372
intro 6050
intro 6051
mp 2050 2372 6052
intro 6053
dne 6054
mp 2048 6049 6055
intro 6056
mp 2046 2372 2372
intro 6058
intro 6059
mp 2050 2372 6060
intro 6061
dne 6062
mp 2046 6057 6063
intro 6064
mp 2051 6065 2372
mp 5862 2372 6066
intro 6067
gen 6068
mp 2053 5858 6069
intro 6070
dne 6071
intro 6072
intro 6073
intro 6074
gen 6075
gen 6076
gen 6077
gen 6078
mp 2111 5851 6079
intro 6080
= 282 208
imp 6082 89
all 6083
spec 425 142 2372
= 319 386
imp 6086 89
all 6087
imp 6088 89
= 319 648
imp 6090 89
all 6091
imp 6092 89
imp 2493 332
imp 6093 6094
spec 2745 183 2746
spec 6095 142 6096
imp 112 323
spec 190 0 2372
spec 6098 17 6099
mp 5239 6100 5246
mp 6089 6097 6101
intro 6010
intro 6103
mp 2082 2372 6104
intro 6105
dne 6106
mp 2077 6102 6107
mp 2790 6085 6108
= 142 17
imp 1610 89
imp 6110 6111
imp 6112 89
= 649 6
imp 6114 89
all 6115
imp 6116 89
* 208 142
+ 6118 127
= 6119 599
imp 6120 89
imp 6117 6121
imp 6122 89
* 208 17
+ 6124 5
= 6125 599
imp 6126 89
imp 188 6127
imp 6128 89
= 128 282
imp 6130 89
all 6131
imp 6132 89
= 1344 127
imp 6134 89
all 6135
imp 6136 89
= 8 599
imp 6138 89
all 6139
imp 6140 89
= 282 1
imp 6141 6142
imp 4301 6143
spec 229 142 2372
spec 6144 17 6145
= 752 183
imp 6147 89
all 6148
imp 6149 89
* 6 127
+ 6151 17
= 6152 606
+ 58 142
= 6154 606
imp 6155 451
imp 6153 6156
imp 6150 6157
= 649 386
imp 6159 89
all 6160
imp 6161 89
+ 1674 127
= 6163 777
+ 1827 282
= 6165 777
imp 6166 219
imp 6164 6167
imp 6162 6168
all 6169
= 2496 648
imp 6171 89
all 6172
imp 6173 89
+ 3075 142
= 6175 810
= 674 810
imp 6177 219
imp 6176 6178
imp 6174 6179
all 6180
all 6181
= 656 1249
= 659 1249
imp 6184 219
imp 6183 6185
imp 654 6186
all 6187
all 6188
all 6189
= 656 1511
= 659 1511
imp 6192 219
imp 6191 6193
imp 654 6194
all 6195
all 6196
all 6197
all 6198
spec 668 599 2372
spec 6199 1 6200
spec 6190 5 6201
spec 6182 127 6202
spec 6170 17 6203
spec 6158 142 6204
mp 188 6205 2372
mp 6126 6206 2372
mp 6120 6207 2372
mp 6137 6146 6208
= 2496 183
imp 6210 89
all 6211
imp 6212 89
* 6 282
+ 6214 142
= 6215 606
+ 58 17
= 6217 606
imp 6218 6141
imp 6216 6219
imp 6213 6220
= 2584 386
imp 6222 89
all 6223
imp 6224 89
+ 1674 282
= 6226 777
+ 1827 127
= 6228 777
imp 6229 219
imp 6227 6230
imp 6225 6231
all 6232
+ 1296 1
= 6234 648
imp 6235 89
all 6236
imp 6237 89
+ 3075 599
= 6239 810
imp 6240 6178
imp 6238 6241
all 6242
all 6243
spec 6190 127 6201
spec 6244 5 6245
spec 6233 142 6246
spec 6221 17 6247
mp 6117 6248 2372
mp 6120 6249 2372
mp 6126 6250 2372
mp 6133 6209 6251
mp 6110 2372 6252
+ 6118 5
= 6119 6254
= 3443 42
imp 6256 6110
= 3643 13
imp 6258 5923
all 6259
spec 46 127 2372
spec 6260 5 6261
spec 6257 6118 6262
= 6215 1
= 606 1
= 6152 6217
refl 142
law 6267
subst 2407 142 17 6252 6268
refl 6125
law 6270
subst 6266 17 142 6269 6271
= 1 6152
subst 6273 6125 599 2372 6271
subst 6265 6125 6254 6272 6274
subst 6264 599 6254 6275 2372
mp 6255 6263 6276
mp 1610 6253 6277
intro 6278
intro 6279
mp 6126 2372 2372
intro 6281
intro 6282
mp 6128 2372 6283
intro 6284
dne 6285
mp 6126 6280 6286
intro 6287
mp 188 2372 2372
intro 6289
intro 6290
mp 6128 2372 6291
intro 6292
dne 6293
mp 188 6288 6294
intro 6295
+ 1058 17
= 6297 606
imp 6298 89
imp 5221 6299
imp 6300 89
subst 6301 282 208 2372 2372
mp 6129 6296 6302
intro 6303
mp 6120 2372 2372
intro 6305
intro 6306
mp 6122 2372 6307
intro 6308
dne 6309
mp 6120 6304 6310
intro 6311
mp 6117 2372 2372
intro 6313
intro 6314
mp 6122 2372 6315
intro 6316
dne 6317
mp 6117 6312 6318
intro 6319
+ 3575 142
= 6321 606
imp 6322 89
imp 2504 6323
imp 6324 89
subst 6325 282 208 2372 2372
mp 6123 6320 6326
mp 6113 2372 6327
intro 6328
gen 6329
mp 6084 6109 6330
intro 6331
dne 6332
intro 6333
intro 6334
gen 6335
gen 6336
gen 6337
gen 6338
gen 6339
gen 6340
mp 2104 6081 6341
intro 6342
= 1853 142
imp 6344 89
imp 510 6345
imp 6346 89
imp 6347 89
all 6348
imp 6349 89
imp 6350 89
all 6351
imp 6352 89
imp 332 6353
spec 1865 5 2372
spec 6354 1 6355
spec 5243 1 5244
spec 112 1 2372
mp 112 6357 6358
subst 206 0 1 2372 5249
mp 206 2372 6360
intro 6361
mp 5241 6359 6362
mp 332 6356 6363
imp 5588 89
imp 1350 206
imp 2092 89
all 6367
imp 6368 89
imp 447 6369
imp 6370 89
imp 6366 6371
imp 6372 89
imp 6373 89
all 6374
imp 6375 89
spec 6374 5 2372
imp 2051 5787
imp 2092 5692
all 6379
imp 5797 5718
all 6381
all 6382
spec 2062 127 2372
spec 6383 17 6384
spec 6380 5 6385
spec 6378 1 6386
mp 1857 6387 2372
mp 2058 6377 6388
intro 6389
mp 6376 2372 6390
intro 6391
gen 6392
mp 1859 2372 6393
intro 6394
dne 6395
mp 6365 2372 6396
intro 6397
gen 6398
mp 1862 6364 6399
intro 6400
dne 6401
mp 2071 2372 6402
intro 6403
imp 206 1468
* 5 0
+ 6406 1
= 6407 17
imp 6408 89
imp 466 6409
imp 6410 89
imp 6411 89
all 6412
imp 6413 89
imp 332 6414
imp 6415 89
imp 6405 6416
imp 6417 89
spec 2069 0 2372
intro 5249
mp 6405 2372 6420
imp 332 5241
spec 204 0 2372
spec 6422 1 6423
mp 332 6424 2372
subst 1779 1 0 2372 3880
mp 5240 6425 6426
intro 6427
dne 6428
intro 6429
mp 6415 6421 6430
intro 6431
mp 6418 6419 6432
intro 6433
mp 2071 2372 6434
intro 6435
mp 207 6404 6436
intro 6437
dne 6438
gen 6439
gen 6440
mp 2073 6343 6441
intro 6442
spec 6422 17 6423
= 319 183
imp 6445 89
all 6446
imp 6447 89
imp 201 332
imp 6448 6449
spec 2745 208 2746
spec 6450 17 6451
spec 6098 1 6099
mp 112 6453 6358
mp 323 6452 6454
mp 1856 2372 5257
intro 6456
dne 6457
mp 510 6455 6458
mp 580 6444 6459
subst 1867 17 0 2372 4030
mp 5234 6460 6461
intro 6462
dne 6463
intro 6464
mp 1417 2372 6465
spec 2052 1 2372
mp 1857 6467 2372
intro 6468
intro 6469
mp 2055 6466 6470
intro 6471
intro 6472
gen 6473
gen 6474
gen 6475
gen 6476
mp 2063 6443 6477
intro 6478
+ 127 69
+ 0 70
= 6480 6481
imp 6482 89
all 6483
imp 6484 89
imp 6485 89
all 6486
imp 6487 89
spec 1950 1 2372
spec 1949 5 6489
+ 142 69
= 6491 6481
imp 6492 89
all 6493
imp 6494 89
imp 6495 89
all 6496
imp 6497 89
+ 142 70
= 6480 6499
imp 6500 89
all 6501
imp 6502 89
imp 6503 89
all 6504
imp 6505 89
+ 142 163
+ 282 341
= 6507 6508
imp 6509 89
all 6510
imp 6511 89
imp 6512 89
all 6513
imp 6514 89
+ 282 163
+ 17 341
= 6516 6517
imp 6518 89
all 6519
imp 6520 89
imp 6521 89
all 6522
imp 6523 89
= 6507 6517
imp 6525 89
all 6526
imp 6527 89
imp 6528 89
all 6529
imp 6530 89
imp 6524 6531
imp 6515 6532
+ 282 1984
= 6534 1995
imp 6535 89
all 6536
imp 6537 89
imp 6538 89
all 6539
imp 6540 89
= 6534 1986
imp 6542 89
all 6543
imp 6544 89
imp 6545 89
all 6546
imp 6547 89
imp 1993 6548
imp 6541 6549
all 6550
spec 1982 1 2372
spec 1981 5 6552
spec 6551 17 6553
spec 6533 0 6554
+ 127 70
= 6491 6556
imp 6557 89
all 6558
imp 6559 89
imp 6560 89
all 6561
imp 6562 89
= 1940 6508
imp 6564 89
all 6565
imp 6566 89
imp 6567 89
all 6568
imp 6569 89
imp 6524 6570
spec 2005 1 2372
spec 2004 17 6572
spec 6571 5 6573
= 70 282
imp 6575 89
all 6576
imp 6577 89
+ 282 4833
+ 17 1554
= 6579 6580
imp 6581 89
all 6582
imp 6583 89
imp 6584 89
all 6585
imp 6586 89
imp 6587 6524
imp 6578 6588
= 341 599
imp 6590 89
all 6591
imp 6592 89
+ 127 5467
+ 17 5346
= 6594 6595
imp 6596 89
all 6597
imp 6598 89
imp 6599 89
all 6600
imp 6601 89
imp 6602 1993
imp 6593 6603
all 6604
spec 2015 1 2372
spec 2014 127 6606
spec 6605 17 6607
spec 6589 5 6608
mp 2025 2372 2372
intro 6610
intro 6611
mp 2027 2372 6612
intro 6613
dne 6614
mp 584 2372 2372
intro 6616
intro 6617
mp 2024 6615 6618
intro 6619
dne 6620
mp 584 6609 6621
mp 1961 6622 2372
mp 6563 6574 6623
mp 6506 6555 6624
spec 2018 1 2372
spec 2017 17 6626
mp 503 2372 2372
intro 6628
intro 6629
mp 2027 2372 6630
intro 6631
dne 6632
mp 503 6627 6633
mp 6498 6625 6634
mp 6488 6490 6635
mp 371 2372 6636
mp 584 2372 6621
imp 2186 503
imp 455 6639
all 6640
imp 6641 89
imp 6578 6642
imp 6643 89
imp 6644 89
imp 4622 6645
mp 6644 2372 2372
intro 6647
intro 6648
mp 6646 2372 6649
intro 6650
dne 6651
mp 6641 2372 2372
intro 6653
intro 6654
mp 6643 6652 6655
intro 6656
dne 6657
spec 6640 1 6658
+ 282 69
= 6660 6481
imp 6661 89
all 6662
imp 6663 89
imp 6664 89
all 6665
imp 6666 89
spec 1949 127 6489
= 6660 6499
imp 6669 89
all 6670
imp 6671 89
imp 6672 89
all 6673
imp 6674 89
+ 599 163
= 6676 6508
imp 6677 89
all 6678
imp 6679 89
imp 6680 89
all 6681
imp 6682 89
= 6676 6517
imp 6684 89
all 6685
imp 6686 89
imp 6687 89
all 6688
imp 6689 89
imp 6524 6690
imp 6683 6691
+ 606 1984
= 6693 1995
imp 6694 89
all 6695
imp 6696 89
imp 6697 89
all 6698
imp 6699 89
= 6693 1986
imp 6701 89
all 6702
imp 6703 89
imp 6704 89
all 6705
imp 6706 89
imp 1993 6707
imp 6700 6708
all 6709
spec 1981 127 6552
spec 6710 17 6711
spec 6692 0 6712
+ 282 70
= 6491 6714
imp 6715 89
all 6716
imp 6717 89
imp 6718 89
all 6719
imp 6720 89
spec 6571 127 6573
= 70 599
imp 6723 89
all 6724
imp 6725 89
= 5468 6595
imp 6727 89
all 6728
imp 6729 89
imp 6730 89
all 6731
imp 6732 89
imp 6733 6524
imp 6726 6734
= 341 606
imp 6736 89
all 6737
imp 6738 89
+ 127 5488
+ 17 5490
= 6740 6741
imp 6742 89
all 6743
imp 6744 89
imp 6745 89
all 6746
imp 6747 89
imp 6748 1993
imp 6739 6749
all 6750
spec 2014 142 6606
spec 6751 17 6752
spec 6735 127 6753
mp 455 6754 2372
+ 142 1554
= 6579 6756
imp 6757 89
all 6758
imp 6759 89
imp 6760 89
all 6761
imp 6762 89
+ 599 5467
= 6764 6595
imp 6765 89
all 6766
imp 6767 89
imp 6768 89
all 6769
imp 6770 89
+ 17 5467
+ 599 5346
= 6772 6773
imp 6774 89
all 6775
imp 6776 89
imp 6777 89
all 6778
imp 6779 89
imp 6771 6780
+ 17 5488
= 6782 5491
imp 6783 89
all 6784
imp 6785 89
imp 6786 89
all 6787
imp 6788 89
imp 6748 6789
all 6790
spec 2005 142 2372
spec 6791 127 6792
spec 6781 17 6793
mp 6763 6794 2372
mp 5464 6755 6795
mp 6721 6722 6796
mp 6675 6713 6797
mp 503 6627 2372
mp 6498 6798 6799
mp 6667 6668 6800
mp 584 6659 6801
mp 455 6802 2372
intro 6803
intro 6804
gen 6805
mp 2030 6638 6806
intro 6807
mp 2033 6637 6808
intro 6809
intro 6810
intro 6811
gen 6812
gen 6813
gen 6814
gen 6815
mp 2042 6479 6816
intro 6817
+ 0 1428
= 1985 6819
imp 6820 89
all 6821
imp 6822 89
imp 6823 89
all 6824
imp 6825 89
+ 17 5622
= 6827 1941
imp 6828 89
all 6829
imp 6830 89
spec 6824 0 2372
+ 5 5615
= 6833 6481
spec 6829 1 2372
= 6827 1
= 163 1
+ 0 163
= 1 6838
= 6838 1
+ 0 1379
spec 3 1379 2372
= 6838 2
refl 6481
law 6844
subst 6843 70 1379 3586 6845
subst 6840 6841 1379 6842 6846
subst 6839 6481 1379 6847 6845
subst 6837 1379 6481 6848 3586
subst 4608 70 5 2372 4610
subst 2093 70 6481 6849 6850
= 6827 25
refl 6833
law 6853
subst 6852 5615 0 5631 6854
subst 6836 3517 5 3522 6855
subst 6836 5 6481 6851 6856
mp 6834 6835 6857
intro 6858
mp 6831 6832 6859
intro 6860
mp 6826 2372 6861
intro 6862
gen 6863
mp 926 2372 6864
intro 6865
dne 6866
intro 6867
gen 6868
gen 6869
mp 2019 6818 6870
intro 6871
+ 127 1554
= 5456 6873
imp 6874 89
all 6875
imp 6876 89
imp 6877 89
all 6878
imp 6879 89
+ 142 5346
= 5468 6881
imp 6882 89
all 6883
imp 6884 89
imp 6885 89
all 6886
imp 6887 89
+ 599 5488
+ 282 5490
= 6889 6890
imp 6891 89
all 6892
imp 6893 89
imp 6894 89
all 6895
imp 6896 89
* 606 436
+ 282 6898
= 6899 6881
imp 6900 89
all 6901
imp 6902 89
spec 6895 69 2372
* 599 69
+ 142 6905
* 599 70
+ 127 6907
= 6906 6908
spec 6901 70 2372
= 6899 1
* 4831 5
+ 142 6912
* 606 127
* 6914 17
+ 282 6915
= 6916 1
+ 282 4831
= 6918 1
= 5456 1
+ 127 4832
* 6914 5
+ 142 6922
= 6923 1
* 17 599
* 1 6925
+ 6926 127
* 606 163
+ 142 6928
= 1 6929
= 6929 1
+ 127 6926
spec 3444 6926 3445
= 6929 143
= 6928 1
* 599 1379
* 606 3571
= 6937 1
* 1 4831
* 5 6914
= 6940 59
* 1 606
= 5346 6942
spec 66 599 2372
spec 6943 17 6944
refl 6939
law 6946
subst 6941 4831 6925 6945 6947
* 1 599
* 6949 17
* 845 1
* 5 5346
= 6951 6952
spec 85 599 4997
spec 6953 17 6954
* 1554 17
* 5467 127
= 6957 1058
spec 6943 1 6944
refl 6956
law 6960
subst 6958 1554 6949 6959 6961
= 1 6957
* 5467 1
* 606 59
= 6964 6965
* 5488 1
* 777 59
= 6967 6968
all 6969
spec 86 599 2372
spec 6970 1 6971
spec 6966 17 6972
subst 6963 6956 6936 6973 6961
subst 6938 6956 6950 6962 6974
subst 6938 6950 6939 6955 6975
subst 6938 6939 6926 6948 6976
= 6928 5346
refl 6907
law 6979
subst 6978 70 1379 3586 6980
subst 6935 6936 6926 6977 6981
refl 6908
law 6983
subst 6934 6907 6926 6982 6984
subst 6931 6932 6927 6933 6985
subst 6930 6908 6927 6986 6984
= 6923 143
= 6922 1
* 6925 1
* 127 606
* 6991 5
= 6992 1
* 17 6949
* 127 845
= 6995 1
* 1379 599
spec 5033 599 5034
* 70 599
* 163 606
= 7000 6942
refl 6999
law 7002
subst 7001 70 1379 3586 7003
= 1 7000
spec 5045 599 5048
subst 7005 6999 6994 7006 7003
subst 6996 6999 6997 7004 7007
subst 6996 6997 6926 6998 7008
* 17 1554
* 127 5467
= 7011 341
refl 7010
law 7013
subst 7012 1554 6949 6959 7014
* 6991 1
* 127 5346
= 7016 7017
spec 5046 599 5047
spec 7018 1 7019
subst 6993 7010 6994 7015 7020
subst 6993 6994 6926 7009 7021
= 6922 64
refl 4832
law 7024
subst 7023 4831 6925 6945 7025
subst 6989 6990 6926 7022 7026
refl 6921
law 7028
subst 6988 4832 6926 7027 7029
subst 6924 6932 6927 6933 7030
subst 6924 6927 6908 6987 7031
+ 142 64
= 5456 7033
= 1 6914
refl 4831
law 7036
subst 7035 4831 282 2372 7037
refl 1954
law 7039
subst 7034 282 4831 7038 7040
subst 6920 6921 6908 7032 7041
subst 6919 1954 6908 7042 2372
+ 282 1379
= 6916 7044
refl 6913
law 7046
subst 7045 4831 282 2372 7047
subst 6917 1953 6908 7043 7048
* 5 6925
+ 7050 142
= 1 6916
+ 142 7050
spec 3644 7050 3645
= 6916 1344
= 6915 1
* 6925 5
* 6991 17
= 7058 1
* 17 937
* 17 606
* 127 7061
= 7062 1
* 4489 599
= 5024 5053
all 5045
spec 86 5 2372
spec 7066 17 7067
spec 7065 599 7068
* 69 599
* 436 606
= 7071 6942
refl 7070
law 7073
subst 7072 69 4489 4490 7074
= 1 7071
= 1235 4972
spec 5046 5 5047
spec 7077 599 7078
subst 7076 7070 7060 7079 7074
subst 7063 7070 7064 7075 7080
subst 7063 7064 7050 7069 7081
* 17 4833
* 606 17
* 127 7084
= 7085 341
spec 6943 5 6944
refl 7083
law 7088
subst 7086 4833 937 7087 7089
spec 7018 5 7019
subst 7059 7083 7060 7090 7091
subst 7059 7060 7050 7082 7092
= 6915 1379
refl 6912
law 7095
subst 7094 4831 6925 6945 7096
subst 7056 7057 7050 7093 7097
subst 7055 6912 7050 7098 7047
subst 6917 7053 7051 7054 7099
subst 7052 6913 7051 7100 7047
= 6899 1344
= 6898 1
* 599 4489
* 606 2206
= 7105 1
* 5 4831
* 17 6914
= 7108 70
refl 7107
law 7110
subst 7109 4831 6925 6945 7111
* 937 17
* 7061 1
* 17 5346
= 7114 7115
spec 7066 599 7067
spec 7116 17 7117
* 4833 17
* 7084 127
= 7120 1058
refl 7119
law 7122
subst 7121 4833 937 7087 7123
= 1 7120
* 7084 1
* 606 70
= 7126 7127
spec 6970 5 6971
spec 7128 17 7129
subst 7125 7119 7104 7130 7123
subst 7106 7119 7113 7124 7131
subst 7106 7113 7107 7118 7132
subst 7106 7107 7050 7112 7133
= 6898 5346
refl 6905
law 7136
subst 7135 69 4489 4490 7137
subst 7103 7104 7050 7134 7138
refl 6906
law 7140
subst 7102 6905 7050 7139 7141
subst 6911 7053 7051 7054 7142
subst 6911 7051 6913 7101 7143
subst 6911 6913 6908 7049 7144
mp 6909 6910 7145
intro 7146
mp 6903 6904 7147
intro 7148
mp 6897 2372 7149
intro 7150
gen 7151
mp 1957 2372 7152
intro 7153
dne 7154
mp 6888 2372 7155
intro 7156
gen 7157
mp 1960 2372 7158
intro 7159
dne 7160
mp 6880 2372 7161
intro 7162
gen 7163
mp 2009 2372 7164
intro 7165
dne 7166
intro 7167
intro 7168
gen 7169
gen 7170
gen 7171
gen 7172
mp 2016 6872 7173
intro 7174
spec 5462 1 2372
= 1986 1985
spec 5450 5 2372
+ 142 4824
= 1 7179
refl 1985
law 7181
subst 7180 1985 1986 2372 7182
mp 7177 7178 7183
intro 7184
mp 5452 7176 7185
intro 7186
mp 5464 2372 7187
intro 7188
gen 7189
mp 1989 2372 7190
intro 7191
dne 7192
mp 5455 2372 7193
intro 7194
gen 7195
mp 1992 2372 7196
intro 7197
dne 7198
intro 7199
gen 7200
gen 7201
gen 7202
mp 2006 7175 7203
intro 7204
= 6579 6873
imp 7206 89
all 7207
imp 7208 89
imp 7209 89
all 7210
imp 7211 89
= 6764 6881
imp 7213 89
all 7214
imp 7215 89
imp 7216 89
all 7217
imp 7218 89
+ 606 5488
= 7220 6890
imp 7221 89
all 7222
imp 7223 89
imp 7224 89
all 7225
imp 7226 89
* 810 5
+ 777 7228
* 810 1
+ 599 7230
= 7229 7231
imp 7232 89
all 7233
imp 7234 89
imp 7235 89
all 7236
imp 7237 89
* 777 148
+ 606 7239
= 7240 6890
imp 7241 89
all 7242
imp 7243 89
spec 7236 150 2372
* 606 150
+ 599 7246
* 606 25
+ 142 7248
= 7247 7249
spec 7242 25 2372
= 7240 1
+ 599 6914
+ 7253 5467
* 777 142
+ 606 7255
* 777 17
+ 7256 7257
= 7258 1
+ 282 7084
+ 7260 5467
+ 599 5960
+ 7262 7257
= 7263 1
+ 5468 7084
+ 599 7257
+ 7266 5960
= 7267 1
+ 6881 7084
+ 282 5488
+ 7270 5960
= 7271 1
+ 7061 142
+ 6942 7273
* 777 150
+ 282 7275
= 1 7276
= 7276 1
+ 6942 7061
+ 142 7279
* 127 777
+ 1012 7281
+ 282 7282
= 7283 1
+ 142 7061
+ 6942 7285
+ 282 7281
+ 1012 7287
+ 1012 1
= 7288 7289
spec 3644 7061 3645
refl 7286
law 7292
subst 7290 7285 7273 7291 7293
+ 282 7289
+ 1012 1344
= 7295 7296
+ 599 8
+ 5 1503
= 7298 7299
all 7300
spec 34 142 2372
spec 7301 6942 7302
spec 7297 7061 7303
subst 7284 7286 7274 7294 7304
= 7276 1344
= 7275 1
* 606 42
* 777 3418
= 7309 1
+ 5346 7084
+ 5488 5960
= 7312 1
+ 6942 7084
+ 1012 5960
= 7315 7289
* 1 777
= 5490 7317
spec 66 606 2372
spec 7318 17 7319
refl 7314
law 7321
subst 7316 7084 7061 7320 7322
+ 1 5960
= 7312 7324
spec 7318 1 7319
refl 7311
law 7327
subst 7325 5346 6942 7326 7328
subst 7313 7314 7279 7323 7329
* 777 8
+ 5488 5490
= 7331 7332
* 810 8
+ 7228 7230
= 7334 7335
all 7336
spec 74 606 2372
spec 7337 1 7338
spec 7333 17 7339
subst 7310 7311 7279 7330 7340
= 7275 5490
+ 1 127
= 128 7343
spec 15 17 2372
spec 7344 1 7345
refl 7248
law 7347
subst 7342 25 42 7346 7348
subst 7307 7308 7279 7341 7349
refl 7249
law 7351
subst 7306 7248 7279 7350 7352
subst 7278 7280 7274 7305 7353
subst 7277 7249 7274 7354 7352
+ 6942 142
+ 7356 7061
+ 1012 282
+ 7358 7281
= 7359 1
+ 7358 1
= 7361 7296
* 17 810
+ 7363 5
+ 7364 1
+ 7363 8
= 7365 7366
all 7367
spec 23 6942 2372
spec 7368 142 7369
spec 7362 7061 7370
subst 7360 7286 7274 7294 7371
+ 7356 7084
+ 7358 5960
= 7374 7361
refl 7373
law 7376
subst 7375 7084 7061 7320 7377
= 7271 7324
= 7270 1
+ 142 6942
spec 3644 6942 3645
= 7270 1344
refl 6881
law 7384
subst 7383 5346 6942 7326 7385
subst 7380 7381 7356 7382 7386
refl 7269
law 7388
subst 7379 6881 7356 7387 7389
subst 7272 7373 7357 7378 7390
subst 7272 7357 7274 7372 7391
subst 7272 7274 7249 7355 7392
= 7267 7324
refl 7265
law 7395
subst 7394 5468 6881 2372 7396
subst 7268 7269 7249 7393 7397
+ 7061 282
+ 845 7399
= 1 7267
+ 845 282
+ 7402 7061
* 17 777
+ 7404 599
+ 7405 7281
= 7406 1
+ 282 7061
+ 845 7408
+ 599 7281
+ 7404 7410
+ 7404 1
= 7411 7412
+ 1 599
= 1503 7414
spec 15 282 2372
spec 7415 7061 7416
refl 7409
law 7418
subst 7413 7408 7399 7417 7419
+ 7405 1
+ 7404 1503
= 7421 7422
* 127 810
+ 7424 5
+ 7425 1
+ 7424 8
= 7426 7427
all 7428
spec 23 845 2372
spec 7429 282 7430
spec 7423 7061 7431
subst 7407 7409 7400 7420 7432
+ 7402 7084
+ 7405 5960
= 7435 7421
refl 7434
law 7437
subst 7436 7084 7061 7320 7438
= 7266 1
+ 282 845
spec 7415 845 7416
= 7266 1503
spec 7318 5 7319
refl 5468
law 7445
subst 7443 5467 845 7444 7446
subst 7440 7441 7402 7442 7447
subst 7394 5468 7402 7448 7396
subst 7268 7434 7403 7439 7449
subst 7268 7403 7400 7433 7450
subst 7401 7265 7400 7451 7396
+ 7399 845
+ 7281 599
+ 7454 7404
= 7455 1
+ 7061 7402
+ 7281 7412
+ 7281 1
+ 7404 7459
= 7458 7460
* 142 810
+ 7462 8
+ 7462 1
+ 5 7464
= 7463 7465
all 7466
spec 34 7061 2372
spec 7467 845 7468
spec 7461 282 7469
+ 7061 7441
+ 599 7404
+ 7281 7472
= 7473 7459
refl 7471
law 7475
subst 7474 7441 7402 7442 7476
+ 7454 1
+ 7281 1503
= 7478 7479
+ 7462 5
+ 7481 1
= 7482 7463
all 7483
spec 23 7061 2372
spec 7484 282 7485
spec 7480 845 7486
subst 7456 7471 7457 7477 7487
subst 7456 7457 7400 7470 7488
+ 7399 5467
+ 7454 7257
= 7491 7478
refl 7490
law 7493
subst 7492 5467 845 7444 7494
+ 1 7257
= 7263 7496
= 7262 1
= 7262 1503
refl 7260
law 7500
subst 7499 7084 7061 7320 7501
subst 7498 7408 7399 7417 7502
refl 7261
law 7504
subst 7497 7260 7399 7503 7505
subst 7264 7490 7453 7495 7506
subst 7264 7453 7400 7489 7507
subst 7264 7400 7265 7452 7508
subst 7264 7265 7249 7398 7509
= 7258 7496
refl 7254
law 7512
subst 7511 7253 7260 2372 7513
subst 7259 7261 7249 7510 7514
+ 6991 599
+ 845 7516
= 1 7258
+ 7516 845
* 142 777
+ 7520 606
+ 7521 7404
= 7522 1
+ 845 599
+ 6991 7524
+ 7520 7412
+ 7520 1
+ 7404 7527
= 7526 7528
* 282 810
+ 7530 8
+ 7530 1
+ 5 7532
= 7531 7533
all 7534
spec 34 6991 2372
spec 7535 845 7536
spec 7529 599 7537
+ 599 845
+ 6991 7539
+ 606 7404
+ 7520 7541
= 7542 7527
+ 606 1
+ 1 606
= 7544 7545
spec 15 599 2372
spec 7546 845 7547
refl 7540
law 7549
subst 7543 7539 7524 7548 7550
+ 7521 1
+ 7520 7544
= 7552 7553
+ 7530 5
+ 7555 1
= 7556 7531
all 7557
spec 23 6991 2372
spec 7558 599 7559
spec 7554 845 7560
subst 7523 7540 7525 7551 7561
subst 7523 7525 7517 7538 7562
+ 7516 5467
+ 7521 7257
= 7565 7552
refl 7564
law 7567
subst 7566 5467 845 7444 7568
= 7256 1
+ 599 6991
spec 7546 6991 7547
= 7256 7544
spec 7318 127 7319
refl 7253
law 7575
subst 7573 6914 6991 7574 7576
subst 7570 7571 7516 7572 7577
subst 7511 7253 7516 7578 7513
subst 7259 7564 7519 7569 7579
subst 7259 7519 7517 7563 7580
subst 7518 7254 7517 7581 7513
+ 845 6991
+ 599 7583
+ 7404 7520
+ 606 7585
= 7586 1
+ 845 7571
+ 606 7520
+ 7404 7589
= 7590 7412
refl 7588
law 7592
subst 7591 7571 7516 7572 7593
+ 606 7412
+ 7404 7544
= 7595 7596
+ 777 8
+ 777 1
+ 5 7599
= 7598 7600
all 7601
spec 34 599 2372
spec 7602 845 7603
spec 7597 6991 7604
subst 7587 7588 7517 7594 7605
= 7240 7544
= 7239 1
* 606 3418
* 777 3423
= 7610 1
+ 5467 6914
+ 7257 7255
= 7613 1
+ 845 6914
+ 7404 7255
= 7616 7412
refl 7615
law 7618
subst 7617 6914 6991 7574 7619
+ 1 7255
= 7613 7621
refl 7612
law 7623
subst 7622 5467 845 7444 7624
subst 7614 7615 7583 7620 7625
* 777 25
+ 7257 5490
= 7627 7628
spec 7337 5 7338
spec 7629 127 7630
subst 7611 7612 7583 7626 7631
= 7239 5490
refl 7246
law 7634
subst 7633 150 3418 3479 7635
subst 7608 7609 7583 7632 7636
refl 7247
law 7638
subst 7607 7246 7583 7637 7639
subst 7252 7584 7517 7606 7640
subst 7252 7517 7254 7582 7641
subst 7252 7254 7249 7515 7642
mp 7250 7251 7643
intro 7644
mp 7244 7245 7645
intro 7646
mp 7238 2372 7647
intro 7648
gen 7649
mp 6884 2372 7650
intro 7651
dne 7652
mp 7227 2372 7653
intro 7654
gen 7655
mp 6887 2372 7656
intro 7657
dne 7658
mp 7219 2372 7659
intro 7660
gen 7661
mp 1957 2372 7662
intro 7663
dne 7664
mp 7212 2372 7665
intro 7666
gen 7667
mp 1960 2372 7668
intro 7669
dne 7670
intro 7671
intro 7672
gen 7673
gen 7674
gen 7675
gen 7676
mp 1983 7205 7677
intro 7678
+ 127 161
= 1428 7680
imp 7681 89
all 7682
imp 7683 89
= 1428 161
imp 7685 89
all 7686
imp 7687 89
= 1283 3594
imp 7689 89
all 7690
imp 7691 89
= 1283 142
imp 7693 89
all 7694
imp 7695 89
imp 7692 7696
imp 1287 7697
= 1554 18
imp 7699 89
all 7700
imp 7701 89
imp 7702 2780
imp 1597 7703
all 7704
spec 1938 127 2372
spec 7705 17 7706
spec 7698 163 7707
= 163 163
spec 7686 5 2372
refl 163
law 7711
mp 7709 7710 7712
intro 7713
mp 7688 7708 7714
= 341 1940
spec 7682 1 2372
= 1 7680
refl 1940
law 7719
subst 7718 1940 1941 2372 7720
+ 0 1984
= 1 7722
= 7722 1
+ 0 1058
spec 3 1058 2372
= 7722 2
refl 1941
law 7728
subst 7727 341 1058 5003 7729
subst 7724 7725 1058 7726 7730
subst 7723 1941 1058 7731 7729
subst 4188 1058 1941 7732 5003
subst 4188 1941 1940 7721 7733
mp 7716 7717 7734
intro 7735
mp 7684 7715 7736
mp 2010 2372 7737
intro 7738
gen 7739
mp 1944 2372 7740
intro 7741
dne 7742
mp 345 2372 7743
intro 7744
gen 7745
mp 1947 2372 7746
intro 7747
dne 7748
intro 7749
gen 7750
gen 7751
mp 1951 7679 7752
intro 7753
+ 5 17
= 341 7755
imp 7756 89
all 7757
imp 7758 89
= 1428 18
imp 7760 89
all 7761
imp 7762 89
imp 7763 1432
imp 2443 7764
= 1283 18
imp 7766 89
all 7767
imp 7768 89
imp 7769 1287
imp 1391 7770
all 7771
spec 1933 17 2372
spec 7772 1 7773
spec 7765 5 7774
mp 931 7775 2372
spec 3511 1 3512
subst 1432 8 13 7777 2372
mp 7759 7776 7778
intro 7779
intro 7780
gen 7781
gen 7782
gen 7783
mp 1939 7754 7784
intro 7785
+ 127 17
= 1428 7787
imp 7788 89
all 7789
= 1283 127
imp 7791 89
all 7792
imp 7793 89
+ 142 127
+ 7795 1
= 7796 142
imp 7797 89
all 7798
imp 7799 89
spec 102 142 2372
subst 1597 0 17 6461 7801
intro 7802
= 128 0
imp 7804 89
all 7805
imp 7806 89
spec 1841 17 2372
+ 127 142
+ 7809 1
+ 0 142
= 7810 7811
imp 7812 89
all 7813
imp 7814 89
+ 0 5
= 3653 7816
imp 7817 89
all 7818
imp 7819 89
= 143 0
imp 7821 89
all 7822
imp 7823 89
imp 7820 7824
+ 562 1
= 7826 18
imp 7827 89
all 7828
imp 7829 89
= 1344 17
imp 7831 89
all 7832
imp 7833 89
imp 7830 7834
all 7835
spec 181 17 2372
spec 7836 0 7837
spec 7825 127 7838
= 7796 7811
imp 7840 89
all 7841
imp 7842 89
= 7810 7795
imp 7844 89
all 7845
imp 7846 89
+ 142 282
+ 7848 1
+ 282 142
= 7849 7850
imp 7851 89
all 7852
imp 7853 89
+ 7850 1
= 7855 5
imp 7856 89
all 7857
imp 7858 89
= 7849 5
imp 7860 89
all 7861
imp 7862 89
imp 7859 7863
imp 7854 7864
+ 0 127
+ 282 599
+ 7867 1
= 7868 17
imp 7869 89
all 7870
imp 7871 89
= 7868 5
imp 7873 89
all 7874
imp 7875 89
imp 123 7876
imp 7872 7877
all 7878
+ 17 127
spec 140 7880 2372
spec 7879 7787 7881
spec 7865 7866 7882
= 7880 7787
= 7809 1
imp 7885 7863
spec 125 7880 2372
spec 7886 7787 7887
= 1 7795
spec 3444 17 3445
refl 7787
law 7891
subst 7889 7787 7880 7890 7892
mp 7884 7888 7893
mp 7847 7883 7894
= 143 7811
imp 7896 89
all 7897
imp 7898 89
= 7855 282
imp 7900 89
all 7901
imp 7902 89
imp 2489 7859
imp 7903 7904
+ 599 282
+ 7906 1
= 7907 17
imp 7908 89
all 7909
imp 7910 89
= 7907 5
imp 7912 89
all 7913
imp 7914 89
imp 123 7915
imp 7911 7916
all 7917
spec 140 7787 2372
spec 7918 127 7919
spec 7905 7866 7920
mp 7800 7921 2372
= 127 7866
imp 4020 2489
spec 125 127 2372
spec 7924 7866 7925
= 1 7811
spec 3 127 2372
refl 7866
law 7929
subst 7927 7866 127 7928 7930
mp 7923 7926 7931
mp 7899 7922 7932
mp 7843 7895 7933
mp 7815 7839 7934
mp 7807 7808 7935
mp 1233 7803 7936
intro 7937
= 5894 142
imp 7939 89
all 7940
imp 7941 89
= 7796 1952
imp 7943 89
all 7944
imp 7945 89
= 7855 4831
imp 7947 89
all 7948
imp 7949 89
+ 4831 1
= 7951 5
imp 7952 89
all 7953
imp 7954 89
imp 7955 7859
imp 7950 7956
spec 7918 1428 7919
spec 7957 127 7958
= 7787 1428
= 7795 1
imp 7961 7859
spec 125 7787 2372
spec 7962 1428 7963
= 1 1952
refl 1428
law 7966
subst 7965 1428 7787 2372 7967
mp 7960 7964 7968
mp 7946 7959 7969
= 5681 142
imp 7971 89
all 7972
imp 7973 89
= 5894 4824
imp 7975 89
all 7976
imp 7977 89
* 599 127
= 7951 7979
imp 7980 89
all 7981
imp 7982 89
+ 7979 1
= 7984 5
imp 7985 89
all 7986
imp 7987 89
imp 7988 7955
imp 7983 7989
+ 6914 1
= 7991 17
imp 7992 89
all 7993
imp 7994 89
= 7991 5
imp 7996 89
all 7997
imp 7998 89
imp 123 7999
imp 7995 8000
all 8001
spec 140 1428 2372
spec 8002 1984 8003
spec 7990 127 8004
= 1344 282
imp 8006 89
all 8007
imp 8008 89
= 1503 599
imp 8010 89
all 8011
imp 8012 89
= 7951 4833
imp 8014 89
all 8015
imp 8016 89
imp 123 8017
imp 8013 8018
= 7544 606
imp 8020 89
all 8021
imp 8022 89
+ 7084 1
= 8024 5467
imp 8025 89
all 8026
imp 8027 89
imp 123 8028
imp 8023 8029
all 8030
= 7599 127
imp 8032 89
all 8033
imp 8034 89
+ 7257 1
= 8036 163
imp 8037 89
all 8038
imp 8039 89
imp 123 8040
imp 8035 8041
all 8042
all 8043
spec 172 142 2372
spec 8044 142 8045
spec 8031 1 8046
spec 8019 5 8047
spec 107 142 2372
mp 8009 8048 8049
imp 375 367
spec 221 5 2372
spec 8051 1 8052
mp 215 8053 2372
mp 219 8050 8054
mp 7978 8005 8055
= 1984 127
= 4824 1
imp 8058 7988
spec 125 1984 2372
spec 8059 127 8060
mp 8057 8061 2372
mp 7974 8056 8062
mp 7942 7970 8063
mp 7800 7938 8064
mp 7794 2372 8065
intro 8066
= 1554 142
imp 8068 89
all 8069
imp 8070 89
spec 8069 1 2372
= 5448 7795
+ 1 4833
= 8074 3443
= 4833 142
imp 8075 8076
+ 1 7084
= 8078 13
= 7084 5
imp 8079 8080
all 8081
spec 46 1283 2372
spec 8082 127 8083
spec 8077 142 8084
= 6579 1
+ 4824 1283
+ 7979 4833
= 8088 1
* 282 25
* 599 150
= 8091 1
= 8091 1554
refl 8090
law 8094
subst 8093 25 5 2372 8095
subst 8092 1952 7795 2372 8096
= 1 8091
* 599 128
+ 7979 1554
= 8099 8100
* 606 8
+ 5467 5346
= 8102 8103
all 8104
spec 74 282 2372
spec 8105 17 8106
spec 8101 1 8107
subst 8098 8090 8087 8108 8095
subst 8089 8090 7795 8097 8109
= 6579 8074
= 1 7979
refl 4824
law 8113
subst 8112 4824 142 2372 8114
refl 5448
law 8116
subst 8111 142 4824 8115 8117
subst 8086 8087 7795 8110 8118
mp 8073 8085 8119
mp 7791 8072 8120
intro 8121
mp 8071 2372 8122
intro 8123
gen 8124
mp 122 2372 8125
intro 8126
dne 8127
mp 7794 2372 8128
intro 8129
mp 215 8067 8130
intro 8131
dne 8132
mp 7794 2372 8133
intro 8134
gen 8135
mp 7790 2372 8136
intro 8137
dne 8138
mp 2443 2372 8139
intro 8140
gen 8141
mp 344 2372 8142
intro 8143
dne 8144
intro 8145
intro 8146
gen 8147
gen 8148
gen 8149
mp 1934 7786 8150
intro 8151
mp 1909 2372 2372
intro 8153
intro 8154
mp 1911 2372 8155
intro 8156
dne 8157
mp 371 2372 2372
intro 8159
intro 8160
mp 1908 8158 8161
intro 8162
dne 8163
mp 371 2372 8164
mp 1911 2372 6630
intro 8166
dne 8167
mp 503 2372 8168
imp 584 503
imp 455 8170
all 8171
imp 8172 89
imp 4502 8173
imp 8174 89
imp 8175 89
imp 4622 8176
mp 8175 2372 2372
intro 8178
intro 8179
mp 8177 2372 8180
intro 8181
dne 8182
mp 8172 2372 2372
intro 8184
intro 8185
mp 8174 8183 8186
intro 8187
dne 8188
spec 8171 1 8189
mp 584 8190 2372
mp 503 8191 2372
intro 8192
intro 8193
gen 8194
mp 1915 8169 8195
intro 8196
mp 1918 8165 8197
intro 8198
intro 8199
gen 8200
gen 8201
gen 8202
mp 1925 8152 8203
intro 8204
imp 1880 89
all 8206
imp 8207 89
imp 5674 89
all 8209
imp 8210 89
spec 8209 1 2372
imp 2051 5674
imp 2092 5704
all 8214
imp 5797 5731
all 8216
all 8217
spec 1884 127 2372
spec 8218 17 8219
spec 8215 5 8220
spec 8213 1 8221
mp 1857 8222 2372
mp 1880 8212 8223
intro 8224
mp 8211 2372 8225
intro 8226
gen 8227
mp 1859 2372 8228
intro 8229
dne 8230
mp 8208 2372 8231
intro 8232
gen 8233
mp 1862 6364 8234
intro 8235
dne 8236
mp 1901 2372 8237
intro 8238
= 5 5
imp 206 8240
+ 59 17
= 8242 17
imp 8243 89
all 8244
imp 8245 89
imp 8246 89
imp 201 8247
imp 8248 89
imp 332 8249
imp 8250 89
imp 8241 8251
imp 8252 89
spec 1899 5 2372
intro 3541
mp 8241 2372 8255
mp 8250 8256 6430
intro 8257
mp 8253 8254 8258
intro 8259
mp 1901 2372 8260
intro 8261
mp 207 8239 8262
intro 8263
dne 8264
gen 8265
gen 8266
mp 1903 8205 8267
intro 8268
mp 1868 2372 6465
mp 510 2372 6458
spec 1871 5 2372
mp 1856 2372 5812
intro 8273
dne 8274
mp 1854 8272 8275
intro 8276
mp 1873 8271 8277
intro 8278
intro 8279
mp 1877 8270 8280
intro 8281
intro 8282
gen 8283
gen 8284
gen 8285
gen 8286
mp 1885 8269 8287
intro 8288
spec 425 1 2372
mp 332 8290 2372
imp 5582 89
all 8292
imp 8293 89
imp 5595 89
all 8295
imp 8296 89
subst 1634 5 208 2372 3541
= 7 183
imp 8299 89
all 8300
imp 8301 89
+ 1827 5
= 8303 142
imp 8304 89
all 8305
imp 8306 89
imp 8307 89
imp 8302 8308
imp 8309 89
imp 8310 89
all 8311
spec 403 1 2372
spec 402 17 8313
+ 3075 1
= 8315 282
imp 8316 89
imp 5205 8317
imp 8318 89
imp 8319 89
all 8320
imp 8321 89
imp 8322 89
all 8323
imp 8324 89
= 7 650
imp 8326 89
all 8327
imp 8328 89
+ 655 1
= 8330 599
imp 8331 89
imp 8329 8332
imp 8333 89
imp 8334 89
all 8335
imp 8336 89
imp 8337 89
all 8338
imp 8339 89
spec 8338 1 2372
imp 673 8305
imp 8342 89
spec 8320 5 2372
mp 673 2372 2372
mp 8304 8345 2372
intro 8346
mp 8343 8344 8347
intro 8348
mp 8322 8341 8349
intro 8350
mp 8340 2372 8351
intro 8352
gen 8353
mp 8306 2372 8354
intro 8355
dne 8356
intro 8357
mp 8307 2372 2372
intro 8359
intro 8360
mp 8309 2372 8361
intro 8362
dne 8363
mp 8307 8358 8364
intro 8365
mp 8302 2372 2372
intro 8367
intro 8368
mp 8309 2372 8369
intro 8370
dne 8371
mp 8302 8366 8372
intro 8373
mp 8310 8374 2372
mp 8325 2372 8375
intro 8376
gen 8377
mp 8312 8314 8378
intro 8379
dne 8380
subst 8297 208 5 8298 8381
mp 8294 2372 8382
intro 8383
gen 8384
mp 211 8291 8385
intro 8386
dne 8387
intro 8388
gen 8389
gen 8390
mp 1866 8289 8391
intro 8392
mp 102 2372 4947
spec 92 1 2372
mp 92 2372 8395
intro 2372
intro 8397
gen 8398
mp 1845 8396 8399
intro 8400
mp 1848 8394 8401
intro 8402
gen 8403
mp 1852 8393 8404
intro 8405
spec 229 1 2372
spec 228 0 8407
mp 1840 8408 2372
mp 112 8409 6358
intro 8410
gen 8411
mp 1842 8406 8412
intro 8413
imp 3895 89
= 127 658
imp 8416 89
imp 2542 8417
imp 8418 89
imp 8419 89
all 8420
imp 8421 89
s 4021
= 7 8423
imp 8424 89
all 8425
imp 8426 89
* 1 8423
+ 8428 5
= 127 8429
imp 8430 89
all 8431
imp 8432 89
imp 8433 89
imp 8427 8434
imp 8435 89
imp 8436 89
all 8437
= 282 274
imp 8439 89
all 8440
imp 8441 89
imp 8442 89
imp 272 8443
imp 8444 89
imp 8445 89
all 8446
imp 8447 89
all 8448
spec 423 5 2372
spec 8449 1 8450
spec 421 127 8451
= 142 4007
imp 8453 89
imp 2670 8454
imp 8455 89
imp 8456 89
all 8457
imp 8458 89
spec 8457 1 2372
= 142 255
imp 8461 89
all 8462
imp 8463 89
imp 8464 89
imp 253 8465
imp 8466 89
= 599 274
imp 8468 89
all 8469
imp 8470 89
imp 8471 89
imp 272 8472
imp 8473 89
= 599 1681
imp 8475 89
all 8476
imp 8477 89
imp 8478 89
imp 1680 8479
imp 8480 89
imp 8474 8481
imp 1180 8482
all 8483
all 8484
= 184 1185
imp 8486 89
all 8487
imp 8488 89
+ 1190 17
= 142 8490
imp 8491 89
all 8492
imp 8493 89
imp 8494 89
imp 8489 8495
imp 8496 89
imp 8497 89
imp 8485 8498
imp 8499 89
imp 8500 89
imp 8467 8501
imp 8502 89
imp 8503 89
all 8504
imp 8505 89
spec 2540 17 2372
* 51 17
s 8508
= 247 8509
imp 8510 89
all 8511
imp 8512 89
* 1 8509
+ 8514 51
= 127 8515
imp 8516 89
all 8517
imp 8518 89
imp 8519 89
imp 8513 8520
imp 8521 89
* 286 142
s 8523
= 1676 8524
imp 8525 89
all 8526
imp 8527 89
* 1 8524
+ 8529 1674
= 282 8530
imp 8531 89
all 8532
imp 8533 89
imp 8534 89
imp 8528 8535
imp 8536 89
imp 834 8537
imp 1011 8538
all 8539
all 8540
imp 8541 8437
imp 8542 89
imp 8543 89
imp 8522 8544
imp 8545 89
spec 8504 5 2372
mp 8522 2372 2372
= 752 2619
imp 8549 89
all 8550
imp 8551 89
= 7 471
imp 8553 89
all 8554
imp 8555 89
* 1 471
+ 8557 5
= 599 8558
imp 8559 89
all 8560
imp 8561 89
imp 8562 89
imp 8556 8563
imp 8564 89
+ 3076 1
* 4155 282
s 8567
= 8566 8568
imp 8569 89
all 8570
imp 8571 89
* 1 8568
+ 8573 3075
= 599 8574
imp 8575 89
all 8576
imp 8577 89
imp 8578 89
imp 8572 8579
imp 8580 89
imp 8565 8581
imp 8552 8582
* 286 599
s 8584
= 1676 8585
imp 8586 89
all 8587
imp 8588 89
* 1 8585
+ 8590 1674
= 606 8591
imp 8592 89
all 8593
imp 8594 89
imp 8595 89
imp 8589 8596
imp 8597 89
imp 615 8598
imp 3975 8599
all 8600
spec 8601 5 2372
spec 8583 1 8602
= 7544 1296
imp 8604 89
all 8605
imp 8606 89
= 7599 5
imp 8608 89
all 8609
imp 8610 89
imp 8611 5221
imp 5933 8612
= 649 17
imp 8614 89
all 8615
imp 8616 89
imp 123 2493
imp 8617 8618
all 8619
spec 140 6 2372
spec 8620 599 8621
spec 8613 876 8622
mp 1011 8623 2372
spec 117 599 2372
mp 8607 8624 8625
mp 3786 8603 8626
mp 834 8627 2372
intro 8628
intro 8629
gen 8630
gen 8631
mp 8541 2372 8632
mp 8436 8633 2372
intro 8634
mp 8543 8548 8635
intro 8636
mp 8546 8547 8637
intro 8638
mp 8506 8507 8639
intro 8640
mp 2542 2372 8641
+ 1032 1
* 3790 17
s 8644
= 8643 8645
imp 8646 89
all 8647
imp 8648 89
* 1 8645
+ 8650 1031
= 127 8651
imp 8652 89
all 8653
imp 8654 89
imp 8655 89
imp 8649 8656
imp 8657 89
= 649 8645
imp 8659 89
all 8660
imp 8661 89
+ 8650 142
= 127 8663
imp 8664 89
all 8665
imp 8666 89
imp 8667 89
imp 8662 8668
imp 8669 89
* 3903 127
s 8671
= 2496 8672
imp 8673 89
all 8674
imp 8675 89
* 1 8672
+ 8677 282
= 142 8678
imp 8679 89
all 8680
imp 8681 89
imp 8682 89
imp 8676 8683
imp 8684 89
= 7 8672
imp 8686 89
all 8687
imp 8688 89
+ 8677 5
= 142 8690
imp 8691 89
all 8692
imp 8693 89
imp 8694 89
imp 8689 8695
imp 8696 89
imp 8697 4020
imp 8685 8698
* 3979 142
s 8700
= 184 8701
imp 8702 89
all 8703
imp 8704 89
* 1 8701
+ 8706 17
= 282 8707
imp 8708 89
all 8709
imp 8710 89
imp 8711 89
imp 8705 8712
imp 8713 89
= 7 8701
imp 8715 89
all 8716
imp 8717 89
+ 8706 5
= 282 8719
imp 8720 89
all 8721
imp 8722 89
imp 8723 89
imp 8718 8724
imp 8725 89
imp 8726 119
imp 8714 8727
all 8728
= 184 471
imp 8730 89
all 8731
imp 8732 89
+ 8557 17
= 599 8734
imp 8735 89
all 8736
imp 8737 89
imp 8738 89
imp 8733 8739
imp 8740 89
imp 8565 119
imp 8741 8742
all 8743
all 8744
= 606 549
imp 8746 89
all 8747
imp 8748 89
imp 8749 89
imp 547 8750
imp 8751 89
= 606 704
imp 8753 89
all 8754
imp 8755 89
imp 8756 89
imp 703 8757
imp 8758 89
imp 8759 119
imp 8752 8760
all 8761
all 8762
all 8763
spec 717 17 2372
spec 8764 5 8765
spec 8745 648 8766
spec 8729 127 8767
spec 8699 658 8768
mp 8670 8769 2372
= 2496 650
imp 8771 89
all 8772
imp 8773 89
= 2584 876
imp 8775 89
all 8776
imp 8777 89
* 876 127
s 8779
= 7 8780
imp 8781 89
all 8782
imp 8783 89
* 1 8780
+ 8785 5
= 142 8786
imp 8787 89
all 8788
imp 8789 89
imp 8790 89
imp 8784 8791
imp 8792 89
+ 1185 1
= 8794 8672
imp 8795 89
all 8796
imp 8797 89
+ 8677 1184
= 142 8799
imp 8800 89
all 8801
imp 8802 89
imp 8803 89
imp 8798 8804
imp 8805 89
imp 8793 8806
imp 8778 8807
imp 3786 8538
all 8809
spec 8810 142 2372
spec 8808 1 8811
spec 107 648 2372
mp 8774 8812 8813
mp 8436 8814 2372
mp 8658 8770 8815
mp 8416 8642 8816
intro 8817
mp 8419 8460 8818
intro 8819
mp 8459 2372 8820
intro 8821
gen 8822
mp 8438 8452 8823
intro 8824
dne 8825
intro 8826
mp 995 2372 2372
intro 8828
intro 8829
mp 1802 2372 8830
intro 8831
dne 8832
mp 995 8827 8833
intro 8834
mp 1720 2372 2372
intro 8836
intro 8837
mp 1802 2372 8838
intro 8839
dne 8840
mp 1720 8835 8841
intro 8842
mp 1803 2372 2372
intro 8844
intro 8845
mp 1805 2372 8846
intro 8847
dne 8848
mp 1803 8843 8849
intro 8850
mp 262 2372 2372
intro 8852
intro 8853
mp 1805 2372 8854
intro 8855
dne 8856
mp 262 8851 8857
intro 8858
mp 1806 8859 2372
mp 8422 2372 8860
intro 8861
gen 8862
mp 1808 2372 8863
intro 8864
dne 8865
mp 8415 2372 8866
intro 8867
gen 8868
mp 1811 2372 8869
intro 8870
dne 8871
intro 8872
gen 8873
gen 8874
mp 1837 8414 8875
intro 8876
= 5 51
= 17 51
= 649 8509
imp 8880 89
all 8881
imp 8882 89
+ 8514 142
= 127 8884
imp 8885 89
all 8886
imp 8887 89
imp 8888 89
imp 8883 8889
imp 8890 89
= 7 8509
imp 8892 89
all 8893
imp 8894 89
+ 8514 5
= 127 8896
imp 8897 89
all 8898
imp 8899 89
imp 8900 89
imp 8895 8901
imp 8902 89
imp 8903 2609
imp 8891 8904
* 51 127
s 8906
= 184 8907
imp 8908 89
all 8909
imp 8910 89
* 1 8907
+ 8912 17
= 142 8913
imp 8914 89
all 8915
imp 8916 89
imp 8917 89
imp 8911 8918
imp 8919 89
= 7 8907
imp 8921 89
all 8922
imp 8923 89
+ 8912 5
= 142 8925
imp 8926 89
all 8927
imp 8928 89
imp 8929 89
imp 8924 8930
imp 8931 89
imp 8932 119
imp 8920 8933
all 8934
= 599 549
imp 8936 89
all 8937
imp 8938 89
imp 8939 89
imp 547 8940
imp 8941 89
= 599 704
imp 8943 89
all 8944
imp 8945 89
imp 8946 89
imp 703 8947
imp 8948 89
imp 8949 119
imp 8942 8950
all 8951
all 8952
all 8953
spec 717 5 2372
spec 8954 1 8955
spec 715 0 8956
spec 8935 17 8957
spec 8905 51 8958
mp 967 8959 2372
mp 262 8960 2372
intro 8961
mp 967 2372 2372
intro 8963
intro 8964
mp 1789 2372 8965
intro 8966
dne 8967
mp 967 8962 8968
intro 8969
mp 1692 2372 2372
intro 8971
intro 8972
mp 1789 2372 8973
intro 8974
dne 8975
mp 1692 8970 8976
intro 8977
mp 1790 2372 2372
intro 8979
intro 8980
mp 1792 2372 8981
intro 8982
dne 8983
mp 1790 8978 8984
intro 8985
mp 1792 2372 8854
intro 8987
dne 8988
mp 262 8986 8989
intro 8990
mp 1793 8991 2372
mp 8879 2372 8992
intro 8993
gen 8994
mp 1795 2372 8995
intro 8996
dne 8997
mp 8878 2372 8998
intro 8999
gen 9000
mp 1798 2372 9001
intro 9002
dne 9003
intro 9004
gen 9005
mp 1801 8877 9006
intro 9007
= 51 1
imp 9009 89
imp 1778 9010
spec 204 51 2372
spec 9011 1 9012
mp 1778 2372 2372
intro 9014
intro 9015
mp 1784 2372 9016
intro 9017
dne 9018
mp 1778 9013 9019
subst 1779 1 51 2372 3880
mp 9009 9020 9021
intro 9022
spec 1773 1 2372
mp 1772 9024 2372
mp 980 9023 9025
intro 9026
intro 9027
gen 9028
mp 1788 9008 9029
intro 9030
spec 1767 1 2372
spec 1766 51 9032
mp 1772 9033 2372
mp 97 9034 4642
intro 9035
gen 9036
mp 1774 9031 9037
intro 9038
imp 367 2093
imp 136 9040
spec 229 5 2372
spec 9041 1 9042
imp 207 136
imp 931 9044
spec 1757 5 2372
spec 9045 1 9046
mp 927 9047 2372
mp 207 9048 2372
mp 123 9043 9049
spec 1757 1 2372
spec 1756 5 9051
mp 371 9052 2372
mp 4670 9053 2372
mp 219 9050 9054
mp 119 2372 9055
intro 9056
subst 119 0 5 4941 2372
intro 9058
= 48 17
imp 9060 89
all 9061
imp 9062 89
spec 1763 5 2372
subst 503 1 0 2372 2372
mp 9063 9064 9065
mp 1415 9059 9066
subst 1779 1 5 9067 3880
mp 119 2372 9068
intro 9069
mp 207 9057 9070
intro 9071
dne 9072
mp 119 2372 9073
intro 9074
subst 2093 0 1 6426 2372
intro 9076
spec 1763 1 2372
subst 371 5 0 2372 2372
mp 1762 9078 9079
mp 206 9077 9080
mp 119 2372 9081
intro 9082
mp 4670 9075 9083
intro 9084
dne 9085
intro 9086
intro 9087
gen 9088
gen 9089
mp 1768 9039 9090
intro 9091
spec 49 1 2372
= 1 5829
refl 48
law 9095
subst 9094 48 5 2372 9096
subst 2093 48 0 9093 9097
mp 1415 2372 9098
intro 9099
gen 9100
mp 1761 2372 9101
intro 9102
dne 9103
intro 9104
gen 9105
mp 1764 9092 9106
intro 9107
= 5575 17
imp 9109 89
all 9110
imp 9111 89
= 128 163
imp 9113 89
all 9114
imp 9115 89
= 143 161
imp 9117 89
all 9118
imp 9119 89
= 162 5
imp 9121 89
all 9122
imp 9123 89
imp 9124 722
imp 9120 9125
imp 123 2489
imp 7834 9127
all 9128
spec 140 17 2372
spec 9129 70 9130
spec 9126 5 9131
= 143 1984
imp 9133 89
all 9134
imp 9135 89
imp 332 9136
spec 362 17 2372
spec 9137 1 9138
mp 332 9139 6363
mp 9116 9132 9140
imp 6837 9124
spec 125 70 2372
spec 9142 5 9143
mp 924 9144 2372
mp 9112 9141 9145
intro 9146
= 163 341
subst 9148 1 0 2372 4610
subst 6837 5615 0 5631 9149
subst 2093 70 0 9150 6850
mp 1415 2372 9151
intro 9152
mp 207 9147 9153
mp 132 2372 9154
intro 9155
gen 9156
mp 926 2372 9157
intro 9158
dne 9159
intro 9160
intro 9161
gen 9162
gen 9163
mp 1758 9108 9164
intro 9165
imp 1812 89
all 9167
imp 9168 89
imp 1753 9169
all 9170
imp 1799 89
all 9172
imp 9173 89
ind 1753
spec 9172 51 2372
mp 1703 9176 2372
intro 9177
mp 9174 9175 9178
imp 3841 89
all 9180
imp 9181 89
spec 9180 58 2372
* 650 127
s 9184
+ 9185 1
= 9186 3792
imp 9187 89
all 9188
imp 9189 89
+ 3797 9184
= 17 9191
imp 9192 89
all 9193
imp 9194 89
imp 9195 89
imp 9190 9196
imp 9197 89
imp 9198 89
imp 3789 9199
imp 9200 89
imp 9201 89
imp 262 9202
imp 9203 89
imp 9204 89
all 9205
imp 9206 89
imp 9207 89
all 9208
imp 9209 89
imp 1826 9210
spec 1749 5 2372
spec 9211 1 9212
mp 1717 9213 2372
mp 1747 9183 9214
intro 9215
mp 9182 2372 9216
intro 9217
gen 9218
mp 1752 2372 9219
intro 9220
dne 9221
intro 9222
gen 9223
mp 9171 9179 9224
mp 1754 9166 9225
intro 9226
* 650 142
s 9228
+ 9229 1
= 9230 3792
imp 9231 89
all 9232
imp 9233 89
+ 3797 9228
= 17 9235
imp 9236 89
all 9237
imp 9238 89
imp 9239 89
imp 9234 9240
imp 9241 89
imp 9242 89
imp 3789 9243
imp 9244 89
imp 9245 89
imp 262 9246
imp 9247 89
imp 9248 89
all 9249
imp 9250 89
imp 9251 89
all 9252
imp 9253 89
* 876 282
s 9255
+ 9256 1
= 9257 3905
imp 9258 89
all 9259
imp 9260 89
+ 3910 9255
= 17 9262
imp 9263 89
all 9264
imp 9265 89
imp 9266 89
imp 9261 9267
imp 9268 89
imp 9269 89
imp 3902 9270
imp 9271 89
imp 9272 89
imp 262 9273
imp 9274 89
imp 9275 89
all 9276
imp 9277 89
imp 9278 89
all 9279
imp 9280 89
= 7 468
imp 9282 89
all 9283
imp 9284 89
* 1 468
+ 9286 5
= 599 9287
imp 9288 89
all 9289
imp 9290 89
imp 9291 89
imp 9285 9292
imp 9293 89
imp 9294 281
imp 3899 9295
all 9296
all 9297
imp 9298 89
imp 9269 9299
imp 9300 89
imp 9301 89
all 9302
imp 9303 89
imp 9304 89
all 9305
imp 615 281
imp 3975 9307
all 9308
all 9309
imp 9310 89
imp 3994 9311
imp 9312 89
imp 9313 89
all 9314
imp 9315 89
imp 9316 89
all 9317
imp 9318 89
* 386 17
= 810 779
imp 9321 89
all 9322
imp 9323 89
imp 9324 89
imp 776 9325
imp 9326 89
imp 9327 281
imp 770 9328
all 9329
all 9330
imp 9331 89
imp 766 9332
imp 9333 89
imp 9334 89
all 9335
imp 9336 89
imp 9337 89
all 9338
imp 9339 89
all 9340
all 9341
spec 802 5 2372
spec 9342 1 9343
spec 800 386 9344
spec 9319 9320 9345
* 1296 599
s 9347
+ 9348 1
= 9349 3981
imp 9350 89
all 9351
imp 9352 89
+ 3986 9347
= 17 9354
imp 9355 89
all 9356
imp 9357 89
imp 9358 89
imp 9353 9359
imp 9360 89
imp 9361 89
imp 3978 9362
imp 9363 89
imp 9364 89
imp 262 9365
imp 9366 89
imp 9367 89
all 9368
imp 9369 89
imp 9370 89
all 9371
imp 9372 89
s 1249
= 184 9374
imp 9375 89
all 9376
imp 9377 89
imp 9378 1689
all 9379
all 9380
* 2619 606
s 9382
+ 9383 1
s 2619
* 9385 5
s 9386
= 9384 9387
imp 9388 89
all 9389
imp 9390 89
* 1 9387
+ 9392 9382
= 17 9393
imp 9394 89
all 9395
imp 9396 89
imp 9397 89
imp 9391 9398
imp 9399 89
imp 9400 89
imp 9381 9401
imp 9402 89
imp 9403 89
imp 262 9404
imp 9405 89
imp 9406 89
all 9407
imp 9408 89
imp 9409 89
all 9410
imp 9411 89
= 127 255
imp 9413 89
all 9414
imp 9415 89
imp 9416 89
imp 253 9417
imp 9418 89
= 282 1681
imp 9420 89
all 9421
imp 9422 89
imp 9423 89
imp 1680 9424
imp 9425 89
imp 8445 9426
imp 3975 9427
all 9428
all 9429
= 127 9354
imp 9431 89
all 9432
imp 9433 89
imp 9434 89
imp 9353 9435
imp 9436 89
imp 9437 89
imp 9430 9438
imp 9439 89
imp 9440 89
imp 9419 9441
imp 9442 89
imp 9443 89
all 9444
imp 9445 89
spec 9410 5 2372
spec 9444 1 2372
= 247 8907
imp 9449 89
all 9450
imp 9451 89
+ 8912 51
= 142 9453
imp 9454 89
all 9455
imp 9456 89
imp 9457 89
imp 9452 9458
imp 9459 89
= 319 876
imp 9461 89
all 9462
imp 9463 89
= 319 1296
imp 9465 89
all 9466
imp 9467 89
* 51 142
s 9469
= 7 9470
imp 9471 89
all 9472
imp 9473 89
* 1 9470
+ 9475 5
= 282 9476
imp 9477 89
all 9478
imp 9479 89
imp 9480 89
imp 9474 9481
imp 9482 89
imp 9483 8903
imp 9468 9484
spec 9297 0 2372
spec 9485 51 9486
spec 323 282 2372
mp 9464 9487 9488
mp 9460 9489 2372
mp 262 2372 9490
= 5 606
imp 9492 89
* 286 282
s 9494
= 1676 9495
imp 9496 89
all 9497
imp 9498 89
* 1 9495
+ 9500 1674
= 599 9501
imp 9502 89
all 9503
imp 9504 89
imp 9505 89
imp 9499 9506
imp 9507 89
+ 286 1
= 9509 2619
imp 9510 89
all 9511
imp 9512 89
+ 4155 1
= 9514 2833
imp 9515 89
all 9516
imp 9517 89
* 4155 599
s 9519
= 7 9520
imp 9521 89
all 9522
imp 9523 89
* 1 9520
+ 9525 5
= 606 9526
imp 9527 89
all 9528
imp 9529 89
imp 9530 89
imp 9524 9531
imp 9532 89
* 4155 142
s 9534
= 7 9535
imp 9536 89
all 9537
imp 9538 89
* 1 9535
+ 9540 5
= 282 9541
imp 9542 89
all 9543
imp 9544 89
imp 9545 89
imp 9539 9546
imp 9547 89
imp 9533 9548
imp 9518 9549
imp 786 9294
imp 9378 9551
all 9552
spec 9553 6 2372
spec 9550 58 9554
= 9514 6
imp 9556 89
all 9557
imp 9558 89
imp 5221 9559
spec 190 6 2372
spec 9560 606 9561
mp 1180 9562 2372
mp 9513 9555 9563
* 386 599
s 9565
= 7 9566
imp 9567 89
all 9568
imp 9569 89
* 1 9566
+ 9571 5
= 606 9572
imp 9573 89
all 9574
imp 9575 89
imp 9576 89
imp 9570 9577
imp 9578 89
= 8566 9520
imp 9580 89
all 9581
imp 9582 89
+ 9525 3075
= 606 9584
imp 9585 89
all 9586
imp 9587 89
imp 9588 89
imp 9583 9589
imp 9590 89
imp 9579 9591
imp 5959 9592
* 286 606
s 9594
= 1676 9595
imp 9596 89
all 9597
imp 9598 89
* 1 9595
+ 9600 1674
= 777 9601
imp 9602 89
all 9603
imp 9604 89
imp 9605 89
imp 9599 9606
imp 9607 89
imp 786 9608
imp 2615 9609
all 9610
spec 9611 5 2372
spec 9593 1 9612
mp 1180 9613 2372
all 9553
s 1511
= 184 9616
imp 9617 89
all 9618
imp 9619 89
imp 9620 820
all 9621
all 9622
= 752 2833
imp 9624 89
all 9625
imp 9626 89
imp 711 9579
imp 9627 9628
imp 9623 9629
s 3025
= 184 9631
imp 9632 89
all 9633
imp 9634 89
* 183 810
s 9636
= 7 9637
imp 9638 89
all 9639
imp 9640 89
* 1 9637
+ 9642 5
= 1249 9643
imp 9644 89
all 9645
imp 9646 89
imp 9647 89
imp 9641 9648
imp 9649 89
imp 9650 786
imp 9635 9651
all 9652
all 9653
imp 9294 786
imp 9378 9655
imp 9654 9656
all 9657
* 183 1249
s 9659
= 7 9660
imp 9661 89
all 9662
imp 9663 89
* 1 9660
+ 9665 5
= 1511 9666
imp 9667 89
all 9668
imp 9669 89
imp 9670 89
imp 9664 9671
imp 9672 89
imp 9673 819
imp 598 9674
all 9675
all 9676
imp 615 819
imp 827 9678
imp 9677 9679
all 9680
all 9681
* 183 1511
s 9683
= 7 9684
imp 9685 89
all 9686
imp 9687 89
* 1 9684
+ 9689 5
= 3025 9690
imp 9691 89
all 9692
imp 9693 89
imp 9694 89
imp 9688 9695
imp 9696 89
= 1249 608
imp 9698 89
all 9699
imp 9700 89
imp 9701 89
imp 605 9702
imp 9703 89
imp 9697 9704
imp 598 9705
all 9706
all 9707
= 777 730
imp 9709 89
all 9710
imp 9711 89
imp 9712 89
imp 728 9713
imp 9714 89
imp 9715 9650
imp 827 9716
imp 9708 9717
all 9718
all 9719
all 9720
* 183 3025
s 9722
= 7 9723
imp 9724 89
all 9725
imp 9726 89
v n13
* 1 9723
+ 9729 5
= 9728 9730
imp 9731 89
all 9732
imp 9733 89
imp 9734 89
imp 9727 9735
imp 9736 89
imp 9737 615
imp 598 9738
all 9739
all 9740
imp 834 9673
imp 827 9742
imp 9741 9743
all 9744
all 9745
all 9746
all 9747
v n14
= 9749 812
imp 9750 89
all 9751
imp 9752 89
imp 9753 89
imp 809 9754
imp 9755 89
imp 9756 615
imp 598 9757
all 9758
all 9759
= 3025 608
imp 9761 89
all 9762
imp 9763 89
imp 9764 89
imp 605 9765
imp 9766 89
imp 834 9767
imp 827 9768
imp 9760 9769
all 9770
all 9771
all 9772
all 9773
all 9774
spec 843 282 2372
spec 9775 142 9776
spec 9748 127 9777
spec 9721 17 9778
spec 9682 1296 9779
spec 9658 5 9780
spec 9630 1 9781
mp 9615 9782 2372
mp 3899 9783 2372
mp 281 9784 2372
mp 9294 9614 9785
mp 9508 9564 9786
intro 9787
= 25 777
imp 9789 89
all 9790
imp 9791 89
imp 2094 5221
imp 136 9793
spec 225 5 2372
spec 9794 606 9795
= 752 6
imp 9797 89
all 9798
imp 9799 89
imp 9800 136
spec 355 5 2372
spec 9801 606 9802
mp 3899 9803 2372
mp 9792 9796 9804
mp 9493 9805 2372
mp 1180 9788 9806
mp 1688 2372 9807
intro 9808
* 6 17
s 9810
+ 9811 1
s 6
* 9813 142
s 9814
= 9812 9815
imp 9816 89
all 9817
imp 9818 89
* 1 9815
+ 9820 9810
= 282 9821
imp 9822 89
all 9823
imp 9824 89
imp 9825 89
imp 9819 9826
imp 9827 89
subst 1634 5 606 2372 3541
+ 2835 1
s 2833
* 9831 142
s 9832
= 9830 9833
imp 9834 89
all 9835
imp 9836 89
* 1 9833
+ 9838 2834
= 282 9839
imp 9840 89
all 9841
imp 9842 89
imp 9843 89
imp 9837 9844
imp 9845 89
* 2619 127
s 9847
= 7 9848
imp 9849 89
all 9850
imp 9851 89
* 1 9848
+ 9853 5
= 142 9854
imp 9855 89
all 9856
imp 9857 89
imp 9858 89
imp 9852 9859
imp 9860 89
= 6234 9848
imp 9862 89
all 9863
imp 9864 89
+ 9853 606
= 142 9866
imp 9867 89
all 9868
imp 9869 89
imp 9870 89
imp 9865 9871
imp 9872 89
+ 2619 1
* 2833 142
s 9875
= 9874 9876
imp 9877 89
all 9878
imp 9879 89
* 1 9876
+ 9881 777
= 282 9882
imp 9883 89
all 9884
imp 9885 89
imp 9886 89
imp 9880 9887
imp 9888 89
= 7 9876
imp 9890 89
all 9891
imp 9892 89
+ 9881 5
= 282 9894
imp 9895 89
all 9896
imp 9897 89
imp 9898 89
imp 9893 9899
imp 9900 89
imp 9901 6265
imp 9889 9902
* 9374 282
s 9904
= 184 9905
imp 9906 89
all 9907
imp 9908 89
* 1 9905
+ 9910 17
= 599 9911
imp 9912 89
all 9913
imp 9914 89
imp 9915 89
imp 9909 9916
imp 9917 89
= 7 9905
imp 9919 89
all 9920
imp 9921 89
+ 9910 5
= 599 9923
imp 9924 89
all 9925
imp 9926 89
imp 9927 89
imp 9922 9928
imp 9929 89
imp 9930 119
imp 9918 9931
all 9932
= 184 9566
imp 9934 89
all 9935
imp 9936 89
+ 9571 17
= 606 9938
imp 9939 89
all 9940
imp 9941 89
imp 9942 89
imp 9937 9943
imp 9944 89
imp 9579 119
imp 9945 9946
all 9947
all 9948
= 777 549
imp 9950 89
all 9951
imp 9952 89
imp 9953 89
imp 547 9954
imp 9955 89
= 777 704
imp 9957 89
all 9958
imp 9959 89
imp 9960 89
imp 703 9961
imp 9962 89
imp 9963 119
imp 9956 9964
all 9965
all 9966
all 9967
spec 717 127 2372
spec 9968 17 9969
spec 9949 606 9970
spec 9933 599 9971
spec 9903 1 9972
* 2619 282
s 9974
= 6234 9975
imp 9976 89
all 9977
imp 9978 89
* 1 9975
+ 9980 606
= 599 9981
imp 9982 89
all 9983
imp 9984 89
imp 9985 89
imp 9979 9986
imp 9987 89
= 9874 2619
imp 9989 89
all 9990
imp 9991 89
+ 2833 1
= 9993 2833
imp 9994 89
all 9995
imp 9996 89
* 2833 599
s 9998
= 7 9999
imp 10000 89
all 10001
imp 10002 89
* 1 9999
+ 10004 5
= 606 10005
imp 10006 89
all 10007
imp 10008 89
imp 10009 89
imp 10003 10010
imp 10011 89
imp 10012 9901
imp 9997 10013
spec 9553 606 2372
spec 10014 599 10015
spec 107 1296 2372
mp 9992 10016 10017
mp 9988 10018 2372
mp 9873 9973 10019
= 184 512
imp 10021 89
all 10022
imp 10023 89
* 1 512
+ 10025 17
= 282 10026
imp 10027 89
all 10028
imp 10029 89
imp 10030 89
imp 10024 10031
imp 10032 89
subst 10033 5 606 2372 2372
mp 9861 10020 10034
subst 9846 599 1 10035 2372
subst 9828 606 5 9829 10036
mp 1688 2372 10037
intro 10038
mp 9493 9809 10039
intro 10040
dne 10041
intro 10042
intro 10043
gen 10044
gen 10045
mp 3902 2372 10046
mp 9269 10047 2372
intro 10048
mp 9272 9491 10049
intro 10050
mp 9275 9448 10051
intro 10052
mp 9446 9447 10053
intro 10054
intro 10055
mp 9298 2372 2372
intro 10057
intro 10058
mp 9300 2372 10059
intro 10060
dne 10061
mp 9298 10056 10062
intro 10063
mp 9269 2372 2372
intro 10065
intro 10066
mp 9300 2372 10067
intro 10068
dne 10069
mp 9269 10064 10070
intro 10071
mp 9301 10072 2372
mp 9412 2372 10073
intro 10074
gen 10075
mp 9303 2372 10076
intro 10077
dne 10078
mp 9373 2372 10079
intro 10080
gen 10081
mp 9306 9346 10082
intro 10083
dne 10084
intro 10085
mp 766 2372 2372
intro 10087
intro 10088
mp 1707 2372 10089
intro 10090
dne 10091
mp 766 10086 10092
intro 10093
mp 1706 2372 2372
intro 10095
intro 10096
mp 1707 2372 10097
intro 10098
dne 10099
mp 1706 10094 10100
intro 10101
mp 1708 2372 2372
intro 10103
intro 10104
mp 1710 2372 10105
intro 10106
dne 10107
mp 1708 10102 10108
intro 10109
mp 1710 2372 8854
intro 10111
dne 10112
mp 262 10110 10113
intro 10114
mp 1711 10115 2372
mp 9281 2372 10116
intro 10117
gen 10118
mp 1713 2372 10119
intro 10120
dne 10121
mp 9254 2372 10122
intro 10123
gen 10124
mp 1716 2372 10125
intro 10126
dne 10127
intro 10128
gen 10129
gen 10130
mp 1750 9227 10131
intro 10132
= 51 255
imp 10134 89
all 10135
imp 10136 89
imp 10137 89
imp 253 10138
imp 10139 89
= 51 274
imp 10141 89
all 10142
imp 10143 89
imp 10144 89
imp 272 10145
imp 10146 89
= 51 1681
imp 10148 89
all 10149
imp 10150 89
imp 10151 89
imp 1680 10152
imp 10153 89
imp 10147 10154
imp 266 10155
all 10156
all 10157
imp 10140 89
imp 10158 10159
imp 10160 89
imp 10161 89
imp 10140 10162
imp 10163 89
imp 10164 89
all 10165
imp 10166 89
spec 1701 51 2372
* 51 51
s 10169
= 247 10170
imp 10171 89
all 10172
imp 10173 89
* 1 10170
+ 10175 51
= 51 10176
imp 10177 89
all 10178
imp 10179 89
imp 10180 89
imp 10174 10181
imp 10182 89
* 183 51
s 10184
= 7 10185
imp 10186 89
all 10187
imp 10188 89
* 1 10185
+ 10190 5
= 51 10191
imp 10192 89
all 10193
imp 10194 89
imp 10195 89
imp 10189 10196
imp 10197 89
* 286 51
s 10199
= 1676 10200
imp 10201 89
all 10202
imp 10203 89
* 1 10200
+ 10205 1674
= 51 10206
imp 10207 89
all 10208
imp 10209 89
imp 10210 89
imp 10204 10211
imp 10212 89
imp 10198 10213
imp 266 10214
all 10215
all 10216
imp 10183 89
imp 10217 10218
imp 10219 89
imp 10220 89
imp 10183 10221
imp 10222 89
spec 10165 51 2372
+ 246 0
= 10225 10170
spec 10172 0 2372
= 10225 1
+ 51 51
= 1 10170
= 10170 1
= 1 10229
= 10229 1
+ 51 0
s 10234
= 10235 208
add0 51
law 10237
refl 10235
law 10239
subst 10236 10234 51 10238 10240
addS 51 0
law 10242
subst 10233 10235 246 10241 10243
refl 10229
law 10245
subst 10232 10229 246 10244 10246
= 10170 208
spec 56 51 2372
refl 10170
law 10250
subst 10248 10169 51 10249 10251
subst 10231 246 10229 10247 10252
subst 10230 10170 10229 10253 10251
+ 10229 0
add0 10229
law 10256
+ 1 0
= 10225 10258
refl 10225
law 10260
subst 10259 246 10229 10247 10261
subst 10228 10255 10229 10257 10262
subst 10228 10229 10170 10254 10263
mp 10226 10227 10264
intro 10265
mp 10174 2372 10266
* 0 10170
+ 10268 51
= 51 10269
spec 10178 0 2372
= 1 10269
= 10269 1
+ 0 51
spec 3 51 2372
+ 1 51
= 10269 10276
= 10268 1
* 0 10229
spec 49 10229 2372
= 10268 48
refl 10268
law 10282
subst 10281 10170 10229 10253 10283
subst 10278 10279 0 10280 10284
refl 10269
law 10286
subst 10277 10268 0 10285 10287
subst 10273 10274 51 10275 10288
subst 10272 10269 51 10289 10287
mp 10270 10271 10290
intro 10291
mp 10180 10267 10292
intro 10293
mp 10183 2372 10294
= 184 17
imp 10296 89
all 10297
imp 10298 89
spec 196 5 2372
= 2 17
imp 10301 89
all 10302
imp 10303 89
= 752 0
imp 10305 89
all 10306
imp 10307 89
imp 112 5221
imp 10308 10309
spec 8620 0 8621
spec 10310 5 10311
mp 266 10312 2372
spec 112 5 2372
mp 10304 10313 10314
mp 10299 10300 10315
intro 10316
dne 10317
intro 10318
intro 10319
gen 10320
gen 10321
mp 10217 2372 10322
mp 10183 10323 10294
intro 10324
mp 10220 10295 10325
intro 10326
mp 10223 10224 10327
intro 10328
mp 10167 10168 10329
intro 10330
mp 1703 10133 10331
intro 10332
mp 1665 2372 2372
intro 10334
intro 10335
mp 1667 2372 10336
intro 10337
dne 10338
mp 1664 10339 2372
mp 206 2372 10340
intro 10341
imp 1224 1588
imp 10343 89
imp 10344 89
all 10345
imp 10346 89
imp 1553 1433
imp 1427 10348
imp 10349 89
imp 10347 10350
imp 10351 89
imp 10352 89
imp 1572 10353
imp 10354 89
imp 10355 89
imp 1416 10356
imp 10357 89
imp 10358 89
all 10359
imp 10360 89
imp 10361 206
imp 4502 89
imp 2392 206
all 10364
imp 1482 10365
spec 1626 5 2372
spec 10366 17 10367
mp 10363 10368 2372
spec 10362 1 10369
mp 1663 2372 2372
intro 10371
intro 10372
mp 1667 2372 10373
intro 10374
dne 10375
mp 1640 10376 2372
mp 1662 10370 10377
mp 206 2372 10378
intro 10379
mp 1664 10342 10380
intro 10381
dne 10382
intro 10383
gen 10384
intro 10385
gen 10386
gen 10387
mp 1673 10333 10388
intro 10389
imp 1414 1468
imp 1233 1468
imp 266 1115
all 10393
all 10394
imp 10395 968
imp 10396 89
imp 10397 89
imp 262 10398
imp 10399 89
imp 10400 89
all 10401
imp 10402 89
imp 10403 89
all 10404
imp 10405 89
= 1058 127
imp 10407 89
imp 10406 10408
imp 10409 89
imp 10410 89
all 10411
imp 10412 89
imp 2010 89
imp 1234 10414
imp 1427 10415
imp 10416 89
imp 10413 10417
imp 10418 89
imp 10419 89
imp 10392 10420
imp 10421 89
imp 10422 89
imp 10391 10423
imp 10424 89
imp 1348 1468
imp 1350 1468
imp 266 1265
all 10428
all 10429
imp 10430 968
imp 10431 89
imp 10432 89
imp 262 10433
imp 10434 89
imp 10435 89
all 10436
imp 10437 89
imp 10438 89
all 10439
imp 10440 89
imp 10441 1643
imp 10442 89
imp 10443 89
all 10444
imp 10445 89
imp 1387 1288
imp 1248 10447
imp 10448 89
imp 10446 10449
imp 10450 89
imp 10451 89
imp 10427 10452
imp 10453 89
imp 10454 89
imp 10426 10455
imp 10456 89
imp 10457 1233
imp 1403 10458
= 7544 51
imp 10460 89
all 10461
imp 10462 89
imp 10463 1509
imp 4887 1509
* 5 3025
s 10466
+ 10467 1
= 10468 288
imp 10469 89
all 10470
imp 10471 89
+ 293 10466
= 142 10473
imp 10474 89
all 10475
imp 10476 89
imp 10477 89
imp 10472 10478
imp 10479 89
imp 281 10480
imp 2615 10481
all 10482
all 10483
imp 10484 2659
imp 10485 89
imp 10486 89
imp 262 10487
imp 10488 89
imp 10489 89
all 10490
imp 10491 89
imp 10492 89
all 10493
imp 10494 89
= 1058 599
imp 10496 89
imp 10495 10497
imp 10498 89
imp 10499 89
all 10500
imp 10501 89
= 247 606
imp 10503 89
all 10504
imp 10505 89
= 5346 127
imp 10507 89
all 10508
imp 10509 89
imp 10510 89
imp 4888 10511
imp 10506 10512
imp 10513 89
imp 10502 10514
imp 10515 89
imp 10516 89
imp 10465 10517
imp 10518 89
imp 10519 89
imp 10464 10520
imp 10521 89
imp 10463 1415
imp 4887 1415
imp 1011 10481
all 10525
all 10526
imp 10527 1046
imp 10528 89
imp 10529 89
imp 262 10530
imp 10531 89
imp 10532 89
all 10533
imp 10534 89
imp 10535 89
all 10536
imp 10537 89
= 64 599
imp 10539 89
imp 10538 10540
imp 10541 89
imp 10542 89
all 10543
imp 10544 89
= 5346 5
imp 10546 89
all 10547
imp 10548 89
imp 10549 89
imp 4888 10550
imp 10506 10551
imp 10552 89
imp 10545 10553
imp 10554 89
imp 10555 89
imp 10524 10556
imp 10557 89
imp 10558 89
imp 10523 10559
imp 10560 89
imp 10561 5899
imp 10522 10562
all 10563
all 10564
= 7599 51
imp 10566 89
all 10567
imp 10568 89
imp 10569 1350
imp 5340 1350
* 5 9728
s 10572
+ 10573 1
= 10574 288
imp 10575 89
all 10576
imp 10577 89
+ 293 10572
= 142 10579
imp 10580 89
all 10581
imp 10582 89
imp 10583 89
imp 10578 10584
imp 10585 89
imp 281 10586
imp 1292 10587
all 10588
all 10589
imp 10590 1312
imp 10591 89
imp 10592 89
imp 262 10593
imp 10594 89
imp 10595 89
all 10596
imp 10597 89
imp 10598 89
all 10599
imp 10600 89
= 1058 606
imp 10602 89
imp 10601 10603
imp 10604 89
imp 10605 89
all 10606
imp 10607 89
= 247 777
imp 10609 89
all 10610
imp 10611 89
imp 5340 89
= 5490 127
imp 10614 89
all 10615
imp 10616 89
imp 10617 89
imp 10613 10618
imp 10612 10619
imp 10620 89
imp 10608 10621
imp 10622 89
imp 10623 89
imp 10571 10624
imp 10625 89
imp 10626 89
imp 10570 10627
imp 10628 89
imp 10569 1415
imp 5340 1415
imp 1011 10587
all 10632
all 10633
imp 10634 1046
imp 10635 89
imp 10636 89
imp 262 10637
imp 10638 89
imp 10639 89
all 10640
imp 10641 89
imp 10642 89
all 10643
imp 10644 89
= 64 606
imp 10646 89
imp 10645 10647
imp 10648 89
imp 10649 89
all 10650
imp 10651 89
= 5490 5
imp 10653 89
all 10654
imp 10655 89
imp 10656 89
imp 10613 10657
imp 10612 10658
imp 10659 89
imp 10652 10660
imp 10661 89
imp 10662 89
imp 10631 10663
imp 10664 89
imp 10665 89
imp 10630 10666
imp 10667 89
imp 10668 1610
imp 10629 10669
all 10670
all 10671
all 10672
+ 810 1
= 10674 51
imp 10675 89
all 10676
imp 10677 89
imp 10678 1350
* 5 9749
s 10680
+ 10681 1
= 10682 288
imp 10683 89
all 10684
imp 10685 89
+ 293 10680
= 142 10687
imp 10688 89
all 10689
imp 10690 89
imp 10691 89
imp 10686 10692
imp 10693 89
imp 281 10694
imp 1292 10695
all 10696
all 10697
imp 10698 1312
imp 10699 89
imp 10700 89
imp 262 10701
imp 10702 89
imp 10703 89
all 10704
imp 10705 89
imp 10706 89
all 10707
imp 10708 89
imp 10709 1543
imp 10710 89
imp 10711 89
all 10712
imp 10713 89
= 247 810
imp 10715 89
all 10716
imp 10717 89
= 7230 127
imp 10719 89
all 10720
imp 10721 89
imp 10722 89
imp 1553 10723
imp 10718 10724
imp 10725 89
imp 10714 10726
imp 10727 89
imp 10728 89
imp 1510 10729
imp 10730 89
imp 10731 89
imp 10679 10732
imp 10733 89
imp 10678 1415
imp 1011 10695
all 10736
all 10737
imp 10738 1046
imp 10739 89
imp 10740 89
imp 262 10741
imp 10742 89
imp 10743 89
all 10744
imp 10745 89
imp 10746 89
all 10747
imp 10748 89
imp 10749 1588
imp 10750 89
imp 10751 89
all 10752
imp 10753 89
= 7230 5
imp 10755 89
all 10756
imp 10757 89
imp 10758 89
imp 1553 10759
imp 10718 10760
imp 10761 89
imp 10754 10762
imp 10763 89
imp 10764 89
imp 1572 10765
imp 10766 89
imp 10767 89
imp 10735 10768
imp 10769 89
imp 10770 1610
imp 10734 10771
all 10772
all 10773
all 10774
all 10775
spec 1617 127 2372
spec 10776 17 10777
spec 10673 5 10778
spec 10565 1 10779
spec 1613 0 10780
spec 10459 17 10781
mp 1444 10782 2372
mp 10391 2372 6420
mp 10392 2372 6420
imp 266 1027
all 10786
all 10787
imp 10788 306
imp 10789 89
imp 10790 89
imp 262 10791
imp 10792 89
imp 10793 89
all 10794
imp 10795 89
imp 10796 89
all 10797
imp 10798 89
= 8508 17
imp 10800 89
imp 10799 10801
imp 10802 89
spec 10411 51 2372
spec 317 127 2372
mp 10799 2372 10805
spec 56 17 2372
mp 10800 10806 10807
intro 10808
mp 10803 10804 10809
intro 10810
mp 10413 2372 10811
mp 10416 10812 8398
intro 10813
mp 10419 10785 10814
intro 10815
mp 10422 10784 10816
intro 10817
mp 10425 10783 10818
mp 1415 2372 10819
intro 10820
gen 10821
mp 1621 2372 10822
intro 10823
dne 10824
intro 10825
gen 10826
intro 10827
gen 10828
gen 10829
mp 1627 10390 10830
intro 10831
imp 1507 89
= 8 282
imp 10834 89
all 10835
imp 10836 89
imp 10837 4020
imp 2489 10838
spec 229 127 2372
spec 10839 5 10840
imp 1541 2186
all 10842
imp 10843 1329
imp 1329 10843
imp 10845 89
imp 10844 10846
imp 1586 1587
all 10848
imp 1180 10481
all 10850
all 10851
imp 10852 1367
imp 10853 89
imp 10854 89
imp 262 10855
imp 10856 89
imp 10857 89
all 10858
imp 10859 89
imp 10860 89
all 10861
imp 10862 89
imp 10863 10539
all 10864
imp 10495 4846
all 10866
imp 10867 6137
imp 6137 10867
imp 10869 89
imp 10868 10870
imp 10871 89
imp 10550 10872
imp 10865 10873
imp 4888 10874
imp 10506 10875
imp 10645 10646
all 10877
imp 2829 10587
all 10879
all 10880
imp 10881 4071
imp 10882 89
imp 10883 89
imp 262 10884
imp 10885 89
imp 10886 89
all 10887
imp 10888 89
imp 10889 89
all 10890
imp 10891 89
imp 10892 4850
all 10893
imp 10894 4297
imp 4297 10894
imp 10896 89
imp 10895 10897
imp 10898 89
imp 10657 10899
imp 10878 10900
imp 10613 10901
imp 10612 10902
all 10903
imp 10749 1280
all 10905
= 184 3025
imp 10907 89
all 10908
imp 10909 89
imp 10910 10695
all 10911
all 10912
* 9374 5
s 10914
= 752 10915
imp 10916 89
all 10917
imp 10918 89
* 1 10915
+ 10920 127
= 17 10921
imp 10922 89
all 10923
imp 10924 89
imp 10925 89
imp 10919 10926
imp 10927 89
imp 10928 89
imp 10913 10929
imp 10930 89
imp 10931 89
imp 262 10932
imp 10933 89
imp 10934 89
all 10935
imp 10936 89
imp 10937 89
all 10938
imp 10939 89
imp 10940 584
all 10941
= 7544 17
imp 10943 89
all 10944
imp 10945 89
imp 10942 10946
imp 10946 10942
imp 10948 89
imp 10947 10949
imp 10950 89
imp 10759 10951
imp 10906 10952
imp 1234 10953
imp 10718 10954
all 10955
all 10956
= 247 1249
imp 10958 89
all 10959
imp 10960 89
v n15
* 5 10962
s 10963
+ 10964 1
= 10965 288
imp 10966 89
all 10967
imp 10968 89
+ 293 10963
= 142 10970
imp 10971 89
all 10972
imp 10973 89
imp 10974 89
imp 10969 10975
imp 10976 89
imp 281 10977
imp 1011 10978
all 10979
all 10980
imp 10981 1046
imp 10982 89
imp 10983 89
imp 262 10984
imp 10985 89
imp 10986 89
all 10987
imp 10988 89
imp 10989 89
all 10990
imp 10991 89
imp 10992 1280
all 10993
* 1249 1
= 10995 5
imp 10996 89
all 10997
imp 10998 89
imp 10999 89
imp 1292 10978
all 11001
all 11002
imp 11003 1312
imp 11004 89
imp 11005 89
imp 262 11006
imp 11007 89
imp 11008 89
all 11009
imp 11010 89
imp 11011 89
all 11012
imp 11013 89
imp 11014 584
all 11015
imp 11016 1329
imp 1329 11016
imp 11018 89
imp 11017 11019
imp 11020 89
imp 11000 11021
imp 10994 11022
imp 1234 11023
imp 10961 11024
all 11025
all 11026
all 11027
spec 1342 282 2372
spec 11028 127 11029
spec 10957 142 11030
spec 10904 5 11031
spec 10876 1 11032
= 7544 5
imp 11034 89
all 11035
imp 11036 89
imp 11037 89
imp 11038 5917
spec 646 282 2372
spec 11039 51 11040
mp 10833 11041 2372
mp 1552 11033 11042
mp 1553 11043 2372
imp 10463 1233
imp 4887 1233
imp 10863 10540
imp 11047 89
imp 11048 89
all 11049
imp 11050 89
imp 11051 10553
imp 11052 89
imp 11053 89
imp 11046 11054
imp 11055 89
imp 11056 89
imp 11045 11057
imp 11058 89
imp 11059 10865
imp 10668 10878
all 11061
imp 10749 1418
imp 11063 89
imp 11064 89
all 11065
imp 11066 89
imp 1234 10759
imp 10718 11068
imp 11069 89
imp 11067 11070
imp 11071 89
imp 11072 89
imp 1417 11073
imp 11074 89
imp 11075 89
imp 10735 11076
imp 11077 89
imp 11078 10906
all 11079
all 11080
spec 1449 282 2372
spec 11081 142 11082
spec 11062 5 11083
spec 11060 1 11084
mp 1609 11085 2372
mp 10849 11044 11086
imp 11059 10552
imp 10668 10659
all 11089
imp 11078 11069
all 11091
all 11092
spec 1454 282 2372
spec 11093 142 11094
spec 11090 5 11095
spec 11088 1 11096
mp 1609 11097 2372
mp 1552 11098 11042
mp 1553 11099 2372
mp 1598 11087 11100
mp 10844 2372 2372
intro 11102
intro 11103
mp 10847 11101 11104
intro 11105
dne 11106
imp 10495 10540
imp 11108 89
imp 11109 89
all 11110
imp 11111 89
imp 11112 10553
imp 11113 89
imp 11114 89
imp 10465 11115
imp 11116 89
imp 11117 89
imp 10464 11118
imp 11119 89
imp 11120 10867
imp 10645 4850
all 11122
imp 10668 11123
all 11124
imp 10749 584
all 11126
imp 11078 11127
all 11128
all 11129
spec 1461 282 2372
spec 11130 142 11131
spec 11125 127 11132
spec 11121 17 11133
mp 1570 11134 2372
mp 10843 11107 11135
mp 1329 10841 11136
imp 1586 2186
all 11138
imp 11139 5110
imp 5110 11139
imp 11141 89
imp 11140 11142
imp 1541 1542
all 11144
imp 10495 10539
all 11146
imp 10863 4846
all 11148
imp 11149 6133
imp 6133 11149
imp 11151 89
imp 11150 11152
imp 11153 89
imp 10550 11154
imp 11147 11155
imp 4888 11156
imp 10506 11157
imp 10601 4850
all 11159
imp 11160 1329
imp 1329 11160
imp 11162 89
imp 11161 11163
imp 11164 89
imp 10657 11165
imp 10878 11166
imp 10613 11167
imp 10612 11168
all 11169
imp 2615 10695
all 11171
all 11172
imp 11173 2659
imp 11174 89
imp 11175 89
imp 262 11176
imp 11177 89
imp 11178 89
all 11179
imp 11180 89
imp 11181 89
all 11182
imp 11183 89
imp 11184 584
all 11185
imp 11186 7834
imp 7834 11186
imp 11188 89
imp 11187 11189
imp 11190 89
imp 10759 11191
imp 10906 11192
imp 1234 11193
imp 10718 11194
all 11195
all 11196
spec 11028 5 11029
spec 11197 142 11198
spec 11170 127 11199
spec 11158 17 11200
mp 1552 11201 11042
mp 1553 11202 2372
imp 11120 11147
spec 11062 127 11083
spec 11204 17 11205
mp 1570 11206 2372
mp 11145 11203 11207
imp 11120 10552
spec 11090 127 11095
spec 11209 17 11210
mp 1570 11211 2372
mp 1552 11212 11042
mp 1553 11213 2372
mp 1559 11208 11214
mp 11140 2372 2372
intro 11216
intro 11217
mp 11143 11215 11218
intro 11219
dne 11220
imp 11059 11149
spec 11125 5 11132
spec 11222 1 11223
mp 1609 11224 2372
mp 11139 11221 11225
mp 5110 11137 11226
mp 1610 2372 11227
intro 11228
imp 1586 1471
imp 11230 89
imp 11231 89
all 11232
imp 11233 89
imp 1481 1598
imp 1552 11235
imp 11236 89
imp 11234 11237
imp 11238 89
imp 11239 89
imp 1469 11240
imp 11241 89
imp 11242 89
imp 1571 11243
imp 11244 89
imp 1468 1233
imp 10863 1471
imp 11247 89
imp 11248 89
all 11249
imp 11250 89
imp 1481 10550
imp 10506 11252
imp 11253 89
imp 11251 11254
imp 11255 89
imp 11256 89
imp 11246 11257
imp 11258 89
imp 11259 89
imp 11045 11260
imp 11261 89
imp 11262 1233
imp 10645 1471
imp 11264 89
imp 11265 89
all 11266
imp 11267 89
imp 1481 10657
imp 10612 11269
imp 11270 89
imp 11268 11271
imp 11272 89
imp 11273 89
imp 1469 11274
imp 11275 89
imp 11276 89
imp 10630 11277
imp 11278 89
imp 11279 1415
all 11280
spec 1496 282 2372
spec 11281 5 11282
spec 11263 1 11283
imp 206 1233
= 1379 5
imp 11286 89
imp 10863 11287
imp 11288 89
imp 11289 89
all 11290
imp 11291 89
= 5346 17
imp 11293 89
all 11294
imp 11295 89
imp 11296 89
imp 207 11297
imp 10506 11298
imp 11299 89
imp 11292 11300
imp 11301 89
imp 11302 89
imp 11285 11303
imp 11304 89
imp 11305 89
imp 11045 11306
imp 11307 89
subst 11308 142 0 2372 2372
mp 11245 11284 11309
subst 1634 5 0 11310 3541
imp 1468 1350
imp 4940 89
imp 1541 11313
imp 11314 89
imp 11315 89
all 11316
imp 11317 89
imp 1481 1559
imp 1552 11319
imp 11320 89
imp 11318 11321
imp 11322 89
imp 11323 89
imp 11312 11324
imp 11325 89
imp 11326 89
imp 1508 11327
imp 11328 89
imp 1468 1509
imp 10495 1471
imp 11331 89
imp 11332 89
all 11333
imp 11334 89
imp 11335 11254
imp 11336 89
imp 11337 89
imp 11330 11338
imp 11339 89
imp 11340 89
imp 10464 11341
imp 11342 89
imp 11343 1509
spec 11281 127 11282
spec 11344 17 11345
imp 206 1509
= 3546 5
imp 11348 89
imp 10495 11349
imp 11350 89
imp 11351 89
all 11352
imp 11353 89
= 5346 142
imp 11355 89
all 11356
imp 11357 89
imp 11358 89
imp 207 11359
imp 10506 11360
imp 11361 89
imp 11354 11362
imp 11363 89
imp 11364 89
imp 11347 11365
imp 11366 89
imp 11367 89
imp 10464 11368
imp 11369 89
subst 11370 142 0 2372 2372
mp 11329 11346 11371
subst 4020 0 5 11311 11372
mp 1610 2372 11373
intro 11374
mp 1553 11229 11375
intro 11376
dne 11377
mp 1610 2372 11378
intro 11379
imp 11059 11045
imp 10668 10630
all 11382
imp 11078 10735
all 11384
all 11385
spec 1501 282 2372
spec 11386 142 11387
spec 11383 5 11388
spec 11381 1 11389
mp 1609 11390 2372
mp 1507 11391 2372
subst 1634 5 0 11392 3541
imp 11120 10464
spec 11383 127 11388
spec 11394 17 11395
mp 1570 11396 2372
mp 1507 11397 2372
subst 4020 0 5 11393 11398
mp 1610 2372 11399
intro 11400
mp 10833 11380 11401
intro 11402
dne 11403
intro 11404
intro 11405
gen 11406
gen 11407
gen 11408
gen 11409
gen 11410
gen 11411
mp 1618 10832 11412
intro 11413
mp 1414 2372 2372
intro 11415
mp 1435 2372 2372
intro 11417
intro 11418
mp 1437 2372 11419
intro 11420
dne 11421
mp 1435 11416 11422
intro 11423
mp 1423 2372 2372
intro 11425
intro 11426
mp 1437 2372 11427
intro 11428
dne 11429
mp 1423 11424 11430
intro 11431
mp 1438 2372 2372
intro 11433
intro 11434
mp 1440 2372 11435
intro 11436
dne 11437
mp 1438 11432 11438
intro 11439
mp 1417 2372 2372
intro 11441
intro 11442
mp 1440 2372 11443
intro 11444
dne 11445
mp 1417 11440 11446
intro 11447
mp 1441 2372 2372
intro 11449
intro 11450
mp 1443 2372 11451
intro 11452
dne 11453
mp 1441 11448 11454
intro 11455
mp 1416 2372 2372
intro 11457
intro 11458
mp 1443 2372 11459
intro 11460
dne 11461
mp 1416 11456 11462
intro 11463
mp 1444 11464 2372
intro 11465
intro 11466
gen 11467
gen 11468
gen 11469
gen 11470
mp 1502 11414 11471
intro 11472
mp 1468 2372 5249
intro 11474
mp 1484 2372 2372
intro 11476
intro 11477
mp 1486 2372 11478
intro 11479
dne 11480
mp 1484 11475 11481
intro 11482
mp 1476 2372 2372
intro 11484
intro 11485
mp 1486 2372 11486
intro 11487
dne 11488
mp 1476 11483 11489
intro 11490
mp 1487 2372 2372
intro 11492
intro 11493
mp 1489 2372 11494
intro 11495
dne 11496
mp 1487 11491 11497
intro 11498
mp 1469 2372 2372
intro 11500
intro 11501
mp 1489 2372 11502
intro 11503
dne 11504
mp 1469 11499 11505
intro 11506
mp 1490 2372 2372
intro 11508
intro 11509
mp 1492 2372 11510
intro 11511
dne 11512
mp 1490 11507 11513
intro 11514
mp 1467 2372 2372
intro 11516
intro 11517
mp 1492 2372 11518
intro 11519
dne 11520
mp 1467 11515 11521
intro 11522
mp 1493 11523 2372
intro 11524
gen 11525
gen 11526
gen 11527
mp 1497 11473 11528
intro 11529
spec 582 5 2372
imp 1378 1380
imp 1570 11532
= 1379 599
imp 11534 89
imp 10495 11535
imp 11536 89
imp 11537 89
all 11538
imp 11539 89
imp 4888 11297
imp 10506 11541
imp 11542 89
imp 11540 11543
imp 11544 89
imp 11545 89
imp 10465 11546
imp 11547 89
imp 11548 89
imp 10464 11549
imp 11550 89
imp 1541 1587
imp 11551 11552
all 11553
imp 10569 1233
imp 5340 1233
imp 1180 10587
all 11557
all 11558
imp 11559 1367
imp 11560 89
imp 11561 89
imp 262 11562
imp 11563 89
imp 11564 89
all 11565
imp 11566 89
imp 11567 89
all 11568
imp 11569 89
= 1379 606
imp 11571 89
imp 11570 11572
imp 11573 89
imp 11574 89
all 11575
imp 11576 89
= 5490 17
imp 11578 89
all 11579
imp 11580 89
imp 11581 89
imp 10613 11582
imp 10612 11583
imp 11584 89
imp 11577 11585
imp 11586 89
imp 11587 89
imp 11556 11588
imp 11589 89
imp 11590 89
imp 11555 11591
imp 11592 89
imp 10538 10539
imp 11593 11594
all 11595
all 11596
imp 10678 1233
imp 1180 10695
all 11599
all 11600
imp 11601 1367
imp 11602 89
imp 11603 89
imp 262 11604
imp 11605 89
imp 11606 89
all 11607
imp 11608 89
imp 11609 89
all 11610
imp 11611 89
imp 11612 1381
imp 11613 89
imp 11614 89
all 11615
imp 11616 89
= 7230 17
imp 11618 89
all 11619
imp 11620 89
imp 11621 89
imp 1387 11622
imp 10718 11623
imp 11624 89
imp 11617 11625
imp 11626 89
imp 11627 89
imp 1351 11628
imp 11629 89
imp 11630 89
imp 11598 11631
imp 11632 89
imp 10645 1280
imp 11633 11634
all 11635
all 11636
all 11637
spec 1409 142 2372
spec 11638 127 11639
spec 11597 17 11640
spec 11554 5 11641
spec 11533 1 11642
mp 1403 11643 2372
mp 1224 11644 2372
mp 1280 11531 11645
intro 11646
intro 11647
gen 11648
intro 11649
gen 11650
gen 11651
gen 11652
gen 11653
mp 1462 11530 11654
intro 11655
mp 1427 2372 2372
mp 1234 11657 2372
intro 11658
mp 1435 11659 11422
intro 11660
mp 1423 11661 11430
intro 11662
mp 1438 11663 11438
intro 11664
mp 1417 11665 11446
intro 11666
mp 1441 11667 11454
intro 11668
mp 1416 11669 11462
intro 11670
mp 1444 11671 2372
intro 11672
intro 11673
intro 11674
gen 11675
gen 11676
gen 11677
gen 11678
mp 1455 11656 11679
intro 11680
intro 11645
gen 11682
intro 11683
gen 11684
gen 11685
gen 11686
gen 11687
mp 1450 11681 11688
intro 11689
= 4489 142
imp 1354 1199
imp 11692 89
imp 11693 89
imp 262 11694
imp 11695 89
imp 11696 89
all 11697
imp 11698 89
imp 11699 89
all 11700
imp 11701 89
imp 1530 2810
imp 11703 89
imp 11704 89
imp 262 11705
imp 11706 89
imp 11707 89
all 11708
imp 11709 89
imp 11710 89
all 11711
imp 11712 89
imp 1541 119
imp 11713 11714
imp 10484 2635
imp 11716 89
imp 11717 89
imp 262 11718
imp 11719 89
imp 11720 89
all 11721
imp 11722 89
imp 11723 89
all 11724
imp 11725 89
imp 10495 119
imp 11726 11727
all 11728
imp 10634 1082
imp 11730 89
imp 11731 89
imp 262 11732
imp 11733 89
imp 11734 89
all 11735
imp 11736 89
imp 11737 89
all 11738
imp 11739 89
imp 10645 119
imp 11740 11741
all 11742
all 11743
spec 1098 282 2372
spec 11744 127 11745
spec 11729 1 11746
spec 11715 5 11747
mp 1378 11748 2372
mp 11702 11749 2372
subst 1542 1 5 11750 2372
intro 11751
mp 1380 2372 2372
intro 11753
intro 11754
mp 1382 2372 11755
intro 11756
dne 11757
mp 1380 11752 11758
intro 11759
mp 1378 2372 2372
intro 11761
intro 11762
mp 1382 2372 11763
intro 11764
dne 11765
mp 1378 11760 11766
intro 11767
mp 1383 11768 2372
mp 11691 2372 11769
intro 11770
gen 11771
mp 1385 2372 11772
intro 11773
dne 11774
intro 11775
mp 1394 2372 2372
intro 11777
intro 11778
mp 1396 2372 11779
intro 11780
dne 11781
mp 1394 11776 11782
intro 11783
mp 1386 2372 2372
intro 11785
intro 11786
mp 1396 2372 11787
intro 11788
dne 11789
mp 1386 11784 11790
intro 11791
mp 1397 2372 2372
intro 11793
intro 11794
mp 1399 2372 11795
intro 11796
dne 11797
mp 1397 11792 11798
intro 11799
mp 1351 2372 2372
intro 11801
intro 11802
mp 1399 2372 11803
intro 11804
dne 11805
mp 1351 11800 11806
intro 11807
mp 1400 2372 2372
intro 11809
intro 11810
mp 1402 2372 11811
intro 11812
dne 11813
mp 1400 11808 11814
intro 11815
mp 1349 2372 2372
intro 11817
intro 11818
mp 1402 2372 11819
intro 11820
dne 11821
mp 1349 11816 11822
intro 11823
mp 1403 11824 2372
intro 11825
intro 11826
gen 11827
gen 11828
gen 11829
gen 11830
gen 11831
mp 1410 11690 11832
intro 11833
imp 1279 89
all 11835
imp 770 1527
all 11837
all 11838
imp 11839 864
imp 11840 89
imp 11841 89
imp 262 11842
imp 11843 89
imp 11844 89
all 11845
imp 11846 89
imp 11847 89
all 11848
imp 11849 89
imp 11850 89
all 11851
imp 11852 89
spec 922 142 2372
spec 11853 5 11854
imp 2615 1527
all 11856
all 11857
imp 11858 2659
imp 11859 89
imp 11860 89
imp 262 11861
imp 11862 89
imp 11863 89
all 11864
imp 11865 89
imp 11866 89
all 11867
imp 11868 89
imp 11869 89
all 11870
imp 770 10481
all 11872
all 11873
imp 11874 864
imp 11875 89
imp 11876 89
imp 262 11877
imp 11878 89
imp 11879 89
all 11880
imp 11881 89
imp 11882 89
all 11883
imp 11884 89
imp 11885 89
all 11886
imp 11887 89
spec 922 282 2372
spec 11888 142 11889
= 7114 282
imp 11891 89
all 11892
imp 11893 89
= 7114 2206
imp 11895 89
all 11896
imp 11897 89
* 7281 1
= 11899 163
imp 11900 89
all 11901
imp 11902 89
imp 11903 10656
imp 1234 11904
* 161 1
= 11906 1984
imp 11907 89
all 11908
imp 11909 89
imp 11910 927
imp 1387 11911
all 11912
spec 1243 5 2372
spec 11913 599 11914
spec 11905 17 11915
subst 4939 4489 142 2372 4945
subst 6142 4489 0 4943 11917
mp 1509 2372 11918
intro 11919
mp 4670 11916 11920
= 11899 5
imp 11922 89
all 11923
imp 11924 89
subst 11925 142 4489 11917 2372
mp 11898 11921 11926
mp 10510 2372 11927
intro 11928
= 7114 5
imp 11930 89
all 11931
imp 11932 89
= 11899 17
imp 11934 89
all 11935
imp 11936 89
imp 927 11925
imp 11937 11938
* 7462 1
= 11940 17
imp 11941 89
all 11942
imp 11943 89
= 11940 5
imp 11945 89
all 11946
imp 11947 89
imp 927 11948
imp 11944 11949
all 11950
spec 935 937 2372
spec 11951 1 11952
spec 11939 142 11953
imp 3899 1527
all 11955
all 11956
s 7462
+ 11958 1
= 11959 3905
imp 11960 89
all 11961
imp 11962 89
+ 3910 7462
= 17 11964
imp 11965 89
all 11966
imp 11967 89
imp 11968 89
imp 11963 11969
imp 11970 89
imp 11971 89
imp 11957 11972
imp 11973 89
imp 11974 89
imp 262 11975
imp 11976 89
imp 11977 89
all 11978
imp 11979 89
imp 11980 89
all 11981
imp 11982 89
= 649 599
imp 11984 89
all 11985
imp 11986 89
= 2496 606
imp 11988 89
all 11989
imp 11990 89
imp 3975 10481
all 11992
all 11993
* 282 1249
s 11995
+ 11996 1
= 11997 3981
imp 11998 89
all 11999
imp 12000 89
+ 3986 11995
= 17 12002
imp 12003 89
all 12004
imp 12005 89
imp 12006 89
imp 12001 12007
imp 12008 89
imp 12009 89
imp 11994 12010
imp 12011 89
imp 12012 89
imp 262 12013
imp 12014 89
imp 12015 89
all 12016
imp 12017 89
imp 12018 89
all 12019
imp 12020 89
imp 2829 10481
all 12022
all 12023
imp 12024 4071
imp 12025 89
imp 12026 89
imp 262 12027
imp 12028 89
imp 12029 89
all 12030
imp 12031 89
imp 12032 89
all 12033
imp 12034 89
imp 12035 11925
imp 12021 12036
imp 11991 12037
= 2584 777
imp 12039 89
all 12040
imp 12041 89
imp 9378 10587
all 12043
all 12044
= 649 9387
imp 12046 89
all 12047
imp 12048 89
+ 9392 142
= 17 12050
imp 12051 89
all 12052
imp 12053 89
imp 12054 89
imp 12049 12055
imp 12056 89
imp 12057 89
imp 12045 12058
imp 12059 89
imp 12060 89
imp 262 12061
imp 12062 89
imp 12063 89
all 12064
imp 12065 89
imp 12066 89
all 12067
imp 12068 89
imp 10910 10587
all 12070
all 12071
imp 12072 10929
imp 12073 89
imp 12074 89
imp 262 12075
imp 12076 89
imp 12077 89
all 12078
imp 12079 89
imp 12080 89
all 12081
imp 12082 89
imp 12083 927
imp 12069 12084
imp 12042 12085
all 12086
= 6234 127
imp 12088 89
all 12089
imp 12090 89
imp 9620 10695
all 12092
all 12093
* 9831 5
s 12095
= 649 12096
imp 12097 89
all 12098
imp 12099 89
* 1 12096
+ 12101 142
= 17 12102
imp 12103 89
all 12104
imp 12105 89
imp 12106 89
imp 12100 12107
imp 12108 89
imp 12109 89
imp 12094 12110
imp 12111 89
imp 12112 89
imp 262 12113
imp 12114 89
imp 12115 89
all 12116
imp 12117 89
imp 12118 89
all 12119
imp 12120 89
imp 10749 927
imp 12121 12122
imp 12091 12123
all 12124
all 12125
imp 1180 10978
all 12127
all 12128
imp 12129 1199
imp 12130 89
imp 12131 89
imp 262 12132
imp 12133 89
imp 12134 89
all 12135
imp 12136 89
imp 12137 89
all 12138
imp 12139 89
imp 10992 927
imp 12140 12141
imp 147 12142
all 12143
all 12144
all 12145
spec 1231 599 2372
spec 12146 386 12147
spec 12126 282 12148
spec 12087 937 12149
spec 12038 1 12150
= 1503 142
imp 12152 89
all 12153
imp 12154 89
imp 12155 89
spec 11039 127 11040
mp 12156 12157 2372
mp 11987 12151 12158
imp 1180 1527
all 12160
all 12161
imp 12162 1199
imp 12163 89
imp 12164 89
imp 262 12165
imp 12166 89
imp 12167 89
all 12168
imp 12169 89
imp 12170 89
all 12171
imp 12172 89
imp 1292 10481
all 12174
all 12175
imp 12176 1312
imp 12177 89
imp 12178 89
imp 262 12179
imp 12180 89
imp 12181 89
all 12182
imp 12183 89
imp 12184 89
all 12185
imp 12186 89
* 127 1249
s 12188
+ 12189 1
= 12190 3981
imp 12191 89
all 12192
imp 12193 89
+ 3986 12188
= 17 12195
imp 12196 89
all 12197
imp 12198 89
imp 12199 89
imp 12194 12200
imp 12201 89
imp 12202 89
imp 11994 12203
imp 12204 89
imp 12205 89
imp 262 12206
imp 12207 89
imp 12208 89
all 12209
imp 12210 89
imp 12211 89
all 12212
imp 12213 89
imp 12187 12214
imp 770 10587
all 12216
all 12217
imp 12218 864
imp 12219 89
imp 12220 89
imp 262 12221
imp 12222 89
imp 12223 89
all 12224
imp 12225 89
imp 12226 89
all 12227
imp 12228 89
imp 880 10587
all 12230
all 12231
* 127 1511
s 12233
+ 12234 1
= 12235 889
imp 12236 89
all 12237
imp 12238 89
+ 894 12233
= 17 12240
imp 12241 89
all 12242
imp 12243 89
imp 12244 89
imp 12239 12245
imp 12246 89
imp 12247 89
imp 12232 12248
imp 12249 89
imp 12250 89
imp 262 12251
imp 12252 89
imp 12253 89
all 12254
imp 12255 89
imp 12256 89
all 12257
imp 12258 89
imp 12229 12259
all 12260
spec 917 599 2372
spec 12261 127 12262
spec 12215 5 12263
mp 12173 12264 2372
mp 11983 12159 12265
mp 11869 12266 2372
mp 11933 11954 12267
imp 12035 2186
spec 12269 1 2372
mp 11869 12270 2372
mp 455 12268 12271
mp 11894 11929 12272
intro 12273
imp 12187 1542
spec 12275 5 2372
mp 12173 12276 2372
mp 11691 12274 12277
mp 89 2372 12278
intro 12279
gen 12280
mp 11871 11890 12281
intro 12282
dne 12283
mp 89 2372 12284
intro 12285
gen 12286
mp 11836 11855 12287
intro 12288
dne 12289
intro 12290
dne 12291
intro 12292
mp 1330 2372 12293
imp 12162 1367
imp 12295 89
imp 12296 89
imp 262 12297
imp 12298 89
imp 12299 89
all 12300
imp 12301 89
imp 12302 89
all 12303
imp 12304 89
imp 12305 89
all 12306
spec 11888 17 11889
imp 927 1432
imp 2443 12309
all 12310
spec 935 5 2372
spec 12311 1 12312
spec 933 142 12313
imp 11858 2635
imp 12315 89
imp 12316 89
imp 262 12317
imp 12318 89
imp 12319 89
all 12320
imp 12321 89
imp 12322 89
all 12323
imp 12324 89
= 7544 282
imp 12326 89
all 12327
imp 12328 89
= 2496 2835
imp 12330 89
all 12331
imp 12332 89
+ 2840 282
= 17 12334
imp 12335 89
all 12336
imp 12337 89
imp 12338 89
imp 12333 12339
imp 12340 89
imp 12341 89
imp 12024 12342
imp 12343 89
imp 12344 89
imp 262 12345
imp 12346 89
imp 12347 89
all 12348
imp 12349 89
imp 12350 89
all 12351
imp 12352 89
imp 12187 931
imp 12353 12354
imp 12329 12355
= 7599 599
imp 12357 89
all 12358
imp 12359 89
= 649 10915
imp 12361 89
all 12362
imp 12363 89
+ 10920 142
= 17 12365
imp 12366 89
all 12367
imp 12368 89
imp 12369 89
imp 12364 12370
imp 12371 89
imp 12372 89
imp 12072 12373
imp 12374 89
imp 12375 89
imp 262 12376
imp 12377 89
imp 12378 89
all 12379
imp 12380 89
imp 12381 89
all 12382
imp 12383 89
imp 2615 10587
all 12385
all 12386
imp 12387 2659
imp 12388 89
imp 12389 89
imp 262 12390
imp 12391 89
imp 12392 89
all 12393
imp 12394 89
imp 12395 89
all 12396
imp 12397 89
imp 12398 927
imp 12384 12399
imp 12360 12400
all 12401
= 10674 127
imp 12403 89
all 12404
imp 12405 89
= 184 9728
imp 12407 89
all 12408
imp 12409 89
imp 12410 10695
all 12411
all 12412
* 9616 5
s 12414
= 649 12415
imp 12416 89
all 12417
imp 12418 89
* 1 12415
+ 12420 142
= 17 12421
imp 12422 89
all 12423
imp 12424 89
imp 12425 89
imp 12419 12426
imp 12427 89
imp 12428 89
imp 12413 12429
imp 12430 89
imp 12431 89
imp 262 12432
imp 12433 89
imp 12434 89
all 12435
imp 12436 89
imp 12437 89
all 12438
imp 12439 89
imp 12440 12122
imp 12406 12441
all 12442
all 12443
spec 12146 282 12147
spec 12444 127 12445
spec 12402 5 12446
spec 12356 1 12447
mp 12155 12448 2372
mp 12325 12449 2372
mp 12305 12450 2372
mp 927 12314 12451
spec 453 17 2372
spec 12275 1 2372
mp 12305 12454 2372
mp 1380 12453 12455
intro 12456
mp 455 12452 12457
mp 6578 2372 12458
intro 12459
gen 12460
mp 12307 12308 12461
intro 12462
dne 12463
intro 12464
gen 12465
intro 12466
mp 1331 12294 12467
intro 12468
intro 12469
intro 12470
intro 12471
intro 12472
gen 12473
gen 12474
gen 12475
gen 12476
gen 12477
mp 1343 11834 12478
intro 12479
spec 343 1 2372
= 142 208
imp 12482 89
all 12483
spec 213 127 2372
mp 1387 12485 2372
= 163 17
* 163 208
= 12488 235
* 161 208
* 127 208
= 12490 12491
= 161 127
imp 12492 12493
* 1138 208
= 12495 236
= 1138 5
imp 12496 12497
all 12498
spec 244 163 2372
spec 12499 17 12500
spec 12494 1 12501
= 11906 341
* 161 282
= 12504 1
* 5872 17
= 12506 1
spec 3576 17 3577
subst 12507 161 2201 12508 2372
* 5 4457
= 1 12506
* 4759 17
= 12512 1
* 142 2196
= 12514 1
* 3571 142
* 2201 1
* 17 1428
= 12517 12518
spec 7066 127 7067
spec 12519 142 12520
= 12504 3575
spec 4987 5 4988
refl 5037
law 12524
subst 12522 163 3571 12523 12525
= 1 12504
* 142 70
= 11906 12528
spec 5013 5 5014
spec 12529 142 12530
subst 12527 5037 5028 12531 12525
subst 12515 5037 12516 12526 12532
subst 12515 12516 12510 12521 12533
* 142 4824
= 12535 1428
spec 3576 5 3577
refl 5054
law 12538
subst 12536 1984 4717 12537 12539
* 4759 1
* 142 1283
= 12541 12542
spec 5013 142 5014
spec 12543 5 12544
subst 12513 5054 5028 12540 12545
subst 12513 5028 12510 12534 12546
= 12506 1379
spec 3576 127 3577
refl 4970
law 12550
subst 12548 2078 4457 12549 12551
subst 12507 5025 12510 12547 12552
subst 12511 4970 12510 12553 12551
subst 12505 12516 12510 12521 12526
subst 12505 12510 4970 12554 12555
subst 12505 4970 2201 12509 12556
subst 12503 142 208 2372 12557
mp 12489 12502 12558
mp 12487 2372 12559
intro 12560
gen 12561
mp 12484 12486 12562
intro 12563
dne 12564
mp 924 12481 12565
intro 12566
mp 345 2372 12567
intro 12568
gen 12569
mp 1238 2372 12570
intro 12571
dne 12572
intro 12573
intro 12574
gen 12575
gen 12576
gen 12577
mp 1244 12480 12578
intro 12579
spec 11888 1 11889
imp 1530 3013
imp 12582 89
imp 12583 89
imp 262 12584
imp 12585 89
imp 12586 89
all 12587
imp 12588 89
imp 12589 89
all 12590
imp 12591 89
s 7979
+ 12593 1
= 12594 1298
imp 12595 89
all 12596
imp 12597 89
+ 1303 7979
= 17 12599
imp 12600 89
all 12601
imp 12602 89
imp 12603 89
imp 12598 12604
imp 12605 89
imp 12606 89
imp 1530 12607
imp 12608 89
imp 12609 89
imp 262 12610
imp 12611 89
imp 12612 89
all 12613
imp 12614 89
imp 12615 89
all 12616
imp 12617 89
* 606 142
s 12619
+ 12620 1
= 12621 2621
imp 12622 89
all 12623
imp 12624 89
+ 2626 12619
= 17 12626
imp 12627 89
all 12628
imp 12629 89
imp 12630 89
imp 12625 12631
imp 12632 89
imp 12633 89
imp 10484 12634
imp 12635 89
imp 12636 89
imp 262 12637
imp 12638 89
imp 12639 89
all 12640
imp 12641 89
imp 12642 89
all 12643
imp 12644 89
imp 10495 4188
imp 12645 12646
imp 10881 2849
imp 12648 89
imp 12649 89
imp 262 12650
imp 12651 89
imp 12652 89
all 12653
imp 12654 89
imp 12655 89
all 12656
imp 12657 89
imp 10892 119
imp 12658 12659
all 12660
imp 10738 1082
imp 12662 89
imp 12663 89
imp 262 12664
imp 12665 89
imp 12666 89
all 12667
imp 12668 89
imp 12669 89
all 12670
imp 12671 89
imp 10749 119
imp 12672 12673
all 12674
all 12675
spec 1098 599 2372
spec 12676 142 12677
spec 12661 341 12678
spec 12647 17 12679
imp 598 10481
all 12681
all 12682
= 12621 3076
imp 12684 89
all 12685
imp 12686 89
+ 3081 12619
= 17 12688
imp 12689 89
all 12690
imp 12691 89
imp 12692 89
imp 12687 12693
imp 12694 89
imp 12695 89
imp 12683 12696
imp 12697 89
imp 12698 89
imp 262 12699
imp 12700 89
imp 12701 89
all 12702
imp 12703 89
imp 12704 89
all 12705
imp 12706 89
+ 1511 606
= 184 12708
imp 12709 89
all 12710
imp 12711 89
imp 12712 10481
all 12713
all 12714
s 6914
+ 12716 1
s 2887
* 12718 5
s 12719
= 12717 12720
imp 12721 89
all 12722
imp 12723 89
* 1 12720
+ 12725 6914
= 17 12726
imp 12727 89
all 12728
imp 12729 89
imp 12730 89
imp 12724 12731
imp 12732 89
imp 12733 89
imp 12715 12734
imp 12735 89
imp 12736 89
imp 262 12737
imp 12738 89
imp 12739 89
all 12740
imp 12741 89
imp 12742 89
all 12743
imp 12744 89
imp 10538 12745
imp 3030 10587
all 12747
all 12748
s 5960
+ 12750 1
= 12751 3037
imp 12752 89
all 12753
imp 12754 89
+ 3042 5960
= 17 12756
imp 12757 89
all 12758
imp 12759 89
imp 12760 89
imp 12755 12761
imp 12762 89
imp 12763 89
imp 12749 12764
imp 12765 89
imp 12766 89
imp 262 12767
imp 12768 89
imp 12769 89
all 12770
imp 12771 89
imp 12772 89
all 12773
imp 12774 89
imp 12229 12775
all 12776
= 2584 2621
imp 12778 89
all 12779
imp 12780 89
+ 2626 599
= 17 12782
imp 12783 89
all 12784
imp 12785 89
imp 12786 89
imp 12781 12787
imp 12788 89
imp 12789 89
imp 11858 12790
imp 12791 89
imp 12792 89
imp 262 12793
imp 12794 89
imp 12795 89
all 12796
imp 12797 89
imp 12798 89
all 12799
imp 12800 89
imp 770 10695
all 12802
all 12803
imp 12804 864
imp 12805 89
imp 12806 89
imp 262 12807
imp 12808 89
imp 12809 89
all 12810
imp 12811 89
imp 12812 89
all 12813
imp 12814 89
+ 9728 599
= 184 12816
imp 12817 89
all 12818
imp 12819 89
imp 12820 10695
all 12821
all 12822
+ 1511 142
s 12824
* 12825 5
s 12826
= 1140 12827
imp 12828 89
all 12829
imp 12830 89
* 1 12827
+ 12832 1138
= 17 12833
imp 12834 89
all 12835
imp 12836 89
imp 12837 89
imp 12831 12838
imp 12839 89
imp 12840 89
imp 12823 12841
imp 12842 89
imp 12843 89
imp 262 12844
imp 12845 89
imp 12846 89
all 12847
imp 12848 89
imp 12849 89
all 12850
imp 12851 89
imp 12815 12852
all 12853
all 12854
imp 12035 12855
imp 770 10978
all 12857
all 12858
imp 12859 864
imp 12860 89
imp 12861 89
imp 262 12862
imp 12863 89
imp 12864 89
all 12865
imp 12866 89
imp 12867 89
all 12868
imp 12869 89
imp 1134 10978
all 12871
all 12872
imp 12873 1158
imp 12874 89
imp 12875 89
imp 262 12876
imp 12877 89
imp 12878 89
all 12879
imp 12880 89
imp 12881 89
all 12882
imp 12883 89
imp 12870 12884
all 12885
all 12886
imp 12229 12887
all 12888
spec 1175 599 2372
spec 12889 282 12890
spec 12856 127 12891
mp 12801 12892 2372
spec 12777 5 12893
spec 12746 1 12894
mp 11850 12895 2372
subst 12707 562 142 2372 12896
mp 12618 12680 12897
mp 12592 12898 2372
= 341 341
= 1428 1984
imp 12901 89
spec 12902 1 2372
mp 12900 12903 4192
intro 12904
subst 1287 341 17 12899 12905
mp 2010 2372 12906
intro 12907
gen 12908
mp 11852 12581 12909
intro 12910
dne 12911
mp 345 2372 12912
intro 12913
gen 12914
mp 146 2372 12915
intro 12916
dne 12917
intro 12918
intro 12919
intro 12920
gen 12921
gen 12922
gen 12923
gen 12924
gen 12925
mp 1232 12580 12926
intro 12927
imp 880 1115
all 12929
all 12930
imp 12931 996
imp 12932 89
imp 12933 89
imp 262 12934
imp 12935 89
imp 12936 89
all 12937
imp 12938 89
imp 12939 89
all 12940
imp 12941 89
imp 3127 1115
all 12943
all 12944
= 1140 3134
imp 12946 89
all 12947
imp 12948 89
+ 3139 1138
= 17 12950
imp 12951 89
all 12952
imp 12953 89
imp 12954 89
imp 12949 12955
imp 12956 89
imp 12957 89
imp 12945 12958
imp 12959 89
imp 12960 89
imp 262 12961
imp 12962 89
imp 12963 89
all 12964
imp 12965 89
imp 12966 89
all 12967
imp 12968 89
imp 12942 12969
all 12970
imp 1171 12971
all 12972
imp 10788 968
imp 12974 89
imp 12975 89
imp 262 12976
imp 12977 89
imp 12978 89
all 12979
imp 12980 89
imp 12981 89
all 12982
imp 12983 89
imp 3168 1027
all 12985
all 12986
s 2078
+ 12988 1
= 12989 3175
imp 12990 89
all 12991
imp 12992 89
+ 3180 2078
= 17 12994
imp 12995 89
all 12996
imp 12997 89
imp 12998 89
imp 12993 12999
imp 13000 89
imp 13001 89
imp 12987 13002
imp 13003 89
imp 13004 89
imp 262 13005
imp 13006 89
imp 13007 89
all 13008
imp 13009 89
imp 13010 89
all 13011
imp 13012 89
imp 12984 13013
all 13014
ind 1171
+ 777 0
= 184 13017
imp 13018 89
all 13019
imp 13020 89
imp 13021 1115
all 13022
all 13023
+ 599 0
s 13025
* 13026 5
s 13027
= 752 13028
imp 13029 89
all 13030
imp 13031 89
* 1 13028
+ 13033 127
= 17 13034
imp 13035 89
all 13036
imp 13037 89
imp 13038 89
imp 13032 13039
imp 13040 89
imp 13041 89
imp 13024 13042
imp 13043 89
imp 13044 89
imp 262 13045
imp 13046 89
imp 13047 89
all 13048
imp 13049 89
imp 13050 89
all 13051
imp 13052 89
= 1 69
imp 10406 980
spec 982 127 2372
spec 13055 1 13056
mp 12984 13057 2372
subst 1779 1 51 13058 3880
spec 53 5 2372
subst 5144 51 1 13059 13060
refl 59
law 13062
subst 13054 59 5 13061 13063
imp 598 1115
all 13065
all 13066
imp 13067 3090
imp 13068 89
imp 13069 89
imp 262 13070
imp 13071 89
imp 13072 89
all 13073
imp 13074 89
imp 13075 89
all 13076
imp 13077 89
= 1 5626
refl 3240
law 13080
subst 13079 3240 17 3242 13081
subst 13078 17 3240 13082 2372
subst 13053 5 59 13064 13083
intro 13084
gen 13085
mp 13015 13016 13086
= 5 3575
imp 13088 89
imp 1279 13089
imp 13090 89
imp 13091 89
all 13092
imp 3786 1265
all 13094
all 13095
imp 13096 3830
imp 13097 89
imp 13098 89
imp 262 13099
imp 13100 89
imp 13101 89
all 13102
imp 13103 89
imp 13104 89
all 13105
imp 13106 89
= 5 6949
imp 13108 89
imp 12305 13109
imp 13110 89
imp 13111 89
all 13112
imp 13113 89
imp 13107 13114
imp 880 1527
all 13116
all 13117
imp 13118 996
imp 13119 89
imp 13120 89
imp 262 13121
imp 13122 89
imp 13123 89
all 13124
imp 13125 89
imp 13126 89
all 13127
imp 13128 89
= 5 6942
imp 13130 89
imp 10538 13131
imp 13132 89
imp 13133 89
all 13134
imp 13135 89
imp 13129 13136
all 13137
spec 1068 142 2372
spec 13138 5 13139
spec 13115 1 13140
mp 12942 13141 2372
+ 810 1296
= 184 13143
imp 13144 89
all 13145
imp 13146 89
imp 13147 1265
all 13148
all 13149
* 599 142
s 13151
+ 13152 1
+ 606 650
s 13154
* 13155 5
s 13156
= 13153 13157
imp 13158 89
all 13159
imp 13160 89
* 1 13157
+ 13162 13151
= 17 13163
imp 13164 89
all 13165
imp 13166 89
imp 13167 89
imp 13161 13168
imp 13169 89
imp 13170 89
imp 13150 13171
imp 13172 89
imp 13173 89
imp 262 13174
imp 13175 89
imp 13176 89
all 13177
imp 13178 89
imp 13179 89
all 13180
imp 13181 89
+ 1249 2619
= 184 13183
imp 13184 89
all 13185
imp 13186 89
imp 13187 1527
all 13188
all 13189
s 3123
* 13191 5
s 13192
= 752 13193
imp 13194 89
all 13195
imp 13196 89
* 1 13193
+ 13198 127
= 17 13199
imp 13200 89
all 13201
imp 13202 89
imp 13203 89
imp 13197 13204
imp 13205 89
imp 13206 89
imp 13190 13207
imp 13208 89
imp 13209 89
imp 262 13210
imp 13211 89
imp 13212 89
all 13213
imp 13214 89
imp 13215 89
all 13216
imp 13217 89
* 341 282
* 1984 599
= 13220 1
* 127 3575
* 142 937
= 13223 1428
subst 1634 5 3575 2372 3541
refl 13222
law 13226
subst 13224 3575 5 13225 13227
* 1 884
= 1 13223
= 13223 1
* 1058 282
spec 4996 282 4998
= 13220 6949
refl 13219
law 13235
subst 13234 341 1058 5003 13236
= 1 13220
spec 5009 282 5015
subst 13238 13219 13222 13239 13236
subst 13231 13219 13232 13237 13240
subst 13231 13232 13229 13233 13241
subst 13230 13222 13229 13242 13227
subst 13221 13232 13229 13233 13237
subst 13221 13229 13222 13243 13244
subst 13221 13222 163 13228 13245
imp 598 1527
all 13247
all 13248
* 12619 810
s 13250
+ 13251 1
= 13252 3076
imp 13253 89
all 13254
imp 13255 89
+ 3081 13250
= 17 13257
imp 13258 89
all 13259
imp 13260 89
imp 13261 89
imp 13256 13262
imp 13263 89
imp 13264 89
imp 13249 13265
imp 13266 89
imp 13267 89
imp 262 13268
imp 13269 89
imp 13270 89
all 13271
imp 13272 89
imp 13273 89
all 13274
imp 13275 89
+ 282 386
= 1 13277
= 13277 1
+ 282 3426
= 13280 1
+ 51 3401
= 13282 319
refl 3492
law 13284
subst 13283 148 3423 3678 13285
+ 282 319
+ 51 1344
= 13287 13288
spec 7301 51 7302
spec 13289 17 13290
subst 13281 3492 3552 13286 13291
= 13277 1344
= 386 1
spec 7344 51 7345
= 1 3438
= 3438 1
s 5626
= 13298 208
refl 3519
law 13300
subst 13299 3240 17 3242 13301
addS 17 0
law 13303
subst 13297 3519 183 13302 13304
refl 3514
law 13306
subst 13296 3514 183 13305 13307
subst 13294 3514 3488 13295 13308
refl 3416
law 13310
subst 13293 183 3488 13309 13311
subst 13279 3489 3552 13292 13312
subst 13278 3416 3552 13313 13311
subst 3625 3552 3416 13314 3683
imp 3253 1265
all 13316
all 13317
= 12594 3260
imp 13319 89
all 13320
imp 13321 89
+ 3265 7979
= 17 13323
imp 13324 89
all 13325
imp 13326 89
imp 13327 89
imp 13322 13328
imp 13329 89
imp 13330 89
imp 13318 13331
imp 13332 89
imp 13333 89
imp 262 13334
imp 13335 89
imp 13336 89
all 13337
imp 13338 89
imp 13339 89
all 13340
imp 13341 89
imp 3370 1527
all 13343
all 13344
imp 13345 3389
imp 13346 89
imp 13347 89
imp 262 13348
imp 13349 89
imp 13350 89
all 13351
imp 13352 89
imp 13353 89
all 13354
imp 13355 89
s 3366
= 184 13357
imp 13358 89
all 13359
imp 13360 89
imp 13361 1527
all 13362
all 13363
s 7424
+ 13365 1
s 3294
* 13367 5
s 13368
= 13366 13369
imp 13370 89
all 13371
imp 13372 89
* 1 13369
+ 13374 7424
= 17 13375
imp 13376 89
all 13377
imp 13378 89
imp 13379 89
imp 13373 13380
imp 13381 89
imp 13382 89
imp 13364 13383
imp 13384 89
imp 13385 89
imp 262 13386
imp 13387 89
imp 13388 89
all 13389
imp 13390 89
imp 13391 89
all 13392
imp 13393 89
imp 13356 13394
imp 880 10481
all 13396
all 13397
= 12190 889
imp 13399 89
all 13400
imp 13401 89
+ 894 12188
= 17 13403
imp 13404 89
all 13405
imp 13406 89
imp 13407 89
imp 13402 13408
imp 13409 89
imp 13410 89
imp 13398 13411
imp 13412 89
imp 13413 89
imp 262 13414
imp 13415 89
imp 13416 89
all 13417
imp 13418 89
imp 13419 89
all 13420
imp 13421 89
imp 11885 13422
all 13423
spec 917 282 2372
spec 13424 148 13425
spec 13395 341 13426
= 12717 3375
imp 13428 89
all 13429
imp 13430 89
+ 3380 6914
= 17 13432
imp 13433 89
all 13434
imp 13435 89
imp 13436 89
imp 13431 13437
imp 13438 89
imp 13439 89
imp 13345 13440
imp 13441 89
imp 13442 89
imp 262 13443
imp 13444 89
imp 13445 89
all 13446
imp 13447 89
imp 13448 89
all 13449
imp 13450 89
imp 12305 13451
spec 13452 1 2372
mp 1279 13453 2372
mp 13342 13427 13454
subst 13276 3286 3416 13315 13455
subst 13218 13219 163 13246 13456
intro 13457
mp 13088 2372 2372
intro 13459
intro 13460
mp 13090 2372 13461
intro 13462
dne 13463
mp 13088 13458 13464
intro 13465
mp 1279 2372 2372
intro 13467
intro 13468
mp 13090 2372 13469
intro 13470
dne 13471
mp 1279 13466 13472
intro 13473
mp 13091 13474 2372
mp 13182 2372 13475
intro 13476
gen 13477
mp 13093 13142 13478
intro 13479
dne 13480
intro 13481
gen 13482
intro 13483
gen 13484
mp 12973 13087 13485
intro 13486
gen 13487
gen 13488
gen 13489
mp 1176 12928 13490
intro 13491
imp 3786 1027
all 13493
all 13494
imp 13495 3806
imp 13496 89
imp 13497 89
imp 262 13498
imp 13499 89
imp 13500 89
all 13501
imp 13502 89
imp 13503 89
all 13504
imp 13505 89
imp 13495 3830
imp 13507 89
imp 13508 89
imp 262 13509
imp 13510 89
imp 13511 89
all 13512
imp 13513 89
imp 13514 89
all 13515
imp 13516 89
imp 13517 119
imp 13506 13518
all 13519
all 13520
imp 1097 13521
all 13522
imp 266 860
all 13524
all 13525
imp 13526 3860
imp 13527 89
imp 13528 89
imp 262 13529
imp 13530 89
imp 13531 89
all 13532
imp 13533 89
imp 13534 89
all 13535
imp 13536 89
imp 13526 968
imp 13538 89
imp 13539 89
imp 262 13540
imp 13541 89
imp 13542 89
all 13543
imp 13544 89
imp 13545 89
all 13546
imp 13547 89
imp 13548 119
imp 13537 13549
all 13550
all 13551
ind 1097
imp 12984 980
spec 982 17 2372
spec 13554 1 13555
mp 13548 13556 2372
subst 1779 1 51 13557 3880
spec 13554 5 13555
mp 13537 13559 2372
subst 2093 51 1 13558 13560
intro 13561
intro 13562
gen 13563
gen 13564
mp 13552 13553 13565
imp 1183 1367
imp 13567 89
imp 13568 89
imp 262 13569
imp 13570 89
imp 13571 89
all 13572
imp 13573 89
imp 13574 89
all 13575
imp 13576 89
= 17 3546
imp 13578 89
imp 13577 13579
imp 13580 89
imp 13581 89
all 13582
imp 3899 1115
all 13584
all 13585
imp 13586 3919
imp 13587 89
imp 13588 89
imp 262 13589
imp 13590 89
imp 13591 89
all 13592
imp 13593 89
imp 13594 89
all 13595
imp 13596 89
imp 1323 13089
imp 13598 89
imp 13599 89
all 13600
imp 13601 89
imp 13597 13602
imp 880 1265
all 13604
all 13605
imp 13606 996
imp 13607 89
imp 13608 89
imp 262 13609
imp 13610 89
imp 13611 89
all 13612
imp 13613 89
imp 13614 89
all 13615
imp 13616 89
imp 1586 13109
imp 13618 89
imp 13619 89
all 13620
imp 13621 89
imp 13617 13622
all 13623
spec 1068 127 2372
spec 13624 17 13625
spec 13603 5 13626
mp 13506 13627 2372
= 17 3575
imp 13629 89
imp 1323 13630
imp 13631 89
imp 13632 89
all 13633
imp 13586 3960
imp 13635 89
imp 13636 89
imp 262 13637
imp 13638 89
imp 13639 89
all 13640
imp 13641 89
imp 13642 89
all 13643
imp 13644 89
imp 3975 1265
all 13646
all 13647
imp 13648 3995
imp 13649 89
imp 13650 89
imp 262 13651
imp 13652 89
imp 13653 89
all 13654
imp 13655 89
imp 13656 89
all 13657
imp 13658 89
imp 11869 13109
imp 13660 89
imp 13661 89
all 13662
imp 13663 89
imp 13659 13664
spec 13138 127 13139
spec 13665 5 13666
mp 13645 13667 2372
= 6925 1
mp 13629 2372 2372
intro 13670
intro 13671
mp 13631 2372 13672
intro 13673
dne 13674
subst 1867 17 3575 13675 4030
= 6925 6949
imp 1295 2810
imp 13678 89
imp 13679 89
imp 262 13680
imp 13681 89
imp 13682 89
all 13683
imp 13684 89
imp 13685 89
all 13686
imp 13687 89
imp 11858 4045
imp 13689 89
imp 13690 89
imp 262 13691
imp 13692 89
imp 13693 89
all 13694
imp 13695 89
imp 13696 89
all 13697
imp 13698 89
imp 11869 2093
imp 13699 13700
imp 12024 2849
imp 13702 89
imp 13703 89
imp 262 13704
imp 13705 89
imp 13706 89
all 13707
imp 13708 89
imp 13709 89
all 13710
imp 13711 89
imp 12035 119
imp 13712 13713
all 13714
spec 13715 5 2372
spec 13701 1 13716
= 127 283
imp 13718 89
imp 13688 13719
mp 13688 2372 2372
intro 13721
intro 13722
mp 13720 2372 13723
intro 13724
dne 13725
mp 13688 13717 13726
mp 1323 2372 2372
intro 13728
intro 13729
mp 13631 2372 13730
intro 13731
dne 13732
mp 1323 13727 13733
refl 283
law 13735
subst 13677 5 1 13734 13736
subst 13669 3575 17 13676 13737
mp 13718 2372 2372
intro 13739
intro 13740
mp 13720 2372 13741
intro 13742
dne 13743
subst 4020 283 17 13738 13744
mp 4019 2372 13745
intro 13746
gen 13747
mp 13634 13668 13748
intro 13749
dne 13750
mp 37 2372 13751
intro 13752
gen 13753
mp 13583 13628 13754
intro 13755
dne 13756
intro 13757
intro 13758
gen 13759
gen 13760
intro 13761
gen 13762
mp 13523 13566 13763
gen 13764
mp 1099 13492 13765
intro 13766
imp 13583 89
= 127 3575
imp 13769 89
imp 1323 13770
imp 13771 89
imp 13772 89
all 13773
imp 13774 89
= 142 6949
imp 13776 89
imp 11869 13777
imp 13778 89
imp 13779 89
all 13780
imp 13781 89
spec 13780 1 2372
= 599 1107
imp 13784 89
all 13785
imp 13786 89
imp 13787 89
imp 1106 13788
imp 13789 89
imp 8474 13790
imp 1180 13791
all 13792
all 13793
imp 13794 8498
imp 13795 89
imp 13796 89
imp 8467 13797
imp 13798 89
imp 13799 89
all 13800
imp 13801 89
spec 1321 17 2372
= 1014 8524
imp 13804 89
all 13805
imp 13806 89
+ 8529 1012
= 282 13808
imp 13809 89
all 13810
imp 13811 89
imp 13812 89
imp 13807 13813
imp 13814 89
imp 834 13815
imp 1011 13816
all 13817
all 13818
imp 13819 8437
imp 13820 89
imp 13821 89
imp 8522 13822
imp 13823 89
spec 13800 5 2372
= 1102 8568
imp 13826 89
all 13827
imp 13828 89
+ 8573 1100
= 599 13830
imp 13831 89
all 13832
imp 13833 89
imp 13834 89
imp 13829 13835
imp 13836 89
imp 8565 13837
imp 8552 13838
= 1252 8585
imp 13840 89
all 13841
imp 13842 89
+ 8590 1250
= 606 13844
imp 13845 89
all 13846
imp 13847 89
imp 13848 89
imp 13843 13849
imp 13850 89
imp 615 13851
imp 3975 13852
all 13853
spec 13854 5 2372
spec 13839 1 13855
mp 3786 13856 8626
mp 834 13857 2372
intro 13858
intro 13859
gen 13860
gen 13861
mp 13819 2372 13862
mp 8436 13863 2372
intro 13864
mp 13821 8548 13865
intro 13866
mp 13824 13825 13867
intro 13868
mp 13802 13803 13869
intro 13870
mp 1323 2372 13871
= 939 8645
imp 13873 89
all 13874
imp 13875 89
+ 8650 937
= 127 13877
imp 13878 89
all 13879
imp 13880 89
imp 13881 89
imp 13876 13882
imp 13883 89
spec 8699 3575 8768
mp 8670 13885 2372
= 847 8672
imp 13887 89
all 13888
imp 13889 89
+ 8677 845
= 142 13891
imp 13892 89
all 13893
imp 13894 89
imp 13895 89
imp 13890 13896
imp 13897 89
imp 8793 13898
imp 8778 13899
imp 3786 13816
all 13901
spec 13902 142 2372
spec 13900 1 13903
mp 8774 13904 8813
mp 8436 13905 2372
mp 13884 13886 13906
mp 13769 13872 13907
intro 13908
mp 13772 13783 13909
intro 13910
mp 13782 2372 13911
intro 13912
gen 13913
mp 8438 8452 13914
intro 13915
dne 13916
intro 13917
mp 997 2372 8830
intro 13919
dne 13920
mp 995 13918 13921
intro 13922
mp 883 2372 2372
intro 13924
intro 13925
mp 997 2372 13926
intro 13927
dne 13928
mp 883 13923 13929
intro 13930
mp 998 2372 2372
intro 13932
intro 13933
mp 1000 2372 13934
intro 13935
dne 13936
mp 998 13931 13937
intro 13938
mp 1000 2372 8854
intro 13940
dne 13941
mp 262 13939 13942
intro 13943
mp 1001 13944 2372
mp 13775 2372 13945
intro 13946
gen 13947
mp 1003 2372 13948
intro 13949
dne 13950
mp 13768 2372 13951
intro 13952
gen 13953
mp 1006 2372 13954
intro 13955
dne 13956
intro 13957
gen 13958
gen 13959
gen 13960
mp 1069 13767 13961
intro 13962
mp 969 2372 8965
intro 13964
dne 13965
mp 967 8962 13966
intro 13967
mp 955 2372 2372
intro 13969
intro 13970
mp 969 2372 13971
intro 13972
dne 13973
mp 955 13968 13974
intro 13975
mp 970 2372 2372
intro 13977
intro 13978
mp 972 2372 13979
intro 13980
dne 13981
mp 970 13976 13982
intro 13983
mp 972 2372 8854
intro 13985
dne 13986
mp 262 13984 13987
intro 13988
mp 973 13989 2372
mp 8879 2372 13990
intro 13991
gen 13992
mp 975 2372 13993
intro 13994
dne 13995
mp 8878 2372 13996
intro 13997
gen 13998
mp 978 2372 13999
intro 14000
dne 14001
intro 14002
gen 14003
gen 14004
mp 983 13963 14005
intro 14006
= 5008 17
spec 7792 59 2372
* 282 69
= 14010 1
* 4824 5
= 14012 1
= 14012 64
refl 4880
law 14015
subst 14014 1984 127 2372 14016
subst 14013 341 17 2372 14017
= 1 14012
* 282 70
= 4825 14020
* 4833 1
* 599 59
= 14022 14023
all 14024
spec 86 142 2372
spec 14025 5 14026
spec 14021 1 14027
subst 14019 4880 5008 14028 14016
subst 14011 4880 17 14018 14029
mp 14008 14009 14030
intro 14031
mp 7794 2372 14032
intro 14033
gen 14034
mp 344 2372 14035
intro 14036
dne 14037
mp 2443 2372 14038
intro 14039
gen 14040
mp 344 2372 14041
intro 14042
dne 14043
intro 14044
intro 14045
gen 14046
gen 14047
gen 14048
mp 936 14007 14049
intro 14050
imp 1007 89
all 14052
imp 14053 89
imp 921 14054
all 14055
imp 979 89
all 14057
imp 14058 89
ind 921
spec 14057 51 2372
spec 317 1 2372
mp 317 14061 14062
intro 14063
mp 14059 14060 14064
imp 13517 89
all 14066
imp 14067 89
spec 14066 1379 2372
s 4671
+ 14070 1
= 14071 3792
imp 14072 89
all 14073
imp 14074 89
+ 3797 4671
= 17 14076
imp 14077 89
all 14078
imp 14079 89
imp 14080 89
imp 14075 14081
imp 14082 89
imp 14083 89
imp 13495 14084
imp 14085 89
imp 14086 89
imp 262 14087
imp 14088 89
imp 14089 89
all 14090
imp 14091 89
imp 14092 89
all 14093
imp 14094 89
imp 1057 14095
s 6991
+ 14097 1
= 14098 889
imp 14099 89
all 14100
imp 14101 89
+ 894 6991
= 17 14103
imp 14104 89
all 14105
imp 14106 89
imp 14107 89
imp 14102 14108
imp 14109 89
imp 14110 89
imp 12931 14111
imp 14112 89
imp 14113 89
imp 262 14114
imp 14115 89
imp 14116 89
all 14117
imp 14118 89
imp 14119 89
all 14120
imp 14121 89
imp 1129 14122
all 14123
spec 917 17 2372
spec 14124 5 14125
spec 14096 1 14126
mp 875 14127 2372
mp 914 14069 14128
intro 14129
mp 14068 2372 14130
intro 14131
gen 14132
mp 920 2372 14133
intro 14134
dne 14135
intro 14136
gen 14137
mp 14056 14065 14138
gen 14139
mp 923 14051 14140
intro 14141
s 4685
+ 14143 1
= 14144 3792
imp 14145 89
all 14146
imp 14147 89
+ 3797 4685
= 17 14149
imp 14150 89
all 14151
imp 14152 89
imp 14153 89
imp 14148 14154
imp 14155 89
imp 14156 89
imp 13495 14157
imp 14158 89
imp 14159 89
imp 262 14160
imp 14161 89
imp 14162 89
all 14163
imp 14164 89
imp 14165 89
all 14166
imp 14167 89
s 4782
+ 14169 1
= 14170 3905
imp 14171 89
all 14172
imp 14173 89
+ 3910 4782
= 17 14175
imp 14176 89
all 14177
imp 14178 89
imp 14179 89
imp 14174 14180
imp 14181 89
imp 14182 89
imp 13586 14183
imp 14184 89
imp 14185 89
imp 262 14186
imp 14187 89
imp 14188 89
all 14189
imp 14190 89
imp 14191 89
all 14192
imp 14193 89
imp 14182 9299
imp 14195 89
imp 14196 89
all 14197
imp 14198 89
imp 14199 89
all 14200
spec 9319 2201 9345
* 599 777
s 14203
+ 14204 1
= 14205 3981
imp 14206 89
all 14207
imp 14208 89
+ 3986 14203
= 17 14210
imp 14211 89
all 14212
imp 14213 89
imp 14214 89
imp 14209 14215
imp 14216 89
imp 14217 89
imp 13648 14218
imp 14219 89
imp 14220 89
imp 262 14221
imp 14222 89
imp 14223 89
all 14224
imp 14225 89
imp 14226 89
all 14227
imp 14228 89
imp 9378 1527
all 14230
all 14231
* 606 810
s 14233
+ 14234 1
= 14235 9387
imp 14236 89
all 14237
imp 14238 89
+ 9392 14233
= 17 14240
imp 14241 89
all 14242
imp 14243 89
imp 14244 89
imp 14239 14245
imp 14246 89
imp 14247 89
imp 14232 14248
imp 14249 89
imp 14250 89
imp 262 14251
imp 14252 89
imp 14253 89
all 14254
imp 14255 89
imp 14256 89
all 14257
imp 14258 89
= 282 1257
imp 14260 89
all 14261
imp 14262 89
imp 14263 89
imp 1256 14264
imp 14265 89
imp 8445 14266
imp 3975 14267
all 14268
all 14269
= 127 14210
imp 14271 89
all 14272
imp 14273 89
imp 14274 89
imp 14209 14275
imp 14276 89
imp 14277 89
imp 14270 14278
imp 14279 89
imp 14280 89
imp 9419 14281
imp 14282 89
imp 14283 89
all 14284
imp 14285 89
spec 14257 5 2372
spec 14284 1 2372
= 1102 9495
imp 14289 89
all 14290
imp 14291 89
+ 9500 1100
= 599 14293
imp 14294 89
all 14295
imp 14296 89
imp 14297 89
imp 14292 14298
imp 14299 89
spec 9550 7317 9554
mp 9513 14301 9563
= 1252 9520
imp 14303 89
all 14304
imp 14305 89
+ 9525 1250
= 606 14307
imp 14308 89
all 14309
imp 14310 89
imp 14311 89
imp 14306 14312
imp 14313 89
imp 9579 14314
imp 5959 14315
= 1514 9595
imp 14317 89
all 14318
imp 14319 89
+ 9600 1512
= 777 14321
imp 14322 89
all 14323
imp 14324 89
imp 14325 89
imp 14320 14326
imp 14327 89
imp 786 14328
imp 2615 14329
all 14330
spec 14331 5 2372
spec 14316 1 14332
mp 1180 14333 2372
mp 9294 14334 9785
mp 14300 14302 14335
intro 14336
mp 1180 14337 9806
mp 1114 2372 14338
intro 14339
* 17 1249
s 14341
+ 14342 1
= 14343 9815
imp 14344 89
all 14345
imp 14346 89
+ 9820 14341
= 282 14348
imp 14349 89
all 14350
imp 14351 89
imp 14352 89
imp 14347 14353
imp 14354 89
= 1252 9833
imp 14356 89
all 14357
imp 14358 89
+ 9838 1250
= 282 14360
imp 14361 89
all 14362
imp 14363 89
imp 14364 89
imp 14359 14365
imp 14366 89
subst 14367 599 1 10035 2372
subst 14355 606 5 9829 14368
mp 1114 2372 14369
intro 14370
mp 9493 14340 14371
intro 14372
dne 14373
intro 14374
intro 14375
gen 14376
gen 14377
mp 13586 2372 14378
mp 14182 14379 2372
intro 14380
mp 14185 9491 14381
intro 14382
mp 14188 14288 14383
intro 14384
mp 14286 14287 14385
intro 14386
intro 14387
mp 14195 2372 10059
intro 14389
dne 14390
mp 9298 14388 14391
intro 14392
mp 14182 2372 2372
intro 14394
intro 14395
mp 14195 2372 14396
intro 14397
dne 14398
mp 14182 14393 14399
intro 14400
mp 14196 14401 2372
mp 14259 2372 14402
intro 14403
gen 14404
mp 14198 2372 14405
intro 14406
dne 14407
mp 14229 2372 14408
intro 14409
gen 14410
mp 14201 14202 14411
intro 14412
dne 14413
intro 14414
mp 865 2372 10089
intro 14416
dne 14417
mp 766 14415 14418
intro 14419
mp 863 2372 2372
intro 14421
intro 14422
mp 865 2372 14423
intro 14424
dne 14425
mp 863 14420 14426
intro 14427
mp 866 2372 2372
intro 14429
intro 14430
mp 868 2372 14431
intro 14432
dne 14433
mp 866 14428 14434
intro 14435
mp 868 2372 8854
intro 14437
dne 14438
mp 262 14436 14439
intro 14440
mp 869 14441 2372
mp 14194 2372 14442
intro 14443
gen 14444
mp 871 2372 14445
intro 14446
dne 14447
mp 14168 2372 14448
intro 14449
gen 14450
mp 874 2372 14451
intro 14452
dne 14453
intro 14454
gen 14455
gen 14456
gen 14457
mp 918 14142 14458
intro 14459
* 386 606
s 14461
= 7 14462
imp 14463 89
all 14464
imp 14465 89
* 1 14462
+ 14467 5
= 777 14468
imp 14469 89
all 14470
imp 14471 89
imp 14472 89
imp 14466 14473
imp 14474 89
imp 14475 89
all 14476
imp 819 89
all 14478
imp 14479 89
= 1249 274
imp 14481 89
all 14482
imp 14483 89
imp 14484 89
imp 272 14485
imp 14486 89
imp 14487 89
all 14488
imp 14489 89
all 14490
spec 423 599 2372
spec 14491 282 14492
spec 14480 5 14493
= 184 14462
imp 14495 89
all 14496
imp 14497 89
+ 14467 17
= 777 14499
imp 14500 89
all 14501
imp 14502 89
imp 14503 89
imp 14498 14504
imp 14505 89
* 648 777
s 14507
= 7 14508
imp 14509 89
all 14510
imp 14511 89
* 1 14508
+ 14513 5
= 810 14514
imp 14515 89
all 14516
imp 14517 89
imp 14518 89
imp 14512 14519
imp 14520 89
* 648 599
s 14522
= 184 14523
imp 14524 89
all 14525
imp 14526 89
* 1 14523
+ 14528 17
= 606 14529
imp 14530 89
all 14531
imp 14532 89
imp 14533 89
imp 14527 14534
imp 14535 89
= 7 14523
imp 14537 89
all 14538
imp 14539 89
+ 14528 5
= 606 14541
imp 14542 89
all 14543
imp 14544 89
imp 14545 89
imp 14540 14546
imp 14547 89
imp 14548 119
imp 14536 14549
* 650 606
s 14551
= 184 14552
imp 14553 89
all 14554
imp 14555 89
* 1 14552
+ 14557 17
= 777 14558
imp 14559 89
all 14560
imp 14561 89
imp 14562 89
imp 14556 14563
imp 14564 89
= 7 14552
imp 14566 89
all 14567
imp 14568 89
+ 14557 5
= 777 14570
imp 14571 89
all 14572
imp 14573 89
imp 14574 89
imp 14569 14575
imp 14576 89
imp 14577 119
imp 14565 14578
all 14579
* 386 777
s 14581
= 184 14582
imp 14583 89
all 14584
imp 14585 89
* 1 14582
+ 14587 17
= 810 14588
imp 14589 89
all 14590
imp 14591 89
imp 14592 89
imp 14586 14593
imp 14594 89
= 7 14582
imp 14596 89
all 14597
imp 14598 89
+ 14587 5
= 810 14600
imp 14601 89
all 14602
imp 14603 89
imp 14604 89
imp 14599 14605
imp 14606 89
imp 14607 119
imp 14595 14608
all 14609
all 14610
= 1249 549
imp 14612 89
all 14613
imp 14614 89
imp 14615 89
imp 547 14616
imp 14617 89
= 1249 704
imp 14619 89
all 14620
imp 14621 89
imp 14622 89
imp 703 14623
imp 14624 89
imp 14625 119
imp 14618 14626
all 14627
all 14628
all 14629
spec 717 282 2372
spec 14630 142 14631
spec 14611 17 14632
spec 14580 1 14633
spec 14550 5 14634
imp 14521 14548
imp 2485 14636
imp 770 9651
all 14638
spec 14639 17 2372
spec 14637 1 14640
mp 2481 14641 2372
mp 14475 14642 2372
mp 8565 14635 14643
mp 8741 14644 2372
subst 14521 1 5 14645 2372
mp 14506 2372 14646
intro 14647
gen 14648
mp 14477 14494 14649
intro 14650
dne 14651
intro 14652
intro 14653
intro 14654
gen 14655
gen 14656
gen 14657
gen 14658
gen 14659
gen 14660
gen 14661
mp 844 14460 14662
intro 14663
imp 451 371
imp 332 14665
all 14666
+ 282 17
+ 14668 1
= 14669 5
imp 14670 89
all 14671
imp 14672 89
imp 14673 89
imp 14667 14674
imp 14675 89
imp 14676 89
imp 332 14677
imp 14678 89
imp 14679 89
all 14680
+ 599 127
+ 14682 1
= 14683 5
imp 14684 89
all 14685
imp 14686 89
imp 14687 89
imp 374 14688
imp 14689 89
imp 14690 89
imp 332 14691
imp 14692 89
imp 14693 89
all 14694
imp 14695 89
spec 384 128 2372
spec 14696 5 14697
imp 819 281
imp 1011 14699
all 14700
all 14701
imp 14702 89
imp 1081 14703
imp 14704 89
imp 14705 89
all 14706
imp 14707 89
imp 14708 89
all 14709
imp 14710 89
imp 786 737
imp 770 14712
all 14713
all 14714
imp 14715 89
all 14716
imp 10837 371
imp 332 14718
all 14719
imp 819 737
imp 1011 14721
all 14722
all 14723
imp 14724 89
all 14725
imp 14726 89
imp 4301 14727
imp 14720 14728
imp 332 14729
imp 9650 737
imp 598 14731
all 14732
all 14733
imp 14734 89
all 14735
imp 14736 89
imp 11037 14737
imp 374 14738
imp 332 14739
all 14740
= 1511 608
imp 14742 89
all 14743
imp 14744 89
imp 14745 89
imp 605 14746
imp 14747 89
imp 14748 737
imp 598 14749
all 14750
all 14751
imp 14752 89
all 14753
imp 14754 89
imp 8611 14755
imp 374 14756
imp 332 14757
all 14758
all 14759
spec 750 142 2372
spec 14760 127 14761
spec 14741 17 14762
spec 14730 1 14763
mp 332 14764 2372
mp 14667 14765 2372
= 1344 14668
imp 14767 89
all 14768
imp 14769 89
= 1503 14682
imp 14771 89
all 14772
imp 14773 89
imp 14687 4301
imp 14774 14775
imp 123 11037
imp 10946 14777
all 14778
spec 140 142 2372
spec 14779 3594 14780
spec 14776 1 14781
= 3594 3594
spec 14768 5 2372
refl 3594
law 14785
mp 14783 14784 14786
intro 14787
mp 14770 14782 14788
mp 14673 14789 2372
mp 2489 14766 14790
imp 9650 281
imp 1180 14792
all 14793
all 14794
imp 14795 89
imp 2571 14796
imp 14797 89
imp 14798 89
all 14799
imp 14800 89
imp 14801 89
all 14802
imp 14803 89
= 649 9185
imp 14805 89
all 14806
imp 14807 89
* 1 9185
+ 14809 142
= 5 14810
imp 14811 89
all 14812
imp 14813 89
imp 14814 89
imp 14808 14815
imp 14816 89
= 142 9287
imp 14818 89
all 14819
imp 14820 89
imp 14821 89
imp 9285 14822
imp 14823 89
= 127 9287
imp 14825 89
all 14826
imp 14827 89
imp 14828 89
imp 9285 14829
imp 14830 89
imp 14824 14831
imp 1011 14832
all 14833
all 14834
imp 14835 89
imp 14817 14836
imp 14837 89
imp 14838 89
all 14839
imp 10837 503
imp 332 14841
all 14842
imp 6141 584
imp 332 14844
all 14845
* 876 142
s 14847
= 184 14848
imp 14849 89
all 14850
imp 14851 89
* 1 14848
+ 14853 17
= 5 14854
imp 14855 89
all 14856
imp 14857 89
imp 14858 89
imp 14852 14859
imp 14860 89
= 282 608
imp 14862 89
all 14863
imp 14864 89
imp 14865 89
imp 605 14866
imp 14867 89
imp 14868 622
imp 1180 14869
all 14870
all 14871
imp 14872 89
imp 14861 14873
imp 14874 89
imp 14875 89
all 14876
imp 14877 89
imp 367 14878
imp 14846 14879
imp 580 14880
imp 367 455
imp 332 14882
all 14883
= 5 8734
imp 14885 89
all 14886
imp 14887 89
imp 14888 89
imp 8733 14889
imp 14890 89
= 599 779
imp 14892 89
all 14893
imp 14894 89
imp 14895 89
imp 776 14896
imp 14897 89
= 127 779
imp 14899 89
all 14900
imp 14901 89
imp 14902 89
imp 776 14903
imp 14904 89
imp 14898 14905
imp 598 14906
all 14907
all 14908
imp 14909 89
imp 14891 14910
imp 14911 89
imp 14912 89
all 14913
imp 14914 89
imp 451 14915
imp 14884 14916
imp 447 14917
all 14918
spec 638 1 2372
spec 637 5 14920
spec 14919 127 14921
spec 14881 17 14922
mp 328 14923 2372
mp 14843 14924 2372
= 14683 17
imp 14926 89
all 14927
imp 14928 89
= 128 14682
imp 14930 89
all 14931
imp 14932 89
+ 606 142
= 143 14934
imp 14935 89
all 14936
imp 14937 89
+ 14934 1
= 14939 5
imp 14940 89
all 14941
imp 14942 89
imp 14943 722
imp 14938 14944
spec 9129 14668 9130
spec 14945 5 14946
+ 17 282
= 14948 14668
spec 14931 282 2372
spec 7344 282 7345
mp 14949 14950 14951
intro 14952
mp 14933 14947 14953
mp 14929 14954 2372
mp 132 14925 14955
imp 9673 281
imp 1292 14957
all 14958
all 14959
imp 14960 89
imp 2596 14961
imp 14962 89
imp 14963 89
all 14964
imp 14965 89
imp 14966 89
all 14967
imp 14968 89
spec 14967 1 2372
imp 819 14831
imp 1011 14971
all 14972
all 14973
imp 14974 89
imp 14817 14975
imp 14976 89
spec 14799 17 2372
mp 14817 2372 2372
= 282 9572
imp 14980 89
all 14981
imp 14982 89
imp 14983 89
imp 9570 14984
imp 14985 89
= 142 9572
imp 14987 89
all 14988
imp 14989 89
imp 14990 89
imp 9570 14991
imp 14992 89
imp 14986 14993
imp 5933 14994
= 282 779
imp 14996 89
all 14997
imp 14998 89
imp 14999 89
imp 776 15000
imp 15001 89
imp 14898 15002
imp 1292 15003
all 15004
spec 15005 5 2372
spec 14995 1 15006
mp 1011 15007 2372
* 386 810
s 15009
= 7 15010
imp 15011 89
all 15012
imp 15013 89
* 1 15010
+ 15015 5
= 1249 15016
imp 15017 89
all 15018
imp 15019 89
imp 15020 89
imp 15014 15021
imp 15022 89
imp 15023 14986
imp 5933 15024
imp 9673 14898
imp 1292 15026
all 15027
spec 15028 5 2372
spec 15025 1 15029
mp 1011 15030 2372
mp 819 15031 2372
mp 14824 15008 15032
intro 15033
intro 15034
gen 15035
gen 15036
mp 14974 14979 15037
intro 15038
mp 14977 14978 15039
intro 15040
mp 14801 14970 15041
intro 15042
intro 15043
mp 14835 2372 2372
intro 15045
intro 15046
mp 14837 2372 15047
intro 15048
dne 15049
mp 14835 15044 15050
intro 15051
intro 14979
intro 15053
mp 14837 2372 15054
intro 15055
dne 15056
mp 14817 15052 15057
intro 15058
mp 14838 15059 2372
mp 14969 2372 15060
intro 15061
gen 15062
mp 14840 14956 15063
intro 15064
dne 15065
mp 14804 2372 15066
intro 15067
gen 15068
mp 14717 14791 15069
intro 15070
dne 15071
intro 15072
mp 14673 2372 2372
intro 15074
intro 15075
mp 14675 2372 15076
intro 15077
dne 15078
mp 14673 15073 15079
intro 15080
mp 14667 2372 2372
intro 15082
intro 15083
mp 14675 2372 15084
intro 15085
dne 15086
mp 14667 15081 15087
intro 15088
mp 14676 2372 2372
intro 15090
intro 15091
mp 14678 2372 15092
intro 15093
dne 15094
mp 14676 15089 15095
intro 15096
mp 332 2372 2372
intro 15098
intro 15099
mp 14678 2372 15100
intro 15101
dne 15102
mp 332 15097 15103
intro 15104
mp 14679 15105 2372
mp 14711 2372 15106
intro 15107
gen 15108
mp 14681 14698 15109
intro 15110
dne 15111
gen 15112
gen 15113
gen 15114
gen 15115
mp 803 14664 15116
intro 15117
imp 786 14831
imp 2135 15119
all 15120
all 15121
imp 15122 89
all 15123
imp 15124 89
imp 367 15125
all 15126
spec 15126 5 2372
mp 5090 15128 5116
intro 15129
= 184 648
imp 15131 89
all 15132
imp 15133 89
imp 15134 15119
all 15135
all 15136
imp 15137 89
all 15138
imp 15139 89
imp 510 15140
imp 15126 15141
all 15142
imp 266 738
all 15144
all 15145
imp 15146 89
all 15147
imp 15148 89
imp 10304 15149
ind 15126
= 0 274
imp 15152 89
all 15153
imp 15154 89
imp 15155 89
imp 272 15156
imp 15157 89
imp 9294 15158
imp 266 15159
all 15160
all 15161
spec 15147 0 2372
mp 15162 15163 10322
intro 15164
intro 15165
mp 15150 15151 15166
mp 367 2372 2372
imp 819 622
imp 4151 15169
all 15170
all 15171
imp 15172 89
all 15173
imp 15174 89
imp 9579 89
all 15176
imp 786 89
all 15178
imp 15179 89
= 810 274
imp 15181 89
all 15182
imp 15183 89
imp 15184 89
imp 272 15185
imp 15186 89
imp 15187 89
all 15188
imp 15189 89
all 15190
spec 423 282 2372
spec 15191 142 15192
spec 15180 5 15193
imp 9650 14905
imp 880 15195
all 15196
all 15197
imp 15198 89
all 15199
imp 15200 89
* 648 282
s 15202
= 184 15203
imp 15204 89
all 15205
imp 15206 89
* 1 15203
+ 15208 17
= 5 15209
imp 15210 89
all 15211
imp 15212 89
imp 15213 89
imp 15207 15214
imp 15215 89
imp 15002 14905
imp 770 15217
all 15218
all 15219
imp 15220 89
imp 15216 15221
imp 15222 89
imp 15223 89
all 15224
imp 10837 2186
imp 332 15226
all 15227
* 650 599
s 15229
= 184 15230
imp 15231 89
all 15232
imp 15233 89
* 1 15230
+ 15235 17
= 5 15236
imp 15237 89
all 15238
imp 15239 89
imp 15240 89
imp 15234 15241
imp 15242 89
= 599 812
imp 15244 89
all 15245
imp 15246 89
imp 15247 89
imp 809 15248
imp 15249 89
= 127 812
imp 15251 89
all 15252
imp 15253 89
imp 15254 89
imp 809 15255
imp 15256 89
imp 15250 15257
imp 1011 15258
all 15259
all 15260
imp 15261 89
imp 15243 15262
imp 15263 89
imp 15264 89
all 15265
imp 15266 89
imp 10837 15267
imp 15228 15268
imp 2790 15269
imp 367 4846
imp 332 15271
all 15272
= 5 14499
imp 15274 89
all 15275
imp 15276 89
imp 15277 89
imp 14498 15278
imp 15279 89
= 606 9643
imp 15281 89
all 15282
imp 15283 89
imp 15284 89
imp 9641 15285
imp 15286 89
= 127 9643
imp 15288 89
all 15289
imp 15290 89
imp 15291 89
imp 9641 15292
imp 15293 89
imp 15287 15294
imp 598 15295
all 15296
all 15297
imp 15298 89
imp 15280 15299
imp 15300 89
imp 15301 89
all 15302
imp 15303 89
imp 6141 15304
imp 15273 15305
imp 5307 15306
all 15307
= 777 608
imp 15309 89
all 15310
imp 15311 89
imp 15312 89
imp 605 15313
imp 15314 89
imp 15315 622
imp 598 15316
all 15317
all 15318
imp 15319 89
imp 594 15320
imp 15321 89
imp 15322 89
all 15323
imp 15324 89
imp 367 15325
imp 587 15326
imp 580 15327
all 15328
all 15329
spec 638 5 2372
spec 15330 127 15331
spec 15308 17 15332
spec 15270 1 15333
mp 447 15334 2372
= 8 606
imp 15336 89
all 15337
imp 15338 89
imp 15339 2186
imp 332 15340
spec 15341 1 2372
mp 332 15342 2372
= 143 599
imp 15344 89
all 15345
imp 15346 89
imp 2489 123
imp 5192 15348
spec 140 1 2372
spec 139 127 15350
spec 15349 282 15351
mp 451 15352 2372
mp 15347 15353 2372
mp 6141 15343 15354
intro 15355
intro 15356
gen 15357
mp 458 15335 15358
= 7544 142
imp 15360 89
all 15361
imp 15362 89
imp 8611 123
imp 9792 15364
spec 139 599 15350
spec 15365 127 15366
* 648 606
s 15368
= 7 15369
imp 15370 89
all 15371
imp 15372 89
* 1 15369
+ 15374 5
= 777 15375
imp 15376 89
all 15377
imp 15378 89
imp 15379 89
imp 15373 15380
imp 15381 89
= 8 777
imp 15383 89
all 15384
imp 15385 89
imp 15382 15386
= 8 810
imp 15388 89
all 15389
imp 15390 89
imp 819 15391
all 15392
= 8 1249
imp 15394 89
all 15395
imp 15396 89
imp 14487 15397
all 15398
all 15399
spec 643 599 2372
spec 15400 282 15401
spec 15393 17 15402
spec 15387 1 15403
mp 9579 15404 2372
mp 15339 15367 15405
mp 15363 15406 2372
mp 451 15359 15407
imp 9673 15257
imp 3786 15409
all 15410
all 15411
imp 15412 89
all 15413
imp 15414 89
spec 15413 1 2372
= 5 282
imp 15417 89
= 752 606
imp 15419 89
all 15420
imp 15421 89
= 599 14600
imp 15423 89
all 15424
imp 15425 89
imp 15426 89
imp 14599 15427
imp 15428 89
= 142 14600
imp 15430 89
all 15431
imp 15432 89
imp 15433 89
imp 14599 15434
imp 15435 89
imp 15429 15436
imp 15422 15437
= 282 9643
imp 15439 89
all 15440
imp 15441 89
imp 15442 89
imp 9641 15443
imp 15444 89
imp 15287 15445
imp 1180 15446
all 15447
spec 15448 5 2372
spec 15438 1 15449
mp 770 15450 2372
* 386 1249
s 15452
= 7 15453
imp 15454 89
all 15455
imp 15456 89
* 1 15453
+ 15458 5
= 1511 15459
imp 15460 89
all 15461
imp 15462 89
imp 15463 89
imp 15457 15464
imp 15465 89
imp 15466 15429
imp 15422 15467
imp 9697 15287
imp 1180 15469
all 15470
spec 15471 5 2372
spec 15468 1 15472
mp 770 15473 2372
mp 9650 15474 2372
mp 15002 15451 15475
intro 15476
spec 9794 282 9795
spec 9801 282 9802
mp 880 15479 2372
mp 5197 15478 15480
mp 15418 15481 2372
mp 770 15477 15482
mp 14905 2372 15483
intro 15484
* 6 777
s 15486
= 184 15487
imp 15488 89
all 15489
imp 15490 89
* 1 15487
+ 15492 17
= 142 15493
imp 15494 89
all 15495
imp 15496 89
imp 15497 89
imp 15491 15498
imp 15499 89
subst 1634 5 282 2372 3541
* 876 810
s 15502
= 7 15503
imp 15504 89
all 15505
imp 15506 89
* 1 15503
+ 15508 5
= 1249 15509
imp 15510 89
all 15511
imp 15512 89
imp 15513 89
imp 15507 15514
imp 15515 89
* 1296 777
s 15517
= 7 15518
imp 15519 89
all 15520
imp 15521 89
* 1 15518
+ 15523 5
= 142 15524
imp 15525 89
all 15526
imp 15527 89
imp 15528 89
imp 15522 15529
imp 15530 89
= 649 15503
imp 15532 89
all 15533
imp 15534 89
+ 15508 142
= 1249 15536
imp 15537 89
all 15538
imp 15539 89
imp 15540 89
imp 15535 15541
imp 15542 89
* 1296 1249
s 15544
= 2496 15545
imp 15546 89
all 15547
imp 15548 89
* 1 15545
+ 15550 282
= 1511 15551
imp 15552 89
all 15553
imp 15554 89
imp 15555 89
imp 15549 15556
imp 15557 89
= 7 15545
imp 15559 89
all 15560
imp 15561 89
+ 15550 5
= 1511 15563
imp 15564 89
all 15565
imp 15566 89
imp 15567 89
imp 15562 15568
imp 15569 89
imp 15570 4020
imp 15558 15571
* 2619 1511
s 15573
= 184 15574
imp 15575 89
all 15576
imp 15577 89
* 1 15574
+ 15579 17
= 3025 15580
imp 15581 89
all 15582
imp 15583 89
imp 15584 89
imp 15578 15585
imp 15586 89
= 7 15574
imp 15588 89
all 15589
imp 15590 89
+ 15579 5
= 3025 15592
imp 15593 89
all 15594
imp 15595 89
imp 15596 89
imp 15591 15597
imp 15598 89
imp 15599 119
imp 15587 15600
all 15601
* 386 3025
s 15603
= 184 15604
imp 15605 89
all 15606
imp 15607 89
* 1 15604
+ 15609 17
= 9728 15610
imp 15611 89
all 15612
imp 15613 89
imp 15614 89
imp 15608 15615
imp 15616 89
= 7 15604
imp 15618 89
all 15619
imp 15620 89
+ 15609 5
= 9728 15622
imp 15623 89
all 15624
imp 15625 89
imp 15626 89
imp 15621 15627
imp 15628 89
imp 15629 119
imp 15617 15630
all 15631
all 15632
= 9749 549
imp 15634 89
all 15635
imp 15636 89
imp 15637 89
imp 547 15638
imp 15639 89
= 9749 704
imp 15641 89
all 15642
imp 15643 89
imp 15644 89
imp 703 15645
imp 15646 89
imp 15647 119
imp 15640 15648
all 15649
all 15650
all 15651
spec 717 810 2372
spec 15652 777 15653
spec 15633 282 15654
spec 15602 127 15655
spec 15572 1 15656
mp 15543 15657 2372
mp 15516 15658 2372
subst 15531 127 1 15659 2372
intro 15660
* 6 1249
s 15662
= 184 15663
imp 15664 89
all 15665
imp 15666 89
* 1 15663
+ 15668 17
= 1511 15669
imp 15670 89
all 15671
imp 15672 89
imp 15673 89
imp 15667 15674
imp 15675 89
refl 282
law 15677
subst 5719 282 5 15501 15678
subst 15676 5 282 15679 2372
mp 15516 15661 15680
subst 15500 282 5 15501 15681
mp 14905 2372 15682
intro 15683
mp 15418 15485 15684
intro 15685
dne 15686
intro 15687
intro 15688
gen 15689
gen 15690
mp 15198 15416 15691
intro 15692
intro 15693
mp 15220 2372 2372
intro 15695
intro 15696
mp 15222 2372 15697
intro 15698
dne 15699
mp 15220 15694 15700
intro 15701
mp 15216 2372 2372
intro 15703
intro 15704
mp 15222 2372 15705
intro 15706
dne 15707
mp 15216 15702 15708
intro 15709
mp 15223 15710 2372
mp 15415 2372 15711
intro 15712
gen 15713
mp 15225 15408 15714
intro 15715
dne 15716
mp 15201 2372 15717
intro 15718
gen 15719
mp 15177 15194 15720
intro 15721
dne 15722
mp 15175 2372 15723
intro 15724
gen 15725
mp 15124 15168 15726
intro 15727
dne 15728
intro 15729
= 25 183
imp 15731 89
all 15732
imp 15733 89
imp 201 123
imp 15734 15735
spec 139 208 15350
spec 15736 17 15737
spec 117 1 2372
mp 117 15738 15739
mp 510 15740 2372
mp 367 15730 15741
intro 15742
intro 15743
gen 15744
mp 15143 15167 15745
mp 15127 15130 15746
intro 15747
intro 15748
intro 15749
gen 15750
gen 15751
gen 15752
gen 15753
mp 751 15118 15754
intro 15755
+ 557 5
= 15757 282
imp 15758 89
all 15759
imp 15760 89
imp 15761 89
imp 703 15762
imp 15763 89
+ 557 17
= 15765 282
imp 15766 89
all 15767
imp 15768 89
imp 15769 89
imp 547 15770
imp 15771 89
= 752 15203
imp 15773 89
all 15774
imp 15775 89
* 15203 1
+ 15777 127
= 15778 599
imp 15779 89
all 15780
imp 15781 89
imp 15782 89
imp 15776 15783
imp 15784 89
= 7 15203
imp 15786 89
all 15787
imp 15788 89
+ 15777 5
= 15790 599
imp 15791 89
all 15792
imp 15793 89
imp 15794 89
imp 15789 15795
imp 15796 89
imp 15797 2093
imp 15785 15798
* 15230 1
+ 15800 17
= 15801 606
imp 15802 89
all 15803
imp 15804 89
imp 15805 89
imp 15234 15806
imp 15807 89
= 7 15230
imp 15809 89
all 15810
imp 15811 89
+ 15800 5
= 15813 606
imp 15814 89
all 15815
imp 15816 89
imp 15817 89
imp 15812 15818
imp 15819 89
imp 15820 119
imp 15808 15821
all 15822
= 674 777
imp 15824 89
all 15825
imp 15826 89
imp 15827 89
imp 673 15828
imp 15829 89
= 392 777
imp 15831 89
all 15832
imp 15833 89
imp 15834 89
imp 390 15835
imp 15836 89
imp 15837 119
imp 15830 15838
all 15839
all 15840
spec 693 142 2372
spec 15841 267 15842
spec 15823 5 15843
spec 15799 1 15844
+ 15208 5
= 599 15846
imp 15847 89
all 15848
imp 15849 89
imp 15850 89
imp 15789 15851
imp 15852 89
imp 15853 15797
* 601 1
+ 15855 5
= 15856 606
imp 15857 89
all 15858
imp 15859 89
imp 15860 89
imp 605 15861
imp 15862 89
imp 615 15863
all 15864
= 777 274
imp 15866 89
all 15867
imp 15868 89
imp 15869 89
imp 272 15870
imp 15871 89
= 406 777
imp 15873 89
all 15874
imp 15875 89
imp 15876 89
imp 272 15877
imp 15878 89
imp 15872 15879
all 15880
all 15881
spec 698 142 2372
spec 15882 127 15883
spec 15865 17 15884
spec 15854 5 15885
mp 556 15886 2372
mp 15772 15845 15887
spec 15854 1 15885
mp 711 15889 2372
mp 15764 15888 15890
intro 15891
intro 15892
gen 15893
gen 15894
gen 15895
gen 15896
gen 15897
mp 718 15756 15898
intro 15899
mp 272 2372 2372
intro 15901
intro 15902
mp 280 2372 15903
intro 15904
dne 15905
mp 272 2372 15906
mp 278 2372 2372
intro 15908
intro 15909
mp 280 2372 15910
intro 15911
dne 15912
spec 15767 1 2372
* 515 5
+ 15915 17
= 15916 1
subst 2407 142 274 2372 6268
= 15916 42
= 557 548
spec 66 268 2372
spec 15920 1 15921
refl 406
law 15923
subst 15919 405 273 15922 15924
subst 15917 274 142 15918 15925
mp 407 15914 15926
intro 15927
mp 15769 2372 15928
intro 15929
gen 15930
mp 277 15913 15931
intro 15932
dne 15933
mp 410 15907 15934
intro 15935
intro 15936
gen 15937
gen 15938
gen 15939
gen 15940
mp 699 15900 15941
intro 15942
imp 660 89
all 15944
+ 655 17
= 656 15946
= 3443 7343
= 142 127
imp 15948 15949
spec 6260 17 6261
spec 15950 655 15951
+ 4021 142
= 15953 1
= 599 1
+ 4007 127
+ 4021 127
= 15956 15957
= 752 650
imp 15959 89
all 15960
imp 15961 89
= 649 876
imp 15963 89
all 15964
imp 15965 89
+ 1031 127
= 15967 599
+ 4007 142
= 15969 599
imp 15970 219
imp 15968 15971
imp 15966 15972
= 2496 1296
imp 15974 89
all 15975
imp 15976 89
+ 1184 142
= 15978 606
* 876 1
+ 15980 282
= 15981 606
imp 15982 219
imp 15979 15983
imp 15977 15984
all 15985
= 2584 2619
imp 15987 89
all 15988
imp 15989 89
+ 1297 282
= 15991 777
* 1296 1
+ 15993 17
= 15994 777
imp 15995 219
imp 15992 15996
imp 15990 15997
all 15998
all 15999
= 649 2833
imp 16001 89
all 16002
imp 16003 89
+ 2620 127
= 16005 810
* 2619 1
+ 16007 17
= 16008 810
imp 16009 219
imp 16006 16010
imp 16004 16011
all 16012
all 16013
all 16014
all 6190
spec 668 282 2372
spec 16016 142 16017
spec 16015 17 16018
spec 16000 127 16019
spec 15986 1 16020
spec 15973 5 16021
mp 15962 16022 2372
mp 660 16023 2372
mp 657 16024 2372
mp 123 9043 16025
= 2496 876
imp 16027 89
all 16028
imp 16029 89
= 15953 599
= 15956 599
imp 16032 367
imp 16031 16033
imp 16030 16034
= 2584 1296
imp 16036 89
all 16037
imp 16038 89
+ 1184 282
= 16040 606
+ 15980 142
= 16042 606
imp 16043 219
imp 16041 16044
imp 16039 16045
all 16046
= 6234 2619
imp 16048 89
all 16049
imp 16050 89
+ 1297 599
= 16052 777
imp 16053 15996
imp 16051 16054
all 16055
all 16056
spec 16015 127 16018
spec 16057 17 16058
spec 16047 5 16059
spec 16035 1 16060
mp 654 16061 2372
mp 657 16062 2372
mp 660 16063 2372
mp 219 16026 16064
subst 1634 5 1 16065 3541
subst 1779 1 5 16066 3880
refl 15946
law 16068
subst 15958 5 1 16067 16069
= 1 15967
refl 659
law 16072
subst 16071 659 282 2372 16073
subst 15955 659 15946 16070 16074
subst 15954 282 15946 16075 2372
mp 15947 15952 16076
mp 4019 2372 16077
intro 16078
gen 16079
mp 15945 2372 16080
intro 16081
dne 16082
mp 37 2372 16083
intro 16084
gen 16085
mp 677 2372 16086
intro 16087
dne 16088
intro 16089
mp 685 2372 2372
intro 16091
intro 16092
mp 687 2372 16093
intro 16094
dne 16095
mp 685 16090 16096
intro 16097
mp 390 2372 2372
intro 16099
intro 16100
mp 687 2372 16101
intro 16102
dne 16103
mp 390 16098 16104
intro 16105
mp 688 16106 2372
intro 16107
mp 678 2372 2372
intro 16109
intro 16110
mp 680 2372 16111
intro 16112
dne 16113
mp 678 16108 16114
intro 16115
intro 8345
intro 16117
mp 680 2372 16118
intro 16119
dne 16120
mp 673 16116 16121
intro 16122
mp 681 16123 2372
intro 16124
intro 16125
gen 16126
gen 16127
gen 16128
gen 16129
mp 694 15943 16130
intro 16131
s 15953
+ 16133 1
= 16134 15953
imp 16135 89
all 16136
imp 16137 89
spec 196 656 2372
+ 15967 1
= 16140 15953
imp 16141 89
all 16142
imp 16143 89
= 16134 15967
imp 16145 89
all 16146
imp 16147 89
+ 8779 282
s 16149
+ 16150 1
* 876 17
+ 16152 142
= 16151 16153
imp 16154 89
all 16155
imp 16156 89
+ 16153 1
= 16158 5
imp 16159 89
all 16160
imp 16161 89
= 16151 5
imp 16163 89
all 16164
imp 16165 89
imp 16162 16166
imp 16157 16167
* 1296 142
+ 16169 599
s 16170
+ 16171 1
= 16172 17
imp 16173 89
all 16174
imp 16175 89
= 16172 5
imp 16177 89
all 16178
imp 16179 89
imp 123 16180
imp 16176 16181
all 16182
s 656
spec 140 16184 2372
spec 16183 659 16185
spec 16168 656 16186
+ 4021 650
+ 16188 1
= 16189 15967
imp 16190 89
all 16191
imp 16192 89
= 16134 16188
imp 16194 89
all 16195
imp 16196 89
+ 8779 876
= 16151 16198
imp 16199 89
all 16200
imp 16201 89
+ 16198 1
= 16203 5
imp 16204 89
all 16205
imp 16206 89
imp 16207 16166
imp 16202 16208
+ 655 648
spec 16183 16210 16185
spec 16209 659 16211
+ 4021 648
+ 16213 1
= 16214 16188
imp 16215 89
all 16216
imp 16217 89
= 16134 16213
imp 16219 89
all 16220
imp 16221 89
+ 8779 650
= 16151 16223
imp 16224 89
all 16225
imp 16226 89
+ 16223 1
= 16228 5
imp 16229 89
all 16230
imp 16231 89
imp 16232 16166
imp 16227 16233
+ 655 386
spec 16183 16235 16185
spec 16234 16210 16236
= 16184 16235
= 16133 1
imp 16239 16166
spec 125 16184 2372
spec 16240 16235 16241
= 1 16213
addS 655 127
law 16244
refl 16235
law 16246
subst 16243 16235 16184 16245 16247
mp 16238 16242 16248
mp 16222 16237 16249
+ 4021 1
= 16251 4021
imp 16252 89
all 16253
imp 16254 89
+ 8779 1
= 16256 8779
imp 16257 89
all 16258
imp 16259 89
+ 8779 5
= 16228 16261
imp 16262 89
all 16263
imp 16264 89
imp 2504 16265
imp 16260 16266
+ 16169 1
= 16268 16169
imp 16269 89
all 16270
imp 16271 89
+ 16169 17
+ 16273 1
+ 16169 5
= 16274 16275
imp 16276 89
all 16277
imp 16278 89
imp 123 16279
imp 16272 16280
all 16281
+ 9974 1
= 16283 127
imp 16284 89
all 16285
imp 16286 89
+ 9974 17
+ 16288 1
= 16289 150
imp 16290 89
all 16291
imp 16292 89
imp 123 16293
imp 16287 16294
all 16295
all 16296
spec 159 655 2372
spec 16297 655 16298
spec 16282 386 16299
spec 16267 648 16300
spec 107 655 2372
mp 16255 16301 16302
mp 654 16303 2372
mp 16218 16250 16304
mp 16197 16212 16305
+ 1031 1
= 16307 15967
imp 16308 89
all 16309
imp 16310 89
= 16189 1031
imp 16312 89
all 16313
imp 16314 89
= 16203 16152
imp 16316 89
all 16317
imp 16318 89
+ 16152 1
= 16320 5
imp 16321 89
all 16322
imp 16323 89
imp 16324 16207
imp 16319 16325
+ 16169 1296
+ 16327 1
= 16328 17
imp 16329 89
all 16330
imp 16331 89
= 16328 5
imp 16333 89
all 16334
imp 16335 89
imp 123 16336
imp 16332 16337
all 16338
spec 140 16210 2372
spec 16339 658 16340
spec 16326 659 16341
* 650 183
+ 16343 1
= 16344 1031
imp 16345 89
all 16346
imp 16347 89
= 16189 16343
imp 16349 89
all 16350
imp 16351 89
* 876 386
= 16203 16353
imp 16354 89
all 16355
imp 16356 89
+ 16353 1
= 16358 5
imp 16359 89
all 16360
imp 16361 89
imp 16362 16207
imp 16357 16363
* 648 6
spec 16339 16365 16340
spec 16364 658 16366
= 16210 16365
= 16188 1
imp 16369 16207
spec 125 16210 2372
spec 16370 16365 16371
= 1 16343
mulS 648 5
law 16374
refl 16365
law 16376
subst 16373 16365 16210 16375 16377
mp 16368 16372 16378
mp 16352 16367 16379
= 16358 1184
imp 16381 89
all 16382
imp 16383 89
imp 5221 16384
imp 8778 16385
= 6234 1296
imp 16387 89
all 16388
imp 16389 89
* 1296 17
+ 16391 1
= 16392 1297
imp 16393 89
all 16394
imp 16395 89
imp 123 16396
imp 16390 16397
all 16398
= 9874 127
imp 16400 89
all 16401
imp 16402 89
* 2619 17
+ 16404 1
= 16405 163
imp 16406 89
all 16407
imp 16408 89
imp 123 16409
imp 16403 16410
all 16411
all 16412
spec 172 648 2372
spec 16413 648 16414
spec 16399 6 16415
spec 16386 1 16416
mp 8774 16417 8813
mp 201 16418 2372
mp 16348 16380 16419
mp 16315 16342 16420
= 659 659
spec 16309 17 2372
mp 16422 16423 16073
intro 16424
mp 16311 16421 16425
mp 16193 16306 16426
mp 16148 16187 16427
= 659 656
= 15967 1
imp 16430 16162
spec 125 659 2372
spec 16431 656 16432
= 1 15953
refl 656
law 16435
subst 16434 656 282 2372 16436
subst 16430 282 656 16437 2372
mp 16429 16433 16438
mp 16144 16428 16439
mp 16138 16139 16440
intro 16441
imp 219 89
spec 646 1 2372
spec 645 5 16444
mp 16443 16445 2372
mp 201 16442 16446
intro 16447
dne 16448
intro 16449
intro 16450
intro 16451
gen 16452
gen 16453
gen 16454
gen 16455
gen 16456
gen 16457
mp 669 16132 16458
intro 16459
imp 1779 89
spec 225 1 2372
spec 224 5 16462
mp 219 16463 8054
imp 2093 136
spec 125 5 2372
spec 16465 1 16466
subst 1779 1 5 2372 3880
mp 119 16467 16468
mp 123 2372 16469
intro 16470
mp 16461 16464 16471
intro 16472
gen 16473
gen 16474
mp 647 16460 16475
intro 16476
+ 5 273
= 16478 142
spec 5190 273 2372
* 5 515
+ 17 16481
= 16482 1
spec 3511 273 3512
subst 16483 274 142 15918 16484
mp 16479 16480 16485
intro 16486
mp 5192 2372 16487
intro 16488
gen 16489
mp 277 15913 16490
intro 16491
dne 16492
intro 16493
gen 16494
gen 16495
gen 16496
gen 16497
mp 644 16477 16498
intro 16499
s 6214
* 16501 1
* 15203 17
s 16503
= 16502 16504
imp 16505 89
all 16506
imp 16507 89
imp 2046 16508
all 16509
imp 16510 89
all 16511
imp 219 455
imp 332 16513
all 16514
* 6 599
s 16516
* 16517 1
* 9566 17
s 16519
= 16518 16520
imp 16521 89
all 16522
imp 16523 89
imp 510 16524
all 16525
imp 16526 89
all 16527
imp 16528 89
imp 16515 16529
imp 447 16530
spec 529 17 2372
spec 16531 5 16532
mp 580 16533 2372
mp 587 16534 2372
+ 15208 127
= 5 16536
imp 16537 89
all 16538
imp 16539 89
imp 16540 89
imp 15776 16541
imp 16542 89
imp 786 14905
imp 770 16544
all 16545
all 16546
imp 16547 89
imp 16543 16548
imp 16549 89
imp 16550 89
all 16551
imp 16552 89
s 15915
* 514 282
+ 16555 17
* 16554 16556
+ 282 16557
= 16558 549
imp 16559 89
all 16560
imp 16561 89
imp 16562 89
imp 547 16563
imp 16564 89
* 15230 127
s 16566
* 15229 606
+ 16568 142
* 16567 16569
+ 606 16570
= 16571 608
imp 16572 89
all 16573
imp 16574 89
imp 16575 89
imp 605 16576
imp 16577 89
imp 615 16578
imp 598 16579
all 16580
all 16581
imp 16582 89
imp 16565 16583
imp 16584 89
s 405
* 267 142
+ 16587 5
* 16586 16588
+ 142 16589
spec 16551 16590 2372
= 25 514
imp 16592 89
all 16593
imp 16594 89
imp 136 9800
spec 190 5 2372
spec 16596 267 16597
= 143 514
imp 16599 89
all 16600
imp 16601 89
imp 2489 136
imp 6133 16603
imp 123 722
imp 1329 16605
all 16606
spec 140 5 2372
spec 16607 127 16608
spec 16604 267 16609
mp 5110 16610 2372
+ 9469 1
= 16612 514
imp 16613 89
all 16614
imp 16615 89
= 143 9469
imp 16617 89
all 16618
imp 16619 89
* 51 282
= 1344 16621
imp 16622 89
all 16623
imp 16624 89
+ 16621 1
= 16626 5
imp 16627 89
all 16628
imp 16629 89
imp 16630 2489
imp 16625 16631
spec 4304 8906 4305
spec 16632 267 16633
= 127 8906
spec 7924 8906 7925
= 1 9469
spec 56 127 2372
refl 8906
law 16639
subst 16637 8906 127 16638 16640
mp 16635 16636 16641
mp 16620 16634 16642
= 143 142
imp 16644 89
all 16645
imp 16646 89
= 16626 655
imp 16648 89
all 16649
imp 16650 89
imp 2489 16651
imp 6093 16652
= 319 650
imp 16654 89
all 16655
imp 16656 89
+ 8508 1
= 16658 1031
imp 16659 89
all 16660
imp 16661 89
imp 123 16662
imp 16657 16663
all 16664
= 16658 163
imp 16666 89
all 16667
imp 16668 89
imp 123 16669
imp 580 16670
all 16671
all 16672
spec 172 51 2372
spec 16673 183 16674
spec 16665 127 16675
spec 16653 127 16676
spec 323 17 2372
mp 6089 16677 16678
spec 107 127 2372
mp 16647 16679 16680
mp 16616 16643 16681
mp 16602 16611 16682
mp 16595 16598 16683
mp 547 2372 16684
* 1 16588
+ 16686 142
* 16687 268
+ 16688 5
= 16590 16689
spec 16560 16687 2372
s 557
* 16692 16556
+ 282 16693
* 1 16556
+ 16695 282
* 16696 515
+ 16697 17
= 16694 16698
s 15777
* 15202 599
+ 16701 5
* 16700 16702
+ 599 16703
* 1 16702
+ 16705 599
* 16706 15203
+ 16707 5
= 16704 16708
all 16709
s 15800
* 15229 17
+ 16712 5
* 16711 16713
+ 17 16714
* 1 16713
+ 16716 17
* 16717 15230
+ 16718 5
= 16715 16719
all 16720
all 16721
spec 542 267 2372
spec 16722 142 16723
spec 16710 5 16724
spec 16699 1 16725
mp 16690 16691 16726
intro 16727
mp 16562 16685 16728
intro 16729
mp 16565 2372 16730
= 15855 16570
imp 16732 89
all 16733
imp 16734 89
* 14462 1
= 16736 5
imp 16737 89
all 16738
imp 16739 89
+ 777 5
= 16741 14499
imp 16742 89
all 16743
imp 16744 89
imp 16745 89
imp 14498 16746
imp 16747 89
imp 16740 16748
imp 14506 16749
+ 16701 127
* 16504 16751
= 184 14508
imp 16753 89
all 16754
imp 16755 89
+ 14513 17
= 810 16757
imp 16758 89
all 16759
imp 16760 89
imp 16761 89
imp 16756 16762
imp 16763 89
* 14508 1
= 16765 5
imp 16766 89
all 16767
imp 16768 89
+ 810 5
= 16770 16757
imp 16771 89
all 16772
imp 16773 89
imp 16774 89
imp 16756 16775
imp 16776 89
imp 16769 16777
imp 16764 16778
all 16779
= 184 15010
imp 16781 89
all 16782
imp 16783 89
+ 15015 17
= 1249 16785
imp 16786 89
all 16787
imp 16788 89
imp 16789 89
imp 16784 16790
imp 16791 89
* 15010 1
= 16793 5
imp 16794 89
all 16795
imp 16796 89
+ 1249 5
= 16798 16785
imp 16799 89
all 16800
imp 16801 89
imp 16802 89
imp 16784 16803
imp 16804 89
imp 16797 16805
imp 16792 16806
all 16807
all 16808
= 1511 549
imp 16810 89
all 16811
imp 16812 89
imp 16813 89
imp 547 16814
imp 16815 89
+ 1511 5
= 16817 549
imp 16818 89
all 16819
imp 16820 89
imp 16821 89
imp 547 16822
imp 16823 89
imp 561 16824
imp 16816 16825
all 16826
all 16827
all 16828
spec 575 599 2372
spec 16829 282 16830
spec 16809 5 16831
spec 16780 1 16832
spec 16750 16752 16833
mp 615 16834 2372
= 15855 16567
imp 16836 89
all 16837
imp 16838 89
* 876 606
s 16840
* 16841 142
s 16842
= 16736 16843
imp 16844 89
all 16845
imp 16846 89
* 16843 5
= 16736 16848
imp 16849 89
all 16850
imp 16851 89
imp 16847 16852
= 16765 17
imp 16854 89
all 16855
imp 16856 89
= 16765 69
imp 16858 89
all 16859
imp 16860 89
imp 16857 16861
all 16862
spec 352 16501 2372
spec 16863 16504 16864
spec 16853 16751 16865
* 6 606
s 16867
* 16868 1
= 16869 16843
imp 16870 89
all 16871
imp 16872 89
imp 5680 16873
spec 16874 5 2372
mp 598 16875 2372
mp 16839 16866 16876
mp 16735 16835 16877
intro 16878
intro 16879
gen 16880
gen 16881
mp 16582 16731 16882
intro 16883
mp 16585 16591 16884
intro 16885
mp 16553 2372 16886
intro 16887
gen 16888
mp 16512 16535 16889
intro 16890
dne 16891
intro 16892
intro 16893
intro 16894
gen 16895
gen 16896
gen 16897
gen 16898
mp 639 16500 16899
intro 16900
mp 547 2372 2372
intro 16902
intro 16903
mp 555 2372 16904
intro 16905
dne 16906
mp 547 2372 16907
mp 553 2372 2372
intro 16909
intro 16910
mp 555 2372 16911
intro 16912
dne 16913
+ 599 17
= 16915 16536
imp 16916 89
all 16917
imp 16918 89
= 15777 17
imp 16920 89
all 16921
+ 15235 142
= 2895 16923
imp 16924 89
all 16925
imp 16926 89
* 8 15203
+ 16928 127
= 16915 16929
spec 16925 8 2372
* 18 15230
+ 16932 142
= 7343 16933
* 5 15203
+ 16935 127
= 1 606
refl 599
law 16938
subst 16937 599 16936 2372 16939
* 17 15230
+ 16941 142
+ 16942 1
= 16943 16933
* 15230 5
= 1 16945
refl 15777
law 16947
subst 16946 15777 17 2372 16948
subst 1867 17 15777 16949 4030
+ 16942 16945
= 16951 1
* 1 4759
* 5 4759
+ 283 127
+ 16954 16955
+ 5 16956
+ 3575 16957
+ 16953 16958
+ 1 16959
= 1 16933
= 16933 1
+ 16954 283
+ 5 16963
+ 3575 16964
+ 16953 16965
+ 1 16966
+ 16967 127
* 5 4819
* 17 4819
+ 16970 6925
+ 17 16971
+ 937 16972
+ 16969 16973
+ 5 16974
+ 16975 142
= 16976 1
+ 16966 127
+ 1 16978
+ 16974 142
+ 5 16980
= 16981 8
= 16980 1
+ 16965 127
+ 16953 16984
+ 16973 142
+ 16969 16986
+ 16969 1
= 16987 16988
= 16986 1
+ 16964 127
+ 3575 16991
+ 16972 142
+ 937 16993
+ 937 1
= 16994 16995
= 16993 1
+ 16963 127
+ 5 16998
+ 16971 142
+ 17 17000
= 17001 25
+ 16971 1
+ 6925 1
+ 16970 17004
= 17003 17005
* 599 606
* 127 17007
+ 17008 5
+ 17009 1
+ 17008 8
= 17010 17011
all 17012
spec 23 16954 2372
spec 17013 283 17014
spec 17006 127 17015
refl 16999
law 17017
subst 17002 16998 16956 17016 17018
+ 16972 1
+ 17 17003
= 17020 17021
spec 3454 16963 3455
spec 17022 127 17023
subst 16997 16999 16957 17019 17024
refl 16992
law 17026
subst 16996 16991 16957 17025 17027
+ 16973 1
+ 937 17020
= 17029 17030
+ 7061 5
+ 17032 1
+ 7061 8
= 17033 17034
all 17035
spec 23 3575 2372
spec 17036 16964 17037
spec 17031 127 17038
subst 16990 16992 16958 17028 17039
refl 16985
law 17041
subst 16989 16984 16958 17040 17042
+ 16974 1
+ 16969 17029
= 17044 17045
* 17 17007
+ 17047 5
+ 17048 1
+ 17047 8
= 17049 17050
all 17051
spec 23 16953 2372
spec 17052 16965 17053
spec 17046 127 17054
subst 16983 16985 16959 17043 17055
refl 16979
law 17057
subst 16982 16978 16959 17056 17058
+ 16975 1
+ 5 17044
= 17060 17061
spec 23 1 2372
spec 22 16966 17063
spec 17062 127 17064
subst 16977 16979 16960 17059 17065
= 16933 3443
= 16932 1
+ 4759 282
+ 51 17069
* 13 17070
+ 4819 599
+ 51 17072
* 7755 17073
= 17074 1
+ 16953 3575
+ 1 17076
+ 17077 16964
+ 16969 937
+ 5 17079
+ 17080 16972
= 17081 1
+ 17076 16964
+ 1 17083
+ 17079 16972
+ 5 17085
= 17086 8
+ 17079 1
+ 16969 16995
= 17088 17089
spec 17052 3575 17053
spec 17090 16964 17091
refl 17084
law 17093
subst 17087 17083 16966 17092 17094
+ 17080 1
+ 5 17088
= 17096 17097
spec 22 17076 17063
spec 17098 16964 17099
subst 17082 17084 16967 17095 17100
* 1 17070
* 5 17070
+ 17102 17103
* 5 17073
* 17 17073
+ 17105 17106
= 17107 1
+ 17077 17103
+ 17080 17106
= 17110 17096
= 17106 1
* 5 17069
+ 3694 17113
* 17 17072
+ 4522 17115
= 17116 1
+ 5 17113
+ 17 17115
= 17119 25
+ 4819 1
* 17 17121
+ 16970 70
= 17122 17123
* 127 8
+ 163 341
= 17125 17126
all 17127
spec 74 5 2372
spec 17128 4759 17129
spec 17124 282 17130
refl 17118
law 17132
subst 17120 17113 16963 17131 17133
+ 1 17115
= 17116 17135
refl 17114
law 17137
subst 17136 3694 5 13060 17138
subst 17117 17118 16964 17134 17139
* 17 319
+ 4522 70
= 17141 17142
spec 17128 51 17129
spec 17143 17069 17144
subst 17112 17114 16964 17140 17145
refl 17109
law 17147
subst 17111 17103 16964 17146 17148
+ 1 17106
= 17107 17150
= 17105 1
* 1 17069
+ 52 17153
* 5 17072
+ 3694 17155
= 17156 1
+ 1 17153
+ 5 17155
= 17159 8
* 5 17121
+ 16969 59
= 17161 17162
spec 73 4759 3704
spec 17163 282 17164
refl 17158
law 17166
subst 17160 17153 17076 17165 17167
+ 1 17155
= 17156 17169
refl 17154
law 17171
subst 17170 52 1 3712 17172
subst 17157 17158 17077 17168 17173
spec 3719 17069 3720
subst 17152 17154 17077 17174 17175
refl 17104
law 17177
subst 17151 17102 17077 17176 17178
subst 17108 17109 17078 17149 17179
* 7755 1
+ 59 70
= 17181 17182
spec 80 1 2372
spec 79 5 17184
spec 17183 17070 17185
subst 17075 17104 17078 17180 17186
subst 17075 17078 16967 17101 17187
* 13 15203
* 7755 15230
= 17190 17181
= 15230 1
+ 17069 51
+ 17072 51
= 17194 1
+ 51 282
+ 4759 17196
+ 4819 319
+ 51 17121
= 17198 17199
+ 17007 8
+ 17007 1
+ 5 17202
= 17201 17203
all 17204
spec 34 4759 2372
spec 17205 51 17206
spec 17200 282 17207
+ 4759 3640
+ 599 51
+ 4819 17210
= 17211 17121
spec 7415 51 7416
refl 17209
law 17214
subst 17212 3640 17196 17213 17215
+ 17072 1
+ 4819 1503
= 17217 17218
+ 17007 5
+ 17220 1
= 17221 17201
all 17222
spec 23 4759 2372
spec 17223 282 17224
spec 17219 51 17225
subst 17195 17209 17197 17216 17226
subst 17195 17197 17070 17208 17227
s 17069
= 1 17194
+ 17069 0
s 17231
+ 17072 0
s 17233
= 17234 208
add0 17069
law 17236
refl 17232
law 17238
subst 17235 17231 17069 17237 17239
addS 17069 0
law 17241
subst 17195 17232 17229 17240 17242
refl 17193
law 17244
subst 17230 17193 17229 17243 17245
= 15230 208
= 15229 1
* 3628 282
* 17196 599
= 17250 1
+ 282 4759
spec 7415 4759 7416
+ 16621 4759
* 51 599
+ 17255 4819
+ 1 4819
= 17256 17257
spec 56 282 2372
refl 17254
law 17260
subst 17258 16621 282 17259 17261
* 17196 1
+ 55 1283
= 17263 17264
spec 3619 142 3620
spec 17265 282 17266
subst 17251 17254 17252 17262 17267
subst 17251 17252 17069 17253 17268
= 15229 6949
= 650 1
= 1 3640
= 3640 1
+ 142 0
s 17274
= 3173 208
add0 142
law 17277
refl 17275
law 17279
subst 17276 17274 142 17278 17280
addS 142 0
law 17282
subst 17273 17275 648 17281 17283
refl 3440
law 17285
subst 17272 3440 648 17284 17286
subst 17271 3440 3628 3646 17287
refl 15202
law 17289
subst 17270 648 3628 17288 17290
subst 17248 17249 17069 17269 17291
refl 15203
law 17293
subst 17247 15202 17069 17292 17294
subst 17192 17229 17193 17246 17295
subst 17192 17193 17070 17228 17296
refl 17189
law 17298
subst 17191 15203 17070 17297 17299
= 16932 15235
refl 16928
law 17302
subst 17301 8 13 7777 17303
subst 17068 17189 17071 17300 17304
subst 17068 17071 16967 17188 17305
refl 16929
law 17307
subst 17067 16928 16967 17306 17308
subst 16962 16968 16960 17066 17309
subst 16961 16929 16960 17310 17308
+ 16957 17077
+ 6925 142
+ 16970 17313
+ 17 17314
+ 17315 17080
= 17316 1
+ 3575 16956
+ 16953 17318
+ 1 17319
+ 5 17320
+ 937 17314
+ 16969 17322
+ 5 17323
+ 17 17324
= 17325 1
+ 5 17319
+ 1 17327
+ 17 17323
+ 5 17329
= 17330 8
= 17329 1
+ 5 17318
+ 16953 17333
+ 17 17322
+ 16969 17335
= 17336 16988
+ 17 16995
+ 937 25
= 17338 17339
spec 3434 3575 3435
spec 17340 16956 17341
refl 17334
law 17343
subst 17337 17333 16958 17342 17344
+ 17 16988
+ 16969 25
= 17346 17347
spec 3434 16953 3435
spec 17348 17318 17349
subst 17332 17334 16959 17345 17350
refl 17328
law 17352
subst 17331 17327 16959 17351 17353
spec 3434 1 3435
spec 32 17319 17355
subst 17326 17328 16960 17354 17356
+ 16956 17077
+ 5 17358
+ 17314 17080
+ 17 17360
= 17361 25
= 17360 1
+ 3575 16955
+ 16953 17364
+ 1 17365
+ 16954 17366
+ 937 17313
+ 16969 17368
+ 5 17369
+ 16970 17370
= 17371 1
+ 16954 17365
+ 1 17373
+ 16970 17369
+ 5 17375
= 17376 8
= 17375 1
+ 16954 17364
+ 16953 17379
+ 16970 17368
+ 16969 17381
= 17382 16988
+ 16970 16995
+ 16970 1
+ 937 17385
= 17384 17386
+ 17008 1
+ 5 17388
= 17011 17389
all 17390
spec 34 16954 2372
spec 17391 3575 17392
spec 17387 16955 17393
refl 17380
law 17395
subst 17383 17379 17318 17394 17396
+ 16970 16988
+ 16969 17385
= 17398 17399
spec 17391 16953 17392
spec 17400 17364 17401
subst 17378 17380 17319 17397 17402
refl 17374
law 17404
subst 17377 17373 17319 17403 17405
+ 16970 8
+ 5 17385
= 17407 17408
spec 17391 1 17392
spec 17409 17365 17410
subst 17372 17374 17320 17406 17411
+ 16955 17077
+ 16954 17413
+ 17313 17080
+ 16970 17415
= 17416 17385
= 17415 1
+ 3575 127
+ 16953 17419
+ 1 17420
+ 283 17421
+ 937 142
+ 16969 17423
+ 5 17424
+ 6925 17425
= 17426 1
+ 283 17420
+ 1 17428
+ 6925 17424
+ 5 17430
= 17431 8
= 17430 1
+ 283 17419
+ 16953 17434
+ 6925 17423
+ 16969 17436
= 17437 16988
+ 6925 16995
+ 937 17004
= 17439 17440
+ 6991 8
+ 6991 1
+ 5 17443
= 17442 17444
all 17445
spec 34 283 2372
spec 17446 3575 17447
spec 17441 127 17448
refl 17435
law 17450
subst 17438 17434 17364 17449 17451
+ 6925 16988
+ 16969 17004
= 17453 17454
spec 17446 16953 17447
spec 17455 17419 17456
subst 17433 17435 17365 17452 17457
refl 17429
law 17459
subst 17432 17428 17365 17458 17460
+ 6925 8
+ 5 17004
= 17462 17463
spec 17446 1 17447
spec 17464 17420 17465
subst 17427 17429 17366 17461 17466
+ 127 17077
+ 283 17468
+ 142 17080
+ 6925 17470
= 17471 17004
= 17470 1
+ 127 17076
+ 1 17474
+ 142 17079
+ 5 17476
= 17477 8
= 17476 1
+ 127 3575
+ 16953 17480
+ 142 937
+ 16969 17482
= 17483 16988
spec 3444 3575 3445
refl 17481
law 17486
subst 17484 17480 17419 17485 17487
+ 142 16988
+ 16969 143
= 17489 17490
spec 3503 16953 3504
spec 17491 3575 17492
subst 17479 17481 17420 17488 17493
refl 17475
law 17495
subst 17478 17474 17420 17494 17496
spec 3503 1 3504
spec 3635 17076 17498
subst 17473 17475 17421 17497 17499
refl 17469
law 17501
subst 17472 17468 17421 17500 17502
+ 17313 1
+ 6925 143
= 17504 17505
+ 6991 5
+ 17507 1
= 17508 17442
all 17509
spec 23 283 2372
spec 17510 127 17511
spec 17506 17077 17512
subst 17418 17469 17422 17503 17513
subst 17418 17422 17366 17467 17514
refl 17414
law 17516
subst 17417 17413 17366 17515 17517
+ 17314 1
+ 16970 17504
= 17519 17520
spec 17013 16955 17014
spec 17521 17077 17522
subst 17363 17414 17367 17518 17523
subst 17363 17367 17320 17412 17524
refl 17359
law 17526
subst 17362 17358 17320 17525 17527
+ 17315 1
+ 17 17519
= 17529 17530
spec 3454 16956 3455
spec 17531 17077 17532
subst 17317 17359 17321 17528 17533
subst 17317 17321 16960 17357 17534
+ 16957 15777
+ 17315 16945
= 17537 17529
= 16945 1
* 17070 1
* 17073 5
= 17541 1
* 17069 1
+ 55 17543
* 17072 5
+ 248 17545
= 17546 1
+ 1 17543
+ 5 17545
= 17549 8
= 17545 1
+ 12541 1283
* 4819 5
+ 17553 4833
= 17554 1
+ 16953 1283
+ 16969 4833
= 17557 16988
= 1554 6949
spec 66 282 2372
spec 17559 1 17560
refl 17556
law 17562
subst 17558 1283 3575 17561 17563
= 17554 8074
= 17553 1
* 142 3575
* 282 937
= 17568 1
* 3546 282
* 283 1
* 5 1283
= 17571 17572
spec 85 142 4997
spec 17573 282 17574
* 1428 282
* 1952 599
= 17577 6949
refl 17576
law 17579
subst 17578 1428 3546 3578 17580
= 1 17577
spec 14025 1 14026
spec 5012 282 17583
subst 17582 17576 17567 17584 17580
subst 17569 17576 17570 17581 17585
subst 17569 17570 16953 17575 17586
* 282 4833
= 17588 1283
refl 12542
law 17590
subst 17589 1283 3575 17561 17591
* 4819 1
* 282 1554
= 17593 17594
spec 14025 282 14026
spec 17595 1 17596
subst 17566 12542 17567 17592 17597
subst 17566 17567 16953 17587 17598
refl 17552
law 17600
subst 17565 12541 16953 17599 17601
subst 17555 17556 17076 17564 17602
* 17072 1
+ 17593 1554
= 17604 17605
* 17220 1
* 17007 1
+ 17608 59
= 17607 17609
all 17610
spec 80 4759 2372
spec 17611 282 17612
spec 17606 1 17613
subst 17551 17552 17076 17603 17614
refl 17548
law 17616
subst 17550 17543 17076 17615 17617
+ 1 17545
= 17546 17619
refl 17544
law 17621
subst 17620 55 1 3608 17622
subst 17547 17548 17077 17618 17623
* 17073 1
+ 55 17604
= 17625 17626
spec 3619 17069 3620
spec 17627 1 17628
subst 17542 17544 17077 17624 17629
= 16945 64
subst 17631 15203 17070 17297 16948
subst 17539 17540 17077 17630 17632
refl 17536
law 17634
subst 17538 15777 17077 17633 17635
+ 1 16945
= 16951 17637
= 16942 1
= 16942 3443
= 16941 1
= 16941 70
refl 16935
law 17643
subst 17642 15203 17070 17297 17644
subst 17641 17103 16964 17146 17645
refl 16936
law 17647
subst 17640 16935 16964 17646 17648
subst 17639 16991 16957 17025 17649
+ 16936 15777
refl 17651
law 17652
subst 17638 16936 16957 17650 17653
subst 16952 17536 17312 17636 17654
subst 16952 17312 16960 17535 17655
subst 16952 16960 16929 17311 17656
subst 16944 15777 17 16950 17657
subst 16934 16936 599 16940 17658
mp 16930 16931 17659
intro 17660
mp 16927 2372 17661
intro 17662
gen 17663
mp 16922 2372 17664
intro 17665
dne 17666
mp 16919 2372 17667
intro 17668
gen 17669
mp 552 16914 17670
intro 17671
dne 17672
mp 566 16908 17673
intro 17674
intro 17675
intro 17676
gen 17677
gen 17678
gen 17679
gen 17680
gen 17681
mp 576 16901 17682
intro 17683
* 753 2079
+ 127 17685
= 17686 1
* 1 3571
* 127 127
* 17 17689
* 1 17690
+ 17 2206
+ 5 17692
+ 17691 17693
+ 4978 17694
+ 17688 17695
+ 64 17696
* 5 2079
+ 17698 127
* 17699 648
+ 17700 17
= 1 17701
= 17701 1
+ 17691 17692
+ 4978 17704
+ 17688 17705
+ 64 17706
+ 17707 5
* 5 2201
* 142 142
* 127 17710
* 5 17711
+ 127 4457
+ 17712 17713
+ 12510 17714
+ 17709 17715
+ 4489 17716
+ 17717 17
= 17718 1
+ 17706 5
+ 64 17720
+ 17716 17
+ 4489 17722
+ 4489 1
= 17723 17724
= 17722 1
+ 17705 5
+ 17688 17727
+ 17715 17
+ 17709 17729
+ 17709 1
= 17730 17731
= 17729 1
+ 17704 5
+ 4978 17734
+ 17714 17
+ 12510 17736
+ 12510 1
= 17737 17738
= 17736 1
+ 17692 5
+ 17691 17741
+ 17713 17
+ 17712 17743
+ 17712 1
= 17744 17745
= 17743 1
+ 5 2206
+ 17 17748
+ 127 25
+ 17 128
= 17750 17751
spec 3636 5 3637
spec 17752 2206 17753
+ 2206 5
+ 17 17755
+ 4457 17
+ 127 17757
= 17758 128
+ 4457 1
+ 1 4457
= 17760 17761
spec 15 2206 2372
spec 17762 5 17763
refl 17756
law 17765
subst 17759 17755 17748 17764 17766
+ 17713 1
+ 127 17760
= 17768 17769
spec 3655 2206 3656
spec 17770 5 17771
subst 17747 17756 17749 17767 17772
subst 17747 17749 17693 17754 17773
refl 17742
law 17775
subst 17746 17741 17693 17774 17776
+ 17714 1
+ 17712 17768
= 17778 17779
* 282 282
* 142 17781
* 17 17782
+ 17783 5
+ 17784 1
+ 17783 8
= 17785 17786
all 17787
spec 23 17691 2372
spec 17788 17692 17789
spec 17780 5 17790
subst 17740 17742 17694 17777 17791
refl 17735
law 17793
subst 17739 17734 17694 17792 17794
+ 17715 1
+ 12510 17778
= 17796 17797
* 17 4759
+ 17799 5
+ 17800 1
+ 17799 8
= 17801 17802
all 17803
spec 23 4978 2372
spec 17804 17704 17805
spec 17798 5 17806
subst 17733 17735 17695 17795 17807
refl 17728
law 17809
subst 17732 17727 17695 17808 17810
+ 17716 1
+ 17709 17796
= 17812 17813
* 17 884
+ 17815 5
+ 17816 1
+ 17815 8
= 17817 17818
all 17819
spec 23 17688 2372
spec 17820 17705 17821
spec 17814 5 17822
subst 17726 17728 17696 17811 17823
refl 17721
law 17825
subst 17725 17720 17696 17824 17826
+ 17717 1
+ 4489 17812
= 17828 17829
+ 17755 1
+ 2206 8
= 17831 17832
all 17833
spec 23 64 2372
spec 17834 17706 17835
spec 17830 5 17836
subst 17719 17721 17697 17827 17837
= 17701 42
= 17700 1
+ 4978 17
+ 64 17841
* 17842 3426
+ 12510 127
+ 4489 17844
* 17845 3628
= 17846 1
+ 64 17688
+ 17848 17705
+ 4489 17709
+ 17850 1
+ 4489 17731
= 17851 17852
spec 17834 17688 17835
spec 17853 17705 17854
* 64 3426
* 17841 3426
+ 17856 17857
* 4489 3628
* 17844 3628
+ 17859 17860
= 17861 1
+ 17848 17857
+ 17850 17860
= 17864 17851
= 17860 1
+ 4978 17691
+ 17867 17692
+ 12510 17712
+ 17869 1
+ 12510 17745
= 17870 17871
spec 17804 17691 17805
spec 17872 17692 17873
* 4978 3426
* 17 3426
+ 17875 17876
* 12510 3628
* 127 3628
+ 17878 17879
= 17880 1
+ 17867 17876
+ 17869 17879
= 17883 17870
= 17879 1
+ 4522 2206
* 127 51
+ 17887 4457
= 17888 17761
refl 17886
law 17890
subst 17889 4522 17 4523 17891
* 127 319
+ 17887 341
= 17893 17894
* 142 8
+ 1984 1428
= 17896 17897
all 17898
spec 74 17 2372
spec 17899 51 17900
spec 17895 127 17901
subst 17885 17886 17692 17892 17902
refl 17882
law 17904
subst 17884 17876 17692 17903 17905
+ 1 17879
= 17880 17907
= 17878 1
* 4978 51
* 4978 127
+ 17910 17911
* 12510 51
* 12510 142
+ 17913 17914
= 17915 1
+ 4978 17911
+ 12510 17914
= 17918 17738
= 17914 1
* 2206 127
* 1 17921
* 4457 142
* 5 17923
= 17924 59
spec 5061 127 5062
refl 17922
law 17927
subst 17925 17921 17690 17926 17928
* 12510 1
* 5 5059
= 17930 17931
spec 85 2206 4997
spec 17932 127 17933
subst 17920 17922 17691 17929 17934
refl 17917
law 17936
subst 17919 17911 17691 17935 17937
+ 1 17914
= 17915 17939
spec 53 4978 2372
refl 17912
law 17942
subst 17940 17910 4978 17941 17943
subst 17916 17917 17867 17938 17944
* 12510 319
+ 17913 17930
= 17946 17947
* 17799 8
* 17799 5
* 17799 1
+ 17950 17951
= 17949 17952
all 17953
spec 74 4978 2372
spec 17954 51 17955
spec 17948 127 17956
subst 17909 17912 17867 17945 17957
refl 17877
law 17959
subst 17908 17875 17867 17958 17960
subst 17881 17882 17868 17906 17961
* 17844 1
+ 17930 341
= 17963 17964
* 17800 1
+ 17951 59
= 17966 17967
all 17968
spec 80 4978 2372
spec 17969 17 17970
spec 17965 3426 17971
subst 17866 17877 17868 17962 17972
subst 17866 17868 17705 17874 17973
refl 17863
law 17975
subst 17865 17857 17705 17974 17976
+ 1 17860
= 17861 17978
= 17859 1
* 64 51
* 64 127
+ 17981 17982
* 4489 51
* 4489 142
+ 17984 17985
= 17986 1
+ 64 17982
+ 4489 17985
= 17989 17724
* 4489 1
* 5 70
= 17991 17992
spec 85 5 4997
spec 17993 127 17994
refl 17988
law 17996
subst 17990 17982 17688 17995 17997
+ 1 17985
= 17986 17999
spec 53 64 2372
refl 17983
law 18002
subst 18000 17981 64 18001 18003
subst 17987 17988 17848 17998 18004
* 4489 319
+ 17984 17991
= 18006 18007
* 2206 8
* 2206 5
+ 18010 5024
= 18009 18011
all 18012
spec 74 64 2372
spec 18013 51 18014
spec 18008 127 18015
subst 17980 17983 17848 18005 18016
refl 17858
law 18018
subst 17979 17856 17848 18017 18019
subst 17862 17863 17849 17977 18020
* 17845 1
+ 17991 17963
= 18022 18023
* 17755 1
+ 5024 59
= 18025 18026
all 18027
spec 80 64 2372
spec 18028 17841 18029
spec 18024 3426 18030
subst 17847 17858 17849 18021 18031
subst 17847 17849 17707 17855 18032
* 17842 386
* 17845 648
= 18035 18022
= 648 1
= 1 3440
= 3440 1
= 17275 208
refl 13298
law 18041
subst 18040 5626 127 5628 18042
addS 127 0
law 18044
subst 18039 13298 386 18043 18045
refl 3438
law 18047
subst 18038 3438 386 18046 18048
subst 18037 3438 3426 3446 18049
refl 18034
law 18051
subst 18036 386 3426 18050 18052
* 1 648
= 17700 18054
= 17699 1
+ 64 4978
+ 18057 17
+ 4489 12510
+ 18059 1
+ 4489 17738
= 18060 18061
spec 17834 4978 17835
spec 18062 17 18063
= 17699 7343
= 17698 1
* 1 17748
* 5 25
+ 4489 59
= 18068 18069
spec 73 5 3704
spec 18070 2206 18071
= 17698 59
= 2079 1
= 2079 42
refl 532
law 18076
subst 18075 436 2206 4989 18077
subst 18074 17755 17748 17764 18078
refl 535
law 18080
subst 18073 532 17748 18079 18081
subst 18066 18067 18057 18072 18082
refl 536
law 18084
subst 18065 535 18057 18083 18085
subst 18056 18058 17842 18064 18086
refl 537
law 18088
subst 18055 536 17842 18087 18089
subst 17840 18034 17843 18053 18090
subst 17840 17843 17707 18033 18091
refl 538
law 18093
subst 17839 537 17707 18092 18094
subst 17703 17708 17697 17838 18095
subst 17702 538 17697 18096 18094
+ 17691 17748
+ 4978 18098
+ 17688 18099
+ 64 18100
+ 17 18101
+ 17 4457
+ 17712 18103
+ 12510 18104
+ 17709 18105
+ 4489 18106
+ 127 18107
= 18108 1
+ 17 18100
+ 64 18110
+ 127 18106
+ 4489 18112
= 18113 17724
= 18112 1
+ 17 18099
+ 17688 18116
+ 127 18105
+ 17709 18118
= 18119 17731
= 18118 1
+ 17 18098
+ 4978 18122
+ 127 18104
+ 12510 18124
= 18125 17738
= 18124 1
+ 17691 17749
+ 127 18103
+ 17712 18129
= 18130 17745
refl 18128
law 18132
subst 18131 17749 17693 17754 18133
+ 127 17745
+ 17712 128
= 18135 18136
spec 3636 17691 3637
spec 18137 17748 18138
subst 18127 18128 17694 18134 18139
refl 18123
law 18141
subst 18126 18122 17694 18140 18142
+ 127 17738
+ 12510 128
= 18144 18145
spec 3636 4978 3637
spec 18146 18098 18147
subst 18121 18123 17695 18143 18148
refl 18117
law 18150
subst 18120 18116 17695 18149 18151
+ 127 17731
+ 17709 128
= 18153 18154
spec 3636 17688 3637
spec 18155 18099 18156
subst 18115 18117 17696 18152 18157
refl 18111
law 18159
subst 18114 18110 17696 18158 18160
+ 127 17724
+ 4489 128
= 18162 18163
spec 3636 64 3637
spec 18164 18100 18165
subst 18109 18111 17697 18161 18166
= 17686 128
= 17685 1
+ 1 1058
+ 51 18170
* 18171 17748
+ 5 4717
+ 51 18173
* 18174 18103
= 18175 1
+ 17688 17867
+ 64 18177
+ 17748 18178
+ 17709 17869
+ 4489 18180
+ 18103 18181
= 18182 1
+ 17691 2206
+ 4978 18184
+ 17688 18185
+ 64 18186
+ 5 18187
+ 17712 4457
+ 12510 18189
+ 17709 18190
+ 4489 18191
+ 17 18192
= 18193 1
+ 5 18186
+ 64 18195
+ 17 18191
+ 4489 18197
= 18198 17724
= 18197 1
+ 5 18185
+ 17688 18201
+ 17 18190
+ 17709 18203
= 18204 17731
= 18203 1
+ 5 18184
+ 4978 18207
+ 17 18189
+ 12510 18209
= 18210 17738
+ 17 17745
+ 17712 25
= 18212 18213
spec 3434 17691 3435
spec 18214 2206 18215
refl 18208
law 18217
subst 18211 18207 18098 18216 18218
+ 17 17738
+ 12510 25
= 18220 18221
spec 3434 4978 3435
spec 18222 18184 18223
subst 18206 18208 18099 18219 18224
refl 18202
law 18226
subst 18205 18201 18099 18225 18227
+ 17 17731
+ 17709 25
= 18229 18230
spec 3434 17688 3435
spec 18231 18185 18232
subst 18200 18202 18100 18228 18233
refl 18196
law 18235
subst 18199 18195 18100 18234 18236
+ 17 17724
+ 4489 25
= 18238 18239
spec 3434 64 3435
spec 18240 18186 18241
subst 18194 18196 18101 18237 18242
+ 2206 18178
+ 5 18244
+ 4457 18181
+ 17 18246
= 18247 25
= 18246 1
+ 2206 18177
+ 64 18250
+ 4457 18180
+ 4489 18252
= 18253 17724
= 18252 1
+ 2206 17867
+ 17688 18256
+ 4457 17869
+ 17709 18258
= 18259 17731
= 18258 1
+ 2206 17691
+ 4978 18262
+ 4457 17712
+ 12510 18264
= 18265 17738
spec 17762 17691 17763
refl 18263
law 18268
subst 18266 18262 18184 18267 18269
+ 4457 17738
+ 12510 17760
= 18271 18272
+ 4759 8
+ 4759 1
+ 5 18275
= 18274 18276
all 18277
spec 34 2206 2372
spec 18278 4978 18279
spec 18273 17691 18280
subst 18261 18263 18185 18270 18281
refl 18257
law 18283
subst 18260 18256 18185 18282 18284
+ 4457 17731
+ 17709 17760
= 18286 18287
spec 18278 17688 18279
spec 18288 17867 18289
subst 18255 18257 18186 18285 18290
refl 18251
law 18292
subst 18254 18250 18186 18291 18293
+ 4457 17724
+ 4489 17760
= 18295 18296
spec 18278 64 18279
spec 18297 18177 18298
subst 18249 18251 18187 18294 18299
refl 18245
law 18301
subst 18248 18244 18187 18300 18302
+ 18103 1
+ 17 17760
= 18304 18305
spec 3454 2206 3455
spec 18306 18178 18307
subst 18183 18245 18188 18303 18308
subst 18183 18188 18101 18243 18309
* 51 17748
* 18170 17748
+ 18311 18312
* 51 18103
* 18173 18103
+ 18314 18315
= 18316 1
+ 17748 18312
+ 18103 18315
= 18319 18304
= 18315 1
+ 17688 17691
+ 18057 18322
+ 17709 17712
+ 18059 18324
= 18325 1
+ 4978 18322
+ 64 18327
+ 12510 18324
+ 4489 18329
= 18330 17724
+ 12510 17731
+ 17709 17738
= 18332 18333
+ 17799 1
+ 5 18335
= 17802 18336
all 18337
spec 34 4978 2372
spec 18338 17688 18339
spec 18334 17691 18340
refl 18328
law 18342
subst 18331 18327 18177 18341 18343
spec 18062 18322 18063
subst 18326 18328 18178 18344 18345
* 1058 17748
+ 18067 18347
* 5 18103
* 4717 18103
+ 18349 18350
= 18351 1
+ 18057 18347
+ 18059 18350
= 18354 18060
= 18350 1
* 1058 5
* 1058 2206
+ 18357 18358
* 4717 17
* 4717 4457
+ 18360 18361
= 18362 1
+ 17688 18358
+ 17709 18361
= 18365 17731
= 18361 1
* 127 2206
* 1 18368
* 142 4457
* 5 18370
= 18371 59
= 18370 1
* 436 127
* 2078 142
= 18375 3546
refl 18374
law 18377
subst 18376 436 2206 4989 18378
= 1 18375
* 142 341
= 4964 18381
spec 5013 17 5014
spec 18382 127 18383
subst 18380 18374 18368 18384 18378
subst 18373 18374 17921 18379 18385
subst 18373 17921 17690 17926 18386
refl 18369
law 18388
subst 18372 18368 17690 18387 18389
spec 4996 2206 4998
subst 18367 18369 17691 18390 18391
refl 18364
law 18393
subst 18366 18358 17691 18392 18394
+ 1 18361
= 18362 18396
= 18360 1
* 1 163
* 5 161
= 18400 59
refl 18399
law 18402
subst 18401 163 3571 12523 18403
spec 4996 5 4998
subst 18398 18399 17688 18404 18405
refl 18359
law 18407
subst 18397 18357 17688 18406 18408
subst 18363 18364 18322 18395 18409
* 4717 25
+ 18360 4994
= 18411 18412
* 2196 8
* 2196 5
* 2196 1
+ 18415 18416
= 18414 18417
all 18418
spec 74 1058 2372
spec 18419 5 18420
spec 18413 2206 18421
subst 18356 18359 18322 18410 18422
refl 18353
law 18424
subst 18355 18347 18322 18423 18425
+ 1 18350
= 18351 18427
refl 18348
law 18429
subst 18428 18067 18057 18072 18430
subst 18352 18353 18323 18426 18431
* 18173 1
+ 59 4994
= 18433 18434
spec 79 1058 17184
spec 18435 17748 18436
subst 18321 18348 18323 18432 18437
subst 18321 18323 18178 18346 18438
refl 18318
law 18440
subst 18320 18312 18178 18439 18441
+ 1 18315
= 18316 18443
= 18314 1
* 51 2206
+ 248 18446
* 51 4457
+ 8508 18448
= 18449 1
+ 5 18446
+ 17 18448
= 18452 25
spec 56 2206 2372
refl 18451
law 18455
subst 18453 18446 2206 18454 18456
+ 1 18448
= 18449 18458
spec 56 5 2372
refl 18447
law 18461
subst 18459 248 5 18460 18462
subst 18450 18451 17748 18457 18463
* 51 25
+ 8508 55
= 18465 18466
* 51 8
+ 248 55
= 18468 18469
all 18470
spec 74 51 2372
spec 18471 5 18472
spec 18467 2206 18473
subst 18445 18447 17748 18464 18474
refl 18313
law 18476
subst 18444 18311 17748 18475 18477
subst 18317 18318 18179 18442 18478
* 18174 1
+ 55 18433
= 18480 18481
spec 3619 18170 3620
spec 18482 17748 18483
subst 18176 18313 18179 18479 18484
subst 18176 18179 18101 18310 18485
* 18171 532
* 18174 2079
= 18488 18480
refl 18487
law 18490
subst 18489 532 17748 18079 18491
* 1 2079
= 17685 18493
= 753 1
+ 18170 51
+ 18173 51
= 18497 1
+ 51 1058
+ 1 18499
+ 5 319
+ 51 8
= 18501 18502
spec 34 1 2372
spec 33 51 18504
spec 18503 1058 18505
+ 1058 51
+ 1 18507
+ 4717 51
+ 5 18509
= 18510 8
+ 4717 1
+ 1 4717
= 18512 18513
spec 15 1058 2372
spec 18514 51 18515
refl 18508
law 18517
subst 18511 18507 18499 18516 18518
+ 18173 1
+ 5 18512
= 18520 18521
spec 22 1058 17063
spec 18522 51 18523
subst 18498 18508 18500 18519 18524
subst 18498 18500 18171 18506 18525
s 18170
= 1 18497
+ 18170 0
s 18529
+ 18173 0
s 18531
= 18532 208
add0 18170
law 18534
refl 18530
law 18536
subst 18533 18529 18170 18535 18537
addS 18170 0
law 18539
subst 18498 18530 18527 18538 18540
refl 18496
law 18542
subst 18528 18496 18527 18541 18543
= 753 208
= 655 1
* 3426 1
* 3628 5
= 18548 1
+ 55 341
+ 248 1984
= 18551 1
+ 1 341
+ 5 1984
= 18554 8
refl 18553
law 18556
subst 18555 341 1058 5003 18557
+ 1 1984
= 18551 18559
refl 18550
law 18561
subst 18560 55 1 3608 18562
subst 18552 18553 18170 18558 18563
* 3628 1
+ 55 1428
= 18565 18566
spec 3619 127 3620
spec 18567 1 18568
subst 18549 18550 18170 18564 18569
= 655 64
refl 391
law 18572
subst 18571 386 3426 18050 18573
subst 18546 18547 18170 18570 18574
refl 531
law 18576
subst 18545 391 18170 18575 18577
subst 18495 18527 18496 18544 18578
subst 18495 18496 18171 18526 18579
refl 533
law 18581
subst 18494 531 18171 18580 18582
subst 18169 18487 18172 18492 18583
subst 18169 18172 18101 18486 18584
refl 534
law 18586
subst 18168 533 18101 18585 18587
subst 17687 18102 17697 18167 18588
subst 17687 17697 538 18097 18589
gen 18590
gen 18591
gen 18592
gen 18593
mp 543 17684 18594
intro 18595
imp 510 16508
all 18597
imp 18598 89
all 18599
imp 18600 89
imp 219 18601
all 18602
spec 18602 1 2372
spec 107 1 2372
mp 107 18604 18605
intro 18606
imp 390 16508
all 18608
imp 18609 89
all 18610
imp 18611 89
imp 466 18612
imp 18602 18613
all 18614
= 7 0
imp 18616 89
all 18617
imp 18618 89
imp 18619 521
all 18620
imp 18621 89
all 18622
imp 18623 89
imp 112 18624
ind 18602
s 6151
* 18627 1
* 268 0
s 18629
= 18628 18630
imp 18631 89
all 18632
imp 18633 89
imp 18619 18634
all 18635
spec 18622 0 2372
spec 196 1 2372
imp 112 201
imp 266 18639
spec 5224 0 5225
spec 18640 1 18641
mp 18619 18642 2372
mp 112 18643 6358
mp 195 18638 18644
intro 18645
dne 18646
intro 18647
gen 18648
mp 18636 18637 18649
intro 18650
intro 18651
mp 18625 18626 18652
spec 15736 5 15737
mp 117 18654 15739
mp 466 18655 2372
mp 219 2372 18656
* 15230 17
s 18658
= 16518 18659
imp 18660 89
all 18661
imp 18662 89
imp 5205 18663
all 18664
imp 18665 89
all 18666
imp 18667 89
* 471 5
= 18669 16700
imp 18670 89
all 18671
imp 18672 89
imp 18673 89
all 18674
* 601 5
= 18676 16711
imp 18677 89
all 18678
imp 18679 89
imp 18680 89
all 18681
imp 18682 89
imp 2046 18683
imp 16647 18684
imp 15228 18685
imp 2790 18686
imp 6141 4846
imp 332 18688
all 18689
* 772 5
s 16736
= 18691 18692
imp 18693 89
all 18694
imp 18695 89
imp 18696 89
all 18697
imp 18698 89
imp 466 18699
imp 5192 18700
imp 18690 18701
imp 5307 18702
all 18703
imp 451 4850
imp 332 18705
all 18706
* 805 5
* 14582 1
s 18709
= 18708 18710
imp 18711 89
all 18712
imp 18713 89
imp 18714 89
all 18715
imp 18716 89
imp 466 18717
imp 462 18718
imp 18707 18719
imp 5345 18720
all 18721
all 18722
spec 487 127 2372
spec 18723 17 18724
spec 18704 17 18725
spec 18687 5 18726
mp 447 18727 2372
mp 458 18728 2372
spec 107 17 2372
mp 5094 18729 18730
mp 827 18731 2372
* 16841 17
s 18733
= 16869 18734
imp 18735 89
all 18736
imp 18737 89
imp 8329 18738
all 18739
imp 18740 89
all 18741
imp 18742 89
= 7 876
imp 18744 89
all 18745
imp 18746 89
* 15487 1
* 15518 17
s 18749
= 18748 18750
imp 18751 89
all 18752
imp 18753 89
imp 18747 18754
all 18755
imp 18756 89
all 18757
imp 18758 89
* 142 18734
+ 18760 17
* 16841 18761
s 18762
= 16869 18763
imp 18764 89
all 18765
imp 18766 89
imp 8329 18767
all 18768
* 17 16700
+ 18770 1
spec 18757 18771 2372
* 805 1
= 18773 5
imp 18774 89
all 18775
imp 18776 89
s 16945
* 16567 18778
* 127 18778
+ 18780 5
* 15230 18781
s 18782
= 1 18763
* 16841 1
s 18785
* 142 18786
+ 18787 1
* 16841 18788
s 18789
* 16843 18786
= 18790 18791
* 15518 1
s 18793
* 5 18794
+ 18795 1
* 15518 18796
s 18797
* 15518 5
s 18799
* 18800 18794
= 18798 18801
all 18802
spec 498 15230 2372
spec 18803 127 18804
spec 18792 5 18805
refl 18783
law 18807
subst 18784 18783 18779 18806 18808
imp 2364 89
* 16843 18734
= 16869 18811
imp 18812 89
all 18813
imp 18814 89
* 15518 282
s 18816
= 18773 18817
imp 18818 89
all 18819
imp 18820 89
* 18817 5
= 18773 18822
imp 18823 89
all 18824
imp 18825 89
imp 18821 18826
= 16793 17
imp 18828 89
all 18829
imp 18830 89
= 16793 69
imp 18832 89
all 18833
imp 18834 89
imp 18831 18835
all 18836
* 208 599
s 18838
spec 352 18839 2372
spec 18837 16567 18840
spec 18827 18778 18841
= 18748 18817
imp 18843 89
all 18844
imp 18845 89
imp 5680 18846
spec 18847 1 2372
spec 224 142 16462
spec 354 142 5206
mp 8329 18850 2372
mp 10837 18849 18851
mp 18810 18852 2372
mp 2087 18848 18853
mp 16873 18842 18854
mp 18815 2372 18855
intro 18856
* 15518 127
s 18858
* 18817 18859
= 18748 18860
imp 18861 89
all 18862
imp 18863 89
subst 1779 1 142 2372 3880
* 876 777
s 18866
* 18867 1
= 18868 5
imp 18869 89
all 18870
imp 18871 89
* 18778 16567
= 1 18811
* 16843 1
* 1 16843
= 18875 18876
spec 66 16567 2372
spec 18877 18778 18878
refl 18779
law 18880
subst 18874 18779 18873 18879 18881
* 14552 1
= 18883 18734
imp 18884 89
all 18885
imp 18886 89
= 18868 18859
imp 18888 89
all 18889
imp 18890 89
* 18859 5
= 18868 18892
imp 18893 89
all 18894
imp 18895 89
imp 18891 18896
* 1296 810
s 18898
* 18899 1
= 18900 17
imp 18901 89
all 18902
imp 18903 89
= 18900 69
imp 18905 89
all 18906
imp 18907 89
imp 18904 18908
all 18909
spec 352 14523 2372
spec 18910 18778 18911
spec 18897 16567 18912
* 14523 17
= 18914 18778
spec 18885 17 2372
mp 18915 18916 2372
intro 18917
mp 18887 18913 18918
subst 18872 18873 18779 18882 18919
subst 18864 142 1 18865 18920
mp 18815 2372 18921
intro 18922
mp 18810 18857 18923
intro 18924
dne 18925
subst 18777 18779 18783 18809 18926
intro 18927
gen 18928
mp 18769 18772 18929
intro 18930
mp 18759 2372 18931
intro 18932
gen 18933
mp 18672 2372 18934
intro 18935
dne 18936
mp 18743 2372 18937
intro 18938
gen 18939
mp 18675 18732 18940
intro 18941
dne 18942
mp 18668 2372 18943
intro 18944
gen 18945
mp 18600 18657 18946
intro 18947
dne 18948
intro 18949
intro 18950
gen 18951
mp 18615 18653 18952
mp 18603 18607 18953
intro 18954
intro 18955
gen 18956
gen 18957
mp 530 18596 18958
intro 18959
s 163
* 17 18961
+ 18962 5
* 127 18963
s 18964
= 18965 1
* 17 17
* 5 18967
* 1 18968
+ 1379 4489
+ 18969 18970
+ 51 18971
s 436
* 18973 18961
= 1 18974
= 18974 1
+ 51 4489
+ 51 1379
* 18977 18978
+ 51 2206
+ 51 3571
* 18980 18981
= 18982 1
+ 18969 4489
+ 18978 18984
* 5 17690
+ 18986 2206
+ 18981 18987
= 18988 1
+ 1379 18984
+ 51 18990
+ 3571 18987
+ 51 18992
= 18993 319
+ 18986 1
+ 3571 18995
+ 18986 3573
= 18996 18997
+ 2201 8
+ 2201 1
+ 5 19000
= 18999 19001
all 19002
spec 34 1379 2372
spec 19003 18969 19004
spec 18998 4489 19005
refl 18991
law 19007
subst 18994 18990 18971 19006 19008
+ 18981 1
+ 51 3573
= 19010 19011
+ 3486 1
= 19013 18502
all 19014
spec 23 51 2372
spec 19015 1379 19016
spec 19012 18984 19017
subst 18989 18991 18972 19009 19018
* 51 18978
* 4489 18978
+ 19020 19021
* 51 18981
* 2206 18981
+ 19023 19024
= 19025 1
+ 18978 19021
+ 18981 19024
= 19028 19010
= 19024 1
+ 4489 18969
+ 2206 1
+ 1 2206
= 19032 19033
spec 15 4489 2372
spec 19034 18969 19035
* 4489 1379
+ 17984 19037
* 2206 51
* 2206 3571
+ 19039 19040
= 19041 1
+ 4489 19037
+ 2206 19040
= 19044 19032
= 19040 1
* 1 18967
* 5 19047
* 5 17689
* 17 19049
= 19050 1
* 64 18967
spec 17993 18967 17994
* 59 18967
* 69 17689
* 1 17689
= 19055 19056
= 70 1379
spec 66 5 2372
spec 19058 1 19059
refl 19054
law 19061
subst 19057 59 64 19060 19062
= 1 19055
spec 7066 1 7067
spec 84 18967 19065
subst 19064 19054 19048 19066 19062
subst 19051 19054 19052 19063 19067
subst 19051 19052 18969 19053 19068
* 17 1379
* 5 19070
* 127 3571
* 17 19072
= 19073 70
= 19072 1
* 1379 17
spec 5033 17 5034
* 70 17
* 163 127
= 19079 1058
refl 19078
law 19081
subst 19080 70 1379 3586 19082
= 1 19079
spec 5045 17 5048
subst 19084 19078 19070 19085 19082
subst 19075 19078 19076 19083 19086
subst 19075 19076 19047 19077 19087
refl 19071
law 19089
subst 19074 19070 19047 19088 19090
spec 7065 1379 7068
subst 19046 19071 19048 19091 19092
subst 19046 19048 18969 19069 19093
refl 19043
law 19095
subst 19045 19037 18969 19094 19096
+ 1 19040
= 19041 19098
spec 53 4489 2372
refl 19038
law 19101
subst 19099 17984 4489 19100 19102
subst 19042 19043 19031 19097 19103
* 2206 319
+ 19039 5024
= 19105 19106
* 4457 8
+ 5025 5059
= 19108 19109
all 19110
spec 74 4489 2372
spec 19111 51 19112
spec 19107 1379 19113
subst 19030 19038 19031 19104 19114
subst 19030 19031 18984 19036 19115
refl 19027
law 19117
subst 19029 19021 18984 19116 19118
+ 1 19024
= 19025 19120
= 19023 1
* 51 1379
+ 10169 19123
* 51 3571
+ 10169 19125
= 19126 1
+ 51 19123
+ 51 19125
= 19129 319
spec 56 1379 2372
refl 19128
law 19132
subst 19130 19123 1379 19131 19133
+ 1 19125
= 19126 19135
refl 19124
law 19137
subst 19136 10169 51 10249 19138
subst 19127 19128 18978 19134 19139
* 51 319
+ 10169 55
= 19141 19142
spec 18471 51 18472
spec 19143 1379 19144
subst 19122 19124 18978 19140 19145
refl 19022
law 19147
subst 19121 19020 18978 19146 19148
subst 19026 19027 18985 19119 19149
* 18980 1
+ 55 5024
= 19151 19152
spec 3619 4489 3620
spec 19153 18978 19154
subst 18983 19022 18985 19150 19155
subst 18983 18985 18972 19019 19156
* 18977 489
* 18980 18961
= 19159 19151
= 18961 1
+ 1379 51
+ 1 3571
= 3573 19163
spec 15 1379 2372
spec 19164 51 19165
s 1379
+ 3571 51
= 1 19168
= 19168 1
+ 1379 0
s 19171
+ 3571 0
s 19173
= 19174 208
add0 1379
law 19176
refl 19172
law 19178
subst 19175 19171 1379 19177 19179
addS 1379 0
law 19181
subst 19170 19172 19167 19180 19182
refl 19162
law 19184
subst 19169 19162 19167 19183 19185
= 18961 208
refl 489
law 19188
subst 19187 70 1379 3586 19189
subst 19161 19167 19162 19186 19190
subst 19161 19162 18978 19166 19191
refl 19158
law 19193
subst 19160 489 18978 19192 19194
* 1 18961
= 18974 19196
= 18973 1
+ 4489 51
spec 19034 51 19035
s 4489
+ 2206 51
= 1 19202
= 19202 1
+ 4489 0
s 19205
+ 2206 0
s 19207
= 19208 208
add0 4489
law 19210
refl 19206
law 19212
subst 19209 19205 4489 19211 19213
addS 4489 0
law 19215
subst 19204 19206 19201 19214 19216
refl 19199
law 19218
subst 19203 19199 19201 19217 19219
= 18973 208
refl 494
law 19222
subst 19221 69 4489 4490 19223
subst 19198 19201 19199 19220 19224
subst 19198 19199 18977 19200 19225
refl 495
law 19227
subst 19197 494 18977 19226 19228
subst 18976 19158 18979 19195 19229
subst 18976 18979 18972 19157 19230
subst 18975 495 18972 19231 19228
+ 18971 51
+ 3571 2206
+ 18986 19234
+ 19235 51
= 19236 1
+ 51 18970
+ 18969 19238
+ 18986 319
+ 51 18995
= 19240 19241
* 17 17711
+ 19243 8
+ 19243 1
+ 5 19245
= 19244 19246
all 19247
spec 34 18969 2372
spec 19248 51 19249
spec 19242 18970 19250
+ 18970 51
+ 18969 19252
+ 19234 51
+ 18986 19254
= 19255 18995
= 19254 1
+ 1379 18977
+ 3571 319
= 19259 19011
spec 19003 51 19004
spec 19260 4489 19261
+ 1379 19199
+ 3571 19202
= 19264 3573
refl 19263
law 19266
subst 19265 19199 18977 19200 19267
+ 19234 1
+ 3571 19032
= 19269 19270
+ 2201 5
+ 19272 1
= 19273 18999
all 19274
spec 23 1379 2372
spec 19275 4489 19276
spec 19271 51 19277
subst 19257 19263 19258 19268 19278
subst 19257 19258 19238 19262 19279
refl 19253
law 19281
subst 19256 19252 19238 19280 19282
+ 19235 1
+ 18986 19269
= 19284 19285
+ 19243 5
+ 19287 1
= 19288 19244
all 19289
spec 23 18969 2372
spec 19290 18970 19291
spec 19286 51 19292
subst 19237 19253 19239 19283 19293
subst 19237 19239 18972 19251 19294
s 18971
= 1 19236
+ 18971 0
s 19298
+ 19235 0
s 19300
= 19301 208
add0 18971
law 19303
refl 19299
law 19305
subst 19302 19298 18971 19304 19306
addS 18971 0
law 19308
subst 19237 19299 19296 19307 19309
refl 19233
law 19311
subst 19297 19233 19296 19310 19312
= 18965 208
= 18964 1
* 1 4489
+ 19316 5
+ 1 19317
* 17 19318
* 5 2206
+ 19320 17
+ 5 19321
* 127 19322
= 19323 1
* 17 19317
+ 70 19325
* 127 19321
+ 163 19327
= 19328 1
+ 1379 19325
+ 3571 19327
= 19331 3573
= 19327 1
* 17 19316
+ 19334 69
* 127 19320
+ 19336 436
= 19337 1
+ 18969 69
+ 18986 436
= 19340 18995
refl 19339
law 19342
subst 19341 69 4489 4490 19343
+ 1 436
= 19337 19345
= 19336 1
* 17 4489
* 1 19348
* 5 18368
= 19350 59
= 18368 1
* 4489 17
spec 7065 17 7068
* 69 17
= 18374 1058
refl 19355
law 19357
subst 19356 69 4489 4490 19358
= 1 18374
spec 7077 17 7078
subst 19360 19355 19348 19361 19358
subst 19352 19355 19353 19359 19362
subst 19352 19353 18968 19354 19363
refl 19349
law 19365
subst 19351 19348 18968 19364 19366
* 1379 4489
spec 5033 4489 5034
* 70 4489
* 163 2206
= 19371 4978
refl 19370
law 19373
subst 19372 70 1379 3586 19374
= 1 19371
spec 5045 4489 5048
subst 19376 19370 19334 19377 19374
subst 19347 19370 19368 19375 19378
subst 19347 19368 19349 19369 19379
subst 19347 19349 18969 19367 19380
refl 19335
law 19382
subst 19346 19334 18969 19381 19383
subst 19338 19339 18984 19344 19384
+ 19320 1
* 127 19386
+ 19336 341
= 19387 19388
spec 17899 19316 17900
spec 19389 5 19390
subst 19333 19335 18984 19385 19391
refl 19330
law 19393
subst 19332 19325 18984 19392 19394
+ 1 19327
= 19328 19396
refl 19326
law 19398
subst 19397 70 1379 3586 19399
subst 19329 19330 18990 19395 19400
spec 17899 1 17900
spec 17127 19317 19402
subst 19324 19326 18990 19401 19403
subst 19324 18990 18971 19006 19404
= 18964 341
= 18963 1
+ 19317 1
+ 19321 5
= 19409 1
+ 19316 13
+ 19320 8
+ 5 19386
= 19412 19413
* 17 4457
+ 19415 8
+ 19415 1
+ 5 19417
= 19416 19418
all 19419
spec 34 19316 2372
spec 19420 1 19421
spec 19414 5 19422
+ 19316 8
+ 19320 18
= 19425 19386
refl 19424
law 19427
subst 19426 8 13 7777 19428
+ 19321 1
+ 19320 25
= 19430 19431
+ 19415 5
+ 19433 1
= 19434 19416
all 19435
spec 23 19316 2372
spec 19436 5 19437
spec 19432 1 19438
subst 19410 19424 19411 19429 19439
subst 19410 19411 19318 19423 19440
= 18963 13
= 18962 1
* 5 18978
* 17 18981
= 19445 1
+ 5 19316
spec 3511 19316 3512
* 5 1379
+ 3694 19449
* 17 3571
+ 4522 19451
= 19452 1
+ 5 19449
+ 17 19451
= 19455 25
= 19451 1
* 64 17
spec 17993 17 17994
* 59 17
* 69 127
= 19461 1058
refl 19460
law 19463
subst 19462 59 64 19060 19464
= 1 19461
spec 84 17 19065
subst 19466 19460 19449 19467 19464
subst 19457 19460 19458 19465 19468
subst 19457 19458 19316 19459 19469
refl 19454
law 19471
subst 19456 19449 19316 19470 19472
+ 1 19451
= 19452 19474
refl 19450
law 19476
subst 19475 3694 5 13060 19477
subst 19453 19454 19447 19473 19478
spec 17143 1379 17144
subst 19446 19450 19447 19479 19480
subst 19446 19447 19317 19448 19481
= 18962 70
refl 490
law 19484
subst 19483 489 18978 19192 19485
subst 19443 19444 19317 19482 19486
refl 491
law 19488
subst 19442 490 19317 19487 19489
subst 19407 19408 19318 19441 19490
refl 492
law 19492
subst 19406 491 19318 19491 19493
subst 19315 19319 18971 19405 19494
refl 493
law 19496
subst 19314 492 18971 19495 19497
subst 18966 19296 19233 19313 19498
subst 18966 19233 18972 19295 19499
subst 18966 18972 495 19232 19500
gen 19501
gen 19502
gen 19503
mp 499 18960 19504
intro 19505
* 9566 5
* 14523 1
s 19508
= 19507 19509
imp 19510 89
all 19511
imp 19512 89
imp 19513 89
all 19514
imp 19515 89
= 58 282
imp 19517 89
all 19518
spec 15227 208 2372
spec 323 1 2372
mp 323 19520 19521
spec 5213 127 5226
+ 208 5
= 19524 17
spec 508 5 2372
+ 6 17
= 19527 1
+ 51 13
+ 183 5
= 1 19530
= 19530 1
+ 3488 5
= 19533 1
+ 51 18
= 19535 319
refl 18502
law 19537
subst 19536 8 13 7777 19538
+ 3488 1
= 19540 3429
spec 19015 5 19016
spec 19541 1 19542
subst 19534 18502 19529 19539 19543
= 19530 13
refl 7
law 19546
subst 19545 6 3486 3532 19547
subst 19532 19013 19529 19544 19548
subst 19531 7 19529 19549 19547
+ 319 5
spec 19015 1 19016
spec 19014 5 19552
= 19527 42
= 6 1
spec 15 1 2372
spec 14 51 19556
= 1 3510
= 3510 1
s 10258
= 3518 208
add0 1
law 19562
refl 19560
law 19564
subst 19561 10258 1 19563 19565
addS 1 0
law 19567
subst 19559 19560 208 19566 19568
refl 10276
law 19570
subst 19558 10276 208 19569 19571
subst 19555 10276 319 19557 19572
refl 19524
law 19574
subst 19554 208 319 19573 19575
subst 19528 19551 19529 19553 19576
subst 19528 19529 7 19550 19577
subst 19528 7 17 2372 19578
mp 19525 19526 19579
intro 19580
mp 510 19523 19581
mp 2708 19582 2372
mp 2046 19522 19583
* 15369 5
s 18883
= 19585 19586
imp 19587 89
all 19588
imp 19589 89
imp 19590 89
all 19591
imp 19592 89
* 9566 1
* 9565 9565
* 9565 19595
s 19596
= 19594 19597
imp 19598 89
all 19599
= 319 9565
imp 19601 89
all 19602
imp 19603 89
spec 434 467 2372
= 319 655
imp 19606 89
all 19607
imp 19608 89
imp 332 19609
imp 6093 19610
spec 339 183 2372
spec 19611 282 19612
mp 6089 19613 16678
mp 5307 19614 2372
mp 19604 19605 19615
* 650 777
s 19617
* 19618 5
s 18868
= 19619 19620
imp 19621 89
all 19622
imp 19623 89
imp 19624 89
all 19625
imp 19626 89
* 648 15368
* 4334 19628
+ 19629 5
* 15369 19630
= 19631 19586
imp 19632 89
all 19633
imp 19634 89
* 386 9565
* 3075 19636
+ 19637 1
spec 19625 19638 2372
* 9566 19638
* 14523 19637
s 19641
= 19640 19642
spec 19633 19637 2372
= 19631 1
* 9566 19637
+ 19646 19594
* 15369 19629
+ 19648 19585
= 19649 1
+ 19646 19597
* 15368 15368
* 15368 19652
s 19653
+ 19648 19654
= 19655 1
* 600 19637
s 19657
+ 19646 19658
* 14461 19629
s 19660
+ 19648 19661
= 19662 1
+ 9566 600
* 19664 19637
s 19665
+ 15369 14461
* 19667 19629
s 19668
* 1 19629
s 19670
= 19669 19671
= 1 14552
= 14552 1
+ 386 183
* 19675 599
s 19676
+ 648 386
* 19678 606
s 19679
= 19680 1
+ 9565 600
s 19682
= 1 19667
+ 15369 1
+ 15368 1
s 19686
= 19685 19687
spec 11 9565 2372
spec 19688 600 19689
refl 19664
law 19691
subst 19684 19664 19683 19690 19692
= 19680 208
* 19678 1
+ 658 391
= 19695 19696
+ 650 5
* 19698 1
+ 4007 59
= 19699 19700
all 19701
spec 80 386 2372
spec 19702 183 19703
spec 19697 599 19704
refl 19677
law 19706
subst 19694 19676 19682 19705 19707
subst 19681 19683 19664 19693 19708
s 6942
= 14552 19710
+ 386 17
s 19712
= 1 19678
addS 386 17
law 19715
refl 19675
law 19717
subst 19714 19675 19713 19716 19718
= 650 208
+ 648 127
= 1 19721
refl 19712
law 19723
subst 19722 19712 142 2372 19724
refl 648
law 19726
subst 19720 142 19712 19725 19727
subst 17271 19713 19675 19719 19728
refl 14523
law 19730
subst 19711 648 19675 19729 19731
subst 19674 19677 19664 19709 19732
subst 19673 14523 19664 19733 19731
refl 19666
law 19735
subst 19672 19664 14523 19734 19736
+ 19646 19657
s 19738
+ 19648 19660
s 19740
= 19741 208
= 1 19668
* 19667 1
* 15369 1
* 14461 1
+ 19745 19746
= 19744 19747
+ 19618 5
* 19749 1
* 19618 1
+ 19751 59
= 19750 19752
all 19753
spec 80 9566 2372
spec 19754 600 19755
spec 19748 19637 19756
refl 19665
law 19758
subst 19743 19665 19738 19757 19759
refl 19739
law 19761
subst 19742 19738 19665 19760 19762
addS 19646 19657
law 19764
subst 19663 19739 19666 19763 19765
subst 19663 19666 19642 19737 19766
+ 19648 208
= 19655 19768
= 1 19660
= 19660 1
* 183 3075
* 599 19636
* 19772 19773
* 606 19628
* 1 19775
= 19776 19653
* 386 4334
= 1 19778
= 19778 1
* 386 1674
* 648 9320
= 19782 658
refl 19781
law 19784
subst 19783 1674 599 2372 19785
+ 19320 3571
+ 4489 19787
+ 5 19788
= 1 19782
= 19782 1
+ 5 4489
* 3426 19792
* 3628 17692
= 19794 1
+ 19792 19787
+ 17692 1
+ 17 19032
= 19797 19798
spec 3454 4489 3455
spec 19799 19787 19800
* 51 19792
* 127 19792
+ 19802 19803
* 51 17692
* 142 17692
+ 19805 19806
= 19807 1
+ 19792 19803
+ 17692 19806
= 19810 19797
= 19806 1
+ 3571 19320
+ 1 2201
= 19000 19814
spec 15 3571 2372
spec 19815 19320 19816
* 127 4489
+ 163 19818
* 142 2206
+ 161 19820
= 19821 1
+ 3571 19818
+ 2201 19820
= 19824 19000
= 19820 1
* 5 436
* 17 2078
= 19828 70
refl 19827
law 19830
subst 19829 436 2206 4989 19831
* 3571 17
spec 12519 17 12520
* 163 17
* 161 127
= 19836 1058
refl 19835
law 19838
subst 19837 163 3571 12523 19839
= 1 19836
spec 12529 17 12530
subst 19841 19835 19818 19842 19839
subst 19826 19835 19833 19840 19843
subst 19826 19833 19827 19834 19844
subst 19826 19827 19320 19832 19845
refl 19823
law 19847
subst 19825 19818 19320 19846 19848
+ 1 19820
= 19821 19850
refl 19819
law 19852
subst 19851 163 3571 12523 19853
subst 19822 19823 19813 19849 19854
* 142 25
+ 161 1428
= 19856 19857
* 282 8
+ 1952 1283
= 19859 19860
all 19861
spec 74 127 2372
spec 19862 5 19863
spec 19858 4489 19864
subst 19812 19819 19813 19855 19865
subst 19812 19813 19787 19817 19866
refl 19809
law 19868
subst 19811 19803 19787 19867 19869
+ 1 19806
= 19807 19871
= 19805 1
* 51 4489
+ 248 19874
+ 8508 18446
= 19876 1
+ 5 19874
+ 17 18446
= 19879 25
spec 56 4489 2372
refl 19878
law 19882
subst 19880 19874 4489 19881 19883
+ 1 18446
= 19876 19885
refl 19875
law 19887
subst 19886 248 5 18460 19888
subst 19877 19878 19792 19884 19889
spec 18467 4489 18473
subst 19873 19875 19792 19890 19891
refl 19804
law 19893
subst 19872 19802 19792 19892 19894
subst 19808 19809 19796 19870 19895
spec 18567 19792 18568
subst 19795 19804 19796 19896 19897
subst 19795 19796 19789 19801 19898
* 3426 1674
* 3628 9320
= 19901 18565
= 9320 1
* 3488 5
* 3426 17
= 19905 1
+ 248 69
+ 8508 436
= 19908 1
+ 5 69
+ 17 436
= 19911 25
refl 19910
law 19913
subst 19912 69 4489 4490 19914
= 19908 19345
refl 19907
law 19917
subst 19916 248 5 18460 19918
subst 19909 19910 19792 19915 19919
= 18547 18550
spec 3619 17 3620
spec 19921 5 19922
subst 19906 19907 19792 19920 19923
= 9320 1379
refl 1674
law 19926
subst 19925 183 3488 13309 19927
subst 19903 19904 19792 19924 19928
refl 19900
law 19930
subst 19902 1674 19792 19929 19931
* 1 9320
= 19782 19933
subst 19934 386 3426 18050 19785
subst 19791 19900 19793 19932 19935
subst 19791 19793 19789 19899 19936
subst 19790 19781 19789 19937 19785
+ 5 3571
* 3488 19939
+ 17 2201
* 3426 19941
= 19942 1
+ 4489 19320
+ 19939 19944
+ 2206 19415
+ 19941 19946
= 19947 1
+ 3571 19944
+ 5 19949
+ 2201 19946
+ 17 19951
= 19952 25
= 19951 1
+ 4489 19813
+ 2201 19415
+ 2206 19956
= 19957 19032
refl 19955
law 19959
subst 19958 19813 19787 19817 19960
+ 2201 19032
+ 2206 19000
= 19962 19963
+ 884 8
+ 884 1
+ 5 19966
= 19965 19967
all 19968
spec 34 3571 2372
spec 19969 4489 19970
spec 19964 19320 19971
subst 19954 19955 19788 19961 19972
refl 19950
law 19974
subst 19953 19949 19788 19973 19975
+ 19941 1
+ 17 19000
= 19977 19978
spec 3454 3571 3455
spec 19979 19944 19980
subst 19948 19950 19789 19976 19981
* 51 19939
* 17 19939
+ 19983 19984
* 51 19941
* 127 19941
+ 19986 19987
= 19988 1
+ 19939 19984
+ 19941 19987
= 19991 19977
= 19987 1
+ 69 19451
* 127 2201
+ 436 19995
= 19996 1
+ 4489 19451
+ 2206 19995
= 19999 19032
= 19995 1
* 4489 127
spec 7065 127 7068
* 436 142
= 20004 3546
refl 19461
law 20006
subst 20005 69 4489 4490 20007
= 1 20004
spec 7077 127 7078
subst 20009 19461 19451 20010 20007
subst 20001 19461 20002 20008 20011
subst 20001 20002 19320 20003 20012
refl 19998
law 20014
subst 20000 19451 19320 20013 20015
+ 1 19995
= 19996 20017
refl 19994
law 20019
subst 20018 69 4489 4490 20020
subst 19997 19998 19944 20016 20021
* 127 25
+ 436 341
= 20023 20024
spec 17899 5 17900
spec 20025 3571 20026
subst 19993 19994 19944 20022 20027
refl 19990
law 20029
subst 19992 19984 19944 20028 20030
+ 1 19987
= 19988 20032
= 19986 1
+ 248 19125
* 51 2201
+ 8508 20036
= 20037 1
+ 5 19125
+ 17 20036
= 20040 25
spec 56 3571 2372
refl 20039
law 20043
subst 20041 19125 3571 20042 20044
+ 1 20036
= 20037 20046
refl 20035
law 20048
subst 20047 248 5 18460 20049
subst 20038 20039 19939 20045 20050
spec 18467 3571 18473
subst 20034 20035 19939 20051 20052
refl 19985
law 20054
subst 20033 19983 19939 20053 20055
subst 19989 19990 19945 20031 20056
spec 19921 19939 19922
subst 19943 19985 19945 20057 20058
subst 19943 19945 19789 19982 20059
* 3488 3075
* 3426 4334
= 20062 18547
= 4334 1
* 3426 5
* 3628 17
= 20066 1
+ 248 163
+ 8508 161
= 20069 1
+ 5 163
+ 17 161
= 20072 25
refl 20071
law 20074
subst 20073 163 3571 12523 20075
+ 1 161
= 20069 20077
refl 20068
law 20079
subst 20078 248 5 18460 20080
subst 20070 20071 19939 20076 20081
spec 18567 5 18568
subst 20067 20068 19939 20082 20083
= 4334 1379
refl 3075
law 20086
subst 20085 386 3426 18050 20087
subst 20064 20065 19939 20084 20088
refl 20061
law 20090
subst 20063 3075 19939 20089 20091
* 1 4334
= 19778 20093
refl 19772
law 20095
subst 20094 183 3488 13309 20096
subst 19780 20061 19940 20092 20097
subst 19780 19940 19789 20060 20098
subst 19780 19789 19781 19938 20099
subst 19780 19781 9565 19786 20100
subst 19779 19772 9565 20101 20096
* 15368 1
= 20103 19653
= 1 19775
= 19775 1
* 599 386
* 20107 9565
* 606 648
* 20109 15368
* 1 15368
= 20110 20111
spec 6943 386 6944
refl 20108
law 20114
subst 20112 20107 9565 20113 20115
= 1 20110
* 20109 1
* 606 658
= 20118 20119
spec 6970 386 6971
spec 20120 9565 20121
subst 20117 20108 19773 20122 20115
subst 20106 20108 19595 20116 20123
refl 19773
law 20125
subst 20105 19773 19595 20124 20126
refl 19596
law 20128
subst 20104 19595 19773 20127 20129
subst 19777 9565 19772 20102 20130
* 4334 1
* 14461 20132
* 19778 5346
= 20133 20134
* 14507 59
* 655 5490
= 20136 20137
all 20138
* 4021 59
* 1031 70
= 20140 20141
all 20142
all 20143
spec 442 183 2372
spec 20144 599 20145
spec 20139 3075 20146
spec 20135 19636 20147
subst 19771 19774 19596 20131 20148
refl 19657
law 20150
subst 19770 19657 19596 20149 20151
refl 19651
law 20153
subst 19769 19596 19657 20152 20154
subst 19656 19659 19642 19767 20155
+ 19648 1
= 19649 20157
refl 19647
law 20159
subst 20158 19594 19597 2372 20160
subst 19650 19651 19642 20156 20161
+ 19629 1
* 15369 20163
+ 19648 19745
= 20164 20165
* 19618 8
+ 19619 19751
= 20167 20168
all 20169
spec 74 9566 2372
spec 20170 19637 20171
spec 20166 1 20172
subst 19645 19647 19642 20162 20173
mp 19643 19644 20174
intro 20175
mp 19635 19639 20176
intro 20177
mp 19627 2372 20178
intro 20179
gen 20180
mp 19600 19616 20181
intro 20182
dne 20183
mp 19593 2372 20184
intro 20185
gen 20186
mp 19519 19584 20187
intro 20188
dne 20189
mp 19516 2372 20190
intro 20191
gen 20192
mp 465 2372 20193
intro 20194
dne 20195
intro 20196
intro 20197
intro 20198
intro 20199
gen 20200
gen 20201
gen 20202
gen 20203
mp 488 19506 20204
intro 20205
* 2078 69
= 20207 1
* 127 83
* 127 69
* 142 20210
= 20211 1
* 127 17992
* 161 163
= 1 20214
spec 12529 70 12530
refl 438
law 20217
subst 20215 438 20213 20216 20218
= 20211 1428
= 20210 1
* 17 163
= 1 20222
= 20222 1
= 20222 70
refl 17992
law 20226
subst 20225 70 1379 3586 20227
subst 20224 19449 19316 19470 20228
subst 20223 17992 19316 20229 20227
* 17 64
= 19818 1
* 1 69
= 19827 59
refl 20233
law 20235
subst 20234 69 4489 4490 20236
* 1379 5
spec 5033 5 5034
* 70 5
= 19835 1379
refl 20240
law 20242
subst 20241 70 1379 3586 20243
= 1 19835
spec 5045 5 5048
subst 20245 20240 20231 20246 20243
subst 20232 20240 20238 20244 20247
subst 20232 20238 20233 20239 20248
subst 20232 20233 19316 20237 20249
= 20210 341
refl 83
law 20252
subst 20251 59 64 19060 20253
subst 20221 20231 19316 20250 20254
subst 20221 19316 17992 20230 20255
refl 20209
law 20257
subst 20220 83 17992 20256 20258
subst 20212 20213 438 20219 20259
spec 18382 59 18383
subst 20208 20209 438 20260 20261
gen 20262
gen 20263
gen 20264
gen 20265
mp 443 20206 20266
intro 20267
* 17 18967
s 20269
= 1827 20270
imp 20271 89
all 20272
imp 20273 89
s 59
* 6 20275
= 20276 429
spec 20272 20275 2372
s 64
* 208 20279
* 1 1
* 1 20281
s 20282
= 20280 20283
* 6 5
s 20285
* 9813 20286
= 20287 1
+ 20281 20282
+ 20281 20289
+ 20281 20290
+ 1 20291
+ 1 20292
+ 1 20293
+ 51 20294
+ 51 20295
* 208 208
* 208 20297
s 20298
* 6 6
* 6 20300
s 20301
= 1 20302
= 20302 1
+ 20295 51
+ 427 428
+ 427 20306
+ 427 20307
+ 5 20308
+ 5 20309
+ 5 20310
+ 51 20311
+ 20312 51
= 20313 1
+ 20294 51
+ 51 20315
+ 20311 51
+ 51 20317
= 20318 319
= 20317 1
+ 51 20293
+ 1 20321
spec 18503 20293 18505
+ 20293 51
+ 1 20324
+ 20310 51
+ 5 20326
= 20327 8
= 20326 1
+ 51 20292
+ 1 20330
spec 18503 20292 18505
+ 20292 51
+ 1 20333
+ 20309 51
+ 5 20335
= 20336 8
= 20335 1
+ 51 20291
+ 1 20339
spec 18503 20291 18505
+ 20291 51
+ 1 20342
+ 20308 51
+ 5 20344
= 20345 8
= 20344 1
+ 51 20290
+ 20281 20348
+ 427 319
+ 427 1
+ 51 20351
= 20350 20352
+ 18967 8
+ 18967 1
+ 5 20355
= 20354 20356
all 20357
spec 34 20281 2372
spec 20358 51 20359
spec 20353 20290 20360
+ 20290 51
+ 20281 20362
+ 20307 51
+ 427 20364
= 20365 20351
= 20364 1
+ 51 20289
+ 20281 20368
spec 20353 20289 20360
+ 20289 51
+ 20281 20371
+ 20306 51
+ 427 20373
= 20374 20351
= 20373 1
+ 51 20282
+ 20281 20377
spec 20353 20282 20360
+ 20282 51
+ 20281 20380
+ 428 51
+ 427 20382
= 20383 20351
+ 428 1
+ 1 428
= 20385 20386
spec 15 20282 2372
spec 20387 51 20388
refl 20381
law 20390
subst 20384 20380 20377 20389 20391
+ 20306 1
+ 427 20385
= 20393 20394
+ 18967 5
+ 20396 1
= 20397 20354
all 20398
spec 23 20281 2372
spec 20399 20282 20400
spec 20395 51 20401
subst 20376 20381 20378 20392 20402
subst 20376 20378 20368 20379 20403
refl 20372
law 20405
subst 20375 20371 20368 20404 20406
+ 20307 1
+ 427 20393
= 20408 20409
spec 20399 20289 20400
spec 20410 51 20411
subst 20367 20372 20369 20407 20412
subst 20367 20369 20348 20370 20413
refl 20363
law 20415
subst 20366 20362 20348 20414 20416
+ 20308 1
+ 427 20408
= 20418 20419
spec 20399 20290 20400
spec 20420 51 20421
subst 20347 20363 20349 20417 20422
subst 20347 20349 20339 20361 20423
refl 20343
law 20425
subst 20346 20342 20339 20424 20426
+ 20309 1
+ 5 20418
= 20428 20429
spec 22 20291 17063
spec 20430 51 20431
subst 20338 20343 20340 20427 20432
subst 20338 20340 20330 20341 20433
refl 20334
law 20435
subst 20337 20333 20330 20434 20436
+ 20310 1
+ 5 20428
= 20438 20439
spec 22 20292 17063
spec 20440 51 20441
subst 20329 20334 20331 20437 20442
subst 20329 20331 20321 20332 20443
refl 20325
law 20445
subst 20328 20324 20321 20444 20446
+ 20311 1
+ 5 20438
= 20448 20449
spec 22 20293 17063
spec 20450 51 20451
subst 20320 20325 20322 20447 20452
subst 20320 20322 20295 20323 20453
refl 20316
law 20455
subst 20319 20315 20295 20454 20456
+ 20312 1
+ 51 20448
= 20458 20459
spec 19015 20294 19016
spec 20460 51 20461
subst 20314 20316 20296 20457 20462
s 20295
= 1 20313
+ 20295 0
s 20466
+ 20312 0
s 20468
= 20469 208
add0 20295
law 20471
refl 20467
law 20473
subst 20470 20466 20295 20472 20474
addS 20295 0
law 20476
subst 20314 20467 20464 20475 20477
refl 20305
law 20479
subst 20465 20305 20464 20478 20480
= 20302 208
= 20301 1
+ 1 20281
+ 1 20484
+ 51 20485
* 319 20486
+ 5 427
+ 5 20488
+ 51 20489
* 3486 20490
= 20491 1
+ 1 20290
+ 20486 20493
+ 5 20307
+ 20490 20495
= 20496 1
+ 20485 20493
+ 51 20498
+ 20489 20495
+ 51 20500
= 20501 319
= 20500 1
+ 20484 20493
+ 1 20504
+ 20488 20495
+ 5 20506
= 20507 8
= 20506 1
+ 20281 20493
+ 1 20510
+ 427 20495
+ 5 20512
= 20513 8
+ 427 8
+ 5 20351
= 20515 20516
spec 20358 1 20359
spec 20517 20290 20518
refl 20511
law 20520
subst 20514 20510 20292 20519 20521
+ 20488 1
= 20523 20516
spec 22 20281 17063
spec 20524 20493 20525
subst 20509 20511 20293 20522 20526
refl 20505
law 20528
subst 20508 20504 20293 20527 20529
+ 20489 1
+ 5 20523
= 20531 20532
spec 22 20484 17063
spec 20533 20493 20534
subst 20503 20505 20294 20530 20535
refl 20499
law 20537
subst 20502 20498 20294 20536 20538
+ 20490 1
+ 51 20531
= 20540 20541
spec 19015 20485 19016
spec 20542 20493 20543
subst 20497 20499 20295 20539 20544
* 51 20486
* 1 20486
+ 20546 20547
* 51 20490
* 5 20490
+ 20549 20550
= 20551 1
+ 20486 20547
+ 20490 20550
= 20554 20540
= 20550 1
* 1 20485
+ 52 20557
* 5 20489
+ 3694 20559
= 20560 1
+ 1 20557
+ 5 20559
= 20563 8
= 20559 1
* 1 20484
+ 20281 20566
* 5 20488
+ 427 20568
= 20569 20351
* 5 8
+ 427 59
= 20571 20572
spec 73 1 3704
spec 20573 20281 20574
refl 20567
law 20576
subst 20570 20566 20289 20575 20577
spec 20573 20484 20574
subst 20565 20567 20290 20578 20579
refl 20562
law 20581
subst 20564 20557 20290 20580 20582
+ 1 20559
= 20560 20584
refl 20558
law 20586
subst 20585 52 1 3712 20587
subst 20561 20562 20493 20583 20588
spec 3719 20485 3720
subst 20556 20558 20493 20589 20590
refl 20553
law 20592
subst 20555 20547 20493 20591 20593
+ 1 20550
= 20551 20595
= 20549 1
* 51 20485
+ 10169 20598
* 51 20489
+ 10169 20600
= 20601 1
+ 51 20598
+ 51 20600
= 20604 319
= 20600 1
* 51 20484
+ 55 20607
* 51 20488
+ 248 20609
= 20610 1
+ 1 20607
+ 5 20609
= 20613 8
= 20609 1
* 51 20281
+ 55 20616
* 51 427
+ 248 20618
= 20619 1
+ 1 20616
+ 5 20618
= 20622 8
spec 56 20281 2372
refl 20621
law 20625
subst 20623 20616 20281 20624 20626
+ 1 20618
= 20619 20628
refl 20617
law 20630
subst 20629 55 1 3608 20631
subst 20620 20621 20484 20627 20632
spec 18471 1 18472
spec 18470 20281 20634
subst 20615 20617 20484 20633 20635
refl 20612
law 20637
subst 20614 20607 20484 20636 20638
+ 1 20609
= 20610 20640
refl 20608
law 20642
subst 20641 55 1 3608 20643
subst 20611 20612 20485 20639 20644
spec 18470 20484 20634
subst 20606 20608 20485 20645 20646
refl 20603
law 20648
subst 20605 20598 20485 20647 20649
+ 1 20600
= 20601 20651
refl 20599
law 20653
subst 20652 10169 51 10249 20654
subst 20602 20603 20486 20650 20655
spec 19143 20485 19144
subst 20597 20599 20486 20656 20657
refl 20548
law 20659
subst 20596 20546 20486 20658 20660
subst 20552 20553 20494 20594 20661
spec 3619 1 3620
spec 3618 20486 20663
subst 20492 20548 20494 20662 20664
subst 20492 20494 20295 20545 20665
* 319 20297
* 3486 20300
= 20668 3616
= 20300 1
* 319 319
* 3486 3486
= 20672 1
+ 319 20484
spec 19014 20484 19552
* 1 319
+ 19141 20676
* 51 3486
* 5 3486
+ 20678 20679
= 20680 1
+ 319 20676
+ 3486 20679
= 20683 19013
= 20679 1
+ 52 20281
+ 3694 427
+ 1 427
= 20687 20688
refl 20686
law 20690
subst 20689 52 1 3712 20691
spec 3719 1 3720
subst 20685 20686 20484 20692 20693
refl 20682
law 20695
subst 20684 20676 20484 20694 20696
+ 1 20679
= 20680 20698
= 20678 1
+ 10169 248
= 20701 1
+ 51 55
+ 51 248
= 20704 319
refl 20703
law 20706
subst 20705 55 1 3608 20707
+ 1 248
= 20701 20709
refl 19142
law 20711
subst 20710 10169 51 10249 20712
subst 20702 20703 319 20708 20713
spec 19143 1 19144
subst 20700 19142 319 20714 20715
refl 20677
law 20717
subst 20699 19141 319 20716 20718
subst 20681 20682 20674 20697 20719
spec 3618 319 20663
subst 20673 20677 20674 20720 20721
subst 20673 20674 20486 20675 20722
* 319 208
* 3486 6
= 20725 3616
refl 20724
law 20727
subst 20726 208 319 19573 20728
* 1 6
= 20300 20730
refl 20297
law 20732
subst 20731 208 319 19573 20733
subst 20670 20724 20671 20729 20734
subst 20670 20671 20486 20723 20735
refl 20667
law 20737
subst 20669 20297 20486 20736 20738
* 1 20300
= 20301 20740
refl 20298
law 20742
subst 20741 208 319 19573 20743
subst 20483 20667 20487 20739 20744
subst 20483 20487 20295 20666 20745
refl 20299
law 20747
subst 20482 20298 20295 20746 20748
subst 20304 20464 20305 20481 20749
subst 20304 20305 20296 20463 20750
subst 20303 20299 20296 20751 20748
+ 51 319
+ 51 20484
* 20753 20754
+ 51 3486
+ 51 20488
* 20756 20757
= 20758 1
+ 1 20493
+ 51 20760
+ 20754 20761
+ 5 20495
+ 51 20763
+ 20757 20764
= 20765 1
+ 20484 20761
+ 51 20767
+ 20488 20764
+ 51 20769
= 20770 319
= 20769 1
+ 20281 20761
+ 1 20773
+ 427 20764
+ 5 20775
= 20776 8
= 20775 1
+ 20281 20760
+ 51 20779
+ 427 20763
+ 51 20781
= 20782 319
= 20781 1
spec 20517 20493 20518
subst 20784 20511 20293 20522 20785
refl 20780
law 20787
subst 20783 20779 20293 20786 20788
spec 20353 20760 20360
subst 20778 20780 20321 20789 20790
refl 20774
law 20792
subst 20777 20773 20321 20791 20793
spec 20524 20761 20525
subst 20772 20774 20322 20794 20795
subst 20772 20322 20295 20323 20796
refl 20768
law 20798
subst 20771 20767 20295 20797 20799
+ 20757 1
+ 51 20523
= 20801 20802
spec 19015 20484 19016
spec 20803 20761 20804
subst 20766 20768 20296 20800 20805
* 51 20754
* 319 20754
+ 20807 20808
* 51 20757
* 3486 20757
+ 20810 20811
= 20812 1
+ 20754 20808
+ 20757 20811
= 20815 20801
= 20811 1
+ 1 20289
+ 20754 20818
+ 5 20306
+ 20757 20820
= 20821 1
+ 20484 20818
+ 51 20823
+ 20488 20820
+ 51 20825
= 20826 319
= 20825 1
+ 20281 20818
+ 1 20829
+ 427 20820
+ 5 20831
= 20832 8
spec 20517 20289 20518
refl 20830
law 20835
subst 20833 20829 20493 20834 20836
spec 20524 20818 20525
subst 20828 20830 20760 20837 20838
refl 20824
law 20840
subst 20827 20823 20760 20839 20841
spec 20803 20818 20804
subst 20822 20824 20761 20842 20843
* 1 20754
+ 20807 20845
* 5 20757
+ 20810 20847
= 20848 1
+ 20754 20845
+ 20757 20847
= 20851 20801
= 20847 1
+ 52 20566
+ 3694 20568
= 20855 1
+ 1 20566
+ 5 20568
= 20858 8
refl 20857
law 20860
subst 20859 20566 20289 20575 20861
+ 1 20568
= 20855 20863
refl 20854
law 20865
subst 20864 52 1 3712 20866
subst 20856 20857 20818 20862 20867
spec 3719 20484 3720
subst 20853 20854 20818 20868 20869
refl 20850
law 20871
subst 20852 20845 20818 20870 20872
+ 1 20847
= 20848 20874
= 20810 1
+ 10169 20607
+ 10169 20609
= 20878 1
+ 51 20607
+ 51 20609
= 20881 319
refl 20880
law 20883
subst 20882 20607 20484 20636 20884
= 20878 20640
refl 20877
law 20887
subst 20886 10169 51 10249 20888
subst 20879 20880 20754 20885 20889
spec 19143 20484 19144
subst 20876 20877 20754 20890 20891
refl 20846
law 20893
subst 20875 20807 20754 20892 20894
subst 20849 20850 20819 20873 20895
spec 3618 20754 20663
subst 20817 20846 20819 20896 20897
subst 20817 20819 20761 20844 20898
refl 20814
law 20900
subst 20816 20808 20761 20899 20901
+ 1 20811
= 20812 20903
refl 20809
law 20905
subst 20904 20807 20754 20892 20906
subst 20813 20814 20762 20902 20907
* 20756 1
+ 55 3616
= 20909 20910
spec 3619 319 3620
spec 20911 20754 20912
subst 20759 20809 20762 20908 20913
subst 20759 20762 20296 20806 20914
* 208 1
s 20916
* 20753 20917
* 20756 20286
= 20919 20909
= 20286 1
+ 20484 51
+ 20488 51
= 20923 1
+ 51 20281
+ 1 20925
spec 18503 20281 18505
+ 20281 51
+ 1 20928
+ 427 51
+ 5 20930
= 20931 8
= 20351 20688
spec 15 20281 2372
spec 20933 51 20934
refl 20929
law 20936
subst 20932 20928 20925 20935 20937
spec 20524 51 20525
subst 20924 20929 20926 20938 20939
subst 20924 20926 20754 20927 20940
s 20484
= 1 20923
+ 20484 0
s 20944
+ 20488 0
s 20946
= 20947 208
add0 20484
law 20949
refl 20945
law 20951
subst 20948 20944 20484 20950 20952
addS 20484 0
law 20954
subst 20924 20945 20942 20953 20955
refl 20922
law 20957
subst 20943 20922 20942 20956 20958
= 20286 208
= 20285 1
* 319 1
* 3486 5
= 20963 1
+ 55 20281
+ 248 427
= 20966 20688
refl 20965
law 20968
subst 20967 55 1 3608 20969
spec 3618 1 20663
subst 20964 20965 20484 20970 20971
= 20285 64
refl 20916
law 20974
subst 20973 208 319 19573 20975
subst 20961 20962 20484 20972 20976
refl 20917
law 20978
subst 20960 20916 20484 20977 20979
subst 20921 20942 20922 20959 20980
subst 20921 20922 20754 20941 20981
refl 20918
law 20983
subst 20920 20917 20754 20982 20984
* 1 20286
= 20287 20986
s 208
= 9813 1
+ 319 51
+ 3486 51
= 20991 1
+ 51 10276
+ 51 3510
= 20994 319
refl 20993
law 20996
subst 20995 10276 319 19557 20997
spec 19014 51 19552
subst 20992 20993 20753 20998 20999
s 319
= 1 20991
+ 319 0
s 21003
+ 3486 0
s 21005
= 21006 208
add0 319
law 21008
refl 21004
law 21010
subst 21007 21003 319 21009 21011
addS 319 0
law 21013
subst 20992 21004 21001 21012 21014
refl 20990
law 21016
subst 21002 20990 21001 21015 21017
= 9813 208
refl 20988
law 21020
subst 21019 208 319 19573 21021
subst 20989 21001 20990 21018 21022
subst 20989 20990 20753 21000 21023
* 20988 20917
refl 21025
law 21026
subst 20987 20988 20753 21024 21027
subst 20288 20918 20755 20985 21028
subst 20288 20755 20296 20915 21029
subst 20288 20296 20299 20752 21030
subst 20284 208 5 8298 21031
mp 20277 20278 21032
intro 21033
mp 20274 2372 21034
intro 21035
gen 21036
mp 211 8291 21037
intro 21038
dne 21039
intro 21040
gen 21041
mp 435 20268 21042
intro 21043
spec 213 1 2372
mp 207 21045 6428
intro 21046
gen 21047
mp 426 21044 21048
intro 21049
imp 413 89
all 21051
= 15757 17
imp 21053 89
all 21054
imp 21055 89
imp 21056 89
imp 703 21057
imp 21058 89
imp 21059 89
all 21060
imp 21061 89
* 208 5
spec 403 21063 2372
spec 21062 17 21064
imp 711 89
all 21066
imp 21067 89
spec 21066 1 2372
imp 15764 711
* 468 1
+ 21071 5
= 21072 599
imp 21073 89
all 21074
imp 21075 89
imp 21076 89
imp 9285 21077
imp 21078 89
imp 21079 9294
all 21080
= 406 606
imp 21082 89
all 21083
imp 21084 89
imp 21085 89
imp 272 21086
imp 21087 89
= 606 274
imp 21089 89
all 21090
imp 21091 89
imp 21092 89
imp 272 21093
imp 21094 89
imp 21088 21095
all 21096
all 21097
spec 417 127 2372
spec 21098 17 21099
spec 21081 5 21100
spec 21070 1 21101
mp 413 21102 2372
mp 281 21069 21103
intro 21104
mp 21068 2372 21105
intro 21106
gen 21107
mp 21052 21065 21108
intro 21109
dne 21110
gen 21111
gen 21112
gen 21113
mp 424 21050 21114
intro 21115
mp 412 2372 15903
intro 21117
dne 21118
mp 272 2372 21119
mp 410 2372 2372
intro 21121
intro 21122
mp 412 2372 21123
intro 21124
dne 21125
spec 551 1 2372
= 1 15916
subst 21128 406 142 2372 15924
subst 6142 406 274 15925 21129
mp 275 21127 21130
intro 21131
mp 553 2372 21132
intro 21133
gen 21134
mp 409 21126 21135
intro 21136
dne 21137
mp 278 21120 21138
intro 21139
intro 21140
gen 21141
gen 21142
gen 21143
gen 21144
mp 418 21116 21145
intro 21146
= 392 183
imp 21148 89
all 21149
imp 21150 89
imp 21151 89
imp 390 21152
imp 21153 89
imp 21154 89
all 21155
imp 21156 89
imp 402 21157
all 21158
= 8303 0
imp 21160 89
all 21161
imp 21162 89
imp 21163 89
imp 8302 21164
imp 21165 89
imp 21166 89
all 21167
imp 21168 89
ind 402
+ 58 0
= 21171 0
imp 21172 89
all 21173
imp 21174 89
imp 21175 89
imp 323 21176
imp 21177 89
spec 21167 0 2372
mp 323 2372 19521
* 208 0
+ 21181 0
= 21182 0
spec 21173 0 2372
* 6 0
+ 21185 0
= 21186 1
mul0 208
law 21188
add0 21181
law 21190
subst 21187 21181 0 21189 21191
mp 21183 21184 21192
intro 21193
mp 21175 21180 21194
intro 21195
mp 21178 21179 21196
intro 21197
mp 21169 21170 21198
+ 658 5
= 21200 386
imp 21201 89
all 21202
imp 21203 89
imp 21204 89
imp 5205 21205
imp 21206 89
imp 21207 89
all 21208
imp 21209 89
mp 396 2372 2372
intro 21211
intro 21212
mp 398 2372 21213
intro 21214
dne 21215
+ 4007 5
= 21217 648
imp 21218 89
all 21219
imp 21220 89
imp 21221 89
imp 8329 21222
imp 21223 89
imp 21224 89
all 21225
imp 21226 89
= 6 386
imp 21228 89
= 9509 648
imp 21230 89
all 21231
imp 21232 89
+ 658 183
= 21234 386
imp 21235 89
all 21236
imp 21237 89
imp 21238 89
imp 21233 21239
imp 21240 89
spec 21225 6 2372
imp 3509 89
= 9514 5
imp 21244 89
all 21245
imp 21246 89
imp 21243 21247
imp 5221 21248
spec 225 6 2372
spec 21249 386 21250
mp 15134 21251 2372
mp 21229 21252 2372
mp 21233 2372 21253
+ 391 6
= 21255 183
spec 21236 1 2372
+ 655 183
= 21258 1
s 392
s 15946
= 21261 208
refl 21260
law 21263
subst 21262 392 17 2372 21264
addS 391 5
law 21266
subst 21259 21260 183 21265 21267
mp 21256 21257 21268
intro 21269
mp 21238 21254 21270
intro 21271
mp 21241 21242 21272
intro 21273
mp 21227 2372 21274
intro 21275
+ 658 0
= 21277 386
imp 21278 89
all 21279
imp 21280 89
imp 21281 89
imp 6093 21282
imp 21283 89
spec 21225 0 2372
spec 323 127 2372
mp 6093 2372 21286
* 386 208
+ 21288 0
= 21289 183
spec 21279 208 2372
+ 16365 0
= 21292 1
+ 391 386
= 16210 1
+ 64 1
+ 64 183
= 21296 21297
= 1 648
= 1 183
refl 6
law 21301
subst 21300 6 386 2372 21302
refl 386
law 21304
subst 21299 386 6 21303 21305
+ 58 6
refl 21307
law 21308
subst 21298 6 386 21306 21309
subst 21295 21255 183 21268 21310
mulS 386 1
law 21312
add0 21288
law 21314
subst 21293 21288 21294 21313 21315
subst 21293 21294 183 21311 21316
mp 21290 21291 21317
intro 21318
mp 21281 21287 21319
intro 21320
mp 21284 21285 21321
intro 21322
mp 21227 2372 21323
intro 21324
mp 21229 21276 21325
intro 21326
dne 21327
mp 21227 2372 21328
intro 21329
gen 21330
mp 395 21216 21331
intro 21332
dne 21333
intro 21334
mp 398 2372 16101
intro 21336
dne 21337
mp 390 21335 21338
mp 21210 2372 21339
intro 21340
gen 21341
mp 401 2372 21342
intro 21343
dne 21344
intro 21345
gen 21346
mp 21159 21199 21347
gen 21348
mp 404 21147 21349
intro 21350
= 8 386
imp 21352 89
all 21353
imp 21354 89
imp 21355 371
imp 332 21356
all 21357
imp 21358 375
imp 21359 89
imp 21360 89
imp 332 21361
imp 21362 89
imp 21363 89
all 21364
imp 21365 89
imp 383 21366
all 21367
imp 1840 371
imp 332 21369
all 21370
imp 21371 215
imp 21372 89
imp 21373 89
imp 332 21374
imp 21375 89
imp 21376 89
all 21377
imp 21378 89
ind 383
= 59 183
imp 21381 89
all 21382
imp 21383 89
imp 1840 21384
imp 332 21385
all 21386
imp 117 89
imp 21387 21388
imp 21389 89
imp 21390 89
imp 323 21391
imp 21392 89
spec 21377 208 2372
= 319 0
imp 21395 89
all 21396
imp 21397 89
spec 196 0 2372
spec 2745 1 2746
spec 2744 0 21400
mp 332 21401 2372
mp 1840 21402 2372
mp 21398 21399 21403
intro 21404
dne 21405
intro 21406
intro 21407
gen 21408
mp 21387 2372 21409
mp 117 21410 15739
intro 21411
mp 21390 21180 21412
intro 21413
mp 21393 21394 21414
intro 21415
mp 21379 21380 21416
= 8 648
imp 21418 89
all 21419
imp 21420 89
imp 21421 371
imp 332 21422
all 21423
imp 722 89
imp 21424 21425
imp 21426 89
imp 21427 89
imp 332 21428
imp 21429 89
imp 21430 89
all 21431
imp 21432 89
* 5 183
= 319 21434
imp 21435 89
all 21436
imp 21437 89
* 17 386
= 59 21439
imp 21440 89
all 21441
imp 21442 89
imp 21355 21443
imp 332 21444
all 21445
= 128 21434
imp 21447 89
all 21448
imp 21449 89
imp 21450 89
imp 21446 21451
imp 21452 89
imp 21453 89
imp 21438 21454
imp 21455 89
spec 21431 20730 2372
spec 339 1 2372
spec 338 6 21458
mp 332 21459 2372
spec 323 5 2372
mp 6448 21460 21461
mp 21438 2372 21462
imp 21300 89
spec 4507 183 4509
imp 451 503
imp 332 21466
spec 21467 1 2372
mp 332 21468 2372
spec 354 17 5206
spec 224 183 16462
mp 21355 21471 2372
mp 21464 21472 2372
mp 390 21470 21473
mp 367 21469 21474
mp 371 21465 21475
mp 21443 2372 21476
intro 21477
= 64 21434
spec 21441 5 2372
= 1379 21439
subst 1779 1 183 2372 3880
* 1 386
= 391 21483
spec 66 183 2372
spec 21484 5 21485
subst 21481 183 1 21482 21486
mp 21479 21480 21487
intro 21488
mp 21443 2372 21489
intro 21490
mp 21464 21478 21491
intro 21492
dne 21493
intro 21494
intro 21495
gen 21496
mp 21446 2372 21497
= 8 21434
imp 21499 89
all 21500
imp 21501 89
spec 9129 1 9130
spec 16606 20730 21503
mp 136 21504 2372
spec 362 1 2372
spec 361 6 21506
mp 6448 21507 21461
mp 21502 21505 21508
mp 21450 21498 21509
intro 21510
mp 21453 21463 21511
intro 21512
mp 21456 21457 21513
intro 21514
intro 21515
mp 136 2372 2372
intro 21517
intro 21518
mp 376 2372 21519
intro 21520
dne 21521
mp 136 21516 21522
intro 21523
mp 374 2372 2372
intro 21525
intro 21526
mp 376 2372 21527
intro 21528
dne 21529
mp 374 21524 21530
intro 21531
mp 377 2372 2372
intro 21533
intro 21534
mp 379 2372 21535
intro 21536
dne 21537
mp 377 21532 21538
intro 21539
mp 379 2372 15100
intro 21541
dne 21542
mp 332 21540 21543
intro 21544
mp 380 21545 2372
mp 21433 2372 21546
intro 21547
gen 21548
mp 382 2372 21549
intro 21550
dne 21551
intro 21552
gen 21553
mp 21368 21417 21554
gen 21555
mp 385 21351 21556
intro 21557
+ 4522 1
= 21559 69
imp 21560 89
all 21561
imp 21562 89
= 25 4522
imp 21564 89
all 21565
imp 21566 89
= 128 17887
imp 21568 89
all 21569
imp 21570 89
+ 17887 1
= 21572 5
imp 21573 89
all 21574
imp 21575 89
imp 21576 136
imp 21571 21577
spec 16607 3694 16608
spec 21578 59 21579
= 5 3694
spec 16465 3694 16466
= 1 4522
refl 3694
law 21584
subst 21583 3694 5 13060 21585
mp 21581 21582 21586
mp 21567 21580 21587
= 21572 163
imp 21589 89
all 21590
imp 21591 89
imp 332 21592
imp 5094 21593
= 162 1984
imp 21595 89
all 21596
imp 21597 89
imp 123 21598
imp 16647 21599
all 21600
= 5681 163
imp 21602 89
all 21603
imp 21604 89
imp 123 21605
imp 6137 21606
all 21607
all 21608
spec 172 5 2372
spec 21609 5 21610
spec 21601 51 21611
spec 21594 1 21612
mp 5090 21613 5116
mp 332 21614 2372
mp 21563 21588 21615
intro 21616
gen 21617
gen 21618
mp 363 21558 21619
intro 21620
+ 3514 1
= 21622 3510
imp 21623 89
all 21624
imp 21625 89
= 3653 18
imp 21627 89
all 21628
imp 21629 89
imp 21630 1329
all 21631
spec 181 5 2372
spec 21632 1 21633
spec 179 51 21634
= 184 3510
imp 21636 89
all 21637
imp 21638 89
= 21622 183
imp 21640 89
all 21641
imp 21642 89
+ 3438 1
= 21644 386
imp 21645 89
all 21646
imp 21647 89
= 21644 5
imp 21649 89
all 21650
imp 21651 89
imp 5221 21652
imp 21648 21653
+ 3440 1
= 21655 17
imp 21656 89
all 21657
imp 21658 89
= 21655 5
imp 21660 89
all 21661
imp 21662 89
imp 123 21663
imp 21659 21664
all 21665
spec 140 3510 2372
spec 21666 6 21667
spec 21654 10276 21668
= 3510 6
imp 3516 21652
spec 125 3510 2372
spec 21671 6 21672
subst 21300 6 3486 3532 21302
subst 3516 3486 6 21674 3513
mp 21670 21673 21675
mp 21643 21669 21676
= 7 3510
imp 21678 89
all 21679
imp 21680 89
imp 201 5221
imp 6150 21682
spec 8620 208 8621
spec 21683 10276 21684
mp 188 21685 2372
= 208 10276
imp 19555 201
spec 125 208 2372
spec 21688 10276 21689
subst 19558 10276 319 19557 19571
subst 19555 319 10276 21691 19573
mp 21687 21690 21692
mp 21681 21686 21693
mp 21639 21677 21694
mp 21626 21635 21695
intro 21696
gen 21697
gen 21698
mp 356 21621 21699
intro 21700
= 1428 436
imp 21702 89
all 21703
imp 21704 89
* 127 64
= 21706 69
spec 21703 64 2372
* 142 4489
= 21709 1
* 341 5
* 1984 17
= 21712 1379
refl 21711
law 21714
subst 21713 341 17 2372 21715
= 1 21712
spec 5009 5 5015
subst 21717 21711 21706 21718 21715
subst 21710 21711 69 21716 21719
mp 21707 21708 21720
intro 21721
mp 21705 2372 21722
intro 21723
gen 21724
mp 344 2372 21725
intro 21726
dne 21727
intro 21728
gen 21729
gen 21730
gen 21731
mp 353 21701 21732
intro 21733
+ 10169 1
= 21735 69
imp 21736 89
all 21737
imp 21738 89
= 319 10169
imp 21740 89
all 21741
imp 21742 89
= 21735 5
imp 21744 89
all 21745
imp 21746 89
imp 21747 332
imp 21743 21748
spec 2745 10169 2746
spec 21749 59 21750
= 51 10169
imp 9009 332
spec 125 51 2372
spec 21753 10169 21754
= 1 10169
refl 10169
law 21757
subst 21756 10169 51 10249 21758
mp 21752 21755 21759
mp 21743 21751 21760
= 21735 163
imp 21762 89
all 21763
imp 21764 89
imp 332 21765
imp 580 21766
= 16658 1984
imp 21768 89
all 21769
imp 21770 89
imp 123 21771
imp 447 21772
all 21773
spec 16673 5 16674
spec 21774 51 21775
spec 21767 1 21776
mp 328 21777 2372
mp 332 21778 2372
mp 21739 21761 21779
intro 21780
intro 21781
gen 21782
gen 21783
mp 340 21734 21784
intro 21785
gen 6454
mp 324 21786 21787
intro 21788
s 4717
+ 21790 1
= 21791 288
imp 21792 89
all 21793
imp 21794 89
+ 293 4717
= 51 21796
imp 21797 89
all 21798
imp 21799 89
imp 21800 89
imp 21795 21801
imp 21802 89
imp 10147 21803
imp 266 21804
all 21805
all 21806
imp 21807 10159
imp 21808 89
imp 21809 89
imp 10140 21810
imp 21811 89
imp 21812 89
all 21813
imp 21814 89
spec 315 51 2372
s 3571
+ 21817 1
= 21818 10200
imp 21819 89
all 21820
imp 21821 89
+ 10205 3571
= 51 21823
imp 21824 89
all 21825
imp 21826 89
imp 21827 89
imp 21822 21828
imp 21829 89
imp 10198 21830
imp 266 21831
all 21832
all 21833
imp 21834 10218
imp 21835 89
imp 21836 89
imp 10183 21837
imp 21838 89
spec 21813 51 2372
mp 21834 2372 10322
mp 10183 21841 10294
intro 21842
mp 21836 10295 21843
intro 21844
mp 21839 21840 21845
intro 21846
mp 21815 21816 21847
intro 21848
gen 21849
mp 318 21789 21850
intro 21851
imp 132 89
= 236 235
= 235 12491
imp 21855 5277
imp 2708 21856
= 12491 236
imp 21858 1610
imp 1329 21859
all 21860
spec 241 5 2372
spec 21861 17 21862
spec 21857 1 21863
imp 21425 451
spec 221 17 2372
spec 21865 5 21866
mp 21853 21867 2372
mp 462 21864 21868
* 127 6
= 1 21870
refl 235
law 21872
subst 21871 235 236 2372 21873
mp 21854 21869 21874
subst 1634 5 17 21875 3541
mp 37 2372 21876
intro 21877
= 12491 235
imp 21879 4019
imp 147 21880
* 142 208
= 21882 236
imp 21883 5899
imp 7834 21884
all 21885
spec 241 17 2372
spec 21886 5 21887
spec 21881 1 21888
mp 132 21889 2372
mp 237 21890 2372
mp 37 2372 21891
intro 21892
mp 21853 21878 21893
intro 21894
dne 21895
intro 21896
gen 21897
gen 21898
gen 21899
mp 245 21852 21900
intro 21901
= 20730 0
= 142 143
= 1 17274
refl 5626
law 21906
subst 21905 5626 127 5628 21907
subst 21904 0 1 6426 21908
subst 4020 128 17 2372 21909
intro 21910
= 21296 0
= 17724 0
imp 21913 206
spec 233 64 2372
spec 21914 1 21915
+ 4489 5
= 21917 1
= 1 21434
mulS 1 5
law 21920
refl 20730
law 21922
subst 21919 20730 21296 21921 21923
subst 21918 20730 0 2372 21924
mp 21912 21916 21925
mp 206 21911 21926
intro 21927
+ 21870 20730
+ 21870 0
= 21929 21930
+ 1 21434
= 21932 10258
= 21434 0
imp 21933 21934
+ 1 21439
= 21936 13
= 21439 5
imp 21937 21938
all 21939
spec 46 20730 2372
spec 21940 0 21941
spec 21935 21870 21942
* 142 183
+ 21944 21434
= 21945 1
* 128 6
* 3594 183
= 21948 1
* 17 6
* 127 183
= 21951 1
+ 21944 0
= 1 21953
add0 21870
law 21955
refl 21930
law 21957
subst 21954 21930 21870 21956 21958
= 1 21944
refl 21870
law 21961
subst 21960 21870 21950 2372 21962
subst 21952 21870 21930 21959 21963
* 1 183
= 21948 21965
refl 21947
law 21967
subst 21966 128 17 2372 21968
subst 21949 21950 21930 21964 21969
+ 3571 127
+ 64 21971
+ 1 21972
= 1 21948
* 7343 3486
+ 5 142
* 21976 3488
= 21977 1
+ 1 64
+ 21979 21971
+ 19792 1
+ 5 17724
= 21981 21982
spec 22 64 17063
spec 21983 21971 21984
* 1 3486
* 127 3486
+ 21986 21987
* 5 3488
* 142 3488
+ 21989 21990
= 21991 1
+ 21979 21987
+ 19792 21990
= 21994 21981
= 21990 1
+ 127 3571
spec 3444 3571 3445
+ 17887 163
+ 4554 161
= 22000 1
+ 127 163
+ 142 161
= 22003 143
refl 22002
law 22005
subst 22004 163 3571 12523 22006
= 22000 20077
spec 53 127 2372
refl 21999
law 22010
subst 22008 17887 127 22009 22011
subst 22001 22002 21997 22007 22012
* 142 319
+ 4554 1428
= 22014 22015
spec 19862 51 19863
spec 22016 5 22017
subst 21996 21999 21997 22013 22018
subst 21996 21997 21971 21998 22019
refl 21993
law 22021
subst 21995 21987 21971 22020 22022
+ 1 21990
= 21991 22024
= 21989 1
+ 52 64
+ 3694 4489
+ 1 4489
= 22028 22029
refl 22027
law 22031
subst 22030 52 1 3712 22032
spec 3719 5 3720
subst 22026 22027 21979 22033 22034
refl 21988
law 22036
subst 22025 21986 21979 22035 22037
subst 21992 21993 21980 22023 22038
* 21976 1
+ 59 1428
= 22040 22041
spec 79 127 17184
spec 22042 3486 22043
subst 21978 21988 21980 22039 22044
subst 21978 21980 21973 21985 22045
* 7343 6
* 21976 183
= 22048 22040
refl 22047
law 22050
subst 22049 6 3486 3532 22051
spec 3444 1 3445
subst 21966 128 7343 22053 21968
subst 21949 22047 21975 22052 22054
subst 21949 21975 21973 22046 22055
subst 21974 21947 21973 22056 21968
+ 21971 21979
+ 2201 142
+ 22059 19792
= 22060 1
+ 64 127
+ 1 22062
+ 3571 22063
+ 4489 142
+ 5 22065
+ 2201 22066
= 22067 1
+ 3571 22062
+ 1 22069
+ 2201 22065
+ 5 22071
= 22072 8
+ 2201 17724
+ 4489 19000
= 22074 22075
spec 19969 64 19970
spec 22076 127 22077
refl 22070
law 22079
subst 22073 22069 21972 22078 22080
spec 19969 1 19970
spec 19002 22062 22082
subst 22068 22070 21973 22081 22083
+ 127 21979
+ 3571 22085
+ 142 19792
+ 2201 22087
= 22088 19000
= 22087 1
+ 127 64
+ 1 22091
+ 142 4489
+ 5 22093
= 22094 8
spec 3444 64 3445
refl 22092
law 22097
subst 22095 22091 22062 22096 22098
spec 3635 64 17498
subst 22090 22092 22063 22099 22100
refl 22086
law 22102
subst 22089 22085 22063 22101 22103
+ 22059 1
+ 2201 143
= 22105 22106
+ 884 5
+ 22108 1
= 22109 19965
all 22110
spec 23 3571 2372
spec 22111 127 22112
spec 22107 21979 22113
subst 22061 22086 22064 22104 22114
subst 22061 22064 21973 22084 22115
+ 21971 20730
+ 22059 21434
= 22118 22105
= 21434 1
= 21434 59
subst 22121 6 3486 3532 21923
subst 22120 21986 21979 22035 22122
refl 22117
law 22124
subst 22119 20730 21979 22123 22125
= 21945 21932
= 21944 1
= 21944 1428
subst 22129 6 3486 3532 21962
subst 22128 21987 21971 22020 22130
refl 21929
law 22132
subst 22127 21870 21971 22131 22133
subst 21946 22117 22058 22126 22134
subst 21946 22058 21973 22116 22135
subst 21946 21973 21947 22057 22136
subst 21946 21947 21930 21970 22137
mp 21931 21943 22138
mp 21903 21928 22139
mp 4019 2372 22140
intro 22141
gen 22142
mp 131 2372 22143
intro 22144
dne 22145
intro 22146
intro 22147
gen 22148
gen 22149
gen 22150
mp 242 21902 22151
intro 22152
+ 5 208
= 22154 0
= 208 0
imp 22155 22156
imp 232 22157
all 22158
= 10258 0
imp 22160 1468
ind 232
mp 22161 22162 6420
= 9 0
nz 8
law 22165
s 18
= 22167 1
+ 17 6
= 1 22169
addS 5 1
law 22171
refl 22154
law 22173
subst 22170 22154 9 22172 22174
subst 22168 22154 0 2372 22175
mp 22164 22166 22176
intro 22177
dne 22178
intro 22179
intro 22180
gen 22181
mp 22159 22163 22182
gen 22183
mp 234 22153 22184
intro 22185
spec 8620 1 8621
spec 5223 5 22187
spec 9794 1 9795
mp 123 22189 2372
mp 202 22190 2372
mp 201 22188 22191
mp 219 22192 2372
mp 10299 10300 22193
intro 22194
dne 22195
intro 22196
intro 22197
gen 22198
gen 22199
mp 230 22186 22200
intro 22201
mp 207 21045 2372
= 649 127
imp 22204 89
all 22205
imp 22206 89
spec 22205 1 2372
+ 648 5
= 22209 1
= 1 148
refl 150
law 22212
subst 22211 150 17 2372 22213
subst 1867 17 150 22214 4030
= 22209 143
+ 51 7343
+ 127 208
+ 142 6
= 1 22219
= 22219 1
+ 142 3486
= 22222 1
+ 51 3594
= 22224 319
refl 3631
law 22226
subst 22225 128 7343 22053 22227
spec 3499 1 3505
subst 22223 3631 22217 22228 22229
= 22219 143
refl 22218
law 22232
subst 22231 208 319 19573 22233
subst 22221 3630 22217 22230 22234
subst 22220 22218 22217 22235 22233
+ 3426 1
+ 3628 5
= 22238 1
+ 3628 1
= 22240 3498
spec 19015 127 19016
spec 22241 1 22242
subst 22239 3631 22217 22228 22243
= 22209 13
refl 752
law 22246
subst 22245 386 3426 18050 22247
subst 22210 22237 22217 22244 22248
subst 22210 22217 22218 22236 22249
subst 22216 208 5 8298 22250
subst 22210 150 17 22215 22251
mp 5214 22208 22252
intro 22253
mp 22207 2372 22254
intro 22255
gen 22256
mp 211 22203 22257
intro 22258
dne 22259
mp 5217 2372 22260
intro 22261
= 127 128
subst 22263 0 1 6426 13082
subst 2609 25 5 2372 22264
mp 37 2372 22265
intro 22266
dne 22267
mp 5217 2372 22268
intro 22269
mp 207 22262 22270
intro 22271
dne 22272
mp 5217 2372 22273
intro 22274
gen 22275
mp 122 2372 22276
intro 22277
dne 22278
intro 22279
intro 22280
gen 22281
gen 22282
mp 226 22202 22283
intro 22284
imp 201 89
= 8 183
imp 22287 89
all 22288
imp 22289 89
imp 22286 22290
all 22291
imp 221 22292
all 22293
imp 112 89
imp 22295 1840
all 22296
ind 221
mp 112 2372 6358
intro 22299
dne 22300
intro 22301
gen 22302
mp 22297 22298 22303
spec 190 1 2372
spec 189 17 22305
spec 21865 1 2372
imp 722 6117
spec 190 17 2372
spec 22308 1 22309
mp 136 22310 2372
subst 2493 208 5 8298 22311
mp 5217 2372 22312
intro 22313
mp 375 22307 22314
mp 367 22306 22315
subst 21421 208 5 8298 22316
mp 5125 2372 22317
intro 22318
gen 22319
mp 211 22203 22320
intro 22321
dne 22322
mp 22290 2372 22323
intro 22324
spec 112 6 2372
subst 21355 0 1 6426 22326
mp 22290 2372 22327
intro 22328
mp 207 22325 22329
intro 22330
dne 22331
intro 22332
gen 22333
intro 22334
gen 22335
mp 22294 22304 22336
mp 222 22285 22337
intro 22338
imp 22156 89
= 6 208
imp 22341 89
all 22342
imp 22343 89
imp 22340 22344
imp 213 22345
all 22346
= 0 208
imp 22348 89
all 22349
imp 22350 89
imp 1481 22351
ind 213
dne 11475
intro 22354
mp 22352 22353 22355
= 208 208
spec 22342 1 2372
refl 208
law 22359
mp 22357 22358 22360
intro 22361
intro 22362
intro 22363
gen 22364
mp 22347 22356 22365
mp 214 22339 22366
intro 22367
mp 201 22188 2372
spec 125 1 2372
spec 124 5 22370
subst 1634 5 1 2372 3541
mp 1779 22371 22372
mp 219 22369 22373
mp 10299 10300 22374
intro 22375
intro 22376
gen 22377
gen 22378
mp 205 22368 22379
intro 22380
nz 1
law 22382
= 22154 3517
+ 1 6
= 22385 10258
= 6 0
imp 22386 22387
+ 1 183
= 22389 13
= 183 5
imp 22390 22391
all 22392
spec 46 208 2372
spec 22393 0 22394
spec 22388 5 22395
= 22169 1
= 1 3240
refl 3517
law 22399
subst 22398 3517 5 3522 22400
subst 19532 5 3517 22401 2372
+ 17 3486
= 22403 1
spec 3430 1 3436
subst 22404 18502 19529 19539 22405
= 22169 25
subst 22407 208 319 19573 22174
subst 22397 18501 19529 22406 22408
subst 22397 19529 7 19550 22409
subst 22397 7 3517 22402 22410
mp 22384 22396 22411
mp 22156 22383 22412
mp 89 2372 22413
intro 22414
gen 22415
mp 194 2372 22416
intro 22417
dne 22418
intro 22419
gen 22420
mp 197 22381 22421
intro 22422
spec 6148 1 2372
+ 386 5
= 22425 208
= 1 150
refl 25
law 22428
subst 22427 25 5 2372 22429
subst 1634 5 25 22430 3541
= 22425 1
+ 51 42
s 25
= 1 3415
= 3415 1
+ 42 51
= 3422 1
+ 1 3488
spec 18503 17 18505
+ 1 3514
= 3439 8
refl 22441
law 22443
subst 22442 3514 3488 13295 22444
+ 3418 1
= 22446 3432
spec 22 17 17063
spec 22447 51 22448
subst 22438 22441 22439 22445 22449
subst 22438 22439 22433 22440 22450
s 42
= 1 3422
+ 42 0
s 22454
= 3463 208
add0 42
law 22457
refl 22455
law 22459
subst 22456 22454 42 22458 22460
addS 42 0
law 22462
subst 22438 22455 22452 22461 22463
refl 22437
law 22465
subst 22453 22437 22452 22464 22466
= 3415 208
refl 22434
law 22469
subst 22468 25 42 7346 22470
subst 22436 22452 22437 22467 22471
subst 22436 22437 22433 22451 22472
subst 22435 22434 22433 22473 22470
+ 3426 5
= 22475 1
= 3491 319
refl 3429
law 22478
subst 22477 25 42 7346 22479
= 22237 3631
spec 19015 17 19016
spec 22481 1 22482
subst 22476 3429 22433 22480 22483
= 22425 13
refl 184
law 22486
subst 22485 183 3488 13309 22487
subst 22432 19540 22433 22484 22488
subst 22432 22433 22434 22474 22489
subst 22426 25 5 22431 22490
mp 185 22424 22491
intro 22492
mp 6150 2372 22493
intro 22494
gen 22495
mp 122 2372 22496
intro 22497
dne 22498
intro 22499
gen 22500
gen 22501
mp 191 22423 22502
intro 22503
spec 145 1 2372
+ 128 5
= 22506 18
= 3653 128
= 3594 127
imp 22508 22509
= 14669 8
= 14668 5
imp 22511 22512
all 22513
spec 40 128 2372
spec 22514 17 22515
spec 22510 5 22516
+ 3594 17
= 22518 1
+ 1 3418
+ 148 5
= 1 22521
= 22521 1
+ 3423 5
= 22524 1
+ 5 7343
spec 32 127 17355
+ 17 3594
= 22528 25
refl 3432
law 22530
subst 22529 128 7343 22053 22531
spec 3452 1 3456
subst 22525 3432 22526 22532 22533
subst 22525 22526 22520 22527 22534
= 22521 13
refl 174
law 22537
subst 22536 150 3418 3479 22538
subst 22523 22446 22520 22535 22539
subst 22522 174 22520 22540 22538
+ 7343 5
+ 21976 17
= 22543 1
+ 1 150
+ 5 148
= 22546 8
refl 22545
law 22548
subst 22547 150 3418 3479 22549
+ 21976 1
= 22551 3634
spec 22 127 17063
spec 22552 5 22553
subst 22544 22545 22520 22550 22554
= 22518 42
refl 22506
law 22557
subst 22556 128 7343 22053 22558
subst 22519 22542 22520 22555 22559
subst 22519 22520 174 22541 22560
subst 22519 174 18 2372 22561
mp 22507 22517 22562
mp 129 22505 22563
intro 22564
mp 147 2372 22565
intro 22566
gen 22567
mp 177 2372 22568
intro 22569
dne 22570
intro 22571
gen 22572
gen 22573
gen 22574
mp 182 22504 22575
intro 22576
+ 1138 1
= 22578 161
imp 22579 89
all 22580
imp 22581 89
+ 13151 1
= 22583 1138
imp 22584 89
all 22585
imp 22586 89
+ 3571 1428
+ 1138 22588
= 22589 161
spec 22585 22588 2372
+ 2201 64
+ 13151 22592
= 22593 1058
= 1 16915
refl 562
law 22596
subst 22595 562 142 2372 22597
subst 2407 142 562 22598 6268
* 16915 5
+ 2201 22600
+ 13151 22601
* 16915 1
= 22602 22603
= 1 3594
refl 128
law 22606
subst 22605 128 17 2372 22607
subst 1867 17 128 22608 4030
= 22602 1
+ 3571 884
+ 3575 22611
+ 64 22612
* 562 128
* 16915 3594
= 1 22615
= 22615 1
+ 5 282
* 22618 7343
+ 17 599
* 22620 21976
= 22621 1
+ 64 3571
+ 3575 884
+ 22623 22624
+ 4489 2201
+ 937 4685
+ 22626 22627
= 22628 1
+ 3571 22624
+ 64 22630
+ 2201 22627
+ 4489 22632
= 22633 17724
+ 2201 16995
+ 937 19000
= 22635 22636
spec 19969 3575 19970
spec 22637 884 22638
refl 22631
law 22640
subst 22634 22630 22612 22639 22641
+ 22626 1
= 22643 22075
spec 17834 3571 17835
spec 22644 22624 22645
subst 22629 22631 22613 22642 22646
* 5 7343
* 282 7343
+ 22648 22649
* 17 21976
* 599 21976
+ 22651 22652
= 22653 1
+ 22623 22649
+ 22626 22652
= 22656 22643
= 22652 1
+ 1283 1138
+ 4833 13151
= 22660 1
+ 3575 1138
+ 937 13151
= 22663 16995
spec 17559 127 17560
refl 22662
law 22666
subst 22664 1138 884 22665 22667
+ 1 13151
= 22660 22669
refl 22659
law 22671
subst 22670 1283 3575 17561 22672
subst 22661 22662 22624 22668 22673
* 599 8
+ 4833 1554
= 22675 22676
spec 8105 1 8106
spec 22677 127 22678
subst 22658 22659 22624 22674 22679
refl 22655
law 22681
subst 22657 22649 22624 22680 22682
+ 1 22652
= 22653 22684
= 22651 1
+ 59 3571
+ 69 2201
= 22688 19814
refl 22687
law 22690
subst 22689 59 64 19060 22691
spec 17128 1 17129
spec 72 127 22693
subst 22686 22687 22623 22692 22694
refl 22650
law 22696
subst 22685 22648 22623 22695 22697
subst 22654 22655 22625 22683 22698
* 22620 1
+ 70 1554
= 22700 22701
* 150 1
+ 341 59
= 22703 22704
all 22705
spec 80 5 2372
spec 22706 282 22707
spec 22702 7343 22708
subst 22622 22650 22625 22699 22709
subst 22622 22625 22613 22647 22710
* 22618 128
* 22620 3594
= 22713 22700
refl 22712
law 22715
subst 22714 128 7343 22053 22716
* 1 3594
= 22615 22718
spec 7415 5 7416
refl 22614
law 22721
subst 22719 562 22618 22720 22722
subst 22617 22712 22619 22717 22723
subst 22617 22619 22613 22711 22724
subst 22616 22614 22613 22725 22722
+ 3575 3571
+ 64 22727
+ 884 22728
+ 937 2201
+ 4489 22730
+ 4685 22731
= 22732 1
+ 884 22727
+ 64 22734
+ 4685 22730
+ 4489 22736
= 22737 17724
= 22736 1
+ 884 3571
+ 3575 22740
+ 4685 2201
+ 937 22742
= 22743 16995
+ 4685 1
+ 1 4685
= 22745 22746
spec 15 884 2372
spec 22747 3571 22748
refl 22741
law 22750
subst 22744 22740 22611 22749 22751
+ 4685 16995
+ 937 22745
= 22753 22754
+ 4782 8
+ 4782 1
+ 5 22757
= 22756 22758
all 22759
spec 34 884 2372
spec 22760 3575 22761
spec 22755 3571 22762
subst 22739 22741 22612 22752 22763
refl 22735
law 22765
subst 22738 22734 22612 22764 22766
+ 4685 17724
+ 4489 22745
= 22768 22769
spec 22760 64 22761
spec 22770 22727 22771
subst 22733 22735 22613 22767 22772
* 562 1
+ 3571 22774
+ 884 22775
+ 4685 22601
= 22777 22745
= 22601 1
+ 64 3575
+ 3571 22780
+ 4489 937
+ 2201 22782
= 22783 1
+ 3571 3575
+ 64 22785
+ 2201 937
+ 4489 22787
= 22788 17724
spec 19815 3575 19816
refl 22786
law 22791
subst 22789 22785 22727 22790 22792
spec 22076 3575 22077
subst 22784 22786 22728 22793 22794
= 22601 19000
= 22600 1
* 22618 1
* 22620 5
= 22799 1
+ 59 1283
+ 69 4833
= 22802 1
+ 64 1283
+ 4489 4833
= 22805 17724
refl 22804
law 22807
subst 22806 1283 3575 17561 22808
= 22802 8074
refl 22801
law 22811
subst 22810 59 64 19060 22812
subst 22803 22804 22780 22809 22813
spec 22702 1 22708
subst 22800 22801 22780 22814 22815
= 22600 64
refl 22774
law 22818
subst 22817 562 22618 22720 22819
subst 22797 22798 22780 22816 22820
refl 22775
law 22822
subst 22796 22774 22780 22821 22823
subst 22779 22781 22728 22795 22824
refl 22776
law 22826
subst 22778 22775 22728 22825 22827
+ 1 22601
= 22602 22829
+ 1138 22775
refl 22831
law 22832
subst 22830 1138 884 22665 22833
subst 22610 22776 22729 22828 22834
subst 22610 22729 22613 22773 22835
subst 22610 22613 22614 22726 22836
subst 22604 128 17 22609 22837
subst 22594 562 142 22599 22838
mp 22590 22591 22839
intro 22840
mp 22587 2372 22841
intro 22842
gen 22843
mp 131 2372 22844
intro 22845
dne 22846
mp 22582 2372 22847
intro 22848
gen 22849
mp 146 2372 22850
intro 22851
dne 22852
intro 22853
intro 22854
gen 22855
gen 22856
gen 22857
gen 22858
mp 173 22577 22859
intro 22860
+ 3401 1
= 22862 148
imp 22863 89
all 22864
imp 22865 89
+ 1141 1
= 22867 3401
imp 22868 89
all 22869
imp 22870 89
+ 3401 8
= 22872 148
spec 22869 8 2372
+ 1141 18
= 22875 7343
+ 16915 1
= 22875 22877
= 22875 1
+ 5 3554
+ 1 22880
+ 562 128
+ 16915 3594
= 1 22883
= 22883 1
+ 22618 7343
+ 22620 21976
= 22887 1
+ 1 3554
+ 5 22889
spec 32 3554 17355
+ 282 7343
+ 5 22892
+ 599 21976
+ 17 22894
= 22895 25
= 22894 1
+ 1 3401
+ 5 1141
= 22899 8
spec 7415 127 7416
refl 22898
law 22902
subst 22900 3401 3554 22901 22903
+ 606 8
+ 5 7544
= 22905 22906
all 22907
spec 34 282 2372
spec 22908 1 22909
spec 7300 127 22910
subst 22897 22898 22889 22904 22911
refl 22893
law 22913
subst 22896 22892 22889 22912 22914
+ 22620 1
+ 17 1503
= 22916 22917
spec 3454 282 3455
spec 22918 7343 22919
subst 22888 22893 22890 22915 22920
subst 22888 22890 22881 22891 22921
+ 22618 128
+ 22620 3594
= 22924 22916
refl 22923
law 22926
subst 22925 128 7343 22053 22927
+ 1 3594
= 22883 22929
refl 22882
law 22931
subst 22930 562 22618 22720 22932
subst 22885 22923 22886 22928 22933
subst 22885 22886 22881 22922 22934
subst 22884 22882 22881 22935 22932
+ 3554 13
+ 142 599
+ 22938 7755
= 22939 1
+ 1 22618
+ 127 22941
+ 5 22620
+ 142 22943
= 22944 1
+ 127 22618
+ 1 22946
+ 142 22620
+ 5 22948
= 22949 8
+ 142 25
= 22951 3451
spec 3503 5 3504
spec 22952 282 22953
refl 22947
law 22955
subst 22950 22946 22880 22954 22956
spec 3635 22618 17498
subst 22945 22947 22881 22957 22958
+ 282 13
+ 127 22960
+ 599 7755
+ 142 22962
= 22963 143
= 22962 1
+ 1 562
+ 5 16915
= 22967 8
refl 22966
law 22969
subst 22968 562 22618 22720 22970
spec 7300 5 22910
subst 22965 22966 22941 22971 22972
refl 22961
law 22974
subst 22964 22960 22941 22973 22975
+ 22938 1
+ 142 1503
= 22977 22978
= 7826 3500
all 22980
spec 23 127 2372
spec 22981 282 22982
spec 22979 13 22983
subst 22940 22961 22942 22976 22984
subst 22940 22942 22881 22959 22985
+ 3554 8
+ 22938 18
= 22988 22977
refl 22987
law 22990
subst 22989 8 13 7777 22991
+ 1 18
= 22875 22993
refl 22872
law 22995
subst 22994 3401 3554 22901 22996
subst 22879 22987 22937 22992 22997
subst 22879 22937 22881 22986 22998
subst 22879 22881 22882 22936 22999
subst 22878 128 17 22609 23000
subst 22876 562 142 22599 23001
mp 22873 22874 23002
intro 23003
mp 22871 2372 23004
intro 23005
gen 23006
mp 131 2372 23007
intro 23008
dne 23009
mp 22866 2372 23010
intro 23011
gen 23012
mp 146 2372 23013
intro 23014
dne 23015
intro 23016
intro 23017
gen 23018
gen 23019
gen 23020
gen 23021
mp 160 22861 23022
intro 23023
= 3633 17
spec 6135 8 2372
+ 282 18
= 23027 1
= 23027 13
= 1 14668
subst 23030 3594 127 2372 14786
refl 127
law 23032
subst 2364 127 3594 23031 23033
+ 1 21976
+ 14668 5
= 1 23036
= 23036 1
+ 14948 5
= 23039 1
+ 5 3443
spec 32 142 17355
+ 17 562
= 23043 25
spec 3644 1 3645
refl 3634
law 23046
subst 23044 143 3443 23045 23047
+ 14948 1
+ 17 1344
= 23049 23050
spec 3454 142 3455
spec 23051 1 23052
subst 23040 3634 23041 23048 23053
subst 23040 23041 23035 23042 23054
= 23036 13
spec 3644 5 3645
refl 3653
law 23058
subst 23056 3594 21976 23057 23059
subst 23038 22551 23035 23055 23060
subst 23037 3653 23035 23061 23059
+ 142 13
+ 282 7755
= 23064 1
+ 5 14668
= 23066 8
refl 22929
law 23068
subst 23067 3594 21976 23057 23069
spec 7301 1 7302
spec 3502 5 23071
subst 23065 22929 23035 23070 23072
= 23027 1344
refl 3633
law 23075
subst 23074 8 13 7777 23076
subst 23028 23063 23035 23073 23077
subst 23028 23035 3653 23062 23078
subst 23029 3594 127 23034 23079
subst 23028 128 17 22609 23080
mp 23025 23026 23081
intro 23082
mp 6137 2372 23083
intro 23084
gen 23085
mp 131 2372 23086
intro 23087
dne 23088
mp 1329 2372 23089
intro 23090
gen 23091
mp 131 2372 23092
intro 23093
dne 23094
intro 23095
intro 23096
gen 23097
gen 23098
gen 23099
mp 141 23024 23100
intro 23101
= 3517 1
spec 121 0 2372
= 3240 1
subst 23105 5 1 2372 3522
mp 23103 23104 23106
intro 23107
intro 23108
gen 23109
gen 23110
mp 126 23102 23111
intro 23112
= 10276 208
spec 115 51 2372
= 1 6
subst 23116 208 319 19573 22360
subst 19559 319 208 23117 19557
mp 23114 23115 23118
intro 23119
gen 23120
mp 118 23113 23121
intro 23122
spec 110 1 2372
mp 3 23124 5826
intro 23125
gen 23126
mp 113 23123 23127
intro 23128
= 10258 1
spec 105 0 2372
mp 23130 23131 19563
intro 23132
gen 23133
mp 108 23129 23134
intro 23135
* 1 0
= 23137 0
spec 100 0 2372
mul0 1
law 23140
mp 23138 23139 23141
intro 23142
gen 23143
mp 103 23136 23144
intro 23145
spec 95 1 2372
mp 56 23147 3608
intro 23148
gen 23149
mp 98 23146 23150
intro 23151
spec 90 51 2372
mp 53 23153 3712
intro 23154
gen 23155
mp 93 23152 23156
intro 23157
* 69 208
* 17 236
= 23159 23160
imp 84 23161
all 23162
* 59 0
* 5 23137
= 23164 23165
ind 84
* 69 0
= 23168 1
= 5615 70
= 1 6406
refl 23137
law 23172
subst 23171 23137 0 23141 23173
refl 6406
law 23175
subst 23170 0 23137 23174 23176
= 1 5615
mul0 5
law 23179
subst 23178 6406 0 23180 23176
subst 5240 6406 23165 23177 23181
mul0 59
law 23183
subst 23169 0 23165 23182 23184
mp 23166 23167 23185
* 436 6
= 23187 1
+ 82 69
* 436 5
+ 23190 436
= 23191 1
+ 83 69
+ 20210 436
= 23194 1
+ 59 5
* 17 23196
+ 69 17
* 127 23198
= 23199 341
= 1 21950
mulS 5 1
law 23202
refl 236
law 23204
subst 23201 236 23196 23203 23205
refl 23197
law 23207
subst 23200 23196 236 23206 23208
= 1 23199
* 127 1853
+ 20210 341
= 23211 23212
spec 17899 59 17900
spec 23213 5 23214
subst 23210 23197 23193 23215 23208
subst 23195 23197 23160 23209 23216
= 23191 19345
refl 23189
law 23219
subst 23218 82 83 2372 23220
subst 23192 23193 23160 23217 23221
mulS 69 1
law 23223
subst 23188 23189 23160 23222 23224
intro 23225
gen 23226
mp 23163 23186 23227
gen 23228
gen 23229
mp 87 23158 23230
intro 23231
* 7787 5
= 23233 1
* 1 18
* 5 7787
= 23236 1
+ 1379 64
+ 3571 4489
= 23239 1
+ 70 64
+ 163 4489
= 23242 5575
spec 66 1 2372
spec 65 5 23244
refl 23241
law 23246
subst 23243 64 59 23245 23247
= 23239 22029
spec 65 17 23244
refl 23238
law 23251
subst 23249 1379 70 23250 23252
subst 23240 23241 77 23248 23253
spec 3703 5 3705
subst 23237 23238 77 23254 23255
* 7787 1
* 1 7787
= 23257 23258
spec 66 18 2372
spec 23259 1 23260
subst 23234 23235 77 23256 23261
gen 23262
gen 23263
gen 23264
mp 81 23232 23265
intro 23266
* 17 22154
+ 69 235
= 23268 23269
imp 72 23270
all 23271
* 5 10258
+ 59 6406
= 23273 23274
ind 72
* 17 3517
= 23277 1
= 69 1
+ 59 0
+ 69 0
= 23281 1853
refl 23280
law 23283
subst 23282 0 6406 23181 23284
= 1 23281
add0 59
law 23287
subst 23286 23280 59 23288 23284
subst 23279 23280 23274 23285 23289
= 23277 70
refl 23273
law 23292
subst 23291 10258 1 19563 23293
subst 23278 59 23274 23290 23294
mp 23275 23276 23295
* 127 22169
= 23297 1
* 17 9
* 127 22167
= 23300 1
+ 68 17
* 127 18
+ 23303 127
= 23304 1
+ 71 17
+ 436 163
+ 23307 127
= 23308 1
+ 70 17
+ 69 23310
+ 163 127
+ 436 23312
= 23313 2047
mulS 17 1
law 23315
subst 21871 235 23310 23316 21873
refl 23311
law 23318
subst 23314 23310 235 23317 23319
+ 23307 1
+ 436 5575
= 23321 23322
+ 5880 1
+ 2078 8
= 23324 23325
all 23326
spec 23 69 2372
spec 23327 70 23328
spec 23323 17 23329
subst 23309 23311 23269 23320 23330
= 23304 7343
refl 23302
law 23333
subst 23332 68 71 2372 23334
subst 23305 23306 23269 23331 23335
mulS 17 8
law 23337
subst 23301 23302 23269 23336 23338
= 23297 341
refl 23268
law 23341
subst 23340 22154 9 22172 23342
subst 23298 23299 23269 23339 23343
intro 23344
gen 23345
mp 23272 23296 23346
gen 23347
gen 23348
mp 75 23267 23349
intro 23350
= 236 21063
imp 65 23352
all 23353
= 23137 48
ind 65
= 6406 1
subst 9094 48 0 9093 9096
subst 23357 0 48 23358 23141
mp 23355 23356 23359
= 21950 1
= 23198 1
+ 64 5
= 1 9810
spec 62 1 2372
spec 61 5 23365
refl 21063
law 23367
subst 23364 21063 23363 23366 23368
= 23198 42
refl 23196
law 23371
subst 23370 59 64 2372 23372
subst 23362 23363 21063 23369 23373
subst 23361 23196 21063 23374 23203
intro 23375
gen 23376
mp 23354 23360 23377
gen 23378
mp 67 23351 23379
intro 23380
* 6 208
+ 236 208
= 23382 23383
imp 61 23384
all 23385
+ 23137 0
= 21181 23387
ind 61
= 21185 1
+ 6406 0
= 1 23391
add0 23137
law 23393
refl 23387
law 23395
subst 23392 23387 23137 23394 23396
subst 5240 23137 23387 23397 23174
subst 23390 0 23387 23398 21189
mp 23388 23389 23399
* 183 6
= 23401 1
+ 1674 183
= 23403 1
+ 60 6
+ 69 5
+ 23406 183
= 23407 1
+ 60 5
s 23409
+ 23406 17
s 23411
= 23412 1
+ 23196 1
s 23414
+ 23198 5
s 23416
= 23417 1
+ 23196 208
+ 23198 6
= 23420 22385
refl 23419
law 23422
subst 23421 23196 236 23206 23423
= 1 23420
addS 23196 1
law 23426
subst 23425 23419 23415 23427 23423
subst 23418 23419 23383 23424 23428
= 23412 208
+ 23406 1
+ 1853 5
= 23431 23432
+ 532 1
+ 2047 5
= 23434 23435
all 23436
spec 29 59 2372
spec 23437 1 23438
spec 23433 5 23439
refl 23410
law 23441
subst 23430 23409 23414 23440 23442
subst 23413 23415 23383 23429 23443
addS 60 5
law 23445
subst 23408 23410 23383 23444 23446
= 23403 22389
subst 23448 58 60 2372 21309
subst 23404 23405 23383 23447 23449
mulS 6 1
law 23451
subst 23402 21307 23383 23450 23452
intro 23453
gen 23454
mp 23386 23400 23455
gen 23456
mp 63 23381 23457
intro 23458
* 51 208
= 23460 208
imp 56 23461
all 23462
* 51 0
= 23464 0
ind 56
mul0 51
law 23467
mp 23465 23466 23468
* 51 6
= 23470 1
+ 55 51
+ 248 51
= 23473 1
+ 55 0
s 23475
+ 248 0
s 23477
= 23478 1
s 55
= 249 208
refl 23480
law 23482
subst 23481 55 1 2372 23483
= 23478 208
add0 55
law 23486
refl 23476
law 23488
subst 23485 23475 55 23487 23489
subst 23479 23480 208 23484 23490
addS 55 0
law 23492
subst 23474 23476 208 23491 23493
mulS 51 1
law 23495
subst 23471 23472 208 23494 23496
intro 23497
gen 23498
mp 23463 23469 23499
mp 57 23459 23500
intro 23501
= 3694 1
+ 23137 1
+ 6406 5
= 23505 1
= 23505 13
refl 23504
law 23508
subst 23507 23137 0 23141 23509
subst 23506 2 1 5826 23510
mulS 1 0
law 23512
subst 23503 23504 1 23511 23513
gen 23514
mp 54 23502 23515
intro 23516
* 0 208
= 23518 0
imp 49 23519
all 23520
* 0 0
= 23522 0
ind 49
mul0 0
law 23525
mp 23523 23524 23526
* 0 6
= 23528 1
+ 48 0
+ 5829 0
= 23531 1
add0 48
law 23533
subst 23532 48 0 2372 23534
mulS 0 1
law 23536
subst 23529 23530 0 23535 23537
intro 23538
gen 23539
mp 23521 23527 23540
mp 50 23517 23541
intro 23542
= 128 25
imp 23544 4019
= 143 8
imp 23546 5899
all 23547
spec 40 17 2372
spec 23548 5 23549
spec 23545 1 23550
= 150 1
= 3418 1
spec 14 5 19556
subst 23553 13 8 23554 2372
subst 23552 42 8 23555 7346
mp 36 23551 23556
intro 23557
gen 23558
gen 23559
gen 23560
mp 47 23543 23561
intro 23562
+ 17 208
= 23564 22154
imp 23565 37
imp 38 23566
all 23567
= 3517 10258
imp 23569 119
ind 38
subst 23105 10258 1 19563 2372
subst 2093 3517 1 23572 22401
intro 23573
mp 23570 23571 23574
= 22434 9
inj 25 8
law 23577
= 3414 1
subst 23579 22154 9 22172 2372
= 1 3414
addS 17 1
law 23582
refl 23564
law 23584
subst 23581 23564 22434 23583 23585
subst 22436 23564 9 23580 23586
mp 23576 23578 23587
mp 36 2372 23588
intro 23589
intro 23590
gen 23591
mp 23568 23575 23592
gen 23593
gen 23594
mp 41 23563 23595
intro 23596
+ 127 18
= 23598 1
+ 7787 5
= 23600 1
+ 7755 1
+ 7880 1
= 23603 17751
spec 3454 17 3455
spec 23604 1 23605
= 23600 13
spec 7344 5 7345
refl 19
law 23609
subst 23607 18 7755 23608 23610
subst 23601 23602 31 23606 23611
= 1 23600
+ 7787 1
= 23614 17750
spec 3655 5 3656
spec 23615 1 23616
subst 23613 19 20 23617 23610
subst 23599 19 31 23612 23618
gen 23619
gen 23620
gen 23621
mp 35 23597 23622
intro 23623
+ 17 13
+ 150 17
= 1 23626
spec 3655 1 3656
spec 3453 5 23628
refl 26
law 23630
subst 23627 26 23625 23629 23631
= 23598 128
refl 20
law 23634
subst 23633 8 13 7777 23635
subst 23599 23625 26 23632 23636
subst 23601 20 26 23637 23617
gen 23638
gen 23639
gen 23640
mp 30 23624 23641
intro 23642
+ 18 208
+ 17 22154
= 23644 23645
imp 21 23646
all 23647
+ 8 0
+ 5 10258
= 23649 23650
ind 21
+ 18 0
= 23653 1
= 18 25
= 1 3517
refl 10258
law 23657
subst 23656 10258 1 19563 23658
refl 8
law 23660
subst 23655 1 10258 23659 23661
add0 8
law 23663
subst 23654 8 23650 23662 23664
mp 23651 23652 23665
+ 7787 6
= 23667 1
s 19
s 23600
= 23670 1
s 20
s 23598
= 23673 1
+ 17 9
+ 127 22167
= 23676 128
refl 23675
law 23678
subst 23677 9 22154 22175 23679
= 1 23676
addS 17 8
law 23682
subst 23681 23675 23672 23683 23679
subst 23674 23675 23645 23680 23684
= 23670 208
refl 23669
law 23687
subst 23686 19 20 2372 23688
subst 23671 23672 23645 23685 23689
addS 18 1
law 23691
subst 23668 23669 23645 23690 23692
intro 23693
gen 23694
mp 23648 23666 23695
gen 23696
gen 23697
mp 24 23643 23698
intro 23699
= 22154 19524
imp 14 23701
all 23702
= 10258 2
ind 14
= 1 7816
refl 2
law 23707
subst 23706 2 1 5826 23708
subst 23103 1 2 23709 19563
mp 23704 23705 23710
s 13
= 1 19527
spec 11 1 2372
spec 10 5 23714
subst 23713 19524 23712 23715 19575
= 22167 208
refl 9
law 23718
subst 23717 8 13 2372 23719
subst 22168 23712 19524 23716 23720
subst 22397 9 19524 23721 22172
intro 23722
gen 23723
mp 23703 23711 23724
gen 23725
mp 16 23700 23726
intro 23727
+ 6 208
s 22154
= 23729 23730
imp 10 23731
all 23732
+ 208 0
= 23734 19560
ind 10
+ 6 0
= 23737 1
subst 22341 1 10258 23659 22360
add0 208
law 23740
subst 23738 208 19560 23739 23741
mp 23735 23736 23742
+ 183 6
= 23744 1
s 7
s 19530
= 23747 1
s 9
s 22167
= 23750 208
refl 23749
law 23752
subst 23751 9 22154 22175 23753
= 23747 208
refl 23746
law 23756
subst 23755 7 9 2372 23757
subst 23748 23749 23730 23754 23758
addS 6 1
law 23760
subst 23745 23746 23730 23759 23761
intro 23762
gen 23763
mp 23733 23743 23764
gen 23765
mp 12 23728 23766
intro 23767
+ 0 208
= 23769 208
imp 3 23770
all 23771
+ 0 0
= 23773 0
ind 3
add0 0
law 23776
mp 23774 23775 23777
+ 0 6
= 23779 1
s 2
s 7816
= 23782 208
refl 23781
law 23784
subst 23783 2 1 2372 23785
addS 0 1
law 23787
subst 23780 23781 208 23786 23788
intro 23789
gen 23790
mp 23772 23778 23791
mp 4 23768 23792"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 9
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 5
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 1
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 5
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 7
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 9
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 8
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 13
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 7
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 9
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 8
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 4
theorem result16 : part16.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part16.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 9 result2
    (link Peanis.Theory.pa target part2.rest 5 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 1 result6
    (link Peanis.Theory.pa target part6.rest 5 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 7 result9
    (link Peanis.Theory.pa target part9.rest 9 result10
    (link Peanis.Theory.pa target part10.rest 8 result11
    (link Peanis.Theory.pa target part11.rest 13 result12
    (link Peanis.Theory.pa target part12.rest 7 result13
    (link Peanis.Theory.pa target part13.rest 9 result14
    (link Peanis.Theory.pa target part14.rest 8 result15
    (link Peanis.Theory.pa target part15.rest 4 result16 bodyOk)))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n0)))) → False)) → False) → ((∀ n4 : Nat, ((((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n2 = 0) → (n3 = 0)) → (((((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n5 * n4) = n2) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((n2 = 0) → False) → (((∀ n5 : Nat, (((n0 * n5) = n4) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n0)))) → False)) → False) → False) → (n3 = 0)) → False)) → False) → (n3 = 0)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) → (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)))))))) → (((((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n0))))) → (∃ n4 : Nat, (((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n2 = 0) → (n3 = 0)) ∧ ((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)))))))) ∧ ((n5 * n4) = n2))) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → (((n2 = 0) → False) → ((∃ n5 : Nat, ((n0 * n5) = n4)) → False)))))))) ∧ ((((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n0))))) → False) → (n3 = 0))) → (n3 = 0)))))))) :=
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
