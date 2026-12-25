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
+ 13 3
= 27 1
imp 28 7
all 29
imp 30 7
= 11 0
imp 31 32
= 13 0
imp 34 32
* 1 11
s 36
= 4 37
imp 38 7
all 39
imp 40 7
* 3 37
+ 42 1
= 5 43
imp 44 7
all 45
imp 46 7
imp 47 7
imp 41 48
imp 49 7
s 5
+ 51 3
v n7
= 52 53
imp 54 7
all 55
imp 56 7
s 11
+ 58 3
* 51 13
s 60
= 59 61
imp 62 7
all 63
imp 64 7
v n4
* 3 61
+ 67 11
= 66 68
imp 69 7
all 70
imp 71 7
imp 72 7
imp 65 73
imp 74 7
v n8
* 11 76
s 77
+ 78 3
s 51
* 80 13
s 81
= 79 82
imp 83 7
all 84
imp 85 7
* 3 82
+ 87 77
= 66 88
imp 89 7
all 90
imp 91 7
imp 92 7
imp 86 93
imp 94 7
imp 75 95
imp 57 96
all 97
all 98
s 13
+ 100 3
v n5
s 102
* 103 11
s 104
= 101 105
imp 106 7
all 107
imp 108 7
* 3 105
+ 110 13
= 5 111
imp 112 7
all 113
imp 114 7
imp 115 7
imp 109 116
imp 117 7
imp 118 7
imp 99 119
imp 120 7
imp 121 7
imp 50 122
imp 123 7
imp 124 7
all 125
imp 126 7
imp 127 7
all 128
imp 129 7
* 3 11
= 131 66
imp 132 7
imp 130 133
imp 134 7
imp 135 7
all 136
imp 137 7
= 4 13
imp 139 7
all 140
imp 141 7
imp 34 7
* 13 3
= 144 11
imp 145 7
all 146
imp 147 7
imp 148 7
imp 143 149
imp 142 150
imp 151 7
imp 138 152
imp 153 7
imp 154 7
imp 35 155
imp 156 7
imp 157 7
imp 33 158
imp 159 7
imp 160 7
all 161
imp 162 7
imp 26 163
imp 26 7
= 3 0
imp 165 166
imp 167 7
imp 164 168
imp 169 7
imp 170 166
all 171
imp 172 7
= 11 3
imp 173 174
imp 26 175
all 176
all 177"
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
s 51
+ 236 1
= 237 17
imp 238 89
all 239
imp 240 89
= 59 117
imp 242 89
all 243
imp 244 89
= 1 51
imp 246 89
= 1 17
imp 247 248
imp 245 249
all 250
imp 251 89
imp 241 252
imp 253 89
= 237 5
imp 255 89
all 256
imp 257 89
= 59 17
imp 259 89
all 260
imp 261 89
= 1 5
imp 247 263
imp 262 264
all 265
imp 266 89
imp 258 267
imp 268 89
= 70 5
imp 270 89
all 271
imp 272 89
imp 273 109
imp 109 273
imp 275 89
imp 274 276
imp 277 89
imp 269 278
imp 254 279
all 280
all 281
imp 269 89
= 118 51
imp 284 89
all 285
imp 286 89
= 5 0
imp 287 288
= 117 0
imp 290 288
* 51 5
s 292
= 237 293
imp 294 89
all 295
imp 296 89
* 1 293
+ 298 51
= 17 299
imp 300 89
all 301
imp 302 89
imp 303 89
imp 297 304
imp 305 89
v n7
= 174 307
imp 308 89
all 309
imp 310 89
* 173 117
s 312
= 7 313
imp 314 89
all 315
imp 316 89
* 1 313
+ 318 5
= 132 319
imp 320 89
all 321
imp 322 89
imp 323 89
imp 317 324
imp 325 89
v n8
* 5 327
s 328
+ 329 1
s 173
* 331 117
s 332
= 330 333
imp 334 89
all 335
imp 336 89
* 1 333
+ 338 328
= 132 339
imp 340 89
all 341
imp 342 89
imp 343 89
imp 337 344
imp 345 89
imp 326 346
imp 311 347
all 348
all 349
s 117
+ 351 1
v n5
s 353
* 354 5
s 355
= 352 356
imp 357 89
all 358
imp 359 89
* 1 356
+ 361 117
= 17 362
imp 363 89
all 364
imp 365 89
imp 366 89
imp 360 367
imp 368 89
imp 369 89
imp 350 370
imp 371 89
imp 372 89
imp 306 373
imp 374 89
imp 375 89
all 376
imp 377 89
imp 378 89
all 379
imp 380 89
= 64 132
imp 382 89
imp 381 383
imp 384 89
imp 385 89
all 386
imp 387 89
= 237 117
imp 389 89
all 390
imp 391 89
imp 290 89
* 117 1
= 394 5
imp 395 89
all 396
imp 397 89
imp 398 89
imp 393 399
imp 392 400
imp 401 89
imp 388 402
imp 403 89
imp 404 89
imp 291 405
imp 406 89
imp 407 89
imp 289 408
imp 409 89
imp 410 89
all 411
imp 412 89
imp 254 413
imp 254 89
imp 415 196
imp 416 89
imp 414 417
imp 418 89
imp 419 196
all 420
imp 283 421
all 422
all 423
= 174 0
imp 425 89
all 426
imp 427 89
* 5 353
s 429
+ 430 1
= 431 333
imp 432 89
all 433
imp 434 89
+ 338 429
= 132 436
imp 437 89
all 438
imp 439 89
imp 440 89
imp 435 441
imp 442 89
imp 326 443
imp 428 444
all 445
all 446
imp 306 89
imp 447 448
imp 449 89
imp 450 89
imp 306 451
imp 452 89
imp 453 89
all 454
imp 455 89
imp 456 89
all 457
imp 458 89
all 459
+ 51 1
= 461 6
imp 462 89
all 463
imp 464 89
all 465
= 461 17
imp 467 89
all 468
imp 469 89
= 461 5
imp 471 89
all 472
imp 473 89
= 461 69
imp 475 89
all 476
imp 477 89
imp 474 478
imp 470 479
all 480
all 481
= 394 17
imp 483 89
all 484
imp 485 89
= 394 69
imp 487 89
all 488
imp 489 89
imp 486 490
all 491
all 492
all 493
imp 178 113
all 495
all 496
= 25 69
imp 498 89
all 499
imp 500 89
imp 474 501
all 502
all 503
= 8 117
imp 505 89
all 506
imp 507 89
imp 508 262
imp 474 509
all 510
imp 126 89
imp 511 512
imp 513 89
imp 514 89
imp 474 515
imp 516 89
imp 517 89
all 518
imp 519 89
all 520
all 521
= 7 351
imp 523 89
all 524
imp 525 89
* 351 1
+ 527 5
= 528 17
imp 529 89
all 530
imp 531 89
imp 532 89
imp 526 533
imp 534 89
imp 535 89
all 536
imp 537 89
all 538
all 539
* 313 1
+ 541 5
= 542 132
imp 543 89
all 544
imp 545 89
imp 546 89
imp 317 547
imp 548 89
imp 549 326
all 550
all 551
all 552
all 553
imp 326 89
all 555
imp 556 89
all 557
all 558
all 559
imp 474 202
all 561
* 5 5
* 5 563
s 564
= 58 565
imp 566 89
all 567
imp 568 89
imp 474 569
all 570
* 117 17
* 572 59
* 153 70
= 573 574
all 575
all 576
all 577
all 578
= 461 132
imp 580 89
all 581
imp 582 89
= 8 132
imp 584 89
all 585
imp 586 89
= 59 353
imp 588 89
all 589
imp 590 89
imp 587 591
imp 474 592
all 593
= 25 117
imp 595 89
all 596
imp 597 89
= 7 17
imp 599 89
all 600
imp 601 89
* 173 353
s 603
* 604 5
* 351 353
s 606
* 607 1
s 608
= 605 609
imp 610 89
all 611
imp 612 89
imp 613 89
all 614
imp 615 89
imp 602 616
imp 598 617
imp 594 618
imp 583 619
all 620
all 621
all 622
all 623
s 70
* 5 625
+ 626 1
* 17 627
s 628
s 69
* 630 625
= 629 631
all 632
all 633
all 634
imp 209 245
imp 474 636
all 637
= 7 117
imp 639 89
all 640
imp 641 89
* 6 132
s 643
* 644 1
* 351 132
s 646
* 647 17
s 648
= 645 649
imp 650 89
all 651
imp 652 89
imp 642 653
all 654
imp 655 89
all 656
imp 657 89
imp 638 658
imp 470 659
all 660
all 661
s 527
+ 572 5
* 663 664
+ 17 665
* 1 664
+ 667 17
* 668 351
+ 669 5
= 666 670
all 671
all 672
all 673
all 674
= 174 647
imp 676 89
all 677
imp 678 89
* 1 647
+ 680 17
= 353 681
imp 682 89
all 683
imp 684 89
imp 685 89
imp 679 686
imp 687 89
* 647 1
= 689 5
imp 690 89
all 691
imp 692 89
+ 353 5
= 694 681
imp 695 89
all 696
imp 697 89
imp 698 89
imp 679 699
imp 700 89
imp 693 701
imp 688 702
all 703
all 704
all 705
all 706
all 707
= 461 117
imp 709 89
all 710
imp 711 89
= 59 132
imp 713 89
all 714
imp 715 89
imp 508 716
imp 474 717
all 718
= 5 681
imp 720 89
all 721
imp 722 89
imp 723 89
imp 679 724
imp 725 89
= 174 353
imp 727 89
all 728
imp 729 89
v n6
* 173 731
s 732
= 7 733
imp 734 89
all 735
imp 736 89
* 1 733
+ 738 5
= 307 739
imp 740 89
all 741
imp 742 89
imp 743 89
imp 737 744
imp 745 89
= 117 739
imp 747 89
all 748
imp 749 89
imp 750 89
imp 737 751
imp 752 89
imp 746 753
imp 730 754
all 755
all 756
imp 757 89
imp 726 758
imp 759 89
imp 760 89
all 761
imp 762 89
imp 508 763
imp 719 764
imp 712 765
all 766
all 767
all 768
all 769
imp 326 587
all 771
all 772
all 773
all 774
imp 205 602
all 776
all 777
s 132
+ 779 1
= 780 354
imp 781 89
all 782
imp 783 89
* 779 5
+ 785 117
= 786 353
* 779 1
+ 788 17
= 789 353
imp 790 209
imp 787 791
imp 784 792
all 793
all 794
all 795
all 796
all 797
all 798
= 174 351
imp 800 89
all 801
imp 802 89
+ 527 17
= 804 132
imp 805 89
all 806
imp 807 89
imp 808 89
imp 803 809
imp 810 89
= 528 132
imp 812 89
all 813
imp 814 89
imp 815 89
imp 526 816
imp 817 89
imp 818 109
imp 811 819
all 820
all 821
all 822
all 823
imp 326 549
all 825
all 826
all 827
all 828
= 7 647
imp 830 89
all 831
imp 832 89
+ 680 5
= 353 834
imp 835 89
all 836
imp 837 89
imp 838 89
imp 833 839
imp 840 89
imp 841 109
imp 688 842
all 843
all 844
all 845
all 846
all 847
= 133 5
imp 849 89
all 850
imp 851 89
* 173 132
s 853
= 7 854
imp 855 89
all 856
imp 857 89
* 1 854
+ 859 5
= 117 860
imp 861 89
all 862
imp 863 89
imp 864 89
imp 858 865
imp 866 89
imp 746 867
imp 730 868
all 869
all 870
imp 871 89
all 872
imp 873 89
imp 852 874
imp 511 875
imp 474 876
all 877
all 878
all 879
all 880
s 785
= 352 882
imp 883 89
all 884
imp 885 89
* 1 882
+ 887 117
= 17 888
imp 889 89
all 890
imp 891 89
imp 892 89
imp 886 893
imp 894 89
= 174 731
imp 896 89
all 897
imp 898 89
* 173 307
s 900
= 7 901
imp 902 89
all 903
imp 904 89
* 1 901
+ 906 5
= 327 907
imp 908 89
all 909
imp 910 89
imp 911 89
imp 905 912
imp 913 89
imp 914 326
imp 899 915
all 916
all 917
imp 918 89
imp 895 919
imp 920 89
imp 921 89
all 922
imp 923 89
imp 924 89
all 925
imp 926 89
all 927
all 928
all 929
all 930
* 173 327
s 932
= 7 933
imp 934 89
all 935
imp 936 89
v n9
* 1 933
+ 939 5
= 938 940
imp 941 89
all 942
imp 943 89
imp 944 89
imp 937 945
imp 946 89
imp 947 746
imp 730 948
all 949
all 950
= 174 117
imp 952 89
all 953
imp 954 89
= 353 860
imp 956 89
all 957
imp 958 89
imp 959 89
imp 858 960
imp 961 89
imp 962 746
imp 955 963
imp 951 964
all 965
all 966
all 967
all 968
all 969
all 970
all 971
* 5 307
s 973
+ 974 1
= 975 333
imp 976 89
all 977
imp 978 89
+ 338 973
= 132 980
imp 981 89
all 982
imp 983 89
imp 984 89
imp 979 985
imp 986 89
imp 326 987
imp 899 988
all 989
all 990
imp 895 89
imp 991 992
imp 993 89
imp 994 89
imp 306 995
imp 996 89
imp 997 89
all 998
imp 999 89
imp 1000 89
all 1001
imp 1002 89
s 731
= 174 1004
imp 1005 89
all 1006
imp 1007 89
imp 1008 988
all 1009
all 1010
* 117 353
s 1012
+ 1013 1
s 779
* 1015 5
s 1016
= 1014 1017
imp 1018 89
all 1019
imp 1020 89
* 1 1017
+ 1022 1012
= 17 1023
imp 1024 89
all 1025
imp 1026 89
imp 1027 89
imp 1021 1028
imp 1029 89
imp 1030 89
imp 1011 1031
imp 1032 89
imp 1033 89
imp 306 1034
imp 1035 89
imp 1036 89
all 1037
imp 1038 89
imp 1039 89
all 1040
imp 1041 89
imp 1003 1042
all 1043
all 1044
all 1045
imp 1003 89
all 1047
imp 1048 89
all 1049
all 1050
imp 273 398
imp 486 1052
all 1053
all 1054
all 1055
* 5 731
s 1057
+ 1058 1
= 1059 333
imp 1060 89
all 1061
imp 1062 89
+ 338 1057
= 132 1064
imp 1065 89
all 1066
imp 1067 89
imp 1068 89
imp 1063 1069
imp 1070 89
imp 326 1071
imp 428 1072
all 1073
all 1074
= 352 293
imp 1076 89
all 1077
imp 1078 89
+ 298 117
= 17 1080
imp 1081 89
all 1082
imp 1083 89
imp 1084 89
imp 1079 1085
imp 1086 89
imp 1087 89
imp 1075 1088
imp 1089 89
imp 1090 89
imp 306 1091
imp 1092 89
imp 1093 89
all 1094
imp 1095 89
imp 1096 89
all 1097
imp 1098 89
imp 1099 246
all 1100
all 1101
= 352 1017
imp 1103 89
all 1104
imp 1105 89
+ 1022 117
= 17 1107
imp 1108 89
all 1109
imp 1110 89
imp 1111 89
imp 1106 1112
imp 1113 89
imp 1114 89
imp 1011 1115
imp 1116 89
imp 1117 89
imp 306 1118
imp 1119 89
imp 1120 89
all 1121
imp 1122 89
imp 1123 89
all 1124
imp 1125 89
* 1 117
= 5 1127
imp 1128 89
imp 381 1129
imp 1130 89
imp 1131 89
all 1132
imp 1133 89
imp 1126 1134
all 1135
all 1136
all 1137
= 780 356
imp 1139 89
all 1140
imp 1141 89
+ 361 132
= 17 1143
imp 1144 89
all 1145
imp 1146 89
imp 1147 89
imp 1142 1148
imp 1149 89
imp 1150 89
imp 350 1151
imp 1152 89
imp 1153 89
imp 306 1154
imp 1155 89
imp 1156 89
all 1157
imp 1158 89
imp 1159 89
all 1160
imp 1161 89
imp 381 109
imp 1162 1163
all 1164
all 1165
all 1166
all 1167
* 5 938
s 1169
+ 1170 1
= 1171 333
imp 1172 89
all 1173
imp 1174 89
+ 338 1169
= 132 1176
imp 1177 89
all 1178
imp 1179 89
imp 1180 89
imp 1175 1181
imp 1182 89
imp 326 1183
imp 899 1184
all 1185
all 1186
imp 1187 992
imp 1188 89
imp 1189 89
imp 306 1190
imp 1191 89
imp 1192 89
all 1193
imp 1194 89
imp 1195 89
all 1196
imp 1197 89
+ 327 731
= 174 1199
imp 1200 89
all 1201
imp 1202 89
imp 1203 1184
all 1204
all 1205
* 353 117
s 1207
+ 1208 1
+ 731 132
s 1210
* 1211 5
s 1212
= 1209 1213
imp 1214 89
all 1215
imp 1216 89
* 1 1213
+ 1218 1207
= 17 1219
imp 1220 89
all 1221
imp 1222 89
imp 1223 89
imp 1217 1224
imp 1225 89
imp 1226 89
imp 1206 1227
imp 1228 89
imp 1229 89
imp 306 1230
imp 1231 89
imp 1232 89
all 1233
imp 1234 89
imp 1235 89
all 1236
imp 1237 89
imp 1198 1238
all 1239
all 1240
imp 1003 1241
all 1242
all 1243
all 1244
= 174 327
imp 1246 89
all 1247
imp 1248 89
imp 1249 1184
all 1250
all 1251
* 1004 5
s 1253
= 780 1254
imp 1255 89
all 1256
imp 1257 89
* 1 1254
+ 1259 132
= 17 1260
imp 1261 89
all 1262
imp 1263 89
imp 1264 89
imp 1258 1265
imp 1266 89
imp 1267 89
imp 1252 1268
imp 1269 89
imp 1270 89
imp 306 1271
imp 1272 89
imp 1273 89
all 1274
imp 1275 89
imp 1276 89
all 1277
imp 1278 89
imp 311 1184
all 1280
all 1281
imp 1282 370
imp 1283 89
imp 1284 89
imp 306 1285
imp 1286 89
imp 1287 89
all 1288
imp 1289 89
imp 1290 89
all 1291
imp 1292 89
imp 1293 273
imp 1279 1294
imp 137 1295
all 1296
all 1297
all 1298
all 1299
all 1300
= 17 0
imp 1302 89
* 572 1
= 1304 153
imp 1305 89
all 1306
imp 1307 89
imp 1308 273
imp 1303 1309
all 1310
all 1311
all 1312
= 237 353
imp 1314 89
all 1315
imp 1316 89
v n10
* 5 1318
s 1319
+ 1320 1
= 1321 333
imp 1322 89
all 1323
imp 1324 89
+ 338 1319
= 132 1326
imp 1327 89
all 1328
imp 1329 89
imp 1330 89
imp 1325 1331
imp 1332 89
imp 326 1333
imp 311 1334
all 1335
all 1336
imp 1337 370
imp 1338 89
imp 1339 89
imp 306 1340
imp 1341 89
imp 1342 89
all 1343
imp 1344 89
imp 1345 89
all 1346
imp 1347 89
= 64 117
imp 1348 1349
all 1350
* 353 1
= 1352 5
imp 1353 89
all 1354
imp 1355 89
imp 1356 89
= 174 938
imp 1358 89
all 1359
imp 1360 89
imp 1361 1334
all 1362
all 1363
s 307
* 1365 5
s 1366
= 352 1367
imp 1368 89
all 1369
imp 1370 89
* 1 1367
+ 1372 117
= 17 1373
imp 1374 89
all 1375
imp 1376 89
imp 1377 89
imp 1371 1378
imp 1379 89
imp 1380 89
imp 1364 1381
imp 1382 89
imp 1383 89
imp 306 1384
imp 1385 89
imp 1386 89
all 1387
imp 1388 89
imp 1389 89
all 1390
imp 1391 89
imp 1392 716
all 1393
= 133 17
imp 1395 89
all 1396
imp 1397 89
imp 1394 1398
imp 1398 1394
imp 1400 89
imp 1399 1401
imp 1402 89
imp 1357 1403
imp 1351 1404
imp 1303 1405
imp 1317 1406
all 1407
all 1408
all 1409
all 1410
all 1411
+ 353 1
= 1413 51
imp 1414 89
all 1415
imp 1416 89
imp 1417 1302
imp 290 1302
imp 1249 1334
all 1420
all 1421
= 352 1254
imp 1423 89
all 1424
imp 1425 89
+ 1259 117
= 17 1427
imp 1428 89
all 1429
imp 1430 89
imp 1431 89
imp 1426 1432
imp 1433 89
imp 1434 89
imp 1422 1435
imp 1436 89
imp 1437 89
imp 306 1438
imp 1439 89
imp 1440 89
all 1441
imp 1442 89
imp 1443 89
all 1444
imp 1445 89
* 1 17
= 1447 132
imp 1448 89
imp 1446 1449
imp 1450 89
imp 1451 89
all 1452
imp 1453 89
= 1352 17
imp 1455 89
all 1456
imp 1457 89
imp 1458 89
imp 393 1459
imp 1317 1460
imp 1461 89
imp 1454 1462
imp 1463 89
imp 1464 89
imp 1419 1465
imp 1466 89
imp 1467 89
imp 1418 1468
imp 1469 89
imp 1293 1349
imp 1470 1471
all 1472
all 1473
all 1474
all 1475
all 1476
= 133 51
imp 1478 89
all 1479
imp 1480 89
imp 1481 288
imp 1302 288
imp 1349 89
imp 1293 1484
imp 1485 89
imp 1486 89
all 1487
imp 1488 89
= 237 132
imp 1490 89
all 1491
imp 1492 89
* 132 1
= 1494 5
imp 1495 89
all 1496
imp 1497 89
imp 1498 89
imp 1303 1499
imp 1493 1500
imp 1501 89
imp 1489 1502
imp 1503 89
imp 1504 89
imp 1483 1505
imp 1506 89
imp 1507 89
imp 1482 1508
imp 1509 89
all 1471
imp 1510 1511
all 1512
all 1513
all 1514
all 1515
imp 1510 1501
all 1517
all 1518
all 1519
all 1520
imp 1293 716
all 1522
imp 1510 1523
all 1524
all 1525
all 1526
all 1527
= 0 0
imp 1529 288
= 64 0
imp 1531 89
imp 381 1532
imp 1533 89
imp 1534 89
all 1535
imp 1536 89
imp 1529 89
imp 1538 399
imp 392 1539
imp 1540 89
imp 1537 1541
imp 1542 89
imp 1543 89
imp 1530 1544
imp 1545 89
imp 1546 89
imp 289 1547
imp 1548 89
imp 1549 288
all 1550
all 1551
all 1552
imp 1510 1482
all 1554
all 1555
all 1556
all 1557
+ 731 1
= 1559 51
imp 1560 89
all 1561
imp 1562 89
imp 1563 290
= 132 0
imp 1565 290
v n11
* 5 1567
s 1568
+ 1569 1
= 1570 333
imp 1571 89
all 1572
imp 1573 89
+ 338 1568
= 132 1575
imp 1576 89
all 1577
imp 1578 89
imp 1579 89
imp 1574 1580
imp 1581 89
imp 326 1582
imp 1361 1583
all 1584
all 1585
imp 1586 1381
imp 1587 89
imp 1588 89
imp 306 1589
imp 1590 89
imp 1591 89
all 1592
imp 1593 89
imp 1594 89
all 1595
imp 1596 89
= 1127 353
imp 1598 89
imp 1597 1599
imp 1600 89
imp 1601 89
all 1602
imp 1603 89
= 237 731
imp 1605 89
all 1606
imp 1607 89
imp 1565 89
* 731 1
= 1610 117
imp 1611 89
all 1612
imp 1613 89
imp 1614 89
imp 1609 1615
imp 1608 1616
imp 1617 89
imp 1604 1618
imp 1619 89
imp 1620 89
imp 1566 1621
imp 1622 89
imp 1623 89
imp 1564 1624
imp 1625 89
imp 1563 288
imp 1565 288
imp 311 1583
all 1629
all 1630
imp 1631 370
imp 1632 89
imp 1633 89
imp 306 1634
imp 1635 89
imp 1636 89
all 1637
imp 1638 89
imp 1639 89
all 1640
imp 1641 89
= 64 353
imp 1643 89
imp 1642 1644
imp 1645 89
imp 1646 89
all 1647
imp 1648 89
= 1610 5
imp 1650 89
all 1651
imp 1652 89
imp 1653 89
imp 1609 1654
imp 1608 1655
imp 1656 89
imp 1649 1657
imp 1658 89
imp 1659 89
imp 1628 1660
imp 1661 89
imp 1662 89
imp 1627 1663
imp 1664 89
= 117 5
imp 1665 1666
imp 1626 1667
all 1668
all 1669
all 1670
all 1671
all 1672
all 1673
imp 273 89
imp 1510 89
all 1676
imp 1677 89
imp 1678 196
all 1679
imp 1675 1680
all 1681
all 1682
imp 262 89
imp 1684 421
all 1685
all 1686
imp 421 89
imp 1688 262
all 1689
all 1690
imp 262 263
imp 263 262
imp 1693 89
imp 1692 1694
hyp
spec 281 1 1696
spec 280 5 1697
imp 381 1644
imp 1699 89
imp 1700 89
all 1701
imp 1702 89
imp 1609 399
imp 392 1704
imp 1705 89
imp 1703 1706
imp 1707 89
imp 1708 89
imp 1628 1709
imp 1710 89
imp 1711 89
imp 289 1712
imp 1713 89
imp 1714 89
all 1715
imp 1716 89
imp 254 1717
imp 1718 417
imp 1719 89
imp 1720 196
all 1721
imp 283 1722
spec 423 5 1696
spec 1723 1 1724
mp 283 1725 1696
mp 421 1696 1726
intro 1727
dne 1728
mp 269 1698 1729
mp 254 1730 1696
mp 1692 1696 1696
intro 1732
intro 1733
mp 1695 1731 1734
intro 1735
dne 1736
imp 1722 89
imp 1738 245
spec 1690 5 1696
spec 1739 1 1740
mp 1688 1741 1696
mp 262 1737 1742
refl 1
law 1744
subst 263 1 5 1743 1745
intro 1746
intro 1747
gen 1748
gen 1749
intro 1750
imp 245 89
imp 1752 1722
spec 1686 5 1696
spec 1753 1 1754
mp 1684 1755 1696
mp 421 1696 1756
intro 1757
dne 1758
intro 1759
gen 1760
gen 1761
mp 1691 1751 1762
intro 1763
mp 416 1696 1696
intro 1765
intro 1766
mp 418 1696 1767
intro 1768
dne 1769
mp 415 1770 1696
mp 196 1696 1771
intro 1772
imp 1293 1644
imp 1774 89
imp 1775 89
all 1776
imp 1777 89
imp 1609 1499
imp 1493 1779
imp 1780 89
imp 1778 1781
imp 1782 89
imp 1783 89
imp 1628 1784
imp 1785 89
imp 1786 89
imp 1482 1787
imp 1788 89
imp 1789 89
all 1790
imp 1791 89
imp 1792 196
= 70 117
imp 1794 89
all 1795
imp 1796 89
imp 1797 89
imp 1417 288
imp 1348 1484
imp 1800 89
imp 1801 89
all 1802
imp 1803 89
imp 1303 1357
imp 1317 1805
imp 1806 89
imp 1804 1807
imp 1808 89
imp 1809 89
imp 1483 1810
imp 1811 89
imp 1812 89
imp 1799 1813
imp 1814 89
imp 1815 89
all 1816
imp 1817 89
imp 1818 196
all 1819
imp 399 1820
spec 1682 5 1696
spec 1821 17 1822
mp 1798 1823 1696
spec 1793 1 1824
mp 414 1696 1696
intro 1826
intro 1827
mp 418 1696 1828
intro 1829
dne 1830
mp 254 1831 1696
mp 413 1825 1832
mp 196 1696 1833
intro 1834
mp 415 1773 1835
intro 1836
dne 1837
intro 1838
gen 1839
intro 1840
gen 1841
gen 1842
mp 1687 1764 1843
intro 1844
imp 1481 1529
imp 1302 1529
imp 428 1184
all 1848
all 1849
imp 1850 1088
imp 1851 89
imp 1852 89
imp 306 1853
imp 1854 89
imp 1855 89
all 1856
imp 1857 89
imp 1858 89
all 1859
imp 1860 89
= 1127 117
imp 1862 89
imp 1861 1863
imp 1864 89
imp 1865 89
all 1866
imp 1867 89
= 1494 117
imp 1869 89
all 1870
imp 1871 89
imp 1872 89
imp 1303 1873
imp 1493 1874
imp 1875 89
imp 1868 1876
imp 1877 89
imp 1878 89
imp 1847 1879
imp 1880 89
imp 1881 89
imp 1846 1882
imp 1883 89
imp 1417 1529
imp 290 1529
imp 428 1334
all 1887
all 1888
imp 1889 1088
imp 1890 89
imp 1891 89
imp 306 1892
imp 1893 89
imp 1894 89
all 1895
imp 1896 89
imp 1897 89
all 1898
imp 1899 89
imp 1900 383
imp 1901 89
imp 1902 89
all 1903
imp 1904 89
imp 393 1357
imp 1317 1906
imp 1907 89
imp 1905 1908
imp 1909 89
imp 1910 89
imp 1886 1911
imp 1912 89
imp 1913 89
imp 1885 1914
imp 1915 89
imp 1916 1302
imp 1470 1917
+ 307 1
= 1919 51
imp 1920 89
all 1921
imp 1922 89
imp 1923 1565
= 353 0
imp 1925 1565
= 174 1318
imp 1927 89
all 1928
imp 1929 89
v n12
* 5 1931
s 1932
+ 1933 1
= 1934 333
imp 1935 89
all 1936
imp 1937 89
+ 338 1932
= 132 1939
imp 1940 89
all 1941
imp 1942 89
imp 1943 89
imp 1938 1944
imp 1945 89
imp 326 1946
imp 1930 1947
all 1948
all 1949
s 327
* 1951 5
s 1952
= 352 1953
imp 1954 89
all 1955
imp 1956 89
* 1 1953
+ 1958 117
= 17 1959
imp 1960 89
all 1961
imp 1962 89
imp 1963 89
imp 1957 1964
imp 1965 89
imp 1966 89
imp 1950 1967
imp 1968 89
imp 1969 89
imp 306 1970
imp 1971 89
imp 1972 89
all 1973
imp 1974 89
imp 1975 89
all 1976
imp 1977 89
= 1127 731
imp 1979 89
imp 1978 1980
imp 1981 89
imp 1982 89
all 1983
imp 1984 89
= 237 307
imp 1986 89
all 1987
imp 1988 89
imp 1925 89
* 307 1
= 1991 117
imp 1992 89
all 1993
imp 1994 89
imp 1995 89
imp 1990 1996
imp 1989 1997
imp 1998 89
imp 1985 1999
imp 2000 89
imp 2001 89
imp 1926 2002
imp 2003 89
imp 2004 89
imp 1924 2005
imp 2006 89
imp 1923 288
imp 1925 288
imp 311 1947
all 2010
all 2011
imp 2012 370
imp 2013 89
imp 2014 89
imp 306 2015
imp 2016 89
imp 2017 89
all 2018
imp 2019 89
imp 2020 89
all 2021
imp 2022 89
= 64 731
imp 2024 89
imp 2023 2025
imp 2026 89
imp 2027 89
all 2028
imp 2029 89
= 1991 5
imp 2031 89
all 2032
imp 2033 89
imp 2034 89
imp 1990 2035
imp 1989 2036
imp 2037 89
imp 2030 2038
imp 2039 89
imp 2040 89
imp 2009 2041
imp 2042 89
imp 2043 89
imp 2008 2044
imp 2045 89
= 132 5
imp 2046 2047
imp 2007 2048
all 2049
all 2050
+ 327 1
= 2052 51
imp 2053 89
all 2054
imp 2055 89
imp 2056 290
= 731 0
imp 2058 290
v n13
* 5 2060
s 2061
+ 2062 1
= 2063 333
imp 2064 89
all 2065
imp 2066 89
+ 338 2061
= 132 2068
imp 2069 89
all 2070
imp 2071 89
imp 2072 89
imp 2067 2073
imp 2074 89
imp 326 2075
imp 1361 2076
all 2077
all 2078
imp 2079 1381
imp 2080 89
imp 2081 89
imp 306 2082
imp 2083 89
imp 2084 89
all 2085
imp 2086 89
imp 2087 89
all 2088
imp 2089 89
= 1127 307
imp 2091 89
imp 2090 2092
imp 2093 89
imp 2094 89
all 2095
imp 2096 89
= 237 327
imp 2098 89
all 2099
imp 2100 89
imp 2058 89
* 327 1
= 2103 117
imp 2104 89
all 2105
imp 2106 89
imp 2107 89
imp 2102 2108
imp 2101 2109
imp 2110 89
imp 2097 2111
imp 2112 89
imp 2113 89
imp 2059 2114
imp 2115 89
imp 2116 89
imp 2057 2117
imp 2118 89
imp 2056 288
imp 2058 288
imp 311 2076
all 2122
all 2123
imp 2124 370
imp 2125 89
imp 2126 89
imp 306 2127
imp 2128 89
imp 2129 89
all 2130
imp 2131 89
imp 2132 89
all 2133
imp 2134 89
= 64 307
imp 2136 89
imp 2135 2137
imp 2138 89
imp 2139 89
all 2140
imp 2141 89
= 2103 5
imp 2143 89
all 2144
imp 2145 89
imp 2146 89
imp 2102 2147
imp 2101 2148
imp 2149 89
imp 2142 2150
imp 2151 89
imp 2152 89
imp 2121 2153
imp 2154 89
imp 2155 89
imp 2120 2156
imp 2157 89
imp 2158 1666
imp 2119 2159
all 2160
all 2161
all 2162
+ 938 1
= 2164 51
imp 2165 89
all 2166
imp 2167 89
imp 2168 290
v n14
* 5 2170
s 2171
+ 2172 1
= 2173 333
imp 2174 89
all 2175
imp 2176 89
+ 338 2171
= 132 2178
imp 2179 89
all 2180
imp 2181 89
imp 2182 89
imp 2177 2183
imp 2184 89
imp 326 2185
imp 1361 2186
all 2187
all 2188
imp 2189 1381
imp 2190 89
imp 2191 89
imp 306 2192
imp 2193 89
imp 2194 89
all 2195
imp 2196 89
imp 2197 89
all 2198
imp 2199 89
imp 2200 1599
imp 2201 89
imp 2202 89
all 2203
imp 2204 89
= 237 938
imp 2206 89
all 2207
imp 2208 89
* 938 1
= 2210 117
imp 2211 89
all 2212
imp 2213 89
imp 2214 89
imp 1609 2215
imp 2209 2216
imp 2217 89
imp 2205 2218
imp 2219 89
imp 2220 89
imp 1566 2221
imp 2222 89
imp 2223 89
imp 2169 2224
imp 2225 89
imp 2168 288
imp 311 2186
all 2228
all 2229
imp 2230 370
imp 2231 89
imp 2232 89
imp 306 2233
imp 2234 89
imp 2235 89
all 2236
imp 2237 89
imp 2238 89
all 2239
imp 2240 89
imp 2241 1644
imp 2242 89
imp 2243 89
all 2244
imp 2245 89
= 2210 5
imp 2247 89
all 2248
imp 2249 89
imp 2250 89
imp 1609 2251
imp 2209 2252
imp 2253 89
imp 2246 2254
imp 2255 89
imp 2256 89
imp 1628 2257
imp 2258 89
imp 2259 89
imp 2227 2260
imp 2261 89
imp 2262 1666
imp 2226 2263
all 2264
all 2265
all 2266
all 2267
spec 1673 117 1696
spec 2268 17 2269
spec 2163 5 2270
spec 2051 1 2271
spec 1669 0 2272
spec 1918 17 2273
mp 1510 2274 1696
refl 0
law 2276
intro 2277
mp 1846 1696 2278
mp 1847 1696 2278
imp 428 347
all 2281
all 2282
imp 2283 448
imp 2284 89
imp 2285 89
imp 306 2286
imp 2287 89
imp 2288 89
all 2289
imp 2290 89
imp 2291 89
all 2292
imp 2293 89
* 51 17
= 2295 17
imp 2296 89
imp 2294 2297
imp 2298 89
spec 1866 51 1696
spec 459 117 1696
mp 2294 1696 2301
spec 56 17 1696
mp 2296 2302 2303
intro 2304
mp 2299 2300 2305
intro 2306
mp 1868 1696 2307
intro 1696
intro 2309
mp 1875 2308 2310
intro 2311
mp 1878 2280 2312
intro 2313
mp 1881 2279 2314
intro 2315
mp 1884 2275 2316
mp 288 1696 2317
intro 2318
gen 2319
mp 1677 1696 2320
intro 2321
dne 2322
intro 2323
gen 2324
intro 2325
gen 2326
gen 2327
mp 1683 1845 2328
intro 2329
imp 1563 89
= 25 132
imp 2332 89
all 2333
imp 2334 89
= 1413 5
imp 2336 89
all 2337
imp 2338 89
= 8 353
imp 2340 89
all 2341
imp 2342 89
= 132 1
imp 2343 2344
imp 2339 2345
spec 219 117 1696
spec 2346 5 2347
= 59 731
imp 2349 89
all 2350
imp 2351 89
imp 1597 2352
all 2353
imp 2354 1398
imp 1398 2354
imp 2356 89
imp 2355 2357
imp 1642 1643
all 2359
imp 1249 1947
all 2361
all 2362
imp 2363 1435
imp 2364 89
imp 2365 89
imp 306 2366
imp 2367 89
imp 2368 89
all 2369
imp 2370 89
imp 2371 89
all 2372
imp 2373 89
imp 2374 2024
all 2375
= 59 307
imp 2377 89
all 2378
imp 2379 89
imp 1978 2380
all 2381
= 1413 117
imp 2383 89
all 2384
imp 2385 89
imp 2382 2386
imp 2386 2382
imp 2388 89
imp 2387 2389
imp 2390 89
imp 2035 2391
imp 2376 2392
imp 1990 2393
imp 1989 2394
imp 2135 2136
all 2396
= 174 1567
imp 2398 89
all 2399
imp 2400 89
imp 2401 2076
all 2402
all 2403
s 938
* 2405 5
s 2406
= 352 2407
imp 2408 89
all 2409
imp 2410 89
* 1 2407
+ 2412 117
= 17 2413
imp 2414 89
all 2415
imp 2416 89
imp 2417 89
imp 2411 2418
imp 2419 89
imp 2420 89
imp 2404 2421
imp 2422 89
imp 2423 89
imp 306 2424
imp 2425 89
imp 2426 89
all 2427
imp 2428 89
imp 2429 89
all 2430
imp 2431 89
= 59 327
imp 2433 89
all 2434
imp 2435 89
imp 2432 2436
all 2437
= 1559 17
imp 2439 89
all 2440
imp 2441 89
imp 2438 2442
imp 2442 2438
imp 2444 89
imp 2443 2445
imp 2446 89
imp 2147 2447
imp 2397 2448
imp 2102 2449
imp 2101 2450
all 2451
imp 2241 1349
all 2453
= 174 1931
imp 2455 89
all 2456
imp 2457 89
imp 2458 2186
all 2459
all 2460
s 1318
* 2462 5
s 2463
= 352 2464
imp 2465 89
all 2466
imp 2467 89
* 1 2464
+ 2469 117
= 17 2470
imp 2471 89
all 2472
imp 2473 89
imp 2474 89
imp 2468 2475
imp 2476 89
imp 2477 89
imp 2461 2478
imp 2479 89
imp 2480 89
imp 306 2481
imp 2482 89
imp 2483 89
all 2484
imp 2485 89
imp 2486 89
all 2487
imp 2488 89
imp 2489 716
all 2490
= 1919 17
imp 2492 89
all 2493
imp 2494 89
imp 2491 2495
imp 2495 2491
imp 2497 89
imp 2496 2498
imp 2499 89
imp 2251 2500
imp 2454 2501
imp 1303 2502
imp 2209 2503
all 2504
all 2505
= 237 1318
imp 2507 89
all 2508
imp 2509 89
v n15
* 5 2511
s 2512
+ 2513 1
= 2514 333
imp 2515 89
all 2516
imp 2517 89
+ 338 2512
= 132 2519
imp 2520 89
all 2521
imp 2522 89
imp 2523 89
imp 2518 2524
imp 2525 89
imp 326 2526
imp 311 2527
all 2528
all 2529
imp 2530 370
imp 2531 89
imp 2532 89
imp 306 2533
imp 2534 89
imp 2535 89
all 2536
imp 2537 89
imp 2538 89
all 2539
imp 2540 89
imp 2541 1349
all 2542
* 1318 1
= 2544 5
imp 2545 89
all 2546
imp 2547 89
imp 2548 89
imp 1361 2527
all 2550
all 2551
imp 2552 1381
imp 2553 89
imp 2554 89
imp 306 2555
imp 2556 89
imp 2557 89
all 2558
imp 2559 89
imp 2560 89
all 2561
imp 2562 89
imp 2563 716
all 2564
imp 2565 1398
imp 1398 2565
imp 2567 89
imp 2566 2568
imp 2569 89
imp 2549 2570
imp 2543 2571
imp 1303 2572
imp 2510 2573
all 2574
all 2575
all 2576
spec 1411 353 1696
spec 2577 117 2578
spec 2506 132 2579
spec 2452 5 2580
spec 2395 1 2581
= 1919 5
imp 2583 89
all 2584
imp 2585 89
imp 2586 89
= 7 307
imp 2588 89
all 2589
imp 2590 89
imp 2587 2591
spec 777 353 1696
spec 2592 51 2593
mp 2331 2594 1696
mp 1608 2582 2595
mp 1609 2596 1696
imp 1923 1302
imp 1925 1302
imp 2374 2025
imp 2600 89
imp 2601 89
all 2602
imp 2603 89
imp 2604 2038
imp 2605 89
imp 2606 89
imp 2599 2607
imp 2608 89
imp 2609 89
imp 2598 2610
imp 2611 89
imp 2612 2376
imp 2158 2397
all 2614
imp 2241 1484
imp 2616 89
imp 2617 89
all 2618
imp 2619 89
imp 1303 2251
imp 2209 2621
imp 2622 89
imp 2620 2623
imp 2624 89
imp 2625 89
imp 1483 2626
imp 2627 89
imp 2628 89
imp 2227 2629
imp 2630 89
imp 2631 2454
all 2632
all 2633
spec 1515 353 1696
spec 2634 132 2635
spec 2615 5 2636
spec 2613 1 2637
mp 1665 2638 1696
mp 2360 2597 2639
imp 2612 2037
imp 2158 2149
all 2642
imp 2631 2622
all 2644
all 2645
spec 1520 353 1696
spec 2646 132 2647
spec 2643 5 2648
spec 2641 1 2649
mp 1665 2650 1696
mp 1608 2651 2595
mp 1609 2652 1696
mp 1654 2640 2653
mp 2355 1696 1696
intro 2655
intro 2656
mp 2358 2654 2657
intro 2658
dne 2659
imp 1978 2025
imp 2661 89
imp 2662 89
all 2663
imp 2664 89
imp 2665 2038
imp 2666 89
imp 2667 89
imp 1926 2668
imp 2669 89
imp 2670 89
imp 1924 2671
imp 2672 89
imp 2673 2382
imp 2135 2436
all 2675
imp 2158 2676
all 2677
imp 2241 716
all 2679
imp 2631 2680
all 2681
all 2682
spec 1527 353 1696
spec 2683 132 2684
spec 2678 117 2685
spec 2674 17 2686
mp 1626 2687 1696
mp 2354 2660 2688
mp 1398 2348 2689
imp 1642 2352
all 2691
imp 2692 2335
imp 2335 2692
imp 2694 89
imp 2693 2695
imp 1597 1598
all 2697
imp 1978 2024
all 2699
imp 2374 2380
all 2701
= 118 353
imp 2703 89
all 2704
imp 2705 89
imp 2702 2706
imp 2706 2702
imp 2708 89
imp 2707 2709
imp 2710 89
imp 2035 2711
imp 2700 2712
imp 1990 2713
imp 1989 2714
imp 2090 2436
all 2716
imp 2717 1398
imp 1398 2717
imp 2719 89
imp 2718 2720
imp 2721 89
imp 2147 2722
imp 2397 2723
imp 2102 2724
imp 2101 2725
all 2726
imp 1930 2186
all 2728
all 2729
imp 2730 1967
imp 2731 89
imp 2732 89
imp 306 2733
imp 2734 89
imp 2735 89
all 2736
imp 2737 89
imp 2738 89
all 2739
imp 2740 89
imp 2741 716
all 2742
= 1413 17
imp 2744 89
all 2745
imp 2746 89
imp 2743 2747
imp 2747 2743
imp 2749 89
imp 2748 2750
imp 2751 89
imp 2251 2752
imp 2454 2753
imp 1303 2754
imp 2209 2755
all 2756
all 2757
spec 2577 5 2578
spec 2758 132 2759
spec 2727 117 2760
spec 2715 17 2761
mp 1608 2762 2595
mp 1609 2763 1696
imp 2673 2700
spec 2615 117 2636
spec 2765 17 2766
mp 1626 2767 1696
mp 2698 2764 2768
imp 2673 2037
spec 2643 117 2648
spec 2770 17 2771
mp 1626 2772 1696
mp 1608 2773 2595
mp 1609 2774 1696
mp 1615 2769 2775
mp 2693 1696 1696
intro 2777
intro 2778
mp 2696 2776 2779
intro 2780
dne 2781
imp 2612 2702
spec 2678 5 2685
spec 2783 1 2784
mp 1665 2785 1696
mp 2692 2782 2786
mp 2335 2690 2787
mp 1666 1696 2788
intro 2789
imp 1642 1532
imp 2791 89
imp 2792 89
all 2793
imp 2794 89
imp 1538 1654
imp 1608 2796
imp 2797 89
imp 2795 2798
imp 2799 89
imp 2800 89
imp 1530 2801
imp 2802 89
imp 2803 89
imp 1627 2804
imp 2805 89
imp 1529 1302
imp 2374 1532
imp 2808 89
imp 2809 89
all 2810
imp 2811 89
imp 1538 2035
imp 1989 2813
imp 2814 89
imp 2812 2815
imp 2816 89
imp 2817 89
imp 2807 2818
imp 2819 89
imp 2820 89
imp 2598 2821
imp 2822 89
imp 2823 1302
imp 2135 1532
imp 2825 89
imp 2826 89
all 2827
imp 2828 89
imp 1538 2147
imp 2101 2830
imp 2831 89
imp 2829 2832
imp 2833 89
imp 2834 89
imp 1530 2835
imp 2836 89
imp 2837 89
imp 2120 2838
imp 2839 89
imp 2840 288
all 2841
spec 1552 353 1696
spec 2842 5 2843
spec 2824 1 2844
imp 196 1302
= 1447 5
imp 2847 89
imp 2374 2848
imp 2849 89
imp 2850 89
all 2851
imp 2852 89
= 1991 17
imp 2854 89
all 2855
imp 2856 89
imp 2857 89
imp 197 2858
imp 1989 2859
imp 2860 89
imp 2853 2861
imp 2862 89
imp 2863 89
imp 2846 2864
imp 2865 89
imp 2866 89
imp 2598 2867
imp 2868 89
subst 2869 132 0 1696 1696
mp 2806 2845 2870
refl 5
law 2872
subst 248 5 0 2871 2873
imp 1529 290
= 1127 0
imp 2876 89
imp 1597 2877
imp 2878 89
imp 2879 89
all 2880
imp 2881 89
imp 1538 1615
imp 1608 2883
imp 2884 89
imp 2882 2885
imp 2886 89
imp 2887 89
imp 2875 2888
imp 2889 89
imp 2890 89
imp 1564 2891
imp 2892 89
imp 1529 1565
imp 1978 1532
imp 2895 89
imp 2896 89
all 2897
imp 2898 89
imp 2899 2815
imp 2900 89
imp 2901 89
imp 2894 2902
imp 2903 89
imp 2904 89
imp 1924 2905
imp 2906 89
imp 2907 1565
spec 2842 117 2843
spec 2908 17 2909
imp 196 1565
* 1 132
= 2912 5
imp 2913 89
imp 1978 2914
imp 2915 89
imp 2916 89
all 2917
imp 2918 89
= 1991 132
imp 2920 89
all 2921
imp 2922 89
imp 2923 89
imp 197 2924
imp 1989 2925
imp 2926 89
imp 2919 2927
imp 2928 89
imp 2929 89
imp 2911 2930
imp 2931 89
imp 2932 89
imp 1924 2933
imp 2934 89
subst 2935 132 0 1696 1696
mp 2893 2910 2936
subst 2344 0 5 2874 2937
mp 1666 1696 2938
intro 2939
mp 1609 2790 2940
intro 2941
dne 2942
mp 1666 1696 2943
intro 2944
imp 2612 2598
imp 2158 2120
all 2947
imp 2631 2227
all 2949
all 2950
spec 1557 353 1696
spec 2951 132 2952
spec 2948 5 2953
spec 2946 1 2954
mp 1665 2955 1696
mp 1563 2956 1696
subst 248 5 0 2957 2873
imp 2673 1924
spec 2948 117 2953
spec 2959 17 2960
mp 1626 2961 1696
mp 1563 2962 1696
subst 2344 0 5 2958 2963
mp 1666 1696 2964
intro 2965
mp 2331 2945 2966
intro 2967
dne 2968
intro 2969
intro 2970
gen 2971
gen 2972
gen 2973
gen 2974
gen 2975
gen 2976
mp 1674 2330 2977
intro 2978
mp 1481 1696 1696
intro 2980
mp 1501 1696 1696
intro 2982
intro 2983
mp 1503 1696 2984
intro 2985
dne 2986
mp 1501 2981 2987
intro 2988
mp 1489 1696 1696
intro 2990
intro 2991
mp 1503 1696 2992
intro 2993
dne 2994
mp 1489 2989 2995
intro 2996
mp 1504 1696 1696
intro 2998
intro 2999
mp 1506 1696 3000
intro 3001
dne 3002
mp 1504 2997 3003
intro 3004
mp 1483 1696 1696
intro 3006
intro 3007
mp 1506 1696 3008
intro 3009
dne 3010
mp 1483 3005 3011
intro 3012
mp 1507 1696 1696
intro 3014
intro 3015
mp 1509 1696 3016
intro 3017
dne 3018
mp 1507 3013 3019
intro 3020
mp 1482 1696 1696
intro 3022
intro 3023
mp 1509 1696 3024
intro 3025
dne 3026
mp 1482 3021 3027
intro 3028
mp 1510 3029 1696
intro 3030
intro 3031
gen 3032
gen 3033
gen 3034
gen 3035
mp 1558 2979 3036
intro 3037
mp 1529 1696 2277
intro 3039
mp 1540 1696 1696
intro 3041
intro 3042
mp 1542 1696 3043
intro 3044
dne 3045
mp 1540 3040 3046
intro 3047
mp 1537 1696 1696
intro 3049
intro 3050
mp 1542 1696 3051
intro 3052
dne 3053
mp 1537 3048 3054
intro 3055
mp 1543 1696 1696
intro 3057
intro 3058
mp 1545 1696 3059
intro 3060
dne 3061
mp 1543 3056 3062
intro 3063
mp 1530 1696 1696
intro 3065
intro 3066
mp 1545 1696 3067
intro 3068
dne 3069
mp 1530 3064 3070
intro 3071
mp 1546 1696 1696
intro 3073
intro 3074
mp 1548 1696 3075
intro 3076
dne 3077
mp 1546 3072 3078
intro 3079
mp 289 1696 1696
intro 3081
intro 3082
mp 1548 1696 3083
intro 3084
dne 3085
mp 289 3080 3086
intro 3087
mp 1549 3088 1696
intro 3089
gen 3090
gen 3091
gen 3092
mp 1553 3038 3093
intro 3094
spec 714 5 1696
imp 1446 1448
imp 1626 3097
= 1447 731
imp 3099 89
imp 1978 3100
imp 3101 89
imp 3102 89
all 3103
imp 3104 89
imp 1990 2858
imp 1989 3106
imp 3107 89
imp 3105 3108
imp 3109 89
imp 3110 89
imp 1926 3111
imp 3112 89
imp 3113 89
imp 1924 3114
imp 3115 89
imp 1597 1643
imp 3116 3117
all 3118
imp 2056 1302
imp 2058 1302
imp 1249 2076
all 3122
all 3123
imp 3124 1435
imp 3125 89
imp 3126 89
imp 306 3127
imp 3128 89
imp 3129 89
all 3130
imp 3131 89
imp 3132 89
all 3133
imp 3134 89
= 1447 307
imp 3136 89
imp 3135 3137
imp 3138 89
imp 3139 89
all 3140
imp 3141 89
= 2103 17
imp 3143 89
all 3144
imp 3145 89
imp 3146 89
imp 2102 3147
imp 2101 3148
imp 3149 89
imp 3142 3150
imp 3151 89
imp 3152 89
imp 3121 3153
imp 3154 89
imp 3155 89
imp 3120 3156
imp 3157 89
imp 2023 2024
imp 3158 3159
all 3160
all 3161
imp 2168 1302
imp 1249 2186
all 3164
all 3165
imp 3166 1435
imp 3167 89
imp 3168 89
imp 306 3169
imp 3170 89
imp 3171 89
all 3172
imp 3173 89
imp 3174 89
all 3175
imp 3176 89
imp 3177 1449
imp 3178 89
imp 3179 89
all 3180
imp 3181 89
= 2210 17
imp 3183 89
all 3184
imp 3185 89
imp 3186 89
imp 393 3187
imp 2209 3188
imp 3189 89
imp 3182 3190
imp 3191 89
imp 3192 89
imp 1419 3193
imp 3194 89
imp 3195 89
imp 3163 3196
imp 3197 89
imp 2135 1349
imp 3198 3199
all 3200
all 3201
all 3202
spec 1476 132 1696
spec 3203 117 3204
spec 3162 17 3205
spec 3119 5 3206
spec 3098 1 3207
mp 1470 3208 1696
mp 1293 3209 1696
mp 1349 3096 3210
intro 3211
intro 3212
gen 3213
intro 3214
gen 3215
gen 3216
gen 3217
gen 3218
mp 1528 3095 3219
intro 3220
mp 1493 1696 1696
mp 1303 3222 1696
intro 3223
mp 1501 3224 2987
intro 3225
mp 1489 3226 2995
intro 3227
mp 1504 3228 3003
intro 3229
mp 1483 3230 3011
intro 3231
mp 1507 3232 3019
intro 3233
mp 1482 3234 3027
intro 3235
mp 1510 3236 1696
intro 3237
intro 3238
intro 3239
gen 3240
gen 3241
gen 3242
gen 3243
mp 1521 3221 3244
intro 3245
intro 3210
gen 3247
intro 3248
gen 3249
gen 3250
gen 3251
gen 3252
mp 1516 3246 3253
intro 3254
* 5 17
= 3256 132
imp 1422 1268
imp 3258 89
imp 3259 89
imp 306 3260
imp 3261 89
imp 3262 89
all 3263
imp 3264 89
imp 3265 89
all 3266
imp 3267 89
= 780 1367
imp 3269 89
all 3270
imp 3271 89
+ 1372 132
= 17 3273
imp 3274 89
all 3275
imp 3276 89
imp 3277 89
imp 3272 3278
imp 3279 89
imp 3280 89
imp 1586 3281
imp 3282 89
imp 3283 89
imp 306 3284
imp 3285 89
imp 3286 89
all 3287
imp 3288 89
imp 3289 89
all 3290
imp 3291 89
imp 1597 109
imp 3292 3293
= 780 1953
imp 3295 89
all 3296
imp 3297 89
+ 1958 132
= 17 3299
imp 3300 89
all 3301
imp 3302 89
imp 3303 89
imp 3298 3304
imp 3305 89
imp 3306 89
imp 1950 3307
imp 3308 89
imp 3309 89
imp 306 3310
imp 3311 89
imp 3312 89
all 3313
imp 3314 89
imp 3315 89
all 3316
imp 3317 89
imp 1978 109
imp 3318 3319
all 3320
imp 2124 1151
imp 3322 89
imp 3323 89
imp 306 3324
imp 3325 89
imp 3326 89
all 3327
imp 3328 89
imp 3329 89
all 3330
imp 3331 89
imp 2135 109
imp 3332 3333
all 3334
all 3335
spec 1167 353 1696
spec 3336 117 3337
spec 3321 1 3338
spec 3294 5 3339
mp 1446 3340 1696
mp 3268 3341 1696
subst 1598 1 5 3342 1696
intro 3343
mp 1448 1696 1696
intro 3345
intro 3346
mp 1450 1696 3347
intro 3348
dne 3349
mp 1448 3344 3350
intro 3351
mp 1446 1696 1696
intro 3353
intro 3354
mp 1450 1696 3355
intro 3356
dne 3357
mp 1446 3352 3358
intro 3359
mp 1451 3360 1696
mp 3257 1696 3361
intro 3362
gen 3363
mp 1453 1696 3364
intro 3365
dne 3366
intro 3367
mp 1461 1696 1696
intro 3369
intro 3370
mp 1463 1696 3371
intro 3372
dne 3373
mp 1461 3368 3374
intro 3375
mp 1454 1696 1696
intro 3377
intro 3378
mp 1463 1696 3379
intro 3380
dne 3381
mp 1454 3376 3382
intro 3383
mp 1464 1696 1696
intro 3385
intro 3386
mp 1466 1696 3387
intro 3388
dne 3389
mp 1464 3384 3390
intro 3391
mp 1419 1696 1696
intro 3393
intro 3394
mp 1466 1696 3395
intro 3396
dne 3397
mp 1419 3392 3398
intro 3399
mp 1467 1696 1696
intro 3401
intro 3402
mp 1469 1696 3403
intro 3404
dne 3405
mp 1467 3400 3406
intro 3407
mp 1418 1696 1696
intro 3409
intro 3410
mp 1469 1696 3411
intro 3412
dne 3413
mp 1418 3408 3414
intro 3415
mp 1470 3416 1696
intro 3417
intro 3418
gen 3419
gen 3420
gen 3421
gen 3422
gen 3423
mp 1477 3255 3424
intro 3425
imp 1348 89
all 3427
imp 899 1583
all 3429
all 3430
imp 3431 992
imp 3432 89
imp 3433 89
imp 306 3434
imp 3435 89
imp 3436 89
all 3437
imp 3438 89
imp 3439 89
all 3440
imp 3441 89
imp 3442 89
all 3443
imp 3444 89
spec 1050 132 1696
spec 3445 5 3446
imp 1930 1583
all 3448
all 3449
imp 3450 1967
imp 3451 89
imp 3452 89
imp 306 3453
imp 3454 89
imp 3455 89
all 3456
imp 3457 89
imp 3458 89
all 3459
imp 3460 89
imp 3461 89
all 3462
imp 899 1947
all 3464
all 3465
imp 3466 992
imp 3467 89
imp 3468 89
imp 306 3469
imp 3470 89
imp 3471 89
all 3472
imp 3473 89
imp 3474 89
all 3475
imp 3476 89
imp 3477 89
all 3478
imp 3479 89
spec 1050 353 1696
spec 3480 132 3481
* 17 307
* 3483 1
= 3484 353
imp 3485 89
all 3486
imp 3487 89
* 17 117
= 3484 3489
imp 3490 89
all 3491
imp 3492 89
imp 288 89
* 117 327
* 3495 1
= 3496 153
imp 3497 89
all 3498
imp 3499 89
imp 3500 2146
imp 1303 3501
* 151 1
* 132 5
= 3503 3504
imp 3505 89
all 3506
imp 3507 89
imp 3508 273
imp 393 3509
all 3510
spec 1312 5 1696
spec 3511 731 3512
spec 3502 17 3513
= 353 1
subst 248 5 0 1696 2873
spec 49 17 1696
subst 2876 0 5 3516 3517
= 1 3489
refl 3256
law 3520
subst 3519 3256 132 1696 3521
subst 3515 3256 0 3518 3522
mp 1565 1696 3523
intro 3524
mp 3494 3514 3525
= 3496 5
imp 3527 89
all 3528
imp 3529 89
subst 3530 132 3256 3522 1696
mp 3493 3526 3531
mp 1995 1696 3532
intro 3533
= 3484 5
imp 3535 89
all 3536
imp 3537 89
= 3496 17
imp 3539 89
all 3540
imp 3541 89
imp 273 3530
imp 3542 3543
* 132 938
* 3545 1
= 3546 17
imp 3547 89
all 3548
imp 3549 89
= 3546 5
imp 3551 89
all 3552
imp 3553 89
imp 273 3554
imp 3550 3555
all 3556
spec 1055 1057 1696
spec 3557 1 3558
spec 3544 132 3559
= 174 1951
imp 3561 89
all 3562
imp 3563 89
imp 3564 1583
all 3565
all 3566
s 3545
+ 3568 1
s 1004
* 3570 5
s 3571
= 3569 3572
imp 3573 89
all 3574
imp 3575 89
* 1 3572
+ 3577 3545
= 17 3578
imp 3579 89
all 3580
imp 3581 89
imp 3582 89
imp 3576 3583
imp 3584 89
imp 3585 89
imp 3567 3586
imp 3587 89
imp 3588 89
imp 306 3589
imp 3590 89
imp 3591 89
all 3592
imp 3593 89
imp 3594 89
all 3595
imp 3596 89
= 780 731
imp 3598 89
all 3599
imp 3600 89
+ 354 1
= 3602 307
imp 3603 89
all 3604
imp 3605 89
= 174 2405
imp 3607 89
all 3608
imp 3609 89
imp 3610 1947
all 3611
all 3612
* 353 1318
s 3614
+ 3615 1
s 1365
* 3617 5
s 3618
= 3616 3619
imp 3620 89
all 3621
imp 3622 89
* 1 3619
+ 3624 3614
= 17 3625
imp 3626 89
all 3627
imp 3628 89
imp 3629 89
imp 3623 3630
imp 3631 89
imp 3632 89
imp 3613 3633
imp 3634 89
imp 3635 89
imp 306 3636
imp 3637 89
imp 3638 89
all 3639
imp 3640 89
imp 3641 89
all 3642
imp 3643 89
imp 2401 1947
all 3645
all 3646
imp 3647 2421
imp 3648 89
imp 3649 89
imp 306 3650
imp 3651 89
imp 3652 89
all 3653
imp 3654 89
imp 3655 89
all 3656
imp 3657 89
imp 3658 3530
imp 3644 3659
imp 3606 3660
+ 1004 1
= 3662 327
imp 3663 89
all 3664
imp 3665 89
= 174 2462
imp 3667 89
all 3668
imp 3669 89
imp 3670 2076
all 3671
all 3672
s 1951
* 3674 5
s 3675
= 780 3676
imp 3677 89
all 3678
imp 3679 89
* 1 3676
+ 3681 132
= 17 3682
imp 3683 89
all 3684
imp 3685 89
imp 3686 89
imp 3680 3687
imp 3688 89
imp 3689 89
imp 3673 3690
imp 3691 89
imp 3692 89
imp 306 3693
imp 3694 89
imp 3695 89
all 3696
imp 3697 89
imp 3698 89
all 3699
imp 3700 89
imp 2458 2076
all 3702
all 3703
imp 3704 2478
imp 3705 89
imp 3706 89
imp 306 3707
imp 3708 89
imp 3709 89
all 3710
imp 3711 89
imp 3712 89
all 3713
imp 3714 89
imp 3715 273
imp 3701 3716
imp 3666 3717
all 3718
+ 1365 1
= 3720 117
imp 3721 89
all 3722
imp 3723 89
s 1567
= 174 3725
imp 3726 89
all 3727
imp 3728 89
imp 3729 2186
all 3730
all 3731
s 2405
* 3733 5
s 3734
= 780 3735
imp 3736 89
all 3737
imp 3738 89
* 1 3735
+ 3740 132
= 17 3741
imp 3742 89
all 3743
imp 3744 89
imp 3745 89
imp 3739 3746
imp 3747 89
imp 3748 89
imp 3732 3749
imp 3750 89
imp 3751 89
imp 306 3752
imp 3753 89
imp 3754 89
all 3755
imp 3756 89
imp 3757 89
all 3758
imp 3759 89
imp 2241 273
imp 3760 3761
imp 3724 3762
all 3763
all 3764
imp 1249 2527
all 3766
all 3767
imp 3768 1268
imp 3769 89
imp 3770 89
imp 306 3771
imp 3772 89
imp 3773 89
all 3774
imp 3775 89
imp 3776 89
all 3777
imp 3778 89
imp 2541 273
imp 3779 3780
imp 137 3781
all 3782
all 3783
all 3784
spec 1300 731 1696
spec 3785 351 3786
spec 3765 353 3787
spec 3719 1057 3788
spec 3661 1 3789
= 1559 132
imp 3791 89
all 3792
imp 3793 89
imp 3794 89
spec 2592 117 2593
mp 3795 3796 1696
mp 3601 3790 3797
imp 1249 1583
all 3799
all 3800
imp 3801 1268
imp 3802 89
imp 3803 89
imp 306 3804
imp 3805 89
imp 3806 89
all 3807
imp 3808 89
imp 3809 89
all 3810
imp 3811 89
imp 1361 1947
all 3813
all 3814
imp 3815 1381
imp 3816 89
imp 3817 89
imp 306 3818
imp 3819 89
imp 3820 89
all 3821
imp 3822 89
imp 3823 89
all 3824
imp 3825 89
* 117 1318
s 3827
+ 3828 1
= 3829 3619
imp 3830 89
all 3831
imp 3832 89
+ 3624 3827
= 17 3834
imp 3835 89
all 3836
imp 3837 89
imp 3838 89
imp 3833 3839
imp 3840 89
imp 3841 89
imp 3613 3842
imp 3843 89
imp 3844 89
imp 306 3845
imp 3846 89
imp 3847 89
all 3848
imp 3849 89
imp 3850 89
all 3851
imp 3852 89
imp 3826 3853
imp 899 2076
all 3855
all 3856
imp 3857 992
imp 3858 89
imp 3859 89
imp 306 3860
imp 3861 89
imp 3862 89
all 3863
imp 3864 89
imp 3865 89
all 3866
imp 3867 89
imp 1008 2076
all 3869
all 3870
* 117 1567
s 3872
+ 3873 1
= 3874 1017
imp 3875 89
all 3876
imp 3877 89
+ 1022 3872
= 17 3879
imp 3880 89
all 3881
imp 3882 89
imp 3883 89
imp 3878 3884
imp 3885 89
imp 3886 89
imp 3871 3887
imp 3888 89
imp 3889 89
imp 306 3890
imp 3891 89
imp 3892 89
all 3893
imp 3894 89
imp 3895 89
all 3896
imp 3897 89
imp 3868 3898
all 3899
spec 1045 731 1696
spec 3900 117 3901
spec 3854 5 3902
mp 3812 3903 1696
mp 3597 3798 3904
mp 3461 3905 1696
mp 3538 3560 3906
imp 3658 2352
spec 3908 1 1696
mp 3461 3909 1696
mp 591 3907 3910
mp 3488 3534 3911
intro 3912
imp 3826 1598
spec 3914 5 1696
mp 3812 3915 1696
mp 3257 3913 3916
mp 89 1696 3917
intro 3918
gen 3919
mp 3463 3482 3920
intro 3921
dne 3922
mp 89 1696 3923
intro 3924
gen 3925
mp 3428 3447 3926
intro 3927
dne 3928
intro 3929
dne 3930
intro 3931
mp 1399 1696 3932
imp 3801 1435
imp 3934 89
imp 3935 89
imp 306 3936
imp 3937 89
imp 3938 89
all 3939
imp 3940 89
imp 3941 89
all 3942
imp 3943 89
imp 3944 89
all 3945
spec 3480 17 3481
= 70 353
imp 3948 89
all 3949
imp 3950 89
= 1494 17
imp 3952 89
all 3953
imp 3954 89
imp 273 1498
imp 3955 3956
all 3957
spec 1055 5 1696
spec 3958 1 3959
spec 1053 132 3960
imp 3450 3307
imp 3962 89
imp 3963 89
imp 306 3964
imp 3965 89
imp 3966 89
all 3967
imp 3968 89
imp 3969 89
all 3970
imp 3971 89
= 1919 353
imp 3973 89
all 3974
imp 3975 89
= 3602 2407
imp 3977 89
all 3978
imp 3979 89
+ 2412 353
= 17 3981
imp 3982 89
all 3983
imp 3984 89
imp 3985 89
imp 3980 3986
imp 3987 89
imp 3988 89
imp 3647 3989
imp 3990 89
imp 3991 89
imp 306 3992
imp 3993 89
imp 3994 89
all 3995
imp 3996 89
imp 3997 89
all 3998
imp 3999 89
imp 3826 398
imp 4000 4001
imp 3976 4002
= 2052 731
imp 4004 89
all 4005
imp 4006 89
= 780 2464
imp 4008 89
all 4009
imp 4010 89
+ 2469 132
= 17 4012
imp 4013 89
all 4014
imp 4015 89
imp 4016 89
imp 4011 4017
imp 4018 89
imp 4019 89
imp 3704 4020
imp 4021 89
imp 4022 89
imp 306 4023
imp 4024 89
imp 4025 89
all 4026
imp 4027 89
imp 4028 89
all 4029
imp 4030 89
imp 1930 2076
all 4032
all 4033
imp 4034 1967
imp 4035 89
imp 4036 89
imp 306 4037
imp 4038 89
imp 4039 89
all 4040
imp 4041 89
imp 4042 89
all 4043
imp 4044 89
imp 4045 273
imp 4031 4046
imp 4007 4047
all 4048
= 2164 117
imp 4050 89
all 4051
imp 4052 89
= 174 2060
imp 4054 89
all 4055
imp 4056 89
imp 4057 2186
all 4058
all 4059
* 3725 5
s 4061
= 780 4062
imp 4063 89
all 4064
imp 4065 89
* 1 4062
+ 4067 132
= 17 4068
imp 4069 89
all 4070
imp 4071 89
imp 4072 89
imp 4066 4073
imp 4074 89
imp 4075 89
imp 4060 4076
imp 4077 89
imp 4078 89
imp 306 4079
imp 4080 89
imp 4081 89
all 4082
imp 4083 89
imp 4084 89
all 4085
imp 4086 89
imp 4087 3761
imp 4053 4088
all 4089
all 4090
spec 3785 353 3786
spec 4091 117 4092
spec 4049 5 4093
spec 4003 1 4094
mp 3794 4095 1696
mp 3972 4096 1696
mp 3944 4097 1696
mp 273 3961 4098
spec 589 17 1696
spec 3914 1 1696
mp 3944 4101 1696
mp 1448 4100 4102
intro 4103
mp 591 4099 4104
mp 3951 1696 4105
intro 4106
gen 4107
mp 3946 3947 4108
intro 4109
dne 4110
intro 4111
gen 4112
intro 4113
mp 1400 3933 4114
intro 4115
intro 4116
intro 4117
intro 4118
intro 4119
gen 4120
gen 4121
gen 4122
gen 4123
gen 4124
mp 1412 3426 4125
intro 4126
spec 484 1 1696
= 132 198
imp 4129 89
all 4130
spec 203 117 1696
mp 393 4132 1696
= 153 17
* 153 198
= 4135 225
* 151 198
* 117 198
= 4137 4138
= 151 117
imp 4139 4140
* 1207 198
= 4142 226
= 1207 5
imp 4143 4144
all 4145
spec 234 153 1696
spec 4146 17 4147
spec 4141 1 4148
= 3503 394
* 151 353
= 4151 1
* 132 117
* 4153 5
* 17 132
* 353 132
* 4156 17
= 4157 1
* 1 353
= 1352 4159
spec 66 132 1696
spec 4160 17 4161
subst 4158 151 4155 4162 1696
* 117 132
* 5 4164
= 1 4157
* 4164 5
* 132 353
* 4168 17
= 4169 1
* 5 132
* 117 4171
* 17 353
* 132 4173
= 4174 1
* 5 117
* 4176 132
* 4155 1
* 17 1494
= 4178 4179
* 153 1
* 117 59
= 4181 4182
all 4183
spec 86 5 1696
spec 4184 117 4185
spec 4180 132 4186
* 153 132
= 4151 4159
= 1494 2912
spec 66 117 1696
spec 4190 5 4191
refl 4188
law 4193
subst 4189 153 4176 4192 4194
= 1 4151
* 132 70
= 3503 4197
* 353 5
* 4199 1
* 353 59
= 4200 4201
all 4202
spec 86 117 1696
spec 4203 5 4204
spec 4198 132 4205
subst 4196 4188 4172 4206 4194
subst 4175 4188 4177 4195 4207
subst 4175 4177 4165 4187 4208
* 117 3504
* 353 17
* 132 4211
= 4212 1494
spec 4160 5 4161
refl 4210
law 4215
subst 4213 3504 4171 4214 4216
* 4168 1
* 132 1352
= 4218 4219
spec 4203 132 4204
spec 4220 5 4221
subst 4170 4210 4172 4217 4222
subst 4170 4172 4165 4209 4223
= 4157 1447
spec 4160 117 4161
refl 4154
law 4227
subst 4225 4153 4164 4226 4228
subst 4158 4167 4165 4224 4229
subst 4166 4154 4165 4230 4228
subst 4152 4177 4165 4187 4195
subst 4152 4165 4154 4231 4232
subst 4152 4154 4155 4163 4233
subst 4150 132 198 1696 4234
mp 4136 4149 4235
mp 4134 1696 4236
intro 4237
gen 4238
mp 4131 4133 4239
intro 4240
dne 4241
mp 270 4128 4242
intro 4243
mp 486 1696 4244
intro 4245
gen 4246
mp 1307 1696 4247
intro 4248
dne 4249
intro 4250
intro 4251
gen 4252
gen 4253
gen 4254
mp 1313 4127 4255
intro 4256
spec 3480 1 3481
= 3602 1367
imp 4259 89
all 4260
imp 4261 89
+ 1372 353
= 17 4263
imp 4264 89
all 4265
imp 4266 89
imp 4267 89
imp 4262 4268
imp 4269 89
imp 4270 89
imp 1586 4271
imp 4272 89
imp 4273 89
imp 306 4274
imp 4275 89
imp 4276 89
all 4277
imp 4278 89
imp 4279 89
all 4280
imp 4281 89
* 731 117
s 4283
+ 4284 1
= 4285 1367
imp 4286 89
all 4287
imp 4288 89
+ 1372 4283
= 17 4290
imp 4291 89
all 4292
imp 4293 89
imp 4294 89
imp 4289 4295
imp 4296 89
imp 4297 89
imp 1586 4298
imp 4299 89
imp 4300 89
imp 306 4301
imp 4302 89
imp 4303 89
all 4304
imp 4305 89
imp 4306 89
all 4307
imp 4308 89
* 307 132
s 4310
+ 4311 1
= 4312 1953
imp 4313 89
all 4314
imp 4315 89
+ 1958 4310
= 17 4317
imp 4318 89
all 4319
imp 4320 89
imp 4321 89
imp 4316 4322
imp 4323 89
imp 4324 89
imp 1950 4325
imp 4326 89
imp 4327 89
imp 306 4328
imp 4329 89
imp 4330 89
all 4331
imp 4332 89
imp 4333 89
all 4334
imp 4335 89
= 3504 1
imp 1978 4337
imp 4336 4338
= 780 2407
imp 4340 89
all 4341
imp 4342 89
+ 2412 132
= 17 4344
imp 4345 89
all 4346
imp 4347 89
imp 4348 89
imp 4343 4349
imp 4350 89
imp 4351 89
imp 2404 4352
imp 4353 89
imp 4354 89
imp 306 4355
imp 4356 89
imp 4357 89
all 4358
imp 4359 89
imp 4360 89
all 4361
imp 4362 89
imp 2432 109
imp 4363 4364
all 4365
imp 2230 1151
imp 4367 89
imp 4368 89
imp 306 4369
imp 4370 89
imp 4371 89
all 4372
imp 4373 89
imp 4374 89
all 4375
imp 4376 89
imp 2241 109
imp 4377 4378
all 4379
all 4380
spec 1167 731 1696
spec 4381 132 4382
spec 4366 394 4383
spec 4339 17 4384
imp 730 1947
all 4386
all 4387
* 351 5
s 4389
= 4312 4390
imp 4391 89
all 4392
imp 4393 89
* 1 4390
+ 4395 4310
= 17 4396
imp 4397 89
all 4398
imp 4399 89
imp 4400 89
imp 4394 4401
imp 4402 89
imp 4403 89
imp 4388 4404
imp 4405 89
imp 4406 89
imp 306 4407
imp 4408 89
imp 4409 89
all 4410
imp 4411 89
imp 4412 89
all 4413
imp 4414 89
+ 1567 307
= 174 4416
imp 4417 89
all 4418
imp 4419 89
imp 4420 1947
all 4421
all 4422
* 307 117
s 4424
+ 4425 1
+ 938 353
s 4427
* 4428 5
s 4429
= 4426 4430
imp 4431 89
all 4432
imp 4433 89
* 1 4430
+ 4435 4424
= 17 4436
imp 4437 89
all 4438
imp 4439 89
imp 4440 89
imp 4434 4441
imp 4442 89
imp 4443 89
imp 4423 4444
imp 4445 89
imp 4446 89
imp 306 4447
imp 4448 89
imp 4449 89
all 4450
imp 4451 89
imp 4452 89
all 4453
imp 4454 89
imp 2023 4455
+ 1931 731
= 174 4457
imp 4458 89
all 4459
imp 4460 89
imp 4461 2076
all 4462
all 4463
* 327 117
s 4465
+ 4466 1
+ 1318 132
s 4468
* 4469 5
s 4470
= 4467 4471
imp 4472 89
all 4473
imp 4474 89
* 1 4471
+ 4476 4465
= 17 4477
imp 4478 89
all 4479
imp 4480 89
imp 4481 89
imp 4475 4482
imp 4483 89
imp 4484 89
imp 4464 4485
imp 4486 89
imp 4487 89
imp 306 4488
imp 4489 89
imp 4490 89
all 4491
imp 4492 89
imp 4493 89
all 4494
imp 4495 89
imp 3868 4496
all 4497
= 3662 1953
imp 4499 89
all 4500
imp 4501 89
+ 1958 731
= 17 4503
imp 4504 89
all 4505
imp 4506 89
imp 4507 89
imp 4502 4508
imp 4509 89
imp 4510 89
imp 3450 4511
imp 4512 89
imp 4513 89
imp 306 4514
imp 4515 89
imp 4516 89
all 4517
imp 4518 89
imp 4519 89
all 4520
imp 4521 89
imp 899 2186
all 4523
all 4524
imp 4525 992
imp 4526 89
imp 4527 89
imp 306 4528
imp 4529 89
imp 4530 89
all 4531
imp 4532 89
imp 4533 89
all 4534
imp 4535 89
+ 2060 731
= 174 4537
imp 4538 89
all 4539
imp 4540 89
imp 4541 2186
all 4542
all 4543
+ 1567 132
s 4545
* 4546 5
s 4547
= 1209 4548
imp 4549 89
all 4550
imp 4551 89
* 1 4548
+ 4553 1207
= 17 4554
imp 4555 89
all 4556
imp 4557 89
imp 4558 89
imp 4552 4559
imp 4560 89
imp 4561 89
imp 4544 4562
imp 4563 89
imp 4564 89
imp 306 4565
imp 4566 89
imp 4567 89
all 4568
imp 4569 89
imp 4570 89
all 4571
imp 4572 89
imp 4536 4573
all 4574
all 4575
imp 3658 4576
imp 899 2527
all 4578
all 4579
imp 4580 992
imp 4581 89
imp 4582 89
imp 306 4583
imp 4584 89
imp 4585 89
all 4586
imp 4587 89
imp 4588 89
all 4589
imp 4590 89
imp 1203 2527
all 4592
all 4593
imp 4594 1227
imp 4595 89
imp 4596 89
imp 306 4597
imp 4598 89
imp 4599 89
all 4600
imp 4601 89
imp 4602 89
all 4603
imp 4604 89
imp 4591 4605
all 4606
all 4607
imp 3868 4608
all 4609
spec 1244 731 1696
spec 4610 353 4611
spec 4577 117 4612
mp 4522 4613 1696
spec 4498 5 4614
spec 4456 1 4615
mp 3442 4616 1696
subst 4415 694 132 1696 4617
mp 4309 4385 4618
mp 4282 4619 1696
= 394 394
= 1494 3504
imp 4622 89
spec 4623 1 1696
refl 394
law 4625
mp 4621 4624 4626
intro 4627
subst 1356 394 17 4620 4628
mp 1872 1696 4629
intro 4630
gen 4631
mp 3444 4258 4632
intro 4633
dne 4634
mp 486 1696 4635
intro 4636
gen 4637
mp 136 1696 4638
intro 4639
dne 4640
intro 4641
intro 4642
intro 4643
gen 4644
gen 4645
gen 4646
gen 4647
gen 4648
mp 1301 4257 4649
intro 4650
imp 1008 1184
all 4652
all 4653
imp 4654 1115
imp 4655 89
imp 4656 89
imp 306 4657
imp 4658 89
imp 4659 89
all 4660
imp 4661 89
imp 4662 89
all 4663
imp 4664 89
+ 327 1004
= 174 4666
imp 4667 89
all 4668
imp 4669 89
imp 4670 1184
all 4671
all 4672
+ 731 779
s 4674
* 4675 5
s 4676
= 1209 4677
imp 4678 89
all 4679
imp 4680 89
* 1 4677
+ 4682 1207
= 17 4683
imp 4684 89
all 4685
imp 4686 89
imp 4687 89
imp 4681 4688
imp 4689 89
imp 4690 89
imp 4673 4691
imp 4692 89
imp 4693 89
imp 306 4694
imp 4695 89
imp 4696 89
all 4697
imp 4698 89
imp 4699 89
all 4700
imp 4701 89
imp 4665 4702
all 4703
imp 1240 4704
all 4705
imp 2283 1088
imp 4707 89
imp 4708 89
imp 306 4709
imp 4710 89
imp 4711 89
all 4712
imp 4713 89
imp 4714 89
all 4715
imp 4716 89
+ 307 0
= 174 4718
imp 4719 89
all 4720
imp 4721 89
imp 4722 347
all 4723
all 4724
s 4153
+ 4726 1
+ 353 0
s 4728
* 4729 5
s 4730
= 4727 4731
imp 4732 89
all 4733
imp 4734 89
* 1 4731
+ 4736 4153
= 17 4737
imp 4738 89
all 4739
imp 4740 89
imp 4741 89
imp 4735 4742
imp 4743 89
imp 4744 89
imp 4725 4745
imp 4746 89
imp 4747 89
imp 306 4748
imp 4749 89
imp 4750 89
all 4751
imp 4752 89
imp 4753 89
all 4754
imp 4755 89
imp 4717 4756
all 4757
ind 1240
+ 327 0
= 174 4760
imp 4761 89
all 4762
imp 4763 89
imp 4764 1184
all 4765
all 4766
+ 731 0
s 4768
* 4769 5
s 4770
= 352 4771
imp 4772 89
all 4773
imp 4774 89
* 1 4771
+ 4776 117
= 17 4777
imp 4778 89
all 4779
imp 4780 89
imp 4781 89
imp 4775 4782
imp 4783 89
imp 4784 89
imp 4767 4785
imp 4786 89
imp 4787 89
imp 306 4788
imp 4789 89
imp 4790 89
all 4791
imp 4792 89
imp 4793 89
all 4794
imp 4795 89
= 1 69
= 70 17
imp 1861 246
spec 1101 117 1696
spec 4799 1 4800
mp 4717 4801 1696
subst 263 1 51 4802 1745
spec 53 5 1696
subst 4798 51 1 4803 4804
refl 59
law 4806
subst 4797 59 5 4805 4807
imp 730 1184
all 4809
all 4810
= 3602 4390
imp 4812 89
all 4813
imp 4814 89
+ 4395 353
= 17 4816
imp 4817 89
all 4818
imp 4819 89
imp 4820 89
imp 4815 4821
imp 4822 89
imp 4823 89
imp 4811 4824
imp 4825 89
imp 4826 89
imp 306 4827
imp 4828 89
imp 4829 89
all 4830
imp 4831 89
imp 4832 89
all 4833
imp 4834 89
+ 17 0
+ 117 0
= 1 4837
add0 17
law 4839
refl 4836
law 4841
subst 4838 4836 17 4840 4842
subst 4835 17 4836 4843 1696
subst 4796 5 59 4808 4844
intro 4845
gen 4846
mp 4758 4759 4847
= 5 4159
imp 4849 89
imp 1348 4850
imp 4851 89
imp 4852 89
all 4853
= 174 1365
imp 4855 89
all 4856
imp 4857 89
imp 4858 1334
all 4859
all 4860
s 354
* 4862 5
s 4863
= 352 4864
imp 4865 89
all 4866
imp 4867 89
* 1 4864
+ 4869 117
= 17 4870
imp 4871 89
all 4872
imp 4873 89
imp 4874 89
imp 4868 4875
imp 4876 89
imp 4877 89
imp 4861 4878
imp 4879 89
imp 4880 89
imp 306 4881
imp 4882 89
imp 4883 89
all 4884
imp 4885 89
imp 4886 89
all 4887
imp 4888 89
* 1 731
= 5 4890
imp 4891 89
imp 3944 4892
imp 4893 89
imp 4894 89
all 4895
imp 4896 89
imp 4889 4897
imp 1008 1583
all 4899
all 4900
imp 4901 1115
imp 4902 89
imp 4903 89
imp 306 4904
imp 4905 89
imp 4906 89
all 4907
imp 4908 89
imp 4909 89
all 4910
imp 4911 89
* 1 307
= 5 4913
imp 4914 89
imp 2023 4915
imp 4916 89
imp 4917 89
all 4918
imp 4919 89
imp 4912 4920
all 4921
spec 1137 132 1696
spec 4922 5 4923
spec 4898 1 4924
mp 4665 4925 1696
+ 938 1365
= 174 4927
imp 4928 89
all 4929
imp 4930 89
imp 4931 1334
all 4932
all 4933
* 731 132
s 4935
+ 4936 1
+ 307 354
s 4938
* 4939 5
s 4940
= 4937 4941
imp 4942 89
all 4943
imp 4944 89
* 1 4941
+ 4946 4935
= 17 4947
imp 4948 89
all 4949
imp 4950 89
imp 4951 89
imp 4945 4952
imp 4953 89
imp 4954 89
imp 4934 4955
imp 4956 89
imp 4957 89
imp 306 4958
imp 4959 89
imp 4960 89
all 4961
imp 4962 89
imp 4963 89
all 4964
imp 4965 89
+ 1318 1951
= 174 4967
imp 4968 89
all 4969
imp 4970 89
imp 4971 1583
all 4972
all 4973
s 4666
* 4975 5
s 4976
= 352 4977
imp 4978 89
all 4979
imp 4980 89
* 1 4977
+ 4982 117
= 17 4983
imp 4984 89
all 4985
imp 4986 89
imp 4987 89
imp 4981 4988
imp 4989 89
imp 4990 89
imp 4974 4991
imp 4992 89
imp 4993 89
imp 306 4994
imp 4995 89
imp 4996 89
all 4997
imp 4998 89
imp 4999 89
all 5000
imp 5001 89
* 394 353
* 3504 731
= 5004 1
* 117 4159
* 132 1057
= 5007 1494
subst 248 5 4159 1696 2873
refl 5006
law 5010
subst 5008 4159 5 5009 5011
* 1 1012
= 1 5007
= 5007 1
* 1127 353
* 4171 1
* 5 1494
= 5017 5018
spec 86 1 1696
spec 85 117 5020
spec 5019 353 5021
= 5004 4890
spec 4190 1 4191
refl 5003
law 5025
subst 5023 394 1127 5024 5026
= 1 5004
* 3504 1
* 132 59
= 5029 5030
spec 4203 1 4204
spec 5031 353 5032
subst 5028 5003 5006 5033 5026
subst 5015 5003 5016 5027 5034
subst 5015 5016 5013 5022 5035
subst 5014 5006 5013 5036 5011
subst 5005 5016 5013 5022 5027
subst 5005 5013 5006 5037 5038
subst 5005 5006 153 5012 5039
imp 730 1583
all 5041
all 5042
* 4310 938
s 5044
+ 5045 1
= 5046 4390
imp 5047 89
all 5048
imp 5049 89
+ 4395 5044
= 17 5051
imp 5052 89
all 5053
imp 5054 89
imp 5055 89
imp 5050 5056
imp 5057 89
imp 5058 89
imp 5043 5059
imp 5060 89
imp 5061 89
imp 306 5062
imp 5063 89
imp 5064 89
all 5065
imp 5066 89
imp 5067 89
all 5068
imp 5069 89
s 138
+ 132 173
+ 353 117
s 5073
= 5074 1
+ 17 132
+ 51 5076
+ 353 351
= 1 5078
= 5078 1
+ 51 17
+ 132 5081
+ 51 117
+ 353 5083
= 5084 1
+ 51 138
+ 51 5073
= 5087 461
+ 1 353
= 1413 5089
spec 15 132 1696
spec 5090 17 5091
refl 5086
law 5093
subst 5088 138 5076 5092 5094
+ 353 461
+ 51 1413
= 5096 5097
+ 731 8
+ 5 1559
= 5099 5100
all 5101
spec 34 132 1696
spec 5102 51 5103
spec 5098 17 5104
subst 5085 5086 5077 5095 5105
= 5078 1413
= 351 1
+ 17 51
+ 1 117
= 118 5110
spec 15 17 1696
spec 5111 51 5112
+ 117 51
= 1 5114
= 5114 1
s 4836
s 4837
= 5118 198
refl 5117
law 5120
subst 5119 4836 17 4840 5121
addS 17 0
law 5123
subst 5116 5117 173 5122 5124
refl 5109
law 5126
subst 5115 5109 173 5125 5127
subst 5108 5109 5081 5113 5128
refl 5072
law 5130
subst 5107 173 5081 5129 5131
subst 5080 5082 5077 5106 5132
subst 5079 5072 5077 5133 5131
+ 5076 51
+ 117 353
+ 5136 51
= 5137 1
+ 51 132
+ 17 5139
+ 117 461
+ 51 118
= 5141 5142
+ 132 8
+ 5 133
= 5144 5145
all 5146
spec 34 17 1696
spec 5147 51 5148
spec 5143 132 5149
+ 132 51
+ 17 5151
+ 353 51
+ 117 5153
= 5154 118
spec 5090 51 5091
refl 5152
law 5157
subst 5155 5151 5139 5156 5158
+ 5136 1
+ 117 1413
= 5160 5161
+ 132 5
+ 5163 1
= 5164 5144
all 5165
spec 23 17 1696
spec 5166 132 5167
spec 5162 51 5168
subst 5138 5152 5140 5159 5169
subst 5138 5140 5077 5150 5170
s 5076
= 1 5137
+ 5076 0
s 5174
+ 5136 0
s 5176
= 5177 198
add0 5076
law 5179
refl 5175
law 5181
subst 5178 5174 5076 5180 5182
addS 5076 0
law 5184
subst 5138 5175 5172 5183 5185
refl 5135
law 5187
subst 5173 5135 5172 5186 5188
= 5074 198
refl 5071
law 5191
subst 5190 138 5076 5092 5192
subst 5075 5172 5135 5189 5193
subst 5075 5135 5077 5171 5194
subst 5075 5077 5072 5134 5195
+ 938 307
= 174 5197
imp 5198 89
all 5199
imp 5200 89
imp 5201 1334
all 5202
all 5203
+ 307 353
s 5205
* 5206 5
s 5207
= 4285 5208
imp 5209 89
all 5210
imp 5211 89
* 1 5208
+ 5213 4283
= 17 5214
imp 5215 89
all 5216
imp 5217 89
imp 5218 89
imp 5212 5219
imp 5220 89
imp 5221 89
imp 5204 5222
imp 5223 89
imp 5224 89
imp 306 5225
imp 5226 89
imp 5227 89
all 5228
imp 5229 89
imp 5230 89
all 5231
imp 5232 89
+ 1318 327
= 174 5234
imp 5235 89
all 5236
imp 5237 89
imp 5238 1583
all 5239
all 5240
s 1199
* 5242 5
s 5243
= 352 5244
imp 5245 89
all 5246
imp 5247 89
* 1 5244
+ 5249 117
= 17 5250
imp 5251 89
all 5252
imp 5253 89
imp 5254 89
imp 5248 5255
imp 5256 89
imp 5257 89
imp 5241 5258
imp 5259 89
imp 5260 89
imp 306 5261
imp 5262 89
imp 5263 89
all 5264
imp 5265 89
imp 5266 89
all 5267
imp 5268 89
s 5234
= 174 5270
imp 5271 89
all 5272
imp 5273 89
imp 5274 1583
all 5275
all 5276
* 117 938
s 5278
+ 5279 1
s 5242
* 5281 5
s 5282
= 5280 5283
imp 5284 89
all 5285
imp 5286 89
* 1 5283
+ 5288 5278
= 17 5289
imp 5290 89
all 5291
imp 5292 89
imp 5293 89
imp 5287 5294
imp 5295 89
imp 5296 89
imp 5277 5297
imp 5298 89
imp 5299 89
imp 306 5300
imp 5301 89
imp 5302 89
all 5303
imp 5304 89
imp 5305 89
all 5306
imp 5307 89
imp 5269 5308
imp 1008 1947
all 5310
all 5311
= 3829 1017
imp 5313 89
all 5314
imp 5315 89
+ 1022 3827
= 17 5317
imp 5318 89
all 5319
imp 5320 89
imp 5321 89
imp 5316 5322
imp 5323 89
imp 5324 89
imp 5312 5325
imp 5326 89
imp 5327 89
imp 306 5328
imp 5329 89
imp 5330 89
all 5331
imp 5332 89
imp 5333 89
all 5334
imp 5335 89
imp 3477 5336
all 5337
spec 1045 353 1696
spec 5338 138 5339
spec 5309 394 5340
= 4426 5244
imp 5342 89
all 5343
imp 5344 89
+ 5249 4424
= 17 5346
imp 5347 89
all 5348
imp 5349 89
imp 5350 89
imp 5345 5351
imp 5352 89
imp 5353 89
imp 5241 5354
imp 5355 89
imp 5356 89
imp 306 5357
imp 5358 89
imp 5359 89
all 5360
imp 5361 89
imp 5362 89
all 5363
imp 5364 89
imp 3944 5365
spec 5366 1 1696
mp 1348 5367 1696
mp 5233 5341 5368
subst 5070 5071 5072 5196 5369
subst 5002 5003 153 5040 5370
intro 5371
mp 4849 1696 1696
intro 5373
intro 5374
mp 4851 1696 5375
intro 5376
dne 5377
mp 4849 5372 5378
intro 5379
mp 1348 1696 1696
intro 5381
intro 5382
mp 4851 1696 5383
intro 5384
dne 5385
mp 1348 5380 5386
intro 5387
mp 4852 5388 1696
mp 4966 1696 5389
intro 5390
gen 5391
mp 4854 4926 5392
intro 5393
dne 5394
intro 5395
gen 5396
intro 5397
gen 5398
mp 4706 4848 5399
intro 5400
gen 5401
gen 5402
gen 5403
mp 1245 4651 5404
intro 5405
imp 4858 347
all 5407
all 5408
= 780 4864
imp 5410 89
all 5411
imp 5412 89
+ 4869 132
= 17 5414
imp 5415 89
all 5416
imp 5417 89
imp 5418 89
imp 5413 5419
imp 5420 89
imp 5421 89
imp 5409 5422
imp 5423 89
imp 5424 89
imp 306 5425
imp 5426 89
imp 5427 89
all 5428
imp 5429 89
imp 5430 89
all 5431
imp 5432 89
imp 5409 4878
imp 5434 89
imp 5435 89
imp 306 5436
imp 5437 89
imp 5438 89
all 5439
imp 5440 89
imp 5441 89
all 5442
imp 5443 89
imp 5444 109
imp 5433 5445
all 5446
all 5447
imp 1166 5448
all 5449
imp 428 988
all 5451
all 5452
= 780 293
imp 5454 89
all 5455
imp 5456 89
+ 298 132
= 17 5458
imp 5459 89
all 5460
imp 5461 89
imp 5462 89
imp 5457 5463
imp 5464 89
imp 5465 89
imp 5453 5466
imp 5467 89
imp 5468 89
imp 306 5469
imp 5470 89
imp 5471 89
all 5472
imp 5473 89
imp 5474 89
all 5475
imp 5476 89
imp 5453 1088
imp 5478 89
imp 5479 89
imp 306 5480
imp 5481 89
imp 5482 89
all 5483
imp 5484 89
imp 5485 89
all 5486
imp 5487 89
imp 5488 109
imp 5477 5489
all 5490
all 5491
ind 1166
= 17 1
imp 4717 246
spec 1101 17 1696
spec 5495 1 5496
mp 5488 5497 1696
subst 263 1 51 5498 1745
spec 5495 5 5496
mp 5477 5500 1696
subst 5494 51 1 5499 5501
intro 5502
intro 5503
gen 5504
gen 5505
mp 5492 5493 5506
imp 1252 1435
imp 5508 89
imp 5509 89
imp 306 5510
imp 5511 89
imp 5512 89
all 5513
imp 5514 89
imp 5515 89
all 5516
imp 5517 89
= 17 2912
imp 5519 89
imp 5518 5520
imp 5521 89
imp 5522 89
all 5523
imp 3564 1184
all 5525
all 5526
= 352 3572
imp 5528 89
all 5529
imp 5530 89
+ 3577 117
= 17 5532
imp 5533 89
all 5534
imp 5535 89
imp 5536 89
imp 5531 5537
imp 5538 89
imp 5539 89
imp 5527 5540
imp 5541 89
imp 5542 89
imp 306 5543
imp 5544 89
imp 5545 89
all 5546
imp 5547 89
imp 5548 89
all 5549
imp 5550 89
imp 1392 4850
imp 5552 89
imp 5553 89
all 5554
imp 5555 89
imp 5551 5556
imp 1008 1334
all 5558
all 5559
imp 5560 1115
imp 5561 89
imp 5562 89
imp 306 5563
imp 5564 89
imp 5565 89
all 5566
imp 5567 89
imp 5568 89
all 5569
imp 5570 89
imp 1642 4892
imp 5572 89
imp 5573 89
all 5574
imp 5575 89
imp 5571 5576
all 5577
spec 1137 117 1696
spec 5578 17 5579
spec 5557 5 5580
mp 5433 5581 1696
= 17 4159
imp 5583 89
imp 1392 5584
imp 5585 89
imp 5586 89
all 5587
= 780 3572
imp 5589 89
all 5590
imp 5591 89
+ 3577 132
= 17 5593
imp 5594 89
all 5595
imp 5596 89
imp 5597 89
imp 5592 5598
imp 5599 89
imp 5600 89
imp 5527 5601
imp 5602 89
imp 5603 89
imp 306 5604
imp 5605 89
imp 5606 89
all 5607
imp 5608 89
imp 5609 89
all 5610
imp 5611 89
imp 3610 1334
all 5613
all 5614
= 352 3619
imp 5616 89
all 5617
imp 5618 89
+ 3624 117
= 17 5620
imp 5621 89
all 5622
imp 5623 89
imp 5624 89
imp 5619 5625
imp 5626 89
imp 5627 89
imp 5615 5628
imp 5629 89
imp 5630 89
imp 306 5631
imp 5632 89
imp 5633 89
all 5634
imp 5635 89
imp 5636 89
all 5637
imp 5638 89
imp 3461 4892
imp 5640 89
imp 5641 89
all 5642
imp 5643 89
imp 5639 5644
spec 4922 117 4923
spec 5645 5 5646
mp 5612 5647 1696
= 117 17
* 17 731
= 5650 1
= 1 117
mp 5583 1696 1696
intro 5653
intro 5654
mp 5585 1696 5655
intro 5656
dne 5657
refl 17
law 5659
subst 5652 17 4159 5658 5660
= 5650 4890
imp 1364 3281
imp 5663 89
imp 5664 89
imp 306 5665
imp 5666 89
imp 5667 89
all 5668
imp 5669 89
imp 5670 89
all 5671
imp 5672 89
= 3602 1953
imp 5674 89
all 5675
imp 5676 89
+ 1958 353
= 17 5678
imp 5679 89
all 5680
imp 5681 89
imp 5682 89
imp 5677 5683
imp 5684 89
imp 5685 89
imp 3450 5686
imp 5687 89
imp 5688 89
imp 306 5689
imp 5690 89
imp 5691 89
all 5692
imp 5693 89
imp 5694 89
all 5695
imp 5696 89
imp 3461 5494
imp 5697 5698
imp 3647 4352
imp 5700 89
imp 5701 89
imp 306 5702
imp 5703 89
imp 5704 89
all 5705
imp 5706 89
imp 5707 89
all 5708
imp 5709 89
imp 3658 109
imp 5710 5711
all 5712
spec 5713 5 1696
spec 5699 1 5714
= 117 429
imp 5716 89
imp 5673 5717
mp 5673 1696 1696
intro 5719
intro 5720
mp 5718 1696 5721
intro 5722
dne 5723
mp 5673 5715 5724
mp 1392 1696 1696
intro 5726
intro 5727
mp 5585 1696 5728
intro 5729
dne 5730
mp 1392 5725 5731
refl 429
law 5733
subst 5662 5 1 5732 5734
subst 5651 4159 17 5661 5735
mp 5716 1696 1696
intro 5737
intro 5738
mp 5718 1696 5739
intro 5740
dne 5741
subst 2344 429 17 5736 5742
mp 5649 1696 5743
intro 5744
gen 5745
mp 5588 5648 5746
intro 5747
dne 5748
mp 37 1696 5749
intro 5750
gen 5751
mp 5524 5582 5752
intro 5753
dne 5754
intro 5755
intro 5756
gen 5757
gen 5758
intro 5759
gen 5760
mp 5450 5507 5761
gen 5762
mp 1168 5406 5763
intro 5764
imp 5524 89
= 117 4159
imp 5767 89
imp 1392 5768
imp 5769 89
imp 5770 89
all 5771
imp 5772 89
* 354 17
s 5774
= 7 5775
imp 5776 89
all 5777
imp 5778 89
* 1 5775
+ 5780 5
= 117 5781
imp 5782 89
all 5783
imp 5784 89
imp 5785 89
imp 5779 5786
imp 5787 89
imp 5788 89
all 5789
= 353 319
imp 5791 89
all 5792
imp 5793 89
imp 5794 89
imp 317 5795
imp 5796 89
imp 5797 89
all 5798
imp 5799 89
all 5800
spec 559 5 1696
spec 5801 1 5802
spec 557 117 5803
= 132 4890
imp 5805 89
imp 3461 5806
imp 5807 89
imp 5808 89
all 5809
imp 5810 89
spec 5809 1 1696
= 132 299
imp 5813 89
all 5814
imp 5815 89
imp 5816 89
imp 297 5817
imp 5818 89
= 731 319
imp 5820 89
all 5821
imp 5822 89
imp 5823 89
imp 317 5824
imp 5825 89
= 731 1176
imp 5827 89
all 5828
imp 5829 89
imp 5830 89
imp 1175 5831
imp 5832 89
imp 5826 5833
imp 1249 5834
all 5835
all 5836
= 174 1254
imp 5838 89
all 5839
imp 5840 89
+ 1259 17
= 132 5842
imp 5843 89
all 5844
imp 5845 89
imp 5846 89
imp 5841 5847
imp 5848 89
imp 5849 89
imp 5837 5850
imp 5851 89
imp 5852 89
imp 5819 5853
imp 5854 89
imp 5855 89
all 5856
imp 5857 89
spec 1390 17 1696
s 2295
= 237 5860
imp 5861 89
all 5862
imp 5863 89
* 1 5860
+ 5865 51
= 117 5866
imp 5867 89
all 5868
imp 5869 89
imp 5870 89
imp 5864 5871
imp 5872 89
* 331 132
s 5874
= 330 5875
imp 5876 89
all 5877
imp 5878 89
* 1 5875
+ 5880 328
= 353 5881
imp 5882 89
all 5883
imp 5884 89
imp 5885 89
imp 5879 5886
imp 5887 89
imp 962 5888
imp 311 5889
all 5890
all 5891
imp 5892 5789
imp 5893 89
imp 5894 89
imp 5873 5895
imp 5896 89
spec 5856 5 1696
mp 5873 1696 1696
= 352 1951
imp 5900 89
all 5901
imp 5902 89
= 7 607
imp 5904 89
all 5905
imp 5906 89
* 1 607
+ 5908 5
= 731 5909
imp 5910 89
all 5911
imp 5912 89
imp 5913 89
imp 5907 5914
imp 5915 89
s 351
* 5917 353
s 5918
= 1171 5919
imp 5920 89
all 5921
imp 5922 89
* 1 5919
+ 5924 1169
= 731 5925
imp 5926 89
all 5927
imp 5928 89
imp 5929 89
imp 5923 5930
imp 5931 89
imp 5916 5932
imp 5903 5933
* 331 731
s 5935
= 1321 5936
imp 5937 89
all 5938
imp 5939 89
* 1 5936
+ 5941 1319
= 307 5942
imp 5943 89
all 5944
imp 5945 89
imp 5946 89
imp 5940 5947
imp 5948 89
imp 746 5949
imp 3610 5950
all 5951
spec 5952 5 1696
spec 5934 1 5953
= 1919 1365
imp 5955 89
all 5956
imp 5957 89
= 352 327
imp 5959 89
all 5960
imp 5961 89
= 2052 5
imp 5963 89
all 5964
imp 5965 89
= 352 5
imp 5967 89
all 5968
imp 5969 89
imp 5966 5970
imp 5962 5971
= 780 17
imp 5973 89
all 5974
imp 5975 89
= 780 5
imp 5977 89
all 5978
imp 5979 89
imp 113 5980
imp 5976 5981
all 5982
spec 130 6 1696
spec 5983 731 5984
spec 5972 1004 5985
mp 311 5986 1696
spec 107 731 1696
mp 5958 5987 5988
mp 4858 5954 5989
mp 962 5990 1696
intro 5991
intro 5992
gen 5993
gen 5994
mp 5892 1696 5995
mp 5788 5996 1696
intro 5997
mp 5894 5899 5998
intro 5999
mp 5897 5898 6000
intro 6001
mp 5858 5859 6002
intro 6003
mp 1392 1696 6004
* 4862 17
s 6006
= 1059 6007
imp 6008 89
all 6009
imp 6010 89
* 1 6007
+ 6012 1057
= 117 6013
imp 6014 89
all 6015
imp 6016 89
imp 6017 89
imp 6011 6018
imp 6019 89
= 780 6007
imp 6021 89
all 6022
imp 6023 89
+ 6012 132
= 117 6025
imp 6026 89
all 6027
imp 6028 89
imp 6029 89
imp 6024 6030
imp 6031 89
* 3570 117
s 6033
= 3602 6034
imp 6035 89
all 6036
imp 6037 89
* 1 6034
+ 6039 353
= 132 6040
imp 6041 89
all 6042
imp 6043 89
imp 6044 89
imp 6038 6045
imp 6046 89
= 7 6034
imp 6048 89
all 6049
imp 6050 89
+ 6039 5
= 132 6052
imp 6053 89
all 6054
imp 6055 89
imp 6056 89
imp 6051 6057
imp 6058 89
imp 6059 2344
imp 6047 6060
* 3617 132
s 6062
= 174 6063
imp 6064 89
all 6065
imp 6066 89
* 1 6063
+ 6068 17
= 353 6069
imp 6070 89
all 6071
imp 6072 89
imp 6073 89
imp 6067 6074
imp 6075 89
= 7 6063
imp 6077 89
all 6078
imp 6079 89
+ 6068 5
= 353 6081
imp 6082 89
all 6083
imp 6084 89
imp 6085 89
imp 6080 6086
imp 6087 89
imp 6088 109
imp 6076 6089
all 6090
= 174 607
imp 6092 89
all 6093
imp 6094 89
+ 5908 17
= 731 6096
imp 6097 89
all 6098
imp 6099 89
imp 6100 89
imp 6095 6101
imp 6102 89
imp 5916 109
imp 6103 6104
all 6105
all 6106
= 307 681
imp 6108 89
all 6109
imp 6110 89
imp 6111 89
imp 679 6112
imp 6113 89
= 307 834
imp 6115 89
all 6116
imp 6117 89
imp 6118 89
imp 833 6119
imp 6120 89
imp 6121 109
imp 6114 6122
all 6123
all 6124
all 6125
spec 847 17 1696
spec 6126 5 6127
spec 6107 779 6128
spec 6091 117 6129
spec 6061 4159 6130
mp 6032 6131 1696
= 3602 354
imp 6133 89
all 6134
imp 6135 89
= 3662 1004
imp 6137 89
all 6138
imp 6139 89
* 1004 117
s 6141
= 7 6142
imp 6143 89
all 6144
imp 6145 89
* 1 6142
+ 6147 5
= 132 6148
imp 6149 89
all 6150
imp 6151 89
imp 6152 89
imp 6146 6153
imp 6154 89
= 975 6034
imp 6156 89
all 6157
imp 6158 89
+ 6039 973
= 132 6160
imp 6161 89
all 6162
imp 6163 89
imp 6164 89
imp 6159 6165
imp 6166 89
imp 6155 6167
imp 6140 6168
imp 4858 5889
all 6170
spec 6171 132 1696
spec 6169 1 6172
spec 97 779 1696
mp 6136 6173 6174
mp 5788 6175 1696
mp 6020 6132 6176
mp 5767 6005 6177
intro 6178
mp 5770 5812 6179
intro 6180
mp 5811 1696 6181
intro 6182
gen 6183
mp 5790 5804 6184
intro 6185
dne 6186
intro 6187
mp 1114 1696 1696
intro 6189
intro 6190
mp 1116 1696 6191
intro 6192
dne 6193
mp 1114 6188 6194
intro 6195
mp 1011 1696 1696
intro 6197
intro 6198
mp 1116 1696 6199
intro 6200
dne 6201
mp 1011 6196 6202
intro 6203
mp 1117 1696 1696
intro 6205
intro 6206
mp 1119 1696 6207
intro 6208
dne 6209
mp 1117 6204 6210
intro 6211
mp 306 1696 1696
intro 6213
intro 6214
mp 1119 1696 6215
intro 6216
dne 6217
mp 306 6212 6218
intro 6219
mp 1120 6220 1696
mp 5773 1696 6221
intro 6222
gen 6223
mp 1122 1696 6224
intro 6225
dne 6226
mp 5766 1696 6227
intro 6228
gen 6229
mp 1125 1696 6230
intro 6231
dne 6232
intro 6233
gen 6234
gen 6235
gen 6236
mp 1138 5765 6237
intro 6238
= 5 51
= 17 51
= 780 5860
imp 6242 89
all 6243
imp 6244 89
+ 5865 132
= 117 6246
imp 6247 89
all 6248
imp 6249 89
imp 6250 89
imp 6245 6251
imp 6252 89
= 7 5860
imp 6254 89
all 6255
imp 6256 89
+ 5865 5
= 117 6258
imp 6259 89
all 6260
imp 6261 89
imp 6262 89
imp 6257 6263
imp 6264 89
= 117 1
imp 6265 6266
imp 6253 6267
* 51 117
s 6269
= 174 6270
imp 6271 89
all 6272
imp 6273 89
* 1 6270
+ 6275 17
= 132 6276
imp 6277 89
all 6278
imp 6279 89
imp 6280 89
imp 6274 6281
imp 6282 89
= 7 6270
imp 6284 89
all 6285
imp 6286 89
+ 6275 5
= 132 6288
imp 6289 89
all 6290
imp 6291 89
imp 6292 89
imp 6287 6293
imp 6294 89
imp 6295 109
imp 6283 6296
all 6297
= 731 681
imp 6299 89
all 6300
imp 6301 89
imp 6302 89
imp 679 6303
imp 6304 89
= 731 834
imp 6306 89
all 6307
imp 6308 89
imp 6309 89
imp 833 6310
imp 6311 89
imp 6312 109
imp 6305 6313
all 6314
all 6315
all 6316
spec 847 5 1696
spec 6317 1 6318
spec 845 0 6319
spec 6298 17 6320
spec 6268 51 6321
mp 1087 6322 1696
mp 306 6323 1696
intro 6324
mp 1087 1696 1696
intro 6326
intro 6327
mp 1089 1696 6328
intro 6329
dne 6330
mp 1087 6325 6331
intro 6332
mp 1075 1696 1696
intro 6334
intro 6335
mp 1089 1696 6336
intro 6337
dne 6338
mp 1075 6333 6339
intro 6340
mp 1090 1696 1696
intro 6342
intro 6343
mp 1092 1696 6344
intro 6345
dne 6346
mp 1090 6341 6347
intro 6348
mp 1092 1696 6215
intro 6350
dne 6351
mp 306 6349 6352
intro 6353
mp 1093 6354 1696
mp 6241 1696 6355
intro 6356
gen 6357
mp 1095 1696 6358
intro 6359
dne 6360
mp 6240 1696 6361
intro 6362
gen 6363
mp 1098 1696 6364
intro 6365
dne 6366
intro 6367
gen 6368
gen 6369
mp 1102 6239 6370
intro 6371
= 1352 117
imp 6373 89
all 6374
imp 6375 89
= 5030 17
spec 6374 59 1696
* 353 69
= 6379 1
* 4211 5
= 6381 1
= 6381 64
refl 5029
law 6384
subst 6383 3504 117 1696 6385
subst 6382 394 17 1696 6386
= 1 6381
* 4211 1
* 353 70
= 6389 6390
* 731 5
* 6392 1
* 731 59
= 6393 6394
all 6395
spec 86 132 1696
spec 6396 5 6397
spec 6391 1 6398
subst 6388 5029 5030 6399 6385
subst 6380 5029 17 6387 6400
mp 6377 6378 6401
intro 6402
mp 6376 1696 6403
intro 6404
gen 6405
mp 485 1696 6406
intro 6407
dne 6408
mp 3955 1696 6409
intro 6410
gen 6411
mp 485 1696 6412
intro 6413
dne 6414
intro 6415
intro 6416
gen 6417
gen 6418
gen 6419
mp 1056 6372 6420
intro 6421
imp 1126 89
all 6423
imp 6424 89
imp 1049 6425
all 6426
imp 1099 89
all 6428
imp 6429 89
ind 1049
spec 6428 51 1696
spec 459 1 1696
mp 459 6432 6433
intro 6434
mp 6430 6431 6435
imp 5444 89
all 6437
imp 6438 89
spec 6437 1447 1696
* 117 731
s 6441
+ 6442 1
= 6443 4864
imp 6444 89
all 6445
imp 6446 89
+ 4869 6441
= 17 6448
imp 6449 89
all 6450
imp 6451 89
imp 6452 89
imp 6447 6453
imp 6454 89
imp 6455 89
imp 5409 6456
imp 6457 89
imp 6458 89
imp 306 6459
imp 6460 89
imp 6461 89
all 6462
imp 6463 89
imp 6464 89
all 6465
imp 6466 89
imp 381 6467
* 117 307
s 6469
+ 6470 1
= 6471 1017
imp 6472 89
all 6473
imp 6474 89
+ 1022 6469
= 17 6476
imp 6477 89
all 6478
imp 6479 89
imp 6480 89
imp 6475 6481
imp 6482 89
imp 6483 89
imp 4654 6484
imp 6485 89
imp 6486 89
imp 306 6487
imp 6488 89
imp 6489 89
all 6490
imp 6491 89
imp 6492 89
all 6493
imp 6494 89
imp 1198 6495
all 6496
spec 1045 17 1696
spec 6497 5 6498
spec 6468 1 6499
mp 1003 6500 1696
mp 1042 6440 6501
intro 6502
mp 6439 1696 6503
intro 6504
gen 6505
mp 1048 1696 6506
intro 6507
dne 6508
intro 6509
gen 6510
mp 6427 6436 6511
gen 6512
mp 1051 6422 6513
intro 6514
* 132 731
s 6516
+ 6517 1
= 6518 4864
imp 6519 89
all 6520
imp 6521 89
+ 4869 6516
= 17 6523
imp 6524 89
all 6525
imp 6526 89
imp 6527 89
imp 6522 6528
imp 6529 89
imp 6530 89
imp 5409 6531
imp 6532 89
imp 6533 89
imp 306 6534
imp 6535 89
imp 6536 89
all 6537
imp 6538 89
imp 6539 89
all 6540
imp 6541 89
* 353 307
s 6543
+ 6544 1
= 6545 3572
imp 6546 89
all 6547
imp 6548 89
+ 3577 6543
= 17 6550
imp 6551 89
all 6552
imp 6553 89
imp 6554 89
imp 6549 6555
imp 6556 89
imp 6557 89
imp 5527 6558
imp 6559 89
imp 6560 89
imp 306 6561
imp 6562 89
imp 6563 89
all 6564
imp 6565 89
imp 6566 89
all 6567
imp 6568 89
= 7 604
imp 6570 89
all 6571
imp 6572 89
* 1 604
+ 6574 5
= 731 6575
imp 6576 89
all 6577
imp 6578 89
imp 6579 89
imp 6573 6580
imp 6581 89
imp 6582 326
imp 3564 6583
all 6584
all 6585
imp 6586 89
imp 6557 6587
imp 6588 89
imp 6589 89
all 6590
imp 6591 89
imp 6592 89
all 6593
imp 746 326
imp 3610 6595
all 6596
all 6597
imp 6598 89
imp 5627 6599
imp 6600 89
imp 6601 89
all 6602
imp 6603 89
imp 6604 89
all 6605
imp 6606 89
= 938 907
imp 6608 89
all 6609
imp 6610 89
imp 6611 89
imp 905 6612
imp 6613 89
imp 6614 326
imp 899 6615
all 6616
all 6617
imp 6618 89
imp 895 6619
imp 6620 89
imp 6621 89
all 6622
imp 6623 89
imp 6624 89
all 6625
imp 6626 89
all 6627
all 6628
spec 930 5 1696
spec 6629 1 6630
spec 928 351 6631
spec 6607 4155 6632
* 731 327
s 6634
+ 6635 1
= 6636 3619
imp 6637 89
all 6638
imp 6639 89
+ 3624 6634
= 17 6641
imp 6642 89
all 6643
imp 6644 89
imp 6645 89
imp 6640 6646
imp 6647 89
imp 6648 89
imp 5615 6649
imp 6650 89
imp 6651 89
imp 306 6652
imp 6653 89
imp 6654 89
all 6655
imp 6656 89
imp 6657 89
all 6658
imp 6659 89
imp 3670 1583
all 6661
all 6662
* 307 938
s 6664
+ 6665 1
= 6666 3676
imp 6667 89
all 6668
imp 6669 89
+ 3681 6664
= 17 6671
imp 6672 89
all 6673
imp 6674 89
imp 6675 89
imp 6670 6676
imp 6677 89
imp 6678 89
imp 6663 6679
imp 6680 89
imp 6681 89
imp 306 6682
imp 6683 89
imp 6684 89
all 6685
imp 6686 89
imp 6687 89
all 6688
imp 6689 89
= 117 299
imp 6691 89
all 6692
imp 6693 89
imp 6694 89
imp 297 6695
imp 6696 89
= 353 1326
imp 6698 89
all 6699
imp 6700 89
imp 6701 89
imp 1325 6702
imp 6703 89
imp 5797 6704
imp 3610 6705
all 6706
all 6707
= 117 6641
imp 6709 89
all 6710
imp 6711 89
imp 6712 89
imp 6640 6713
imp 6714 89
imp 6715 89
imp 6708 6716
imp 6717 89
imp 6718 89
imp 6697 6719
imp 6720 89
imp 6721 89
all 6722
imp 6723 89
spec 6688 5 1696
spec 6722 1 1696
= 237 6270
imp 6727 89
all 6728
imp 6729 89
+ 6275 51
= 132 6731
imp 6732 89
all 6733
imp 6734 89
imp 6735 89
imp 6730 6736
imp 6737 89
= 461 1004
imp 6739 89
all 6740
imp 6741 89
= 461 1365
imp 6743 89
all 6744
imp 6745 89
* 51 132
s 6747
= 7 6748
imp 6749 89
all 6750
imp 6751 89
* 1 6748
+ 6753 5
= 353 6754
imp 6755 89
all 6756
imp 6757 89
imp 6758 89
imp 6752 6759
imp 6760 89
imp 6761 6265
imp 6746 6762
spec 6585 0 1696
spec 6763 51 6764
spec 465 353 1696
mp 6742 6765 6766
mp 6738 6767 1696
mp 306 1696 6768
= 5 307
imp 6770 89
* 331 353
s 6772
= 1171 6773
imp 6774 89
all 6775
imp 6776 89
* 1 6773
+ 6778 1169
= 731 6779
imp 6780 89
all 6781
imp 6782 89
imp 6783 89
imp 6777 6784
imp 6785 89
+ 331 1
= 6787 1951
imp 6788 89
all 6789
imp 6790 89
+ 5917 1
= 6792 2405
imp 6793 89
all 6794
imp 6795 89
* 5917 731
s 6797
= 7 6798
imp 6799 89
all 6800
imp 6801 89
* 1 6798
+ 6803 5
= 307 6804
imp 6805 89
all 6806
imp 6807 89
imp 6808 89
imp 6802 6809
imp 6810 89
* 5917 132
s 6812
= 7 6813
imp 6814 89
all 6815
imp 6816 89
* 1 6813
+ 6818 5
= 353 6819
imp 6820 89
all 6821
imp 6822 89
imp 6823 89
imp 6817 6824
imp 6825 89
imp 6811 6826
imp 6796 6827
* 1 327
imp 914 6582
imp 3670 6830
all 6831
spec 6832 6 1696
spec 6828 6829 6833
= 6792 6
imp 6835 89
all 6836
imp 6837 89
imp 5970 6838
spec 180 6 1696
spec 6839 307 6840
mp 1249 6841 1696
mp 6791 6834 6842
= 352 938
imp 6844 89
all 6845
imp 6846 89
* 351 731
s 6848
= 7 6849
imp 6850 89
all 6851
imp 6852 89
* 1 6849
+ 6854 5
= 307 6855
imp 6856 89
all 6857
imp 6858 89
imp 6859 89
imp 6853 6860
imp 6861 89
= 1321 6798
imp 6863 89
all 6864
imp 6865 89
+ 6803 1319
= 307 6867
imp 6868 89
all 6869
imp 6870 89
imp 6871 89
imp 6866 6872
imp 6873 89
imp 6862 6874
imp 6847 6875
* 331 307
s 6877
= 1570 6878
imp 6879 89
all 6880
imp 6881 89
* 1 6878
+ 6883 1568
= 327 6884
imp 6885 89
all 6886
imp 6887 89
imp 6888 89
imp 6882 6889
imp 6890 89
imp 914 6891
imp 1930 6892
all 6893
spec 6894 5 1696
spec 6876 1 6895
mp 1249 6896 1696
all 6832
imp 3729 948
all 6899
all 6900
= 352 2405
imp 6902 89
all 6903
imp 6904 89
imp 841 6862
imp 6905 6906
imp 6901 6907
s 1931
= 174 6909
imp 6910 89
all 6911
imp 6912 89
* 173 938
s 6914
= 7 6915
imp 6916 89
all 6917
imp 6918 89
* 1 6915
+ 6920 5
= 1318 6921
imp 6922 89
all 6923
imp 6924 89
imp 6925 89
imp 6919 6926
imp 6927 89
imp 6928 914
imp 6913 6929
all 6930
all 6931
imp 6582 914
imp 3670 6933
imp 6932 6934
all 6935
* 173 1318
s 6937
= 7 6938
imp 6939 89
all 6940
imp 6941 89
* 1 6938
+ 6943 5
= 1567 6944
imp 6945 89
all 6946
imp 6947 89
imp 6948 89
imp 6942 6949
imp 6950 89
imp 6951 947
imp 730 6952
all 6953
all 6954
imp 746 947
imp 955 6956
imp 6955 6957
all 6958
all 6959
* 173 1567
s 6961
= 7 6962
imp 6963 89
all 6964
imp 6965 89
* 1 6962
+ 6967 5
= 1931 6968
imp 6969 89
all 6970
imp 6971 89
imp 6972 89
imp 6966 6973
imp 6974 89
= 1318 739
imp 6976 89
all 6977
imp 6978 89
imp 6979 89
imp 737 6980
imp 6981 89
imp 6975 6982
imp 730 6983
all 6984
all 6985
= 327 860
imp 6987 89
all 6988
imp 6989 89
imp 6990 89
imp 858 6991
imp 6992 89
imp 6993 6928
imp 955 6994
imp 6986 6995
all 6996
all 6997
all 6998
* 173 1931
s 7000
= 7 7001
imp 7002 89
all 7003
imp 7004 89
* 1 7001
+ 7006 5
= 2060 7007
imp 7008 89
all 7009
imp 7010 89
imp 7011 89
imp 7005 7012
imp 7013 89
imp 7014 746
imp 730 7015
all 7016
all 7017
imp 962 6951
imp 955 7019
imp 7018 7020
all 7021
all 7022
all 7023
all 7024
= 2170 940
imp 7026 89
all 7027
imp 7028 89
imp 7029 89
imp 937 7030
imp 7031 89
imp 7032 746
imp 730 7033
all 7034
all 7035
= 1931 739
imp 7037 89
all 7038
imp 7039 89
imp 7040 89
imp 737 7041
imp 7042 89
imp 962 7043
imp 955 7044
imp 7036 7045
all 7046
all 7047
all 7048
all 7049
all 7050
spec 971 353 1696
spec 7051 132 7052
spec 7025 117 7053
spec 6999 17 7054
spec 6960 1365 7055
spec 6936 5 7056
spec 6908 1 7057
mp 6898 7058 1696
mp 3564 7059 1696
mp 326 7060 1696
mp 6582 6897 7061
mp 6786 6843 7062
intro 7063
= 25 327
imp 7065 89
all 7066
imp 7067 89
imp 5494 89
imp 7069 5970
imp 126 7070
spec 215 5 1696
spec 7071 307 7072
= 352 6
imp 7074 89
all 7075
imp 7076 89
imp 7077 126
spec 496 5 1696
spec 7078 307 7079
mp 3564 7080 1696
mp 7068 7073 7081
mp 6771 7082 1696
mp 1249 7064 7083
mp 1183 1696 7084
intro 7085
* 17 1318
s 7087
+ 7088 1
s 6
* 7090 132
s 7091
= 7089 7092
imp 7093 89
all 7094
imp 7095 89
* 1 7092
+ 7097 7087
= 353 7098
imp 7099 89
all 7100
imp 7101 89
imp 7102 89
imp 7096 7103
imp 7104 89
subst 248 5 307 1696 2873
* 3733 132
s 7107
= 1321 7108
imp 7109 89
all 7110
imp 7111 89
* 1 7108
+ 7113 1319
= 353 7114
imp 7115 89
all 7116
imp 7117 89
imp 7118 89
imp 7112 7119
imp 7120 89
* 1951 117
s 7122
= 7 7123
imp 7124 89
all 7125
imp 7126 89
* 1 7123
+ 7128 5
= 132 7129
imp 7130 89
all 7131
imp 7132 89
imp 7133 89
imp 7127 7134
imp 7135 89
= 3720 7123
imp 7137 89
all 7138
imp 7139 89
+ 7128 307
= 132 7141
imp 7142 89
all 7143
imp 7144 89
imp 7145 89
imp 7140 7146
imp 7147 89
+ 1951 1
* 2405 132
s 7150
= 7149 7151
imp 7152 89
all 7153
imp 7154 89
* 1 7151
+ 7156 327
= 353 7157
imp 7158 89
all 7159
imp 7160 89
imp 7161 89
imp 7155 7162
imp 7163 89
= 7 7151
imp 7165 89
all 7166
imp 7167 89
+ 7156 5
= 353 7169
imp 7170 89
all 7171
imp 7172 89
imp 7173 89
imp 7168 7174
imp 7175 89
= 307 1
imp 7176 7177
imp 7164 7178
* 2462 353
s 7180
= 174 7181
imp 7182 89
all 7183
imp 7184 89
* 1 7181
+ 7186 17
= 731 7187
imp 7188 89
all 7189
imp 7190 89
imp 7191 89
imp 7185 7192
imp 7193 89
= 7 7181
imp 7195 89
all 7196
imp 7197 89
+ 7186 5
= 731 7199
imp 7200 89
all 7201
imp 7202 89
imp 7203 89
imp 7198 7204
imp 7205 89
imp 7206 109
imp 7194 7207
all 7208
= 174 6849
imp 7210 89
all 7211
imp 7212 89
+ 6854 17
= 307 7214
imp 7215 89
all 7216
imp 7217 89
imp 7218 89
imp 7213 7219
imp 7220 89
imp 6862 109
imp 7221 7222
all 7223
all 7224
= 327 681
imp 7226 89
all 7227
imp 7228 89
imp 7229 89
imp 679 7230
imp 7231 89
= 327 834
imp 7233 89
all 7234
imp 7235 89
imp 7236 89
imp 833 7237
imp 7238 89
imp 7239 109
imp 7232 7240
all 7241
all 7242
all 7243
spec 847 117 1696
spec 7244 17 7245
spec 7225 307 7246
spec 7209 731 7247
spec 7179 1 7248
* 1951 353
s 7250
= 3720 7251
imp 7252 89
all 7253
imp 7254 89
* 1 7251
+ 7256 307
= 731 7257
imp 7258 89
all 7259
imp 7260 89
imp 7261 89
imp 7255 7262
imp 7263 89
= 7149 1951
imp 7265 89
all 7266
imp 7267 89
+ 2405 1
= 7269 2405
imp 7270 89
all 7271
imp 7272 89
* 2405 731
s 7274
= 7 7275
imp 7276 89
all 7277
imp 7278 89
* 1 7275
+ 7280 5
= 307 7281
imp 7282 89
all 7283
imp 7284 89
imp 7285 89
imp 7279 7286
imp 7287 89
imp 7288 7176
imp 7273 7289
spec 6832 307 1696
spec 7290 731 7291
spec 97 1365 1696
mp 7268 7292 7293
mp 7264 7294 1696
mp 7148 7249 7295
= 174 644
imp 7297 89
all 7298
imp 7299 89
* 1 644
+ 7301 17
= 353 7302
imp 7303 89
all 7304
imp 7305 89
imp 7306 89
imp 7300 7307
imp 7308 89
subst 7309 5 307 1696 1696
mp 7136 7296 7310
subst 7121 731 1 7311 1696
subst 7105 307 5 7106 7312
mp 1183 1696 7313
intro 7314
mp 6771 7086 7315
intro 7316
dne 7317
intro 7318
intro 7319
gen 7320
gen 7321
mp 5527 1696 7322
mp 6557 7323 1696
intro 7324
mp 6560 6769 7325
intro 7326
mp 6563 6726 7327
intro 7328
mp 6724 6725 7329
intro 7330
intro 7331
mp 6586 1696 1696
intro 7333
intro 7334
mp 6588 1696 7335
intro 7336
dne 7337
mp 6586 7332 7338
intro 7339
mp 6557 1696 1696
intro 7341
intro 7342
mp 6588 1696 7343
intro 7344
dne 7345
mp 6557 7340 7346
intro 7347
mp 6589 7348 1696
mp 6690 1696 7349
intro 7350
gen 7351
mp 6591 1696 7352
intro 7353
dne 7354
mp 6660 1696 7355
intro 7356
gen 7357
mp 6594 6633 7358
intro 7359
dne 7360
intro 7361
mp 895 1696 1696
intro 7363
intro 7364
mp 993 1696 7365
intro 7366
dne 7367
mp 895 7362 7368
intro 7369
mp 991 1696 1696
intro 7371
intro 7372
mp 993 1696 7373
intro 7374
dne 7375
mp 991 7370 7376
intro 7377
mp 994 1696 1696
intro 7379
intro 7380
mp 996 1696 7381
intro 7382
dne 7383
mp 994 7378 7384
intro 7385
mp 996 1696 6215
intro 7387
dne 7388
mp 306 7386 7389
intro 7390
mp 997 7391 1696
mp 6569 1696 7392
intro 7393
gen 7394
mp 999 1696 7395
intro 7396
dne 7397
mp 6542 1696 7398
intro 7399
gen 7400
mp 1002 1696 7401
intro 7402
dne 7403
intro 7404
gen 7405
gen 7406
gen 7407
mp 1046 6515 7408
intro 7409
* 351 307
s 7411
= 7 7412
imp 7413 89
all 7414
imp 7415 89
* 1 7412
+ 7417 5
= 327 7418
imp 7419 89
all 7420
imp 7421 89
imp 7422 89
imp 7416 7423
imp 7424 89
imp 7425 89
all 7426
imp 947 89
all 7428
imp 7429 89
= 1318 319
imp 7431 89
all 7432
imp 7433 89
imp 7434 89
imp 317 7435
imp 7436 89
imp 7437 89
all 7438
imp 7439 89
all 7440
spec 559 731 1696
spec 7441 353 7442
spec 7430 5 7443
= 174 7412
imp 7445 89
all 7446
imp 7447 89
+ 7417 17
= 327 7449
imp 7450 89
all 7451
imp 7452 89
imp 7453 89
imp 7448 7454
imp 7455 89
* 779 327
s 7457
= 7 7458
imp 7459 89
all 7460
imp 7461 89
* 1 7458
+ 7463 5
= 938 7464
imp 7465 89
all 7466
imp 7467 89
imp 7468 89
imp 7462 7469
imp 7470 89
* 779 731
s 7472
= 174 7473
imp 7474 89
all 7475
imp 7476 89
* 1 7473
+ 7478 17
= 307 7479
imp 7480 89
all 7481
imp 7482 89
imp 7483 89
imp 7477 7484
imp 7485 89
= 7 7473
imp 7487 89
all 7488
imp 7489 89
+ 7478 5
= 307 7491
imp 7492 89
all 7493
imp 7494 89
imp 7495 89
imp 7490 7496
imp 7497 89
imp 7498 109
imp 7486 7499
* 354 307
s 7501
= 174 7502
imp 7503 89
all 7504
imp 7505 89
* 1 7502
+ 7507 17
= 327 7508
imp 7509 89
all 7510
imp 7511 89
imp 7512 89
imp 7506 7513
imp 7514 89
= 7 7502
imp 7516 89
all 7517
imp 7518 89
+ 7507 5
= 327 7520
imp 7521 89
all 7522
imp 7523 89
imp 7524 89
imp 7519 7525
imp 7526 89
imp 7527 109
imp 7515 7528
all 7529
* 351 327
s 7531
= 174 7532
imp 7533 89
all 7534
imp 7535 89
* 1 7532
+ 7537 17
= 938 7538
imp 7539 89
all 7540
imp 7541 89
imp 7542 89
imp 7536 7543
imp 7544 89
= 7 7532
imp 7546 89
all 7547
imp 7548 89
+ 7537 5
= 938 7550
imp 7551 89
all 7552
imp 7553 89
imp 7554 89
imp 7549 7555
imp 7556 89
imp 7557 109
imp 7545 7558
all 7559
all 7560
= 1318 681
imp 7562 89
all 7563
imp 7564 89
imp 7565 89
imp 679 7566
imp 7567 89
= 1318 834
imp 7569 89
all 7570
imp 7571 89
imp 7572 89
imp 833 7573
imp 7574 89
imp 7575 109
imp 7568 7576
all 7577
all 7578
all 7579
spec 847 353 1696
spec 7580 132 7581
spec 7561 17 7582
spec 7530 1 7583
spec 7500 5 7584
= 352 132
imp 7586 89
all 7587
imp 7588 89
= 780 353
imp 7590 89
all 7591
imp 7592 89
imp 7471 7498
imp 7593 7594
imp 899 6929
all 7596
spec 7597 17 1696
spec 7595 1 7598
mp 7589 7599 1696
mp 7425 7600 1696
mp 5916 7585 7601
mp 6103 7602 1696
subst 7471 1 5 7603 1696
mp 7456 1696 7604
intro 7605
gen 7606
mp 7427 7444 7607
intro 7608
dne 7609
intro 7610
intro 7611
intro 7612
gen 7613
gen 7614
gen 7615
gen 7616
gen 7617
gen 7618
gen 7619
mp 972 7410 7620
intro 7621
imp 587 262
imp 474 7623
all 7624
+ 353 17
+ 7626 1
= 7627 5
imp 7628 89
all 7629
imp 7630 89
imp 7631 89
imp 7625 7632
imp 7633 89
imp 7634 89
imp 474 7635
imp 7636 89
imp 7637 89
all 7638
+ 731 117
+ 7640 1
= 7641 5
imp 7642 89
all 7643
imp 7644 89
imp 7645 89
imp 511 7646
imp 7647 89
imp 7648 89
imp 474 7649
imp 7650 89
imp 7651 89
all 7652
imp 7653 89
spec 521 118 1696
spec 7654 5 7655
imp 947 326
imp 311 7657
all 7658
all 7659
imp 7660 89
imp 1150 7661
imp 7662 89
imp 7663 89
all 7664
imp 7665 89
imp 7666 89
all 7667
imp 7668 89
imp 914 867
imp 899 7670
all 7671
all 7672
imp 7673 89
all 7674
imp 2343 262
imp 474 7676
all 7677
= 1559 5
imp 7679 89
all 7680
imp 7681 89
imp 947 867
imp 311 7683
all 7684
all 7685
imp 7686 89
all 7687
imp 7688 89
imp 7682 7689
imp 7678 7690
imp 474 7691
imp 6928 867
imp 730 7693
all 7694
all 7695
imp 7696 89
all 7697
imp 7698 89
imp 2586 7699
imp 511 7700
imp 474 7701
all 7702
= 1567 739
imp 7704 89
all 7705
imp 7706 89
imp 7707 89
imp 737 7708
imp 7709 89
imp 7710 867
imp 730 7711
all 7712
all 7713
imp 7714 89
all 7715
imp 7716 89
imp 5966 7717
imp 511 7718
imp 474 7719
all 7720
all 7721
spec 880 132 1696
spec 7722 117 7723
spec 7703 17 7724
spec 7692 1 7725
mp 474 7726 1696
mp 7625 7727 1696
= 1413 7626
imp 7729 89
all 7730
imp 7731 89
= 1559 7640
imp 7733 89
all 7734
imp 7735 89
imp 7645 7682
imp 7736 7737
imp 113 2586
imp 2495 7739
all 7740
spec 130 132 1696
spec 7741 5163 7742
spec 7738 1 7743
= 5163 5163
spec 7730 5 1696
refl 5163
law 7747
mp 7745 7746 7748
intro 7749
mp 7732 7744 7750
mp 7631 7751 1696
mp 2339 7728 7752
= 3602 1254
imp 7754 89
all 7755
imp 7756 89
+ 1259 353
= 17 7758
imp 7759 89
all 7760
imp 7761 89
imp 7762 89
imp 7757 7763
imp 7764 89
imp 6928 326
imp 1249 7766
all 7767
all 7768
imp 7769 89
imp 7765 7770
imp 7771 89
imp 7772 89
all 7773
imp 7774 89
imp 7775 89
all 7776
imp 7777 89
* 354 117
s 7779
= 780 7780
imp 7781 89
all 7782
imp 7783 89
* 1 7780
+ 7785 132
= 5 7786
imp 7787 89
all 7788
imp 7789 89
imp 7790 89
imp 7784 7791
imp 7792 89
= 132 6575
imp 7794 89
all 7795
imp 7796 89
imp 7797 89
imp 6573 7798
imp 7799 89
= 117 6575
imp 7801 89
all 7802
imp 7803 89
imp 7804 89
imp 6573 7805
imp 7806 89
imp 7800 7807
imp 311 7808
all 7809
all 7810
imp 7811 89
imp 7793 7812
imp 7813 89
imp 7814 89
all 7815
imp 2343 245
imp 474 7817
all 7818
= 8 731
imp 7820 89
all 7821
imp 7822 89
imp 7823 716
imp 474 7824
all 7825
* 1004 132
s 7827
= 174 7828
imp 7829 89
all 7830
imp 7831 89
* 1 7828
+ 7833 17
= 5 7834
imp 7835 89
all 7836
imp 7837 89
imp 7838 89
imp 7832 7839
imp 7840 89
= 353 739
imp 7842 89
all 7843
imp 7844 89
imp 7845 89
imp 737 7846
imp 7847 89
imp 7848 753
imp 1249 7849
all 7850
all 7851
imp 7852 89
imp 7841 7853
imp 7854 89
imp 7855 89
all 7856
imp 7857 89
imp 508 7858
imp 7826 7859
imp 712 7860
imp 508 591
imp 474 7862
all 7863
= 5 6096
imp 7865 89
all 7866
imp 7867 89
imp 7868 89
imp 6095 7869
imp 7870 89
= 731 907
imp 7872 89
all 7873
imp 7874 89
imp 7875 89
imp 905 7876
imp 7877 89
= 117 907
imp 7879 89
all 7880
imp 7881 89
imp 7882 89
imp 905 7883
imp 7884 89
imp 7878 7885
imp 730 7886
all 7887
all 7888
imp 7889 89
imp 7871 7890
imp 7891 89
imp 7892 89
all 7893
imp 7894 89
imp 587 7895
imp 7864 7896
imp 583 7897
all 7898
spec 769 1 1696
spec 768 5 7900
spec 7899 117 7901
spec 7861 17 7902
mp 470 7903 1696
mp 7819 7904 1696
= 7641 17
imp 7906 89
all 7907
imp 7908 89
= 118 7640
imp 7910 89
all 7911
imp 7912 89
+ 307 132
= 133 7914
imp 7915 89
all 7916
imp 7917 89
+ 7914 1
= 7919 5
imp 7920 89
all 7921
imp 7922 89
imp 7923 852
imp 7918 7924
imp 113 2339
imp 2747 7926
all 7927
spec 130 17 1696
spec 7928 7626 7929
spec 7925 5 7930
+ 17 353
= 7932 7626
spec 7911 353 1696
spec 5111 353 5112
mp 7933 7934 7935
intro 7936
mp 7913 7931 7937
mp 7909 7938 1696
mp 122 7905 7939
= 3662 1367
imp 7941 89
all 7942
imp 7943 89
+ 1372 731
= 17 7945
imp 7946 89
all 7947
imp 7948 89
imp 7949 89
imp 7944 7950
imp 7951 89
imp 6951 326
imp 1361 7953
all 7954
all 7955
imp 7956 89
imp 7952 7957
imp 7958 89
imp 7959 89
all 7960
imp 7961 89
imp 7962 89
all 7963
imp 7964 89
spec 7963 1 1696
imp 947 7807
imp 311 7967
all 7968
all 7969
imp 7970 89
imp 7793 7971
imp 7972 89
spec 7773 17 1696
mp 7793 1696 1696
= 353 6855
imp 7976 89
all 7977
imp 7978 89
imp 7979 89
imp 6853 7980
imp 7981 89
= 132 6855
imp 7983 89
all 7984
imp 7985 89
imp 7986 89
imp 6853 7987
imp 7988 89
imp 7982 7989
imp 5962 7990
= 353 907
imp 7992 89
all 7993
imp 7994 89
imp 7995 89
imp 905 7996
imp 7997 89
imp 7878 7998
imp 1361 7999
all 8000
spec 8001 5 1696
spec 7991 1 8002
mp 311 8003 1696
* 351 938
s 8005
= 7 8006
imp 8007 89
all 8008
imp 8009 89
* 1 8006
+ 8011 5
= 1318 8012
imp 8013 89
all 8014
imp 8015 89
imp 8016 89
imp 8010 8017
imp 8018 89
imp 8019 7982
imp 5962 8020
imp 6951 7878
imp 1361 8022
all 8023
spec 8024 5 1696
spec 8021 1 8025
mp 311 8026 1696
mp 947 8027 1696
mp 7800 8004 8028
intro 8029
intro 8030
gen 8031
gen 8032
mp 7970 7975 8033
intro 8034
mp 7973 7974 8035
intro 8036
mp 7775 7966 8037
intro 8038
intro 8039
mp 7811 1696 1696
intro 8041
intro 8042
mp 7813 1696 8043
intro 8044
dne 8045
mp 7811 8040 8046
intro 8047
intro 7975
intro 8049
mp 7813 1696 8050
intro 8051
dne 8052
mp 7793 8048 8053
intro 8054
mp 7814 8055 1696
mp 7965 1696 8056
intro 8057
gen 8058
mp 7816 7940 8059
intro 8060
dne 8061
mp 7778 1696 8062
intro 8063
gen 8064
mp 7675 7753 8065
intro 8066
dne 8067
intro 8068
mp 7631 1696 1696
intro 8070
intro 8071
mp 7633 1696 8072
intro 8073
dne 8074
mp 7631 8069 8075
intro 8076
mp 7625 1696 1696
intro 8078
intro 8079
mp 7633 1696 8080
intro 8081
dne 8082
mp 7625 8077 8083
intro 8084
mp 7634 1696 1696
intro 8086
intro 8087
mp 7636 1696 8088
intro 8089
dne 8090
mp 7634 8085 8091
intro 8092
mp 474 1696 1696
intro 8094
intro 8095
mp 7636 1696 8096
intro 8097
dne 8098
mp 474 8093 8099
intro 8100
mp 7637 8101 1696
mp 7669 1696 8102
intro 8103
gen 8104
mp 7639 7656 8105
intro 8106
dne 8107
gen 8108
gen 8109
gen 8110
gen 8111
mp 931 7622 8112
intro 8113
= 174 132
imp 8115 89
all 8116
imp 8117 89
imp 914 7807
imp 8118 8119
all 8120
all 8121
imp 8122 89
all 8123
imp 8124 89
imp 508 8125
all 8126
= 25 17
imp 8128 89
all 8129
imp 8130 89
spec 8126 5 1696
spec 97 5 1696
mp 8131 8132 8133
intro 8134
= 174 779
imp 8136 89
all 8137
imp 8138 89
imp 8139 8119
all 8140
all 8141
imp 8142 89
all 8143
imp 8144 89
imp 642 8145
imp 8126 8146
all 8147
= 2 17
imp 8149 89
all 8150
imp 8151 89
imp 428 868
all 8153
all 8154
imp 8155 89
all 8156
imp 8157 89
imp 8152 8158
ind 8126
= 0 319
imp 8161 89
all 8162
imp 8163 89
imp 8164 89
imp 317 8165
imp 8166 89
imp 6582 8167
imp 428 8168
all 8169
all 8170
spec 8156 0 1696
= 174 17
imp 8173 89
all 8174
imp 8175 89
spec 186 5 1696
= 352 0
imp 8178 89
all 8179
imp 8180 89
imp 102 5970
imp 8181 8182
spec 5983 0 5984
spec 8183 5 8184
mp 428 8185 1696
spec 102 5 1696
mp 8152 8186 8187
mp 8176 8177 8188
intro 8189
dne 8190
intro 8191
intro 8192
gen 8193
gen 8194
mp 8171 8172 8195
intro 8196
intro 8197
mp 8159 8160 8198
mp 508 1696 1696
= 174 354
imp 8201 89
all 8202
imp 8203 89
imp 947 753
imp 8204 8205
all 8206
all 8207
imp 8208 89
all 8209
imp 8210 89
imp 6862 89
all 8212
imp 914 89
all 8214
imp 8215 89
= 938 319
imp 8217 89
all 8218
imp 8219 89
imp 8220 89
imp 317 8221
imp 8222 89
imp 8223 89
all 8224
imp 8225 89
all 8226
spec 559 353 1696
spec 8227 132 8228
spec 8216 5 8229
imp 6928 7885
imp 1008 8231
all 8232
all 8233
imp 8234 89
all 8235
imp 8236 89
* 779 353
s 8238
= 174 8239
imp 8240 89
all 8241
imp 8242 89
* 1 8239
+ 8244 17
= 5 8245
imp 8246 89
all 8247
imp 8248 89
imp 8249 89
imp 8243 8250
imp 8251 89
imp 7998 7885
imp 899 8253
all 8254
all 8255
imp 8256 89
imp 8252 8257
imp 8258 89
imp 8259 89
all 8260
= 461 353
imp 8262 89
all 8263
imp 8264 89
imp 2343 2352
imp 474 8266
all 8267
* 354 731
s 8269
= 174 8270
imp 8271 89
all 8272
imp 8273 89
* 1 8270
+ 8275 17
= 5 8276
imp 8277 89
all 8278
imp 8279 89
imp 8280 89
imp 8274 8281
imp 8282 89
= 731 940
imp 8284 89
all 8285
imp 8286 89
imp 8287 89
imp 937 8288
imp 8289 89
= 117 940
imp 8291 89
all 8292
imp 8293 89
imp 8294 89
imp 937 8295
imp 8296 89
imp 8290 8297
imp 311 8298
all 8299
all 8300
imp 8301 89
imp 8283 8302
imp 8303 89
imp 8304 89
all 8305
imp 8306 89
imp 2343 8307
imp 8268 8308
imp 8265 8309
= 461 731
imp 8311 89
all 8312
imp 8313 89
imp 508 2380
imp 474 8315
all 8316
= 5 7449
imp 8318 89
all 8319
imp 8320 89
imp 8321 89
imp 7448 8322
imp 8323 89
= 307 6921
imp 8325 89
all 8326
imp 8327 89
imp 8328 89
imp 6919 8329
imp 8330 89
= 117 6921
imp 8332 89
all 8333
imp 8334 89
imp 8335 89
imp 6919 8336
imp 8337 89
imp 8331 8338
imp 730 8339
all 8340
all 8341
imp 8342 89
imp 8324 8343
imp 8344 89
imp 8345 89
all 8346
imp 8347 89
imp 7823 8348
imp 8317 8349
imp 8314 8350
all 8351
= 327 739
imp 8353 89
all 8354
imp 8355 89
imp 8356 89
imp 737 8357
imp 8358 89
imp 8359 753
imp 730 8360
all 8361
all 8362
imp 8363 89
imp 726 8364
imp 8365 89
imp 8366 89
all 8367
imp 8368 89
imp 508 8369
imp 719 8370
imp 712 8371
all 8372
all 8373
spec 769 5 1696
spec 8374 117 8375
spec 8352 17 8376
spec 8310 1 8377
mp 583 8378 1696
= 8 307
imp 8380 89
all 8381
imp 8382 89
imp 8383 2352
imp 474 8384
spec 8385 1 1696
mp 474 8386 1696
= 133 731
imp 8388 89
all 8389
imp 8390 89
= 25 353
imp 8392 89
all 8393
imp 8394 89
imp 2339 113
imp 8395 8396
spec 130 1 1696
spec 129 117 8398
spec 8397 353 8399
mp 587 8400 1696
mp 8391 8401 1696
mp 7823 8387 8402
intro 8403
intro 8404
gen 8405
mp 594 8379 8406
= 1919 132
imp 8408 89
all 8409
imp 8410 89
imp 5966 113
imp 7068 8412
spec 129 731 8398
spec 8413 117 8414
* 779 307
s 8416
= 7 8417
imp 8418 89
all 8419
imp 8420 89
* 1 8417
+ 8422 5
= 327 8423
imp 8424 89
all 8425
imp 8426 89
imp 8427 89
imp 8421 8428
imp 8429 89
= 8 327
imp 8431 89
all 8432
imp 8433 89
imp 8430 8434
= 8 938
imp 8436 89
all 8437
imp 8438 89
imp 947 8439
all 8440
= 8 1318
imp 8442 89
all 8443
imp 8444 89
imp 7437 8445
all 8446
all 8447
spec 774 731 1696
spec 8448 353 8449
spec 8441 17 8450
spec 8435 1 8451
mp 6862 8452 1696
mp 8383 8415 8453
mp 8411 8454 1696
mp 587 8407 8455
imp 6951 8297
imp 4858 8457
all 8458
all 8459
imp 8460 89
all 8461
imp 8462 89
spec 8461 1 1696
= 5 353
imp 8465 89
= 352 307
imp 8467 89
all 8468
imp 8469 89
= 731 7550
imp 8471 89
all 8472
imp 8473 89
imp 8474 89
imp 7549 8475
imp 8476 89
= 132 7550
imp 8478 89
all 8479
imp 8480 89
imp 8481 89
imp 7549 8482
imp 8483 89
imp 8477 8484
imp 8470 8485
= 353 6921
imp 8487 89
all 8488
imp 8489 89
imp 8490 89
imp 6919 8491
imp 8492 89
imp 8331 8493
imp 1249 8494
all 8495
spec 8496 5 1696
spec 8486 1 8497
mp 899 8498 1696
* 351 1318
s 8500
= 7 8501
imp 8502 89
all 8503
imp 8504 89
* 1 8501
+ 8506 5
= 1567 8507
imp 8508 89
all 8509
imp 8510 89
imp 8511 89
imp 8505 8512
imp 8513 89
imp 8514 8477
imp 8470 8515
imp 6975 8331
imp 1249 8517
all 8518
spec 8519 5 1696
spec 8516 1 8520
mp 899 8521 1696
mp 6928 8522 1696
mp 7998 8499 8523
intro 8524
= 25 731
imp 8526 89
all 8527
imp 8528 89
spec 7071 353 7072
spec 7078 353 7079
mp 1008 8531 1696
mp 8529 8530 8532
mp 8466 8533 1696
mp 899 8525 8534
mp 7885 1696 8535
intro 8536
* 6 327
s 8538
= 174 8539
imp 8540 89
all 8541
imp 8542 89
* 1 8539
+ 8544 17
= 132 8545
imp 8546 89
all 8547
imp 8548 89
imp 8549 89
imp 8543 8550
imp 8551 89
subst 248 5 353 1696 2873
* 1004 938
s 8554
= 7 8555
imp 8556 89
all 8557
imp 8558 89
* 1 8555
+ 8560 5
= 1318 8561
imp 8562 89
all 8563
imp 8564 89
imp 8565 89
imp 8559 8566
imp 8567 89
* 1365 327
s 8569
= 7 8570
imp 8571 89
all 8572
imp 8573 89
* 1 8570
+ 8575 5
= 132 8576
imp 8577 89
all 8578
imp 8579 89
imp 8580 89
imp 8574 8581
imp 8582 89
= 780 8555
imp 8584 89
all 8585
imp 8586 89
+ 8560 132
= 1318 8588
imp 8589 89
all 8590
imp 8591 89
imp 8592 89
imp 8587 8593
imp 8594 89
* 1365 1318
s 8596
= 3602 8597
imp 8598 89
all 8599
imp 8600 89
* 1 8597
+ 8602 353
= 1567 8603
imp 8604 89
all 8605
imp 8606 89
imp 8607 89
imp 8601 8608
imp 8609 89
= 7 8597
imp 8611 89
all 8612
imp 8613 89
+ 8602 5
= 1567 8615
imp 8616 89
all 8617
imp 8618 89
imp 8619 89
imp 8614 8620
imp 8621 89
imp 8622 2344
imp 8610 8623
* 1951 1567
s 8625
= 174 8626
imp 8627 89
all 8628
imp 8629 89
* 1 8626
+ 8631 17
= 1931 8632
imp 8633 89
all 8634
imp 8635 89
imp 8636 89
imp 8630 8637
imp 8638 89
= 7 8626
imp 8640 89
all 8641
imp 8642 89
+ 8631 5
= 1931 8644
imp 8645 89
all 8646
imp 8647 89
imp 8648 89
imp 8643 8649
imp 8650 89
imp 8651 109
imp 8639 8652
all 8653
* 351 1931
s 8655
= 174 8656
imp 8657 89
all 8658
imp 8659 89
* 1 8656
+ 8661 17
= 2060 8662
imp 8663 89
all 8664
imp 8665 89
imp 8666 89
imp 8660 8667
imp 8668 89
= 7 8656
imp 8670 89
all 8671
imp 8672 89
+ 8661 5
= 2060 8674
imp 8675 89
all 8676
imp 8677 89
imp 8678 89
imp 8673 8679
imp 8680 89
imp 8681 109
imp 8669 8682
all 8683
all 8684
= 2170 681
imp 8686 89
all 8687
imp 8688 89
imp 8689 89
imp 679 8690
imp 8691 89
= 2170 834
imp 8693 89
all 8694
imp 8695 89
imp 8696 89
imp 833 8697
imp 8698 89
imp 8699 109
imp 8692 8700
all 8701
all 8702
all 8703
spec 847 938 1696
spec 8704 327 8705
spec 8685 353 8706
spec 8654 117 8707
spec 8624 1 8708
mp 8595 8709 1696
mp 8568 8710 1696
subst 8583 117 1 8711 1696
intro 8712
* 6 1318
s 8714
= 174 8715
imp 8716 89
all 8717
imp 8718 89
* 1 8715
+ 8720 17
= 1567 8721
imp 8722 89
all 8723
imp 8724 89
imp 8725 89
imp 8719 8726
imp 8727 89
= 1 731
refl 353
law 8730
subst 8729 353 5 8553 8731
subst 8728 5 353 8732 1696
mp 8568 8713 8733
subst 8552 353 5 8553 8734
mp 7885 1696 8735
intro 8736
mp 8466 8537 8737
intro 8738
dne 8739
intro 8740
intro 8741
gen 8742
gen 8743
mp 8234 8464 8744
intro 8745
intro 8746
mp 8256 1696 1696
intro 8748
intro 8749
mp 8258 1696 8750
intro 8751
dne 8752
mp 8256 8747 8753
intro 8754
mp 8252 1696 1696
intro 8756
intro 8757
mp 8258 1696 8758
intro 8759
dne 8760
mp 8252 8755 8761
intro 8762
mp 8259 8763 1696
mp 8463 1696 8764
intro 8765
gen 8766
mp 8261 8456 8767
intro 8768
dne 8769
mp 8237 1696 8770
intro 8771
gen 8772
mp 8213 8230 8773
intro 8774
dne 8775
mp 8211 1696 8776
intro 8777
gen 8778
mp 8124 8200 8779
intro 8780
dne 8781
intro 8782
= 25 173
imp 8784 89
all 8785
imp 8786 89
imp 191 113
imp 8787 8788
spec 129 198 8398
spec 8789 17 8790
spec 107 1 1696
mp 107 8791 8792
mp 642 8793 1696
mp 508 8783 8794
intro 8795
intro 8796
gen 8797
mp 8148 8199 8798
mp 8127 8135 8799
intro 8800
intro 8801
intro 8802
gen 8803
gen 8804
gen 8805
gen 8806
mp 881 8114 8807
intro 8808
+ 689 5
= 8810 353
imp 8811 89
all 8812
imp 8813 89
imp 8814 89
imp 833 8815
imp 8816 89
+ 689 17
= 8818 353
imp 8819 89
all 8820
imp 8821 89
imp 8822 89
imp 679 8823
imp 8824 89
= 352 8239
imp 8826 89
all 8827
imp 8828 89
* 8239 1
+ 8830 117
= 8831 731
imp 8832 89
all 8833
imp 8834 89
imp 8835 89
imp 8829 8836
imp 8837 89
= 7 8239
imp 8839 89
all 8840
imp 8841 89
+ 8830 5
= 8843 731
imp 8844 89
all 8845
imp 8846 89
imp 8847 89
imp 8842 8848
imp 8849 89
imp 8850 5494
imp 8838 8851
* 8270 1
+ 8853 17
= 8854 307
imp 8855 89
all 8856
imp 8857 89
imp 8858 89
imp 8274 8859
imp 8860 89
= 7 8270
imp 8862 89
all 8863
imp 8864 89
+ 8853 5
= 8866 307
imp 8867 89
all 8868
imp 8869 89
imp 8870 89
imp 8865 8871
imp 8872 89
imp 8873 109
imp 8861 8874
all 8875
= 804 327
imp 8877 89
all 8878
imp 8879 89
imp 8880 89
imp 803 8881
imp 8882 89
= 528 327
imp 8884 89
all 8885
imp 8886 89
imp 8887 89
imp 526 8888
imp 8889 89
imp 8890 109
imp 8883 8891
all 8892
all 8893
spec 823 132 1696
spec 8894 312 8895
spec 8876 5 8896
spec 8852 1 8897
+ 8244 5
= 731 8899
imp 8900 89
all 8901
imp 8902 89
imp 8903 89
imp 8842 8904
imp 8905 89
imp 8906 8850
* 733 1
+ 8908 5
= 8909 307
imp 8910 89
all 8911
imp 8912 89
imp 8913 89
imp 737 8914
imp 8915 89
imp 746 8916
all 8917
= 327 319
imp 8919 89
all 8920
imp 8921 89
imp 8922 89
imp 317 8923
imp 8924 89
= 542 327
imp 8926 89
all 8927
imp 8928 89
imp 8929 89
imp 317 8930
imp 8931 89
imp 8925 8932
all 8933
all 8934
spec 828 132 1696
spec 8935 117 8936
spec 8918 17 8937
spec 8907 5 8938
mp 688 8939 1696
mp 8825 8898 8940
spec 8907 1 8938
mp 841 8942 1696
mp 8817 8941 8943
intro 8944
intro 8945
gen 8946
gen 8947
gen 8948
gen 8949
gen 8950
mp 848 8809 8951
intro 8952
mp 317 1696 1696
intro 8954
intro 8955
mp 325 1696 8956
intro 8957
dne 8958
mp 317 1696 8959
mp 323 1696 1696
intro 8961
intro 8962
mp 325 1696 8963
intro 8964
dne 8965
spec 8820 1 1696
* 647 5
+ 8968 17
= 8969 1
= 1 353
refl 132
law 8972
subst 8971 132 319 1696 8973
= 8969 42
= 689 680
spec 66 313 1696
spec 8976 1 8977
refl 542
law 8979
subst 8975 541 318 8978 8980
subst 8970 319 132 8974 8981
mp 543 8967 8982
intro 8983
mp 8822 1696 8984
intro 8985
gen 8986
mp 322 8966 8987
intro 8988
dne 8989
mp 546 8960 8990
intro 8991
intro 8992
gen 8993
gen 8994
gen 8995
gen 8996
mp 829 8953 8997
intro 8998
imp 790 89
all 9000
+ 785 17
= 786 9002
+ 1 132
= 9004 5110
= 132 117
imp 9005 9006
= 5089 13
= 353 5
imp 9008 9009
all 9010
spec 46 117 1696
spec 9011 17 9012
spec 9007 785 9013
+ 5774 132
= 9015 1
= 731 1
* 354 1
+ 9018 117
+ 5774 117
= 9019 9020
imp 508 5494
imp 126 9022
spec 219 5 1696
spec 9023 1 9024
= 352 354
imp 9026 89
all 9027
imp 9028 89
= 780 1004
imp 9030 89
all 9031
imp 9032 89
+ 355 117
= 9034 731
+ 9018 132
= 9036 731
imp 9037 209
imp 9035 9038
imp 9033 9039
= 3602 1365
imp 9041 89
all 9042
imp 9043 89
+ 1253 132
= 9045 307
* 1004 1
+ 9047 353
= 9048 307
imp 9049 209
imp 9046 9050
imp 9044 9051
all 9052
= 3662 1951
imp 9054 89
all 9055
imp 9056 89
+ 1366 353
= 9058 327
* 1365 1
+ 9060 17
= 9061 327
imp 9062 209
imp 9059 9063
imp 9057 9064
all 9065
all 9066
= 780 2405
imp 9068 89
all 9069
imp 9070 89
+ 1952 117
= 9072 938
* 1951 1
+ 9074 17
= 9075 938
imp 9076 209
imp 9073 9077
imp 9071 9078
all 9079
all 9080
all 9081
= 786 1318
= 789 1318
imp 9084 209
imp 9083 9085
imp 784 9086
all 9087
all 9088
all 9089
all 9090
spec 798 353 1696
spec 9091 132 9092
spec 9082 17 9093
spec 9067 117 9094
spec 9053 1 9095
spec 9040 5 9096
mp 9029 9097 1696
mp 790 9098 1696
mp 787 9099 1696
mp 113 9025 9100
= 3602 1004
imp 9102 89
all 9103
imp 9104 89
= 9015 731
= 9019 731
imp 9107 508
imp 9106 9108
imp 9105 9109
= 3662 1365
imp 9111 89
all 9112
imp 9113 89
+ 1253 353
= 9115 307
+ 9047 132
= 9117 307
imp 9118 209
imp 9116 9119
imp 9114 9120
all 9121
= 3720 1951
imp 9123 89
all 9124
imp 9125 89
+ 1366 731
= 9127 327
imp 9128 9063
imp 9126 9129
all 9130
all 9131
spec 9082 117 9093
spec 9132 17 9133
spec 9122 5 9134
spec 9110 1 9135
mp 784 9136 1696
mp 787 9137 1696
mp 790 9138 1696
mp 209 9101 9139
subst 248 5 1 9140 2873
subst 263 1 5 9141 1745
refl 9002
law 9143
subst 9021 5 1 9142 9144
= 1 9034
refl 789
law 9147
subst 9146 789 353 1696 9148
subst 9017 789 9002 9145 9149
subst 9016 353 9002 9150 1696
mp 9003 9014 9151
mp 5649 1696 9152
intro 9153
gen 9154
mp 9001 1696 9155
intro 9156
dne 9157
mp 37 1696 9158
intro 9159
gen 9160
mp 807 1696 9161
intro 9162
dne 9163
intro 9164
mp 815 1696 1696
intro 9166
intro 9167
mp 817 1696 9168
intro 9169
dne 9170
mp 815 9165 9171
intro 9172
mp 526 1696 1696
intro 9174
intro 9175
mp 817 1696 9176
intro 9177
dne 9178
mp 526 9173 9179
intro 9180
mp 818 9181 1696
intro 9182
mp 808 1696 1696
intro 9184
intro 9185
mp 810 1696 9186
intro 9187
dne 9188
mp 808 9183 9189
intro 9190
mp 803 1696 1696
intro 9192
intro 9193
mp 810 1696 9194
intro 9195
dne 9196
mp 803 9191 9197
intro 9198
mp 811 9199 1696
intro 9200
intro 9201
gen 9202
gen 9203
gen 9204
gen 9205
mp 824 8999 9206
intro 9207
s 9015
+ 9209 1
= 9210 9015
imp 9211 89
all 9212
imp 9213 89
spec 186 786 1696
+ 9034 1
= 9216 9015
imp 9217 89
all 9218
imp 9219 89
= 9210 9034
imp 9221 89
all 9222
imp 9223 89
+ 6141 353
s 9225
+ 9226 1
* 1004 17
+ 9228 132
= 9227 9229
imp 9230 89
all 9231
imp 9232 89
+ 9229 1
= 9234 5
imp 9235 89
all 9236
imp 9237 89
= 9227 5
imp 9239 89
all 9240
imp 9241 89
imp 9238 9242
imp 9233 9243
* 1365 132
+ 9245 731
s 9246
+ 9247 1
= 9248 17
imp 9249 89
all 9250
imp 9251 89
= 9248 5
imp 9253 89
all 9254
imp 9255 89
imp 113 9256
imp 9252 9257
all 9258
s 786
spec 130 9260 1696
spec 9259 789 9261
spec 9244 786 9262
+ 5774 354
+ 9264 1
= 9265 9034
imp 9266 89
all 9267
imp 9268 89
= 9210 9264
imp 9270 89
all 9271
imp 9272 89
+ 6141 1004
= 9227 9274
imp 9275 89
all 9276
imp 9277 89
+ 9274 1
= 9279 5
imp 9280 89
all 9281
imp 9282 89
imp 9283 9242
imp 9278 9284
+ 785 779
spec 9259 9286 9261
spec 9285 789 9287
+ 5774 779
+ 9289 1
= 9290 9264
imp 9291 89
all 9292
imp 9293 89
= 9210 9289
imp 9295 89
all 9296
imp 9297 89
+ 6141 354
= 9227 9299
imp 9300 89
all 9301
imp 9302 89
+ 9299 1
= 9304 5
imp 9305 89
all 9306
imp 9307 89
imp 9308 9242
imp 9303 9309
+ 785 351
spec 9259 9311 9261
spec 9310 9286 9312
= 9260 9311
= 9209 1
imp 9315 9242
spec 115 9260 1696
spec 9316 9311 9317
= 1 9289
addS 785 117
law 9320
refl 9311
law 9322
subst 9319 9311 9260 9321 9323
mp 9314 9318 9324
mp 9298 9313 9325
+ 5774 1
= 9327 5774
imp 9328 89
all 9329
imp 9330 89
+ 6141 1
= 9332 6141
imp 9333 89
all 9334
imp 9335 89
= 3602 5
imp 9337 89
all 9338
imp 9339 89
+ 6141 5
= 9304 9341
imp 9342 89
all 9343
imp 9344 89
imp 9340 9345
imp 9336 9346
+ 9245 1
= 9348 9245
imp 9349 89
all 9350
imp 9351 89
+ 9245 17
+ 9353 1
+ 9245 5
= 9354 9355
imp 9356 89
all 9357
imp 9358 89
imp 113 9359
imp 9352 9360
all 9361
+ 7250 1
= 9363 117
imp 9364 89
all 9365
imp 9366 89
+ 7250 17
+ 9368 1
= 9369 140
imp 9370 89
all 9371
imp 9372 89
imp 113 9373
imp 9367 9374
all 9375
all 9376
spec 149 785 1696
spec 9377 785 9378
spec 9362 351 9379
spec 9347 779 9380
spec 97 785 1696
mp 9331 9381 9382
mp 784 9383 1696
mp 9294 9326 9384
mp 9273 9288 9385
+ 355 1
= 9387 9034
imp 9388 89
all 9389
imp 9390 89
= 9265 355
imp 9392 89
all 9393
imp 9394 89
= 9279 9228
imp 9396 89
all 9397
imp 9398 89
+ 9228 1
= 9400 5
imp 9401 89
all 9402
imp 9403 89
imp 9404 9283
imp 9399 9405
+ 9245 1365
+ 9407 1
= 9408 17
imp 9409 89
all 9410
imp 9411 89
= 9408 5
imp 9413 89
all 9414
imp 9415 89
imp 113 9416
imp 9412 9417
all 9418
spec 130 9286 1696
spec 9419 788 9420
spec 9406 789 9421
* 354 173
+ 9423 1
= 9424 355
imp 9425 89
all 9426
imp 9427 89
= 9265 9423
imp 9429 89
all 9430
imp 9431 89
* 1004 351
= 9279 9433
imp 9434 89
all 9435
imp 9436 89
+ 9433 1
= 9438 5
imp 9439 89
all 9440
imp 9441 89
imp 9442 9283
imp 9437 9443
* 779 6
spec 9419 9445 9420
spec 9444 788 9446
= 9286 9445
= 9264 1
imp 9449 9283
spec 115 9286 1696
spec 9450 9445 9451
= 1 9423
mulS 779 5
law 9454
refl 9445
law 9456
subst 9453 9445 9286 9455 9457
mp 9448 9452 9458
mp 9432 9447 9459
= 9438 1253
imp 9461 89
all 9462
imp 9463 89
imp 5970 9464
imp 6140 9465
= 3720 1365
imp 9467 89
all 9468
imp 9469 89
* 1365 17
+ 9471 1
= 9472 1366
imp 9473 89
all 9474
imp 9475 89
imp 113 9476
imp 9470 9477
all 9478
= 7149 117
imp 9480 89
all 9481
imp 9482 89
* 1951 17
+ 9484 1
= 9485 153
imp 9486 89
all 9487
imp 9488 89
imp 113 9489
imp 9483 9490
all 9491
all 9492
spec 162 779 1696
spec 9493 779 9494
spec 9479 6 9495
spec 9466 1 9496
mp 6136 9497 6174
mp 191 9498 1696
mp 9428 9460 9499
mp 9395 9422 9500
= 789 789
spec 9389 17 1696
mp 9502 9503 9148
intro 9504
mp 9391 9501 9505
mp 9269 9386 9506
mp 9224 9263 9507
= 789 786
= 9034 1
imp 9510 9238
spec 115 789 1696
spec 9511 786 9512
= 1 9015
refl 786
law 9515
subst 9514 786 353 1696 9516
subst 9510 353 786 9517 1696
mp 9509 9513 9518
mp 9220 9508 9519
mp 9214 9215 9520
intro 9521
imp 209 89
spec 777 1 1696
spec 776 5 9524
mp 9523 9525 1696
mp 191 9522 9526
intro 9527
dne 9528
intro 9529
intro 9530
intro 9531
gen 9532
gen 9533
gen 9534
gen 9535
gen 9536
gen 9537
mp 799 9208 9538
intro 9539
imp 263 89
spec 215 1 1696
spec 214 5 9542
imp 512 508
spec 211 5 1696
spec 9544 1 9545
mp 205 9546 1696
mp 209 9543 9547
imp 5494 126
spec 115 5 1696
spec 9549 1 9550
subst 263 1 5 1696 1745
mp 109 9551 9552
mp 113 1696 9553
intro 9554
mp 9541 9548 9555
intro 9556
gen 9557
gen 9558
mp 778 9540 9559
intro 9560
+ 5 318
= 9562 132
spec 8393 318 1696
* 5 647
+ 17 9565
= 9566 1
= 25 42
spec 15 5 1696
spec 9568 318 9569
subst 9567 319 132 8974 9570
mp 9563 9564 9571
intro 9572
mp 8395 1696 9573
intro 9574
gen 9575
mp 322 8966 9576
intro 9577
dne 9578
intro 9579
gen 9580
gen 9581
gen 9582
gen 9583
mp 775 9561 9584
intro 9585
= 7 132
imp 9587 89
all 9588
imp 9589 89
* 6 353
s 9591
* 9592 1
* 8239 17
s 9594
= 9593 9595
imp 9596 89
all 9597
imp 9598 89
imp 9590 9599
all 9600
imp 9601 89
all 9602
imp 209 591
imp 474 9604
all 9605
* 6 731
s 9607
* 9608 1
* 6849 17
s 9610
= 9609 9611
imp 9612 89
all 9613
imp 9614 89
imp 642 9615
all 9616
imp 9617 89
all 9618
imp 9619 89
imp 9606 9620
imp 583 9621
spec 661 17 1696
spec 9622 5 9623
mp 712 9624 1696
mp 719 9625 1696
+ 8244 117
= 5 9627
imp 9628 89
all 9629
imp 9630 89
imp 9631 89
imp 8829 9632
imp 9633 89
imp 914 7885
imp 899 9635
all 9636
all 9637
imp 9638 89
imp 9634 9639
imp 9640 89
imp 9641 89
all 9642
imp 9643 89
s 8968
* 646 353
+ 9646 17
* 9645 9647
+ 353 9648
= 9649 681
imp 9650 89
all 9651
imp 9652 89
imp 9653 89
imp 679 9654
imp 9655 89
* 8270 117
s 9657
* 8269 307
+ 9659 132
* 9658 9660
+ 307 9661
= 9662 739
imp 9663 89
all 9664
imp 9665 89
imp 9666 89
imp 737 9667
imp 9668 89
imp 746 9669
imp 730 9670
all 9671
all 9672
imp 9673 89
imp 9656 9674
imp 9675 89
s 541
* 312 132
+ 9678 5
* 9677 9679
+ 132 9680
spec 9642 9681 1696
= 25 646
imp 9683 89
all 9684
imp 9685 89
imp 126 7077
spec 180 5 1696
spec 9687 312 9688
= 133 646
imp 9690 89
all 9691
imp 9692 89
imp 2339 126
imp 2706 9694
imp 113 852
imp 1398 9696
all 9697
spec 130 5 1696
spec 9698 117 9699
spec 9695 312 9700
mp 2335 9701 1696
+ 6747 1
= 9703 646
imp 9704 89
all 9705
imp 9706 89
= 133 6747
imp 9708 89
all 9709
imp 9710 89
* 51 353
= 1413 9712
imp 9713 89
all 9714
imp 9715 89
+ 9712 1
= 9717 5
imp 9718 89
all 9719
imp 9720 89
imp 9721 2339
imp 9716 9722
imp 113 7682
imp 2442 9724
all 9725
spec 130 117 1696
spec 9726 6269 9727
spec 9723 312 9728
= 117 6269
imp 2344 2339
spec 115 117 1696
spec 9731 6269 9732
= 1 6747
spec 56 117 1696
refl 6269
law 9736
subst 9734 6269 117 9735 9737
mp 9730 9733 9738
mp 9711 9729 9739
= 133 132
imp 9741 89
all 9742
imp 9743 89
= 461 351
imp 9745 89
all 9746
imp 9747 89
= 461 779
imp 9749 89
all 9750
imp 9751 89
= 9717 785
imp 9753 89
all 9754
imp 9755 89
imp 2339 9756
imp 9752 9757
= 461 354
imp 9759 89
all 9760
imp 9761 89
+ 2295 1
= 9763 355
imp 9764 89
all 9765
imp 9766 89
imp 113 9767
imp 9762 9768
all 9769
= 9763 153
imp 9771 89
all 9772
imp 9773 89
imp 113 9774
imp 712 9775
all 9776
all 9777
spec 162 51 1696
spec 9778 173 9779
spec 9770 117 9780
spec 9758 117 9781
spec 465 17 1696
mp 9748 9782 9783
spec 97 117 1696
mp 9744 9784 9785
mp 9707 9740 9786
mp 9693 9702 9787
mp 9686 9689 9788
mp 679 1696 9789
* 1 9679
+ 9791 132
* 9792 313
+ 9793 5
= 9681 9794
spec 9651 9792 1696
s 689
* 9797 9647
+ 353 9798
* 1 9647
+ 9800 353
* 9801 647
+ 9802 17
= 9799 9803
s 8830
* 8238 731
+ 9806 5
* 9805 9807
+ 731 9808
* 1 9807
+ 9810 731
* 9811 8239
+ 9812 5
= 9809 9813
all 9814
s 8853
* 8269 17
+ 9817 5
* 9816 9818
+ 17 9819
* 1 9818
+ 9821 17
* 9822 8270
+ 9823 5
= 9820 9824
all 9825
all 9826
spec 674 312 1696
spec 9827 132 9828
spec 9815 5 9829
spec 9804 1 9830
mp 9795 9796 9831
intro 9832
mp 9653 9790 9833
intro 9834
mp 9656 1696 9835
= 8908 9661
imp 9837 89
all 9838
imp 9839 89
* 7412 1
= 9841 5
imp 9842 89
all 9843
imp 9844 89
+ 327 5
= 9846 7449
imp 9847 89
all 9848
imp 9849 89
imp 9850 89
imp 7448 9851
imp 9852 89
imp 9845 9853
imp 7456 9854
+ 9806 117
* 9595 9856
= 174 7458
imp 9858 89
all 9859
imp 9860 89
+ 7463 17
= 938 9862
imp 9863 89
all 9864
imp 9865 89
imp 9866 89
imp 9861 9867
imp 9868 89
* 7458 1
= 9870 5
imp 9871 89
all 9872
imp 9873 89
+ 938 5
= 9875 9862
imp 9876 89
all 9877
imp 9878 89
imp 9879 89
imp 9861 9880
imp 9881 89
imp 9874 9882
imp 9869 9883
all 9884
= 174 8006
imp 9886 89
all 9887
imp 9888 89
+ 8011 17
= 1318 9890
imp 9891 89
all 9892
imp 9893 89
imp 9894 89
imp 9889 9895
imp 9896 89
* 8006 1
= 9898 5
imp 9899 89
all 9900
imp 9901 89
+ 1318 5
= 9903 9890
imp 9904 89
all 9905
imp 9906 89
imp 9907 89
imp 9889 9908
imp 9909 89
imp 9902 9910
imp 9897 9911
all 9912
all 9913
= 1567 681
imp 9915 89
all 9916
imp 9917 89
imp 9918 89
imp 679 9919
imp 9920 89
+ 1567 5
= 9922 681
imp 9923 89
all 9924
imp 9925 89
imp 9926 89
imp 679 9927
imp 9928 89
imp 693 9929
imp 9921 9930
all 9931
all 9932
all 9933
spec 707 731 1696
spec 9934 353 9935
spec 9914 5 9936
spec 9885 1 9937
spec 9855 9857 9938
mp 746 9939 1696
= 8908 9658
imp 9941 89
all 9942
imp 9943 89
* 1004 307
s 9945
* 9946 132
s 9947
= 9841 9948
imp 9949 89
all 9950
imp 9951 89
* 9948 5
= 9841 9953
imp 9954 89
all 9955
imp 9956 89
imp 9952 9957
= 9870 17
imp 9959 89
all 9960
imp 9961 89
= 9870 69
imp 9963 89
all 9964
imp 9965 89
imp 9962 9966
all 9967
spec 493 9592 1696
spec 9968 9595 9969
spec 9958 9856 9970
= 7 731
imp 9972 89
all 9973
imp 9974 89
* 6 307
s 9976
* 9977 1
= 9978 9948
imp 9979 89
all 9980
imp 9981 89
imp 9975 9982
spec 9983 5 1696
mp 730 9984 1696
mp 9944 9971 9985
mp 9840 9940 9986
intro 9987
intro 9988
gen 9989
gen 9990
mp 9673 9836 9991
intro 9992
mp 9676 9682 9993
intro 9994
mp 9644 1696 9995
intro 9996
gen 9997
mp 9603 9626 9998
intro 9999
dne 10000
intro 10001
intro 10002
intro 10003
gen 10004
gen 10005
gen 10006
gen 10007
mp 770 9586 10008
intro 10009
mp 679 1696 1696
intro 10011
intro 10012
mp 687 1696 10013
intro 10014
dne 10015
mp 679 1696 10016
mp 685 1696 1696
intro 10018
intro 10019
mp 687 1696 10020
intro 10021
dne 10022
+ 731 17
= 10024 9627
imp 10025 89
all 10026
imp 10027 89
= 8830 17
imp 10029 89
all 10030
+ 307 117
+ 8275 132
= 10032 10033
imp 10034 89
all 10035
imp 10036 89
* 8 8239
+ 10038 117
= 10024 10039
spec 10035 8 1696
* 18 8270
+ 10042 132
= 5110 10043
* 5 8239
+ 10045 117
= 1 307
refl 731
law 10048
subst 10047 731 10046 1696 10049
* 17 8270
+ 10051 132
+ 10052 1
= 10053 10043
* 8270 5
= 1 10055
refl 8830
law 10057
subst 10056 8830 17 1696 10058
subst 5652 17 8830 10059 5660
+ 10052 10055
= 10061 1
* 1 4168
* 5 4168
+ 429 117
+ 10064 10065
+ 5 10066
+ 4159 10067
+ 10063 10068
+ 1 10069
= 1 10043
= 10043 1
+ 10064 429
+ 5 10073
+ 4159 10074
+ 10063 10075
+ 1 10076
+ 10077 117
* 353 731
* 5 10079
* 17 10079
+ 10081 5650
+ 17 10082
+ 1057 10083
+ 10080 10084
+ 5 10085
+ 10086 132
= 10087 1
+ 10076 117
+ 1 10089
+ 10085 132
+ 5 10091
= 10092 8
= 10091 1
+ 10075 117
+ 10063 10095
+ 10084 132
+ 10080 10097
+ 10080 1
= 10098 10099
= 10097 1
+ 10074 117
+ 4159 10102
+ 10083 132
+ 1057 10104
+ 1057 1
= 10105 10106
= 10104 1
+ 10073 117
+ 5 10109
+ 10082 132
+ 17 10111
= 10112 25
+ 10082 1
+ 5650 1
+ 10081 10115
= 10114 10116
* 731 307
* 117 10118
+ 10119 5
+ 10120 1
+ 10119 8
= 10121 10122
all 10123
spec 23 10064 1696
spec 10124 429 10125
spec 10117 117 10126
refl 10110
law 10128
subst 10113 10109 10066 10127 10129
+ 10083 1
+ 17 10114
= 10131 10132
+ 117 8
= 164 10134
all 10135
spec 23 5 1696
spec 10136 10073 10137
spec 10133 117 10138
subst 10108 10110 10067 10130 10139
refl 10103
law 10141
subst 10107 10102 10067 10140 10142
+ 10084 1
+ 1057 10131
= 10144 10145
+ 3483 5
+ 10147 1
+ 3483 8
= 10148 10149
all 10150
spec 23 4159 1696
spec 10151 10074 10152
spec 10146 117 10153
subst 10101 10103 10068 10143 10154
refl 10096
law 10156
subst 10100 10095 10068 10155 10157
+ 10085 1
+ 10080 10144
= 10159 10160
* 17 10118
+ 10162 5
+ 10163 1
+ 10162 8
= 10164 10165
all 10166
spec 23 10063 1696
spec 10167 10075 10168
spec 10161 117 10169
subst 10094 10096 10069 10158 10170
refl 10090
law 10172
subst 10093 10089 10069 10171 10173
+ 10086 1
+ 5 10159
= 10175 10176
spec 23 1 1696
spec 22 10076 10178
spec 10177 117 10179
subst 10088 10090 10070 10174 10180
= 10043 9004
= 10042 1
+ 4168 353
+ 51 10184
* 13 10185
+ 5 17
+ 10079 731
+ 51 10188
* 10187 10189
= 10190 1
+ 10063 4159
+ 1 10192
+ 10193 10074
+ 10080 1057
+ 5 10195
+ 10196 10083
= 10197 1
+ 10192 10074
+ 1 10199
+ 10195 10083
+ 5 10201
= 10202 8
+ 10195 1
+ 10080 10106
= 10204 10205
spec 10167 4159 10168
spec 10206 10074 10207
refl 10200
law 10209
subst 10203 10199 10076 10208 10210
+ 10196 1
+ 5 10204
= 10212 10213
spec 22 10192 10178
spec 10214 10074 10215
subst 10198 10200 10077 10211 10216
* 1 10185
* 5 10185
+ 10218 10219
* 5 10189
* 17 10189
+ 10221 10222
= 10223 1
+ 10193 10219
+ 10196 10222
= 10226 10212
= 10222 1
* 5 51
* 5 10184
+ 10229 10230
* 17 51
* 17 10188
+ 10232 10233
= 10234 1
+ 5 10230
+ 17 10233
= 10237 25
+ 10079 1
* 17 10239
+ 10081 70
= 10240 10241
* 117 8
+ 153 394
= 10243 10244
all 10245
spec 74 5 1696
spec 10246 4168 10247
spec 10242 353 10248
refl 10236
law 10250
subst 10238 10230 10073 10249 10251
+ 1 10233
= 10234 10253
refl 10231
law 10255
subst 10254 10229 5 4804 10256
subst 10235 10236 10074 10252 10257
* 17 461
+ 10232 70
= 10259 10260
spec 10246 51 10247
spec 10261 10184 10262
subst 10228 10231 10074 10258 10263
refl 10225
law 10265
subst 10227 10219 10074 10264 10266
+ 1 10222
= 10223 10268
= 10221 1
* 1 10184
+ 52 10271
* 5 10188
+ 10229 10273
= 10274 1
+ 1 10271
+ 5 10273
= 10277 8
* 5 10239
+ 10080 59
= 10279 10280
spec 74 1 1696
spec 73 4168 10282
spec 10281 353 10283
refl 10276
law 10285
subst 10278 10271 10192 10284 10286
+ 1 10273
= 10274 10288
spec 53 1 1696
refl 10272
law 10291
subst 10289 52 1 10290 10292
subst 10275 10276 10193 10287 10293
* 5 461
+ 10229 59
= 10295 10296
spec 73 51 10282
spec 10297 10184 10298
subst 10270 10272 10193 10294 10299
refl 10220
law 10301
subst 10269 10218 10193 10300 10302
subst 10224 10225 10194 10267 10303
* 10187 1
+ 59 70
= 10305 10306
spec 80 1 1696
spec 79 5 10308
spec 10307 10185 10309
subst 10191 10220 10194 10304 10310
subst 10191 10194 10077 10217 10311
* 13 8239
* 10187 8270
= 10314 10305
= 8270 1
+ 10184 51
+ 10188 51
= 10318 1
+ 51 353
+ 4168 10320
+ 10079 461
+ 51 10239
= 10322 10323
+ 10118 8
+ 10118 1
+ 5 10326
= 10325 10327
all 10328
spec 34 4168 1696
spec 10329 51 10330
spec 10324 353 10331
+ 4168 5153
+ 731 51
+ 10079 10334
= 10335 10239
+ 1 731
= 1559 10337
spec 15 353 1696
spec 10338 51 10339
refl 10333
law 10341
subst 10336 5153 10320 10340 10342
+ 10188 1
+ 10079 1559
= 10344 10345
+ 10118 5
+ 10347 1
= 10348 10325
all 10349
spec 23 4168 1696
spec 10350 353 10351
spec 10346 51 10352
subst 10319 10333 10321 10343 10353
subst 10319 10321 10185 10332 10354
s 10184
= 1 10318
+ 10184 0
s 10358
+ 10188 0
s 10360
= 10361 198
add0 10184
law 10363
refl 10359
law 10365
subst 10362 10358 10184 10364 10366
addS 10184 0
law 10368
subst 10319 10359 10356 10367 10369
refl 10317
law 10371
subst 10357 10317 10356 10370 10372
= 8270 198
= 8269 1
* 5139 353
* 10320 731
= 10377 1
+ 353 4168
spec 10338 4168 10339
+ 9712 4168
* 51 731
+ 10382 10079
+ 1 10079
= 10383 10384
spec 56 353 1696
refl 10381
law 10387
subst 10385 9712 353 10386 10388
* 10320 1
+ 55 1352
= 10390 10391
+ 51 5
* 10393 1
+ 55 59
= 10394 10395
all 10396
spec 80 51 1696
spec 10397 132 10398
spec 10392 353 10399
subst 10378 10381 10379 10389 10400
subst 10378 10379 10184 10380 10401
= 8269 4890
= 354 1
= 1 5153
= 5153 1
+ 132 0
s 10407
= 4729 198
add0 132
law 10410
refl 10408
law 10412
subst 10409 10407 132 10411 10413
addS 132 0
law 10415
subst 10406 10408 779 10414 10416
refl 5151
law 10418
subst 10405 5151 779 10417 10419
subst 10404 5151 5139 5156 10420
refl 8238
law 10422
subst 10403 779 5139 10421 10423
subst 10375 10376 10184 10402 10424
refl 8239
law 10426
subst 10374 8238 10184 10425 10427
subst 10316 10356 10317 10373 10428
subst 10316 10317 10185 10355 10429
refl 10313
law 10431
subst 10315 8239 10185 10430 10432
= 10042 8275
spec 9568 1 9569
refl 10038
law 10436
subst 10434 8 13 10435 10437
subst 10183 10313 10186 10433 10438
subst 10183 10186 10077 10312 10439
refl 10039
law 10441
subst 10182 10038 10077 10440 10442
subst 10072 10078 10070 10181 10443
subst 10071 10039 10070 10444 10442
+ 10067 10193
+ 5650 132
+ 10081 10447
+ 17 10448
+ 10449 10196
= 10450 1
+ 4159 10066
+ 10063 10452
+ 1 10453
+ 5 10454
+ 1057 10448
+ 10080 10456
+ 5 10457
+ 17 10458
= 10459 1
+ 5 10453
+ 1 10461
+ 17 10457
+ 5 10463
= 10464 8
= 10463 1
+ 5 10452
+ 10063 10467
+ 17 10456
+ 10080 10469
= 10470 10099
+ 17 10106
+ 1057 25
= 10472 10473
+ 5 118
= 10134 10475
all 10476
spec 34 5 1696
spec 10477 4159 10478
spec 10474 10066 10479
refl 10468
law 10481
subst 10471 10467 10068 10480 10482
+ 17 10099
+ 10080 25
= 10484 10485
spec 10477 10063 10478
spec 10486 10452 10487
subst 10466 10468 10069 10483 10488
refl 10462
law 10490
subst 10465 10461 10069 10489 10491
spec 10477 1 10478
spec 32 10453 10493
subst 10460 10462 10070 10492 10494
+ 10066 10193
+ 5 10496
+ 10448 10196
+ 17 10498
= 10499 25
= 10498 1
+ 4159 10065
+ 10063 10502
+ 1 10503
+ 10064 10504
+ 1057 10447
+ 10080 10506
+ 5 10507
+ 10081 10508
= 10509 1
+ 10064 10503
+ 1 10511
+ 10081 10507
+ 5 10513
= 10514 8
= 10513 1
+ 10064 10502
+ 10063 10517
+ 10081 10506
+ 10080 10519
= 10520 10099
+ 10081 10106
+ 10081 1
+ 1057 10523
= 10522 10524
+ 10119 1
+ 5 10526
= 10122 10527
all 10528
spec 34 10064 1696
spec 10529 4159 10530
spec 10525 10065 10531
refl 10518
law 10533
subst 10521 10517 10452 10532 10534
+ 10081 10099
+ 10080 10523
= 10536 10537
spec 10529 10063 10530
spec 10538 10502 10539
subst 10516 10518 10453 10535 10540
refl 10512
law 10542
subst 10515 10511 10453 10541 10543
+ 10081 8
+ 5 10523
= 10545 10546
spec 10529 1 10530
spec 10547 10503 10548
subst 10510 10512 10454 10544 10549
+ 10065 10193
+ 10064 10551
+ 10447 10196
+ 10081 10553
= 10554 10523
= 10553 1
+ 4159 117
+ 10063 10557
+ 1 10558
+ 429 10559
+ 1057 132
+ 10080 10561
+ 5 10562
+ 5650 10563
= 10564 1
+ 429 10558
+ 1 10566
+ 5650 10562
+ 5 10568
= 10569 8
= 10568 1
+ 429 10557
+ 10063 10572
+ 5650 10561
+ 10080 10574
= 10575 10099
+ 5650 10106
+ 1057 10115
= 10577 10578
+ 6469 8
+ 6469 1
+ 5 10581
= 10580 10582
all 10583
spec 34 429 1696
spec 10584 4159 10585
spec 10579 117 10586
refl 10573
law 10588
subst 10576 10572 10502 10587 10589
+ 5650 10099
+ 10080 10115
= 10591 10592
spec 10584 10063 10585
spec 10593 10557 10594
subst 10571 10573 10503 10590 10595
refl 10567
law 10597
subst 10570 10566 10503 10596 10598
+ 5650 8
+ 5 10115
= 10600 10601
spec 10584 1 10585
spec 10602 10558 10603
subst 10565 10567 10504 10599 10604
+ 117 10193
+ 429 10606
+ 132 10196
+ 5650 10608
= 10609 10115
= 10608 1
+ 117 10192
+ 1 10612
+ 132 10195
+ 5 10614
= 10615 8
= 10614 1
+ 117 4159
+ 10063 10618
+ 132 1057
+ 10080 10620
= 10621 10099
= 133 9004
spec 15 117 1696
spec 10623 4159 10624
refl 10619
law 10626
subst 10622 10618 10557 10625 10627
+ 132 10099
+ 10080 133
= 10629 10630
+ 353 8
+ 5 1413
= 10632 10633
all 10634
spec 34 117 1696
spec 10635 10063 10636
spec 10631 4159 10637
subst 10617 10619 10558 10628 10638
refl 10613
law 10640
subst 10616 10612 10558 10639 10641
spec 10635 1 10636
spec 5146 10192 10643
subst 10611 10613 10559 10642 10644
refl 10607
law 10646
subst 10610 10606 10559 10645 10647
+ 10447 1
+ 5650 133
= 10649 10650
+ 6469 5
+ 10652 1
= 10653 10580
all 10654
spec 23 429 1696
spec 10655 117 10656
spec 10651 10193 10657
subst 10556 10607 10560 10648 10658
subst 10556 10560 10504 10605 10659
refl 10552
law 10661
subst 10555 10551 10504 10660 10662
+ 10448 1
+ 10081 10649
= 10664 10665
spec 10124 10065 10125
spec 10666 10193 10667
subst 10501 10552 10505 10663 10668
subst 10501 10505 10454 10550 10669
refl 10497
law 10671
subst 10500 10496 10454 10670 10672
+ 10449 1
+ 17 10664
= 10674 10675
spec 10136 10066 10137
spec 10676 10193 10677
subst 10451 10497 10455 10673 10678
subst 10451 10455 10070 10495 10679
+ 10067 8830
+ 10449 10055
= 10682 10674
= 10055 1
* 10185 1
* 10189 5
= 10686 1
* 10184 1
+ 55 10688
* 10188 5
+ 292 10690
= 10691 1
+ 1 10688
+ 5 10690
= 10694 8
= 10690 1
+ 4218 1352
* 10079 5
+ 10698 6392
= 10699 1
+ 10063 1352
+ 10080 6392
= 10702 10099
= 1610 4890
spec 66 353 1696
spec 10704 1 10705
refl 10701
law 10707
subst 10703 1352 4159 10706 10708
+ 1 6392
= 10699 10710
= 10698 1
* 132 4159
* 353 1057
= 10714 1
* 2912 353
* 429 1
* 5 1352
= 10717 10718
spec 85 132 5020
spec 10719 353 10720
* 1494 353
* 4199 731
= 10723 4890
spec 4160 1 4161
refl 10722
law 10726
subst 10724 1494 2912 10725 10727
= 1 10723
spec 6396 1 6397
spec 4202 353 10730
subst 10729 10722 10713 10731 10727
subst 10715 10722 10716 10728 10732
subst 10715 10716 10063 10721 10733
* 353 6392
= 10735 1352
refl 4219
law 10737
subst 10736 1352 4159 10706 10738
* 10079 1
* 353 1610
= 10740 10741
spec 6396 353 6397
spec 10742 1 10743
subst 10712 4219 10713 10739 10744
subst 10712 10713 10063 10734 10745
refl 10697
law 10747
subst 10711 4218 10063 10746 10748
subst 10700 10701 10192 10709 10749
* 10188 1
+ 10740 1610
= 10751 10752
* 10347 1
* 10118 1
+ 10755 59
= 10754 10756
all 10757
spec 80 4168 1696
spec 10758 353 10759
spec 10753 1 10760
subst 10696 10697 10192 10750 10761
refl 10693
law 10763
subst 10695 10688 10192 10762 10764
+ 1 10690
= 10691 10766
spec 56 1 1696
refl 10689
law 10769
subst 10767 55 1 10768 10770
subst 10692 10693 10193 10765 10771
* 10189 1
+ 55 10751
= 10773 10774
spec 10397 10184 10398
spec 10775 1 10776
subst 10687 10689 10193 10772 10777
= 10055 64
subst 10779 8239 10185 10430 10058
subst 10684 10685 10193 10778 10780
refl 10681
law 10782
subst 10683 8830 10193 10781 10783
+ 1 10055
= 10061 10785
= 10052 1
= 10052 9004
= 10051 1
= 10051 70
refl 10045
law 10791
subst 10790 8239 10185 10430 10792
subst 10789 10219 10074 10264 10793
refl 10046
law 10795
subst 10788 10045 10074 10794 10796
subst 10787 10102 10067 10140 10797
+ 10046 8830
refl 10799
law 10800
subst 10786 10046 10067 10798 10801
subst 10062 10681 10446 10784 10802
subst 10062 10446 10070 10680 10803
subst 10062 10070 10039 10445 10804
subst 10054 8830 17 10060 10805
subst 10044 10046 731 10050 10806
mp 10040 10041 10807
intro 10808
mp 10037 1696 10809
intro 10810
gen 10811
mp 10031 1696 10812
intro 10813
dne 10814
mp 10028 1696 10815
intro 10816
gen 10817
mp 684 10023 10818
intro 10819
dne 10820
mp 698 10017 10821
intro 10822
intro 10823
intro 10824
gen 10825
gen 10826
gen 10827
gen 10828
gen 10829
mp 708 10010 10830
intro 10831
+ 4153 17
* 882 10833
+ 117 10834
= 10835 1
* 1 4176
* 1 3489
* 117 117
* 17 10839
* 1 10840
+ 17 3489
+ 5 10842
+ 10841 10843
+ 10838 10844
+ 10837 10845
+ 64 10846
* 5 10833
+ 10848 117
* 10849 779
+ 10850 17
= 1 10851
= 10851 1
+ 10841 10842
+ 10838 10854
+ 10837 10855
+ 64 10856
+ 10857 5
* 5 4155
* 132 132
* 117 10860
* 5 10861
+ 117 4164
+ 10862 10863
+ 4165 10864
+ 10859 10865
+ 3256 10866
+ 10867 17
= 10868 1
+ 10856 5
+ 64 10870
+ 10866 17
+ 3256 10872
+ 3256 1
= 10873 10874
= 10872 1
+ 10855 5
+ 10837 10877
+ 10865 17
+ 10859 10879
+ 10859 1
= 10880 10881
= 10879 1
+ 10854 5
+ 10838 10884
+ 10864 17
+ 4165 10886
+ 4165 1
= 10887 10888
= 10886 1
+ 10842 5
+ 10841 10891
+ 10863 17
+ 10862 10893
+ 10862 1
= 10894 10895
= 10893 1
+ 5 3489
+ 17 10898
+ 117 25
+ 17 118
= 10900 10901
spec 5147 5 5148
spec 10902 3489 10903
+ 3489 5
+ 17 10905
+ 4164 17
+ 117 10907
= 10908 118
+ 4164 1
+ 1 4164
= 10910 10911
spec 15 3489 1696
spec 10912 5 10913
refl 10906
law 10915
subst 10909 10905 10898 10914 10916
+ 10863 1
+ 117 10910
= 10918 10919
spec 5166 3489 5167
spec 10920 5 10921
subst 10897 10906 10899 10917 10922
subst 10897 10899 10843 10904 10923
refl 10892
law 10925
subst 10896 10891 10843 10924 10926
+ 10864 1
+ 10862 10918
= 10928 10929
* 353 353
* 132 10931
* 17 10932
+ 10933 5
+ 10934 1
+ 10933 8
= 10935 10936
all 10937
spec 23 10841 1696
spec 10938 10842 10939
spec 10930 5 10940
subst 10890 10892 10844 10927 10941
refl 10885
law 10943
subst 10889 10884 10844 10942 10944
+ 10865 1
+ 4165 10928
= 10946 10947
* 17 4168
+ 10949 5
+ 10950 1
+ 10949 8
= 10951 10952
all 10953
spec 23 10838 1696
spec 10954 10854 10955
spec 10948 5 10956
subst 10883 10885 10845 10945 10957
refl 10878
law 10959
subst 10882 10877 10845 10958 10960
+ 10866 1
+ 10859 10946
= 10962 10963
* 17 1012
+ 10965 5
+ 10966 1
+ 10965 8
= 10967 10968
all 10969
spec 23 10837 1696
spec 10970 10855 10971
spec 10964 5 10972
subst 10876 10878 10846 10961 10973
refl 10871
law 10975
subst 10875 10870 10846 10974 10976
+ 10867 1
+ 3256 10962
= 10978 10979
+ 10905 1
+ 3489 8
= 10981 10982
all 10983
spec 23 64 1696
spec 10984 10856 10985
spec 10980 5 10986
subst 10869 10871 10847 10977 10987
= 10851 42
= 10850 1
+ 10838 17
+ 64 10991
* 10992 5083
+ 4165 117
+ 3256 10994
* 10995 5139
= 10996 1
+ 64 10837
+ 10998 10855
+ 3256 10859
+ 11000 1
+ 3256 10881
= 11001 11002
spec 10984 10837 10985
spec 11003 10855 11004
* 64 5083
* 10991 5083
+ 11006 11007
* 3256 5139
* 10994 5139
+ 11009 11010
= 11011 1
+ 10998 11007
+ 11000 11010
= 11014 11001
= 11010 1
+ 10838 10841
+ 11017 10842
+ 4165 10862
+ 11019 1
+ 4165 10895
= 11020 11021
spec 10954 10841 10955
spec 11022 10842 11023
* 10838 5083
* 17 5083
+ 11025 11026
* 4165 5139
* 117 5139
+ 11028 11029
= 11030 1
+ 11017 11026
+ 11019 11029
= 11033 11020
= 11029 1
+ 10232 3489
* 117 51
+ 11037 4164
= 11038 10911
spec 53 17 1696
refl 11036
law 11041
subst 11039 10232 17 11040 11042
* 117 461
+ 11037 394
= 11044 11045
* 132 8
+ 3504 1494
= 11047 11048
all 11049
spec 74 17 1696
spec 11050 51 11051
spec 11046 117 11052
subst 11035 11036 10842 11043 11053
refl 11032
law 11055
subst 11034 11026 10842 11054 11056
+ 1 11029
= 11030 11058
= 11028 1
* 10838 51
* 10838 117
+ 11061 11062
* 4165 51
* 4165 132
+ 11064 11065
= 11066 1
+ 10838 11062
+ 4165 11065
= 11069 10888
= 11065 1
* 3489 117
* 1 11072
* 4164 132
* 5 11074
= 11075 59
* 4164 1
* 117 1494
= 11077 11078
all 5031
spec 86 17 1696
spec 11080 117 11081
spec 11079 117 11082
refl 11073
law 11084
subst 11076 11072 10840 11083 11085
* 4165 1
* 5 11077
= 11087 11088
spec 85 3489 5020
spec 11089 117 11090
subst 11071 11073 10841 11086 11091
refl 11068
law 11093
subst 11070 11062 10841 11092 11094
+ 1 11065
= 11066 11096
spec 53 10838 1696
refl 11063
law 11099
subst 11097 11061 10838 11098 11100
subst 11067 11068 11017 11095 11101
* 4165 461
+ 11064 11087
= 11103 11104
* 10949 8
* 10949 5
* 10949 1
+ 11107 11108
= 11106 11109
all 11110
spec 74 10838 1696
spec 11111 51 11112
spec 11105 117 11113
subst 11060 11063 11017 11102 11114
refl 11027
law 11116
subst 11059 11025 11017 11115 11117
subst 11031 11032 11018 11057 11118
* 10994 1
+ 11087 394
= 11120 11121
* 10950 1
+ 11108 59
= 11123 11124
all 11125
spec 80 10838 1696
spec 11126 17 11127
spec 11122 5083 11128
subst 11016 11027 11018 11119 11129
subst 11016 11018 10855 11024 11130
refl 11013
law 11132
subst 11015 11007 10855 11131 11133
+ 1 11010
= 11011 11135
= 11009 1
* 64 51
* 64 117
+ 11138 11139
* 3256 51
* 3256 132
+ 11141 11142
= 11143 1
+ 64 11139
+ 3256 11142
= 11146 10874
* 3256 1
* 5 70
= 11148 11149
spec 85 5 5020
spec 11150 117 11151
refl 11145
law 11153
subst 11147 11139 10837 11152 11154
+ 1 11142
= 11143 11156
spec 53 64 1696
refl 11140
law 11159
subst 11157 11138 64 11158 11160
subst 11144 11145 10998 11155 11161
* 3256 461
+ 11141 11148
= 11163 11164
* 3489 8
* 3489 5
* 3489 1
+ 11167 11168
= 11166 11169
all 11170
spec 74 64 1696
spec 11171 51 11172
spec 11165 117 11173
subst 11137 11140 10998 11162 11174
refl 11008
law 11176
subst 11136 11006 10998 11175 11177
subst 11012 11013 10999 11134 11178
* 10995 1
+ 11148 11120
= 11180 11181
* 10905 1
+ 11168 59
= 11183 11184
all 11185
spec 80 64 1696
spec 11186 10991 11187
spec 11182 5083 11188
subst 10997 11008 10999 11179 11189
subst 10997 10999 10857 11005 11190
* 10992 351
* 10995 779
= 11193 11180
= 779 1
spec 10623 51 10624
= 1 5151
= 5151 1
= 10408 198
add0 117
law 11200
refl 5118
law 11202
subst 11199 4837 117 11201 11203
addS 117 0
law 11205
subst 11198 5118 351 11204 11206
refl 5114
law 11208
subst 11197 5114 351 11207 11209
subst 11195 5114 5083 11196 11210
refl 11192
law 11212
subst 11194 351 5083 11211 11213
* 1 779
= 10850 11215
= 10849 1
+ 64 10838
+ 11218 17
+ 3256 4165
+ 11220 1
+ 3256 10888
= 11221 11222
spec 10984 10838 10985
spec 11223 17 11224
= 10849 5110
= 10848 1
* 1 10898
* 5 25
+ 3256 59
= 11229 11230
spec 73 5 10282
spec 11231 3489 11232
= 10848 59
= 10833 1
= 10833 42
spec 4190 17 4191
refl 664
law 11238
subst 11236 572 3489 11237 11239
subst 11235 10905 10898 10914 11240
refl 667
law 11242
subst 11234 664 10898 11241 11243
subst 11227 11228 11218 11233 11244
refl 668
law 11246
subst 11226 667 11218 11245 11247
subst 11217 11219 10992 11225 11248
refl 669
law 11250
subst 11216 668 10992 11249 11251
subst 10990 11192 10993 11214 11252
subst 10990 10993 10857 11191 11253
refl 670
law 11255
subst 10989 669 10857 11254 11256
subst 10853 10858 10847 10988 11257
subst 10852 670 10847 11258 11256
+ 10841 10898
+ 10838 11260
+ 10837 11261
+ 64 11262
+ 17 11263
+ 17 4164
+ 10862 11265
+ 4165 11266
+ 10859 11267
+ 3256 11268
+ 117 11269
= 11270 1
+ 17 11262
+ 64 11272
+ 117 11268
+ 3256 11274
= 11275 10874
= 11274 1
+ 17 11261
+ 10837 11278
+ 117 11267
+ 10859 11280
= 11281 10881
= 11280 1
+ 17 11260
+ 10838 11284
+ 117 11266
+ 4165 11286
= 11287 10888
= 11286 1
+ 10841 10899
+ 117 11265
+ 10862 11291
= 11292 10895
refl 11290
law 11294
subst 11293 10899 10843 10904 11295
+ 117 10895
+ 10862 118
= 11297 11298
spec 5147 10841 5148
spec 11299 10898 11300
subst 11289 11290 10844 11296 11301
refl 11285
law 11303
subst 11288 11284 10844 11302 11304
+ 117 10888
+ 4165 118
= 11306 11307
spec 5147 10838 5148
spec 11308 11260 11309
subst 11283 11285 10845 11305 11310
refl 11279
law 11312
subst 11282 11278 10845 11311 11313
+ 117 10881
+ 10859 118
= 11315 11316
spec 5147 10837 5148
spec 11317 11261 11318
subst 11277 11279 10846 11314 11319
refl 11273
law 11321
subst 11276 11272 10846 11320 11322
+ 117 10874
+ 3256 118
= 11324 11325
spec 5147 64 5148
spec 11326 11262 11327
subst 11271 11273 10847 11323 11328
= 10835 118
= 10834 1
+ 1 1127
+ 51 11332
* 11333 10898
+ 5 4171
+ 51 11335
* 11336 11265
= 11337 1
+ 10837 11017
+ 64 11339
+ 10898 11340
+ 10859 11019
+ 3256 11342
+ 11265 11343
= 11344 1
+ 10841 3489
+ 10838 11346
+ 10837 11347
+ 64 11348
+ 5 11349
+ 10862 4164
+ 4165 11351
+ 10859 11352
+ 3256 11353
+ 17 11354
= 11355 1
+ 5 11348
+ 64 11357
+ 17 11353
+ 3256 11359
= 11360 10874
= 11359 1
+ 5 11347
+ 10837 11363
+ 17 11352
+ 10859 11365
= 11366 10881
= 11365 1
+ 5 11346
+ 10838 11369
+ 17 11351
+ 4165 11371
= 11372 10888
+ 17 10895
+ 10862 25
= 11374 11375
spec 10477 10841 10478
spec 11376 3489 11377
refl 11370
law 11379
subst 11373 11369 11260 11378 11380
+ 17 10888
+ 4165 25
= 11382 11383
spec 10477 10838 10478
spec 11384 11346 11385
subst 11368 11370 11261 11381 11386
refl 11364
law 11388
subst 11367 11363 11261 11387 11389
+ 17 10881
+ 10859 25
= 11391 11392
spec 10477 10837 10478
spec 11393 11347 11394
subst 11362 11364 11262 11390 11395
refl 11358
law 11397
subst 11361 11357 11262 11396 11398
+ 17 10874
+ 3256 25
= 11400 11401
spec 10477 64 10478
spec 11402 11348 11403
subst 11356 11358 11263 11399 11404
+ 3489 11340
+ 5 11406
+ 4164 11343
+ 17 11408
= 11409 25
= 11408 1
+ 3489 11339
+ 64 11412
+ 4164 11342
+ 3256 11414
= 11415 10874
= 11414 1
+ 3489 11017
+ 10837 11418
+ 4164 11019
+ 10859 11420
= 11421 10881
= 11420 1
+ 3489 10841
+ 10838 11424
+ 4164 10862
+ 4165 11426
= 11427 10888
spec 10912 10841 10913
refl 11425
law 11430
subst 11428 11424 11346 11429 11431
+ 4164 10888
+ 4165 10910
= 11433 11434
+ 4168 8
+ 4168 1
+ 5 11437
= 11436 11438
all 11439
spec 34 3489 1696
spec 11440 10838 11441
spec 11435 10841 11442
subst 11423 11425 11347 11432 11443
refl 11419
law 11445
subst 11422 11418 11347 11444 11446
+ 4164 10881
+ 10859 10910
= 11448 11449
spec 11440 10837 11441
spec 11450 11017 11451
subst 11417 11419 11348 11447 11452
refl 11413
law 11454
subst 11416 11412 11348 11453 11455
+ 4164 10874
+ 3256 10910
= 11457 11458
spec 11440 64 11441
spec 11459 11339 11460
subst 11411 11413 11349 11456 11461
refl 11407
law 11463
subst 11410 11406 11349 11462 11464
+ 11265 1
+ 17 10910
= 11466 11467
spec 10136 3489 10137
spec 11468 11340 11469
subst 11345 11407 11350 11465 11470
subst 11345 11350 11263 11405 11471
* 51 10898
* 11332 10898
+ 11473 11474
* 51 11265
* 11335 11265
+ 11476 11477
= 11478 1
+ 10898 11474
+ 11265 11477
= 11481 11466
= 11477 1
+ 10837 10841
+ 11218 11484
+ 10859 10862
+ 11220 11486
= 11487 1
+ 10838 11484
+ 64 11489
+ 4165 11486
+ 3256 11491
= 11492 10874
+ 4165 10881
+ 10859 10888
= 11494 11495
+ 10949 1
+ 5 11497
= 10952 11498
all 11499
spec 34 10838 1696
spec 11500 10837 11501
spec 11496 10841 11502
refl 11490
law 11504
subst 11493 11489 11339 11503 11505
spec 11223 11484 11224
subst 11488 11490 11340 11506 11507
* 1127 10898
+ 11228 11509
* 5 11265
* 4171 11265
+ 11511 11512
= 11513 1
+ 11218 11509
+ 11220 11512
= 11516 11221
= 11512 1
* 1127 5
* 1127 3489
+ 11519 11520
* 4171 17
* 4171 4164
+ 11522 11523
= 11524 1
+ 10837 11520
+ 10859 11523
= 11527 10881
= 11523 1
* 117 3489
* 1 11530
* 132 4164
* 5 11532
= 11533 59
= 11532 1
* 572 117
* 4153 132
= 11537 2912
refl 11536
law 11539
subst 11538 572 3489 11237 11540
= 1 11537
* 4153 1
* 132 394
= 11543 11544
spec 4203 17 4204
spec 11545 117 11546
subst 11542 11536 11530 11547 11540
subst 11535 11536 11072 11541 11548
subst 11535 11072 10840 11083 11549
refl 11531
law 11551
subst 11534 11530 10840 11550 11552
spec 5019 3489 5021
subst 11529 11531 10841 11553 11554
refl 11526
law 11556
subst 11528 11520 10841 11555 11557
+ 1 11523
= 11524 11559
= 11522 1
* 1 153
* 5 151
= 11563 59
refl 11562
law 11565
subst 11564 153 4176 4192 11566
spec 5019 5 5021
subst 11561 11562 10837 11567 11568
refl 11521
law 11570
subst 11560 11519 10837 11569 11571
subst 11525 11526 11484 11558 11572
* 4171 25
+ 11522 5017
= 11574 11575
* 4173 8
* 4173 5
* 4173 1
+ 11578 11579
= 11577 11580
all 11581
spec 74 1127 1696
spec 11582 5 11583
spec 11576 3489 11584
subst 11518 11521 11484 11573 11585
refl 11515
law 11587
subst 11517 11509 11484 11586 11588
+ 1 11512
= 11513 11590
refl 11510
law 11592
subst 11591 11228 11218 11233 11593
subst 11514 11515 11485 11589 11594
* 11335 1
+ 59 5017
= 11596 11597
spec 79 1127 10308
spec 11598 10898 11599
subst 11483 11510 11485 11595 11600
subst 11483 11485 11340 11508 11601
refl 11480
law 11603
subst 11482 11474 11340 11602 11604
+ 1 11477
= 11478 11606
= 11476 1
* 51 3489
+ 292 11609
* 51 4164
+ 2295 11611
= 11612 1
+ 5 11609
+ 17 11611
= 11615 25
spec 56 3489 1696
refl 11614
law 11618
subst 11616 11609 3489 11617 11619
+ 1 11611
= 11612 11621
spec 56 5 1696
refl 11610
law 11624
subst 11622 292 5 11623 11625
subst 11613 11614 10898 11620 11626
* 51 25
+ 2295 55
= 11628 11629
* 51 8
+ 292 55
= 11631 11632
all 11633
spec 74 51 1696
spec 11634 5 11635
spec 11630 3489 11636
subst 11608 11610 10898 11627 11637
refl 11475
law 11639
subst 11607 11473 10898 11638 11640
subst 11479 11480 11341 11605 11641
* 11336 1
+ 55 11596
= 11643 11644
spec 10397 11332 10398
spec 11645 10898 11646
subst 11338 11475 11341 11642 11647
subst 11338 11341 11263 11472 11648
* 11333 664
* 11336 10833
= 11651 11643
refl 11650
law 11653
subst 11652 664 10898 11241 11654
* 1 10833
= 10834 11656
= 882 1
+ 11332 51
+ 11335 51
= 11660 1
+ 51 1127
+ 1 11662
+ 5 461
+ 51 8
= 11664 11665
spec 34 1 1696
spec 33 51 11667
spec 11666 1127 11668
+ 1127 51
+ 1 11670
+ 4171 51
+ 5 11672
= 11673 8
+ 4171 1
+ 1 4171
= 11675 11676
spec 15 1127 1696
spec 11677 51 11678
refl 11671
law 11680
subst 11674 11670 11662 11679 11681
+ 11335 1
+ 5 11675
= 11683 11684
spec 22 1127 10178
spec 11685 51 11686
subst 11661 11671 11663 11682 11687
subst 11661 11663 11333 11669 11688
s 11332
= 1 11660
+ 11332 0
s 11692
+ 11335 0
s 11694
= 11695 198
add0 11332
law 11697
refl 11693
law 11699
subst 11696 11692 11332 11698 11700
addS 11332 0
law 11702
subst 11661 11693 11690 11701 11703
refl 11659
law 11705
subst 11691 11659 11690 11704 11706
= 882 198
= 785 1
* 5083 1
* 5139 5
= 11711 1
+ 55 394
+ 292 3504
= 11714 1
+ 1 394
+ 5 3504
= 11717 8
refl 11716
law 11719
subst 11718 394 1127 5024 11720
+ 1 3504
= 11714 11722
refl 11713
law 11724
subst 11723 55 1 10768 11725
subst 11715 11716 11332 11721 11726
* 5139 1
+ 55 1494
= 11728 11729
spec 10397 117 10398
spec 11730 1 11731
subst 11712 11713 11332 11727 11732
= 785 64
refl 527
law 11735
subst 11734 351 5083 11211 11736
subst 11709 11710 11332 11733 11737
refl 663
law 11739
subst 11708 527 11332 11738 11740
subst 11658 11690 11659 11707 11741
subst 11658 11659 11333 11689 11742
refl 665
law 11744
subst 11657 663 11333 11743 11745
subst 11331 11650 11334 11655 11746
subst 11331 11334 11263 11649 11747
refl 666
law 11749
subst 11330 665 11263 11748 11750
subst 10836 11264 10847 11329 11751
subst 10836 10847 670 11259 11752
gen 11753
gen 11754
gen 11755
gen 11756
mp 675 10832 11757
intro 11758
imp 642 9599
all 11760
imp 11761 89
all 11762
imp 11763 89
imp 209 11764
all 11765
spec 11765 1 1696
spec 97 1 1696
mp 97 11767 11768
intro 11769
imp 526 9599
all 11771
imp 11772 89
all 11773
imp 11774 89
imp 602 11775
imp 11765 11776
all 11777
= 7 0
imp 11779 89
all 11780
imp 11781 89
imp 11782 653
all 11783
imp 11784 89
all 11785
imp 11786 89
imp 102 11787
ind 11765
* 6 117
s 11790
* 11791 1
* 313 0
s 11793
= 11792 11794
imp 11795 89
all 11796
imp 11797 89
imp 11782 11798
all 11799
spec 11785 0 1696
spec 186 1 1696
imp 102 191
imp 428 11803
= 352 17
imp 11805 89
all 11806
imp 11807 89
imp 113 5970
imp 11808 11809
all 11810
spec 130 198 1696
spec 11811 0 11812
spec 11804 1 11813
mp 11782 11814 1696
spec 102 1 1696
mp 102 11815 11816
mp 185 11802 11817
intro 11818
dne 11819
intro 11820
gen 11821
mp 11800 11801 11822
intro 11823
intro 11824
mp 11788 11789 11825
spec 8789 5 8790
mp 107 11827 8792
mp 602 11828 1696
mp 209 1696 11829
= 7 779
imp 11831 89
all 11832
imp 11833 89
* 8270 17
s 11835
= 9609 11836
imp 11837 89
all 11838
imp 11839 89
imp 11834 11840
all 11841
imp 11842 89
all 11843
imp 11844 89
* 607 5
= 11846 9805
imp 11847 89
all 11848
imp 11849 89
imp 11850 89
all 11851
= 118 117
imp 11853 89
all 11854
imp 11855 89
* 733 5
= 11857 9816
imp 11858 89
all 11859
imp 11860 89
imp 11861 89
all 11862
imp 11863 89
imp 9590 11864
imp 9744 11865
imp 8268 11866
imp 8265 11867
imp 7823 2380
imp 474 11869
all 11870
* 901 5
s 9841
= 11872 11873
imp 11874 89
all 11875
imp 11876 89
imp 11877 89
all 11878
imp 11879 89
imp 602 11880
imp 8395 11881
imp 11871 11882
imp 8314 11883
all 11884
= 461 307
imp 11886 89
all 11887
imp 11888 89
imp 587 2436
imp 474 11890
all 11891
* 933 5
* 7532 1
s 11894
= 11893 11895
imp 11896 89
all 11897
imp 11898 89
imp 11899 89
all 11900
imp 11901 89
imp 602 11902
imp 598 11903
imp 11892 11904
imp 11889 11905
all 11906
all 11907
spec 623 117 1696
spec 11908 17 11909
spec 11885 17 11910
spec 11868 5 11911
mp 583 11912 1696
mp 594 11913 1696
spec 97 17 1696
mp 11856 11914 11915
mp 955 11916 1696
= 7 354
imp 11918 89
all 11919
imp 11920 89
* 9946 17
s 11922
= 9978 11923
imp 11924 89
all 11925
imp 11926 89
imp 11921 11927
all 11928
imp 11929 89
all 11930
imp 11931 89
= 7 1004
imp 11933 89
all 11934
imp 11935 89
* 8539 1
* 8570 17
s 11938
= 11937 11939
imp 11940 89
all 11941
imp 11942 89
imp 11936 11943
all 11944
imp 11945 89
all 11946
imp 11947 89
* 132 11923
+ 11949 17
* 9946 11950
s 11951
= 9978 11952
imp 11953 89
all 11954
imp 11955 89
imp 11921 11956
all 11957
* 17 9805
+ 11959 1
spec 11946 11960 1696
* 933 1
= 11962 5
imp 11963 89
all 11964
imp 11965 89
s 10055
* 9658 11967
* 117 11967
+ 11969 5
* 8270 11970
s 11971
= 1 11952
* 9946 1
s 11974
* 132 11975
+ 11976 1
* 9946 11977
s 11978
* 9948 11975
= 11979 11980
* 8570 1
s 11982
* 5 11983
+ 11984 1
* 8570 11985
s 11986
* 8570 5
s 11988
* 11989 11983
= 11987 11990
all 11991
spec 634 8270 1696
spec 11992 117 11993
spec 11981 5 11994
refl 11972
law 11996
subst 11973 11972 11968 11995 11997
= 1 132
imp 11999 89
* 9948 11923
= 9978 12001
imp 12002 89
all 12003
imp 12004 89
* 8570 353
s 12006
= 11962 12007
imp 12008 89
all 12009
imp 12010 89
* 12007 5
= 11962 12012
imp 12013 89
all 12014
imp 12015 89
imp 12011 12016
= 9898 17
imp 12018 89
all 12019
imp 12020 89
= 9898 69
imp 12022 89
all 12023
imp 12024 89
imp 12021 12025
all 12026
* 198 731
s 12028
spec 493 12029 1696
spec 12027 9658 12030
spec 12017 11967 12031
= 7 353
imp 12033 89
all 12034
imp 12035 89
= 11937 12007
imp 12037 89
all 12038
imp 12039 89
imp 9975 12040
spec 12041 1 1696
spec 214 132 9542
spec 496 1 1696
spec 495 132 12044
mp 11921 12045 1696
mp 2343 12043 12046
mp 12000 12047 1696
mp 12036 12042 12048
mp 9982 12032 12049
mp 12005 1696 12050
intro 12051
* 8570 117
s 12053
* 12007 12054
= 11937 12055
imp 12056 89
all 12057
imp 12058 89
subst 263 1 132 1696 1745
* 1004 327
s 12061
* 12062 1
= 12063 5
imp 12064 89
all 12065
imp 12066 89
* 11967 9658
= 1 12001
* 9948 1
* 1 9948
= 12070 12071
spec 66 9658 1696
spec 12072 11967 12073
refl 11968
law 12075
subst 12069 11968 12068 12074 12076
* 7502 1
= 12078 11923
imp 12079 89
all 12080
imp 12081 89
= 12063 12054
imp 12083 89
all 12084
imp 12085 89
* 12054 5
= 12063 12087
imp 12088 89
all 12089
imp 12090 89
imp 12086 12091
* 1365 938
s 12093
* 12094 1
= 12095 17
imp 12096 89
all 12097
imp 12098 89
= 12095 69
imp 12100 89
all 12101
imp 12102 89
imp 12099 12103
all 12104
spec 493 7473 1696
spec 12105 11967 12106
spec 12092 9658 12107
* 7473 17
= 12109 11967
spec 12080 17 1696
mp 12110 12111 1696
intro 12112
mp 12082 12108 12113
subst 12067 12068 11968 12077 12114
subst 12059 132 1 12060 12115
mp 12005 1696 12116
intro 12117
mp 12000 12052 12118
intro 12119
dne 12120
subst 11966 11968 11972 11998 12121
intro 12122
gen 12123
mp 11958 11961 12124
intro 12125
mp 11948 1696 12126
intro 12127
gen 12128
mp 11849 1696 12129
intro 12130
dne 12131
mp 11932 1696 12132
intro 12133
gen 12134
mp 11852 11917 12135
intro 12136
dne 12137
mp 11845 1696 12138
intro 12139
gen 12140
mp 11763 11830 12141
intro 12142
dne 12143
intro 12144
intro 12145
gen 12146
mp 11778 11826 12147
mp 11766 11770 12148
intro 12149
intro 12150
gen 12151
gen 12152
mp 662 11759 12153
intro 12154
s 153
* 17 12156
+ 12157 5
* 117 12158
s 12159
= 12160 1
* 17 17
* 5 12162
* 1 12163
+ 1447 3256
+ 12164 12165
+ 51 12166
s 572
* 12168 12156
= 1 12169
= 12169 1
+ 51 3256
+ 51 1447
* 12172 12173
+ 51 3489
+ 51 4176
* 12175 12176
= 12177 1
+ 12164 3256
+ 12173 12179
* 5 10840
+ 12181 3489
+ 12176 12182
= 12183 1
+ 1447 12179
+ 51 12185
+ 4176 12182
+ 51 12187
= 12188 461
+ 12181 1
+ 4176 12190
+ 4176 1
+ 12181 12192
= 12191 12193
+ 4155 8
+ 4155 1
+ 5 12196
= 12195 12197
all 12198
spec 34 1447 1696
spec 12199 12164 12200
spec 12194 3256 12201
refl 12186
law 12203
subst 12189 12185 12166 12202 12204
+ 12176 1
+ 51 12192
= 12206 12207
+ 10393 1
= 12209 11665
all 12210
spec 23 51 1696
spec 12211 1447 12212
spec 12208 12179 12213
subst 12184 12186 12167 12205 12214
* 51 12173
* 3256 12173
+ 12216 12217
* 51 12176
* 3489 12176
+ 12219 12220
= 12221 1
+ 12173 12217
+ 12176 12220
= 12224 12206
= 12220 1
+ 3256 12164
+ 3489 1
+ 1 3489
= 12228 12229
spec 15 3256 1696
spec 12230 12164 12231
* 3256 1447
+ 11141 12233
* 3489 51
* 3489 4176
+ 12235 12236
= 12237 1
+ 3256 12233
+ 3489 12236
= 12240 12228
= 12236 1
* 1 12162
* 5 12243
* 5 10839
* 17 12245
= 12246 1
* 64 12162
spec 11150 12162 11151
* 59 12162
* 69 10839
* 1 10839
= 12251 12252
= 70 1447
spec 66 5 1696
spec 12254 1 12255
refl 12250
law 12257
subst 12253 59 64 12256 12258
= 1 12251
spec 4184 1 4185
spec 84 12162 12261
subst 12260 12250 12244 12262 12258
subst 12247 12250 12248 12259 12263
subst 12247 12248 12164 12249 12264
* 17 1447
* 5 12266
* 117 4176
* 17 12268
= 12269 70
= 12268 1
* 1447 17
* 4176 1
* 5 394
= 12273 12274
spec 85 17 5020
spec 12275 17 12276
* 70 17
* 153 117
= 12279 1127
= 394 1127
spec 66 17 1696
spec 12281 1 12282
refl 12278
law 12284
subst 12280 70 1447 12283 12285
= 1 12279
spec 11080 1 11081
spec 4183 17 12288
subst 12287 12278 12266 12289 12285
subst 12271 12278 12272 12286 12290
subst 12271 12272 12243 12277 12291
refl 12267
law 12293
subst 12270 12266 12243 12292 12294
* 17 394
= 11168 12296
spec 4184 17 4185
spec 12297 1447 12298
subst 12242 12267 12244 12295 12299
subst 12242 12244 12164 12265 12300
refl 12239
law 12302
subst 12241 12233 12164 12301 12303
+ 1 12236
= 12237 12305
spec 53 3256 1696
refl 12234
law 12308
subst 12306 11141 3256 12307 12309
subst 12238 12239 12227 12304 12310
* 3489 461
+ 12235 11168
= 12312 12313
* 4164 8
+ 4167 11077
= 12315 12316
all 12317
spec 74 3256 1696
spec 12318 51 12319
spec 12314 1447 12320
subst 12226 12234 12227 12311 12321
subst 12226 12227 12179 12232 12322
refl 12223
law 12324
subst 12225 12217 12179 12323 12325
+ 1 12220
= 12221 12327
= 12219 1
* 51 51
* 51 1447
+ 12330 12331
* 51 4176
+ 12330 12333
= 12334 1
+ 51 12331
+ 51 12333
= 12337 461
spec 56 1447 1696
refl 12336
law 12340
subst 12338 12331 1447 12339 12341
+ 1 12333
= 12334 12343
spec 56 51 1696
refl 12332
law 12346
subst 12344 12330 51 12345 12347
subst 12335 12336 12173 12342 12348
* 51 461
+ 12330 55
= 12350 12351
spec 11634 51 11635
spec 12352 1447 12353
subst 12329 12332 12173 12349 12354
refl 12218
law 12356
subst 12328 12216 12173 12355 12357
subst 12222 12223 12180 12326 12358
* 12175 1
+ 55 11168
= 12360 12361
spec 10397 3256 10398
spec 12362 12173 12363
subst 12178 12218 12180 12359 12364
subst 12178 12180 12167 12215 12365
* 12172 625
* 12175 12156
= 12368 12360
= 12156 1
+ 1447 51
+ 1 4176
= 12192 12372
spec 15 1447 1696
spec 12373 51 12374
s 1447
+ 4176 51
= 1 12377
= 12377 1
+ 1447 0
s 12380
+ 4176 0
s 12382
= 12383 198
add0 1447
law 12385
refl 12381
law 12387
subst 12384 12380 1447 12386 12388
addS 1447 0
law 12390
subst 12379 12381 12376 12389 12391
refl 12371
law 12393
subst 12378 12371 12376 12392 12394
= 12156 198
refl 625
law 12397
subst 12396 70 1447 12283 12398
subst 12370 12376 12371 12395 12399
subst 12370 12371 12173 12375 12400
refl 12367
law 12402
subst 12369 625 12173 12401 12403
* 1 12156
= 12169 12405
= 12168 1
+ 3256 51
spec 12230 51 12231
s 3256
+ 3489 51
= 1 12411
= 12411 1
+ 3256 0
s 12414
+ 3489 0
s 12416
= 12417 198
add0 3256
law 12419
refl 12415
law 12421
subst 12418 12414 3256 12420 12422
addS 3256 0
law 12424
subst 12413 12415 12410 12423 12425
refl 12408
law 12427
subst 12412 12408 12410 12426 12428
= 12168 198
spec 12281 5 12282
refl 630
law 12432
subst 12430 69 3256 12431 12433
subst 12407 12410 12408 12429 12434
subst 12407 12408 12172 12409 12435
refl 631
law 12437
subst 12406 630 12172 12436 12438
subst 12171 12367 12174 12404 12439
subst 12171 12174 12167 12366 12440
subst 12170 631 12167 12441 12438
+ 12166 51
+ 4176 3489
+ 12181 12444
+ 12445 51
= 12446 1
+ 51 12165
+ 12164 12448
+ 12181 461
+ 51 12190
= 12450 12451
* 17 10861
+ 12453 8
+ 12453 1
+ 5 12455
= 12454 12456
all 12457
spec 34 12164 1696
spec 12458 51 12459
spec 12452 12165 12460
+ 12165 51
+ 12164 12462
+ 12444 51
+ 12181 12464
= 12465 12190
= 12464 1
+ 1447 12172
+ 4176 461
= 12469 12207
spec 12199 51 12200
spec 12470 3256 12471
+ 1447 12408
+ 4176 12411
= 12474 12192
refl 12473
law 12476
subst 12475 12408 12172 12409 12477
+ 12444 1
+ 4176 12228
= 12479 12480
+ 4155 5
+ 12482 1
= 12483 12195
all 12484
spec 23 1447 1696
spec 12485 3256 12486
spec 12481 51 12487
subst 12467 12473 12468 12478 12488
subst 12467 12468 12448 12472 12489
refl 12463
law 12491
subst 12466 12462 12448 12490 12492
+ 12445 1
+ 12181 12479
= 12494 12495
+ 12453 5
+ 12497 1
= 12498 12454
all 12499
spec 23 12164 1696
spec 12500 12165 12501
spec 12496 51 12502
subst 12447 12463 12449 12493 12503
subst 12447 12449 12167 12461 12504
s 12166
= 1 12446
+ 12166 0
s 12508
+ 12445 0
s 12510
= 12511 198
add0 12166
law 12513
refl 12509
law 12515
subst 12512 12508 12166 12514 12516
addS 12166 0
law 12518
subst 12447 12509 12506 12517 12519
refl 12443
law 12521
subst 12507 12443 12506 12520 12522
= 12160 198
= 12159 1
* 1 3256
+ 12526 5
+ 1 12527
* 17 12528
* 5 3489
+ 12530 17
+ 5 12531
* 117 12532
= 12533 1
* 17 12527
+ 70 12535
* 117 12531
+ 153 12537
= 12538 1
+ 1447 12535
+ 4176 12537
= 12541 12192
= 12537 1
* 17 12526
+ 12544 69
* 117 12530
+ 12546 572
= 12547 1
+ 12164 69
+ 12181 572
= 12550 12190
refl 12549
law 12552
subst 12551 69 3256 12431 12553
+ 1 572
= 12547 12555
= 12546 1
* 17 3256
* 1 12558
* 5 11530
= 12560 59
= 11530 1
* 3256 17
spec 12297 17 12298
* 69 17
= 11536 1127
refl 12565
law 12567
subst 12566 69 3256 12431 12568
= 1 11536
* 117 70
= 1304 12571
spec 11080 5 11081
spec 12572 17 12573
subst 12570 12565 12558 12574 12568
subst 12562 12565 12563 12569 12575
subst 12562 12563 12163 12564 12576
refl 12559
law 12578
subst 12561 12558 12163 12577 12579
* 1447 3256
spec 12275 3256 12276
* 70 3256
* 153 3489
= 12584 10838
refl 12583
law 12586
subst 12585 70 1447 12283 12587
= 1 12584
spec 4183 3256 12288
subst 12589 12583 12544 12590 12587
subst 12557 12583 12581 12588 12591
subst 12557 12581 12559 12582 12592
subst 12557 12559 12164 12580 12593
refl 12545
law 12595
subst 12556 12544 12164 12594 12596
subst 12548 12549 12179 12554 12597
+ 12530 1
* 117 12599
+ 12546 394
= 12600 12601
spec 11050 12526 11051
spec 12602 5 12603
subst 12543 12545 12179 12598 12604
refl 12540
law 12606
subst 12542 12535 12179 12605 12607
+ 1 12537
= 12538 12609
refl 12536
law 12611
subst 12610 70 1447 12283 12612
subst 12539 12540 12185 12608 12613
spec 11050 1 11051
spec 10245 12527 12615
subst 12534 12536 12185 12614 12616
subst 12534 12185 12166 12202 12617
= 12159 394
= 12158 1
+ 12527 1
+ 12531 5
= 12622 1
+ 12526 13
+ 12530 8
+ 5 12599
= 12625 12626
* 17 4164
+ 12628 8
+ 12628 1
+ 5 12630
= 12629 12631
all 12632
spec 34 12526 1696
spec 12633 1 12634
spec 12627 5 12635
+ 12526 8
+ 12530 18
= 12638 12599
refl 12637
law 12640
subst 12639 8 13 10435 12641
+ 12531 1
+ 12530 25
= 12643 12644
+ 12628 5
+ 12646 1
= 12647 12629
all 12648
spec 23 12526 1696
spec 12649 5 12650
spec 12645 1 12651
subst 12623 12637 12624 12642 12652
subst 12623 12624 12528 12636 12653
= 12158 13
= 12157 1
* 5 12173
* 17 12176
= 12658 1
+ 5 12526
spec 9568 12526 9569
* 5 1447
+ 10229 12662
* 17 4176
+ 10232 12664
= 12665 1
+ 5 12662
+ 17 12664
= 12668 25
= 12664 1
* 64 17
spec 11150 17 11151
* 59 17
* 69 117
= 12674 1127
refl 12673
law 12676
subst 12675 59 64 12256 12677
= 1 12674
spec 84 17 12261
subst 12679 12673 12662 12680 12677
subst 12670 12673 12671 12678 12681
subst 12670 12671 12526 12672 12682
refl 12667
law 12684
subst 12669 12662 12526 12683 12685
+ 1 12664
= 12665 12687
refl 12663
law 12689
subst 12688 10229 5 4804 12690
subst 12666 12667 12660 12686 12691
spec 10261 1447 10262
subst 12659 12663 12660 12692 12693
subst 12659 12660 12527 12661 12694
= 12157 70
refl 626
law 12697
subst 12696 625 12173 12401 12698
subst 12656 12657 12527 12695 12699
refl 627
law 12701
subst 12655 626 12527 12700 12702
subst 12620 12621 12528 12654 12703
refl 628
law 12705
subst 12619 627 12528 12704 12706
subst 12525 12529 12166 12618 12707
refl 629
law 12709
subst 12524 628 12166 12708 12710
subst 12161 12506 12443 12523 12711
subst 12161 12443 12167 12505 12712
subst 12161 12167 631 12442 12713
gen 12714
gen 12715
gen 12716
mp 635 12155 12717
intro 12718
* 6849 5
* 7473 1
s 12721
= 12720 12722
imp 12723 89
all 12724
imp 12725 89
imp 12726 89
all 12727
imp 12728 89
= 58 353
imp 12730 89
all 12731
spec 8267 198 1696
spec 465 1 1696
mp 465 12733 12734
= 118 132
imp 12736 89
all 12737
imp 12738 89
imp 852 191
imp 8118 12740
spec 11811 17 11812
spec 12741 117 12742
+ 198 5
= 12744 17
spec 640 5 1696
+ 6 17
= 12747 1
+ 51 13
+ 173 5
= 1 12750
= 12750 1
+ 5081 5
= 12753 1
+ 51 18
= 12755 461
refl 11665
law 12757
subst 12756 8 13 10435 12758
+ 5081 1
+ 51 25
= 12760 12761
spec 12211 5 12212
spec 12762 1 12763
subst 12754 11665 12749 12759 12764
= 12750 13
= 173 1
+ 5 51
spec 9568 51 9569
= 1 5109
= 5109 1
+ 5 0
s 12772
= 5117 198
add0 5
law 12775
refl 12773
law 12777
subst 12774 12772 5 12776 12778
addS 5 0
law 12780
subst 12771 12773 6 12779 12781
refl 12768
law 12783
subst 12770 12768 6 12782 12784
subst 12767 12768 10393 12769 12785
refl 7
law 12787
subst 12766 6 10393 12786 12788
subst 12752 12209 12749 12765 12789
subst 12751 7 12749 12790 12788
+ 461 5
spec 12211 1 12212
spec 12210 5 12793
= 12747 42
= 6 1
+ 1 51
spec 15 1 1696
spec 14 51 12798
= 1 12768
= 12768 1
+ 1 0
s 12802
= 12773 198
add0 1
law 12805
refl 12803
law 12807
subst 12804 12802 1 12806 12808
addS 1 0
law 12810
subst 12801 12803 198 12809 12811
refl 12797
law 12813
subst 12800 12797 198 12812 12814
subst 12796 12797 461 12799 12815
refl 12744
law 12817
subst 12795 198 461 12816 12818
subst 12748 12792 12749 12794 12819
subst 12748 12749 7 12791 12820
subst 12748 7 17 1696 12821
mp 12745 12746 12822
intro 12823
mp 642 12743 12824
mp 12739 12825 1696
mp 9590 12735 12826
* 8417 5
s 12078
= 12828 12829
imp 12830 89
all 12831
imp 12832 89
imp 12833 89
all 12834
imp 12835 89
* 6849 1
* 6848 6848
* 6848 12838
s 12839
= 12837 12840
imp 12841 89
all 12842
= 461 6848
imp 12844 89
all 12845
imp 12846 89
spec 570 603 1696
= 461 785
imp 12849 89
all 12850
imp 12851 89
imp 474 12852
imp 9752 12853
spec 481 173 1696
spec 12854 353 12855
mp 9748 12856 9783
mp 8314 12857 1696
mp 12847 12848 12858
* 354 327
s 12860
* 12861 5
s 12063
= 12862 12863
imp 12864 89
all 12865
imp 12866 89
imp 12867 89
all 12868
imp 12869 89
* 779 17
* 779 8416
* 12871 12872
+ 12873 5
* 8417 12874
= 12875 12829
imp 12876 89
all 12877
imp 12878 89
* 351 6848
* 4389 12880
+ 12881 1
spec 12868 12882 1696
* 6849 12882
* 7473 12881
s 12885
= 12884 12886
spec 12877 12881 1696
= 12875 1
* 6849 12881
+ 12890 12837
* 8417 12873
+ 12892 12828
= 12893 1
+ 12890 12840
* 8416 8416
* 8416 12896
s 12897
+ 12892 12898
= 12899 1
* 732 12881
s 12901
+ 12890 12902
* 7411 12873
s 12904
+ 12892 12905
= 12906 1
+ 6849 732
* 12908 12881
s 12909
+ 8417 7411
* 12911 12873
s 12912
* 1 12873
s 12914
= 12913 12915
= 1 7502
= 7502 1
+ 351 173
* 12919 731
s 12920
+ 779 351
* 12922 307
s 12923
= 12924 1
+ 6848 732
s 12926
= 1 12911
+ 8417 1
+ 8416 1
s 12930
= 12929 12931
spec 11 6848 1696
spec 12932 732 12933
refl 12908
law 12935
subst 12928 12908 12927 12934 12936
= 12924 198
* 12922 1
+ 788 527
= 12939 12940
+ 354 5
* 12942 1
+ 9018 59
= 12943 12944
all 12945
spec 80 351 1696
spec 12946 173 12947
spec 12941 731 12948
refl 12921
law 12950
subst 12938 12920 12926 12949 12951
subst 12925 12927 12908 12937 12952
s 4913
= 7502 12954
+ 351 17
s 12956
= 1 12922
addS 351 17
law 12959
refl 12919
law 12961
subst 12958 12919 12957 12960 12962
= 354 198
+ 779 117
= 1 12965
refl 12956
law 12967
subst 12966 12956 132 1696 12968
refl 779
law 12970
subst 12964 132 12956 12969 12971
subst 10404 12957 12919 12963 12972
refl 7473
law 12974
subst 12955 779 12919 12973 12975
subst 12918 12921 12908 12953 12976
subst 12917 7473 12908 12977 12975
refl 12910
law 12979
subst 12916 12908 7473 12978 12980
+ 12890 12901
s 12982
+ 12892 12904
s 12984
= 12985 198
= 1 12912
* 12911 1
* 8417 1
* 7411 1
+ 12989 12990
= 12988 12991
+ 12861 5
* 12993 1
* 12861 1
+ 12995 59
= 12994 12996
all 12997
spec 80 6849 1696
spec 12998 732 12999
spec 12992 12881 13000
refl 12909
law 13002
subst 12987 12909 12982 13001 13003
refl 12983
law 13005
subst 12986 12982 12909 13004 13006
addS 12890 12901
law 13008
subst 12907 12983 12910 13007 13009
subst 12907 12910 12886 12981 13010
+ 12892 198
= 12899 13012
= 1 12904
= 12904 1
* 173 4389
* 731 12880
* 13016 13017
* 307 12872
* 1 13019
= 13020 12897
* 351 12871
= 1 13022
= 13022 1
* 173 5
* 351 13025
* 351 17
* 779 13027
= 13028 788
refl 13026
law 13030
subst 13029 13025 731 1696 13031
+ 12530 4176
+ 3256 13033
+ 5 13034
= 1 13028
= 13028 1
+ 5 3256
* 5083 13038
* 5139 10842
= 13040 1
+ 13038 13033
+ 10842 1
+ 17 12228
= 13043 13044
spec 10136 3256 10137
spec 13045 13033 13046
* 51 13038
* 117 13038
+ 13048 13049
* 51 10842
* 132 10842
+ 13051 13052
= 13053 1
+ 13038 13049
+ 10842 13052
= 13056 13043
= 13052 1
+ 4176 12530
+ 1 4155
= 12196 13060
spec 15 4176 1696
spec 13061 12530 13062
* 117 3256
+ 153 13064
* 132 3489
+ 151 13066
= 13067 1
+ 4176 13064
+ 4155 13066
= 13070 12196
= 13066 1
* 5 572
* 17 4153
= 13074 70
refl 13073
law 13076
subst 13075 572 3489 11237 13077
* 4176 17
spec 4180 17 4186
* 153 17
* 151 117
= 13082 1127
refl 13081
law 13084
subst 13083 153 4176 4192 13085
= 1 13082
spec 4198 17 4205
subst 13087 13081 13064 13088 13085
subst 13072 13081 13079 13086 13089
subst 13072 13079 13073 13080 13090
subst 13072 13073 12530 13078 13091
refl 13069
law 13093
subst 13071 13064 12530 13092 13094
+ 1 13066
= 13067 13096
refl 13065
law 13098
subst 13097 153 4176 4192 13099
subst 13068 13069 13059 13095 13100
* 132 25
+ 151 1494
= 13102 13103
* 353 8
+ 4199 1352
= 13105 13106
all 13107
spec 74 117 1696
spec 13108 5 13109
spec 13104 3256 13110
subst 13058 13065 13059 13101 13111
subst 13058 13059 13033 13063 13112
refl 13055
law 13114
subst 13057 13049 13033 13113 13115
+ 1 13052
= 13053 13117
= 13051 1
* 51 3256
+ 292 13120
+ 2295 11609
= 13122 1
+ 5 13120
+ 17 11609
= 13125 25
spec 56 3256 1696
refl 13124
law 13128
subst 13126 13120 3256 13127 13129
+ 1 11609
= 13122 13131
refl 13121
law 13133
subst 13132 292 5 11623 13134
subst 13123 13124 13038 13130 13135
spec 11630 3256 11636
subst 13119 13121 13038 13136 13137
refl 13050
law 13139
subst 13118 13048 13038 13138 13140
subst 13054 13055 13042 13116 13141
spec 11730 13038 11731
subst 13041 13050 13042 13142 13143
subst 13041 13042 13035 13047 13144
* 5083 13025
* 5139 13027
= 13147 11728
= 13027 1
* 5081 5
* 5083 17
= 13151 1
+ 292 69
+ 2295 572
= 13154 1
+ 5 69
+ 17 572
= 13157 25
refl 13156
law 13159
subst 13158 69 3256 12431 13160
= 13154 12555
refl 13153
law 13163
subst 13162 292 5 11623 13164
subst 13155 13156 13038 13161 13165
= 11710 11713
spec 10397 17 10398
spec 13167 5 13168
subst 13152 13153 13038 13166 13169
= 13027 1447
refl 13025
law 13172
subst 13171 173 5081 5129 13173
subst 13149 13150 13038 13170 13174
refl 13146
law 13176
subst 13148 13025 13038 13175 13177
* 1 13027
= 13028 13179
subst 13180 351 5083 11211 13031
subst 13037 13146 13039 13178 13181
subst 13037 13039 13035 13145 13182
subst 13036 13026 13035 13183 13031
+ 5 4176
* 5081 13185
+ 17 4155
* 5083 13187
= 13188 1
+ 3256 12530
+ 13185 13190
+ 3489 12628
+ 13187 13192
= 13193 1
+ 4176 13190
+ 5 13195
+ 4155 13192
+ 17 13197
= 13198 25
= 13197 1
+ 3256 13059
+ 4155 12628
+ 3489 13202
= 13203 12228
refl 13201
law 13205
subst 13204 13059 13033 13063 13206
+ 4155 12228
+ 3489 12196
= 13208 13209
+ 1012 8
+ 1012 1
+ 5 13212
= 13211 13213
all 13214
spec 34 4176 1696
spec 13215 3256 13216
spec 13210 12530 13217
subst 13200 13201 13034 13207 13218
refl 13196
law 13220
subst 13199 13195 13034 13219 13221
+ 13187 1
+ 17 12196
= 13223 13224
spec 10136 4176 10137
spec 13225 13190 13226
subst 13194 13196 13035 13222 13227
* 51 13185
* 17 13185
+ 13229 13230
* 51 13187
* 117 13187
+ 13232 13233
= 13234 1
+ 13185 13230
+ 13187 13233
= 13237 13223
= 13233 1
+ 69 12664
* 117 4155
+ 572 13241
= 13242 1
+ 3256 12664
+ 3489 13241
= 13245 12228
= 13241 1
* 3256 117
spec 12297 117 12298
* 572 132
= 13250 2912
refl 12674
law 13252
subst 13251 69 3256 12431 13253
= 1 13250
spec 12572 117 12573
subst 13255 12674 12664 13256 13253
subst 13247 12674 13248 13254 13257
subst 13247 13248 12530 13249 13258
refl 13244
law 13260
subst 13246 12664 12530 13259 13261
+ 1 13241
= 13242 13263
refl 13240
law 13265
subst 13264 69 3256 12431 13266
subst 13243 13244 13190 13262 13267
* 117 25
+ 572 394
= 13269 13270
spec 11050 5 11051
spec 13271 4176 13272
subst 13239 13240 13190 13268 13273
refl 13236
law 13275
subst 13238 13230 13190 13274 13276
+ 1 13233
= 13234 13278
= 13232 1
+ 292 12333
* 51 4155
+ 2295 13282
= 13283 1
+ 5 12333
+ 17 13282
= 13286 25
spec 56 4176 1696
refl 13285
law 13289
subst 13287 12333 4176 13288 13290
+ 1 13282
= 13283 13292
refl 13281
law 13294
subst 13293 292 5 11623 13295
subst 13284 13285 13185 13291 13296
spec 11630 4176 11636
subst 13280 13281 13185 13297 13298
refl 13231
law 13300
subst 13279 13229 13185 13299 13301
subst 13235 13236 13191 13277 13302
spec 13167 13185 13168
subst 13189 13231 13191 13303 13304
subst 13189 13191 13035 13228 13305
* 5081 4389
* 5083 12871
= 13308 11710
= 12871 1
* 5083 5
* 5139 17
= 13312 1
+ 292 153
+ 2295 151
= 13315 1
+ 5 153
+ 17 151
= 13318 25
refl 13317
law 13320
subst 13319 153 4176 4192 13321
+ 1 151
= 13315 13323
refl 13314
law 13325
subst 13324 292 5 11623 13326
subst 13316 13317 13185 13322 13327
spec 11730 5 11731
subst 13313 13314 13185 13328 13329
= 12871 1447
refl 4389
law 13332
subst 13331 351 5083 11211 13333
subst 13310 13311 13185 13330 13334
refl 13307
law 13336
subst 13309 4389 13185 13335 13337
* 1 12871
= 13022 13339
refl 13016
law 13341
subst 13340 173 5081 5129 13342
subst 13024 13307 13186 13338 13343
subst 13024 13186 13035 13306 13344
subst 13024 13035 13026 13184 13345
subst 13024 13026 6848 13032 13346
subst 13023 13016 6848 13347 13342
* 8416 1
= 13349 12897
= 1 13019
= 13019 1
* 731 351
* 13353 6848
* 307 779
* 13355 8416
* 1 8416
= 13356 13357
= 1991 4913
spec 66 731 1696
spec 13359 351 13360
refl 13354
law 13362
subst 13358 13353 6848 13361 13363
= 1 13356
* 13355 1
* 307 788
= 13366 13367
* 327 5
* 13369 1
* 327 59
= 13370 13371
all 13372
spec 86 731 1696
spec 13373 351 13374
spec 13368 6848 13375
subst 13365 13354 13017 13376 13363
subst 13352 13354 12838 13364 13377
refl 13017
law 13379
subst 13351 13017 12838 13378 13380
refl 12839
law 13382
subst 13350 12838 13017 13381 13383
subst 13021 6848 13016 13348 13384
* 12871 1
* 7411 13386
* 13022 1991
= 13387 13388
* 7457 59
* 785 2103
= 13390 13391
all 13392
* 5774 59
* 355 70
= 13394 13395
all 13396
all 13397
spec 578 173 1696
spec 13398 731 13399
spec 13393 4389 13400
spec 13389 12880 13401
subst 13015 13018 12839 13385 13402
refl 12901
law 13404
subst 13014 12901 12839 13403 13405
refl 12895
law 13407
subst 13013 12839 12901 13406 13408
subst 12900 12903 12886 13011 13409
+ 12892 1
= 12893 13411
refl 12891
law 13413
subst 13412 12837 12840 1696 13414
subst 12894 12895 12886 13410 13415
+ 12873 1
* 8417 13417
+ 12892 12989
= 13418 13419
* 12861 8
+ 12862 12995
= 13421 13422
all 13423
spec 74 6849 1696
spec 13424 12881 13425
spec 13420 1 13426
subst 12889 12891 12886 13416 13427
mp 12887 12888 13428
intro 13429
mp 12879 12883 13430
intro 13431
mp 12870 1696 13432
intro 13433
gen 13434
mp 12843 12859 13435
intro 13436
dne 13437
mp 12836 1696 13438
intro 13439
gen 13440
mp 12732 12827 13441
intro 13442
dne 13443
mp 12729 1696 13444
intro 13445
gen 13446
mp 601 1696 13447
intro 13448
dne 13449
intro 13450
intro 13451
intro 13452
intro 13453
gen 13454
gen 13455
gen 13456
gen 13457
mp 624 12719 13458
intro 13459
* 4153 69
= 13461 1
* 117 83
* 117 69
* 132 13464
= 13465 1
* 117 11149
* 151 153
= 1 13468
spec 4198 70 4205
refl 574
law 13471
subst 13469 574 13467 13470 13472
= 13465 1494
= 13464 1
* 17 153
= 1 13476
= 13476 1
= 13476 70
refl 11149
law 13480
subst 13479 70 1447 12283 13481
subst 13478 12662 12526 12683 13482
subst 13477 11149 12526 13483 13481
* 17 64
= 13064 1
* 1 69
= 13073 59
refl 13487
law 13489
subst 13488 69 3256 12431 13490
* 1447 5
spec 12275 5 12276
* 70 5
= 13081 1447
refl 13494
law 13496
subst 13495 70 1447 12283 13497
= 1 13081
spec 4183 5 12288
subst 13499 13494 13485 13500 13497
subst 13486 13494 13492 13498 13501
subst 13486 13492 13487 13493 13502
subst 13486 13487 12526 13491 13503
= 13464 394
refl 83
law 13506
subst 13505 59 64 12256 13507
subst 13475 13485 12526 13504 13508
subst 13475 12526 11149 13484 13509
refl 13463
law 13511
subst 13474 83 11149 13510 13512
subst 13466 13467 574 13473 13513
spec 11545 59 11546
subst 13462 13463 574 13514 13515
gen 13516
gen 13517
gen 13518
gen 13519
mp 579 13460 13520
intro 13521
spec 561 1 1696
mp 474 13523 1696
* 173 1
* 17 12162
s 13526
= 13525 13527
imp 13528 89
all 13529
imp 13530 89
s 59
* 6 13532
= 13533 565
spec 13529 13532 1696
s 64
* 198 13536
* 1 1
* 1 13538
s 13539
= 13537 13540
subst 248 5 198 1696 2873
* 6 5
s 13543
* 7090 13544
= 13545 1
+ 13538 13539
+ 13538 13547
+ 13538 13548
+ 1 13549
+ 1 13550
+ 1 13551
+ 51 13552
+ 51 13553
* 198 198
* 198 13555
s 13556
* 6 6
* 6 13558
s 13559
= 1 13560
= 13560 1
+ 13553 51
+ 563 564
+ 563 13564
+ 563 13565
+ 5 13566
+ 5 13567
+ 5 13568
+ 51 13569
+ 13570 51
= 13571 1
+ 13552 51
+ 51 13573
+ 13569 51
+ 51 13575
= 13576 461
= 13575 1
+ 51 13551
+ 1 13579
spec 11666 13551 11668
+ 13551 51
+ 1 13582
+ 13568 51
+ 5 13584
= 13585 8
= 13584 1
+ 51 13550
+ 1 13588
spec 11666 13550 11668
+ 13550 51
+ 1 13591
+ 13567 51
+ 5 13593
= 13594 8
= 13593 1
+ 51 13549
+ 1 13597
spec 11666 13549 11668
+ 13549 51
+ 1 13600
+ 13566 51
+ 5 13602
= 13603 8
= 13602 1
+ 51 13548
+ 13538 13606
+ 563 461
+ 563 1
+ 51 13609
= 13608 13610
+ 12162 8
+ 12162 1
+ 5 13613
= 13612 13614
all 13615
spec 34 13538 1696
spec 13616 51 13617
spec 13611 13548 13618
+ 13548 51
+ 13538 13620
+ 13565 51
+ 563 13622
= 13623 13609
= 13622 1
+ 51 13547
+ 13538 13626
spec 13611 13547 13618
+ 13547 51
+ 13538 13629
+ 13564 51
+ 563 13631
= 13632 13609
= 13631 1
+ 51 13539
+ 13538 13635
spec 13611 13539 13618
+ 13539 51
+ 13538 13638
+ 564 51
+ 563 13640
= 13641 13609
+ 564 1
+ 1 564
= 13643 13644
spec 15 13539 1696
spec 13645 51 13646
refl 13639
law 13648
subst 13642 13638 13635 13647 13649
+ 13564 1
+ 563 13643
= 13651 13652
+ 12162 5
+ 13654 1
= 13655 13612
all 13656
spec 23 13538 1696
spec 13657 13539 13658
spec 13653 51 13659
subst 13634 13639 13636 13650 13660
subst 13634 13636 13626 13637 13661
refl 13630
law 13663
subst 13633 13629 13626 13662 13664
+ 13565 1
+ 563 13651
= 13666 13667
spec 13657 13547 13658
spec 13668 51 13669
subst 13625 13630 13627 13665 13670
subst 13625 13627 13606 13628 13671
refl 13621
law 13673
subst 13624 13620 13606 13672 13674
+ 13566 1
+ 563 13666
= 13676 13677
spec 13657 13548 13658
spec 13678 51 13679
subst 13605 13621 13607 13675 13680
subst 13605 13607 13597 13619 13681
refl 13601
law 13683
subst 13604 13600 13597 13682 13684
+ 13567 1
+ 5 13676
= 13686 13687
spec 22 13549 10178
spec 13688 51 13689
subst 13596 13601 13598 13685 13690
subst 13596 13598 13588 13599 13691
refl 13592
law 13693
subst 13595 13591 13588 13692 13694
+ 13568 1
+ 5 13686
= 13696 13697
spec 22 13550 10178
spec 13698 51 13699
subst 13587 13592 13589 13695 13700
subst 13587 13589 13579 13590 13701
refl 13583
law 13703
subst 13586 13582 13579 13702 13704
+ 13569 1
+ 5 13696
= 13706 13707
spec 22 13551 10178
spec 13708 51 13709
subst 13578 13583 13580 13705 13710
subst 13578 13580 13553 13581 13711
refl 13574
law 13713
subst 13577 13573 13553 13712 13714
+ 13570 1
+ 51 13706
= 13716 13717
spec 12211 13552 12212
spec 13718 51 13719
subst 13572 13574 13554 13715 13720
s 13553
= 1 13571
+ 13553 0
s 13724
+ 13570 0
s 13726
= 13727 198
add0 13553
law 13729
refl 13725
law 13731
subst 13728 13724 13553 13730 13732
addS 13553 0
law 13734
subst 13572 13725 13722 13733 13735
refl 13563
law 13737
subst 13723 13563 13722 13736 13738
= 13560 198
= 13559 1
+ 1 13538
+ 1 13742
+ 51 13743
* 461 13744
+ 5 563
+ 5 13746
+ 51 13747
* 10393 13748
= 13749 1
+ 1 13548
+ 13744 13751
+ 5 13565
+ 13748 13753
= 13754 1
+ 13743 13751
+ 51 13756
+ 13747 13753
+ 51 13758
= 13759 461
= 13758 1
+ 13742 13751
+ 1 13762
+ 13746 13753
+ 5 13764
= 13765 8
= 13764 1
+ 13538 13751
+ 1 13768
+ 563 13753
+ 5 13770
= 13771 8
+ 563 8
+ 5 13609
= 13773 13774
spec 13616 1 13617
spec 13775 13548 13776
refl 13769
law 13778
subst 13772 13768 13550 13777 13779
+ 13746 1
= 13781 13774
spec 22 13538 10178
spec 13782 13751 13783
subst 13767 13769 13551 13780 13784
refl 13763
law 13786
subst 13766 13762 13551 13785 13787
+ 13747 1
+ 5 13781
= 13789 13790
spec 22 13742 10178
spec 13791 13751 13792
subst 13761 13763 13552 13788 13793
refl 13757
law 13795
subst 13760 13756 13552 13794 13796
+ 13748 1
+ 51 13789
= 13798 13799
spec 12211 13743 12212
spec 13800 13751 13801
subst 13755 13757 13553 13797 13802
* 51 13744
* 1 13744
+ 13804 13805
* 51 13748
* 5 13748
+ 13807 13808
= 13809 1
+ 13744 13805
+ 13748 13808
= 13812 13798
= 13808 1
* 1 13743
+ 52 13815
* 5 13747
+ 10229 13817
= 13818 1
+ 1 13815
+ 5 13817
= 13821 8
= 13817 1
* 1 13742
+ 13538 13824
* 5 13746
+ 563 13826
= 13827 13609
* 5 8
+ 563 59
= 13829 13830
spec 73 1 10282
spec 13831 13538 13832
refl 13825
law 13834
subst 13828 13824 13547 13833 13835
spec 13831 13742 13832
subst 13823 13825 13548 13836 13837
refl 13820
law 13839
subst 13822 13815 13548 13838 13840
+ 1 13817
= 13818 13842
refl 13816
law 13844
subst 13843 52 1 10290 13845
subst 13819 13820 13751 13841 13846
spec 10297 13743 10298
subst 13814 13816 13751 13847 13848
refl 13811
law 13850
subst 13813 13805 13751 13849 13851
+ 1 13808
= 13809 13853
= 13807 1
* 51 13743
+ 12330 13856
* 51 13747
+ 12330 13858
= 13859 1
+ 51 13856
+ 51 13858
= 13862 461
= 13858 1
* 51 13742
+ 55 13865
* 51 13746
+ 292 13867
= 13868 1
+ 1 13865
+ 5 13867
= 13871 8
= 13867 1
* 51 13538
+ 55 13874
* 51 563
+ 292 13876
= 13877 1
+ 1 13874
+ 5 13876
= 13880 8
spec 56 13538 1696
refl 13879
law 13883
subst 13881 13874 13538 13882 13884
+ 1 13876
= 13877 13886
refl 13875
law 13888
subst 13887 55 1 10768 13889
subst 13878 13879 13742 13885 13890
spec 11634 1 11635
spec 11633 13538 13892
subst 13873 13875 13742 13891 13893
refl 13870
law 13895
subst 13872 13865 13742 13894 13896
+ 1 13867
= 13868 13898
refl 13866
law 13900
subst 13899 55 1 10768 13901
subst 13869 13870 13743 13897 13902
spec 11633 13742 13892
subst 13864 13866 13743 13903 13904
refl 13861
law 13906
subst 13863 13856 13743 13905 13907
+ 1 13858
= 13859 13909
refl 13857
law 13911
subst 13910 12330 51 12345 13912
subst 13860 13861 13744 13908 13913
spec 12352 13743 12353
subst 13855 13857 13744 13914 13915
refl 13806
law 13917
subst 13854 13804 13744 13916 13918
subst 13810 13811 13752 13852 13919
spec 10397 1 10398
spec 10396 13744 13921
subst 13750 13806 13752 13920 13922
subst 13750 13752 13553 13803 13923
* 461 13555
* 10393 13558
= 13926 10394
= 13558 1
* 461 461
* 10393 10393
= 13930 1
+ 461 13742
spec 12210 13742 12793
* 1 461
+ 12350 13934
* 51 10393
* 5 10393
+ 13936 13937
= 13938 1
+ 461 13934
+ 10393 13937
= 13941 12209
= 13937 1
+ 52 13538
+ 10229 563
+ 1 563
= 13945 13946
refl 13944
law 13948
subst 13947 52 1 10290 13949
spec 10297 1 10298
subst 13943 13944 13742 13950 13951
refl 13940
law 13953
subst 13942 13934 13742 13952 13954
+ 1 13937
= 13938 13956
= 13936 1
+ 12330 292
= 13959 1
+ 51 55
+ 51 292
= 13962 461
refl 13961
law 13964
subst 13963 55 1 10768 13965
+ 1 292
= 13959 13967
refl 12351
law 13969
subst 13968 12330 51 12345 13970
subst 13960 13961 461 13966 13971
spec 12352 1 12353
subst 13958 12351 461 13972 13973
refl 13935
law 13975
subst 13957 12350 461 13974 13976
subst 13939 13940 13932 13955 13977
spec 10396 461 13921
subst 13931 13935 13932 13978 13979
subst 13931 13932 13744 13933 13980
* 461 198
* 10393 6
= 13983 10394
refl 13982
law 13985
subst 13984 198 461 12816 13986
* 1 6
= 13558 13988
refl 13555
law 13990
subst 13989 198 461 12816 13991
subst 13928 13982 13929 13987 13992
subst 13928 13929 13744 13981 13993
refl 13925
law 13995
subst 13927 13555 13744 13994 13996
* 1 13558
= 13559 13998
refl 13556
law 14000
subst 13999 198 461 12816 14001
subst 13741 13925 13745 13997 14002
subst 13741 13745 13553 13924 14003
refl 13557
law 14005
subst 13740 13556 13553 14004 14006
subst 13562 13722 13563 13739 14007
subst 13562 13563 13554 13721 14008
subst 13561 13557 13554 14009 14006
+ 51 461
+ 51 13742
* 14011 14012
+ 51 10393
+ 51 13746
* 14014 14015
= 14016 1
+ 1 13751
+ 51 14018
+ 14012 14019
+ 5 13753
+ 51 14021
+ 14015 14022
= 14023 1
+ 13742 14019
+ 51 14025
+ 13746 14022
+ 51 14027
= 14028 461
= 14027 1
+ 13538 14019
+ 1 14031
+ 563 14022
+ 5 14033
= 14034 8
= 14033 1
+ 13538 14018
+ 51 14037
+ 563 14021
+ 51 14039
= 14040 461
= 14039 1
spec 13775 13751 13776
subst 14042 13769 13551 13780 14043
refl 14038
law 14045
subst 14041 14037 13551 14044 14046
spec 13611 14018 13618
subst 14036 14038 13579 14047 14048
refl 14032
law 14050
subst 14035 14031 13579 14049 14051
spec 13782 14019 13783
subst 14030 14032 13580 14052 14053
subst 14030 13580 13553 13581 14054
refl 14026
law 14056
subst 14029 14025 13553 14055 14057
+ 14015 1
+ 51 13781
= 14059 14060
spec 12211 13742 12212
spec 14061 14019 14062
subst 14024 14026 13554 14058 14063
* 51 14012
* 461 14012
+ 14065 14066
* 51 14015
* 10393 14015
+ 14068 14069
= 14070 1
+ 14012 14066
+ 14015 14069
= 14073 14059
= 14069 1
+ 1 13547
+ 14012 14076
+ 5 13564
+ 14015 14078
= 14079 1
+ 13742 14076
+ 51 14081
+ 13746 14078
+ 51 14083
= 14084 461
= 14083 1
+ 13538 14076
+ 1 14087
+ 563 14078
+ 5 14089
= 14090 8
spec 13775 13547 13776
refl 14088
law 14093
subst 14091 14087 13751 14092 14094
spec 13782 14076 13783
subst 14086 14088 14018 14095 14096
refl 14082
law 14098
subst 14085 14081 14018 14097 14099
spec 14061 14076 14062
subst 14080 14082 14019 14100 14101
* 1 14012
+ 14065 14103
* 5 14015
+ 14068 14105
= 14106 1
+ 14012 14103
+ 14015 14105
= 14109 14059
= 14105 1
+ 52 13824
+ 10229 13826
= 14113 1
+ 1 13824
+ 5 13826
= 14116 8
refl 14115
law 14118
subst 14117 13824 13547 13833 14119
+ 1 13826
= 14113 14121
refl 14112
law 14123
subst 14122 52 1 10290 14124
subst 14114 14115 14076 14120 14125
spec 10297 13742 10298
subst 14111 14112 14076 14126 14127
refl 14108
law 14129
subst 14110 14103 14076 14128 14130
+ 1 14105
= 14106 14132
= 14068 1
+ 12330 13865
+ 12330 13867
= 14136 1
+ 51 13865
+ 51 13867
= 14139 461
refl 14138
law 14141
subst 14140 13865 13742 13894 14142
= 14136 13898
refl 14135
law 14145
subst 14144 12330 51 12345 14146
subst 14137 14138 14012 14143 14147
spec 12352 13742 12353
subst 14134 14135 14012 14148 14149
refl 14104
law 14151
subst 14133 14065 14012 14150 14152
subst 14107 14108 14077 14131 14153
spec 10396 14012 13921
subst 14075 14104 14077 14154 14155
subst 14075 14077 14019 14102 14156
refl 14072
law 14158
subst 14074 14066 14019 14157 14159
+ 1 14069
= 14070 14161
refl 14067
law 14163
subst 14162 14065 14012 14150 14164
subst 14071 14072 14020 14160 14165
* 14014 1
+ 55 10394
= 14167 14168
spec 10397 461 10398
spec 14169 14012 14170
subst 14017 14067 14020 14166 14171
subst 14017 14020 13554 14064 14172
* 198 1
s 14174
* 14011 14175
* 14014 13544
= 14177 14167
= 13544 1
+ 13742 51
+ 13746 51
= 14181 1
+ 51 13538
+ 1 14183
spec 11666 13538 11668
+ 13538 51
+ 1 14186
+ 563 51
+ 5 14188
= 14189 8
= 13609 13946
spec 15 13538 1696
spec 14191 51 14192
refl 14187
law 14194
subst 14190 14186 14183 14193 14195
spec 13782 51 13783
subst 14182 14187 14184 14196 14197
subst 14182 14184 14012 14185 14198
s 13742
= 1 14181
+ 13742 0
s 14202
+ 13746 0
s 14204
= 14205 198
add0 13742
law 14207
refl 14203
law 14209
subst 14206 14202 13742 14208 14210
addS 13742 0
law 14212
subst 14182 14203 14200 14211 14213
refl 14180
law 14215
subst 14201 14180 14200 14214 14216
= 13544 198
= 13543 1
* 461 1
* 10393 5
= 14221 1
+ 55 13538
+ 292 563
= 14224 13946
refl 14223
law 14226
subst 14225 55 1 10768 14227
spec 10396 1 13921
subst 14222 14223 13742 14228 14229
= 13543 64
refl 14174
law 14232
subst 14231 198 461 12816 14233
subst 14219 14220 13742 14230 14234
refl 14175
law 14236
subst 14218 14174 13742 14235 14237
subst 14179 14200 14180 14217 14238
subst 14179 14180 14012 14199 14239
refl 14176
law 14241
subst 14178 14175 14012 14240 14242
* 1 13544
= 13545 14244
s 198
= 7090 1
+ 461 51
+ 10393 51
= 14249 1
+ 51 12797
+ 51 12768
= 14252 461
refl 14251
law 14254
subst 14253 12797 461 12799 14255
spec 12210 51 12793
subst 14250 14251 14011 14256 14257
s 461
= 1 14249
+ 461 0
s 14261
+ 10393 0
s 14263
= 14264 198
add0 461
law 14266
refl 14262
law 14268
subst 14265 14261 461 14267 14269
addS 461 0
law 14271
subst 14250 14262 14259 14270 14272
refl 14248
law 14274
subst 14260 14248 14259 14273 14275
= 7090 198
refl 14246
law 14278
subst 14277 198 461 12816 14279
subst 14247 14259 14248 14276 14280
subst 14247 14248 14011 14258 14281
* 14246 14175
refl 14283
law 14284
subst 14245 14246 14011 14282 14285
subst 13546 14176 14013 14243 14286
subst 13546 14013 13554 14173 14287
subst 13546 13554 13557 14010 14288
subst 13541 198 5 13542 14289
mp 13534 13535 14290
intro 14291
mp 13531 1696 14292
intro 14293
gen 14294
mp 201 13524 14295
intro 14296
dne 14297
intro 14298
gen 14299
mp 571 13522 14300
intro 14301
spec 203 1 1696
= 0 1
imp 14304 89
imp 474 14305
spec 194 0 1696
spec 14306 1 14307
mp 474 14308 1696
subst 263 1 0 1696 1745
mp 14304 14309 14310
intro 14311
mp 197 14303 14312
intro 14313
gen 14314
mp 562 14302 14315
intro 14316
imp 549 89
all 14318
= 8810 17
imp 14320 89
all 14321
imp 14322 89
imp 14323 89
imp 833 14324
imp 14325 89
imp 14326 89
all 14327
imp 14328 89
* 198 5
spec 539 14330 1696
spec 14329 17 14331
imp 841 89
all 14333
imp 14334 89
spec 14333 1 1696
imp 8817 841
* 604 1
+ 14338 5
= 14339 731
imp 14340 89
all 14341
imp 14342 89
imp 14343 89
imp 6573 14344
imp 14345 89
imp 14346 6582
all 14347
= 542 307
imp 14349 89
all 14350
imp 14351 89
imp 14352 89
imp 317 14353
imp 14354 89
= 307 319
imp 14356 89
all 14357
imp 14358 89
imp 14359 89
imp 317 14360
imp 14361 89
imp 14355 14362
all 14363
all 14364
spec 553 117 1696
spec 14365 17 14366
spec 14348 5 14367
spec 14337 1 14368
mp 549 14369 1696
mp 326 14336 14370
intro 14371
mp 14335 1696 14372
intro 14373
gen 14374
mp 14319 14332 14375
intro 14376
dne 14377
gen 14378
gen 14379
gen 14380
mp 560 14317 14381
intro 14382
mp 548 1696 8956
intro 14384
dne 14385
mp 317 1696 14386
mp 546 1696 1696
intro 14388
intro 14389
mp 548 1696 14390
intro 14391
dne 14392
spec 683 1 1696
= 1 8969
subst 14395 542 132 1696 8980
subst 3515 542 319 8981 14396
mp 320 14394 14397
intro 14398
mp 685 1696 14399
intro 14400
gen 14401
mp 545 14393 14402
intro 14403
dne 14404
mp 323 14387 14405
intro 14406
intro 14407
gen 14408
gen 14409
gen 14410
gen 14411
mp 554 14383 14412
intro 14413
= 528 173
imp 14415 89
all 14416
imp 14417 89
imp 14418 89
imp 526 14419
imp 14420 89
imp 14421 89
all 14422
imp 14423 89
imp 538 14424
all 14425
= 7 173
imp 14427 89
all 14428
imp 14429 89
+ 13525 5
= 14431 0
imp 14432 89
all 14433
imp 14434 89
imp 14435 89
imp 14430 14436
imp 14437 89
imp 14438 89
all 14439
imp 14440 89
ind 538
+ 58 0
= 14443 0
imp 14444 89
all 14445
imp 14446 89
imp 14447 89
imp 465 14448
imp 14449 89
spec 14439 0 1696
mp 465 1696 12734
* 198 0
+ 14453 0
= 14454 0
spec 14445 0 1696
* 6 0
+ 14457 0
= 14458 1
mul0 198
law 14460
add0 14453
law 14462
subst 14459 14453 0 14461 14463
mp 14455 14456 14464
intro 14465
mp 14447 14452 14466
intro 14467
mp 14450 14451 14468
intro 14469
mp 14441 14442 14470
+ 788 5
= 14472 351
imp 14473 89
all 14474
imp 14475 89
imp 14476 89
imp 11834 14477
imp 14478 89
imp 14479 89
all 14480
imp 14481 89
mp 532 1696 1696
intro 14483
intro 14484
mp 534 1696 14485
intro 14486
dne 14487
+ 9018 5
= 14489 779
imp 14490 89
all 14491
imp 14492 89
imp 14493 89
imp 11921 14494
imp 14495 89
imp 14496 89
all 14497
imp 14498 89
= 6 351
imp 14500 89
= 6787 779
imp 14502 89
all 14503
imp 14504 89
+ 788 173
= 14506 351
imp 14507 89
all 14508
imp 14509 89
imp 14510 89
imp 14505 14511
imp 14512 89
spec 14497 6 1696
imp 12767 89
= 6792 5
imp 14516 89
all 14517
imp 14518 89
imp 14515 14519
imp 5970 14520
spec 215 6 1696
spec 14521 351 14522
mp 8139 14523 1696
mp 14501 14524 1696
mp 14505 1696 14525
+ 527 6
= 14527 173
spec 14508 1 1696
+ 785 173
= 14530 1
s 528
s 9002
= 14533 198
refl 14532
law 14535
subst 14534 528 17 1696 14536
addS 527 5
law 14538
subst 14531 14532 173 14537 14539
mp 14528 14529 14540
intro 14541
mp 14510 14526 14542
intro 14543
mp 14513 14514 14544
intro 14545
mp 14499 1696 14546
intro 14547
+ 788 0
= 14549 351
imp 14550 89
all 14551
imp 14552 89
imp 14553 89
imp 9752 14554
imp 14555 89
spec 14497 0 1696
spec 465 117 1696
mp 9752 1696 14558
* 351 198
+ 14560 0
= 14561 173
spec 14551 198 1696
+ 9445 0
= 14564 1
+ 527 351
= 9286 1
+ 64 1
+ 64 173
= 14568 14569
= 1 779
= 1 173
refl 6
law 14573
subst 14572 6 351 1696 14574
refl 351
law 14576
subst 14571 351 6 14575 14577
+ 58 6
refl 14579
law 14580
subst 14570 6 351 14578 14581
subst 14567 14527 173 14540 14582
mulS 351 1
law 14584
add0 14560
law 14586
subst 14565 14560 14566 14585 14587
subst 14565 14566 173 14583 14588
mp 14562 14563 14589
intro 14590
mp 14553 14559 14591
intro 14592
mp 14556 14557 14593
intro 14594
mp 14499 1696 14595
intro 14596
mp 14501 14548 14597
intro 14598
dne 14599
mp 14499 1696 14600
intro 14601
gen 14602
mp 531 14488 14603
intro 14604
dne 14605
intro 14606
mp 534 1696 9176
intro 14608
dne 14609
mp 526 14607 14610
mp 14482 1696 14611
intro 14612
gen 14613
mp 537 1696 14614
intro 14615
dne 14616
intro 14617
gen 14618
mp 14426 14471 14619
gen 14620
mp 540 14414 14621
intro 14622
= 8 351
imp 14624 89
all 14625
imp 14626 89
imp 14627 262
imp 474 14628
all 14629
imp 14630 512
imp 14631 89
imp 14632 89
imp 474 14633
imp 14634 89
imp 14635 89
all 14636
imp 14637 89
imp 520 14638
all 14639
imp 221 89
all 14641
imp 14642 89
imp 14643 262
imp 474 14644
all 14645
imp 14646 205
imp 14647 89
imp 14648 89
imp 474 14649
imp 14650 89
imp 14651 89
all 14652
imp 14653 89
ind 520
= 59 173
imp 14656 89
all 14657
imp 14658 89
imp 14643 14659
imp 474 14660
all 14661
imp 107 89
imp 14662 14663
imp 14664 89
imp 14665 89
imp 465 14666
imp 14667 89
spec 14652 198 1696
= 461 0
imp 14670 89
all 14671
imp 14672 89
spec 186 0 1696
imp 113 474
imp 470 14675
all 14676
spec 130 51 1696
spec 14677 1 14678
spec 14676 0 14679
mp 474 14680 1696
mp 14643 14681 1696
mp 14673 14674 14682
intro 14683
dne 14684
intro 14685
intro 14686
gen 14687
mp 14662 1696 14688
mp 107 14689 8792
intro 14690
mp 14665 14452 14691
intro 14692
mp 14668 14669 14693
intro 14694
mp 14654 14655 14695
= 8 779
imp 14697 89
all 14698
imp 14699 89
imp 14700 262
imp 474 14701
all 14702
imp 852 89
imp 14703 14704
imp 14705 89
imp 14706 89
imp 474 14707
imp 14708 89
imp 14709 89
all 14710
imp 14711 89
* 5 173
= 461 14713
imp 14714 89
all 14715
imp 14716 89
* 17 351
= 59 14718
imp 14719 89
all 14720
imp 14721 89
imp 14627 14722
imp 474 14723
all 14724
= 118 14713
imp 14726 89
all 14727
imp 14728 89
imp 14729 89
imp 14725 14730
imp 14731 89
imp 14732 89
imp 14717 14733
imp 14734 89
spec 14710 13988 1696
= 461 173
imp 14737 89
all 14738
imp 14739 89
spec 481 1 1696
spec 480 6 14741
mp 474 14742 1696
spec 465 5 1696
mp 14740 14743 14744
mp 14717 1696 14745
imp 14572 89
= 70 153
imp 14748 89
all 14749
imp 14750 89
imp 1797 14751
spec 493 1 1696
spec 492 5 14753
spec 14752 173 14754
imp 587 245
imp 474 14756
spec 14757 1 1696
mp 474 14758 1696
spec 495 17 12044
spec 214 173 9542
mp 14627 14761 1696
mp 14747 14762 1696
mp 526 14760 14763
mp 508 14759 14764
mp 262 14755 14765
mp 14722 1696 14766
intro 14767
= 64 14713
spec 14720 5 1696
= 1447 14718
subst 263 1 173 1696 1745
* 1 351
= 527 14773
spec 66 173 1696
spec 14774 5 14775
subst 14771 173 1 14772 14776
mp 14769 14770 14777
intro 14778
mp 14722 1696 14779
intro 14780
mp 14747 14768 14781
intro 14782
dne 14783
intro 14784
intro 14785
gen 14786
mp 14725 1696 14787
= 8 14713
imp 14789 89
all 14790
imp 14791 89
spec 7928 1 7929
spec 9697 13988 14793
mp 126 14794 1696
spec 503 1 1696
spec 502 6 14796
mp 14740 14797 14744
mp 14792 14795 14798
mp 14729 14788 14799
intro 14800
mp 14732 14746 14801
intro 14802
mp 14735 14736 14803
intro 14804
intro 14805
mp 126 1696 1696
intro 14807
intro 14808
mp 513 1696 14809
intro 14810
dne 14811
mp 126 14806 14812
intro 14813
mp 511 1696 1696
intro 14815
intro 14816
mp 513 1696 14817
intro 14818
dne 14819
mp 511 14814 14820
intro 14821
mp 514 1696 1696
intro 14823
intro 14824
mp 516 1696 14825
intro 14826
dne 14827
mp 514 14822 14828
intro 14829
mp 516 1696 8096
intro 14831
dne 14832
mp 474 14830 14833
intro 14834
mp 517 14835 1696
mp 14712 1696 14836
intro 14837
gen 14838
mp 519 1696 14839
intro 14840
dne 14841
intro 14842
gen 14843
mp 14640 14696 14844
gen 14845
mp 522 14623 14846
intro 14847
+ 10232 1
= 14849 69
imp 14850 89
all 14851
imp 14852 89
= 25 10232
imp 14854 89
all 14855
imp 14856 89
= 118 11037
imp 14858 89
all 14859
imp 14860 89
+ 11037 1
= 14862 5
imp 14863 89
all 14864
imp 14865 89
imp 14866 126
imp 14861 14867
spec 9698 10229 9699
spec 14868 59 14869
= 5 10229
spec 9549 10229 9550
= 1 10232
refl 10229
law 14874
subst 14873 10229 5 4804 14875
mp 14871 14872 14876
mp 14857 14870 14877
= 14862 153
imp 14879 89
all 14880
imp 14881 89
imp 474 14882
imp 11856 14883
= 152 3504
imp 14885 89
all 14886
imp 14887 89
imp 113 14888
imp 9744 14889
all 14890
+ 4211 1
= 14892 153
imp 14893 89
all 14894
imp 14895 89
imp 113 14896
imp 2386 14897
all 14898
all 14899
spec 162 5 1696
spec 14900 5 14901
spec 14891 51 14902
spec 14884 1 14903
mp 8131 14904 8133
mp 474 14905 1696
mp 14853 14878 14906
intro 14907
gen 14908
gen 14909
mp 504 14848 14910
intro 14911
+ 5109 1
= 14913 12768
imp 14914 89
all 14915
imp 14916 89
= 5164 18
imp 14918 89
all 14919
imp 14920 89
imp 14921 1398
all 14922
spec 171 5 1696
spec 14923 1 14924
spec 169 51 14925
= 174 12768
imp 14927 89
all 14928
imp 14929 89
= 14913 173
imp 14931 89
all 14932
imp 14933 89
+ 5114 1
= 14935 351
imp 14936 89
all 14937
imp 14938 89
= 14935 5
imp 14940 89
all 14941
imp 14942 89
imp 5970 14943
imp 14939 14944
+ 5151 1
= 14946 17
imp 14947 89
all 14948
imp 14949 89
= 14946 5
imp 14951 89
all 14952
imp 14953 89
imp 113 14954
imp 14950 14955
all 14956
spec 130 12768 1696
spec 14957 6 14958
spec 14945 12797 14959
= 12768 6
imp 12771 14943
spec 115 12768 1696
spec 14962 6 14963
subst 14572 6 10393 12786 14574
subst 12771 10393 6 14965 12769
mp 14961 14964 14966
mp 14934 14960 14967
= 7 12768
imp 14969 89
all 14970
imp 14971 89
= 352 173
imp 14973 89
all 14974
imp 14975 89
imp 191 5970
imp 14976 14977
spec 5983 198 5984
spec 14978 12797 14979
mp 178 14980 1696
= 198 12797
imp 12796 191
spec 115 198 1696
spec 14983 12797 14984
subst 12800 12797 461 12799 12814
subst 12796 461 12797 14986 12816
mp 14982 14985 14987
mp 14972 14981 14988
mp 14930 14968 14989
mp 14917 14926 14990
intro 14991
gen 14992
gen 14993
mp 497 14912 14994
intro 14995
= 1494 572
imp 14997 89
all 14998
imp 14999 89
* 117 64
= 15001 69
spec 14998 64 1696
* 132 3256
= 15004 1
* 394 5
* 3504 17
= 15007 1447
refl 15006
law 15009
subst 15008 394 17 1696 15010
= 1 15007
spec 5031 5 5032
subst 15012 15006 15001 15013 15010
subst 15005 15006 69 15011 15014
mp 15002 15003 15015
intro 15016
mp 15000 1696 15017
intro 15018
gen 15019
mp 485 1696 15020
intro 15021
dne 15022
intro 15023
gen 15024
gen 15025
gen 15026
mp 494 14996 15027
intro 15028
+ 12330 1
= 15030 69
imp 15031 89
all 15032
imp 15033 89
= 461 12330
imp 15035 89
all 15036
imp 15037 89
= 15030 5
imp 15039 89
all 15040
imp 15041 89
imp 15042 474
imp 15038 15043
spec 14677 12330 14678
spec 15044 59 15045
= 51 12330
= 51 1
imp 15048 474
spec 115 51 1696
spec 15049 12330 15050
= 1 12330
refl 12330
law 15053
subst 15052 12330 51 12345 15054
mp 15047 15051 15055
mp 15038 15046 15056
= 15030 153
imp 15058 89
all 15059
imp 15060 89
imp 474 15061
imp 712 15062
= 9763 3504
imp 15064 89
all 15065
imp 15066 89
imp 113 15067
imp 583 15068
all 15069
spec 9778 5 9779
spec 15070 51 15071
spec 15063 1 15072
mp 470 15073 1696
mp 474 15074 1696
mp 15034 15057 15075
intro 15076
intro 15077
gen 15078
gen 15079
mp 482 15029 15080
intro 15081
imp 102 465
spec 180 0 1696
spec 15083 1 15084
mp 102 15085 11816
gen 15086
mp 466 15082 15087
intro 15088
= 51 299
imp 15090 89
all 15091
imp 15092 89
imp 15093 89
imp 297 15094
imp 15095 89
= 51 319
imp 15097 89
all 15098
imp 15099 89
imp 15100 89
imp 317 15101
imp 15102 89
s 4171
+ 15104 1
= 15105 333
imp 15106 89
all 15107
imp 15108 89
+ 338 4171
= 51 15110
imp 15111 89
all 15112
imp 15113 89
imp 15114 89
imp 15109 15115
imp 15116 89
imp 15103 15117
imp 428 15118
all 15119
all 15120
imp 15096 89
imp 15121 15122
imp 15123 89
imp 15124 89
imp 15096 15125
imp 15126 89
imp 15127 89
all 15128
imp 15129 89
spec 457 51 1696
s 12330
= 237 15132
imp 15133 89
all 15134
imp 15135 89
* 1 15132
+ 15137 51
= 51 15138
imp 15139 89
all 15140
imp 15141 89
imp 15142 89
imp 15136 15143
imp 15144 89
* 173 51
s 15146
= 7 15147
imp 15148 89
all 15149
imp 15150 89
* 1 15147
+ 15152 5
= 51 15153
imp 15154 89
all 15155
imp 15156 89
imp 15157 89
imp 15151 15158
imp 15159 89
s 4176
+ 15161 1
* 331 51
s 15163
= 15162 15164
imp 15165 89
all 15166
imp 15167 89
* 1 15164
+ 15169 4176
= 51 15170
imp 15171 89
all 15172
imp 15173 89
imp 15174 89
imp 15168 15175
imp 15176 89
imp 15160 15177
imp 428 15178
all 15179
all 15180
imp 15145 89
imp 15181 15182
imp 15183 89
imp 15184 89
imp 15145 15185
imp 15186 89
spec 15128 51 1696
+ 236 0
= 15189 15132
spec 15134 0 1696
= 15189 1
+ 51 51
= 1 15132
= 15132 1
= 1 15193
= 15193 1
+ 51 0
s 15198
= 15199 198
add0 51
law 15201
refl 15199
law 15203
subst 15200 15198 51 15202 15204
addS 51 0
law 15206
subst 15197 15199 236 15205 15207
refl 15193
law 15209
subst 15196 15193 236 15208 15210
= 15132 198
refl 15132
law 15213
subst 15212 12330 51 12345 15214
subst 15195 236 15193 15211 15215
subst 15194 15132 15193 15216 15214
+ 15193 0
add0 15193
law 15219
= 15189 12802
refl 15189
law 15222
subst 15221 236 15193 15211 15223
subst 15192 15218 15193 15220 15224
subst 15192 15193 15132 15217 15225
mp 15190 15191 15226
intro 15227
mp 15136 1696 15228
* 0 15132
+ 15230 51
= 51 15231
spec 15140 0 1696
= 1 15231
= 15231 1
+ 0 51
spec 3 51 1696
= 15231 12797
= 15230 1
* 0 15193
spec 49 15193 1696
= 15230 48
refl 15230
law 15243
subst 15242 15132 15193 15216 15244
subst 15239 15240 0 15241 15245
refl 15231
law 15247
subst 15238 15230 0 15246 15248
subst 15235 15236 51 15237 15249
subst 15234 15231 51 15250 15248
mp 15232 15233 15251
intro 15252
mp 15142 15229 15253
intro 15254
mp 15145 1696 15255
mp 15181 1696 8195
mp 15145 15257 15255
intro 15258
mp 15184 15256 15259
intro 15260
mp 15187 15188 15261
intro 15262
mp 15130 15131 15263
intro 15264
gen 15265
mp 460 15089 15266
intro 15267
intro 1771
gen 15269
intro 15270
gen 15271
gen 15272
mp 424 15268 15273
intro 15274
imp 6240 89
mp 266 1696 1696
intro 15277
intro 15278
mp 268 1696 15279
intro 15280
dne 15281
spec 265 5 15282
mp 273 15283 1696
= 51 5
imp 15048 89
imp 258 15286
spec 194 51 1696
spec 15287 5 15288
mp 241 1696 1696
intro 15290
intro 15291
mp 253 1696 15292
intro 15293
dne 15294
mp 241 15289 15295
subst 248 5 51 1696 2873
mp 15285 15296 15297
intro 15298
mp 15276 15284 15299
intro 15300
mp 274 1696 15301
spec 92 5 1696
subst 398 5 1 1696 15303
intro 15304
mp 275 15302 15305
intro 15306
intro 15307
intro 15308
gen 15309
gen 15310
mp 282 15275 15311
intro 15312
imp 122 89
= 226 225
= 225 4138
= 17 117
imp 15316 15317
imp 12739 15318
= 4138 226
imp 15320 1666
imp 1398 15321
all 15322
spec 231 5 1696
spec 15323 17 15324
spec 15319 1 15325
imp 14704 587
spec 211 17 1696
spec 15327 5 15328
mp 15314 15329 1696
mp 598 15326 15330
* 117 6
= 1 15332
refl 225
law 15334
subst 15333 225 226 1696 15335
mp 15315 15331 15336
subst 248 5 17 15337 2873
mp 37 1696 15338
intro 15339
= 4138 225
imp 15341 5649
imp 137 15342
* 132 198
= 15344 226
imp 15345 2047
imp 2747 15346
all 15347
spec 231 17 1696
spec 15348 5 15349
spec 15343 1 15350
mp 122 15351 1696
mp 227 15352 1696
mp 37 1696 15353
intro 15354
mp 15314 15340 15355
intro 15356
dne 15357
intro 15358
gen 15359
gen 15360
gen 15361
mp 235 15313 15362
intro 15363
= 13988 0
= 132 133
= 1 10407
refl 4837
law 15368
subst 15367 4837 117 11201 15369
subst 15366 0 1 14310 15370
subst 2344 118 17 1696 15371
intro 15372
= 14568 0
= 10874 0
imp 15375 196
spec 223 64 1696
spec 15376 1 15377
+ 3256 5
= 15379 1
= 1 14713
mulS 1 5
law 15382
refl 13988
law 15384
subst 15381 13988 14568 15383 15385
subst 15380 13988 0 1696 15386
mp 15374 15378 15387
mp 196 15373 15388
intro 15389
+ 15332 13988
+ 15332 0
= 15391 15392
+ 1 14713
= 15394 12802
= 14713 0
imp 15395 15396
+ 1 14718
= 15398 13
= 14718 5
imp 15399 15400
all 15401
spec 46 13988 1696
spec 15402 0 15403
spec 15397 15332 15404
* 132 173
+ 15406 14713
= 15407 1
* 118 6
* 5163 173
= 15410 1
* 17 6
* 117 173
= 15413 1
+ 15406 0
= 1 15415
add0 15332
law 15417
refl 15392
law 15419
subst 15416 15392 15332 15418 15420
= 1 15406
refl 15332
law 15423
subst 15422 15332 15412 1696 15424
subst 15414 15332 15392 15421 15425
* 1 173
= 15410 15427
refl 15409
law 15429
subst 15428 118 17 1696 15430
subst 15411 15412 15392 15426 15431
+ 4176 117
+ 64 15433
+ 1 15434
= 1 15410
* 5110 10393
+ 5 132
* 15438 5081
= 15439 1
+ 1 64
+ 15441 15433
+ 13038 1
+ 5 10874
= 15443 15444
spec 22 64 10178
spec 15445 15433 15446
* 1 10393
* 117 10393
+ 15448 15449
* 5 5081
* 132 5081
+ 15451 15452
= 15453 1
+ 15441 15449
+ 13038 15452
= 15456 15443
= 15452 1
+ 117 4176
spec 10623 4176 10624
+ 11037 153
* 132 51
+ 15462 151
= 15463 1
+ 117 153
+ 132 151
= 15466 133
refl 15465
law 15468
subst 15467 153 4176 4192 15469
= 15463 13323
spec 53 117 1696
refl 15461
law 15473
subst 15471 11037 117 15472 15474
subst 15464 15465 15459 15470 15475
* 132 461
+ 15462 1494
= 15477 15478
spec 13108 51 13109
spec 15479 5 15480
subst 15458 15461 15459 15476 15481
subst 15458 15459 15433 15460 15482
refl 15455
law 15484
subst 15457 15449 15433 15483 15485
+ 1 15452
= 15453 15487
= 15451 1
+ 52 64
+ 10229 3256
+ 1 3256
= 15491 15492
refl 15490
law 15494
subst 15493 52 1 10290 15495
spec 10297 5 10298
subst 15489 15490 15441 15496 15497
refl 15450
law 15499
subst 15488 15448 15441 15498 15500
subst 15454 15455 15442 15486 15501
* 15438 1
+ 59 1494
= 15503 15504
spec 79 117 10308
spec 15505 10393 15506
subst 15440 15450 15442 15502 15507
subst 15440 15442 15435 15447 15508
* 5110 6
* 15438 173
= 15511 15503
refl 15510
law 15513
subst 15512 6 10393 12786 15514
spec 10623 1 10624
subst 15428 118 5110 15516 15430
subst 15411 15510 15437 15515 15517
subst 15411 15437 15435 15509 15518
subst 15436 15409 15435 15519 15430
+ 15433 15441
+ 4155 132
+ 15522 13038
= 15523 1
+ 64 117
+ 1 15525
+ 4176 15526
+ 3256 132
+ 5 15528
+ 4155 15529
= 15530 1
+ 4176 15525
+ 1 15532
+ 4155 15528
+ 5 15534
= 15535 8
+ 4155 10874
+ 3256 12196
= 15537 15538
spec 13215 64 13216
spec 15539 117 15540
refl 15533
law 15542
subst 15536 15532 15434 15541 15543
spec 13215 1 13216
spec 12198 15525 15545
subst 15531 15533 15435 15544 15546
+ 117 15441
+ 4176 15548
+ 132 13038
+ 4155 15550
= 15551 12196
= 15550 1
+ 117 64
+ 1 15554
+ 132 3256
+ 5 15556
= 15557 8
spec 10623 64 10624
refl 15555
law 15560
subst 15558 15554 15525 15559 15561
spec 5146 64 10643
subst 15553 15555 15526 15562 15563
refl 15549
law 15565
subst 15552 15548 15526 15564 15566
+ 15522 1
+ 4155 133
= 15568 15569
+ 1012 5
+ 15571 1
= 15572 13211
all 15573
spec 23 4176 1696
spec 15574 117 15575
spec 15570 15441 15576
subst 15524 15549 15527 15567 15577
subst 15524 15527 15435 15547 15578
+ 15433 13988
+ 15522 14713
= 15581 15568
= 14713 1
= 14713 59
subst 15584 6 10393 12786 15385
subst 15583 15448 15441 15498 15585
refl 15580
law 15587
subst 15582 13988 15441 15586 15588
= 15407 15394
= 15406 1
= 15406 1494
subst 15592 6 10393 12786 15424
subst 15591 15449 15433 15483 15593
refl 15391
law 15595
subst 15590 15332 15433 15594 15596
subst 15408 15580 15521 15589 15597
subst 15408 15521 15435 15579 15598
subst 15408 15435 15409 15520 15599
subst 15408 15409 15392 15432 15600
mp 15393 15405 15601
mp 15365 15390 15602
mp 5649 1696 15603
intro 15604
gen 15605
mp 121 1696 15606
intro 15607
dne 15608
intro 15609
intro 15610
gen 15611
gen 15612
gen 15613
mp 232 15364 15614
intro 15615
+ 5 198
= 15617 0
= 198 0
imp 15618 15619
imp 222 15620
all 15621
= 12802 0
imp 15623 1529
ind 222
mp 15624 15625 2278
= 9 0
nz 8
law 15628
s 18
= 15630 1
+ 17 6
= 1 15632
addS 5 1
law 15634
refl 15617
law 15636
subst 15633 15617 9 15635 15637
subst 15631 15617 0 1696 15638
mp 15627 15629 15639
intro 15640
dne 15641
intro 15642
intro 15643
gen 15644
mp 15622 15626 15645
gen 15646
mp 224 15616 15647
intro 15648
spec 5983 1 5984
spec 11810 5 15650
spec 7071 1 7072
mp 113 15652 1696
mp 192 15653 1696
mp 191 15651 15654
mp 209 15655 1696
mp 8176 8177 15656
intro 15657
dne 15658
intro 15659
intro 15660
gen 15661
gen 15662
mp 220 15649 15663
intro 15664
mp 197 14303 1696
= 780 117
imp 15667 89
all 15668
imp 15669 89
spec 15668 1 1696
+ 779 5
= 15672 1
= 1 138
refl 140
law 15675
subst 15674 140 17 1696 15676
subst 5652 17 140 15677 5660
= 15672 133
+ 51 5110
+ 117 198
+ 132 6
= 1 15682
= 15682 1
+ 132 10393
= 15685 1
+ 51 5163
= 15687 461
refl 5142
law 15689
subst 15688 118 5110 15516 15690
+ 132 461
+ 51 133
= 15692 15693
spec 10635 51 10636
spec 15694 1 15695
subst 15686 5142 15680 15691 15696
= 15682 133
refl 15681
law 15699
subst 15698 198 461 12816 15700
subst 15684 5141 15680 15697 15701
subst 15683 15681 15680 15702 15700
+ 5083 1
+ 5139 5
= 15705 1
+ 5139 1
= 15707 15693
spec 12211 117 12212
spec 15708 1 15709
subst 15706 5142 15680 15691 15710
= 15672 13
refl 352
law 15713
subst 15712 351 5083 11211 15714
subst 15673 15704 15680 15711 15715
subst 15673 15680 15681 15703 15716
subst 15679 198 5 13542 15717
subst 15673 140 17 15678 15718
mp 11805 15671 15719
intro 15720
mp 15670 1696 15721
intro 15722
gen 15723
mp 201 15666 15724
intro 15725
dne 15726
mp 11808 1696 15727
intro 15728
= 117 118
subst 15730 0 1 14310 4843
subst 6266 25 5 1696 15731
mp 37 1696 15732
intro 15733
dne 15734
mp 11808 1696 15735
intro 15736
mp 197 15729 15737
intro 15738
dne 15739
mp 11808 1696 15740
intro 15741
gen 15742
mp 112 1696 15743
intro 15744
dne 15745
intro 15746
intro 15747
gen 15748
gen 15749
mp 216 15665 15750
intro 15751
imp 191 89
= 8 173
imp 15754 89
all 15755
imp 15756 89
imp 15753 15757
all 15758
imp 211 15759
all 15760
imp 102 89
imp 15762 14643
all 15763
ind 211
mp 102 1696 11816
intro 15766
dne 15767
intro 15768
gen 15769
mp 15764 15765 15770
= 25 351
imp 15772 89
all 15773
imp 15774 89
spec 180 1 1696
spec 179 17 15776
spec 15327 1 1696
= 780 6
imp 15779 89
all 15780
imp 15781 89
imp 852 15782
spec 180 17 1696
spec 15783 1 15784
mp 126 15785 1696
subst 5980 198 5 13542 15786
mp 11808 1696 15787
intro 15788
mp 512 15778 15789
mp 508 15777 15790
subst 14700 198 5 13542 15791
mp 15775 1696 15792
intro 15793
gen 15794
mp 201 15666 15795
intro 15796
dne 15797
mp 15757 1696 15798
intro 15799
spec 102 6 1696
subst 14627 0 1 14310 15801
mp 15757 1696 15802
intro 15803
mp 197 15800 15804
intro 15805
dne 15806
intro 15807
gen 15808
intro 15809
gen 15810
mp 15761 15771 15811
mp 212 15752 15812
intro 15813
imp 15619 89
= 6 198
imp 15816 89
all 15817
imp 15818 89
imp 15815 15819
imp 203 15820
all 15821
= 0 198
imp 15823 89
all 15824
imp 15825 89
imp 1538 15826
ind 203
dne 3040
intro 15829
mp 15827 15828 15830
= 198 198
spec 15817 1 1696
refl 198
law 15834
mp 15832 15833 15835
intro 15836
intro 15837
intro 15838
gen 15839
mp 15822 15831 15840
mp 204 15814 15841
intro 15842
mp 191 15651 1696
spec 115 1 1696
spec 114 5 15845
subst 248 5 1 1696 2873
mp 263 15846 15847
mp 209 15844 15848
mp 8176 8177 15849
intro 15850
intro 15851
gen 15852
gen 15853
mp 195 15843 15854
intro 15855
nz 1
law 15857
= 15617 12772
+ 1 6
= 15860 12802
= 6 0
imp 15861 15862
+ 1 173
= 15864 13
= 173 5
imp 15865 15866
all 15867
spec 46 198 1696
spec 15868 0 15869
spec 15863 5 15870
= 15632 1
= 1 4836
refl 12772
law 15874
subst 15873 12772 5 12776 15875
subst 12752 5 12772 15876 1696
+ 17 10393
= 15878 1
+ 17 461
= 15880 12761
spec 10477 51 10478
spec 15881 1 15882
subst 15879 11665 12749 12759 15883
= 15632 25
subst 15885 198 461 12816 15637
subst 15872 11664 12749 15884 15886
subst 15872 12749 7 12791 15887
subst 15872 7 12772 15877 15888
mp 15859 15871 15889
mp 15619 15858 15890
mp 89 1696 15891
intro 15892
gen 15893
mp 184 1696 15894
intro 15895
dne 15896
intro 15897
gen 15898
mp 187 15856 15899
intro 15900
spec 14974 1 1696
+ 351 5
= 15903 198
= 1 140
refl 25
law 15906
subst 15905 25 5 1696 15907
subst 248 5 25 15908 2873
= 15903 1
+ 51 42
s 25
s 140
= 1 15913
= 15913 1
+ 42 51
+ 5 117
+ 15917 51
= 15918 1
+ 1 5081
spec 11666 17 11668
+ 1 5109
+ 5 5114
= 15923 8
refl 15922
law 15925
subst 15924 5109 5081 5113 15926
+ 15917 1
= 15928 10475
spec 22 17 10178
spec 15929 51 15930
subst 15919 15922 15920 15927 15931
subst 15919 15920 15911 15921 15932
s 42
= 1 15918
+ 42 0
s 15936
+ 15917 0
s 15938
= 15939 198
add0 42
law 15941
refl 15937
law 15943
subst 15940 15936 42 15942 15944
addS 42 0
law 15946
subst 15919 15937 15934 15945 15947
refl 15916
law 15949
subst 15935 15916 15934 15948 15950
= 15913 198
spec 5111 1 5112
refl 15912
law 15954
subst 15952 25 42 15953 15955
subst 15915 15934 15916 15951 15956
subst 15915 15916 15911 15933 15957
subst 15914 15912 15911 15958 15955
+ 5083 5
= 15960 1
+ 51 140
= 15962 461
refl 12761
law 15964
subst 15963 25 42 15953 15965
= 15704 5142
spec 12211 17 12212
spec 15967 1 15968
subst 15961 12761 15911 15966 15969
= 15903 13
refl 174
law 15972
subst 15971 173 5081 5129 15973
subst 15910 12760 15911 15970 15974
subst 15910 15911 15912 15959 15975
subst 15904 25 5 15909 15976
mp 175 15902 15977
intro 15978
mp 14976 1696 15979
intro 15980
gen 15981
mp 112 1696 15982
intro 15983
dne 15984
intro 15985
gen 15986
gen 15987
mp 181 15901 15988
intro 15989
spec 135 1 1696
+ 118 5
= 15992 18
= 5164 118
= 5163 117
imp 15994 15995
= 7627 8
= 7626 5
imp 15997 15998
all 15999
spec 40 118 1696
spec 16000 17 16001
spec 15996 5 16002
+ 5163 17
= 16004 1
+ 1 15917
+ 138 5
= 1 16007
= 16007 1
+ 5076 5
= 16010 1
+ 5 5110
spec 32 117 10493
+ 17 5163
= 16014 25
refl 10475
law 16016
subst 16015 118 5110 15516 16017
+ 5076 1
+ 17 133
= 16019 16020
spec 10136 117 10137
spec 16021 1 16022
subst 16011 10475 16012 16018 16023
subst 16011 16012 16006 16013 16024
= 16007 13
spec 10623 5 10624
refl 164
law 16028
subst 16026 140 15917 16027 16029
subst 16009 15928 16006 16025 16030
subst 16008 164 16006 16031 16029
+ 5110 5
+ 15438 17
= 16034 1
+ 1 140
+ 5 138
= 16037 8
refl 16036
law 16039
subst 16038 140 15917 16027 16040
+ 15438 1
= 16042 5145
spec 22 117 10178
spec 16043 5 16044
subst 16035 16036 16006 16041 16045
= 16004 42
refl 15992
law 16048
subst 16047 118 5110 15516 16049
subst 16005 16033 16006 16046 16050
subst 16005 16006 164 16032 16051
subst 16005 164 18 1696 16052
mp 15993 16003 16053
mp 119 15991 16054
intro 16055
mp 137 1696 16056
intro 16057
gen 16058
mp 167 1696 16059
intro 16060
dne 16061
intro 16062
gen 16063
gen 16064
gen 16065
mp 172 15990 16066
intro 16067
+ 1207 1
= 16069 151
imp 16070 89
all 16071
imp 16072 89
+ 4935 1
= 16074 1207
imp 16075 89
all 16076
imp 16077 89
+ 4176 1494
+ 1207 16079
= 16080 151
spec 16076 16079 1696
+ 4155 64
+ 4935 16083
= 16084 1127
= 1 10024
refl 694
law 16087
subst 16086 694 132 1696 16088
subst 8971 132 694 16089 8973
* 10024 5
+ 4155 16091
+ 4935 16092
* 10024 1
= 16093 16094
= 1 5163
refl 118
law 16097
subst 16096 118 17 1696 16098
subst 5652 17 118 16099 5660
= 16093 1
+ 4176 1012
+ 4159 16102
+ 64 16103
* 694 118
* 10024 5163
= 1 16106
= 16106 1
+ 5 353
* 16109 5110
+ 17 731
* 16111 15438
= 16112 1
+ 64 4176
+ 4159 1012
+ 16114 16115
+ 3256 4155
+ 1057 6516
+ 16117 16118
= 16119 1
+ 4176 16115
+ 64 16121
+ 4155 16118
+ 3256 16123
= 16124 10874
+ 4155 10106
+ 1057 12196
= 16126 16127
spec 13215 4159 13216
spec 16128 1012 16129
refl 16122
law 16131
subst 16125 16121 16103 16130 16132
+ 16117 1
= 16134 15538
spec 10984 4176 10985
spec 16135 16115 16136
subst 16120 16122 16104 16133 16137
* 5 5110
* 353 5110
+ 16139 16140
* 17 15438
* 731 15438
+ 16142 16143
= 16144 1
+ 16114 16140
+ 16117 16143
= 16147 16134
= 16143 1
+ 1352 1207
+ 6392 4935
= 16151 1
+ 4159 1207
+ 1057 4935
= 16154 10106
spec 10704 117 10705
refl 16153
law 16157
subst 16155 1207 1012 16156 16158
+ 1 4935
= 16151 16160
refl 16150
law 16162
subst 16161 1352 4159 10706 16163
subst 16152 16153 16115 16159 16164
* 731 8
+ 6392 1610
= 16166 16167
* 307 8
* 307 5
+ 16170 1991
= 16169 16171
all 16172
spec 74 353 1696
spec 16173 1 16174
spec 16168 117 16175
subst 16149 16150 16115 16165 16176
refl 16146
law 16178
subst 16148 16140 16115 16177 16179
+ 1 16143
= 16144 16181
= 16142 1
+ 59 4176
+ 69 4155
= 16185 13060
refl 16184
law 16187
subst 16186 59 64 12256 16188
spec 10246 1 10247
spec 72 117 16190
subst 16183 16184 16114 16189 16191
refl 16141
law 16193
subst 16182 16139 16114 16192 16194
subst 16145 16146 16116 16180 16195
* 16111 1
+ 70 1610
= 16197 16198
* 140 1
+ 394 59
= 16200 16201
all 16202
spec 80 5 1696
spec 16203 353 16204
spec 16199 5110 16205
subst 16113 16141 16116 16196 16206
subst 16113 16116 16104 16138 16207
* 16109 118
* 16111 5163
= 16210 16197
refl 16209
law 16212
subst 16211 118 5110 15516 16213
* 1 5163
= 16106 16215
spec 10338 5 10339
refl 16105
law 16218
subst 16216 694 16109 16217 16219
subst 16108 16209 16110 16214 16220
subst 16108 16110 16104 16208 16221
subst 16107 16105 16104 16222 16219
+ 4159 4176
+ 64 16224
+ 1012 16225
+ 1057 4155
+ 3256 16227
+ 6516 16228
= 16229 1
+ 1012 16224
+ 64 16231
+ 6516 16227
+ 3256 16233
= 16234 10874
= 16233 1
+ 1012 4176
+ 4159 16237
+ 6516 4155
+ 1057 16239
= 16240 10106
+ 6516 1
+ 1 6516
= 16242 16243
spec 15 1012 1696
spec 16244 4176 16245
refl 16238
law 16247
subst 16241 16237 16102 16246 16248
+ 6516 10106
+ 1057 16242
= 16250 16251
+ 6543 8
+ 6543 1
+ 5 16254
= 16253 16255
all 16256
spec 34 1012 1696
spec 16257 4159 16258
spec 16252 4176 16259
subst 16236 16238 16103 16249 16260
refl 16232
law 16262
subst 16235 16231 16103 16261 16263
+ 6516 10874
+ 3256 16242
= 16265 16266
spec 16257 64 16258
spec 16267 16224 16268
subst 16230 16232 16104 16264 16269
* 694 1
+ 4176 16271
+ 1012 16272
+ 6516 16092
= 16274 16242
= 16092 1
+ 64 4159
+ 4176 16277
+ 3256 1057
+ 4155 16279
= 16280 1
+ 4176 4159
+ 64 16282
+ 4155 1057
+ 3256 16284
= 16285 10874
spec 13061 4159 13062
refl 16283
law 16288
subst 16286 16282 16224 16287 16289
spec 15539 4159 15540
subst 16281 16283 16225 16290 16291
= 16092 12196
= 16091 1
* 16109 1
* 16111 5
= 16296 1
+ 59 1352
+ 69 6392
= 16299 1
+ 64 1352
+ 3256 6392
= 16302 10874
refl 16301
law 16304
subst 16303 1352 4159 10706 16305
= 16299 10710
refl 16298
law 16308
subst 16307 59 64 12256 16309
subst 16300 16301 16277 16306 16310
spec 16199 1 16205
subst 16297 16298 16277 16311 16312
= 16091 64
refl 16271
law 16315
subst 16314 694 16109 16217 16316
subst 16294 16295 16277 16313 16317
refl 16272
law 16319
subst 16293 16271 16277 16318 16320
subst 16276 16278 16225 16292 16321
refl 16273
law 16323
subst 16275 16272 16225 16322 16324
+ 1 16092
= 16093 16326
+ 1207 16272
refl 16328
law 16329
subst 16327 1207 1012 16156 16330
subst 16101 16273 16226 16325 16331
subst 16101 16226 16104 16270 16332
subst 16101 16104 16105 16223 16333
subst 16095 118 17 16100 16334
subst 16085 694 132 16090 16335
mp 16081 16082 16336
intro 16337
mp 16078 1696 16338
intro 16339
gen 16340
mp 121 1696 16341
intro 16342
dne 16343
mp 16073 1696 16344
intro 16345
gen 16346
mp 136 1696 16347
intro 16348
dne 16349
intro 16350
intro 16351
gen 16352
gen 16353
gen 16354
gen 16355
mp 163 16068 16356
intro 16357
+ 5073 1
= 16359 138
imp 16360 89
all 16361
imp 16362 89
+ 1210 1
= 16364 5073
imp 16365 89
all 16366
imp 16367 89
+ 5073 8
= 16369 138
spec 16366 8 1696
+ 1210 18
= 16372 5110
+ 10024 1
= 16372 16374
= 16372 1
+ 5 5136
+ 1 16377
+ 694 118
+ 10024 5163
= 1 16380
= 16380 1
+ 16109 5110
+ 16111 15438
= 16384 1
+ 1 5136
+ 5 16386
spec 32 5136 10493
+ 353 5110
+ 5 16389
+ 731 15438
+ 17 16391
= 16392 25
= 16391 1
+ 1 5073
+ 5 1210
= 16396 8
spec 10338 117 10339
refl 16395
law 16399
subst 16397 5073 5136 16398 16400
+ 307 8
+ 5 1919
= 16402 16403
all 16404
spec 34 353 1696
spec 16405 1 16406
spec 5101 117 16407
subst 16394 16395 16386 16401 16408
refl 16390
law 16410
subst 16393 16389 16386 16409 16411
+ 16111 1
+ 17 1559
= 16413 16414
spec 10136 353 10137
spec 16415 5110 16416
subst 16385 16390 16387 16412 16417
subst 16385 16387 16378 16388 16418
+ 16109 118
+ 16111 5163
= 16421 16413
refl 16420
law 16423
subst 16422 118 5110 15516 16424
+ 1 5163
= 16380 16426
refl 16379
law 16428
subst 16427 694 16109 16217 16429
subst 16382 16420 16383 16425 16430
subst 16382 16383 16378 16419 16431
subst 16381 16379 16378 16432 16429
+ 5136 13
+ 132 731
+ 16435 10187
= 16436 1
+ 1 16109
+ 117 16438
+ 5 16111
+ 132 16440
= 16441 1
+ 117 16109
+ 1 16443
+ 132 16111
+ 5 16445
= 16446 8
+ 132 25
= 16448 16020
spec 10635 5 10636
spec 16449 353 16450
refl 16444
law 16452
subst 16447 16443 16377 16451 16453
spec 5146 16109 10643
subst 16442 16444 16378 16454 16455
+ 353 13
+ 117 16457
+ 731 10187
+ 132 16459
= 16460 133
= 16459 1
+ 1 694
+ 5 10024
= 16464 8
refl 16463
law 16466
subst 16465 694 16109 16217 16467
spec 5101 5 16407
subst 16462 16463 16438 16468 16469
refl 16458
law 16471
subst 16461 16457 16438 16470 16472
+ 16435 1
+ 132 1559
= 16474 16475
+ 694 1
= 16477 10632
all 16478
spec 23 117 1696
spec 16479 353 16480
spec 16476 13 16481
subst 16437 16458 16439 16473 16482
subst 16437 16439 16378 16456 16483
+ 5136 8
+ 16435 18
= 16486 16474
refl 16485
law 16488
subst 16487 8 13 10435 16489
+ 1 18
= 16372 16491
refl 16369
law 16493
subst 16492 5073 5136 16398 16494
subst 16376 16485 16434 16490 16495
subst 16376 16434 16378 16484 16496
subst 16376 16378 16379 16433 16497
subst 16375 118 17 16100 16498
subst 16373 694 132 16090 16499
mp 16370 16371 16500
intro 16501
mp 16368 1696 16502
intro 16503
gen 16504
mp 121 1696 16505
intro 16506
dne 16507
mp 16363 1696 16508
intro 16509
gen 16510
mp 136 1696 16511
intro 16512
dne 16513
intro 16514
intro 16515
gen 16516
gen 16517
gen 16518
gen 16519
mp 150 16358 16520
intro 16521
= 5144 17
spec 2384 8 1696
+ 353 18
= 16525 1
= 16525 13
= 1 7626
subst 16528 5163 117 1696 7748
refl 117
law 16530
subst 11999 117 5163 16529 16531
+ 1 15438
+ 7626 5
= 1 16534
= 16534 1
+ 7932 5
= 16537 1
+ 5 9004
spec 32 132 10493
+ 17 694
= 16541 25
spec 5090 1 5091
refl 5145
law 16544
subst 16542 133 9004 16543 16545
+ 7932 1
+ 17 1413
= 16547 16548
spec 10136 132 10137
spec 16549 1 16550
subst 16538 5145 16539 16546 16551
subst 16538 16539 16533 16540 16552
= 16534 13
spec 5090 5 5091
refl 5164
law 16556
subst 16554 5163 15438 16555 16557
subst 16536 16042 16533 16553 16558
subst 16535 5164 16533 16559 16557
+ 132 13
+ 353 10187
= 16562 1
+ 5 7626
= 16564 8
refl 16426
law 16566
subst 16565 5163 15438 16555 16567
spec 5102 1 5103
spec 10634 5 16569
subst 16563 16426 16533 16568 16570
= 16525 1413
refl 5144
law 16573
subst 16572 8 13 10435 16574
subst 16526 16561 16533 16571 16575
subst 16526 16533 5164 16560 16576
subst 16527 5163 117 16532 16577
subst 16526 118 17 16100 16578
mp 16523 16524 16579
intro 16580
mp 2386 1696 16581
intro 16582
gen 16583
mp 121 1696 16584
intro 16585
dne 16586
mp 1398 1696 16587
intro 16588
gen 16589
mp 121 1696 16590
intro 16591
dne 16592
intro 16593
intro 16594
gen 16595
gen 16596
gen 16597
mp 131 16522 16598
intro 16599
= 12772 1
spec 111 0 1696
= 4836 1
subst 16603 5 1 1696 12776
mp 16601 16602 16604
intro 16605
intro 16606
gen 16607
gen 16608
mp 116 16600 16609
intro 16610
= 12797 198
spec 105 51 1696
= 1 6
subst 16614 198 461 12816 15835
subst 12801 461 198 16615 12799
mp 16612 16613 16616
intro 16617
gen 16618
mp 108 16611 16619
intro 16620
spec 100 1 1696
spec 3 1 1696
mp 3 16622 16623
intro 16624
gen 16625
mp 103 16621 16626
intro 16627
= 12802 1
spec 95 0 1696
mp 16629 16630 12806
intro 16631
gen 16632
mp 98 16628 16633
intro 16634
spec 90 51 1696
mp 53 16636 10290
intro 16637
gen 16638
mp 93 16635 16639
intro 16640
* 69 198
* 17 226
= 16642 16643
imp 84 16644
all 16645
* 59 0
* 1 0
* 5 16648
= 16647 16649
ind 84
* 69 0
= 16652 1
* 5 0
* 17 0
= 16655 70
= 1 16654
mul0 1
law 16658
refl 16648
law 16660
subst 16657 16648 0 16659 16661
refl 16654
law 16663
subst 16656 0 16648 16662 16664
= 1 16655
mul0 5
law 16667
subst 16666 16654 0 16668 16664
subst 14304 16654 16649 16665 16669
mul0 59
law 16671
subst 16653 0 16649 16670 16672
mp 16650 16651 16673
* 572 6
= 16675 1
+ 82 69
* 572 5
+ 16678 572
= 16679 1
+ 83 69
+ 13464 572
= 16682 1
+ 59 5
* 17 16684
+ 69 17
* 117 16686
= 16687 394
= 1 15412
mulS 5 1
law 16690
refl 226
law 16692
subst 16689 226 16684 16691 16693
refl 16685
law 16695
subst 16688 16684 226 16694 16696
= 1 16687
+ 69 1
* 117 16699
+ 13464 394
= 16700 16701
spec 11050 59 11051
spec 16702 5 16703
subst 16698 16685 16681 16704 16696
subst 16683 16685 16643 16697 16705
= 16679 12555
refl 16677
law 16708
subst 16707 82 83 1696 16709
subst 16680 16681 16643 16706 16710
mulS 69 1
law 16712
subst 16676 16677 16643 16711 16713
intro 16714
gen 16715
mp 16646 16674 16716
gen 16717
gen 16718
mp 87 16641 16719
intro 16720
+ 117 17
* 16722 5
= 16723 1
* 1 18
* 5 16722
= 16726 1
+ 1447 64
+ 4176 3256
= 16729 1
+ 70 64
+ 153 3256
+ 153 1
= 16732 16733
spec 66 1 1696
spec 65 5 16735
refl 16731
law 16737
subst 16734 64 59 16736 16738
= 16729 15492
spec 65 17 16735
refl 16728
law 16742
subst 16740 1447 70 16741 16743
subst 16730 16731 77 16739 16744
* 5 118
+ 4176 59
= 16746 16747
spec 73 17 10282
spec 16748 5 16749
subst 16727 16728 77 16745 16750
* 16722 1
* 1 16722
= 16752 16753
spec 66 18 1696
spec 16754 1 16755
subst 16724 16725 77 16751 16756
gen 16757
gen 16758
gen 16759
mp 81 16721 16760
intro 16761
* 17 15617
+ 69 225
= 16763 16764
imp 72 16765
all 16766
* 5 12802
+ 59 16654
= 16768 16769
ind 72
* 17 12772
= 16772 1
= 69 1
+ 59 0
+ 69 0
= 16776 16699
refl 16775
law 16778
subst 16777 0 16654 16669 16779
= 1 16776
add0 59
law 16782
subst 16781 16775 59 16783 16779
subst 16774 16775 16769 16780 16784
= 16772 70
refl 16768
law 16787
subst 16786 12802 1 12806 16788
subst 16773 59 16769 16785 16789
mp 16770 16771 16790
* 117 15632
= 16792 1
* 17 9
* 117 15630
= 16795 1
+ 68 17
* 117 18
+ 16798 117
= 16799 1
+ 71 17
+ 572 153
+ 16802 117
= 16803 1
+ 70 17
+ 69 16805
+ 153 117
+ 572 16807
+ 572 1
= 16808 16809
mulS 17 1
law 16811
subst 15333 225 16805 16812 15335
refl 16806
law 16814
subst 16810 16805 225 16813 16815
+ 16802 1
+ 572 16733
= 16817 16818
+ 4153 5
+ 16820 1
+ 4153 8
= 16821 16822
all 16823
spec 23 69 1696
spec 16824 70 16825
spec 16819 17 16826
subst 16804 16806 16764 16816 16827
= 16799 5110
refl 16797
law 16830
subst 16829 68 71 1696 16831
subst 16800 16801 16764 16828 16832
mulS 17 8
law 16834
subst 16796 16797 16764 16833 16835
= 16792 394
refl 16763
law 16838
subst 16837 15617 9 15635 16839
subst 16793 16794 16764 16836 16840
intro 16841
gen 16842
mp 16767 16791 16843
gen 16844
gen 16845
mp 75 16762 16846
intro 16847
= 226 14330
imp 65 16849
all 16850
= 16648 48
ind 65
= 16654 1
* 0 5
= 1 16855
spec 49 1 1696
refl 48
law 16858
subst 16856 48 0 16857 16859
subst 16854 0 48 16860 16659
mp 16852 16853 16861
= 15412 1
= 16686 1
+ 64 5
* 6 17
= 1 16866
spec 62 1 1696
spec 61 5 16868
refl 14330
law 16870
subst 16867 14330 16865 16869 16871
= 16686 42
refl 16684
law 16874
subst 16873 59 64 1696 16875
subst 16864 16865 14330 16872 16876
subst 16863 16684 14330 16877 16691
intro 16878
gen 16879
mp 16851 16862 16880
gen 16881
mp 67 16848 16882
intro 16883
* 6 198
+ 226 198
= 16885 16886
imp 61 16887
all 16888
+ 16648 0
= 14453 16890
ind 61
= 14457 1
+ 16654 0
= 1 16894
add0 16648
law 16896
refl 16890
law 16898
subst 16895 16890 16648 16897 16899
subst 14304 16648 16890 16900 16662
subst 16893 0 16890 16901 14461
mp 16891 16892 16902
* 173 6
= 16904 1
+ 13025 173
= 16906 1
+ 60 6
+ 69 5
+ 16909 173
= 16910 1
+ 60 5
s 16912
+ 16909 17
s 16914
= 16915 1
+ 16684 1
s 16917
+ 16686 5
s 16919
= 16920 1
+ 16684 198
+ 16686 6
= 16923 15860
refl 16922
law 16925
subst 16924 16684 226 16694 16926
= 1 16923
addS 16684 1
law 16929
subst 16928 16922 16918 16930 16926
subst 16921 16922 16886 16927 16931
= 16915 198
+ 16909 1
+ 16699 5
= 16934 16935
+ 664 1
+ 16809 5
= 16937 16938
all 16939
spec 29 59 1696
spec 16940 1 16941
spec 16936 5 16942
refl 16913
law 16944
subst 16933 16912 16917 16943 16945
subst 16916 16918 16886 16932 16946
addS 60 5
law 16948
subst 16911 16913 16886 16947 16949
= 16906 15864
subst 16951 58 60 1696 14581
subst 16907 16908 16886 16950 16952
mulS 6 1
law 16954
subst 16905 14579 16886 16953 16955
intro 16956
gen 16957
mp 16889 16903 16958
gen 16959
mp 63 16884 16960
intro 16961
* 51 198
= 16963 198
imp 56 16964
all 16965
* 51 0
= 16967 0
ind 56
mul0 51
law 16970
mp 16968 16969 16971
* 51 6
= 16973 1
+ 55 51
+ 292 51
= 16976 1
+ 55 0
s 16978
+ 292 0
s 16980
= 16981 1
s 55
= 293 198
refl 16983
law 16985
subst 16984 55 1 1696 16986
= 16981 198
add0 55
law 16989
refl 16979
law 16991
subst 16988 16978 55 16990 16992
subst 16982 16983 198 16987 16993
addS 55 0
law 16995
subst 16977 16979 198 16994 16996
mulS 51 1
law 16998
subst 16974 16975 198 16997 16999
intro 17000
gen 17001
mp 16966 16972 17002
mp 57 16962 17003
intro 17004
= 10229 1
+ 16648 1
+ 16654 5
= 17008 1
= 17008 13
refl 17007
law 17011
subst 17010 16648 0 16659 17012
subst 17009 2 1 16623 17013
mulS 1 0
law 17015
subst 17006 17007 1 17014 17016
gen 17017
mp 54 17005 17018
intro 17019
* 0 198
= 17021 0
imp 49 17022
all 17023
* 0 0
= 17025 0
ind 49
mul0 0
law 17028
mp 17026 17027 17029
* 0 6
= 17031 1
+ 48 0
+ 16855 0
= 17034 1
add0 48
law 17036
subst 17035 48 0 1696 17037
mulS 0 1
law 17039
subst 17032 17033 0 17038 17040
intro 17041
gen 17042
mp 17024 17030 17043
mp 50 17020 17044
intro 17045
= 118 25
imp 17047 5649
= 133 8
imp 17049 2047
all 17050
spec 40 17 1696
spec 17051 5 17052
spec 17048 1 17053
= 140 1
= 15917 1
spec 14 5 12798
subst 17056 13 8 17057 1696
subst 17055 42 8 17058 15953
mp 36 17054 17059
intro 17060
gen 17061
gen 17062
gen 17063
mp 47 17046 17064
intro 17065
+ 17 198
= 17067 15617
imp 17068 37
imp 38 17069
all 17070
= 12772 12802
imp 17072 109
ind 38
subst 16603 12802 1 12806 1696
subst 5494 12772 1 17075 15876
intro 17076
mp 17073 17074 17077
= 15912 9
inj 25 8
law 17080
+ 117 6
= 17082 1
subst 17083 15617 9 15635 1696
= 1 17082
addS 17 1
law 17086
refl 17067
law 17088
subst 17085 17067 15912 17087 17089
subst 15915 17067 9 17084 17090
mp 17079 17081 17091
mp 36 1696 17092
intro 17093
intro 17094
gen 17095
mp 17071 17078 17096
gen 17097
gen 17098
mp 41 17066 17099
intro 17100
+ 117 18
= 17102 1
+ 16722 5
= 17104 1
+ 10187 1
+ 17 117
+ 17107 1
= 17108 10901
spec 10136 17 10137
spec 17109 1 17110
= 17104 13
spec 5111 5 5112
refl 19
law 17114
subst 17112 18 10187 17113 17115
subst 17105 17106 31 17111 17116
= 1 17104
+ 16722 1
= 17119 10900
spec 5166 5 5167
spec 17120 1 17121
subst 17118 19 20 17122 17115
subst 17103 19 31 17117 17123
gen 17124
gen 17125
gen 17126
mp 35 17101 17127
intro 17128
+ 17 13
+ 140 17
= 1 17131
spec 5166 1 5167
spec 10135 5 17133
refl 26
law 17135
subst 17132 26 17130 17134 17136
= 17102 118
refl 20
law 17139
subst 17138 8 13 10435 17140
subst 17103 17130 26 17137 17141
subst 17105 20 26 17142 17122
gen 17143
gen 17144
gen 17145
mp 30 17129 17146
intro 17147
+ 18 198
+ 17 15617
= 17149 17150
imp 21 17151
all 17152
+ 8 0
+ 5 12802
= 17154 17155
ind 21
+ 18 0
= 17158 1
= 18 25
= 1 12772
refl 12802
law 17162
subst 17161 12802 1 12806 17163
refl 8
law 17165
subst 17160 1 12802 17164 17166
add0 8
law 17168
subst 17159 8 17155 17167 17169
mp 17156 17157 17170
+ 16722 6
= 17172 1
s 19
s 17104
= 17175 1
s 20
s 17102
= 17178 1
+ 17 9
+ 117 15630
= 17181 118
refl 17180
law 17183
subst 17182 9 15617 15638 17184
= 1 17181
addS 17 8
law 17187
subst 17186 17180 17177 17188 17184
subst 17179 17180 17150 17185 17189
= 17175 198
refl 17174
law 17192
subst 17191 19 20 1696 17193
subst 17176 17177 17150 17190 17194
addS 18 1
law 17196
subst 17173 17174 17150 17195 17197
intro 17198
gen 17199
mp 17153 17171 17200
gen 17201
gen 17202
mp 24 17148 17203
intro 17204
= 15617 12744
imp 14 17206
all 17207
= 12802 2
ind 14
+ 0 5
= 1 17211
refl 2
law 17213
subst 17212 2 1 16623 17214
subst 16601 1 2 17215 12806
mp 17209 17210 17216
s 13
= 1 12747
spec 11 1 1696
spec 10 5 17220
subst 17219 12744 17218 17221 12818
= 15630 198
refl 9
law 17224
subst 17223 8 13 1696 17225
subst 15631 17218 12744 17222 17226
subst 15872 9 12744 17227 15635
intro 17228
gen 17229
mp 17208 17217 17230
gen 17231
mp 16 17205 17232
intro 17233
+ 6 198
s 15617
= 17235 17236
imp 10 17237
all 17238
+ 198 0
= 17240 12803
ind 10
+ 6 0
= 17243 1
subst 15816 1 12802 17164 15835
add0 198
law 17246
subst 17244 198 12803 17245 17247
mp 17241 17242 17248
+ 173 6
= 17250 1
s 7
s 12750
= 17253 1
s 9
s 15630
= 17256 198
refl 17255
law 17258
subst 17257 9 15617 15638 17259
= 17253 198
refl 17252
law 17262
subst 17261 7 9 1696 17263
subst 17254 17255 17236 17260 17264
addS 6 1
law 17266
subst 17251 17252 17236 17265 17267
intro 17268
gen 17269
mp 17239 17249 17270
gen 17271
mp 12 17234 17272
intro 17273
+ 0 198
= 17275 198
imp 3 17276
all 17277
+ 0 0
= 17279 0
ind 3
add0 0
law 17282
mp 17280 17281 17283
+ 0 6
= 17285 1
s 2
s 17211
= 17288 198
refl 17287
law 17290
subst 17289 2 1 1696 17291
addS 0 1
law 17293
subst 17286 17287 198 17292 17294
intro 17295
gen 17296
mp 17278 17284 17297
mp 4 17274 17298"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 7
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 9
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 4
theorem result10 : part10.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part10.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 9 result9
    (link Peanis.Theory.pa target part9.rest 4 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0)))) → False)) → False) → (((∀ n2 : Nat, ((((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1)))) → False)) → False) → ((∀ n3 : Nat, ((((((∀ n4 : Nat, (((n1 + n4) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n0 = 0) → (n2 = 0)) → (((((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n4 * n3) = n0) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → (((n0 = 0) → False) → (((∀ n4 : Nat, (((n1 * n4) = n3) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1)))) → False)) → False) → False) → (n2 = 0)) → False)) → False) → (n2 = 0))) → False) → (n0 = n1))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0))))) → (((∀ n2 : Nat, (((((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1))))) → (∃ n3 : Nat, (((∃ n4 : Nat, ((n1 + n4) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n0 = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) ∧ ((n4 * n3) = n0))) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) → (((n0 = 0) → False) → ((∃ n4 : Nat, ((n1 * n4) = n3)) → False)))))))) ∧ ((((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1))))) → False) → (n2 = 0))) → (n2 = 0))) → False) → (n0 = n1))))) :=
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
