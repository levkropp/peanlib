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
v n0
* 0 1
v n3
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n2
= 2 9
imp 10 5
all 11
imp 12 5
z
s 14
= 1 15
imp 13 16
imp 8 17
all 18
s 15
+ 20 1
v n6
= 21 22
imp 23 5
all 24
imp 25 5
v n7
= 2 27
imp 28 5
all 29
imp 30 5
imp 16 5
= 1 22
imp 32 33
imp 31 34
all 35
imp 36 5
imp 26 37
imp 38 5
+ 27 1
= 40 15
imp 41 5
all 42
imp 43 5
= 3 14
imp 44 45
v n5
v n4
* 47 48
= 49 14
imp 50 45
* 15 0
s 52
= 21 53
imp 54 5
all 55
imp 56 5
* 1 53
+ 58 15
= 9 59
imp 60 5
all 61
imp 62 5
imp 63 5
imp 57 64
imp 65 5
s 9
+ 67 1
v n9
= 68 69
imp 70 5
all 71
imp 72 5
s 0
+ 74 1
* 67 3
s 76
= 75 77
imp 78 5
all 79
imp 80 5
* 1 77
+ 82 0
= 48 83
imp 84 5
all 85
imp 86 5
imp 87 5
imp 81 88
imp 89 5
v n12
* 0 91
s 92
+ 93 1
s 67
* 95 3
s 96
= 94 97
imp 98 5
all 99
imp 100 5
* 1 97
+ 102 92
= 48 103
imp 104 5
all 105
imp 106 5
imp 107 5
imp 101 108
imp 109 5
imp 90 110
imp 73 111
all 112
all 113
s 3
+ 115 1
s 27
* 117 0
s 118
= 116 119
imp 120 5
all 121
imp 122 5
* 1 119
+ 124 3
= 9 125
imp 126 5
all 127
imp 128 5
imp 129 5
imp 123 130
imp 131 5
imp 132 5
imp 114 133
imp 134 5
imp 135 5
imp 66 136
imp 137 5
imp 138 5
all 139
imp 140 5
imp 141 5
all 142
imp 143 5
* 1 0
* 22 47
= 145 146
imp 147 5
imp 144 148
imp 149 5
imp 150 5
all 151
imp 152 5
= 21 27
imp 154 5
all 155
imp 156 5
imp 50 5
* 27 1
= 159 0
imp 160 5
all 161
imp 162 5
imp 163 5
imp 158 164
imp 157 165
imp 166 5
imp 153 167
imp 168 5
imp 169 5
imp 51 170
imp 171 5
imp 172 5
imp 46 173
imp 174 5
imp 175 5
all 176
imp 177 5
imp 39 178
imp 39 5
= 9 14
imp 180 181
imp 182 5
imp 179 183
imp 184 5
imp 44 181
= 47 14
imp 187 181
v n8
= 68 189
imp 190 5
all 191
imp 192 5
imp 193 111
all 194
all 195
s 22
* 197 0
s 198
= 116 199
imp 200 5
all 201
imp 202 5
* 1 199
+ 204 3
= 9 205
imp 206 5
all 207
imp 208 5
imp 209 5
imp 203 210
imp 211 5
imp 212 5
imp 196 213
imp 214 5
imp 215 5
imp 66 216
imp 217 5
imp 218 5
all 219
imp 220 5
imp 221 5
all 222
imp 223 5
= 145 22
imp 225 5
imp 224 226
imp 227 5
imp 228 5
all 229
imp 230 5
imp 187 5
imp 232 164
imp 157 233
imp 234 5
imp 231 235
imp 236 5
imp 237 5
imp 188 238
imp 239 5
imp 240 5
imp 186 241
imp 242 5
imp 243 5
all 244
imp 245 5
imp 39 246
= 0 14
imp 180 248
imp 249 5
imp 247 250
imp 251 5
imp 44 248
= 48 14
imp 254 248
= 68 27
imp 256 5
all 257
imp 258 5
imp 259 111
all 260
all 261
s 47
* 263 0
s 264
= 116 265
imp 266 5
all 267
imp 268 5
* 1 265
+ 270 3
= 9 271
imp 272 5
all 273
imp 274 5
imp 275 5
imp 269 276
imp 277 5
imp 278 5
imp 262 279
imp 280 5
imp 281 5
imp 66 282
imp 283 5
imp 284 5
all 285
imp 286 5
imp 287 5
all 288
imp 289 5
= 145 47
imp 291 5
imp 290 292
imp 293 5
imp 294 5
all 295
imp 296 5
imp 254 5
imp 298 164
imp 157 299
imp 300 5
imp 297 301
imp 302 5
imp 303 5
imp 255 304
imp 305 5
imp 306 5
imp 253 307
imp 308 5
imp 309 5
all 310
imp 311 5
imp 39 312
= 1 14
imp 180 314
imp 315 5
imp 313 316
imp 317 5
+ 0 1
= 9 319
imp 318 320
imp 252 321
imp 185 322
all 323
all 324
all 325
imp 19 326
all 327
all 328
all 329"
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
imp 1609 89
all 1619
imp 1620 89
= 1 17
imp 1621 1622
all 1623
imp 1444 1624
all 1625
all 1626
all 1627
all 1628
imp 231 89
all 1630
imp 1631 89
imp 1632 206
all 1633
imp 371 371
imp 102 1635
all 1636
imp 1637 89
imp 92 1638
imp 1639 89
imp 1640 89
imp 102 1641
imp 1642 89
all 1643
+ 69 1
= 1645 127
imp 1646 89
imp 510 1647
imp 1648 89
imp 1649 89
all 1650
imp 1651 89
imp 1652 89
all 1653
imp 1654 89
imp 332 1655
all 1656
all 1657
= 1 127
imp 1233 1659
+ 341 5
= 1661 142
imp 1662 89
all 1663
imp 1664 89
imp 1665 89
imp 510 1666
imp 1667 89
imp 580 1668
imp 1669 89
imp 1660 1670
imp 1671 89
imp 1649 1672
all 1673
all 1674
all 1675
all 1676
imp 1415 1622
+ 70 5
= 1679 127
imp 1680 89
all 1681
imp 1682 89
imp 1683 89
imp 466 1684
imp 1685 89
imp 328 1686
imp 1687 89
imp 1678 1688
imp 1689 89
imp 1690 89
all 1691
imp 1692 89
all 1693
all 1694
imp 503 371
imp 584 1696
all 1697
imp 1698 89
imp 371 1699
imp 1700 89
imp 1701 89
imp 503 1702
imp 1703 89
imp 584 371
imp 503 1705
all 1706
imp 1707 89
imp 503 1708
imp 1709 89
imp 1710 89
imp 371 1711
imp 1712 89
imp 1704 1713
all 1714
all 1715
all 1716
= 341 18
imp 1718 89
all 1719
imp 1720 89
imp 1721 931
imp 345 1722
all 1723
all 1724
all 1725
imp 1721 345
imp 931 1727
all 1728
all 1729
all 1730
+ 17 163
+ 0 341
= 1732 1733
imp 1734 89
all 1735
imp 1736 89
imp 1737 89
all 1738
imp 1739 89
imp 1740 927
all 1741
all 1742
* 282 5
+ 142 1744
+ 127 1283
= 1745 1746
imp 1747 89
all 1748
imp 1749 89
imp 1750 89
all 1751
imp 1752 89
+ 127 1744
+ 17 1283
= 1754 1755
imp 1756 89
all 1757
imp 1758 89
imp 1759 89
all 1760
imp 1761 89
= 1745 1755
imp 1763 89
all 1764
imp 1765 89
imp 1766 89
all 1767
imp 1768 89
imp 1762 1769
imp 1753 1770
all 1771
all 1772
all 1773
all 1774
* 142 5
+ 127 1776
+ 17 1428
= 1777 1778
imp 1779 89
all 1780
imp 1781 89
imp 1782 89
all 1783
imp 1784 89
+ 17 1776
+ 127 1428
= 1786 1787
imp 1788 89
all 1789
imp 1790 89
imp 1791 89
all 1792
imp 1793 89
imp 1785 1794
all 1795
all 1796
all 1797
= 1428 127
imp 1799 89
all 1800
imp 1801 89
imp 1785 1762
imp 1802 1803
all 1804
all 1805
all 1806
all 1807
imp 927 1740
all 1809
all 1810
imp 455 371
imp 584 1812
all 1813
imp 1814 89
imp 584 1815
imp 1816 89
imp 1817 89
imp 503 1818
imp 1819 89
imp 503 1812
all 1821
imp 1822 89
imp 584 1823
imp 1824 89
imp 1825 89
imp 371 1826
imp 1827 89
imp 1820 1828
imp 1753 1829
all 1830
all 1831
all 1832
all 1833
= 7 142
imp 1835 89
all 1836
imp 1837 89
+ 436 1
= 1839 142
imp 1840 89
imp 1838 1841
imp 1842 89
imp 1843 89
all 1844
imp 1845 89
imp 580 1846
imp 1847 89
imp 1417 1848
imp 1849 89
imp 1649 1850
all 1851
all 1852
all 1853
all 1854
imp 1415 206
imp 328 1652
imp 1857 89
imp 1856 1858
imp 1859 89
imp 1860 89
all 1861
imp 1862 89
all 1863
all 1864
= 752 282
imp 1866 89
all 1867
imp 1868 89
* 142 127
+ 1870 17
= 1871 282
imp 1872 89
imp 1869 1873
imp 1874 89
= 7 282
imp 1876 89
all 1877
imp 1878 89
+ 1776 1
= 1880 282
imp 1881 89
imp 1879 1882
imp 1883 89
= 17 1
imp 1885 89
imp 1610 1886
imp 1887 89
imp 1884 1888
imp 1875 1889
all 1890
all 1891
all 1892
all 1893
all 1894
all 1895
imp 1672 1649
imp 1850 1897
imp 580 1898
all 1899
all 1900
all 1901
all 1902
imp 1672 1646
imp 1850 1904
all 1905
all 1906
all 1907
all 1908
+ 142 341
= 1732 1910
imp 1911 89
all 1912
imp 1913 89
imp 1914 89
all 1915
imp 1916 89
imp 1690 1917
all 1918
all 1919
all 1920
= 5 17
imp 1350 1922
= 184 142
imp 1924 89
all 1925
imp 1926 89
+ 1428 17
= 1928 127
imp 1929 89
all 1930
imp 1931 89
imp 1932 89
imp 1927 1933
imp 1934 89
imp 447 1935
imp 1936 89
imp 1923 1937
imp 1938 89
imp 455 1705
all 1940
imp 1941 89
imp 503 1942
imp 1943 89
imp 1944 89
imp 584 1945
imp 1946 89
imp 1828 1947
imp 1939 1948
all 1949
all 1950
all 1951
all 1952
imp 1704 89
all 1954
imp 1955 89
imp 462 1956
all 1957
all 1958
all 1959
all 1956
all 1961
imp 927 1239
all 1963
all 1964
all 1965
= 341 282
imp 1967 89
all 1968
imp 1969 89
= 341 142
imp 1971 89
all 1972
imp 1973 89
= 59 599
imp 1975 89
all 1976
imp 1977 89
imp 455 584
imp 1978 1979
all 1980
imp 1981 89
imp 1974 1982
imp 1983 89
imp 1984 89
imp 1970 1985
imp 1986 89
* 17 282
= 59 1988
imp 1989 89
all 1990
imp 1991 89
* 17 142
= 59 1993
imp 1994 89
all 1995
imp 1996 89
* 17 127
= 59 1998
imp 1999 89
all 2000
imp 2001 89
imp 1997 2002
imp 1992 2003
imp 1987 2004
all 2005
all 2006
all 2007
all 2008
all 2009
imp 119 927
all 2011
all 2012
imp 371 980
imp 503 2014
all 2015
= 55 17
imp 2017 89
all 2018
imp 2019 89
= 59 51
imp 2021 89
all 2022
imp 2023 89
imp 371 2024
imp 503 2025
all 2026
imp 2027 89
imp 97 2028
imp 2029 89
imp 2030 89
imp 2020 2031
imp 2032 89
imp 2016 2033
all 2034
all 2035
imp 503 980
imp 371 2037
all 2038
= 59 436
imp 2040 89
all 2041
imp 2042 89
imp 2043 503
imp 503 2043
imp 2045 89
imp 2044 2046
imp 2047 89
imp 2039 2048
all 2049
all 2050
all 2051
imp 584 980
imp 371 2053
all 2054
imp 2043 371
imp 371 2043
imp 2057 89
imp 2056 2058
imp 2059 89
imp 2055 2060
all 2061
all 2062
all 2063
imp 980 89
imp 2065 1659
imp 584 2066
all 2067
imp 2068 89
imp 1480 2069
imp 2070 89
imp 345 89
imp 349 89
imp 1482 2073
imp 2072 2074
imp 2071 2075
all 2076
all 2077
all 2078
= 247 606
imp 2080 89
all 2081
imp 2082 89
= 59 777
imp 2084 89
all 2085
imp 2086 89
= 1 606
imp 2065 2088
imp 2087 2089
all 2090
imp 2091 89
imp 2083 2092
imp 2093 89
= 282 0
imp 2095 89
+ 606 1
= 2097 51
imp 2098 89
all 2099
imp 2100 89
imp 2101 1350
imp 2095 1350
v n12
* 5 2104
s 2105
+ 2106 1
= 2107 288
imp 2108 89
all 2109
imp 2110 89
+ 293 2105
= 142 2112
imp 2113 89
all 2114
imp 2115 89
imp 2116 89
imp 2111 2117
imp 2118 89
imp 281 2119
imp 1292 2120
all 2121
all 2122
imp 2123 1312
imp 2124 89
imp 2125 89
imp 262 2126
imp 2127 89
imp 2128 89
all 2129
imp 2130 89
imp 2131 89
all 2132
imp 2133 89
= 1379 599
imp 2135 89
imp 2134 2136
imp 2137 89
imp 2138 89
all 2139
imp 2140 89
* 606 1
= 2142 17
imp 2143 89
all 2144
imp 2145 89
imp 2146 89
imp 2096 2147
imp 2083 2148
imp 2149 89
imp 2141 2150
imp 2151 89
imp 2152 89
imp 2103 2153
imp 2154 89
imp 2155 89
imp 2102 2156
imp 2157 89
imp 2101 1233
imp 1509 1233
imp 1180 2120
all 2161
all 2162
imp 2163 1367
imp 2164 89
imp 2165 89
imp 262 2166
imp 2167 89
imp 2168 89
all 2169
imp 2170 89
imp 2171 89
all 2172
imp 2173 89
imp 2174 1588
imp 2175 89
imp 2176 89
all 2177
imp 2178 89
= 2142 5
imp 2180 89
all 2181
imp 2182 89
imp 2183 89
imp 1553 2184
imp 2083 2185
imp 2186 89
imp 2179 2187
imp 2188 89
imp 2189 89
imp 2160 2190
imp 2191 89
imp 2192 89
imp 2159 2193
imp 2194 89
+ 127 17
= 2196 0
imp 2101 2197
* 282 142
= 2199 0
imp 2200 2197
+ 810 777
= 184 2202
imp 2203 89
all 2204
imp 2205 89
imp 2206 2120
all 2207
all 2208
+ 606 599
s 2210
* 2211 5
s 2212
= 752 2213
imp 2214 89
all 2215
imp 2216 89
* 1 2213
+ 2218 127
= 17 2219
imp 2220 89
all 2221
imp 2222 89
imp 2223 89
imp 2217 2224
imp 2225 89
imp 2226 89
imp 2209 2227
imp 2228 89
imp 2229 89
imp 262 2230
imp 2231 89
imp 2232 89
all 2233
imp 2234 89
imp 2235 89
all 2236
imp 2237 89
* 1 69
* 599 282
= 2239 2240
imp 2241 89
imp 2238 2242
imp 2243 89
imp 2244 89
all 2245
imp 2246 89
imp 2200 89
= 2142 69
imp 2249 89
all 2250
imp 2251 89
imp 2252 89
imp 2248 2253
imp 2083 2254
imp 2255 89
imp 2247 2256
imp 2257 89
imp 2258 89
imp 2201 2259
imp 2260 89
imp 2261 89
imp 2198 2262
imp 2263 89
imp 2195 2264
imp 2158 2265
imp 1553 2266
imp 2096 2267
imp 2094 2268
all 2269
all 2270
all 2271
all 2272
all 2273
all 2274
all 2275
imp 1415 89
imp 2200 1350
= 64 2240
imp 2279 89
imp 2134 2280
imp 2281 89
imp 2282 89
all 2283
imp 2284 89
imp 2248 2184
imp 2083 2286
imp 2287 89
imp 2285 2288
imp 2289 89
imp 2290 89
imp 2278 2291
imp 2292 89
imp 2293 89
imp 2102 2294
imp 2295 89
imp 2296 89
all 2297
imp 2298 89
imp 2095 1233
= 64 599
imp 2301 89
imp 2174 2302
imp 2303 89
imp 2304 89
all 2305
imp 2306 89
imp 2096 2184
imp 2083 2308
imp 2309 89
imp 2307 2310
imp 2311 89
imp 2312 89
imp 2300 2313
imp 2314 89
imp 2315 89
imp 2159 2316
imp 2317 89
imp 2318 89
all 2319
imp 2320 89
imp 2101 1415
imp 1011 2120
all 2323
all 2324
imp 2325 1046
imp 2326 89
imp 2327 89
imp 262 2328
imp 2329 89
imp 2330 89
all 2331
imp 2332 89
imp 2333 89
all 2334
imp 2335 89
imp 2336 1588
imp 2337 89
imp 2338 89
all 2339
imp 2340 89
imp 2341 2187
imp 2342 89
imp 2343 89
imp 1572 2344
imp 2345 89
imp 2346 89
imp 2322 2347
imp 2348 89
imp 2349 89
all 2350
imp 2351 89
= 17 8
imp 2352 2353
imp 2321 2354
imp 2299 2355
all 2356
all 2357
all 2358
imp 207 2359
imp 2277 2360
imp 2071 2361
all 2362
all 2363
all 2364
= 59 606
imp 2366 89
all 2367
imp 2368 89
= 1 599
imp 2065 2370
imp 2369 2371
all 2372
imp 2373 89
imp 1552 2374
imp 2375 89
imp 2376 2299
imp 2376 89
imp 2378 1233
imp 2379 89
imp 2377 2380
imp 2381 89
imp 2376 2321
imp 2378 1415
imp 2384 89
imp 2383 2385
imp 2386 89
imp 2376 2352
imp 2378 206
imp 2389 89
imp 2388 2390
imp 2391 89
imp 2392 2353
imp 2387 2393
imp 2382 2394
all 2395
all 2396
all 2397
imp 207 2398
imp 2277 2399
all 2400
all 2401
all 2402
imp 1493 89
all 2404
imp 2405 89
imp 2406 206
all 2407
all 2408
= 247 17
imp 2410 89
all 2411
imp 2412 89
imp 2065 1622
imp 503 2414
all 2415
imp 2416 89
imp 2413 2417
imp 2418 89
imp 2419 2406
imp 2419 89
imp 2421 206
imp 2422 89
imp 2420 2423
imp 2424 89
imp 2425 206
all 2426
all 2427
imp 927 89
imp 1444 89
all 2430
imp 2431 89
imp 2432 206
all 2433
imp 2429 2434
all 2435
all 2436
imp 207 123
imp 927 2438
all 2439
all 2440
= 48 5
imp 2442 89
all 2443
imp 2444 89
imp 2445 206
all 2446
imp 371 119
imp 927 2448
all 2449
all 2450
imp 2024 980
all 2452
= 25 51
imp 2454 89
all 2455
imp 2456 89
imp 2457 2434
all 2458
all 2459
= 51 0
imp 2461 1415
= 64 51
imp 2463 89
imp 1057 2464
imp 2465 89
imp 2466 89
all 2467
imp 2468 89
imp 2461 89
imp 2470 1482
imp 1480 2471
imp 2472 89
imp 2469 2473
imp 2474 89
imp 2475 89
imp 2462 2476
imp 2477 89
imp 2478 89
imp 1467 2479
imp 2480 89
imp 2481 89
all 2482
imp 2483 89
imp 2484 206
all 2485
all 2486
imp 2419 2484
imp 2488 2423
imp 2489 89
imp 2490 206
all 2491
all 2492
hyp
+ 777 1
= 2495 51
imp 2496 89
all 2497
imp 2498 89
imp 2499 1509
= 2240 0
imp 2501 1509
= 184 1249
imp 2503 89
all 2504
imp 2505 89
v n13
* 5 2507
s 2508
+ 2509 1
= 2510 288
imp 2511 89
all 2512
imp 2513 89
+ 293 2508
= 142 2515
imp 2516 89
all 2517
imp 2518 89
imp 2519 89
imp 2514 2520
imp 2521 89
imp 281 2522
imp 2506 2523
all 2524
all 2525
s 777
* 2527 5
s 2528
= 752 2529
imp 2530 89
all 2531
imp 2532 89
* 1 2529
+ 2534 127
= 17 2535
imp 2536 89
all 2537
imp 2538 89
imp 2539 89
imp 2533 2540
imp 2541 89
imp 2542 89
imp 2526 2543
imp 2544 89
imp 2545 89
imp 262 2546
imp 2547 89
imp 2548 89
all 2549
imp 2550 89
imp 2551 89
all 2552
imp 2553 89
* 606 599
= 64 2555
imp 2556 89
imp 2554 2557
imp 2558 89
imp 2559 89
all 2560
imp 2561 89
= 247 777
imp 2563 89
all 2564
imp 2565 89
imp 2501 89
* 777 1
= 2568 5
imp 2569 89
all 2570
imp 2571 89
imp 2572 89
imp 2567 2573
imp 2566 2574
imp 2575 89
imp 2562 2576
imp 2577 89
imp 2578 89
imp 2502 2579
imp 2580 89
imp 2581 89
imp 2500 2582
imp 2583 89
imp 2584 89
all 2585
imp 2586 89
imp 2094 2587
imp 2094 89
imp 2589 1350
imp 2590 89
imp 2588 2591
imp 2592 89
imp 2499 1350
= 599 0
imp 2595 1350
imp 1292 2523
all 2597
all 2598
imp 2599 1312
imp 2600 89
imp 2601 89
imp 262 2602
imp 2603 89
imp 2604 89
all 2605
imp 2606 89
imp 2607 89
all 2608
imp 2609 89
= 64 606
imp 2611 89
imp 2610 2612
imp 2613 89
imp 2614 89
all 2615
imp 2616 89
imp 2595 89
imp 2618 2573
imp 2566 2619
imp 2620 89
imp 2617 2621
imp 2622 89
imp 2623 89
imp 2596 2624
imp 2625 89
imp 2626 89
imp 2594 2627
imp 2628 89
imp 2629 89
all 2630
imp 2631 89
imp 2094 2632
imp 2589 1233
imp 2634 89
imp 2633 2635
imp 2636 89
imp 2499 1415
imp 2095 1415
imp 1011 2523
all 2640
all 2641
imp 2642 1046
imp 2643 89
imp 2644 89
imp 262 2645
imp 2646 89
imp 2647 89
all 2648
imp 2649 89
imp 2650 89
all 2651
imp 2652 89
imp 2653 2302
imp 2654 89
imp 2655 89
all 2656
imp 2657 89
imp 2096 2573
imp 2566 2659
imp 2660 89
imp 2658 2661
imp 2662 89
imp 2663 89
imp 2639 2664
imp 2665 89
imp 2666 89
imp 2638 2667
imp 2668 89
imp 2669 89
all 2670
imp 2671 89
imp 2094 2672
imp 2589 206
imp 2674 89
imp 2673 2675
imp 2676 89
= 127 25
imp 2677 2678
imp 2637 2679
imp 2593 2680
= 59 810
imp 2682 89
all 2683
imp 2684 89
= 1 777
imp 2065 2686
imp 2685 2687
all 2688
imp 2689 89
imp 2566 2690
imp 2691 89
+ 810 1
= 2693 51
imp 2694 89
all 2695
imp 2696 89
imp 2697 2095
= 2555 0
imp 2699 2095
= 184 1511
imp 2701 89
all 2702
imp 2703 89
v n14
* 5 2705
s 2706
+ 2707 1
= 2708 288
imp 2709 89
all 2710
imp 2711 89
+ 293 2706
= 142 2713
imp 2714 89
all 2715
imp 2716 89
imp 2717 89
imp 2712 2718
imp 2719 89
imp 281 2720
imp 2704 2721
all 2722
all 2723
s 810
* 2725 5
s 2726
= 752 2727
imp 2728 89
all 2729
imp 2730 89
* 1 2727
+ 2732 127
= 17 2733
imp 2734 89
all 2735
imp 2736 89
imp 2737 89
imp 2731 2738
imp 2739 89
imp 2740 89
imp 2724 2741
imp 2742 89
imp 2743 89
imp 262 2744
imp 2745 89
imp 2746 89
all 2747
imp 2748 89
imp 2749 89
all 2750
imp 2751 89
* 777 606
= 64 2753
imp 2754 89
imp 2752 2755
imp 2756 89
imp 2757 89
all 2758
imp 2759 89
= 247 810
imp 2761 89
all 2762
imp 2763 89
imp 2699 89
* 810 1
= 2766 5
imp 2767 89
all 2768
imp 2769 89
imp 2770 89
imp 2765 2771
imp 2764 2772
imp 2773 89
imp 2760 2774
imp 2775 89
imp 2776 89
imp 2700 2777
imp 2778 89
imp 2779 89
imp 2698 2780
imp 2781 89
imp 2782 89
all 2783
imp 2784 89
imp 2692 2785
imp 2692 89
imp 2787 1509
imp 2788 89
imp 2786 2789
imp 2790 89
imp 2697 1233
= 606 0
imp 2793 1233
imp 1180 2721
all 2795
all 2796
imp 2797 1367
imp 2798 89
imp 2799 89
imp 262 2800
imp 2801 89
imp 2802 89
all 2803
imp 2804 89
imp 2805 89
all 2806
imp 2807 89
= 64 777
imp 2809 89
imp 2808 2810
imp 2811 89
imp 2812 89
all 2813
imp 2814 89
imp 2793 89
imp 2816 2771
imp 2764 2817
imp 2818 89
imp 2815 2819
imp 2820 89
imp 2821 89
imp 2794 2822
imp 2823 89
imp 2824 89
imp 2792 2825
imp 2826 89
imp 2827 89
all 2828
imp 2829 89
imp 2692 2830
imp 2787 1415
imp 2832 89
imp 2831 2833
imp 2834 89
imp 2697 1415
imp 2595 1415
imp 1011 2721
all 2838
all 2839
imp 2840 1046
imp 2841 89
imp 2842 89
imp 262 2843
imp 2844 89
imp 2845 89
all 2846
imp 2847 89
imp 2848 89
all 2849
imp 2850 89
imp 2851 2612
imp 2852 89
imp 2853 89
all 2854
imp 2855 89
imp 2618 2771
imp 2764 2857
imp 2858 89
imp 2856 2859
imp 2860 89
imp 2861 89
imp 2837 2862
imp 2863 89
imp 2864 89
imp 2836 2865
imp 2866 89
imp 2867 89
all 2868
imp 2869 89
imp 2692 2870
imp 2787 206
imp 2872 89
imp 2871 2873
imp 2874 89
= 142 8
imp 2875 2876
imp 2835 2877
imp 2791 2878
all 2879
= 59 1249
imp 2881 89
all 2882
imp 2883 89
= 1 810
imp 2065 2885
imp 2884 2886
all 2887
imp 2888 89
imp 2764 2889
imp 2890 89
+ 1249 1
= 2892 51
imp 2893 89
all 2894
imp 2895 89
imp 2896 1350
= 2753 0
imp 2898 1350
v n15
* 5 2900
s 2901
+ 2902 1
= 2903 288
imp 2904 89
all 2905
imp 2906 89
+ 293 2901
= 142 2908
imp 2909 89
all 2910
imp 2911 89
imp 2912 89
imp 2907 2913
imp 2914 89
imp 281 2915
imp 1292 2916
all 2917
all 2918
imp 2919 1312
imp 2920 89
imp 2921 89
imp 262 2922
imp 2923 89
imp 2924 89
all 2925
imp 2926 89
imp 2927 89
all 2928
imp 2929 89
* 810 777
= 64 2931
imp 2932 89
imp 2930 2933
imp 2934 89
imp 2935 89
all 2936
imp 2937 89
= 247 1249
imp 2939 89
all 2940
imp 2941 89
imp 2898 89
* 1249 1
= 2944 5
imp 2945 89
all 2946
imp 2947 89
imp 2948 89
imp 2943 2949
imp 2942 2950
imp 2951 89
imp 2938 2952
imp 2953 89
imp 2954 89
imp 2899 2955
imp 2956 89
imp 2957 89
imp 2897 2958
imp 2959 89
imp 2960 89
all 2961
imp 2962 89
imp 2891 2963
imp 2891 89
imp 2965 1233
imp 2966 89
imp 2964 2967
imp 2968 89
imp 2896 1233
= 777 0
imp 2971 1233
imp 1180 2916
all 2973
all 2974
imp 2975 1367
imp 2976 89
imp 2977 89
imp 262 2978
imp 2979 89
imp 2980 89
all 2981
imp 2982 89
imp 2983 89
all 2984
imp 2985 89
= 64 810
imp 2987 89
imp 2986 2988
imp 2989 89
imp 2990 89
all 2991
imp 2992 89
imp 2971 89
imp 2994 2949
imp 2942 2995
imp 2996 89
imp 2993 2997
imp 2998 89
imp 2999 89
imp 2972 3000
imp 3001 89
imp 3002 89
imp 2970 3003
imp 3004 89
imp 3005 89
all 3006
imp 3007 89
imp 2891 3008
imp 2965 1415
imp 3010 89
imp 3009 3011
imp 3012 89
imp 2896 1415
imp 2793 1415
imp 1011 2916
all 3016
all 3017
imp 3018 1046
imp 3019 89
imp 3020 89
imp 262 3021
imp 3022 89
imp 3023 89
all 3024
imp 3025 89
imp 3026 89
all 3027
imp 3028 89
imp 3029 2810
imp 3030 89
imp 3031 89
all 3032
imp 3033 89
imp 2816 2949
imp 2942 3035
imp 3036 89
imp 3034 3037
imp 3038 89
imp 3039 89
imp 3015 3040
imp 3041 89
imp 3042 89
imp 3014 3043
imp 3044 89
imp 3045 89
all 3046
imp 3047 89
imp 2891 3048
imp 2965 206
imp 3050 89
imp 3049 3051
imp 3052 89
imp 3053 2353
imp 3013 3054
imp 2969 3055
all 3056
all 3057
= 59 1511
imp 3059 89
all 3060
imp 3061 89
= 1 1249
imp 2065 3063
imp 3062 3064
all 3065
imp 3066 89
imp 2942 3067
imp 3068 89
+ 1511 1
= 3070 51
imp 3071 89
all 3072
imp 3073 89
imp 3074 1350
* 810 142
= 3076 0
imp 3077 1350
v n16
* 5 3079
s 3080
+ 3081 1
= 3082 288
imp 3083 89
all 3084
imp 3085 89
+ 293 3080
= 142 3087
imp 3088 89
all 3089
imp 3090 89
imp 3091 89
imp 3086 3092
imp 3093 89
imp 281 3094
imp 1292 3095
all 3096
all 3097
imp 3098 1312
imp 3099 89
imp 3100 89
imp 262 3101
imp 3102 89
imp 3103 89
all 3104
imp 3105 89
imp 3106 89
all 3107
imp 3108 89
* 1249 282
= 64 3110
imp 3111 89
imp 3109 3112
imp 3113 89
imp 3114 89
all 3115
imp 3116 89
= 247 1511
imp 3118 89
all 3119
imp 3120 89
imp 3077 89
* 1511 1
= 3123 5
imp 3124 89
all 3125
imp 3126 89
imp 3127 89
imp 3122 3128
imp 3121 3129
imp 3130 89
imp 3117 3131
imp 3132 89
imp 3133 89
imp 3078 3134
imp 3135 89
imp 3136 89
imp 3075 3137
imp 3138 89
imp 3139 89
all 3140
imp 3141 89
imp 3069 3142
imp 3069 89
imp 3144 1233
imp 3145 89
imp 3143 3146
imp 3147 89
imp 3074 1233
= 810 0
imp 3150 1233
imp 1180 3095
all 3152
all 3153
imp 3154 1367
imp 3155 89
imp 3156 89
imp 262 3157
imp 3158 89
imp 3159 89
all 3160
imp 3161 89
imp 3162 89
all 3163
imp 3164 89
= 64 1249
imp 3166 89
imp 3165 3167
imp 3168 89
imp 3169 89
all 3170
imp 3171 89
imp 3150 89
imp 3173 3128
imp 3121 3174
imp 3175 89
imp 3172 3176
imp 3177 89
imp 3178 89
imp 3151 3179
imp 3180 89
imp 3181 89
imp 3149 3182
imp 3183 89
imp 3184 89
all 3185
imp 3186 89
imp 3069 3187
imp 3144 1415
imp 3189 89
imp 3188 3190
imp 3191 89
imp 3074 1415
imp 1011 3095
all 3194
all 3195
imp 3196 1046
imp 3197 89
imp 3198 89
imp 262 3199
imp 3200 89
imp 3201 89
all 3202
imp 3203 89
imp 3204 89
all 3205
imp 3206 89
imp 3207 1588
imp 3208 89
imp 3209 89
all 3210
imp 3211 89
imp 1553 3128
imp 3121 3213
imp 3214 89
imp 3212 3215
imp 3216 89
imp 3217 89
imp 1572 3218
imp 3219 89
imp 3220 89
imp 3193 3221
imp 3222 89
imp 3223 89
all 3224
imp 3225 89
imp 3069 3226
imp 3144 206
imp 3228 89
imp 3227 3229
imp 3230 89
imp 3231 2353
imp 3192 3232
imp 3148 3233
all 3234
all 3235
all 3236
imp 207 3237
imp 2096 3238
= 59 2104
imp 3240 89
all 3241
imp 3242 89
= 1 1511
imp 2065 3244
imp 3243 3245
all 3246
imp 3247 89
imp 3121 3248
imp 3249 89
+ 2104 1
= 3251 51
imp 3252 89
all 3253
imp 3254 89
imp 3255 1350
v n17
* 5 3257
s 3258
+ 3259 1
= 3260 288
imp 3261 89
all 3262
imp 3263 89
+ 293 3258
= 142 3265
imp 3266 89
all 3267
imp 3268 89
imp 3269 89
imp 3264 3270
imp 3271 89
imp 281 3272
imp 1292 3273
all 3274
all 3275
imp 3276 1312
imp 3277 89
imp 3278 89
imp 262 3279
imp 3280 89
imp 3281 89
all 3282
imp 3283 89
imp 3284 89
all 3285
imp 3286 89
imp 3287 2280
imp 3288 89
imp 3289 89
all 3290
imp 3291 89
= 247 2104
imp 3293 89
all 3294
imp 3295 89
* 2104 1
= 3297 5
imp 3298 89
all 3299
imp 3300 89
imp 3301 89
imp 2248 3302
imp 3296 3303
imp 3304 89
imp 3292 3305
imp 3306 89
imp 3307 89
imp 2278 3308
imp 3309 89
imp 3310 89
imp 3256 3311
imp 3312 89
imp 3313 89
all 3314
imp 3315 89
imp 3250 3316
imp 3250 89
imp 3318 1233
imp 3319 89
imp 3317 3320
imp 3321 89
imp 3255 1233
imp 1180 3273
all 3324
all 3325
imp 3326 1367
imp 3327 89
imp 3328 89
imp 262 3329
imp 3330 89
imp 3331 89
all 3332
imp 3333 89
imp 3334 89
all 3335
imp 3336 89
imp 3337 2302
imp 3338 89
imp 3339 89
all 3340
imp 3341 89
imp 2096 3302
imp 3296 3343
imp 3344 89
imp 3342 3345
imp 3346 89
imp 3347 89
imp 2300 3348
imp 3349 89
imp 3350 89
imp 3323 3351
imp 3352 89
imp 3353 89
all 3354
imp 3355 89
imp 3250 3356
imp 3318 1415
imp 3358 89
imp 3357 3359
imp 3360 89
imp 3255 1415
imp 1011 3273
all 3363
all 3364
imp 3365 1046
imp 3366 89
imp 3367 89
imp 262 3368
imp 3369 89
imp 3370 89
all 3371
imp 3372 89
imp 3373 89
all 3374
imp 3375 89
imp 3376 1588
imp 3377 89
imp 3378 89
all 3379
imp 3380 89
imp 1553 3302
imp 3296 3382
imp 3383 89
imp 3381 3384
imp 3385 89
imp 3386 89
imp 1572 3387
imp 3388 89
imp 3389 89
imp 3362 3390
imp 3391 89
imp 3392 89
all 3393
imp 3394 89
imp 3250 3395
imp 3318 206
imp 3397 89
imp 3396 3398
imp 3399 89
imp 3400 2353
imp 3361 3401
imp 3322 3402
all 3403
all 3404
all 3405
imp 207 3406
imp 2277 3407
all 3408
spec 2402 282 2494
spec 3409 142 3410
spec 3239 127 3411
mp 1553 3412 2494
mp 1387 3413 2494
spec 3058 17 3414
spec 2880 5 3415
spec 2681 1 3416
mp 2382 3417 2494
mp 2387 3418 2494
mp 2392 3419 2494
mp 2353 2494 3420
intro 3421
= 127 1
= 1 18
= 13 0
imp 2461 1233
imp 2174 2464
imp 3427 89
imp 3428 89
all 3429
imp 3430 89
imp 2470 2184
imp 2083 3432
imp 3433 89
imp 3431 3434
imp 3435 89
imp 3436 89
imp 3426 3437
imp 3438 89
imp 3439 89
imp 2159 3440
imp 3441 89
imp 3442 89
all 3443
imp 3444 89
imp 2376 3445
imp 3446 2385
imp 3447 89
imp 2653 2464
imp 3449 89
imp 3450 89
all 3451
imp 3452 89
imp 2470 2573
imp 2566 3454
imp 3455 89
imp 3453 3456
imp 3457 89
imp 3458 89
imp 2462 3459
imp 3460 89
imp 3461 89
imp 2638 3462
imp 3463 89
imp 3464 89
all 3465
imp 3466 89
imp 2094 3467
imp 3468 2675
imp 3469 89
imp 3470 206
spec 2492 282 2494
spec 3471 5 3472
imp 1415 1350
= 64 17
imp 3475 89
imp 2610 3476
imp 3477 89
imp 3478 89
all 3479
imp 3480 89
imp 2277 2573
imp 2566 3482
imp 3483 89
imp 3481 3484
imp 3485 89
imp 3486 89
imp 3474 3487
imp 3488 89
imp 3489 89
imp 2594 3490
imp 3491 89
imp 3492 89
all 3493
imp 3494 89
imp 2094 3495
imp 3496 2635
imp 3497 89
= 1283 142
imp 3499 89
all 3500
imp 3501 89
= 1283 282
imp 3503 89
all 3504
imp 3505 89
imp 455 980
imp 1978 3507
spec 3508 142 2494
spec 92 142 2494
mp 3506 3509 3510
= 1 142
refl 127
law 3513
subst 3512 127 0 2494 3514
spec 102 142 2494
subst 1597 0 127 3515 3516
mp 3502 3511 3517
subst 3498 142 51 3518 2494
mp 3448 3473 3519
refl 5
law 3521
subst 1622 5 0 3520 3522
= 2 0
= 1 5
imp 2336 1471
imp 3526 89
imp 3527 89
all 3528
imp 3529 89
imp 1481 2184
imp 2083 3531
imp 3532 89
imp 3530 3533
imp 3534 89
imp 3535 89
imp 1469 3536
imp 3537 89
imp 3538 89
imp 2322 3539
imp 3540 89
imp 3541 89
all 3542
imp 3543 89
imp 2376 3544
imp 3545 2390
imp 3546 89
imp 2653 1471
imp 3548 89
imp 3549 89
all 3550
imp 3551 89
imp 1481 2573
imp 2566 3553
imp 3554 89
imp 3552 3555
imp 3556 89
imp 3557 89
imp 1469 3558
imp 3559 89
imp 3560 89
imp 2638 3561
imp 3562 89
imp 3563 89
all 3564
imp 3565 89
imp 2094 3566
imp 3567 2675
imp 3568 89
imp 3569 206
spec 2427 282 2494
spec 3570 1 3571
imp 2499 1233
imp 1415 1233
imp 1180 2523
all 3575
all 3576
imp 3577 1367
imp 3578 89
imp 3579 89
imp 262 3580
imp 3581 89
imp 3582 89
all 3583
imp 3584 89
imp 3585 89
all 3586
imp 3587 89
imp 3588 3476
imp 3589 89
imp 3590 89
all 3591
imp 3592 89
imp 3593 3484
imp 3594 89
imp 3595 89
imp 3574 3596
imp 3597 89
imp 3598 89
imp 3573 3599
imp 3600 89
imp 3601 89
all 3602
imp 3603 89
imp 2094 3604
imp 2589 1415
imp 3606 89
imp 3605 3607
imp 3608 89
subst 3609 127 0 2494 2494
mp 3547 3572 3610
refl 1
law 3612
subst 3525 1 0 3611 3613
add0 0
law 3615
subst 3524 0 1 3614 3616
subst 3425 0 5 3523 3617
refl 8
law 3619
subst 3424 8 0 3618 3620
imp 1468 1350
imp 2134 1471
imp 3623 89
imp 3624 89
all 3625
imp 3626 89
imp 3627 3533
imp 3628 89
imp 3629 89
imp 3622 3630
imp 3631 89
imp 3632 89
imp 2102 3633
imp 3634 89
imp 3635 89
all 3636
imp 3637 89
imp 2376 3638
imp 3639 2380
imp 3640 89
spec 3570 17 3571
imp 1415 1509
imp 2554 3476
imp 3644 89
imp 3645 89
all 3646
imp 3647 89
imp 3648 3484
imp 3649 89
imp 3650 89
imp 3643 3651
imp 3652 89
imp 3653 89
imp 2500 3654
imp 3655 89
imp 3656 89
all 3657
imp 3658 89
imp 2094 3659
imp 3660 2591
imp 3661 89
= 1283 0
mul0 142
law 3664
subst 3663 0 127 3515 3665
subst 3662 1870 0 3666 2494
mp 3641 3642 3667
subst 3423 0 8 3621 3668
mp 2353 2494 3669
intro 3670
mp 1387 3422 3671
intro 3672
dne 3673
mp 2353 2494 3674
intro 3675
imp 1468 1233
imp 2174 1471
imp 3678 89
imp 3679 89
all 3680
imp 3681 89
imp 3682 3533
imp 3683 89
imp 3684 89
imp 3677 3685
imp 3686 89
imp 3687 89
imp 2159 3688
imp 3689 89
imp 3690 89
all 3691
imp 3692 89
imp 2376 3693
imp 3694 2385
imp 3695 89
spec 3570 5 3571
subst 3498 142 0 2494 2494
mp 3696 3697 3698
subst 1622 5 0 3699 3522
imp 2336 2464
imp 3701 89
imp 3702 89
all 3703
imp 3704 89
imp 3705 3434
imp 3706 89
imp 3707 89
imp 2462 3708
imp 3709 89
imp 3710 89
imp 2322 3711
imp 3712 89
imp 3713 89
all 3714
imp 3715 89
imp 2376 3716
imp 3717 2390
imp 3718 89
spec 3471 1 3472
= 1428 142
imp 3721 89
all 3722
imp 3723 89
= 1428 282
imp 3725 89
all 3726
imp 3727 89
spec 3508 127 2494
= 1 282
refl 142
law 3731
subst 3730 142 0 2494 3732
spec 102 127 2494
subst 1287 0 142 3733 3734
mp 3728 3729 3735
spec 92 127 2494
mp 3724 3736 3737
subst 3609 127 51 3738 2494
mp 3719 3720 3739
subst 3525 1 0 3740 3613
subst 3524 0 1 3741 3616
subst 3425 0 5 3700 3742
subst 3424 8 0 3743 3620
* 1 142
= 3745 0
spec 49 127 2494
subst 3746 0 142 3733 3747
subst 3662 1870 0 3748 2494
mp 3641 3642 3749
subst 3423 0 8 3744 3750
mp 2353 2494 3751
intro 3752
mp 1553 3676 3753
intro 3754
dne 3755
intro 3756
intro 3757
intro 3758
gen 3759
gen 3760
gen 3761
intro 3762
gen 3763
gen 3764
gen 3765
intro 3766
mp 2422 2494 2494
intro 3768
intro 3769
mp 2489 2494 3770
intro 3771
dne 3772
mp 2421 3773 2494
mp 206 2494 3774
intro 3775
imp 1224 2464
imp 3777 89
imp 3778 89
all 3779
imp 3780 89
imp 2470 1433
imp 1427 3782
imp 3783 89
imp 3781 3784
imp 3785 89
imp 3786 89
imp 2462 3787
imp 3788 89
imp 3789 89
imp 1416 3790
imp 3791 89
imp 3792 89
all 3793
imp 3794 89
imp 3795 206
spec 2486 5 2494
spec 3796 1 3797
mp 2488 2494 2494
intro 3799
intro 3800
mp 2489 2494 3801
intro 3802
dne 3803
mp 2419 3804 2494
mp 2484 3798 3805
mp 206 2494 3806
intro 3807
mp 2421 3776 3808
intro 3809
dne 3810
intro 3811
gen 3812
gen 3813
mp 2493 3767 3814
intro 3815
= 8 51
imp 3817 89
all 3818
imp 3819 89
imp 3820 89
imp 2024 89
spec 2436 1 2494
spec 2435 51 3823
spec 125 1 2494
spec 124 51 3825
spec 2452 1 2494
mp 2024 3827 2494
mp 980 3826 3828
mp 3820 2494 3829
intro 3830
mp 3822 3824 3831
mp 2486 2494 3832
intro 3833
spec 2459 1 2494
spec 2458 51 3835
mp 3820 3836 2494
mp 2486 2494 3837
intro 3838
mp 3821 3834 3839
intro 3840
dne 3841
gen 3842
mp 2487 3816 3843
intro 3844
= 64 142
imp 3846 89
imp 1378 3847
imp 3848 89
imp 3849 89
all 3850
imp 3851 89
imp 1387 1288
imp 1248 3853
imp 3854 89
imp 3852 3855
imp 3856 89
imp 3857 89
imp 1351 3858
imp 3859 89
imp 3860 89
imp 1349 3861
imp 3862 89
imp 3863 1349
imp 1609 1571
all 3865
imp 2336 1418
imp 3867 89
imp 3868 89
all 3869
imp 3870 89
imp 1234 2184
imp 2083 3872
imp 3873 89
imp 3871 3874
imp 3875 89
imp 3876 89
imp 1417 3877
imp 3878 89
imp 3879 89
imp 2322 3880
imp 3881 89
imp 3882 2322
all 3883
all 3884
spec 1501 127 2494
spec 3885 17 3886
spec 3866 5 3887
spec 3864 1 3888
mp 1444 3889 2494
mp 1414 3890 2494
mp 1415 2494 3891
intro 3892
gen 3893
mp 2431 2494 3894
intro 3895
dne 3896
intro 3897
gen 3898
intro 3899
gen 3900
gen 3901
mp 2460 3845 3902
intro 3903
spec 2450 1 2494
spec 2449 51 3905
mp 2024 3906 2494
spec 97 1 2494
mp 97 3907 3908
intro 3909
gen 3910
mp 2453 3904 3911
intro 3912
imp 367 1885
imp 136 3914
spec 229 5 2494
spec 3915 1 3916
imp 207 136
imp 931 3918
spec 2440 5 2494
spec 3919 1 3920
mp 927 3921 2494
mp 207 3922 2494
mp 123 3917 3923
spec 2440 1 2494
spec 2439 5 3925
mp 371 3926 2494
mp 2277 3927 2494
mp 219 3924 3928
mp 119 2494 3929
intro 3930
subst 1622 5 0 2494 3522
subst 119 0 5 3932 2494
intro 3933
= 48 17
imp 3935 89
all 3936
imp 3937 89
spec 2446 5 2494
subst 503 1 0 2494 2494
mp 3938 3939 3940
mp 1415 3934 3941
subst 3525 1 5 3942 3613
mp 119 2494 3943
intro 3944
mp 207 3931 3945
intro 3946
dne 3947
mp 119 2494 3948
intro 3949
subst 3525 1 0 2494 3613
subst 1885 0 1 3951 2494
intro 3952
spec 2446 1 2494
subst 371 5 0 2494 2494
mp 2445 3954 3955
mp 206 3953 3956
mp 119 2494 3957
intro 3958
mp 2277 3950 3959
intro 3960
dne 3961
intro 3962
intro 3963
gen 3964
gen 3965
mp 2451 3913 3966
intro 3967
spec 49 1 2494
* 0 5
= 1 3970
refl 48
law 3972
subst 3971 48 5 2494 3973
subst 1885 48 0 3969 3974
mp 1415 2494 3975
intro 3976
gen 3977
mp 2444 2494 3978
intro 3979
dne 3980
intro 3981
gen 3982
mp 2447 3968 3983
intro 3984
+ 163 1
= 3986 17
imp 3987 89
all 3988
imp 3989 89
= 128 163
imp 3991 89
all 3992
imp 3993 89
= 143 161
imp 3995 89
all 3996
imp 3997 89
= 162 5
imp 3999 89
all 4000
imp 4001 89
imp 4002 722
imp 3998 4003
= 1344 17
imp 4005 89
all 4006
imp 4007 89
= 1344 5
imp 4009 89
all 4010
imp 4011 89
imp 123 4012
imp 4008 4013
all 4014
spec 140 17 2494
spec 4015 70 4016
spec 4004 5 4017
= 143 1776
imp 4019 89
all 4020
imp 4021 89
imp 332 4022
spec 362 17 2494
spec 4023 1 4024
= 0 1
imp 4026 89
imp 4027 332
imp 112 4028
spec 225 0 2494
spec 4029 1 4030
spec 112 1 2494
mp 112 4031 4032
refl 0
law 4034
subst 206 0 1 2494 4035
mp 206 2494 4036
intro 4037
mp 4027 4033 4038
mp 332 4025 4039
mp 3994 4018 4040
= 163 1
imp 4042 4002
spec 125 70 2494
spec 4043 5 4044
mp 924 4045 2494
mp 3990 4041 4046
intro 4047
* 17 0
mul0 17
law 4050
= 163 341
refl 70
law 4053
subst 4052 1 0 2494 4054
subst 4042 4049 0 4051 4055
= 1 163
subst 4057 70 5 2494 4054
subst 1885 70 0 4056 4058
mp 1415 2494 4059
intro 4060
mp 207 4048 4061
mp 132 2494 4062
intro 4063
gen 4064
mp 926 2494 4065
intro 4066
dne 4067
intro 4068
intro 4069
gen 4070
gen 4071
mp 2441 3985 4072
intro 4073
imp 1414 1468
imp 1233 1468
imp 266 1115
all 4077
all 4078
imp 4079 968
imp 4080 89
imp 4081 89
imp 262 4082
imp 4083 89
imp 4084 89
all 4085
imp 4086 89
imp 4087 89
all 4088
imp 4089 89
= 1058 127
imp 4091 89
imp 4090 4092
imp 4093 89
imp 4094 89
all 4095
imp 4096 89
imp 1802 89
imp 1234 4098
imp 1427 4099
imp 4100 89
imp 4097 4101
imp 4102 89
imp 4103 89
imp 4076 4104
imp 4105 89
imp 4106 89
imp 4075 4107
imp 4108 89
imp 1348 1468
imp 1350 1468
imp 266 1265
all 4112
all 4113
imp 4114 968
imp 4115 89
imp 4116 89
imp 262 4117
imp 4118 89
imp 4119 89
all 4120
imp 4121 89
imp 4122 89
all 4123
imp 4124 89
imp 4125 3847
imp 4126 89
imp 4127 89
all 4128
imp 4129 89
imp 4130 3855
imp 4131 89
imp 4132 89
imp 4111 4133
imp 4134 89
imp 4135 89
imp 4110 4136
imp 4137 89
imp 4138 1233
imp 1403 4139
imp 2101 1509
imp 2095 1509
imp 2506 2120
all 4143
all 4144
imp 4145 2543
imp 4146 89
imp 4147 89
imp 262 4148
imp 4149 89
imp 4150 89
all 4151
imp 4152 89
imp 4153 89
all 4154
imp 4155 89
= 1058 599
imp 4157 89
imp 4156 4158
imp 4159 89
imp 4160 89
all 4161
imp 4162 89
= 2142 127
imp 4164 89
all 4165
imp 4166 89
imp 4167 89
imp 2096 4168
imp 2083 4169
imp 4170 89
imp 4163 4171
imp 4172 89
imp 4173 89
imp 4142 4174
imp 4175 89
imp 4176 89
imp 4141 4177
imp 4178 89
imp 2336 2302
imp 4180 89
imp 4181 89
all 4182
imp 4183 89
imp 4184 2310
imp 4185 89
imp 4186 89
imp 2639 4187
imp 4188 89
imp 4189 89
imp 2322 4190
imp 4191 89
= 142 5
imp 4192 4193
imp 4179 4194
all 4195
all 4196
= 1058 606
imp 4198 89
imp 2610 4199
imp 4200 89
imp 4201 89
all 4202
imp 4203 89
= 2568 127
imp 4205 89
all 4206
imp 4207 89
imp 4208 89
imp 2618 4209
imp 2566 4210
imp 4211 89
imp 4204 4212
imp 4213 89
imp 4214 89
imp 2596 4215
imp 4216 89
imp 4217 89
imp 2594 4218
imp 4219 89
imp 2653 2612
imp 4221 89
imp 4222 89
all 4223
imp 4224 89
imp 4225 2621
imp 4226 89
imp 4227 89
imp 2837 4228
imp 4229 89
imp 4230 89
imp 2638 4231
imp 4232 89
imp 4233 1610
imp 4220 4234
all 4235
all 4236
all 4237
imp 2697 1350
imp 1292 2721
all 4240
all 4241
imp 4242 1312
imp 4243 89
imp 4244 89
imp 262 4245
imp 4246 89
imp 4247 89
all 4248
imp 4249 89
imp 4250 89
all 4251
imp 4252 89
imp 4253 1543
imp 4254 89
imp 4255 89
all 4256
imp 4257 89
= 2766 127
imp 4259 89
all 4260
imp 4261 89
imp 4262 89
imp 1553 4263
imp 2764 4264
imp 4265 89
imp 4258 4266
imp 4267 89
imp 4268 89
imp 1510 4269
imp 4270 89
imp 4271 89
imp 4239 4272
imp 4273 89
imp 2851 1588
imp 4275 89
imp 4276 89
all 4277
imp 4278 89
imp 1553 2771
imp 2764 4280
imp 4281 89
imp 4279 4282
imp 4283 89
imp 4284 89
imp 1572 4285
imp 4286 89
imp 4287 89
imp 2836 4288
imp 4289 89
imp 4290 1610
imp 4274 4291
all 4292
all 4293
all 4294
all 4295
spec 1617 127 2494
spec 4296 17 4297
spec 4238 5 4298
spec 4197 1 4299
spec 1613 0 4300
spec 4140 17 4301
mp 1444 4302 2494
intro 4035
mp 4075 2494 4304
mp 4076 2494 4304
imp 266 1027
all 4307
all 4308
imp 4309 306
imp 4310 89
imp 4311 89
imp 262 4312
imp 4313 89
imp 4314 89
all 4315
imp 4316 89
imp 4317 89
all 4318
imp 4319 89
* 51 17
= 4321 17
imp 4322 89
imp 4320 4323
imp 4324 89
spec 4095 51 2494
spec 317 127 2494
mp 4320 2494 4327
spec 56 17 2494
mp 4322 4328 4329
intro 4330
mp 4325 4326 4331
intro 4332
mp 4097 2494 4333
intro 2494
intro 4335
mp 4100 4334 4336
intro 4337
mp 4103 4306 4338
intro 4339
mp 4106 4305 4340
intro 4341
mp 4109 4303 4342
mp 1415 2494 4343
intro 4344
gen 4345
mp 2431 2494 4346
intro 4347
dne 4348
intro 4349
gen 4350
intro 4351
gen 4352
gen 4353
mp 2437 4074 4354
intro 4355
mp 2424 2494 3770
intro 4357
dne 4358
mp 2421 4359 2494
mp 206 2494 4360
intro 4361
imp 1224 1471
imp 4363 89
imp 4364 89
all 4365
imp 4366 89
imp 1481 1433
imp 1427 4368
imp 4369 89
imp 4367 4370
imp 4371 89
imp 4372 89
imp 1469 4373
imp 4374 89
imp 4375 89
imp 1416 4376
imp 4377 89
imp 4378 89
all 4379
imp 4380 89
imp 4381 206
spec 2408 5 2494
spec 4382 1 4383
mp 2420 2494 2494
intro 4385
intro 4386
mp 2424 2494 4387
intro 4388
dne 4389
mp 2419 4390 2494
mp 2406 4384 4391
mp 206 2494 4392
intro 4393
mp 2421 4362 4394
intro 4395
dne 4396
intro 4397
gen 4398
gen 4399
mp 2428 4356 4400
intro 4401
imp 1414 1233
imp 1183 1367
imp 4404 89
imp 4405 89
imp 262 4406
imp 4407 89
imp 4408 89
all 4409
imp 4410 89
imp 4411 89
all 4412
imp 4413 89
imp 4414 1471
imp 4415 89
imp 4416 89
all 4417
imp 4418 89
imp 4419 4370
imp 4420 89
imp 4421 89
imp 3677 4422
imp 4423 89
imp 4424 89
imp 4403 4425
imp 4426 89
imp 4427 1233
imp 1348 1415
imp 1279 1471
imp 4430 89
imp 4431 89
all 4432
imp 4433 89
imp 1481 1288
imp 1248 4435
imp 4436 89
imp 4434 4437
imp 4438 89
imp 4439 89
imp 1469 4440
imp 4441 89
imp 4442 89
imp 4429 4443
imp 4444 89
imp 4445 1415
all 4446
spec 1496 17 2494
spec 4447 5 4448
spec 4428 1 4449
mp 1493 4450 2494
mp 1415 2494 4451
intro 4452
gen 4453
mp 2405 2494 4454
intro 4455
dne 4456
intro 4457
gen 4458
gen 4459
mp 2409 4402 4460
intro 4461
mp 2384 2494 2494
intro 4463
intro 4464
mp 2386 2494 4465
intro 4466
dne 4467
mp 2378 4468 2494
subst 1622 5 0 4469 3522
mp 2389 2494 2494
intro 4471
intro 4472
mp 2391 2494 4473
intro 4474
dne 4475
mp 2378 4476 2494
subst 3525 1 0 4477 3613
subst 3524 0 1 4478 3616
subst 3425 0 5 4470 4479
subst 3424 8 0 4480 3620
mp 2379 2494 2494
intro 4482
intro 4483
mp 2381 2494 4484
intro 4485
dne 4486
mp 2378 4487 2494
subst 3423 0 8 4481 4488
mp 2353 2494 4489
intro 4490
imp 2672 2678
imp 2632 4492
imp 2587 4493
imp 2870 2876
imp 2830 4495
imp 2785 4496
all 4497
imp 3048 2353
imp 3008 4499
imp 2963 4500
all 4501
all 4502
imp 3226 2353
imp 3187 4504
imp 3142 4505
all 4506
all 4507
all 4508
imp 207 4509
imp 2096 4510
imp 2094 4511
imp 3395 2353
imp 3356 4513
imp 3316 4514
all 4515
all 4516
all 4517
imp 207 4518
imp 2277 4519
imp 2692 4520
all 4521
spec 2364 282 2494
spec 4522 142 4523
spec 4512 127 4524
mp 2376 4525 2494
mp 1553 4526 2494
mp 1387 4527 2494
spec 4503 17 4528
spec 4498 5 4529
spec 4494 1 4530
mp 2377 2494 2494
intro 4532
intro 4533
mp 2381 2494 4534
intro 4535
dne 4536
mp 2376 4537 2494
mp 2299 4531 4538
mp 2383 2494 2494
intro 4540
intro 4541
mp 2386 2494 4542
intro 4543
dne 4544
mp 2376 4545 2494
mp 2321 4539 4546
mp 2388 2494 2494
intro 4548
intro 4549
mp 2391 2494 4550
intro 4551
dne 4552
mp 2376 4553 2494
mp 2352 4547 4554
mp 2353 2494 4555
intro 4556
mp 2378 4491 4557
intro 4558
dne 4559
intro 4560
intro 4561
intro 4562
gen 4563
gen 4564
gen 4565
intro 4566
intro 4567
gen 4568
gen 4569
gen 4570
mp 2403 4462 4571
intro 4572
= 127 18
imp 3588 2302
imp 4575 89
imp 4576 89
all 4577
imp 4578 89
imp 4579 2661
imp 4580 89
imp 4581 89
imp 2300 4582
imp 4583 89
imp 4584 89
imp 3573 4585
imp 4586 89
imp 4587 89
all 4588
= 142 2196
imp 2898 1415
imp 3029 2933
imp 4592 89
imp 4593 89
all 4594
imp 4595 89
imp 4596 2952
imp 4597 89
imp 4598 89
imp 4591 4599
imp 4600 89
imp 4601 89
imp 3014 4602
imp 4603 89
imp 4604 89
all 4605
imp 4606 89
+ 142 127
= 1 4608
imp 4607 4609
imp 2499 2197
imp 2501 2197
imp 2206 2523
all 4613
all 4614
imp 4615 2227
imp 4616 89
imp 4617 89
imp 262 4618
imp 4619 89
imp 4620 89
all 4621
imp 4622 89
imp 4623 89
all 4624
imp 4625 89
= 2239 2555
imp 4627 89
imp 4626 4628
imp 4629 89
imp 4630 89
all 4631
imp 4632 89
= 2568 69
imp 4634 89
all 4635
imp 4636 89
imp 4637 89
imp 2567 4638
imp 2566 4639
imp 4640 89
imp 4633 4641
imp 4642 89
imp 4643 89
imp 4612 4644
imp 4645 89
imp 4646 89
imp 4611 4647
imp 4648 89
= 4608 0
imp 2697 4650
imp 2699 4650
+ 1249 810
= 184 4653
imp 4654 89
all 4655
imp 4656 89
imp 4657 2721
all 4658
all 4659
+ 777 606
s 4661
* 4662 5
s 4663
= 752 4664
imp 4665 89
all 4666
imp 4667 89
* 1 4664
+ 4669 127
= 17 4670
imp 4671 89
all 4672
imp 4673 89
imp 4674 89
imp 4668 4675
imp 4676 89
imp 4677 89
imp 4660 4678
imp 4679 89
imp 4680 89
imp 262 4681
imp 4682 89
imp 4683 89
all 4684
imp 4685 89
imp 4686 89
all 4687
imp 4688 89
imp 4689 2755
imp 4690 89
imp 4691 89
all 4692
imp 4693 89
imp 4694 2774
imp 4695 89
imp 4696 89
imp 4652 4697
imp 4698 89
imp 4699 89
imp 4651 4700
imp 4701 89
= 2931 0
imp 4703 1415
* 1249 810
= 64 4705
imp 4706 89
imp 3207 4707
imp 4708 89
imp 4709 89
all 4710
imp 4711 89
imp 4703 89
imp 4713 3128
imp 3121 4714
imp 4715 89
imp 4712 4716
imp 4717 89
imp 4718 89
imp 4704 4719
imp 4720 89
imp 4721 89
imp 3193 4722
imp 4723 89
imp 4724 89
all 4725
imp 4726 89
+ 282 142
= 1 4728
imp 4727 4729
all 4730
imp 4702 4731
= 4705 0
imp 4733 1415
* 1511 1249
= 64 4735
imp 4736 89
imp 3376 4737
imp 4738 89
imp 4739 89
all 4740
imp 4741 89
imp 4733 89
imp 4743 3302
imp 3296 4744
imp 4745 89
imp 4742 4746
imp 4747 89
imp 4748 89
imp 4734 4749
imp 4750 89
imp 4751 89
imp 3362 4752
imp 4753 89
imp 4754 89
all 4755
imp 4756 89
imp 4757 1622
all 4758
imp 4604 4759
all 4760
imp 3207 1418
imp 4762 89
imp 4763 89
all 4764
imp 4765 89
imp 1234 3128
imp 3121 4767
imp 4768 89
imp 4766 4769
imp 4770 89
imp 4771 89
imp 1417 4772
imp 4773 89
imp 4774 89
imp 3193 4775
imp 4776 89
+ 2507 1
= 4778 51
imp 4779 89
all 4780
imp 4781 89
imp 4782 1415
v n18
* 5 4784
s 4785
+ 4786 1
= 4787 288
imp 4788 89
all 4789
imp 4790 89
+ 293 4785
= 142 4792
imp 4793 89
all 4794
imp 4795 89
imp 4796 89
imp 4791 4797
imp 4798 89
imp 281 4799
imp 1011 4800
all 4801
all 4802
imp 4803 1046
imp 4804 89
imp 4805 89
imp 262 4806
imp 4807 89
imp 4808 89
all 4809
imp 4810 89
imp 4811 89
all 4812
imp 4813 89
imp 4814 1588
imp 4815 89
imp 4816 89
all 4817
imp 4818 89
= 247 2507
imp 4820 89
all 4821
imp 4822 89
* 2507 1
= 4824 5
imp 4825 89
all 4826
imp 4827 89
imp 4828 89
imp 1553 4829
imp 4823 4830
imp 4831 89
imp 4819 4832
imp 4833 89
imp 4834 89
imp 1572 4835
imp 4836 89
imp 4837 89
imp 4783 4838
imp 4839 89
imp 4840 89
all 4841
imp 4842 89
imp 4843 1622
all 4844
imp 4777 4845
all 4846
all 4847
spec 1628 606 2494
spec 4848 2240 4849
spec 4761 2196 4850
spec 4732 59 4851
= 1379 606
imp 4853 89
imp 2610 4854
imp 4855 89
imp 4856 89
all 4857
imp 4858 89
= 2568 17
imp 4860 89
all 4861
imp 4862 89
imp 4863 89
imp 2618 4864
imp 2566 4865
imp 4866 89
imp 4859 4867
imp 4868 89
imp 4869 89
imp 2596 4870
imp 4871 89
imp 4872 89
imp 2594 4873
imp 4874 89
imp 2697 1509
imp 2793 1509
imp 2506 2721
all 4878
all 4879
imp 4880 2543
imp 4881 89
imp 4882 89
imp 262 4883
imp 4884 89
imp 4885 89
all 4886
imp 4887 89
imp 4888 89
all 4889
imp 4890 89
= 1058 777
imp 4892 89
imp 4891 4893
imp 4894 89
imp 4895 89
all 4896
imp 4897 89
imp 2816 4263
imp 2764 4899
imp 4900 89
imp 4898 4901
imp 4902 89
imp 4903 89
imp 4877 4904
imp 4905 89
imp 4906 89
imp 4876 4907
imp 4908 89
imp 4253 2612
imp 4910 89
imp 4911 89
all 4912
imp 4913 89
imp 4914 2859
imp 4915 89
imp 4916 89
imp 2596 4917
imp 4918 89
imp 4919 89
imp 4239 4920
imp 4921 89
* 1 163
= 4923 2753
imp 4924 89
imp 4689 4925
imp 4926 89
imp 4927 89
all 4928
imp 4929 89
= 2766 163
imp 4931 89
all 4932
imp 4933 89
imp 4934 89
imp 2765 4935
imp 2764 4936
imp 4937 89
imp 4930 4938
imp 4939 89
imp 4940 89
imp 4652 4941
imp 4942 89
imp 4943 89
imp 4651 4944
imp 4945 89
imp 4922 4946
imp 4909 4947
imp 2618 4948
imp 2816 4949
imp 2891 4950
imp 2896 2095
imp 2971 2095
imp 2704 2916
all 4954
all 4955
imp 4956 2741
imp 4957 89
imp 4958 89
imp 262 4959
imp 4960 89
imp 4961 89
all 4962
imp 4963 89
imp 4964 89
all 4965
imp 4966 89
= 1379 810
imp 4968 89
imp 4967 4969
imp 4970 89
imp 4971 89
all 4972
imp 4973 89
= 2944 17
imp 4975 89
all 4976
imp 4977 89
imp 4978 89
imp 2994 4979
imp 2942 4980
imp 4981 89
imp 4974 4982
imp 4983 89
imp 4984 89
imp 4953 4985
imp 4986 89
imp 4987 89
imp 4952 4988
imp 4989 89
imp 2896 1509
imp 2506 2916
all 4992
all 4993
imp 4994 2543
imp 4995 89
imp 4996 89
imp 262 4997
imp 4998 89
imp 4999 89
all 5000
imp 5001 89
imp 5002 89
all 5003
imp 5004 89
imp 5005 2810
imp 5006 89
imp 5007 89
all 5008
imp 5009 89
imp 5010 3037
imp 5011 89
imp 5012 89
imp 4877 5013
imp 5014 89
imp 5015 89
imp 4991 5016
imp 5017 89
= 4728 0
imp 2896 5019
imp 2898 5019
+ 1511 1249
= 184 5022
imp 5023 89
all 5024
imp 5025 89
imp 5026 2916
all 5027
all 5028
s 2202
* 5030 5
s 5031
= 752 5032
imp 5033 89
all 5034
imp 5035 89
* 1 5032
+ 5037 127
= 17 5038
imp 5039 89
all 5040
imp 5041 89
imp 5042 89
imp 5036 5043
imp 5044 89
imp 5045 89
imp 5029 5046
imp 5047 89
imp 5048 89
imp 262 5049
imp 5050 89
imp 5051 89
all 5052
imp 5053 89
imp 5054 89
all 5055
imp 5056 89
= 2239 2931
imp 5058 89
imp 5057 5059
imp 5060 89
imp 5061 89
all 5062
imp 5063 89
= 2944 69
imp 5065 89
all 5066
imp 5067 89
imp 5068 89
imp 2943 5069
imp 2942 5070
imp 5071 89
imp 5064 5072
imp 5073 89
imp 5074 89
imp 5021 5075
imp 5076 89
imp 5077 89
imp 5020 5078
imp 5079 89
imp 5018 5080
imp 4990 5081
imp 2816 5082
imp 2994 5083
imp 3069 5084
all 5085
imp 3074 2595
imp 3150 2595
= 184 2104
imp 5089 89
all 5090
imp 5091 89
imp 5092 3095
all 5093
all 5094
s 1249
* 5096 5
s 5097
= 752 5098
imp 5099 89
all 5100
imp 5101 89
* 1 5098
+ 5103 127
= 17 5104
imp 5105 89
all 5106
imp 5107 89
imp 5108 89
imp 5102 5109
imp 5110 89
imp 5111 89
imp 5095 5112
imp 5113 89
imp 5114 89
imp 262 5115
imp 5116 89
imp 5117 89
all 5118
imp 5119 89
imp 5120 89
all 5121
imp 5122 89
= 1379 1249
imp 5124 89
imp 5123 5125
imp 5126 89
imp 5127 89
all 5128
imp 5129 89
= 3123 17
imp 5131 89
all 5132
imp 5133 89
imp 5134 89
imp 3173 5135
imp 3121 5136
imp 5137 89
imp 5130 5138
imp 5139 89
imp 5140 89
imp 5088 5141
imp 5142 89
imp 5143 89
imp 5087 5144
imp 5145 89
imp 3165 2988
imp 5147 89
imp 5148 89
all 5149
imp 5150 89
imp 2994 3128
imp 3121 5152
imp 5153 89
imp 5151 5154
imp 5155 89
imp 5156 89
imp 2972 5157
imp 5158 89
imp 5159 89
imp 3149 5160
imp 5161 89
+ 599 17
= 5163 0
imp 3074 5164
imp 4703 5164
+ 2104 777
= 184 5167
imp 5168 89
all 5169
imp 5170 89
imp 5171 3095
all 5172
all 5173
+ 1249 599
s 5175
* 5176 5
s 5177
= 752 5178
imp 5179 89
all 5180
imp 5181 89
* 1 5178
+ 5183 127
= 17 5184
imp 5185 89
all 5186
imp 5187 89
imp 5188 89
imp 5182 5189
imp 5190 89
imp 5191 89
imp 5174 5192
imp 5193 89
imp 5194 89
imp 262 5195
imp 5196 89
imp 5197 89
all 5198
imp 5199 89
imp 5200 89
all 5201
imp 5202 89
= 2239 4705
imp 5204 89
imp 5203 5205
imp 5206 89
imp 5207 89
all 5208
imp 5209 89
= 3123 69
imp 5211 89
all 5212
imp 5213 89
imp 5214 89
imp 4713 5215
imp 3121 5216
imp 5217 89
imp 5210 5218
imp 5219 89
imp 5220 89
imp 5166 5221
imp 5222 89
imp 5223 89
imp 5165 5224
imp 5225 89
imp 5162 5226
imp 5146 5227
imp 2994 5228
imp 3173 5229
imp 3250 5230
all 5231
all 5232
= 59 2507
imp 5234 89
all 5235
imp 5236 89
= 1 2104
imp 2065 5238
imp 5237 5239
all 5240
imp 5241 89
imp 3296 5242
imp 5243 89
= 1249 0
imp 5245 89
imp 5245 1350
= 1379 1511
imp 5248 89
imp 3287 5249
imp 5250 89
imp 5251 89
all 5252
imp 5253 89
= 3297 17
imp 5255 89
all 5256
imp 5257 89
imp 5258 89
imp 5246 5259
imp 3296 5260
imp 5261 89
imp 5254 5262
imp 5263 89
imp 5264 89
imp 5247 5265
imp 5266 89
imp 5267 89
imp 3256 5268
imp 5269 89
imp 3337 3167
imp 5271 89
imp 5272 89
all 5273
imp 5274 89
imp 3173 3302
imp 3296 5276
imp 5277 89
imp 5275 5278
imp 5279 89
imp 5280 89
imp 3151 5281
imp 5282 89
imp 5283 89
imp 3323 5284
imp 5285 89
imp 3255 2197
imp 4733 2197
imp 2206 3273
all 5289
all 5290
imp 5291 2227
imp 5292 89
imp 5293 89
imp 262 5294
imp 5295 89
imp 5296 89
all 5297
imp 5298 89
imp 5299 89
all 5300
imp 5301 89
= 2239 4735
imp 5303 89
imp 5302 5304
imp 5305 89
imp 5306 89
all 5307
imp 5308 89
= 3297 69
imp 5310 89
all 5311
imp 5312 89
imp 5313 89
imp 4743 5314
imp 3296 5315
imp 5316 89
imp 5309 5317
imp 5318 89
imp 5319 89
imp 5288 5320
imp 5321 89
imp 5322 89
imp 5287 5323
imp 5324 89
imp 5286 5325
imp 5270 5326
imp 3173 5327
imp 5246 5328
imp 5244 5329
all 5330
all 5331
all 5332
= 59 2705
imp 5334 89
all 5335
imp 5336 89
= 1 2507
imp 2065 5338
imp 5337 5339
all 5340
imp 5341 89
imp 4823 5342
imp 5343 89
= 1511 0
imp 5345 89
imp 4782 1350
imp 5345 1350
imp 1292 4800
all 5349
all 5350
imp 5351 1312
imp 5352 89
imp 5353 89
imp 262 5354
imp 5355 89
imp 5356 89
all 5357
imp 5358 89
imp 5359 89
all 5360
imp 5361 89
= 1379 2104
imp 5363 89
imp 5362 5364
imp 5365 89
imp 5366 89
all 5367
imp 5368 89
= 4824 17
imp 5370 89
all 5371
imp 5372 89
imp 5373 89
imp 5346 5374
imp 4823 5375
imp 5376 89
imp 5369 5377
imp 5378 89
imp 5379 89
imp 5348 5380
imp 5381 89
imp 5382 89
imp 5347 5383
imp 5384 89
imp 4782 1233
imp 1180 4800
all 5387
all 5388
imp 5389 1367
imp 5390 89
imp 5391 89
imp 262 5392
imp 5393 89
imp 5394 89
all 5395
imp 5396 89
imp 5397 89
all 5398
imp 5399 89
imp 5400 1588
imp 5401 89
imp 5402 89
all 5403
imp 5404 89
imp 5405 4832
imp 5406 89
imp 5407 89
imp 2160 5408
imp 5409 89
imp 5410 89
imp 5386 5411
imp 5412 89
imp 4782 2197
* 1511 142
= 5415 0
imp 5416 2197
imp 2206 4800
all 5418
all 5419
imp 5420 2227
imp 5421 89
imp 5422 89
imp 262 5423
imp 5424 89
imp 5425 89
all 5426
imp 5427 89
imp 5428 89
all 5429
imp 5430 89
* 2104 282
= 2239 5432
imp 5433 89
imp 5431 5434
imp 5435 89
imp 5436 89
all 5437
imp 5438 89
imp 5416 89
= 4824 69
imp 5441 89
all 5442
imp 5443 89
imp 5444 89
imp 5440 5445
imp 4823 5446
imp 5447 89
imp 5439 5448
imp 5449 89
imp 5450 89
imp 5417 5451
imp 5452 89
imp 5453 89
imp 5414 5454
imp 5455 89
imp 5413 5456
imp 5385 5457
imp 1553 5458
imp 5346 5459
imp 5344 5460
all 5461
all 5462
all 5463
all 5464
= 247 2705
imp 5466 89
all 5467
imp 5468 89
= 59 2900
imp 5470 89
all 5471
imp 5472 89
= 1 2705
imp 2065 5474
imp 5473 5475
all 5476
imp 5477 89
imp 5469 5478
imp 5479 89
+ 2705 1
= 5481 51
imp 5482 89
all 5483
imp 5484 89
imp 5485 1350
v n19
* 5 5487
s 5488
+ 5489 1
= 5490 288
imp 5491 89
all 5492
imp 5493 89
+ 293 5488
= 142 5495
imp 5496 89
all 5497
imp 5498 89
imp 5499 89
imp 5494 5500
imp 5501 89
imp 281 5502
imp 1292 5503
all 5504
all 5505
imp 5506 1312
imp 5507 89
imp 5508 89
imp 262 5509
imp 5510 89
imp 5511 89
all 5512
imp 5513 89
imp 5514 89
all 5515
imp 5516 89
imp 5517 2136
imp 5518 89
imp 5519 89
all 5520
imp 5521 89
* 2705 1
= 5523 17
imp 5524 89
all 5525
imp 5526 89
imp 5527 89
imp 2096 5528
imp 5469 5529
imp 5530 89
imp 5522 5531
imp 5532 89
imp 5533 89
imp 2103 5534
imp 5535 89
imp 5536 89
imp 5486 5537
imp 5538 89
imp 5485 1233
imp 1180 5503
all 5541
all 5542
imp 5543 1367
imp 5544 89
imp 5545 89
imp 262 5546
imp 5547 89
imp 5548 89
all 5549
imp 5550 89
imp 5551 89
all 5552
imp 5553 89
imp 5554 1588
imp 5555 89
imp 5556 89
all 5557
imp 5558 89
= 5523 5
imp 5560 89
all 5561
imp 5562 89
imp 5563 89
imp 1553 5564
imp 5469 5565
imp 5566 89
imp 5559 5567
imp 5568 89
imp 5569 89
imp 2160 5570
imp 5571 89
imp 5572 89
imp 5540 5573
imp 5574 89
imp 5485 2197
imp 2206 5503
all 5577
all 5578
imp 5579 2227
imp 5580 89
imp 5581 89
imp 262 5582
imp 5583 89
imp 5584 89
all 5585
imp 5586 89
imp 5587 89
all 5588
imp 5589 89
imp 5590 2242
imp 5591 89
imp 5592 89
all 5593
imp 5594 89
= 5523 69
imp 5596 89
all 5597
imp 5598 89
imp 5599 89
imp 2248 5600
imp 5469 5601
imp 5602 89
imp 5595 5603
imp 5604 89
imp 5605 89
imp 2201 5606
imp 5607 89
imp 5608 89
imp 5576 5609
imp 5610 89
imp 5575 5611
imp 5539 5612
imp 1553 5613
imp 2096 5614
imp 5480 5615
all 5616
all 5617
all 5618
all 5619
all 5620
spec 2275 606 2494
spec 5621 599 5622
spec 5465 282 5623
spec 5333 127 5624
spec 5233 17 5625
spec 5086 5 5626
spec 4951 1 5627
mp 2692 5628 2494
mp 2618 5629 2494
mp 2096 5630 2494
mp 4875 5631 2494
mp 4587 5632 2494
mp 4649 4852 5633
spec 4610 142 5634
mp 2785 5635 2494
mp 4590 2494 5636
intro 5637
gen 5638
mp 4589 2494 5639
intro 5640
dne 5641
mp 4574 2494 5642
intro 5643
gen 5644
mp 2320 2494 5645
intro 5646
dne 5647
intro 5648
intro 5649
intro 5650
gen 5651
gen 5652
gen 5653
intro 5654
intro 5655
intro 5656
gen 5657
gen 5658
gen 5659
mp 2365 4573 5660
intro 5661
imp 2499 4650
imp 2501 4650
imp 4657 2523
all 5665
all 5666
imp 5667 4678
imp 5668 89
imp 5669 89
imp 262 5670
imp 5671 89
imp 5672 89
all 5673
imp 5674 89
imp 5675 89
all 5676
imp 5677 89
* 1 436
= 5679 2555
imp 5680 89
imp 5678 5681
imp 5682 89
imp 5683 89
all 5684
imp 5685 89
= 2568 436
imp 5687 89
all 5688
imp 5689 89
imp 5690 89
imp 2567 5691
imp 2566 5692
imp 5693 89
imp 5686 5694
imp 5695 89
imp 5696 89
imp 5664 5697
imp 5698 89
imp 5699 89
imp 5663 5700
imp 5701 89
imp 2610 2136
imp 5703 89
imp 5704 89
all 5705
imp 5706 89
imp 2096 4864
imp 2566 5708
imp 5709 89
imp 5707 5710
imp 5711 89
imp 5712 89
imp 2103 5713
imp 5714 89
imp 5715 89
imp 2594 5716
imp 5717 89
imp 2697 5019
imp 2699 5019
imp 5026 2721
all 5721
all 5722
imp 5723 5046
imp 5724 89
imp 5725 89
imp 262 5726
imp 5727 89
imp 5728 89
all 5729
imp 5730 89
imp 5731 89
all 5732
imp 5733 89
* 1 1870
= 5735 2753
imp 5736 89
imp 5734 5737
imp 5738 89
imp 5739 89
all 5740
imp 5741 89
= 2766 1870
imp 5743 89
all 5744
imp 5745 89
imp 5746 89
imp 2765 5747
imp 2764 5748
imp 5749 89
imp 5742 5750
imp 5751 89
imp 5752 89
imp 5720 5753
imp 5754 89
imp 5755 89
imp 5719 5756
imp 5757 89
= 247 51
imp 5759 89
all 5760
imp 5761 89
spec 196 51 2494
= 2892 5
imp 5764 89
all 5765
imp 5766 89
= 247 5
imp 5768 89
all 5769
imp 5770 89
imp 5767 5771
imp 2942 5772
imp 123 5771
imp 2413 5774
all 5775
spec 140 246 2494
spec 5776 777 5777
spec 5773 51 5778
mp 2764 2494 2494
intro 5780
intro 5781
mp 2890 2494 5782
intro 5783
dne 5784
mp 2764 5779 5785
mp 2697 5786 2494
mp 5762 5763 5787
intro 5788
dne 5789
intro 5790
mp 5719 2494 5791
= 0 2555
= 319 2753
imp 5794 89
all 5795
imp 5796 89
imp 332 4027
spec 204 0 2494
spec 5798 2555 5799
= 319 606
imp 5801 89
all 5802
imp 5803 89
= 319 777
imp 5805 89
all 5806
imp 5807 89
= 319 810
imp 5809 89
all 5810
imp 5811 89
* 810 5
= 319 5813
imp 5814 89
all 5815
imp 5816 89
imp 332 5817
imp 5812 5818
spec 339 606 2494
spec 5819 599 5820
= 0 606
imp 5822 89
= 2 777
imp 5824 89
all 5825
imp 5826 89
spec 4029 606 4030
spec 112 606 2494
mp 5827 5828 5829
subst 206 0 606 2494 4035
mp 2793 2494 5831
intro 5832
mp 5823 5830 5833
mp 5808 5821 5834
= 0 599
imp 5836 89
= 2 606
imp 5838 89
all 5839
imp 5840 89
spec 4029 599 4030
spec 112 599 2494
mp 5841 5842 5843
subst 206 0 599 2494 4035
mp 2595 2494 5845
intro 5846
mp 5837 5844 5847
mp 5804 5835 5848
mp 5797 5800 5849
= 1 2753
refl 2555
law 5852
subst 5851 2555 0 2494 5853
mp 5793 5850 5854
intro 5855
mp 2699 5856 2494
intro 5857
dne 5858
intro 5859
mp 5720 2494 5860
s 1870
+ 5862 1
= 5863 4664
imp 5864 89
all 5865
imp 5866 89
+ 4669 1870
= 17 5868
imp 5869 89
all 5870
imp 5871 89
imp 5872 89
imp 5867 5873
imp 5874 89
imp 5875 89
imp 5667 5876
imp 5877 89
imp 5878 89
imp 262 5879
imp 5880 89
imp 5881 89
all 5882
imp 5883 89
imp 5884 89
all 5885
imp 5886 89
* 59 436
= 5888 2555
imp 5889 89
imp 5887 5890
imp 5891 89
spec 5740 59 2494
= 1140 5032
imp 5894 89
all 5895
imp 5896 89
+ 5037 1138
= 17 5898
imp 5899 89
all 5900
imp 5901 89
imp 5902 89
imp 5897 5903
imp 5904 89
imp 5905 89
imp 5723 5906
imp 5907 89
imp 5908 89
imp 262 5909
imp 5910 89
imp 5911 89
all 5912
imp 5913 89
imp 5914 89
all 5915
imp 5916 89
imp 4891 5917
imp 770 2916
all 5919
all 5920
imp 5921 864
imp 5922 89
imp 5923 89
imp 262 5924
imp 5925 89
imp 5926 89
all 5927
imp 5928 89
imp 5929 89
all 5930
imp 5931 89
+ 2104 599
= 184 5933
imp 5934 89
all 5935
imp 5936 89
imp 5937 2916
all 5938
all 5939
* 599 127
s 5941
+ 5942 1
+ 1249 142
s 5944
* 5945 5
s 5946
= 5943 5947
imp 5948 89
all 5949
imp 5950 89
* 1 5947
+ 5952 5941
= 17 5953
imp 5954 89
all 5955
imp 5956 89
imp 5957 89
imp 5951 5958
imp 5959 89
imp 5960 89
imp 5940 5961
imp 5962 89
imp 5963 89
imp 262 5964
imp 5965 89
imp 5966 89
all 5967
imp 5968 89
imp 5969 89
all 5970
imp 5971 89
imp 5932 5972
all 5973
= 649 2529
imp 5975 89
all 5976
imp 5977 89
+ 2534 142
= 17 5979
imp 5980 89
all 5981
imp 5982 89
imp 5983 89
imp 5978 5984
imp 5985 89
imp 5986 89
imp 2526 5987
imp 5988 89
imp 5989 89
imp 262 5990
imp 5991 89
imp 5992 89
all 5993
imp 5994 89
imp 5995 89
all 5996
imp 5997 89
imp 770 3095
all 5999
all 6000
imp 6001 864
imp 6002 89
imp 6003 89
imp 262 6004
imp 6005 89
imp 6006 89
all 6007
imp 6008 89
imp 6009 89
all 6010
imp 6011 89
+ 2507 599
= 184 6013
imp 6014 89
all 6015
imp 6016 89
imp 6017 3095
all 6018
all 6019
+ 1511 142
s 6021
* 6022 5
s 6023
= 1140 6024
imp 6025 89
all 6026
imp 6027 89
* 1 6024
+ 6029 1138
= 17 6030
imp 6031 89
all 6032
imp 6033 89
imp 6034 89
imp 6028 6035
imp 6036 89
imp 6037 89
imp 6020 6038
imp 6039 89
imp 6040 89
imp 262 6041
imp 6042 89
imp 6043 89
all 6044
imp 6045 89
imp 6046 89
all 6047
imp 6048 89
imp 6012 6049
all 6050
all 6051
imp 2752 6052
imp 770 3273
all 6054
all 6055
imp 6056 864
imp 6057 89
imp 6058 89
imp 262 6059
imp 6060 89
imp 6061 89
all 6062
imp 6063 89
imp 6064 89
all 6065
imp 6066 89
imp 1134 3273
all 6068
all 6069
imp 6070 1158
imp 6071 89
imp 6072 89
imp 262 6073
imp 6074 89
imp 6075 89
all 6076
imp 6077 89
imp 6078 89
all 6079
imp 6080 89
imp 6067 6081
all 6082
all 6083
imp 5932 6084
all 6085
spec 1175 777 2494
spec 6086 282 6087
spec 6053 5 6088
mp 5998 6089 2494
spec 5974 142 6090
spec 5918 1 6091
mp 2610 6092 2494
mp 5887 2494 6093
* 69 1870
= 6095 1
* 5 127
* 6097 1379
* 1993 6097
= 6099 1
* 606 1379
* 777 6097
= 6102 2568
refl 6101
law 6104
subst 6103 1379 599 2494 6105
* 1 6097
= 6099 6107
refl 6098
law 6109
subst 6108 6097 606 2494 6110
subst 6100 6101 2555 6106 6111
* 5 1998
* 1 6113
= 1 6099
* 1 1998
* 5 6116
* 127 142
* 5 6118
* 17 6119
= 6120 1
* 64 1998
* 5 17
* 6123 1
* 5 70
= 6124 6125
spec 86 1 2494
spec 85 5 6127
spec 6126 1998 6128
* 59 1998
* 69 6118
* 1 6118
= 6131 6132
= 70 1379
spec 66 5 2494
spec 6134 1 6135
refl 6130
law 6137
subst 6133 59 64 6136 6138
= 1 6131
* 163 1
* 127 59
= 6141 6142
all 6143
spec 86 5 2494
spec 6144 1 6145
spec 84 1998 6146
subst 6140 6130 6117 6147 6138
subst 6121 6130 6122 6139 6148
subst 6121 6122 6114 6129 6149
* 127 1379
* 5 6151
* 142 6097
* 17 6153
= 6154 70
= 6153 1
* 5 1870
= 6157 59
= 1428 3745
spec 66 127 2494
spec 6159 17 6160
refl 5679
law 6162
subst 6158 436 1998 6161 6163
* 1058 17
* 5 142
* 6166 1
* 5 1428
= 6167 6168
spec 85 127 6127
spec 6169 17 6170
* 341 17
* 1776 127
= 6173 1058
spec 6159 1 6160
refl 6172
law 6176
subst 6174 341 1058 6175 6177
= 1 6173
* 1776 1
* 142 59
= 6180 6181
* 1744 1
* 282 59
= 6183 6184
all 6185
spec 86 127 2494
spec 6186 1 6187
spec 6182 17 6188
subst 6179 6172 6151 6189 6177
subst 6156 6172 6165 6178 6190
subst 6156 6165 5679 6171 6191
subst 6156 5679 6116 6164 6192
refl 6152
law 6194
subst 6155 6151 6116 6193 6195
* 1993 1
* 17 1428
= 6197 6198
spec 6144 127 6145
spec 6199 1379 6200
subst 6100 6152 6117 6196 6201
subst 6100 6117 6114 6150 6202
subst 6115 6098 6114 6203 6110
* 64 436
* 6123 1870
= 6206 6124
refl 6205
law 6208
subst 6207 436 1998 6161 6209
= 6095 5735
refl 5888
law 6212
subst 6211 59 64 6136 6213
subst 6096 6205 6122 6210 6214
subst 6096 6122 6114 6129 6215
subst 6096 6114 6098 6204 6216
subst 6096 6098 2555 6112 6217
mp 5889 6094 6218
intro 6219
mp 5892 5893 6220
intro 6221
mp 5742 2494 6222
= 2766 142
imp 6224 89
all 6225
imp 6226 89
imp 6227 89
= 2944 282
imp 6229 89
all 6230
imp 6231 89
imp 6232 89
= 2944 1744
imp 6234 89
all 6235
imp 6236 89
imp 6237 89
imp 2949 6238
imp 6233 6239
imp 3069 6240
imp 3128 5215
imp 5135 6242
imp 3250 6243
all 6244
spec 2078 777 2494
spec 6245 127 6246
spec 6241 17 6247
mp 2891 6248 2494
imp 2793 2095
= 3745 777
imp 6251 89
imp 2752 6252
imp 6253 89
imp 6254 89
all 6255
imp 6256 89
imp 2816 6228
imp 2764 6258
imp 6259 89
imp 6257 6260
imp 6261 89
imp 6262 89
imp 6250 6263
imp 6264 89
imp 6265 89
imp 2698 6266
imp 6267 89
imp 2896 2595
imp 2971 2595
imp 5092 2916
all 6271
all 6272
imp 6273 5112
imp 6274 89
imp 6275 89
imp 262 6276
imp 6277 89
imp 6278 89
all 6279
imp 6280 89
imp 6281 89
all 6282
imp 6283 89
imp 6284 2988
imp 6285 89
imp 6286 89
all 6287
imp 6288 89
imp 6289 2997
imp 6290 89
imp 6291 89
imp 6270 6292
imp 6293 89
imp 6294 89
imp 6269 6295
imp 6296 89
imp 6297 2996
imp 3150 1415
imp 3207 3167
imp 6300 89
imp 6301 89
all 6302
imp 6303 89
imp 6304 3176
imp 6305 89
imp 6306 89
imp 6299 6307
imp 6308 89
imp 6309 89
imp 3193 6310
imp 6311 89
imp 6312 3175
all 6313
imp 3376 1418
imp 6315 89
imp 6316 89
all 6317
imp 6318 89
imp 1234 3302
imp 3296 6320
imp 6321 89
imp 6319 6322
imp 6323 89
imp 6324 89
imp 1417 6325
imp 6326 89
imp 6327 89
imp 3362 6328
imp 6329 89
imp 6330 6321
all 6331
all 6332
spec 1454 777 2494
spec 6333 606 6334
spec 6314 282 6335
spec 6298 127 6336
mp 6268 6337 2494
mp 2764 6338 5785
mp 2816 6339 2494
mp 6228 6249 6340
imp 2595 1509
imp 4891 4199
imp 6343 89
imp 6344 89
all 6345
imp 6346 89
imp 2618 4263
imp 2764 6348
imp 6349 89
imp 6347 6350
imp 6351 89
imp 6352 89
imp 6342 6353
imp 6354 89
imp 6355 89
imp 4876 6356
imp 6357 89
imp 4967 2810
imp 6359 89
imp 6360 89
all 6361
imp 6362 89
imp 6363 3037
imp 6364 89
imp 6365 89
imp 6250 6366
imp 6367 89
imp 6368 89
imp 4952 6369
imp 6370 89
imp 6371 3036
imp 2971 1415
imp 3207 2988
imp 6374 89
imp 6375 89
all 6376
imp 6377 89
imp 6378 5154
imp 6379 89
imp 6380 89
imp 6373 6381
imp 6382 89
imp 6383 89
imp 3193 6384
imp 6385 89
imp 6386 5153
all 6387
spec 6333 599 6334
spec 6388 142 6389
spec 6372 17 6390
mp 6358 6391 2494
mp 2764 6392 5785
mp 2618 6393 2494
mp 4263 6341 6394
intro 6395
intro 6396
mp 5749 6223 6397
intro 6398
mp 5752 5861 6399
intro 6400
mp 5755 5792 6401
intro 6402
intro 6403
mp 2135 2494 2494
intro 6405
intro 6406
mp 5703 2494 6407
intro 6408
dne 6409
mp 2135 6404 6410
intro 6411
mp 2610 2494 2494
intro 6413
intro 6414
mp 5703 2494 6415
intro 6416
dne 6417
mp 2610 6412 6418
intro 6419
mp 5704 6420 2494
mp 5758 2494 6421
intro 6422
gen 6423
mp 5706 2494 6424
intro 6425
dne 6426
intro 6427
mp 5709 2494 2494
intro 6429
intro 6430
mp 5711 2494 6431
intro 6432
dne 6433
mp 5709 6428 6434
intro 6435
mp 5707 2494 2494
intro 6437
intro 6438
mp 5711 2494 6439
intro 6440
dne 6441
mp 5707 6436 6442
intro 6443
mp 5712 2494 2494
intro 6445
intro 6446
mp 5714 2494 6447
intro 6448
dne 6449
mp 5712 6444 6450
intro 6451
mp 2103 2494 2494
intro 6453
intro 6454
mp 5714 2494 6455
intro 6456
dne 6457
mp 2103 6452 6458
intro 6459
mp 5715 2494 2494
intro 6461
intro 6462
mp 5717 2494 6463
intro 6464
dne 6465
mp 5715 6460 6466
intro 6467
mp 2594 2494 2494
intro 6469
intro 6470
mp 5717 2494 6471
intro 6472
dne 6473
mp 2594 6468 6474
intro 6475
mp 5718 6476 2494
intro 6477
mp 2137 2494 6407
intro 6479
dne 6480
mp 2135 6478 6481
intro 6482
mp 2134 2494 2494
intro 6484
intro 6485
mp 2137 2494 6486
intro 6487
dne 6488
mp 2134 6483 6489
intro 6490
mp 2138 6491 2494
mp 5702 2494 6492
intro 6493
gen 6494
mp 2140 2494 6495
intro 6496
dne 6497
intro 6498
mp 2149 2494 2494
intro 6500
intro 6501
mp 2151 2494 6502
intro 6503
dne 6504
mp 2149 6499 6505
intro 6506
mp 2141 2494 2494
intro 6508
intro 6509
mp 2151 2494 6510
intro 6511
dne 6512
mp 2141 6507 6513
intro 6514
mp 2152 2494 2494
intro 6516
intro 6517
mp 2154 2494 6518
intro 6519
dne 6520
mp 2152 6515 6521
intro 6522
mp 2154 2494 6455
intro 6524
dne 6525
mp 2103 6523 6526
intro 6527
mp 2155 2494 2494
intro 6529
intro 6530
mp 2157 2494 6531
intro 6532
dne 6533
mp 2155 6528 6534
intro 6535
mp 2102 2494 2494
intro 6537
intro 6538
mp 2157 2494 6539
intro 6540
dne 6541
mp 2102 6536 6542
intro 6543
mp 2158 6544 2494
intro 6545
intro 6546
intro 6547
intro 6548
intro 6549
gen 6550
gen 6551
gen 6552
gen 6553
gen 6554
gen 6555
gen 6556
mp 2276 5662 6557
intro 6558
imp 349 931
imp 931 349
imp 6561 89
imp 6560 6562
imp 584 2037
all 6564
imp 371 3507
all 6566
= 59 161
imp 6568 89
all 6569
imp 6570 89
imp 6571 371
imp 371 6571
imp 6573 89
imp 6572 6574
imp 6575 89
imp 6567 6576
all 6577
spec 2063 5 2494
spec 6578 1 6579
spec 2061 17 6580
imp 2065 3512
imp 455 6582
all 6583
imp 6584 89
imp 1427 6585
mp 6584 2494 2494
intro 6587
intro 6588
mp 6586 2494 6589
intro 6590
dne 6591
spec 6583 1 6592
mp 584 6593 2494
mp 2065 6594 2494
subst 584 1 127 6595 2494
mp 1802 2494 6596
intro 6597
dne 6598
intro 6599
intro 6600
gen 6601
mp 6565 6581 6602
mp 6560 2494 2494
intro 6604
intro 6605
mp 6563 6603 6606
intro 6607
dne 6608
mp 349 6609 2494
mp 931 2494 6610
intro 6611
intro 6612
intro 6613
intro 6614
gen 6615
gen 6616
gen 6617
mp 2079 6559 6618
intro 6619
imp 2002 371
imp 371 2002
imp 6622 89
imp 6621 6623
= 59 6118
imp 6625 89
all 6626
imp 6627 89
imp 6628 503
imp 503 6628
imp 6630 89
imp 6629 6631
imp 6632 89
imp 6567 6633
imp 6571 584
imp 584 6571
imp 6636 89
imp 6635 6637
imp 6638 89
imp 2039 6639
all 6640
spec 2051 5 2494
spec 6641 17 6642
spec 6634 1 6643
mp 2055 6644 2494
mp 6621 2494 2494
intro 6646
intro 6647
mp 6624 6645 6648
intro 6649
dne 6650
= 341 1058
spec 66 17 2494
spec 6652 5 6653
subst 927 69 6123 6654 2494
mp 2002 6651 6655
intro 6656
mp 2056 2494 6657
= 1 436
refl 69
law 6660
subst 6659 69 6123 6654 6661
= 70 127
imp 6663 89
all 6664
imp 6665 89
= 70 163
imp 6667 89
all 6668
imp 6669 89
imp 6666 6670
spec 352 1 2494
spec 351 5 6672
spec 6671 17 6673
mp 371 6674 2494
subst 927 6123 69 6662 6675
intro 6676
mp 2057 6658 6677
intro 6678
intro 6679
gen 6680
gen 6681
gen 6682
mp 2064 6620 6683
intro 6684
* 17 51
spec 53 17 2494
= 59 163
imp 6688 89
all 6689
imp 6690 89
imp 503 2024
imp 371 6692
all 6693
imp 6694 89
imp 2020 6695
imp 6696 89
imp 6697 89
imp 97 6698
imp 6699 89
= 55 127
imp 6701 89
all 6702
imp 6703 89
imp 584 2024
imp 503 6705
all 6706
imp 6707 89
imp 6704 6708
imp 6709 89
imp 6710 89
imp 2020 6711
imp 6712 89
= 59 1870
imp 6714 89
all 6715
imp 6716 89
* 142 51
= 59 6718
imp 6719 89
all 6720
imp 6721 89
imp 6717 6722
imp 6571 6723
imp 6713 6724
= 55 142
imp 6726 89
all 6727
imp 6728 89
imp 455 2024
imp 584 6730
all 6731
imp 6732 89
imp 6729 6733
imp 6734 89
imp 6735 89
imp 6704 6736
imp 6737 89
= 59 6686
imp 6739 89
all 6740
imp 6741 89
imp 1997 6742
imp 2002 6743
imp 6738 6744
all 6745
imp 1978 584
imp 455 6747
all 6748
imp 6749 89
imp 1970 6750
imp 6751 89
imp 6752 89
imp 1974 6753
imp 6754 89
imp 1992 2002
imp 1997 6756
imp 6755 6757
all 6758
all 6759
spec 2009 1 2494
spec 2008 5 6761
spec 6760 51 6762
spec 6746 17 6763
spec 6725 1 6764
spec 2035 1 2494
spec 2034 5 6766
mp 2039 6767 2494
mp 6700 6765 6768
= 1379 70
spec 6689 17 2494
spec 6652 1 6653
subst 4057 70 1379 6772 4054
mp 6770 6771 6773
intro 6774
mp 6691 6769 6775
mp 2043 6776 2494
subst 927 6686 17 6687 6777
intro 6778
mp 2044 2494 6779
= 70 142
imp 6781 89
all 6782
imp 6783 89
= 70 1776
imp 6785 89
all 6786
imp 6787 89
imp 6784 6788
spec 351 17 6672
spec 6789 5 6790
mp 503 6791 2494
intro 6792
mp 2045 6780 6793
intro 6794
intro 6795
gen 6796
gen 6797
gen 6798
mp 2052 6685 6799
intro 6800
spec 97 5 2494
mp 2020 2494 6802
mp 97 2494 3908
spec 2012 1 2494
spec 2011 51 6805
spec 6564 1 2494
mp 503 6807 2494
mp 371 6808 2494
mp 980 6806 6809
intro 6810
intro 6811
gen 6812
mp 2027 6804 6813
intro 6814
mp 2030 6803 6815
intro 6816
intro 6817
gen 6818
gen 6819
mp 2036 6801 6820
intro 6821
spec 92 5 2494
subst 931 5 1 2494 6823
intro 6824
gen 6825
gen 6826
mp 2013 6822 6827
intro 6828
* 127 599
= 59 6830
imp 6831 89
all 6832
imp 6833 89
= 59 884
imp 6835 89
all 6836
imp 6837 89
* 142 606
= 59 6839
imp 6840 89
all 6841
imp 6842 89
* 142 599
= 59 6844
imp 6845 89
all 6846
imp 6847 89
imp 6848 371
imp 6843 6849
all 6850
imp 6851 89
imp 6838 6852
imp 6853 89
imp 6854 89
imp 6834 6855
imp 6856 89
imp 6857 89
all 6858
* 282 777
= 59 6860
imp 6861 89
all 6862
imp 6863 89
imp 6864 1696
all 6865
imp 6866 89
imp 371 6867
imp 6868 89
imp 6869 89
imp 6843 6870
imp 6871 89
imp 6872 89
all 6873
imp 6874 89
spec 1961 6166 2494
spec 6875 6097 6876
= 70 6118
imp 6878 89
all 6879
imp 6880 89
= 341 884
imp 6882 89
all 6883
imp 6884 89
= 341 6830
imp 6886 89
all 6887
imp 6888 89
mp 6854 2494 2494
intro 6890
intro 6891
mp 6856 2494 6892
intro 6893
dne 6894
mp 6851 2494 2494
intro 6896
intro 6897
mp 6853 6895 6898
intro 6899
dne 6900
spec 6850 17 6901
= 1988 1988
spec 6887 282 2494
refl 1988
law 6905
mp 6903 6904 6906
intro 6907
mp 6889 6902 6908
= 1993 1993
spec 6883 142 2494
refl 1993
law 6912
mp 6910 6911 6913
intro 6914
mp 6885 6909 6915
* 142 282
= 341 6917
imp 6918 89
all 6919
imp 6920 89
= 70 6917
imp 6922 89
all 6923
imp 6924 89
imp 931 1432
imp 1802 6926
imp 927 1287
imp 1391 6928
all 6929
spec 935 17 2494
spec 6930 5 6931
spec 6927 6118 6932
= 341 6844
imp 6934 89
all 6935
imp 6936 89
= 341 6839
imp 6938 89
all 6939
imp 6940 89
* 282 606
= 59 6942
imp 6943 89
all 6944
imp 6945 89
imp 6946 503
imp 6864 6947
= 70 6844
imp 6949 89
all 6950
imp 6951 89
all 6948
imp 6953 89
imp 6952 6954
= 70 6839
imp 6956 89
all 6957
imp 6958 89
imp 6955 89
imp 6960 89
imp 6959 6961
mp 6960 2494 2494
intro 6963
intro 6964
mp 6962 2494 6965
intro 6966
dne 6967
mp 6953 2494 2494
intro 6969
intro 6970
mp 6955 6968 6971
intro 6972
dne 6973
spec 6948 17 6974
mp 6941 6975 2494
mp 6937 6976 2494
mp 345 6933 6977
* 282 599
= 59 6979
imp 6980 89
all 6981
imp 6982 89
* 282 17
* 6984 1
= 6985 1744
imp 6986 89
all 6987
imp 6988 89
imp 927 6989
* 599 17
* 6991 1
* 599 5
= 6992 6993
imp 6994 89
all 6995
imp 6996 89
imp 927 6997
all 6998
spec 1965 127 2494
spec 6999 1 7000
spec 6990 142 7001
imp 2369 1978
imp 2087 7003
= 1283 599
imp 7005 89
all 7006
imp 7007 89
all 7004
imp 7009 89
imp 7008 7010
= 1283 606
imp 7012 89
all 7013
imp 7014 89
imp 7011 89
imp 7016 89
imp 7015 7017
mp 7016 2494 2494
intro 7019
intro 7020
mp 7018 2494 7021
intro 7022
dne 7023
mp 7009 2494 2494
intro 7025
intro 7026
mp 7011 7024 7027
intro 7028
dne 7029
spec 7004 1 7030
= 6180 6839
imp 7032 89
all 7033
imp 7034 89
imp 6989 927
imp 1553 7036
imp 6997 927
imp 2096 7038
all 7039
spec 1243 127 2494
spec 7040 1 7041
spec 7037 599 7042
mp 1387 7043 2494
= 1 1776
refl 341
law 7046
subst 7045 341 5 2494 7047
mp 6959 2494 2494
intro 7049
intro 7050
mp 6962 2494 7051
intro 7052
dne 7053
subst 6864 5 341 7048 7054
mp 7035 7044 7055
mp 2369 7031 7056
= 6180 6844
imp 7058 89
all 7059
imp 7060 89
spec 7037 282 7042
mp 1387 7062 2494
mp 6952 2494 2494
intro 7064
intro 7065
mp 6955 6968 7066
intro 7067
dne 7068
subst 6946 5 341 7048 7069
mp 7061 7063 7070
mp 1978 7057 7071
mp 455 7002 7072
subst 6983 341 5 2494 7073
mp 6925 6978 7074
mp 6921 2494 7075
intro 7076
gen 7077
mp 930 6916 7078
intro 7079
dne 7080
mp 6881 2494 7081
intro 7082
gen 7083
mp 6859 6877 7084
intro 7085
dne 7086
mp 2002 2494 7087
intro 7088
= 1 1998
= 1058 0
spec 49 17 2494
subst 7091 0 5 3932 7092
refl 6123
law 7094
subst 7090 6123 0 7093 7095
spec 102 1 2494
subst 927 0 6123 7096 7097
mp 2002 2494 7098
intro 7099
mp 2277 7089 7100
intro 7101
dne 7102
intro 7103
intro 7104
intro 7105
gen 7106
gen 7107
gen 7108
gen 7109
gen 7110
mp 2010 6829 7111
intro 7112
* 1870 1
= 7114 161
imp 7115 89
all 7116
imp 7117 89
spec 7116 1 2494
* 1870 5
= 7120 1
* 127 70
* 142 163
= 7123 1428
refl 7122
law 7125
subst 7124 70 5 2494 7126
= 1 7123
= 7123 1
subst 7124 70 1379 6772 7126
subst 7129 6151 6116 6193 7130
subst 7128 7122 6116 7131 7126
* 1998 1
* 6118 5
= 7134 1
* 17 1058
* 127 6166
= 7137 1
* 1379 127
* 6097 1
* 5 341
= 7140 7141
spec 85 17 6127
spec 7142 127 7143
* 70 127
* 163 142
= 7146 3745
refl 7145
law 7148
subst 7147 70 1379 6772 7149
= 1 7146
all 6182
spec 86 17 2494
spec 7152 1 7153
spec 6143 127 7154
subst 7151 7145 7136 7155 7149
subst 7138 7145 7139 7150 7156
subst 7138 7139 6116 7144 7157
* 17 341
* 127 1776
= 7160 341
refl 7159
law 7162
subst 7161 341 1058 6175 7163
* 6118 1
* 127 1428
= 7165 7166
spec 7152 127 7153
spec 7167 1 7168
subst 7135 7159 7136 7164 7169
subst 7135 7136 6116 7158 7170
= 7120 64
refl 1235
law 7173
subst 7172 436 1998 6161 7174
subst 7121 7133 6116 7171 7175
subst 7121 6116 7122 7132 7176
subst 7121 7122 163 7127 7177
mp 1236 7119 7178
intro 7179
mp 7118 2494 7180
intro 7181
gen 7182
mp 926 2494 7183
intro 7184
dne 7185
intro 7186
gen 7187
gen 7188
gen 7189
mp 1966 7113 7190
intro 7191
= 25 17
imp 7193 89
all 7194
imp 7195 89
= 128 127
imp 7197 89
all 7198
imp 7199 89
imp 455 1696
all 7201
imp 7202 89
imp 371 7203
imp 7204 89
imp 7205 89
imp 584 7206
imp 7207 89
imp 7208 89
all 7209
imp 7210 89
imp 7200 7211
= 25 142
imp 7213 89
all 7214
imp 7215 89
imp 7216 1956
all 7217
spec 1959 5 2494
spec 7218 5 7219
spec 7212 1 7220
spec 107 5 2494
mp 7196 7221 7222
gen 7223
gen 7224
mp 1962 7192 7225
intro 7226
= 25 386
imp 7228 89
all 7229
imp 7230 89
imp 7231 1956
all 7232
all 7233
imp 1959 7234
all 7235
= 25 0
imp 7237 89
all 7238
imp 7239 89
imp 7240 1956
all 7241
all 7242
ind 1959
imp 503 1635
all 7245
imp 7246 89
imp 92 7247
imp 7248 89
imp 7249 89
imp 371 7250
imp 7251 89
spec 1954 1 2494
= 70 17
imp 7254 89
all 7255
imp 7256 89
imp 503 503
imp 371 7258
all 7259
imp 7260 89
imp 7257 7261
imp 7262 89
imp 7263 89
imp 927 7264
imp 7265 89
spec 1633 5 2494
mp 7240 7267 2494
subst 1622 5 0 7268 3522
spec 1643 1 2494
subst 7266 0 5 7269 7270
mp 7252 7253 7271
intro 7272
intro 7273
gen 7274
gen 7275
mp 7243 7244 7276
imp 1233 3525
= 1661 17
imp 7279 89
all 7280
imp 7281 89
imp 7282 89
imp 510 7283
imp 7284 89
imp 580 7285
imp 7286 89
imp 7278 7287
imp 7288 89
imp 7289 89
all 7290
spec 1694 1 2494
spec 1693 5 7292
imp 1947 89
all 7294
imp 7295 89
imp 1828 89
all 7297
= 25 282
imp 7299 89
all 7300
imp 7301 89
imp 7302 1956
= 25 599
imp 7304 89
all 7305
imp 7306 89
imp 7307 1956
all 7308
spec 7309 1 2494
spec 7303 17 7310
= 7 648
imp 7312 89
all 7313
imp 7314 89
spec 355 1 2494
spec 354 127 7316
= 128 648
imp 7318 89
all 7319
imp 7320 89
imp 722 201
imp 1927 7322
= 752 17
imp 7324 89
all 7325
imp 7326 89
= 752 5
imp 7328 89
all 7329
imp 7330 89
imp 123 7331
imp 7327 7332
all 7333
spec 140 208 2494
spec 7334 17 7335
spec 7323 386 7336
mp 7286 2494 2494
intro 7338
intro 7339
mp 7288 2494 7340
intro 7341
dne 7342
= 0 17
imp 7344 89
= 2 127
imp 7346 89
all 7347
imp 7348 89
spec 4029 17 4030
spec 112 17 2494
mp 7349 7350 7351
subst 206 0 17 2494 4035
mp 1233 2494 7353
intro 7354
mp 7345 7352 7355
mp 580 7343 7356
mp 510 2494 2494
intro 7358
intro 7359
mp 7284 7357 7360
intro 7361
dne 7362
mp 510 7337 7363
mp 7321 7364 2494
mp 7315 7317 7365
mp 451 7311 7366
imp 1978 1812
all 7368
imp 7369 89
imp 584 7370
imp 7371 89
imp 7372 89
imp 455 7373
imp 7374 89
imp 7375 89
all 7376
imp 7377 89
spec 7376 1 2494
= 17 127
imp 1509 7380
= 319 282
imp 7382 89
all 7383
imp 7384 89
+ 1283 127
= 7386 142
imp 7387 89
all 7388
imp 7389 89
imp 7390 89
imp 1869 7391
imp 7392 89
imp 7385 7393
imp 7394 89
imp 7381 7395
imp 7396 89
imp 1978 371
imp 584 7398
all 7399
imp 7400 89
imp 455 7401
imp 7402 89
imp 7403 89
imp 503 7404
imp 7405 89
imp 7406 7375
imp 7397 7407
= 5 142
imp 2095 7409
= 319 599
imp 7411 89
all 7412
imp 7413 89
+ 1554 17
= 7415 282
imp 7416 89
all 7417
imp 7418 89
imp 7419 89
imp 770 7420
imp 7421 89
imp 7414 7422
imp 7423 89
imp 7410 7424
imp 7425 89
imp 2369 371
imp 503 7427
all 7428
imp 7429 89
imp 1978 7430
imp 7431 89
imp 7432 89
imp 371 7433
imp 7434 89
imp 2369 7398
all 7436
imp 7437 89
imp 455 7438
imp 7439 89
imp 7440 89
imp 1978 7441
imp 7442 89
imp 7435 7443
imp 7426 7444
all 7445
imp 2595 1922
+ 2142 17
= 7448 127
imp 7449 89
all 7450
imp 7451 89
imp 7452 89
imp 1011 7453
imp 7454 89
imp 5804 7455
imp 7456 89
imp 7447 7457
imp 7458 89
imp 2087 371
imp 503 7460
all 7461
imp 7462 89
imp 2369 7463
imp 7464 89
imp 7465 89
imp 371 7466
imp 7467 89
imp 2087 1705
all 7469
imp 7470 89
imp 503 7471
imp 7472 89
imp 7473 89
imp 2369 7474
imp 7475 89
imp 7468 7476
imp 7459 7477
all 7478
all 7479
spec 1952 127 2494
spec 7480 17 7481
spec 7446 5 7482
spec 7408 1 7483
mp 1939 7484 2494
mp 1828 7485 2494
mp 1947 7379 7486
intro 7487
mp 7378 2494 7488
intro 7489
gen 7490
mp 7298 7367 7491
intro 7492
dne 7493
mp 7296 2494 7494
intro 7495
gen 7496
mp 7291 7293 7497
intro 7498
dne 7499
mp 1956 2494 7500
intro 7501
subst 7266 0 5 3932 7270
mp 7252 7253 7503
intro 7504
mp 1956 2494 7505
intro 7506
mp 2277 7502 7507
intro 7508
dne 7509
intro 7510
gen 7511
gen 7512
intro 7513
gen 7514
mp 7236 7277 7515
mp 1960 7227 7516
intro 7517
imp 455 7398
all 7519
imp 7520 89
imp 455 7521
imp 7522 89
imp 7523 89
imp 584 7524
imp 7525 89
imp 7526 7375
imp 1978 1696
all 7528
imp 7529 89
imp 371 7530
imp 7531 89
imp 7532 89
imp 455 7533
imp 7534 89
imp 503 7398
all 7536
imp 7537 89
imp 455 7538
imp 7539 89
imp 7540 89
imp 371 7541
imp 7542 89
imp 7535 7543
all 7544
spec 1716 17 2494
spec 7545 127 7546
spec 7527 1 7547
+ 142 1283
= 1754 7549
imp 7550 89
all 7551
imp 7552 89
imp 7553 89
all 7554
imp 7555 89
+ 142 6993
+ 282 1554
= 7557 7558
imp 7559 89
all 7560
imp 7561 89
imp 7562 89
all 7563
imp 7564 89
imp 7406 7526
imp 7565 7566
* 606 5
+ 282 7568
+ 127 2142
= 7569 7570
imp 7571 89
all 7572
imp 7573 89
imp 7574 89
all 7575
imp 7576 89
imp 455 7427
all 7578
imp 7579 89
imp 1978 7580
imp 7581 89
imp 7582 89
imp 584 7583
imp 7584 89
imp 7585 7435
imp 7577 7586
all 7587
* 777 5
+ 142 7589
+ 127 2568
= 7590 7591
imp 7592 89
all 7593
imp 7594 89
imp 7595 89
all 7596
imp 7597 89
imp 584 7460
all 7599
imp 7600 89
imp 2369 7601
imp 7602 89
imp 7603 89
imp 503 7604
imp 7605 89
imp 7606 7468
imp 7598 7607
all 7608
all 7609
spec 1833 127 2494
spec 7610 5 7611
spec 7588 17 7612
spec 7567 1 7613
imp 1509 1659
+ 1283 5
= 7616 142
imp 7617 89
all 7618
imp 7619 89
imp 7620 89
imp 1879 7621
imp 7622 89
imp 7385 7623
imp 7624 89
imp 7615 7625
imp 7626 89
+ 17 6993
= 7628 7558
imp 7629 89
all 7630
imp 7631 89
imp 7632 89
all 7633
imp 7634 89
imp 7627 7635
imp 1415 3512
= 1679 282
imp 7638 89
all 7639
imp 7640 89
imp 7641 89
imp 466 7642
imp 7643 89
imp 328 7644
imp 7645 89
imp 7637 7646
imp 7647 89
+ 599 341
= 1732 7649
imp 7650 89
all 7651
imp 7652 89
imp 7653 89
all 7654
imp 7655 89
imp 7648 7656
all 7657
spec 1920 17 2494
spec 7658 127 7659
spec 7636 5 7660
mp 1939 7661 2494
mp 7556 7614 7662
mp 1828 7663 2494
mp 1820 7548 7664
intro 7665
intro 7666
gen 7667
gen 7668
gen 7669
gen 7670
mp 1953 7518 7671
intro 7672
imp 1233 206
= 3986 142
imp 7675 89
imp 1838 7676
imp 7677 89
imp 7678 89
all 7679
imp 7680 89
imp 580 7681
imp 7682 89
imp 7674 7683
imp 7684 89
imp 7685 89
all 7686
= 1645 282
imp 7688 89
imp 510 7689
imp 7690 89
imp 7691 89
all 7692
imp 7693 89
imp 328 7694
imp 7695 89
imp 1856 7696
imp 7697 89
imp 7698 89
all 7699
imp 7700 89
spec 1864 17 2494
spec 7701 5 7702
+ 282 1428
= 1777 7704
imp 7705 89
all 7706
imp 7707 89
imp 7708 89
all 7709
imp 7710 89
spec 7709 1 2494
+ 5 70
+ 127 4049
= 7713 7714
spec 1912 0 2494
= 1732 1
+ 163 17
= 7718 1
* 127 0
+ 142 7720
= 1 7721
= 7721 1
+ 127 0
add0 127
law 7725
= 7721 143
refl 7714
law 7728
subst 7727 4049 0 4051 7729
subst 7723 7724 127 7726 7730
subst 7722 7714 127 7731 7729
= 5 127
imp 1233 7733
+ 341 17
= 7735 142
imp 7736 89
all 7737
imp 7738 89
imp 7739 89
imp 827 7740
imp 7741 89
imp 580 7742
imp 7743 89
imp 7734 7744
imp 7745 89
imp 1350 1415
= 162 282
imp 7748 89
imp 1879 7749
imp 7750 89
imp 7751 89
all 7752
imp 7753 89
imp 447 7754
imp 7755 89
imp 7747 7756
imp 7757 89
imp 1350 3512
+ 1428 5
= 7760 282
imp 7761 89
all 7762
imp 7763 89
imp 7764 89
imp 1838 7765
imp 7766 89
imp 447 7767
imp 7768 89
imp 7759 7769
imp 7770 89
imp 7771 7675
imp 7758 7772
= 7 599
imp 7774 89
all 7775
imp 7776 89
+ 6984 1
= 7778 599
imp 7779 89
imp 7777 7780
imp 7781 89
imp 7782 89
all 7783
imp 7784 89
imp 7385 7785
imp 7786 89
imp 1572 7787
imp 7788 89
imp 1509 3730
= 7616 599
imp 7791 89
all 7792
imp 7793 89
imp 7794 89
imp 1879 7795
imp 7796 89
imp 7385 7797
imp 7798 89
imp 7790 7799
imp 7800 89
imp 7801 1881
imp 7789 7802
all 7803
= 1839 606
imp 7805 89
imp 1838 7806
imp 7807 89
imp 7808 89
all 7809
imp 7810 89
imp 580 7811
imp 7812 89
imp 1417 7813
imp 7814 89
imp 1233 2370
= 1661 606
imp 7817 89
all 7818
imp 7819 89
imp 7820 89
imp 510 7821
imp 7822 89
imp 580 7823
imp 7824 89
imp 7816 7825
imp 7826 89
= 1645 599
imp 7827 7828
imp 7815 7829
all 7830
all 7831
spec 1908 127 2494
spec 7832 17 7833
spec 7804 1 7834
spec 7773 5 7835
mp 7685 7836 2494
mp 7746 7837 2494
subst 7719 127 7714 7732 7838
+ 1379 5
= 1 7718
= 7718 42
refl 1679
law 7843
subst 7842 70 1379 6772 7844
subst 7841 1679 7840 7845 7844
+ 5 1379
= 25 42
spec 15 5 2494
spec 7848 1379 7849
= 1732 25
refl 7713
law 7852
subst 7851 70 1379 6772 7853
subst 7717 7847 7840 7850 7854
subst 7717 7840 1679 7846 7855
subst 7717 1679 7714 7839 7856
mp 7715 7716 7857
intro 7858
mp 1914 7712 7859
intro 7860
mp 7711 2494 7861
intro 7862
gen 7863
mp 7687 7703 7864
intro 7865
dne 7866
intro 7867
gen 7868
gen 7869
gen 7870
mp 1921 7673 7871
intro 7872
+ 1870 1
= 7874 282
imp 7875 89
imp 1879 7876
imp 7877 89
imp 7878 89
all 7879
imp 7880 89
imp 447 7881
imp 7882 89
imp 1351 7883
imp 7884 89
imp 7771 1843
imp 7885 7886
imp 447 7887
imp 7801 1884
imp 7789 7889
imp 7385 7890
all 7891
imp 7828 89
imp 510 7893
imp 7894 89
imp 7827 7895
imp 7815 7896
imp 580 7897
all 7898
all 7899
spec 1902 127 2494
spec 7900 17 7901
spec 7892 5 7902
spec 7888 1 7903
mp 580 7904 7356
mp 1850 7905 2494
mp 1672 7906 2494
mp 1646 2494 2494
intro 7908
intro 7909
mp 1648 7907 7910
intro 7911
dne 7912
mp 1646 2494 7913
intro 7914
= 532 1
mp 1660 2494 2494
intro 7917
intro 7918
mp 1671 2494 7919
intro 7920
dne 7921
mp 1233 7922 2494
spec 3 1 2494
= 532 13
= 436 1
spec 49 5 2494
= 436 1379
subst 7928 17 0 2494 6661
subst 7926 3970 0 7927 7929
refl 1645
law 7931
subst 7925 69 0 7930 7932
subst 7916 2 1 7924 7933
subst 7916 1 127 7923 7934
mp 1646 2494 7935
intro 7936
mp 1234 7915 7937
intro 7938
dne 7939
intro 7940
intro 7941
gen 7942
gen 7943
gen 7944
gen 7945
mp 1909 7873 7946
intro 7947
mp 1847 2494 2494
intro 7949
intro 7950
mp 1849 2494 7951
intro 7952
dne 7953
mp 580 7954 2494
= 532 142
imp 7956 89
imp 1927 7957
imp 7958 89
= 1928 282
imp 7960 89
all 7961
imp 7962 89
imp 7963 89
imp 1927 7964
imp 7965 89
imp 1869 7961
imp 7967 89
+ 2199 1
= 7969 599
imp 7970 89
imp 7777 7971
imp 7972 89
imp 1922 89
imp 3423 7974
+ 1870 5
= 7976 282
imp 7977 89
imp 598 7978
imp 7979 89
= 752 599
imp 7981 89
all 7982
imp 7983 89
+ 2199 17
= 7985 599
imp 7986 89
imp 7984 7987
imp 7988 89
+ 1744 1
= 7990 599
imp 7991 89
imp 7777 7992
imp 7993 89
imp 4193 1886
imp 7995 89
imp 7994 7996
imp 7989 7997
= 649 606
imp 7999 89
all 8000
imp 8001 89
+ 2240 127
= 8003 606
imp 8004 89
imp 8002 8005
imp 8006 89
= 7 606
imp 8008 89
all 8009
imp 8010 89
+ 6993 1
= 8012 606
imp 8013 89
imp 8011 8014
imp 8015 89
= 282 5
imp 3423 89
imp 8017 8018
imp 8019 89
imp 8016 8020
imp 8007 8021
all 8022
= 752 777
imp 8024 89
all 8025
imp 8026 89
+ 2555 17
= 8028 777
imp 8029 89
imp 8027 8030
imp 8031 89
= 7 777
imp 8033 89
all 8034
imp 8035 89
+ 7568 1
= 8037 777
imp 8038 89
imp 8036 8039
imp 8040 89
= 599 5
imp 8042 1886
imp 8043 89
imp 8041 8044
imp 8032 8045
all 8046
all 8047
= 752 810
imp 8049 89
all 8050
imp 8051 89
* 777 127
+ 8053 17
= 8054 810
imp 8055 89
imp 8052 8056
imp 8057 89
= 7 810
imp 8059 89
all 8060
imp 8061 89
+ 7589 1
= 8063 810
imp 8064 89
imp 8062 8065
imp 8066 89
imp 8067 1888
imp 8058 8068
all 8069
all 8070
all 8071
= 1871 1249
imp 8073 89
imp 1869 8074
imp 8075 89
= 1880 1249
imp 8077 89
imp 1879 8078
imp 8079 89
imp 8080 1888
imp 8076 8081
all 8082
all 8083
all 8084
all 8085
spec 1895 282 2494
spec 8086 142 8087
spec 8072 127 8088
spec 8048 5 8089
spec 8023 1 8090
spec 7998 17 8091
mp 7980 8092 2494
mp 7968 8093 2494
mp 1922 2494 2494
intro 8095
intro 8096
mp 7975 8094 8097
intro 8098
dne 8099
subst 7973 5 17 8100 2494
intro 8101
mp 1869 2494 2494
mp 7960 8103 2494
intro 8104
mp 7968 8102 8105
mp 1875 2494 8106
intro 8107
gen 8108
mp 7962 2494 8109
intro 8110
dne 8111
intro 8112
mp 7963 2494 2494
intro 8114
intro 8115
mp 7965 2494 8116
intro 8117
dne 8118
mp 7963 8113 8119
intro 8120
mp 1927 2494 2494
intro 8122
intro 8123
mp 7965 2494 8124
intro 8125
dne 8126
mp 1927 8121 8127
intro 8128
imp 1350 7409
imp 447 7966
imp 8131 89
imp 8130 8132
mp 8131 2494 2494
intro 8134
intro 8135
mp 8133 2494 8136
intro 8137
dne 8138
mp 447 8139 2494
mp 7966 8129 8140
intro 8141
mp 1840 2494 2494
intro 8143
intro 8144
mp 1842 2494 8145
intro 8146
dne 8147
mp 1840 8142 8148
intro 8149
mp 1838 2494 2494
intro 8151
intro 8152
mp 1842 2494 8153
intro 8154
dne 8155
mp 1838 8150 8156
intro 8157
mp 1843 8158 2494
mp 7959 2494 8159
intro 8160
gen 8161
mp 1845 7955 8162
intro 8163
dne 8164
intro 8165
intro 8166
intro 8167
gen 8168
gen 8169
gen 8170
gen 8171
mp 1903 7948 8172
intro 8173
= 282 208
imp 8175 89
all 8176
spec 425 142 2494
= 319 386
imp 8179 89
all 8180
imp 8181 89
= 319 648
imp 8183 89
all 8184
imp 8185 89
= 649 5
imp 8187 89
all 8188
imp 8189 89
imp 8190 332
imp 8186 8191
imp 123 332
imp 328 8193
all 8194
spec 140 51 2494
spec 8195 183 8196
spec 8192 142 8197
imp 112 323
spec 190 0 2494
spec 8199 17 8200
mp 7349 8201 7351
mp 8182 8198 8202
intro 8103
intro 8204
mp 1874 2494 8205
intro 8206
dne 8207
mp 1869 8203 8208
mp 7385 8178 8209
= 142 17
imp 1610 89
imp 8211 8212
imp 8213 89
= 649 6
imp 8215 89
all 8216
imp 8217 89
* 208 142
+ 8219 127
= 8220 599
imp 8221 89
imp 8218 8222
imp 8223 89
* 208 17
+ 8225 5
= 8226 599
imp 8227 89
imp 188 8228
imp 8229 89
= 128 282
imp 8231 89
all 8232
imp 8233 89
= 1344 127
imp 8235 89
all 8236
imp 8237 89
= 1503 5
imp 8239 89
all 8240
imp 8241 89
= 8 599
imp 8243 89
all 8244
imp 8245 89
= 282 1
imp 8246 8247
imp 8242 8248
spec 229 142 2494
spec 8249 17 8250
= 752 183
imp 8252 89
all 8253
imp 8254 89
* 6 127
+ 8256 17
= 8257 606
+ 58 142
= 8259 606
imp 8260 451
imp 8258 8261
imp 8255 8262
= 649 386
imp 8264 89
all 8265
imp 8266 89
* 183 5
+ 8268 127
= 8269 777
* 183 1
+ 8271 282
= 8272 777
imp 8273 219
imp 8270 8274
imp 8267 8275
all 8276
+ 650 1
= 8278 648
imp 8279 89
all 8280
imp 8281 89
* 386 5
+ 8283 142
= 8284 810
= 674 810
imp 8286 219
imp 8285 8287
imp 8282 8288
all 8289
all 8290
= 656 1249
= 659 1249
imp 8293 219
imp 8292 8294
imp 654 8295
all 8296
all 8297
all 8298
= 656 1511
= 659 1511
imp 8301 219
imp 8300 8302
imp 654 8303
all 8304
all 8305
all 8306
all 8307
spec 668 599 2494
spec 8308 1 8309
spec 8299 5 8310
spec 8291 127 8311
spec 8277 17 8312
spec 8263 142 8313
mp 188 8314 2494
mp 8227 8315 2494
mp 8221 8316 2494
mp 8238 8251 8317
= 8278 183
imp 8319 89
all 8320
imp 8321 89
* 6 282
+ 8323 142
= 8324 606
+ 58 17
= 8326 606
imp 8327 8246
imp 8325 8328
imp 8322 8329
+ 876 1
= 8331 386
imp 8332 89
all 8333
imp 8334 89
+ 8268 282
= 8336 777
+ 8271 127
= 8338 777
imp 8339 219
imp 8337 8340
imp 8335 8341
all 8342
+ 1296 1
= 8344 648
imp 8345 89
all 8346
imp 8347 89
+ 8283 599
= 8349 810
imp 8350 8287
imp 8348 8351
all 8352
all 8353
spec 8299 127 8310
spec 8354 5 8355
spec 8343 142 8356
spec 8330 17 8357
mp 8218 8358 2494
mp 8221 8359 2494
mp 8227 8360 2494
mp 8234 8318 8361
mp 8211 2494 8362
+ 8219 5
= 8220 8364
+ 1 142
= 8366 42
imp 8367 8211
+ 1 282
= 8369 13
imp 8370 8017
all 8371
spec 46 127 2494
spec 8372 5 8373
spec 8368 8219 8374
= 8324 1
= 606 1
= 8257 8326
subst 3730 142 17 8362 3732
refl 8226
law 8380
subst 8378 17 142 8379 8381
= 1 8257
subst 8383 8226 599 2494 8381
subst 8377 8226 8364 8382 8384
subst 8376 599 8364 8385 2494
mp 8365 8375 8386
mp 1610 8363 8387
intro 8388
intro 8389
mp 8227 2494 2494
intro 8391
intro 8392
mp 8229 2494 8393
intro 8394
dne 8395
mp 8227 8390 8396
intro 8397
mp 188 2494 2494
intro 8399
intro 8400
mp 8229 2494 8401
intro 8402
dne 8403
mp 188 8398 8404
intro 8405
+ 1058 17
= 8407 606
imp 8408 89
imp 7331 8409
imp 8410 89
subst 8411 282 208 2494 2494
mp 8230 8406 8412
intro 8413
mp 8221 2494 2494
intro 8415
intro 8416
mp 8223 2494 8417
intro 8418
dne 8419
mp 8221 8414 8420
intro 8421
mp 8218 2494 2494
intro 8423
intro 8424
mp 8223 2494 8425
intro 8426
dne 8427
mp 8218 8422 8428
intro 8429
= 8278 5
imp 8431 89
all 8432
imp 8433 89
* 1 282
+ 8435 142
= 8436 606
imp 8437 89
imp 8434 8438
imp 8439 89
subst 8440 282 208 2494 2494
mp 8224 8430 8441
mp 8214 2494 8442
intro 8443
gen 8444
mp 8177 8210 8445
intro 8446
dne 8447
intro 8448
intro 8449
gen 8450
gen 8451
gen 8452
gen 8453
gen 8454
gen 8455
mp 1896 8174 8456
intro 8457
= 1645 142
imp 8459 89
imp 510 8460
imp 8461 89
imp 8462 89
all 8463
imp 8464 89
imp 8465 89
all 8466
imp 8467 89
imp 332 8468
spec 1657 5 2494
spec 8469 1 8470
mp 332 8471 4039
imp 7687 89
imp 1350 206
imp 1884 89
all 8475
imp 8476 89
imp 447 8477
imp 8478 89
imp 8474 8479
imp 8480 89
imp 8481 89
all 8482
imp 8483 89
spec 8482 5 2494
imp 1843 7885
imp 1884 7789
all 8487
imp 7895 7815
all 8489
all 8490
spec 1854 127 2494
spec 8491 17 8492
spec 8488 5 8493
spec 8486 1 8494
mp 1649 8495 2494
mp 1850 8485 8496
intro 8497
mp 8484 2494 8498
intro 8499
gen 8500
mp 1651 2494 8501
intro 8502
dne 8503
mp 8473 2494 8504
intro 8505
gen 8506
mp 1654 8472 8507
intro 8508
dne 8509
mp 1863 2494 8510
intro 8511
imp 206 1468
* 5 0
+ 8514 1
= 8515 17
imp 8516 89
imp 466 8517
imp 8518 89
imp 8519 89
all 8520
imp 8521 89
imp 332 8522
imp 8523 89
imp 8513 8524
imp 8525 89
spec 1861 0 2494
mp 8513 2494 4304
spec 5798 1 5799
mp 332 8529 2494
mp 4026 8530 3951
intro 8531
dne 8532
intro 8533
mp 8523 8528 8534
intro 8535
mp 8526 8527 8536
intro 8537
mp 1863 2494 8538
intro 8539
mp 207 8512 8540
intro 8541
dne 8542
gen 8543
gen 8544
mp 1865 8458 8545
intro 8546
spec 5798 17 5799
= 319 183
imp 8549 89
all 8550
imp 8551 89
imp 201 332
imp 8552 8553
spec 8195 208 8196
spec 8554 17 8555
spec 8199 1 8200
mp 112 8557 4032
mp 323 8556 8558
mp 1648 2494 7360
intro 8560
dne 8561
mp 510 8559 8562
mp 580 8548 8563
refl 17
law 8565
subst 1659 17 0 2494 8566
mp 7344 8564 8567
intro 8568
dne 8569
intro 8570
mp 1417 2494 8571
spec 1844 1 2494
mp 1649 8573 2494
intro 8574
intro 8575
mp 1847 8572 8576
intro 8577
intro 8578
gen 8579
gen 8580
gen 8581
gen 8582
mp 1855 8547 8583
intro 8584
+ 127 69
+ 0 70
= 8586 8587
imp 8588 89
all 8589
imp 8590 89
imp 8591 89
all 8592
imp 8593 89
spec 1742 1 2494
spec 1741 5 8595
+ 142 69
= 8597 8587
imp 8598 89
all 8599
imp 8600 89
imp 8601 89
all 8602
imp 8603 89
+ 142 70
= 8586 8605
imp 8606 89
all 8607
imp 8608 89
imp 8609 89
all 8610
imp 8611 89
+ 142 163
+ 282 341
= 8613 8614
imp 8615 89
all 8616
imp 8617 89
imp 8618 89
all 8619
imp 8620 89
+ 282 163
+ 17 341
= 8622 8623
imp 8624 89
all 8625
imp 8626 89
imp 8627 89
all 8628
imp 8629 89
= 8613 8623
imp 8631 89
all 8632
imp 8633 89
imp 8634 89
all 8635
imp 8636 89
imp 8630 8637
imp 8621 8638
+ 282 1776
= 8640 1787
imp 8641 89
all 8642
imp 8643 89
imp 8644 89
all 8645
imp 8646 89
= 8640 1778
imp 8648 89
all 8649
imp 8650 89
imp 8651 89
all 8652
imp 8653 89
imp 1785 8654
imp 8647 8655
all 8656
spec 1774 1 2494
spec 1773 5 8658
spec 8657 17 8659
spec 8639 0 8660
+ 127 70
= 8597 8662
imp 8663 89
all 8664
imp 8665 89
imp 8666 89
all 8667
imp 8668 89
= 1732 8614
imp 8670 89
all 8671
imp 8672 89
imp 8673 89
all 8674
imp 8675 89
imp 8630 8676
spec 1797 1 2494
spec 1796 17 8678
spec 8677 5 8679
= 70 282
imp 8681 89
all 8682
imp 8683 89
+ 282 6993
+ 17 1554
= 8685 8686
imp 8687 89
all 8688
imp 8689 89
imp 8690 89
all 8691
imp 8692 89
imp 8693 8630
imp 8684 8694
= 341 599
imp 8696 89
all 8697
imp 8698 89
+ 127 7568
+ 17 2142
= 8700 8701
imp 8702 89
all 8703
imp 8704 89
imp 8705 89
all 8706
imp 8707 89
imp 8708 1785
imp 8699 8709
all 8710
spec 1807 1 2494
spec 1806 127 8712
spec 8711 17 8713
spec 8695 5 8714
mp 1817 2494 2494
intro 8716
intro 8717
mp 1819 2494 8718
intro 8719
dne 8720
mp 584 2494 2494
intro 8722
intro 8723
mp 1816 8721 8724
intro 8725
dne 8726
mp 584 8715 8727
mp 1753 8728 2494
mp 8669 8680 8729
mp 8612 8661 8730
spec 1810 1 2494
spec 1809 17 8732
mp 503 2494 2494
intro 8734
intro 8735
mp 1819 2494 8736
intro 8737
dne 8738
mp 503 8733 8739
mp 8604 8731 8740
mp 8594 8596 8741
mp 371 2494 8742
mp 584 2494 8727
imp 1978 503
imp 455 8745
all 8746
imp 8747 89
imp 8684 8748
imp 8749 89
imp 8750 89
imp 6784 8751
mp 8750 2494 2494
intro 8753
intro 8754
mp 8752 2494 8755
intro 8756
dne 8757
mp 8747 2494 2494
intro 8759
intro 8760
mp 8749 8758 8761
intro 8762
dne 8763
spec 8746 1 8764
+ 282 69
= 8766 8587
imp 8767 89
all 8768
imp 8769 89
imp 8770 89
all 8771
imp 8772 89
spec 1741 127 8595
= 8766 8605
imp 8775 89
all 8776
imp 8777 89
imp 8778 89
all 8779
imp 8780 89
+ 599 163
= 8782 8614
imp 8783 89
all 8784
imp 8785 89
imp 8786 89
all 8787
imp 8788 89
= 8782 8623
imp 8790 89
all 8791
imp 8792 89
imp 8793 89
all 8794
imp 8795 89
imp 8630 8796
imp 8789 8797
+ 606 1776
= 8799 1787
imp 8800 89
all 8801
imp 8802 89
imp 8803 89
all 8804
imp 8805 89
= 8799 1778
imp 8807 89
all 8808
imp 8809 89
imp 8810 89
all 8811
imp 8812 89
imp 1785 8813
imp 8806 8814
all 8815
spec 1773 127 8658
spec 8816 17 8817
spec 8798 0 8818
+ 282 70
= 8597 8820
imp 8821 89
all 8822
imp 8823 89
imp 8824 89
all 8825
imp 8826 89
spec 8677 127 8679
= 70 599
imp 8829 89
all 8830
imp 8831 89
= 7569 8701
imp 8833 89
all 8834
imp 8835 89
imp 8836 89
all 8837
imp 8838 89
imp 8839 8630
imp 8832 8840
= 341 606
imp 8842 89
all 8843
imp 8844 89
+ 127 7589
+ 17 2568
= 8846 8847
imp 8848 89
all 8849
imp 8850 89
imp 8851 89
all 8852
imp 8853 89
imp 8854 1785
imp 8845 8855
all 8856
spec 1806 142 8712
spec 8857 17 8858
spec 8841 127 8859
mp 455 8860 2494
+ 142 1554
= 8685 8862
imp 8863 89
all 8864
imp 8865 89
imp 8866 89
all 8867
imp 8868 89
+ 599 7568
= 8870 8701
imp 8871 89
all 8872
imp 8873 89
imp 8874 89
all 8875
imp 8876 89
+ 17 7568
+ 599 2142
= 8878 8879
imp 8880 89
all 8881
imp 8882 89
imp 8883 89
all 8884
imp 8885 89
imp 8877 8886
+ 17 7589
= 8888 7591
imp 8889 89
all 8890
imp 8891 89
imp 8892 89
all 8893
imp 8894 89
imp 8854 8895
all 8896
spec 1797 142 2494
spec 8897 127 8898
spec 8887 17 8899
mp 8869 8900 2494
mp 7565 8861 8901
mp 8827 8828 8902
mp 8781 8819 8903
mp 503 8733 2494
mp 8604 8904 8905
mp 8773 8774 8906
mp 584 8765 8907
mp 455 8908 2494
intro 8909
intro 8910
gen 8911
mp 1822 8744 8912
intro 8913
mp 1825 8743 8914
intro 8915
intro 8916
intro 8917
gen 8918
gen 8919
gen 8920
gen 8921
mp 1834 8585 8922
intro 8923
+ 0 1428
= 1777 8925
imp 8926 89
all 8927
imp 8928 89
imp 8929 89
all 8930
imp 8931 89
+ 17 7720
= 8933 1733
imp 8934 89
all 8935
imp 8936 89
spec 8930 0 2494
+ 5 4049
= 8939 8587
spec 8935 1 2494
= 8933 1
+ 0 163
= 1 8943
= 8943 1
+ 0 1379
spec 3 1379 2494
= 8943 2
refl 8587
law 8949
subst 8948 70 1379 6772 8950
subst 8945 8946 1379 8947 8951
subst 8944 8587 1379 8952 8950
subst 4042 1379 8587 8953 6772
subst 1885 70 8587 8954 4058
+ 5 0
add0 5
law 8957
= 8933 25
refl 8939
law 8960
subst 8959 4049 0 4051 8961
subst 8942 8956 5 8958 8962
subst 8942 5 8587 8955 8963
mp 8940 8941 8964
intro 8965
mp 8937 8938 8966
intro 8967
mp 8932 2494 8968
intro 8969
gen 8970
mp 926 2494 8971
intro 8972
dne 8973
intro 8974
gen 8975
gen 8976
mp 1811 8924 8977
intro 8978
+ 127 1554
= 7557 8980
imp 8981 89
all 8982
imp 8983 89
imp 8984 89
all 8985
imp 8986 89
+ 142 2142
= 7569 8988
imp 8989 89
all 8990
imp 8991 89
imp 8992 89
all 8993
imp 8994 89
+ 599 7589
+ 282 2568
= 8996 8997
imp 8998 89
all 8999
imp 9000 89
imp 9001 89
all 9002
imp 9003 89
* 606 436
+ 282 9005
= 9006 8988
imp 9007 89
all 9008
imp 9009 89
spec 9002 69 2494
* 599 69
+ 142 9012
* 599 70
+ 127 9014
= 9013 9015
spec 9008 70 2494
= 9006 1
* 6991 5
+ 142 9019
* 606 127
* 9021 17
+ 282 9022
= 9023 1
+ 282 6991
= 9025 1
= 7557 1
+ 127 6992
* 9021 5
+ 142 9029
= 9030 1
* 17 599
* 1 9032
+ 9033 127
* 606 163
+ 142 9035
= 1 9036
= 9036 1
+ 127 9033
= 143 8366
spec 15 127 2494
spec 9040 9033 9041
= 9036 143
= 9035 1
* 599 1379
* 606 6097
= 9046 1
* 1 6991
* 5 9021
= 9049 59
* 1 606
= 2142 9051
spec 66 599 2494
spec 9052 17 9053
refl 9048
law 9055
subst 9050 6991 9032 9054 9056
* 1 599
* 9058 17
* 845 1
* 5 2142
= 9060 9061
spec 85 599 6127
spec 9062 17 9063
* 1554 17
* 7568 127
= 9066 1058
spec 9052 1 9053
refl 9065
law 9069
subst 9067 1554 9058 9068 9070
= 1 9066
* 7568 1
* 606 59
= 9073 9074
* 7589 1
* 777 59
= 9076 9077
all 9078
spec 86 599 2494
spec 9079 1 9080
spec 9075 17 9081
subst 9072 9065 9045 9082 9070
subst 9047 9065 9059 9071 9083
subst 9047 9059 9048 9064 9084
subst 9047 9048 9033 9057 9085
= 9035 2142
refl 9014
law 9088
subst 9087 70 1379 6772 9089
subst 9044 9045 9033 9086 9090
refl 9015
law 9092
subst 9043 9014 9033 9091 9093
subst 9038 9039 9034 9042 9094
subst 9037 9015 9034 9095 9093
= 9030 143
= 9029 1
* 9032 1
* 127 606
* 9100 5
= 9101 1
* 17 9058
* 127 845
= 9104 1
* 1379 599
spec 7142 599 7143
* 70 599
* 163 606
= 9109 9051
refl 9108
law 9111
subst 9110 70 1379 6772 9112
= 1 9109
spec 6143 599 7154
subst 9114 9108 9103 9115 9112
subst 9105 9108 9106 9113 9116
subst 9105 9106 9033 9107 9117
* 17 1554
* 127 7568
= 9120 341
refl 9119
law 9122
subst 9121 1554 9058 9068 9123
* 9100 1
* 127 2142
= 9125 9126
spec 7152 599 7153
spec 9127 1 9128
subst 9102 9119 9103 9124 9129
subst 9102 9103 9033 9118 9130
= 9029 64
refl 6992
law 9133
subst 9132 6991 9032 9054 9134
subst 9098 9099 9033 9131 9135
refl 9028
law 9137
subst 9097 6992 9033 9136 9138
subst 9031 9039 9034 9042 9139
subst 9031 9034 9015 9096 9140
+ 142 64
= 7557 9142
= 1 9021
refl 6991
law 9145
subst 9144 6991 282 2494 9146
refl 1746
law 9148
subst 9143 282 6991 9147 9149
subst 9027 9028 9015 9141 9150
subst 9026 1746 9015 9151 2494
+ 282 1379
= 9023 9153
refl 9020
law 9155
subst 9154 6991 282 2494 9156
subst 9024 1745 9015 9152 9157
* 5 9032
+ 9159 142
= 1 9023
+ 142 9159
= 1344 8369
spec 15 142 2494
spec 9163 9159 9164
= 9023 1344
= 9022 1
* 9032 5
* 9100 17
= 9169 1
* 17 937
* 17 606
* 127 9172
= 9173 1
* 6123 599
= 7133 7159
spec 6144 17 6145
spec 9176 599 9177
* 69 599
* 436 606
= 9180 9051
refl 9179
law 9182
subst 9181 69 6123 6654 9183
= 1 9180
= 1235 7122
spec 7152 5 7153
spec 9186 599 9187
subst 9185 9179 9171 9188 9183
subst 9174 9179 9175 9184 9189
subst 9174 9175 9159 9178 9190
* 17 6993
* 606 17
* 127 9193
= 9194 341
spec 9052 5 9053
refl 9192
law 9197
subst 9195 6993 937 9196 9198
spec 9127 5 9128
subst 9170 9192 9171 9199 9200
subst 9170 9171 9159 9191 9201
= 9022 1379
refl 9019
law 9204
subst 9203 6991 9032 9054 9205
subst 9167 9168 9159 9202 9206
subst 9166 9019 9159 9207 9156
subst 9024 9162 9160 9165 9208
subst 9161 9020 9160 9209 9156
= 9006 1344
= 9005 1
* 599 6123
* 606 1998
= 9214 1
* 5 6991
* 17 9021
= 9217 70
refl 9216
law 9219
subst 9218 6991 9032 9054 9220
* 937 17
* 9172 1
* 17 2142
= 9223 9224
spec 6144 599 6145
spec 9225 17 9226
* 6993 17
* 9193 127
= 9229 1058
refl 9228
law 9231
subst 9230 6993 937 9196 9232
= 1 9229
* 9193 1
* 606 70
= 9235 9236
spec 9079 5 9080
spec 9237 17 9238
subst 9234 9228 9213 9239 9232
subst 9215 9228 9222 9233 9240
subst 9215 9222 9216 9227 9241
subst 9215 9216 9159 9221 9242
= 9005 2142
refl 9012
law 9245
subst 9244 69 6123 6654 9246
subst 9212 9213 9159 9243 9247
refl 9013
law 9249
subst 9211 9012 9159 9248 9250
subst 9018 9162 9160 9165 9251
subst 9018 9160 9020 9210 9252
subst 9018 9020 9015 9158 9253
mp 9016 9017 9254
intro 9255
mp 9010 9011 9256
intro 9257
mp 9004 2494 9258
intro 9259
gen 9260
mp 1749 2494 9261
intro 9262
dne 9263
mp 8995 2494 9264
intro 9265
gen 9266
mp 1752 2494 9267
intro 9268
dne 9269
mp 8987 2494 9270
intro 9271
gen 9272
mp 1801 2494 9273
intro 9274
dne 9275
intro 9276
intro 9277
gen 9278
gen 9279
gen 9280
gen 9281
mp 1808 8979 9282
intro 9283
spec 7563 1 2494
= 1778 1777
spec 7551 5 2494
+ 142 6984
= 1 9288
refl 1777
law 9290
subst 9289 1777 1778 2494 9291
mp 9286 9287 9292
intro 9293
mp 7553 9285 9294
intro 9295
mp 7565 2494 9296
intro 9297
gen 9298
mp 1781 2494 9299
intro 9300
dne 9301
mp 7556 2494 9302
intro 9303
gen 9304
mp 1784 2494 9305
intro 9306
dne 9307
intro 9308
gen 9309
gen 9310
gen 9311
mp 1798 9284 9312
intro 9313
= 8685 8980
imp 9315 89
all 9316
imp 9317 89
imp 9318 89
all 9319
imp 9320 89
= 8870 8988
imp 9322 89
all 9323
imp 9324 89
imp 9325 89
all 9326
imp 9327 89
+ 606 7589
= 9329 8997
imp 9330 89
all 9331
imp 9332 89
imp 9333 89
all 9334
imp 9335 89
+ 777 5813
+ 599 2766
= 9337 9338
imp 9339 89
all 9340
imp 9341 89
imp 9342 89
all 9343
imp 9344 89
* 777 148
+ 606 9346
= 9347 8997
imp 9348 89
all 9349
imp 9350 89
spec 9343 150 2494
* 606 150
+ 599 9353
* 606 25
+ 142 9355
= 9354 9356
spec 9349 25 2494
= 9347 1
+ 599 9021
+ 9360 7568
* 777 142
+ 606 9362
* 777 17
+ 9363 9364
= 9365 1
+ 282 9193
+ 9367 7568
+ 599 8053
+ 9369 9364
= 9370 1
+ 7569 9193
+ 599 9364
+ 9373 8053
= 9374 1
+ 8988 9193
+ 282 7589
+ 9377 8053
= 9378 1
+ 9172 142
+ 9051 9380
* 777 150
+ 282 9382
= 1 9383
= 9383 1
+ 9051 9172
+ 142 9386
* 127 777
+ 1012 9388
+ 282 9389
= 9390 1
+ 142 9172
+ 9051 9392
+ 282 9388
+ 1012 9394
+ 1012 1
= 9395 9396
spec 9163 9172 9164
refl 9393
law 9399
subst 9397 9392 9380 9398 9400
+ 282 9396
+ 1012 1344
= 9402 9403
+ 599 8
+ 5 1503
= 9405 9406
all 9407
spec 34 142 2494
spec 9408 9051 9409
spec 9404 9172 9410
subst 9391 9393 9381 9401 9411
= 9383 1344
= 9382 1
* 606 42
+ 5 127
* 777 9416
= 9417 1
+ 2142 9193
+ 7589 8053
= 9420 1
+ 9051 9193
+ 1012 8053
= 9423 9396
* 1 777
= 2568 9425
spec 66 606 2494
spec 9426 17 9427
refl 9422
law 9429
subst 9424 9193 9172 9428 9430
+ 1 8053
= 9420 9432
spec 9426 1 9427
refl 9419
law 9435
subst 9433 2142 9051 9434 9436
subst 9421 9422 9386 9431 9437
* 777 8
+ 7589 2568
= 9439 9440
* 810 8
+ 5813 2766
= 9442 9443
all 9444
spec 74 606 2494
spec 9445 1 9446
spec 9441 17 9447
subst 9418 9419 9386 9438 9448
= 9382 2568
+ 1 127
= 128 9451
spec 15 17 2494
spec 9452 1 9453
refl 9355
law 9455
subst 9450 25 42 9454 9456
subst 9414 9415 9386 9449 9457
refl 9356
law 9459
subst 9413 9355 9386 9458 9460
subst 9385 9387 9381 9412 9461
subst 9384 9356 9381 9462 9460
+ 9051 142
+ 9464 9172
+ 1012 282
+ 9466 9388
= 9467 1
+ 9466 1
= 9469 9403
* 17 810
+ 9471 5
+ 9472 1
+ 9471 8
= 9473 9474
all 9475
spec 23 9051 2494
spec 9476 142 9477
spec 9470 9172 9478
subst 9468 9393 9381 9401 9479
+ 9464 9193
+ 9466 8053
= 9482 9469
refl 9481
law 9484
subst 9483 9193 9172 9428 9485
= 9378 9432
= 9377 1
+ 142 9051
spec 9163 9051 9164
= 9377 1344
refl 8988
law 9492
subst 9491 2142 9051 9434 9493
subst 9488 9489 9464 9490 9494
refl 9376
law 9496
subst 9487 8988 9464 9495 9497
subst 9379 9481 9465 9486 9498
subst 9379 9465 9381 9480 9499
subst 9379 9381 9356 9463 9500
= 9374 9432
refl 9372
law 9503
subst 9502 7569 8988 2494 9504
subst 9375 9376 9356 9501 9505
+ 9172 282
+ 845 9507
= 1 9374
+ 845 282
+ 9510 9172
* 17 777
+ 9512 599
+ 9513 9388
= 9514 1
+ 282 9172
+ 845 9516
+ 599 9388
+ 9512 9518
+ 9512 1
= 9519 9520
+ 1 599
= 1503 9522
spec 15 282 2494
spec 9523 9172 9524
refl 9517
law 9526
subst 9521 9516 9507 9525 9527
+ 9513 1
+ 9512 1503
= 9529 9530
* 127 810
+ 9532 5
+ 9533 1
+ 9532 8
= 9534 9535
all 9536
spec 23 845 2494
spec 9537 282 9538
spec 9531 9172 9539
subst 9515 9517 9508 9528 9540
+ 9510 9193
+ 9513 8053
= 9543 9529
refl 9542
law 9545
subst 9544 9193 9172 9428 9546
= 9373 1
+ 282 845
spec 9523 845 9524
= 9373 1503
spec 9426 5 9427
refl 7569
law 9553
subst 9551 7568 845 9552 9554
subst 9548 9549 9510 9550 9555
subst 9502 7569 9510 9556 9504
subst 9375 9542 9511 9547 9557
subst 9375 9511 9508 9541 9558
subst 9509 9372 9508 9559 9504
+ 9507 845
+ 9388 599
+ 9562 9512
= 9563 1
+ 9172 9510
+ 9388 9520
+ 9388 1
+ 9512 9567
= 9566 9568
* 142 810
+ 9570 8
+ 9570 1
+ 5 9572
= 9571 9573
all 9574
spec 34 9172 2494
spec 9575 845 9576
spec 9569 282 9577
+ 9172 9549
+ 599 9512
+ 9388 9580
= 9581 9567
refl 9579
law 9583
subst 9582 9549 9510 9550 9584
+ 9562 1
+ 9388 1503
= 9586 9587
+ 9570 5
+ 9589 1
= 9590 9571
all 9591
spec 23 9172 2494
spec 9592 282 9593
spec 9588 845 9594
subst 9564 9579 9565 9585 9595
subst 9564 9565 9508 9578 9596
+ 9507 7568
+ 9562 9364
= 9599 9586
refl 9598
law 9601
subst 9600 7568 845 9552 9602
+ 1 9364
= 9370 9604
= 9369 1
= 9369 1503
refl 9367
law 9608
subst 9607 9193 9172 9428 9609
subst 9606 9516 9507 9525 9610
refl 9368
law 9612
subst 9605 9367 9507 9611 9613
subst 9371 9598 9561 9603 9614
subst 9371 9561 9508 9597 9615
subst 9371 9508 9372 9560 9616
subst 9371 9372 9356 9506 9617
= 9365 9604
refl 9361
law 9620
subst 9619 9360 9367 2494 9621
subst 9366 9368 9356 9618 9622
+ 9100 599
+ 845 9624
= 1 9365
+ 9624 845
* 142 777
+ 9628 606
+ 9629 9512
= 9630 1
+ 845 599
+ 9100 9632
+ 9628 9520
+ 9628 1
+ 9512 9635
= 9634 9636
* 282 810
+ 9638 8
+ 9638 1
+ 5 9640
= 9639 9641
all 9642
spec 34 9100 2494
spec 9643 845 9644
spec 9637 599 9645
+ 599 845
+ 9100 9647
+ 606 9512
+ 9628 9649
= 9650 9635
+ 1 606
= 2097 9652
spec 15 599 2494
spec 9653 845 9654
refl 9648
law 9656
subst 9651 9647 9632 9655 9657
+ 9629 1
+ 9628 2097
= 9659 9660
+ 9638 5
+ 9662 1
= 9663 9639
all 9664
spec 23 9100 2494
spec 9665 599 9666
spec 9661 845 9667
subst 9631 9648 9633 9658 9668
subst 9631 9633 9625 9646 9669
+ 9624 7568
+ 9629 9364
= 9672 9659
refl 9671
law 9674
subst 9673 7568 845 9552 9675
= 9363 1
+ 599 9100
spec 9653 9100 9654
= 9363 2097
spec 9426 127 9427
refl 9360
law 9682
subst 9680 9021 9100 9681 9683
subst 9677 9678 9624 9679 9684
subst 9619 9360 9624 9685 9621
subst 9366 9671 9627 9676 9686
subst 9366 9627 9625 9670 9687
subst 9626 9361 9625 9688 9621
+ 845 9100
+ 599 9690
+ 9512 9628
+ 606 9692
= 9693 1
+ 845 9678
+ 606 9628
+ 9512 9696
= 9697 9520
refl 9695
law 9699
subst 9698 9678 9624 9679 9700
+ 606 9520
+ 9512 2097
= 9702 9703
+ 777 8
+ 5 2495
= 9705 9706
all 9707
spec 34 599 2494
spec 9708 845 9709
spec 9704 9100 9710
subst 9694 9695 9625 9701 9711
= 9347 2097
= 9346 1
* 606 9416
+ 17 142
* 777 9716
= 9717 1
+ 7568 9021
+ 9364 9362
= 9720 1
+ 845 9021
+ 9512 9362
= 9723 9520
refl 9722
law 9725
subst 9724 9021 9100 9681 9726
+ 1 9362
= 9720 9728
refl 9719
law 9730
subst 9729 7568 845 9552 9731
subst 9721 9722 9690 9727 9732
* 777 25
+ 9364 2568
= 9734 9735
spec 9445 5 9446
spec 9736 127 9737
subst 9718 9719 9690 9733 9738
= 9346 2568
spec 9040 5 9041
refl 9353
law 9742
subst 9740 150 9416 9741 9743
subst 9714 9715 9690 9739 9744
refl 9354
law 9746
subst 9713 9353 9690 9745 9747
subst 9359 9691 9625 9712 9748
subst 9359 9625 9361 9689 9749
subst 9359 9361 9356 9623 9750
mp 9357 9358 9751
intro 9752
mp 9351 9352 9753
intro 9754
mp 9345 2494 9755
intro 9756
gen 9757
mp 8991 2494 9758
intro 9759
dne 9760
mp 9336 2494 9761
intro 9762
gen 9763
mp 8994 2494 9764
intro 9765
dne 9766
mp 9328 2494 9767
intro 9768
gen 9769
mp 1749 2494 9770
intro 9771
dne 9772
mp 9321 2494 9773
intro 9774
gen 9775
mp 1752 2494 9776
intro 9777
dne 9778
intro 9779
intro 9780
gen 9781
gen 9782
gen 9783
gen 9784
mp 1775 9314 9785
intro 9786
+ 127 161
= 1428 9788
imp 9789 89
all 9790
imp 9791 89
= 1428 161
imp 9793 89
all 9794
imp 9795 89
+ 142 5
= 1283 9797
imp 9798 89
all 9799
imp 9800 89
imp 9801 3502
imp 1287 9802
= 1554 18
imp 9804 89
all 9805
imp 9806 89
= 1554 17
imp 9808 89
all 9809
imp 9810 89
imp 9807 9811
imp 1597 9812
all 9813
spec 1730 127 2494
spec 9814 17 9815
spec 9803 163 9816
= 163 163
spec 9794 5 2494
refl 163
law 9820
mp 9818 9819 9821
intro 9822
mp 9796 9817 9823
= 341 1732
spec 9790 1 2494
= 1776 1
= 1 9788
refl 1732
law 9829
subst 9828 1732 1733 2494 9830
+ 0 1776
= 1 9832
= 9832 1
+ 0 1058
spec 3 1058 2494
= 9832 2
refl 1733
law 9838
subst 9837 341 1058 6175 9839
subst 9834 9835 1058 9836 9840
subst 9833 1733 1058 9841 9839
subst 9827 1058 1733 9842 6175
subst 9827 1733 1732 9831 9843
mp 9825 9826 9844
intro 9845
mp 9792 9824 9846
mp 1802 2494 9847
intro 9848
gen 9849
mp 1736 2494 9850
intro 9851
dne 9852
mp 345 2494 9853
intro 9854
gen 9855
mp 1739 2494 9856
intro 9857
dne 9858
intro 9859
gen 9860
gen 9861
mp 1743 9787 9862
intro 9863
+ 5 17
= 341 9865
imp 9866 89
all 9867
imp 9868 89
= 1428 17
imp 9870 89
all 9871
imp 9872 89
= 1428 18
imp 9874 89
all 9875
imp 9876 89
imp 9877 1432
imp 9873 9878
= 1283 18
imp 9880 89
all 9881
imp 9882 89
imp 9883 1287
imp 1391 9884
all 9885
spec 1725 17 2494
spec 9886 1 9887
spec 9879 5 9888
mp 931 9889 2494
spec 7848 1 7849
subst 1432 8 13 9891 2494
mp 9869 9890 9892
intro 9893
intro 9894
gen 9895
gen 9896
gen 9897
mp 1731 9864 9898
intro 9899
= 1428 2196
imp 9901 89
all 9902
= 1283 127
imp 9904 89
all 9905
imp 9906 89
+ 4608 1
= 9908 142
imp 9909 89
all 9910
imp 9911 89
subst 1597 0 17 8567 3516
intro 9913
= 128 0
imp 9915 89
all 9916
imp 9917 89
spec 1633 17 2494
+ 127 142
+ 9920 1
+ 0 142
= 9921 9922
imp 9923 89
all 9924
imp 9925 89
+ 9797 1
+ 0 5
= 9927 9928
imp 9929 89
all 9930
imp 9931 89
= 143 0
imp 9933 89
all 9934
imp 9935 89
imp 9932 9936
+ 562 1
= 9938 18
imp 9939 89
all 9940
imp 9941 89
imp 9942 4008
all 9943
spec 181 17 2494
spec 9944 0 9945
spec 9937 127 9946
= 9908 9922
imp 9948 89
all 9949
imp 9950 89
= 9921 4608
imp 9952 89
all 9953
imp 9954 89
+ 142 282
+ 9956 1
= 9957 4728
imp 9958 89
all 9959
imp 9960 89
+ 4728 1
= 9962 5
imp 9963 89
all 9964
imp 9965 89
= 9957 5
imp 9967 89
all 9968
imp 9969 89
imp 9966 9970
imp 9961 9971
+ 0 127
+ 282 599
+ 9974 1
= 9975 17
imp 9976 89
all 9977
imp 9978 89
= 9975 5
imp 9980 89
all 9981
imp 9982 89
imp 123 9983
imp 9979 9984
all 9985
+ 17 127
spec 140 9987 2494
spec 9986 2196 9988
spec 9972 9973 9989
= 9987 2196
= 9920 1
imp 9992 9970
spec 125 9987 2494
spec 9993 2196 9994
spec 9040 17 9041
refl 2196
law 9997
subst 4609 2196 9987 9996 9998
mp 9991 9995 9999
mp 9955 9990 10000
= 143 9922
imp 10002 89
all 10003
imp 10004 89
= 9962 282
imp 10006 89
all 10007
imp 10008 89
imp 4012 9966
imp 10009 10010
+ 599 282
+ 10012 1
= 10013 17
imp 10014 89
all 10015
imp 10016 89
= 10013 5
imp 10018 89
all 10019
imp 10020 89
imp 123 10021
imp 10017 10022
all 10023
spec 140 2196 2494
spec 10024 127 10025
spec 10011 9973 10026
mp 9912 10027 2494
= 127 9973
= 142 1
imp 10030 4012
spec 125 127 2494
spec 10031 9973 10032
= 1 9922
spec 3 127 2494
refl 9973
law 10036
subst 10034 9973 127 10035 10037
mp 10029 10033 10038
mp 10005 10028 10039
mp 9951 10001 10040
mp 9926 9947 10041
mp 9918 9919 10042
mp 1233 9914 10043
intro 10044
= 7990 142
imp 10046 89
all 10047
imp 10048 89
= 9908 1744
imp 10050 89
all 10051
imp 10052 89
= 9962 6991
imp 10054 89
all 10055
imp 10056 89
+ 6991 1
= 10058 5
imp 10059 89
all 10060
imp 10061 89
imp 10062 9966
imp 10057 10063
spec 10024 1428 10025
spec 10064 127 10065
= 2196 1428
= 4608 1
imp 10068 9966
spec 125 2196 2494
spec 10069 1428 10070
= 1 1744
refl 1428
law 10073
subst 10072 1428 2196 2494 10074
mp 10067 10071 10075
mp 10053 10066 10076
= 7778 142
imp 10078 89
all 10079
imp 10080 89
= 7990 6984
imp 10082 89
all 10083
imp 10084 89
= 10058 5941
imp 10086 89
all 10087
imp 10088 89
+ 5941 1
= 10090 5
imp 10091 89
all 10092
imp 10093 89
imp 10094 10062
imp 10089 10095
+ 9021 1
= 10097 17
imp 10098 89
all 10099
imp 10100 89
= 10097 5
imp 10102 89
all 10103
imp 10104 89
imp 123 10105
imp 10101 10106
all 10107
spec 140 1428 2494
spec 10108 1776 10109
spec 10096 127 10110
= 1344 282
imp 10112 89
all 10113
imp 10114 89
= 1503 599
imp 10116 89
all 10117
imp 10118 89
= 10058 6993
imp 10120 89
all 10121
imp 10122 89
imp 123 10123
imp 10119 10124
= 2097 606
imp 10126 89
all 10127
imp 10128 89
+ 9193 1
= 10130 7568
imp 10131 89
all 10132
imp 10133 89
imp 123 10134
imp 10129 10135
all 10136
= 2495 127
imp 10138 89
all 10139
imp 10140 89
+ 9364 1
= 10142 163
imp 10143 89
all 10144
imp 10145 89
imp 123 10146
imp 10141 10147
all 10148
all 10149
spec 172 142 2494
spec 10150 142 10151
spec 10137 1 10152
spec 10125 5 10153
spec 107 142 2494
mp 10115 10154 10155
imp 375 367
spec 221 5 2494
spec 10157 1 10158
mp 215 10159 2494
mp 219 10156 10160
mp 10085 10111 10161
= 1776 127
= 6984 1
imp 10164 10094
spec 125 1776 2494
spec 10165 127 10166
mp 10163 10167 2494
mp 10081 10162 10168
mp 10049 10077 10169
mp 9912 10045 10170
mp 9907 2494 10171
intro 10172
= 1554 142
imp 10174 89
all 10175
imp 10176 89
spec 10175 1 2494
= 7549 4608
+ 1 6993
= 10180 8366
= 6993 142
imp 10181 10182
+ 1 9193
= 10184 13
= 9193 5
imp 10185 10186
all 10187
spec 46 1283 2494
spec 10188 127 10189
spec 10183 142 10190
= 8685 1
+ 6984 1283
+ 5941 6993
= 10194 1
* 282 25
* 599 150
= 10197 1
= 10197 1554
refl 10196
law 10200
subst 10199 25 5 2494 10201
subst 10198 1744 4608 2494 10202
= 1 10197
* 599 128
+ 5941 1554
= 10205 10206
* 606 8
+ 7568 2142
= 10208 10209
all 10210
spec 74 282 2494
spec 10211 17 10212
spec 10207 1 10213
subst 10204 10196 10193 10214 10201
subst 10195 10196 4608 10203 10215
= 8685 10180
= 1 5941
refl 6984
law 10219
subst 10218 6984 142 2494 10220
refl 7549
law 10222
subst 10217 142 6984 10221 10223
subst 10192 10193 4608 10216 10224
mp 10179 10191 10225
mp 9904 10178 10226
intro 10227
mp 10177 2494 10228
intro 10229
gen 10230
mp 122 2494 10231
intro 10232
dne 10233
mp 9907 2494 10234
intro 10235
mp 215 10173 10236
intro 10237
dne 10238
mp 9907 2494 10239
intro 10240
gen 10241
mp 9903 2494 10242
intro 10243
dne 10244
mp 9873 2494 10245
intro 10246
gen 10247
mp 344 2494 10248
intro 10249
dne 10250
intro 10251
intro 10252
gen 10253
gen 10254
gen 10255
mp 1726 9900 10256
intro 10257
mp 1701 2494 2494
intro 10259
intro 10260
mp 1703 2494 10261
intro 10262
dne 10263
mp 371 2494 2494
intro 10265
intro 10266
mp 1700 10264 10267
intro 10268
dne 10269
mp 371 2494 10270
mp 1703 2494 8736
intro 10272
dne 10273
mp 503 2494 10274
imp 584 503
imp 455 10276
all 10277
imp 10278 89
imp 6666 10279
imp 10280 89
imp 10281 89
imp 6784 10282
mp 10281 2494 2494
intro 10284
intro 10285
mp 10283 2494 10286
intro 10287
dne 10288
mp 10278 2494 2494
intro 10290
intro 10291
mp 10280 10289 10292
intro 10293
dne 10294
spec 10277 1 10295
mp 584 10296 2494
mp 503 10297 2494
intro 10298
intro 10299
gen 10300
mp 1707 10275 10301
intro 10302
mp 1710 10271 10303
intro 10304
intro 10305
gen 10306
gen 10307
gen 10308
mp 1717 10258 10309
intro 10310
imp 1672 89
all 10312
imp 10313 89
imp 7771 89
all 10315
imp 10316 89
spec 10315 1 2494
imp 1843 7771
imp 1884 7801
all 10320
imp 7895 7827
all 10322
all 10323
spec 1676 127 2494
spec 10324 17 10325
spec 10321 5 10326
spec 10319 1 10327
mp 1649 10328 2494
mp 1672 10318 10329
intro 10330
mp 10317 2494 10331
intro 10332
gen 10333
mp 1651 2494 10334
intro 10335
dne 10336
mp 10314 2494 10337
intro 10338
gen 10339
mp 1654 8472 10340
intro 10341
dne 10342
mp 1693 2494 10343
intro 10344
= 5 5
imp 206 10346
+ 59 17
= 10348 17
imp 10349 89
all 10350
imp 10351 89
imp 10352 89
imp 201 10353
imp 10354 89
imp 332 10355
imp 10356 89
imp 10347 10357
imp 10358 89
spec 1691 5 2494
intro 3522
mp 10347 2494 10361
mp 10356 10362 8534
intro 10363
mp 10359 10360 10364
intro 10365
mp 1693 2494 10366
intro 10367
mp 207 10345 10368
intro 10369
dne 10370
gen 10371
gen 10372
mp 1695 10311 10373
intro 10374
mp 1660 2494 8571
mp 510 2494 8562
spec 1663 5 2494
mp 1648 2494 7910
intro 10379
dne 10380
mp 1646 10378 10381
intro 10382
mp 1665 10377 10383
intro 10384
intro 10385
mp 1669 10376 10386
intro 10387
intro 10388
gen 10389
gen 10390
gen 10391
gen 10392
mp 1677 10375 10393
intro 10394
spec 425 1 2494
mp 332 10396 2494
imp 7681 89
all 10398
imp 10399 89
imp 7694 89
all 10401
imp 10402 89
subst 1622 5 208 2494 3522
= 7 183
imp 10405 89
all 10406
imp 10407 89
+ 8271 5
= 10409 142
imp 10410 89
all 10411
imp 10412 89
imp 10413 89
imp 10408 10414
imp 10415 89
imp 10416 89
all 10417
spec 403 1 2494
spec 402 17 10419
+ 8283 1
= 10421 282
imp 10422 89
imp 7315 10423
imp 10424 89
imp 10425 89
all 10426
imp 10427 89
imp 10428 89
all 10429
imp 10430 89
= 7 650
imp 10432 89
all 10433
imp 10434 89
+ 655 1
= 10436 599
imp 10437 89
imp 10435 10438
imp 10439 89
imp 10440 89
all 10441
imp 10442 89
imp 10443 89
all 10444
imp 10445 89
spec 10444 1 2494
imp 673 10411
imp 10448 89
spec 10426 5 2494
mp 673 2494 2494
mp 10410 10451 2494
intro 10452
mp 10449 10450 10453
intro 10454
mp 10428 10447 10455
intro 10456
mp 10446 2494 10457
intro 10458
gen 10459
mp 10412 2494 10460
intro 10461
dne 10462
intro 10463
mp 10413 2494 2494
intro 10465
intro 10466
mp 10415 2494 10467
intro 10468
dne 10469
mp 10413 10464 10470
intro 10471
mp 10408 2494 2494
intro 10473
intro 10474
mp 10415 2494 10475
intro 10476
dne 10477
mp 10408 10472 10478
intro 10479
mp 10416 10480 2494
mp 10431 2494 10481
intro 10482
gen 10483
mp 10418 10420 10484
intro 10485
dne 10486
subst 10403 208 5 10404 10487
mp 10400 2494 10488
intro 10489
gen 10490
mp 211 10397 10491
intro 10492
dne 10493
intro 10494
gen 10495
gen 10496
mp 1658 10395 10497
intro 10498
mp 102 2494 7097
spec 92 1 2494
mp 92 2494 10501
gen 4336
mp 1637 10502 10503
intro 10504
mp 1640 10500 10505
intro 10506
gen 10507
mp 1644 10499 10508
intro 10509
spec 229 1 2494
spec 228 0 10511
mp 1632 10512 2494
mp 112 10513 4032
intro 10514
gen 10515
mp 1634 10510 10516
intro 10517
imp 2174 2136
imp 10519 89
imp 10520 89
all 10521
imp 10522 89
imp 10523 2150
imp 10524 89
imp 10525 89
imp 2300 10526
imp 10527 89
imp 10528 89
imp 2159 10529
imp 10530 89
imp 4156 2302
imp 10532 89
imp 10533 89
all 10534
imp 10535 89
imp 10536 2310
imp 10537 89
imp 10538 89
imp 4142 10539
imp 10540 89
imp 10541 89
imp 4141 10542
imp 10543 89
= 17 142
imp 10544 10545
imp 10531 10546
imp 2851 2810
imp 10548 89
imp 10549 89
all 10550
imp 10551 89
imp 10552 2819
imp 10553 89
imp 10554 89
imp 3015 10555
imp 10556 89
imp 10557 89
imp 2836 10558
imp 10559 89
imp 10560 4193
imp 4909 10561
all 10562
all 10563
imp 2971 1350
= 1058 810
imp 10566 89
imp 2930 10567
imp 10568 89
imp 10569 89
all 10570
imp 10571 89
= 2944 127
imp 10573 89
all 10574
imp 10575 89
imp 10576 89
imp 2994 10577
imp 2942 10578
imp 10579 89
imp 10572 10580
imp 10581 89
imp 10582 89
imp 10565 10583
imp 10584 89
imp 10585 89
imp 2897 10586
imp 10587 89
imp 3029 2988
imp 10589 89
imp 10590 89
all 10591
imp 10592 89
imp 10593 2997
imp 10594 89
imp 10595 89
imp 6373 10596
imp 10597 89
imp 10598 89
imp 3014 10599
imp 10600 89
imp 10601 1610
imp 10588 10602
all 10603
all 10604
all 10605
imp 3109 1543
imp 10607 89
imp 10608 89
all 10609
imp 10610 89
= 3123 127
imp 10612 89
all 10613
imp 10614 89
imp 10615 89
imp 1553 10616
imp 3121 10617
imp 10618 89
imp 10611 10619
imp 10620 89
imp 10621 89
imp 1510 10622
imp 10623 89
imp 10624 89
imp 3075 10625
imp 10626 89
imp 3223 1610
imp 10627 10628
all 10629
all 10630
all 10631
all 10632
spec 1617 282 2494
spec 10633 142 10634
spec 10606 5 10635
spec 10564 1 10636
spec 4236 127 10637
spec 10547 17 10638
mp 1609 10639 2494
mp 1570 10640 2494
mp 7733 2494 10641
intro 10642
gen 10643
mp 1620 2494 10644
intro 10645
dne 10646
intro 10647
gen 10648
intro 10649
gen 10650
gen 10651
gen 10652
gen 10653
mp 1629 10518 10654
intro 10655
imp 1507 89
= 8 282
imp 10658 89
all 10659
imp 10660 89
imp 10661 10030
imp 4012 10662
spec 229 127 2494
spec 10663 5 10664
imp 1541 1978
all 10666
imp 10667 1329
imp 1329 10667
imp 10669 89
imp 10668 10670
imp 1586 1587
all 10672
imp 2174 2301
all 10674
imp 4156 2369
all 10676
imp 10677 8238
imp 8238 10677
imp 10679 89
imp 10678 10680
imp 10681 89
imp 2184 10682
imp 10675 10683
imp 2096 10684
imp 2083 10685
imp 2653 2611
all 10687
imp 2704 2523
all 10689
all 10690
imp 10691 2741
imp 10692 89
imp 10693 89
imp 262 10694
imp 10695 89
imp 10696 89
all 10697
imp 10698 89
imp 10699 89
all 10700
imp 10701 89
imp 10702 2087
all 10703
= 1503 17
imp 10705 89
all 10706
imp 10707 89
imp 10704 10708
imp 10708 10704
imp 10710 89
imp 10709 10711
imp 10712 89
imp 2573 10713
imp 10688 10714
imp 2618 10715
imp 2566 10716
all 10717
imp 2851 1280
all 10719
imp 5092 2721
all 10721
all 10722
imp 10723 5112
imp 10724 89
imp 10725 89
imp 262 10726
imp 10727 89
imp 10728 89
all 10729
imp 10730 89
imp 10731 89
all 10732
imp 10733 89
imp 10734 584
all 10735
= 2097 17
imp 10737 89
all 10738
imp 10739 89
imp 10736 10740
imp 10740 10736
imp 10742 89
imp 10741 10743
imp 10744 89
imp 2771 10745
imp 10720 10746
imp 1234 10747
imp 2764 10748
all 10749
all 10750
imp 3029 1280
all 10752
imp 2930 584
all 10754
imp 10755 1329
imp 1329 10755
imp 10757 89
imp 10756 10758
imp 10759 89
imp 2949 10760
imp 10753 10761
imp 1234 10762
imp 2942 10763
all 10764
all 10765
all 10766
spec 1342 282 2494
spec 10767 127 10768
spec 10751 142 10769
spec 10718 5 10770
spec 10686 1 10771
= 2097 5
imp 10773 89
all 10774
imp 10775 89
imp 10776 89
imp 10777 8011
spec 646 282 2494
spec 10778 51 10779
mp 10657 10780 2494
mp 1552 10772 10781
mp 1553 10782 2494
imp 2318 10675
imp 4233 10688
all 10785
imp 2851 1418
imp 10787 89
imp 10788 89
all 10789
imp 10790 89
imp 1234 2771
imp 2764 10792
imp 10793 89
imp 10791 10794
imp 10795 89
imp 10796 89
imp 1417 10797
imp 10798 89
imp 10799 89
imp 2836 10800
imp 10801 89
imp 10802 10720
all 10803
all 10804
spec 1449 282 2494
spec 10805 142 10806
spec 10786 5 10807
spec 10784 1 10808
mp 1609 10809 2494
mp 10673 10783 10810
imp 2318 2309
imp 4233 2620
all 10813
imp 10802 10793
all 10815
all 10816
spec 1454 282 2494
spec 10817 142 10818
spec 10814 5 10819
spec 10812 1 10820
mp 1609 10821 2494
mp 1552 10822 10781
mp 1553 10823 2494
mp 1598 10811 10824
mp 10668 2494 2494
intro 10826
intro 10827
mp 10671 10825 10828
intro 10829
dne 10830
imp 10544 10677
imp 2653 2087
all 10833
imp 4233 10834
all 10835
imp 2851 584
all 10837
imp 10802 10838
all 10839
all 10840
spec 1461 282 2494
spec 10841 142 10842
spec 10836 127 10843
spec 10832 17 10844
mp 1570 10845 2494
mp 10667 10831 10846
mp 1329 10665 10847
imp 1586 1978
all 10849
imp 10850 7216
imp 7216 10850
imp 10852 89
imp 10851 10853
imp 1541 1542
all 10855
imp 4156 2301
all 10857
imp 2174 2369
all 10859
imp 10860 8234
imp 8234 10860
imp 10862 89
imp 10861 10863
imp 10864 89
imp 2184 10865
imp 10858 10866
imp 2096 10867
imp 2083 10868
imp 2610 2087
all 10870
imp 10871 1329
imp 1329 10871
imp 10873 89
imp 10872 10874
imp 10875 89
imp 2573 10876
imp 10688 10877
imp 2618 10878
imp 2566 10879
all 10880
imp 4891 584
all 10882
imp 10883 4008
imp 4008 10883
imp 10885 89
imp 10884 10886
imp 10887 89
imp 2771 10888
imp 10720 10889
imp 1234 10890
imp 2764 10891
all 10892
all 10893
spec 10767 5 10768
spec 10894 142 10895
spec 10881 127 10896
spec 10869 17 10897
mp 1552 10898 10781
mp 1553 10899 2494
imp 10544 10858
spec 10786 127 10807
spec 10901 17 10902
mp 1570 10903 2494
mp 10856 10900 10904
imp 10544 2309
spec 10814 127 10819
spec 10906 17 10907
mp 1570 10908 2494
mp 1552 10909 10781
mp 1553 10910 2494
mp 1559 10905 10911
mp 10851 2494 2494
intro 10913
intro 10914
mp 10854 10912 10915
intro 10916
dne 10917
imp 2318 10860
spec 10836 5 10843
spec 10919 1 10920
mp 1609 10921 2494
mp 10850 10918 10922
mp 7216 10848 10923
mp 1610 2494 10924
intro 10925
imp 1586 1471
imp 10927 89
imp 10928 89
all 10929
imp 10930 89
imp 1481 1598
imp 1552 10932
imp 10933 89
imp 10931 10934
imp 10935 89
imp 10936 89
imp 1469 10937
imp 10938 89
imp 10939 89
imp 1571 10940
imp 10941 89
imp 3690 1233
imp 3563 1415
all 10944
spec 1496 282 2494
spec 10945 5 10946
spec 10943 1 10947
imp 206 1233
= 1379 5
imp 10950 89
imp 2174 10951
imp 10952 89
imp 10953 89
all 10954
imp 10955 89
imp 207 2147
imp 2083 10957
imp 10958 89
imp 10956 10959
imp 10960 89
imp 10961 89
imp 10949 10962
imp 10963 89
imp 10964 89
imp 2159 10965
imp 10966 89
subst 10967 142 0 2494 2494
mp 10942 10948 10968
subst 1622 5 0 10969 3522
imp 7091 89
imp 1541 10971
imp 10972 89
imp 10973 89
all 10974
imp 10975 89
imp 1481 1559
imp 1552 10977
imp 10978 89
imp 10976 10979
imp 10980 89
imp 10981 89
imp 3622 10982
imp 10983 89
imp 10984 89
imp 1508 10985
imp 10986 89
imp 1468 1509
imp 4156 1471
imp 10989 89
imp 10990 89
all 10991
imp 10992 89
imp 10993 3533
imp 10994 89
imp 10995 89
imp 10988 10996
imp 10997 89
imp 10998 89
imp 4141 10999
imp 11000 89
imp 11001 1509
spec 10945 127 10946
spec 11002 17 11003
imp 206 1509
= 3745 5
imp 11006 89
imp 4156 11007
imp 11008 89
imp 11009 89
all 11010
imp 11011 89
= 2142 142
imp 11013 89
all 11014
imp 11015 89
imp 11016 89
imp 207 11017
imp 2083 11018
imp 11019 89
imp 11012 11020
imp 11021 89
imp 11022 89
imp 11005 11023
imp 11024 89
imp 11025 89
imp 4141 11026
imp 11027 89
subst 11028 142 0 2494 2494
mp 10987 11004 11029
subst 10030 0 5 10970 11030
mp 1610 2494 11031
intro 11032
mp 1553 10926 11033
intro 11034
dne 11035
mp 1610 2494 11036
intro 11037
imp 2318 2159
imp 4233 2638
all 11040
imp 10802 2836
all 11042
all 11043
spec 1501 282 2494
spec 11044 142 11045
spec 11041 5 11046
spec 11039 1 11047
mp 1609 11048 2494
mp 1507 11049 2494
subst 1622 5 0 11050 3522
imp 10544 4141
spec 11041 127 11046
spec 11052 17 11053
mp 1570 11054 2494
mp 1507 11055 2494
subst 10030 0 5 11051 11056
mp 1610 2494 11057
intro 11058
mp 10657 11038 11059
intro 11060
dne 11061
intro 11062
intro 11063
gen 11064
gen 11065
gen 11066
gen 11067
gen 11068
gen 11069
mp 1618 10656 11070
intro 11071
mp 1414 2494 2494
intro 11073
mp 1435 2494 2494
intro 11075
intro 11076
mp 1437 2494 11077
intro 11078
dne 11079
mp 1435 11074 11080
intro 11081
mp 1423 2494 2494
intro 11083
intro 11084
mp 1437 2494 11085
intro 11086
dne 11087
mp 1423 11082 11088
intro 11089
mp 1438 2494 2494
intro 11091
intro 11092
mp 1440 2494 11093
intro 11094
dne 11095
mp 1438 11090 11096
intro 11097
mp 1417 2494 2494
intro 11099
intro 11100
mp 1440 2494 11101
intro 11102
dne 11103
mp 1417 11098 11104
intro 11105
mp 1441 2494 2494
intro 11107
intro 11108
mp 1443 2494 11109
intro 11110
dne 11111
mp 1441 11106 11112
intro 11113
mp 1416 2494 2494
intro 11115
intro 11116
mp 1443 2494 11117
intro 11118
dne 11119
mp 1416 11114 11120
intro 11121
mp 1444 11122 2494
intro 11123
intro 11124
gen 11125
gen 11126
gen 11127
gen 11128
mp 1502 11072 11129
intro 11130
mp 1468 2494 4035
intro 11132
mp 1484 2494 2494
intro 11134
intro 11135
mp 1486 2494 11136
intro 11137
dne 11138
mp 1484 11133 11139
intro 11140
mp 1476 2494 2494
intro 11142
intro 11143
mp 1486 2494 11144
intro 11145
dne 11146
mp 1476 11141 11147
intro 11148
mp 1487 2494 2494
intro 11150
intro 11151
mp 1489 2494 11152
intro 11153
dne 11154
mp 1487 11149 11155
intro 11156
mp 1469 2494 2494
intro 11158
intro 11159
mp 1489 2494 11160
intro 11161
dne 11162
mp 1469 11157 11163
intro 11164
mp 1490 2494 2494
intro 11166
intro 11167
mp 1492 2494 11168
intro 11169
dne 11170
mp 1490 11165 11171
intro 11172
mp 1467 2494 2494
intro 11174
intro 11175
mp 1492 2494 11176
intro 11177
dne 11178
mp 1467 11173 11179
intro 11180
mp 1493 11181 2494
intro 11182
gen 11183
gen 11184
gen 11185
mp 1497 11131 11186
intro 11187
spec 582 5 2494
imp 1378 1380
imp 1570 11190
imp 4156 2136
imp 11192 89
imp 11193 89
all 11194
imp 11195 89
imp 11196 2150
imp 11197 89
imp 11198 89
imp 4142 11199
imp 11200 89
imp 11201 89
imp 4141 11202
imp 11203 89
imp 1541 1587
imp 11204 11205
all 11206
imp 2595 1233
imp 3588 4854
imp 11209 89
imp 11210 89
all 11211
imp 11212 89
imp 11213 4867
imp 11214 89
imp 11215 89
imp 11208 11216
imp 11217 89
imp 11218 89
imp 3573 11219
imp 11220 89
imp 2336 2301
imp 11221 11222
all 11223
all 11224
imp 2808 1381
imp 11226 89
imp 11227 89
all 11228
imp 11229 89
= 2766 17
imp 11231 89
all 11232
imp 11233 89
imp 11234 89
imp 1387 11235
imp 2764 11236
imp 11237 89
imp 11230 11238
imp 11239 89
imp 11240 89
imp 1351 11241
imp 11242 89
imp 11243 89
imp 2792 11244
imp 11245 89
imp 2653 1280
imp 11246 11247
all 11248
all 11249
all 11250
spec 1409 142 2494
spec 11251 127 11252
spec 11225 17 11253
spec 11207 5 11254
spec 11191 1 11255
mp 1403 11256 2494
mp 1224 11257 2494
mp 1280 11189 11258
intro 11259
intro 11260
gen 11261
intro 11262
gen 11263
gen 11264
gen 11265
gen 11266
mp 1462 11188 11267
intro 11268
mp 1427 2494 2494
mp 1234 11270 2494
intro 11271
mp 1435 11272 11080
intro 11273
mp 1423 11274 11088
intro 11275
mp 1438 11276 11096
intro 11277
mp 1417 11278 11104
intro 11279
mp 1441 11280 11112
intro 11281
mp 1416 11282 11120
intro 11283
mp 1444 11284 2494
intro 11285
intro 11286
intro 11287
gen 11288
gen 11289
gen 11290
gen 11291
mp 1455 11269 11292
intro 11293
intro 11258
gen 11295
intro 11296
gen 11297
gen 11298
gen 11299
gen 11300
mp 1450 11294 11301
intro 11302
= 6123 142
imp 1354 1199
imp 11305 89
imp 11306 89
imp 262 11307
imp 11308 89
imp 11309 89
all 11310
imp 11311 89
imp 11312 89
all 11313
imp 11314 89
= 649 1298
imp 11316 89
all 11317
imp 11318 89
+ 1303 142
= 17 11320
imp 11321 89
all 11322
imp 11323 89
imp 11324 89
imp 11319 11325
imp 11326 89
imp 11327 89
imp 1530 11328
imp 11329 89
imp 11330 89
imp 262 11331
imp 11332 89
imp 11333 89
all 11334
imp 11335 89
imp 11336 89
all 11337
imp 11338 89
imp 1541 119
imp 11339 11340
imp 4145 5987
imp 11342 89
imp 11343 89
imp 262 11344
imp 11345 89
imp 11346 89
all 11347
imp 11348 89
imp 11349 89
all 11350
imp 11351 89
imp 4156 119
imp 11352 11353
all 11354
imp 2642 1082
imp 11356 89
imp 11357 89
imp 262 11358
imp 11359 89
imp 11360 89
all 11361
imp 11362 89
imp 11363 89
all 11364
imp 11365 89
imp 2653 119
imp 11366 11367
all 11368
all 11369
spec 1098 282 2494
spec 11370 127 11371
spec 11355 1 11372
spec 11341 5 11373
mp 1378 11374 2494
mp 11315 11375 2494
subst 1542 1 5 11376 2494
intro 11377
mp 1380 2494 2494
intro 11379
intro 11380
mp 1382 2494 11381
intro 11382
dne 11383
mp 1380 11378 11384
intro 11385
mp 1378 2494 2494
intro 11387
intro 11388
mp 1382 2494 11389
intro 11390
dne 11391
mp 1378 11386 11392
intro 11393
mp 1383 11394 2494
mp 11304 2494 11395
intro 11396
gen 11397
mp 1385 2494 11398
intro 11399
dne 11400
intro 11401
mp 1394 2494 2494
intro 11403
intro 11404
mp 1396 2494 11405
intro 11406
dne 11407
mp 1394 11402 11408
intro 11409
mp 1386 2494 2494
intro 11411
intro 11412
mp 1396 2494 11413
intro 11414
dne 11415
mp 1386 11410 11416
intro 11417
mp 1397 2494 2494
intro 11419
intro 11420
mp 1399 2494 11421
intro 11422
dne 11423
mp 1397 11418 11424
intro 11425
mp 1351 2494 2494
intro 11427
intro 11428
mp 1399 2494 11429
intro 11430
dne 11431
mp 1351 11426 11432
intro 11433
mp 1400 2494 2494
intro 11435
intro 11436
mp 1402 2494 11437
intro 11438
dne 11439
mp 1400 11434 11440
intro 11441
mp 1349 2494 2494
intro 11443
intro 11444
mp 1402 2494 11445
intro 11446
dne 11447
mp 1349 11442 11448
intro 11449
mp 1403 11450 2494
intro 11451
intro 11452
gen 11453
gen 11454
gen 11455
gen 11456
gen 11457
mp 1410 11303 11458
intro 11459
imp 1279 89
all 11461
imp 770 1527
all 11463
all 11464
imp 11465 864
imp 11466 89
imp 11467 89
imp 262 11468
imp 11469 89
imp 11470 89
all 11471
imp 11472 89
imp 11473 89
all 11474
imp 11475 89
imp 11476 89
all 11477
imp 11478 89
spec 922 142 2494
spec 11479 5 11480
imp 2506 1527
all 11482
all 11483
imp 11484 2543
imp 11485 89
imp 11486 89
imp 262 11487
imp 11488 89
imp 11489 89
all 11490
imp 11491 89
imp 11492 89
all 11493
imp 11494 89
imp 11495 89
all 11496
imp 770 2120
all 11498
all 11499
imp 11500 864
imp 11501 89
imp 11502 89
imp 262 11503
imp 11504 89
imp 11505 89
all 11506
imp 11507 89
imp 11508 89
all 11509
imp 11510 89
imp 11511 89
all 11512
imp 11513 89
spec 922 282 2494
spec 11514 142 11515
= 9223 282
imp 11517 89
all 11518
imp 11519 89
= 9223 1998
imp 11521 89
all 11522
imp 11523 89
* 9388 1
= 11525 163
imp 11526 89
all 11527
imp 11528 89
imp 11529 2572
imp 1234 11530
* 161 1
= 11532 1776
imp 11533 89
all 11534
imp 11535 89
imp 11536 927
imp 1387 11537
all 11538
spec 1243 5 2494
spec 11539 599 11540
spec 11531 17 11541
subst 7090 6123 142 2494 7095
subst 8247 6123 0 7093 11543
mp 1509 2494 11544
intro 11545
mp 2277 11542 11546
= 11525 5
imp 11548 89
all 11549
imp 11550 89
subst 11551 142 6123 11543 2494
mp 11524 11547 11552
mp 4167 2494 11553
intro 11554
= 9223 5
imp 11556 89
all 11557
imp 11558 89
= 11525 17
imp 11560 89
all 11561
imp 11562 89
imp 927 11551
imp 11563 11564
* 9570 1
= 11566 17
imp 11567 89
all 11568
imp 11569 89
= 11566 5
imp 11571 89
all 11572
imp 11573 89
imp 927 11574
imp 11570 11575
all 11576
spec 935 937 2494
spec 11577 1 11578
spec 11565 142 11579
= 184 2527
imp 11581 89
all 11582
imp 11583 89
imp 11584 1527
all 11585
all 11586
s 9570
+ 11588 1
s 876
* 11590 5
s 11591
= 11589 11592
imp 11593 89
all 11594
imp 11595 89
* 1 11592
+ 11597 9570
= 17 11598
imp 11599 89
all 11600
imp 11601 89
imp 11602 89
imp 11596 11603
imp 11604 89
imp 11605 89
imp 11587 11606
imp 11607 89
imp 11608 89
imp 262 11609
imp 11610 89
imp 11611 89
all 11612
imp 11613 89
imp 11614 89
all 11615
imp 11616 89
= 649 599
imp 11618 89
all 11619
imp 11620 89
= 8278 606
imp 11622 89
all 11623
imp 11624 89
= 184 2725
imp 11626 89
all 11627
imp 11628 89
imp 11629 2120
all 11630
all 11631
* 282 1249
s 11633
+ 11634 1
s 1296
* 11636 5
s 11637
= 11635 11638
imp 11639 89
all 11640
imp 11641 89
* 1 11638
+ 11643 11633
= 17 11644
imp 11645 89
all 11646
imp 11647 89
imp 11648 89
imp 11642 11649
imp 11650 89
imp 11651 89
imp 11632 11652
imp 11653 89
imp 11654 89
imp 262 11655
imp 11656 89
imp 11657 89
all 11658
imp 11659 89
imp 11660 89
all 11661
imp 11662 89
imp 2704 2120
all 11664
all 11665
imp 11666 2741
imp 11667 89
imp 11668 89
imp 262 11669
imp 11670 89
imp 11671 89
all 11672
imp 11673 89
imp 11674 89
all 11675
imp 11676 89
imp 11677 11551
imp 11663 11678
imp 11625 11679
= 8331 777
imp 11681 89
all 11682
imp 11683 89
= 184 5096
imp 11685 89
all 11686
imp 11687 89
imp 11688 2523
all 11689
all 11690
s 2527
* 11692 5
s 11693
= 649 11694
imp 11695 89
all 11696
imp 11697 89
* 1 11694
+ 11699 142
= 17 11700
imp 11701 89
all 11702
imp 11703 89
imp 11704 89
imp 11698 11705
imp 11706 89
imp 11707 89
imp 11691 11708
imp 11709 89
imp 11710 89
imp 262 11711
imp 11712 89
imp 11713 89
all 11714
imp 11715 89
imp 11716 89
all 11717
imp 11718 89
imp 5092 2523
all 11720
all 11721
imp 11722 5112
imp 11723 89
imp 11724 89
imp 262 11725
imp 11726 89
imp 11727 89
all 11728
imp 11729 89
imp 11730 89
all 11731
imp 11732 89
imp 11733 927
imp 11719 11734
imp 11684 11735
all 11736
= 8344 127
imp 11738 89
all 11739
imp 11740 89
s 1511
= 184 11742
imp 11743 89
all 11744
imp 11745 89
imp 11746 2721
all 11747
all 11748
s 2725
* 11750 5
s 11751
= 649 11752
imp 11753 89
all 11754
imp 11755 89
* 1 11752
+ 11757 142
= 17 11758
imp 11759 89
all 11760
imp 11761 89
imp 11762 89
imp 11756 11763
imp 11764 89
imp 11765 89
imp 11749 11766
imp 11767 89
imp 11768 89
imp 262 11769
imp 11770 89
imp 11771 89
all 11772
imp 11773 89
imp 11774 89
all 11775
imp 11776 89
imp 2851 927
imp 11777 11778
imp 11741 11779
all 11780
all 11781
imp 2975 1199
imp 11783 89
imp 11784 89
imp 262 11785
imp 11786 89
imp 11787 89
all 11788
imp 11789 89
imp 11790 89
all 11791
imp 11792 89
imp 3029 927
imp 11793 11794
imp 147 11795
all 11796
all 11797
all 11798
spec 1231 599 2494
spec 11799 386 11800
spec 11782 282 11801
spec 11737 937 11802
spec 11680 1 11803
= 1503 142
imp 11805 89
all 11806
imp 11807 89
imp 11808 89
spec 10778 127 10779
mp 11809 11810 2494
mp 11621 11804 11811
imp 1180 1527
all 11813
all 11814
imp 11815 1199
imp 11816 89
imp 11817 89
imp 262 11818
imp 11819 89
imp 11820 89
all 11821
imp 11822 89
imp 11823 89
all 11824
imp 11825 89
* 127 1249
s 11827
+ 11828 1
= 11829 11638
imp 11830 89
all 11831
imp 11832 89
+ 11643 11827
= 17 11834
imp 11835 89
all 11836
imp 11837 89
imp 11838 89
imp 11833 11839
imp 11840 89
imp 11841 89
imp 11632 11842
imp 11843 89
imp 11844 89
imp 262 11845
imp 11846 89
imp 11847 89
all 11848
imp 11849 89
imp 11850 89
all 11851
imp 11852 89
imp 2134 11853
imp 770 2523
all 11855
all 11856
imp 11857 864
imp 11858 89
imp 11859 89
imp 262 11860
imp 11861 89
imp 11862 89
all 11863
imp 11864 89
imp 11865 89
all 11866
imp 11867 89
imp 880 2523
all 11869
all 11870
* 127 1511
s 11872
+ 11873 1
= 11874 889
imp 11875 89
all 11876
imp 11877 89
+ 894 11872
= 17 11879
imp 11880 89
all 11881
imp 11882 89
imp 11883 89
imp 11878 11884
imp 11885 89
imp 11886 89
imp 11871 11887
imp 11888 89
imp 11889 89
imp 262 11890
imp 11891 89
imp 11892 89
all 11893
imp 11894 89
imp 11895 89
all 11896
imp 11897 89
imp 11868 11898
all 11899
spec 917 599 2494
spec 11900 127 11901
spec 11854 5 11902
mp 11826 11903 2494
mp 11617 11812 11904
mp 11495 11905 2494
mp 11559 11580 11906
imp 11677 1978
spec 11908 1 2494
mp 11495 11909 2494
mp 455 11907 11910
mp 11520 11555 11911
intro 11912
imp 2134 1542
spec 11914 5 2494
mp 11826 11915 2494
mp 11304 11913 11916
mp 89 2494 11917
intro 11918
gen 11919
mp 11497 11516 11920
intro 11921
dne 11922
mp 89 2494 11923
intro 11924
gen 11925
mp 11462 11481 11926
intro 11927
dne 11928
intro 11929
dne 11930
intro 11931
mp 1330 2494 11932
imp 11815 1367
imp 11934 89
imp 11935 89
imp 262 11936
imp 11937 89
imp 11938 89
all 11939
imp 11940 89
imp 11941 89
all 11942
imp 11943 89
imp 11944 89
all 11945
spec 11514 17 11515
imp 927 1432
imp 9873 11948
all 11949
spec 935 5 2494
spec 11950 1 11951
spec 933 142 11952
imp 11484 5987
imp 11954 89
imp 11955 89
imp 262 11956
imp 11957 89
imp 11958 89
all 11959
imp 11960 89
imp 11961 89
all 11962
imp 11963 89
= 2097 282
imp 11965 89
all 11966
imp 11967 89
= 8278 2727
imp 11969 89
all 11970
imp 11971 89
+ 2732 282
= 17 11973
imp 11974 89
all 11975
imp 11976 89
imp 11977 89
imp 11972 11978
imp 11979 89
imp 11980 89
imp 11666 11981
imp 11982 89
imp 11983 89
imp 262 11984
imp 11985 89
imp 11986 89
all 11987
imp 11988 89
imp 11989 89
all 11990
imp 11991 89
imp 2134 931
imp 11992 11993
imp 11968 11994
= 2495 599
imp 11996 89
all 11997
imp 11998 89
= 649 5098
imp 12000 89
all 12001
imp 12002 89
+ 5103 142
= 17 12004
imp 12005 89
all 12006
imp 12007 89
imp 12008 89
imp 12003 12009
imp 12010 89
imp 12011 89
imp 11722 12012
imp 12013 89
imp 12014 89
imp 262 12015
imp 12016 89
imp 12017 89
all 12018
imp 12019 89
imp 12020 89
all 12021
imp 12022 89
imp 2554 927
imp 12023 12024
imp 11999 12025
all 12026
= 2693 127
imp 12028 89
all 12029
imp 12030 89
= 184 2507
imp 12032 89
all 12033
imp 12034 89
imp 12035 2721
all 12036
all 12037
* 11742 5
s 12039
= 649 12040
imp 12041 89
all 12042
imp 12043 89
* 1 12040
+ 12045 142
= 17 12046
imp 12047 89
all 12048
imp 12049 89
imp 12050 89
imp 12044 12051
imp 12052 89
imp 12053 89
imp 12038 12054
imp 12055 89
imp 12056 89
imp 262 12057
imp 12058 89
imp 12059 89
all 12060
imp 12061 89
imp 12062 89
all 12063
imp 12064 89
imp 12065 11778
imp 12031 12066
all 12067
all 12068
spec 11799 282 11800
spec 12069 127 12070
spec 12027 5 12071
spec 11995 1 12072
mp 11808 12073 2494
mp 11964 12074 2494
mp 11944 12075 2494
mp 927 11953 12076
spec 453 17 2494
spec 11914 1 2494
mp 11944 12079 2494
mp 1380 12078 12080
intro 12081
mp 455 12077 12082
mp 8684 2494 12083
intro 12084
gen 12085
mp 11946 11947 12086
intro 12087
dne 12088
intro 12089
gen 12090
intro 12091
mp 1331 11933 12092
intro 12093
intro 12094
intro 12095
intro 12096
intro 12097
gen 12098
gen 12099
gen 12100
gen 12101
gen 12102
mp 1343 11460 12103
intro 12104
spec 343 1 2494
= 142 208
imp 12107 89
all 12108
spec 213 127 2494
mp 1387 12110 2494
= 163 17
* 163 208
= 12113 235
* 161 208
* 127 208
= 12115 12116
= 161 127
imp 12117 12118
* 1138 208
= 12120 236
= 1138 5
imp 12121 12122
all 12123
spec 244 163 2494
spec 12124 17 12125
spec 12119 1 12126
= 11532 341
* 161 282
= 12129 1
* 2199 17
= 12131 1
= 1283 8435
spec 66 142 2494
spec 12133 17 12134
subst 12132 161 1993 12135 2494
= 1 12131
* 6917 17
= 12138 1
* 142 1988
= 12140 1
* 6097 142
spec 6199 142 6200
= 12129 8435
spec 6159 5 6160
refl 7146
law 12146
subst 12144 163 6097 12145 12147
= 1 12129
* 142 70
= 11532 12150
spec 6186 5 6187
spec 12151 142 12152
subst 12149 7146 7137 12153 12147
subst 12141 7146 12142 12148 12154
subst 12141 12142 6119 12143 12155
* 142 6984
= 12157 1428
spec 12133 5 12134
refl 7160
law 12160
subst 12158 1776 6166 12159 12161
* 6917 1
* 142 1283
= 12163 12164
spec 6186 142 6187
spec 12165 5 12166
subst 12139 7160 7137 12162 12167
subst 12139 7137 6119 12156 12168
= 12131 1379
spec 12133 127 12134
refl 7120
law 12172
subst 12170 1870 6118 12171 12173
subst 12132 7134 6119 12169 12174
subst 12137 7120 6119 12175 12173
subst 12130 12142 6119 12143 12148
subst 12130 6119 7120 12176 12177
subst 12130 7120 1993 12136 12178
subst 12128 142 208 2494 12179
mp 12114 12127 12180
mp 12112 2494 12181
intro 12182
gen 12183
mp 12109 12111 12184
intro 12185
dne 12186
mp 924 12106 12187
intro 12188
mp 345 2494 12189
intro 12190
gen 12191
mp 1238 2494 12192
intro 12193
dne 12194
intro 12195
intro 12196
gen 12197
gen 12198
gen 12199
mp 1244 12105 12200
intro 12201
spec 11514 1 11515
= 8278 1298
imp 12204 89
all 12205
imp 12206 89
+ 1303 282
= 17 12208
imp 12209 89
all 12210
imp 12211 89
imp 12212 89
imp 12207 12213
imp 12214 89
imp 12215 89
imp 1530 12216
imp 12217 89
imp 12218 89
imp 262 12219
imp 12220 89
imp 12221 89
all 12222
imp 12223 89
imp 12224 89
all 12225
imp 12226 89
= 5943 1298
imp 12228 89
all 12229
imp 12230 89
+ 1303 5941
= 17 12232
imp 12233 89
all 12234
imp 12235 89
imp 12236 89
imp 12231 12237
imp 12238 89
imp 12239 89
imp 1530 12240
imp 12241 89
imp 12242 89
imp 262 12243
imp 12244 89
imp 12245 89
all 12246
imp 12247 89
imp 12248 89
all 12249
imp 12250 89
* 606 142
s 12252
+ 12253 1
= 12254 2529
imp 12255 89
all 12256
imp 12257 89
+ 2534 12252
= 17 12259
imp 12260 89
all 12261
imp 12262 89
imp 12263 89
imp 12258 12264
imp 12265 89
imp 12266 89
imp 4145 12267
imp 12268 89
imp 12269 89
imp 262 12270
imp 12271 89
imp 12272 89
all 12273
imp 12274 89
imp 12275 89
all 12276
imp 12277 89
imp 4156 9827
imp 12278 12279
= 649 2727
imp 12281 89
all 12282
imp 12283 89
+ 2732 142
= 17 12285
imp 12286 89
all 12287
imp 12288 89
imp 12289 89
imp 12284 12290
imp 12291 89
imp 12292 89
imp 10691 12293
imp 12294 89
imp 12295 89
imp 262 12296
imp 12297 89
imp 12298 89
all 12299
imp 12300 89
imp 12301 89
all 12302
imp 12303 89
imp 10702 119
imp 12304 12305
all 12306
imp 2840 1082
imp 12308 89
imp 12309 89
imp 262 12310
imp 12311 89
imp 12312 89
all 12313
imp 12314 89
imp 12315 89
all 12316
imp 12317 89
imp 2851 119
imp 12318 12319
all 12320
all 12321
spec 1098 599 2494
spec 12322 142 12323
spec 12307 341 12324
spec 12280 17 12325
imp 598 2120
all 12327
all 12328
s 8283
= 12254 12330
imp 12331 89
all 12332
imp 12333 89
* 1 12330
+ 12335 12252
= 17 12336
imp 12337 89
all 12338
imp 12339 89
imp 12340 89
imp 12334 12341
imp 12342 89
imp 12343 89
imp 12329 12344
imp 12345 89
imp 12346 89
imp 262 12347
imp 12348 89
imp 12349 89
all 12350
imp 12351 89
imp 12352 89
all 12353
imp 12354 89
+ 1511 606
= 184 12356
imp 12357 89
all 12358
imp 12359 89
imp 12360 2120
all 12361
all 12362
s 9021
+ 12364 1
+ 810 282
s 12366
* 12367 5
s 12368
= 12365 12369
imp 12370 89
all 12371
imp 12372 89
* 1 12369
+ 12374 9021
= 17 12375
imp 12376 89
all 12377
imp 12378 89
imp 12379 89
imp 12373 12380
imp 12381 89
imp 12382 89
imp 12363 12383
imp 12384 89
imp 12385 89
imp 262 12386
imp 12387 89
imp 12388 89
all 12389
imp 12390 89
imp 12391 89
all 12392
imp 12393 89
imp 2336 12394
imp 5937 2523
all 12396
all 12397
s 8053
+ 12399 1
= 12400 5947
imp 12401 89
all 12402
imp 12403 89
+ 5952 8053
= 17 12405
imp 12406 89
all 12407
imp 12408 89
imp 12409 89
imp 12404 12410
imp 12411 89
imp 12412 89
imp 12398 12413
imp 12414 89
imp 12415 89
imp 262 12416
imp 12417 89
imp 12418 89
all 12419
imp 12420 89
imp 12421 89
all 12422
imp 12423 89
imp 11868 12424
all 12425
= 8331 2529
imp 12427 89
all 12428
imp 12429 89
+ 2534 599
= 17 12431
imp 12432 89
all 12433
imp 12434 89
imp 12435 89
imp 12430 12436
imp 12437 89
imp 12438 89
imp 11484 12439
imp 12440 89
imp 12441 89
imp 262 12442
imp 12443 89
imp 12444 89
all 12445
imp 12446 89
imp 12447 89
all 12448
imp 12449 89
imp 770 2721
all 12451
all 12452
imp 12453 864
imp 12454 89
imp 12455 89
imp 262 12456
imp 12457 89
imp 12458 89
all 12459
imp 12460 89
imp 12461 89
all 12462
imp 12463 89
imp 6017 2721
all 12465
all 12466
imp 12467 6038
imp 12468 89
imp 12469 89
imp 262 12470
imp 12471 89
imp 12472 89
all 12473
imp 12474 89
imp 12475 89
all 12476
imp 12477 89
imp 12464 12478
all 12479
all 12480
imp 11677 12481
imp 1134 2916
all 12483
all 12484
imp 12485 1158
imp 12486 89
imp 12487 89
imp 262 12488
imp 12489 89
imp 12490 89
all 12491
imp 12492 89
imp 12493 89
all 12494
imp 12495 89
imp 5932 12496
all 12497
all 12498
imp 11868 12499
all 12500
spec 1175 599 2494
spec 12501 282 12502
spec 12482 127 12503
mp 12450 12504 2494
spec 12426 5 12505
spec 12395 1 12506
mp 11476 12507 2494
subst 12355 562 142 2494 12508
mp 12251 12326 12509
mp 12227 12510 2494
= 341 341
= 1428 1776
imp 12513 89
spec 12514 1 2494
mp 12512 12515 7047
intro 12516
subst 1287 341 17 12511 12517
mp 1802 2494 12518
intro 12519
gen 12520
mp 11478 12203 12521
intro 12522
dne 12523
mp 345 2494 12524
intro 12525
gen 12526
mp 146 2494 12527
intro 12528
dne 12529
intro 12530
intro 12531
intro 12532
gen 12533
gen 12534
gen 12535
gen 12536
gen 12537
mp 1232 12202 12538
intro 12539
imp 880 1115
all 12541
all 12542
imp 12543 996
imp 12544 89
imp 12545 89
imp 262 12546
imp 12547 89
imp 12548 89
all 12549
imp 12550 89
imp 12551 89
all 12552
imp 12553 89
+ 777 876
= 184 12555
imp 12556 89
all 12557
imp 12558 89
imp 12559 1115
all 12560
all 12561
+ 599 648
s 12563
* 12564 5
s 12565
= 1140 12566
imp 12567 89
all 12568
imp 12569 89
* 1 12566
+ 12571 1138
= 17 12572
imp 12573 89
all 12574
imp 12575 89
imp 12576 89
imp 12570 12577
imp 12578 89
imp 12579 89
imp 12562 12580
imp 12581 89
imp 12582 89
imp 262 12583
imp 12584 89
imp 12585 89
all 12586
imp 12587 89
imp 12588 89
all 12589
imp 12590 89
imp 12554 12591
all 12592
imp 1171 12593
all 12594
imp 4309 968
imp 12596 89
imp 12597 89
imp 262 12598
imp 12599 89
imp 12600 89
all 12601
imp 12602 89
imp 12603 89
all 12604
imp 12605 89
+ 606 0
= 184 12607
imp 12608 89
all 12609
imp 12610 89
imp 12611 1027
all 12612
all 12613
+ 282 0
s 12615
* 12616 5
s 12617
= 5863 12618
imp 12619 89
all 12620
imp 12621 89
* 1 12618
+ 12623 1870
= 17 12624
imp 12625 89
all 12626
imp 12627 89
imp 12628 89
imp 12622 12629
imp 12630 89
imp 12631 89
imp 12614 12632
imp 12633 89
imp 12634 89
imp 262 12635
imp 12636 89
imp 12637 89
all 12638
imp 12639 89
imp 12640 89
all 12641
imp 12642 89
imp 12606 12643
all 12644
ind 1171
+ 777 0
= 184 12647
imp 12648 89
all 12649
imp 12650 89
imp 12651 1115
all 12652
all 12653
+ 599 0
s 12655
* 12656 5
s 12657
= 752 12658
imp 12659 89
all 12660
imp 12661 89
* 1 12658
+ 12663 127
= 17 12664
imp 12665 89
all 12666
imp 12667 89
imp 12668 89
imp 12662 12669
imp 12670 89
imp 12671 89
imp 12654 12672
imp 12673 89
imp 12674 89
imp 262 12675
imp 12676 89
imp 12677 89
all 12678
imp 12679 89
imp 12680 89
all 12681
imp 12682 89
= 1 69
imp 4090 980
spec 982 127 2494
spec 12685 1 12686
mp 12606 12687 2494
subst 3525 1 51 12688 3613
spec 53 5 2494
subst 7254 51 1 12689 12690
refl 59
law 12692
subst 12684 59 5 12691 12693
imp 598 1115
all 12695
all 12696
= 8278 12330
imp 12698 89
all 12699
imp 12700 89
+ 12335 282
= 17 12702
imp 12703 89
all 12704
imp 12705 89
imp 12706 89
imp 12701 12707
imp 12708 89
imp 12709 89
imp 12697 12710
imp 12711 89
imp 12712 89
imp 262 12713
imp 12714 89
imp 12715 89
all 12716
imp 12717 89
imp 12718 89
all 12719
imp 12720 89
+ 17 0
= 1 7724
add0 17
law 12724
refl 12722
law 12726
subst 12723 12722 17 12725 12727
subst 12721 17 12722 12728 2494
subst 12683 5 59 12694 12729
intro 12730
gen 12731
mp 12645 12646 12732
= 5 8435
imp 12734 89
imp 1279 12735
imp 12736 89
imp 12737 89
all 12738
= 184 1296
imp 12740 89
all 12741
imp 12742 89
imp 12743 1265
all 12744
all 12745
s 650
* 12747 5
s 12748
= 752 12749
imp 12750 89
all 12751
imp 12752 89
* 1 12749
+ 12754 127
= 17 12755
imp 12756 89
all 12757
imp 12758 89
imp 12759 89
imp 12753 12760
imp 12761 89
imp 12762 89
imp 12746 12763
imp 12764 89
imp 12765 89
imp 262 12766
imp 12767 89
imp 12768 89
all 12769
imp 12770 89
imp 12771 89
all 12772
imp 12773 89
= 5 9058
imp 12775 89
imp 11944 12776
imp 12777 89
imp 12778 89
all 12779
imp 12780 89
imp 12774 12781
imp 880 1527
all 12783
all 12784
imp 12785 996
imp 12786 89
imp 12787 89
imp 262 12788
imp 12789 89
imp 12790 89
all 12791
imp 12792 89
imp 12793 89
all 12794
imp 12795 89
= 5 9051
imp 12797 89
imp 2336 12798
imp 12799 89
imp 12800 89
all 12801
imp 12802 89
imp 12796 12803
all 12804
spec 1068 142 2494
spec 12805 5 12806
spec 12782 1 12807
mp 12554 12808 2494
+ 810 1296
= 184 12810
imp 12811 89
all 12812
imp 12813 89
imp 12814 1265
all 12815
all 12816
* 599 142
s 12818
+ 12819 1
+ 606 650
s 12821
* 12822 5
s 12823
= 12820 12824
imp 12825 89
all 12826
imp 12827 89
* 1 12824
+ 12829 12818
= 17 12830
imp 12831 89
all 12832
imp 12833 89
imp 12834 89
imp 12828 12835
imp 12836 89
imp 12837 89
imp 12817 12838
imp 12839 89
imp 12840 89
imp 262 12841
imp 12842 89
imp 12843 89
all 12844
imp 12845 89
imp 12846 89
all 12847
imp 12848 89
+ 1249 2527
= 184 12850
imp 12851 89
all 12852
imp 12853 89
imp 12854 1527
all 12855
all 12856
s 12555
* 12858 5
s 12859
= 752 12860
imp 12861 89
all 12862
imp 12863 89
* 1 12860
+ 12865 127
= 17 12866
imp 12867 89
all 12868
imp 12869 89
imp 12870 89
imp 12864 12871
imp 12872 89
imp 12873 89
imp 12857 12874
imp 12875 89
imp 12876 89
imp 262 12877
imp 12878 89
imp 12879 89
all 12880
imp 12881 89
imp 12882 89
all 12883
imp 12884 89
* 341 282
* 1776 599
= 12887 1
* 127 8435
* 142 937
= 12890 1428
subst 1622 5 8435 2494 3522
refl 12889
law 12893
subst 12891 8435 5 12892 12894
* 1 884
= 1 12890
= 12890 1
* 1058 282
spec 6169 282 6170
= 12887 9058
refl 12886
law 12902
subst 12901 341 1058 6175 12903
= 1 12887
spec 6182 282 6188
subst 12905 12886 12889 12906 12903
subst 12898 12886 12899 12904 12907
subst 12898 12899 12896 12900 12908
subst 12897 12889 12896 12909 12894
subst 12888 12899 12896 12900 12904
subst 12888 12896 12889 12910 12911
subst 12888 12889 163 12895 12912
imp 598 1527
all 12914
all 12915
* 12252 810
s 12917
+ 12918 1
= 12919 12330
imp 12920 89
all 12921
imp 12922 89
+ 12335 12917
= 17 12924
imp 12925 89
all 12926
imp 12927 89
imp 12928 89
imp 12923 12929
imp 12930 89
imp 12931 89
imp 12916 12932
imp 12933 89
imp 12934 89
imp 262 12935
imp 12936 89
imp 12937 89
all 12938
imp 12939 89
imp 12940 89
all 12941
imp 12942 89
s 148
+ 142 183
+ 282 127
s 12946
= 12947 1
+ 51 9716
+ 282 386
= 1 12950
= 12950 1
+ 51 17
+ 142 12953
+ 51 127
+ 282 12955
= 12956 1
+ 51 148
+ 51 12946
= 12959 319
spec 9163 17 9164
refl 12958
law 12962
subst 12960 148 9716 12961 12963
+ 282 319
+ 51 1344
= 12965 12966
spec 9408 51 9409
spec 12967 17 12968
subst 12957 12958 12949 12964 12969
= 12950 1344
= 386 1
+ 17 51
spec 9452 51 9453
+ 127 51
= 1 12975
= 12975 1
s 12722
s 7724
= 12979 208
refl 12978
law 12981
subst 12980 12722 17 12725 12982
addS 17 0
law 12984
subst 12977 12978 183 12983 12985
refl 12973
law 12987
subst 12976 12973 183 12986 12988
subst 12972 12973 12953 12974 12989
refl 12945
law 12991
subst 12971 183 12953 12990 12992
subst 12952 12954 12949 12970 12993
subst 12951 12945 12949 12994 12992
+ 9716 51
+ 127 282
+ 12997 51
= 12998 1
+ 51 142
+ 17 13000
+ 127 319
+ 51 128
= 13002 13003
+ 142 8
+ 5 143
= 13005 13006
all 13007
spec 34 17 2494
spec 13008 51 13009
spec 13004 142 13010
+ 142 51
+ 17 13012
+ 282 51
+ 127 13014
= 13015 128
spec 9163 51 9164
refl 13013
law 13018
subst 13016 13012 13000 13017 13019
+ 12997 1
+ 127 1344
= 13021 13022
= 9927 13005
all 13024
spec 23 17 2494
spec 13025 142 13026
spec 13023 51 13027
subst 12999 13013 13001 13020 13028
subst 12999 13001 12949 13011 13029
s 9716
= 1 12998
+ 9716 0
s 13033
+ 12997 0
s 13035
= 13036 208
add0 9716
law 13038
refl 13034
law 13040
subst 13037 13033 9716 13039 13041
addS 9716 0
law 13043
subst 12999 13034 13031 13042 13044
refl 12996
law 13046
subst 13032 12996 13031 13045 13047
= 12947 208
refl 12944
law 13050
subst 13049 148 9716 12961 13051
subst 12948 13031 12996 13048 13052
subst 12948 12996 12949 13030 13053
subst 12948 12949 12945 12995 13054
+ 810 606
= 184 13056
imp 13057 89
all 13058
imp 13059 89
imp 13060 1265
all 13061
all 13062
+ 606 282
s 13064
* 13065 5
s 13066
= 5943 13067
imp 13068 89
all 13069
imp 13070 89
* 1 13067
+ 13072 5941
= 17 13073
imp 13074 89
all 13075
imp 13076 89
imp 13077 89
imp 13071 13078
imp 13079 89
imp 13080 89
imp 13063 13081
imp 13082 89
imp 13083 89
imp 262 13084
imp 13085 89
imp 13086 89
all 13087
imp 13088 89
imp 13089 89
all 13090
imp 13091 89
+ 1249 777
= 184 13093
imp 13094 89
all 13095
imp 13096 89
imp 13097 1527
all 13098
all 13099
s 1130
* 13101 5
s 13102
= 752 13103
imp 13104 89
all 13105
imp 13106 89
* 1 13103
+ 13108 127
= 17 13109
imp 13110 89
all 13111
imp 13112 89
imp 13113 89
imp 13107 13114
imp 13115 89
imp 13116 89
imp 13100 13117
imp 13118 89
imp 13119 89
imp 262 13120
imp 13121 89
imp 13122 89
all 13123
imp 13124 89
imp 13125 89
all 13126
imp 13127 89
s 13093
= 184 13129
imp 13130 89
all 13131
imp 13132 89
imp 13133 1527
all 13134
all 13135
s 9532
+ 13137 1
s 13101
* 13139 5
s 13140
= 13138 13141
imp 13142 89
all 13143
imp 13144 89
* 1 13141
+ 13146 9532
= 17 13147
imp 13148 89
all 13149
imp 13150 89
imp 13151 89
imp 13145 13152
imp 13153 89
imp 13154 89
imp 13136 13155
imp 13156 89
imp 13157 89
imp 262 13158
imp 13159 89
imp 13160 89
all 13161
imp 13162 89
imp 13163 89
all 13164
imp 13165 89
imp 13128 13166
imp 880 2120
all 13168
all 13169
= 11829 889
imp 13171 89
all 13172
imp 13173 89
+ 894 11827
= 17 13175
imp 13176 89
all 13177
imp 13178 89
imp 13179 89
imp 13174 13180
imp 13181 89
imp 13182 89
imp 13170 13183
imp 13184 89
imp 13185 89
imp 262 13186
imp 13187 89
imp 13188 89
all 13189
imp 13190 89
imp 13191 89
all 13192
imp 13193 89
imp 11511 13194
all 13195
spec 917 282 2494
spec 13196 148 13197
spec 13167 341 13198
= 12365 13103
imp 13200 89
all 13201
imp 13202 89
+ 13108 9021
= 17 13204
imp 13205 89
all 13206
imp 13207 89
imp 13208 89
imp 13203 13209
imp 13210 89
imp 13211 89
imp 13100 13212
imp 13213 89
imp 13214 89
imp 262 13215
imp 13216 89
imp 13217 89
all 13218
imp 13219 89
imp 13220 89
all 13221
imp 13222 89
imp 11944 13223
spec 13224 1 2494
mp 1279 13225 2494
mp 13092 13199 13226
subst 12943 12944 12945 13055 13227
subst 12885 12886 163 12913 13228
intro 13229
mp 12734 2494 2494
intro 13231
intro 13232
mp 12736 2494 13233
intro 13234
dne 13235
mp 12734 13230 13236
intro 13237
mp 1279 2494 2494
intro 13239
intro 13240
mp 12736 2494 13241
intro 13242
dne 13243
mp 1279 13238 13244
intro 13245
mp 12737 13246 2494
mp 12849 2494 13247
intro 13248
gen 13249
mp 12739 12809 13250
intro 13251
dne 13252
intro 13253
gen 13254
intro 13255
gen 13256
mp 12595 12733 13257
intro 13258
gen 13259
gen 13260
gen 13261
mp 1176 12540 13262
intro 13263
imp 12743 1027
all 13265
all 13266
= 649 12749
imp 13268 89
all 13269
imp 13270 89
+ 12754 142
= 17 13272
imp 13273 89
all 13274
imp 13275 89
imp 13276 89
imp 13271 13277
imp 13278 89
imp 13279 89
imp 13267 13280
imp 13281 89
imp 13282 89
imp 262 13283
imp 13284 89
imp 13285 89
all 13286
imp 13287 89
imp 13288 89
all 13289
imp 13290 89
imp 13267 12763
imp 13292 89
imp 13293 89
imp 262 13294
imp 13295 89
imp 13296 89
all 13297
imp 13298 89
imp 13299 89
all 13300
imp 13301 89
imp 13302 119
imp 13291 13303
all 13304
all 13305
imp 1097 13306
all 13307
imp 266 860
all 13309
all 13310
= 649 249
imp 13312 89
all 13313
imp 13314 89
+ 254 142
= 17 13316
imp 13317 89
all 13318
imp 13319 89
imp 13320 89
imp 13315 13321
imp 13322 89
imp 13323 89
imp 13311 13324
imp 13325 89
imp 13326 89
imp 262 13327
imp 13328 89
imp 13329 89
all 13330
imp 13331 89
imp 13332 89
all 13333
imp 13334 89
imp 13311 968
imp 13336 89
imp 13337 89
imp 262 13338
imp 13339 89
imp 13340 89
all 13341
imp 13342 89
imp 13343 89
all 13344
imp 13345 89
imp 13346 119
imp 13335 13347
all 13348
all 13349
ind 1097
imp 12606 980
spec 982 17 2494
spec 13352 1 13353
mp 13346 13354 2494
subst 3525 1 51 13355 3613
spec 13352 5 13353
mp 13335 13357 2494
subst 1885 51 1 13356 13358
intro 13359
intro 13360
gen 13361
gen 13362
mp 13350 13351 13363
= 17 3745
imp 13365 89
imp 4414 13366
imp 13367 89
imp 13368 89
all 13369
imp 11584 1115
all 13371
all 13372
= 752 11592
imp 13374 89
all 13375
imp 13376 89
+ 11597 127
= 17 13378
imp 13379 89
all 13380
imp 13381 89
imp 13382 89
imp 13377 13383
imp 13384 89
imp 13385 89
imp 13373 13386
imp 13387 89
imp 13388 89
imp 262 13389
imp 13390 89
imp 13391 89
all 13392
imp 13393 89
imp 13394 89
all 13395
imp 13396 89
imp 1323 12735
imp 13398 89
imp 13399 89
all 13400
imp 13401 89
imp 13397 13402
imp 880 1265
all 13404
all 13405
imp 13406 996
imp 13407 89
imp 13408 89
imp 262 13409
imp 13410 89
imp 13411 89
all 13412
imp 13413 89
imp 13414 89
all 13415
imp 13416 89
imp 1586 12776
imp 13418 89
imp 13419 89
all 13420
imp 13421 89
imp 13417 13422
all 13423
spec 1068 127 2494
spec 13424 17 13425
spec 13403 5 13426
mp 13291 13427 2494
= 17 8435
imp 13429 89
imp 1323 13430
imp 13431 89
imp 13432 89
all 13433
= 649 11592
imp 13435 89
all 13436
imp 13437 89
+ 11597 142
= 17 13439
imp 13440 89
all 13441
imp 13442 89
imp 13443 89
imp 13438 13444
imp 13445 89
imp 13446 89
imp 13373 13447
imp 13448 89
imp 13449 89
imp 262 13450
imp 13451 89
imp 13452 89
all 13453
imp 13454 89
imp 13455 89
all 13456
imp 13457 89
imp 11629 1265
all 13459
all 13460
= 752 11638
imp 13462 89
all 13463
imp 13464 89
+ 11643 127
= 17 13466
imp 13467 89
all 13468
imp 13469 89
imp 13470 89
imp 13465 13471
imp 13472 89
imp 13473 89
imp 13461 13474
imp 13475 89
imp 13476 89
imp 262 13477
imp 13478 89
imp 13479 89
all 13480
imp 13481 89
imp 13482 89
all 13483
imp 13484 89
imp 11495 12776
imp 13486 89
imp 13487 89
all 13488
imp 13489 89
imp 13485 13490
spec 12805 127 12806
spec 13491 5 13492
mp 13458 13493 2494
= 127 17
= 9032 1
mp 13429 2494 2494
intro 13497
intro 13498
mp 13431 2494 13499
intro 13500
dne 13501
subst 1659 17 8435 13502 8566
= 9032 9058
imp 1295 11328
imp 13505 89
imp 13506 89
imp 262 13507
imp 13508 89
imp 13509 89
all 13510
imp 13511 89
imp 13512 89
all 13513
imp 13514 89
= 8278 2529
imp 13516 89
all 13517
imp 13518 89
+ 2534 282
= 17 13520
imp 13521 89
all 13522
imp 13523 89
imp 13524 89
imp 13519 13525
imp 13526 89
imp 13527 89
imp 11484 13528
imp 13529 89
imp 13530 89
imp 262 13531
imp 13532 89
imp 13533 89
all 13534
imp 13535 89
imp 13536 89
all 13537
imp 13538 89
imp 11495 1885
imp 13539 13540
imp 11666 12293
imp 13542 89
imp 13543 89
imp 262 13544
imp 13545 89
imp 13546 89
all 13547
imp 13548 89
imp 13549 89
all 13550
imp 13551 89
imp 11677 119
imp 13552 13553
all 13554
spec 13555 5 2494
spec 13541 1 13556
= 127 283
imp 13558 89
imp 13515 13559
mp 13515 2494 2494
intro 13561
intro 13562
mp 13560 2494 13563
intro 13564
dne 13565
mp 13515 13557 13566
mp 1323 2494 2494
intro 13568
intro 13569
mp 13431 2494 13570
intro 13571
dne 13572
mp 1323 13567 13573
refl 283
law 13575
subst 13504 5 1 13574 13576
subst 13496 8435 17 13503 13577
mp 13558 2494 2494
intro 13579
intro 13580
mp 13560 2494 13581
intro 13582
dne 13583
subst 10030 283 17 13578 13584
mp 13495 2494 13585
intro 13586
gen 13587
mp 13434 13494 13588
intro 13589
dne 13590
mp 37 2494 13591
intro 13592
gen 13593
mp 13370 13428 13594
intro 13595
dne 13596
intro 13597
intro 13598
gen 13599
gen 13600
intro 13601
gen 13602
mp 13308 13364 13603
gen 13604
mp 1099 13264 13605
intro 13606
imp 13370 89
= 127 8435
imp 13609 89
imp 1323 13610
imp 13611 89
imp 13612 89
all 13613
imp 13614 89
* 650 17
s 13616
= 7 13617
imp 13618 89
all 13619
imp 13620 89
* 1 13617
+ 13622 5
= 127 13623
imp 13624 89
all 13625
imp 13626 89
imp 13627 89
imp 13621 13628
imp 13629 89
imp 13630 89
all 13631
= 282 274
imp 13633 89
all 13634
imp 13635 89
imp 13636 89
imp 272 13637
imp 13638 89
imp 13639 89
all 13640
imp 13641 89
all 13642
spec 423 5 2494
spec 13643 1 13644
spec 421 127 13645
= 142 9058
imp 13647 89
imp 11495 13648
imp 13649 89
imp 13650 89
all 13651
imp 13652 89
spec 13651 1 2494
= 142 255
imp 13655 89
all 13656
imp 13657 89
imp 13658 89
imp 253 13659
imp 13660 89
= 599 274
imp 13662 89
all 13663
imp 13664 89
imp 13665 89
imp 272 13666
imp 13667 89
= 599 1107
imp 13669 89
all 13670
imp 13671 89
imp 13672 89
imp 1106 13673
imp 13674 89
imp 13668 13675
imp 1180 13676
all 13677
all 13678
= 184 1185
imp 13680 89
all 13681
imp 13682 89
+ 1190 17
= 142 13684
imp 13685 89
all 13686
imp 13687 89
imp 13688 89
imp 13683 13689
imp 13690 89
imp 13691 89
imp 13679 13692
imp 13693 89
imp 13694 89
imp 13661 13695
imp 13696 89
imp 13697 89
all 13698
imp 13699 89
spec 1321 17 2494
s 4321
= 247 13702
imp 13703 89
all 13704
imp 13705 89
* 1 13702
+ 13707 51
= 127 13708
imp 13709 89
all 13710
imp 13711 89
imp 13712 89
imp 13706 13713
imp 13714 89
* 286 142
s 13716
= 1014 13717
imp 13718 89
all 13719
imp 13720 89
* 1 13717
+ 13722 1012
= 282 13723
imp 13724 89
all 13725
imp 13726 89
imp 13727 89
imp 13721 13728
imp 13729 89
imp 834 13730
imp 1011 13731
all 13732
all 13733
imp 13734 13631
imp 13735 89
imp 13736 89
imp 13715 13737
imp 13738 89
spec 13698 5 2494
mp 13715 2494 2494
= 752 2527
imp 13742 89
all 13743
imp 13744 89
= 7 471
imp 13746 89
all 13747
imp 13748 89
* 1 471
+ 13750 5
= 599 13751
imp 13752 89
all 13753
imp 13754 89
imp 13755 89
imp 13749 13756
imp 13757 89
s 386
* 13759 282
s 13760
= 1102 13761
imp 13762 89
all 13763
imp 13764 89
* 1 13761
+ 13766 1100
= 599 13767
imp 13768 89
all 13769
imp 13770 89
imp 13771 89
imp 13765 13772
imp 13773 89
imp 13758 13774
imp 13745 13775
* 286 599
s 13777
= 1252 13778
imp 13779 89
all 13780
imp 13781 89
* 1 13778
+ 13783 1250
= 606 13784
imp 13785 89
all 13786
imp 13787 89
imp 13788 89
imp 13782 13789
imp 13790 89
imp 615 13791
imp 11629 13792
all 13793
spec 13794 5 2494
spec 13776 1 13795
= 2097 1296
imp 13797 89
all 13798
imp 13799 89
= 2495 5
imp 13801 89
all 13802
imp 13803 89
imp 13804 7331
imp 8027 13805
= 649 17
imp 13807 89
all 13808
imp 13809 89
imp 123 8190
imp 13810 13811
all 13812
spec 140 6 2494
spec 13813 599 13814
spec 13806 876 13815
mp 1011 13816 2494
spec 117 599 2494
mp 13800 13817 13818
mp 12743 13796 13819
mp 834 13820 2494
intro 13821
intro 13822
gen 13823
gen 13824
mp 13734 2494 13825
mp 13630 13826 2494
intro 13827
mp 13736 13741 13828
intro 13829
mp 13739 13740 13830
intro 13831
mp 13700 13701 13832
intro 13833
mp 1323 2494 13834
* 12747 17
s 13836
= 939 13837
imp 13838 89
all 13839
imp 13840 89
* 1 13837
+ 13842 937
= 127 13843
imp 13844 89
all 13845
imp 13846 89
imp 13847 89
imp 13841 13848
imp 13849 89
= 649 13837
imp 13851 89
all 13852
imp 13853 89
+ 13842 142
= 127 13855
imp 13856 89
all 13857
imp 13858 89
imp 13859 89
imp 13854 13860
imp 13861 89
* 11590 127
s 13863
= 8278 13864
imp 13865 89
all 13866
imp 13867 89
* 1 13864
+ 13869 282
= 142 13870
imp 13871 89
all 13872
imp 13873 89
imp 13874 89
imp 13868 13875
imp 13876 89
= 7 13864
imp 13878 89
all 13879
imp 13880 89
+ 13869 5
= 142 13882
imp 13883 89
all 13884
imp 13885 89
imp 13886 89
imp 13881 13887
imp 13888 89
imp 13889 10030
imp 13877 13890
* 11636 142
s 13892
= 184 13893
imp 13894 89
all 13895
imp 13896 89
* 1 13893
+ 13898 17
= 282 13899
imp 13900 89
all 13901
imp 13902 89
imp 13903 89
imp 13897 13904
imp 13905 89
= 7 13893
imp 13907 89
all 13908
imp 13909 89
+ 13898 5
= 282 13911
imp 13912 89
all 13913
imp 13914 89
imp 13915 89
imp 13910 13916
imp 13917 89
imp 13918 119
imp 13906 13919
all 13920
= 184 471
imp 13922 89
all 13923
imp 13924 89
+ 13750 17
= 599 13926
imp 13927 89
all 13928
imp 13929 89
imp 13930 89
imp 13925 13931
imp 13932 89
imp 13758 119
imp 13933 13934
all 13935
all 13936
= 606 549
imp 13938 89
all 13939
imp 13940 89
imp 13941 89
imp 547 13942
imp 13943 89
= 606 704
imp 13945 89
all 13946
imp 13947 89
imp 13948 89
imp 703 13949
imp 13950 89
imp 13951 119
imp 13944 13952
all 13953
all 13954
all 13955
spec 717 17 2494
spec 13956 5 13957
spec 13937 648 13958
spec 13921 127 13959
spec 13891 8435 13960
mp 13862 13961 2494
= 8278 650
imp 13963 89
all 13964
imp 13965 89
= 8331 876
imp 13967 89
all 13968
imp 13969 89
* 876 127
s 13971
= 7 13972
imp 13973 89
all 13974
imp 13975 89
* 1 13972
+ 13977 5
= 142 13978
imp 13979 89
all 13980
imp 13981 89
imp 13982 89
imp 13976 13983
imp 13984 89
= 847 13864
imp 13986 89
all 13987
imp 13988 89
+ 13869 845
= 142 13990
imp 13991 89
all 13992
imp 13993 89
imp 13994 89
imp 13989 13995
imp 13996 89
imp 13985 13997
imp 13970 13998
imp 12743 13731
all 14000
spec 14001 142 2494
spec 13999 1 14002
spec 107 648 2494
mp 13966 14003 14004
mp 13630 14005 2494
mp 13850 13962 14006
mp 13609 13835 14007
intro 14008
mp 13612 13654 14009
intro 14010
mp 13653 2494 14011
intro 14012
gen 14013
mp 13632 13646 14014
intro 14015
dne 14016
intro 14017
mp 995 2494 2494
intro 14019
intro 14020
mp 997 2494 14021
intro 14022
dne 14023
mp 995 14018 14024
intro 14025
mp 883 2494 2494
intro 14027
intro 14028
mp 997 2494 14029
intro 14030
dne 14031
mp 883 14026 14032
intro 14033
mp 998 2494 2494
intro 14035
intro 14036
mp 1000 2494 14037
intro 14038
dne 14039
mp 998 14034 14040
intro 14041
mp 262 2494 2494
intro 14043
intro 14044
mp 1000 2494 14045
intro 14046
dne 14047
mp 262 14042 14048
intro 14049
mp 1001 14050 2494
mp 13615 2494 14051
intro 14052
gen 14053
mp 1003 2494 14054
intro 14055
dne 14056
mp 13608 2494 14057
intro 14058
gen 14059
mp 1006 2494 14060
intro 14061
dne 14062
intro 14063
gen 14064
gen 14065
gen 14066
mp 1069 13607 14067
intro 14068
= 5 51
= 17 51
= 649 13702
imp 14072 89
all 14073
imp 14074 89
+ 13707 142
= 127 14076
imp 14077 89
all 14078
imp 14079 89
imp 14080 89
imp 14075 14081
imp 14082 89
= 7 13702
imp 14084 89
all 14085
imp 14086 89
+ 13707 5
= 127 14088
imp 14089 89
all 14090
imp 14091 89
imp 14092 89
imp 14087 14093
imp 14094 89
imp 14095 3423
imp 14083 14096
* 51 127
s 14098
= 184 14099
imp 14100 89
all 14101
imp 14102 89
* 1 14099
+ 14104 17
= 142 14105
imp 14106 89
all 14107
imp 14108 89
imp 14109 89
imp 14103 14110
imp 14111 89
= 7 14099
imp 14113 89
all 14114
imp 14115 89
+ 14104 5
= 142 14117
imp 14118 89
all 14119
imp 14120 89
imp 14121 89
imp 14116 14122
imp 14123 89
imp 14124 119
imp 14112 14125
all 14126
= 599 549
imp 14128 89
all 14129
imp 14130 89
imp 14131 89
imp 547 14132
imp 14133 89
= 599 704
imp 14135 89
all 14136
imp 14137 89
imp 14138 89
imp 703 14139
imp 14140 89
imp 14141 119
imp 14134 14142
all 14143
all 14144
all 14145
spec 717 5 2494
spec 14146 1 14147
spec 715 0 14148
spec 14127 17 14149
spec 14097 51 14150
mp 967 14151 2494
mp 262 14152 2494
intro 14153
mp 967 2494 2494
intro 14155
intro 14156
mp 969 2494 14157
intro 14158
dne 14159
mp 967 14154 14160
intro 14161
mp 955 2494 2494
intro 14163
intro 14164
mp 969 2494 14165
intro 14166
dne 14167
mp 955 14162 14168
intro 14169
mp 970 2494 2494
intro 14171
intro 14172
mp 972 2494 14173
intro 14174
dne 14175
mp 970 14170 14176
intro 14177
mp 972 2494 14045
intro 14179
dne 14180
mp 262 14178 14181
intro 14182
mp 973 14183 2494
mp 14071 2494 14184
intro 14185
gen 14186
mp 975 2494 14187
intro 14188
dne 14189
mp 14070 2494 14190
intro 14191
gen 14192
mp 978 2494 14193
intro 14194
dne 14195
intro 14196
gen 14197
gen 14198
mp 983 14069 14199
intro 14200
= 6181 17
spec 9905 59 2494
* 282 69
= 14204 1
* 6984 5
= 14206 1
= 14206 64
refl 6180
law 14209
subst 14208 1776 127 2494 14210
subst 14207 341 17 2494 14211
= 1 14206
* 282 70
= 6985 14214
* 6993 1
* 599 59
= 14216 14217
all 14218
spec 86 142 2494
spec 14219 5 14220
spec 14215 1 14221
subst 14213 6180 6181 14222 14210
subst 14205 6180 17 14212 14223
mp 14202 14203 14224
intro 14225
mp 9907 2494 14226
intro 14227
gen 14228
mp 344 2494 14229
intro 14230
dne 14231
mp 9873 2494 14232
intro 14233
gen 14234
mp 344 2494 14235
intro 14236
dne 14237
intro 14238
intro 14239
gen 14240
gen 14241
gen 14242
mp 936 14201 14243
intro 14244
imp 1007 89
all 14246
imp 14247 89
imp 921 14248
all 14249
imp 979 89
all 14251
imp 14252 89
ind 921
spec 14251 51 2494
spec 317 1 2494
mp 317 14255 14256
intro 14257
mp 14253 14254 14258
imp 13302 89
all 14260
imp 14261 89
spec 14260 1379 2494
s 6830
+ 14264 1
= 14265 12749
imp 14266 89
all 14267
imp 14268 89
+ 12754 6830
= 17 14270
imp 14271 89
all 14272
imp 14273 89
imp 14274 89
imp 14269 14275
imp 14276 89
imp 14277 89
imp 13267 14278
imp 14279 89
imp 14280 89
imp 262 14281
imp 14282 89
imp 14283 89
all 14284
imp 14285 89
imp 14286 89
all 14287
imp 14288 89
imp 1057 14289
s 9100
+ 14291 1
= 14292 889
imp 14293 89
all 14294
imp 14295 89
+ 894 9100
= 17 14297
imp 14298 89
all 14299
imp 14300 89
imp 14301 89
imp 14296 14302
imp 14303 89
imp 14304 89
imp 12543 14305
imp 14306 89
imp 14307 89
imp 262 14308
imp 14309 89
imp 14310 89
all 14311
imp 14312 89
imp 14313 89
all 14314
imp 14315 89
imp 1129 14316
all 14317
spec 917 17 2494
spec 14318 5 14319
spec 14290 1 14320
mp 875 14321 2494
mp 914 14263 14322
intro 14323
mp 14262 2494 14324
intro 14325
gen 14326
mp 920 2494 14327
intro 14328
dne 14329
intro 14330
gen 14331
mp 14250 14259 14332
gen 14333
mp 923 14245 14334
intro 14335
s 6844
+ 14337 1
= 14338 12749
imp 14339 89
all 14340
imp 14341 89
+ 12754 6844
= 17 14343
imp 14344 89
all 14345
imp 14346 89
imp 14347 89
imp 14342 14348
imp 14349 89
imp 14350 89
imp 13267 14351
imp 14352 89
imp 14353 89
imp 262 14354
imp 14355 89
imp 14356 89
all 14357
imp 14358 89
imp 14359 89
all 14360
imp 14361 89
s 6942
+ 14363 1
= 14364 11592
imp 14365 89
all 14366
imp 14367 89
+ 11597 6942
= 17 14369
imp 14370 89
all 14371
imp 14372 89
imp 14373 89
imp 14368 14374
imp 14375 89
imp 14376 89
imp 13373 14377
imp 14378 89
imp 14379 89
imp 262 14380
imp 14381 89
imp 14382 89
all 14383
imp 14384 89
imp 14385 89
all 14386
imp 14387 89
= 7 468
imp 14389 89
all 14390
imp 14391 89
* 1 468
+ 14393 5
= 599 14394
imp 14395 89
all 14396
imp 14397 89
imp 14398 89
imp 14392 14399
imp 14400 89
imp 14401 281
imp 11584 14402
all 14403
all 14404
imp 14405 89
imp 14376 14406
imp 14407 89
imp 14408 89
all 14409
imp 14410 89
imp 14411 89
all 14412
imp 615 281
imp 11629 14414
all 14415
all 14416
imp 14417 89
imp 13473 14418
imp 14419 89
imp 14420 89
all 14421
imp 14422 89
imp 14423 89
all 14424
imp 14425 89
= 810 779
imp 14427 89
all 14428
imp 14429 89
imp 14430 89
imp 776 14431
imp 14432 89
imp 14433 281
imp 770 14434
all 14435
all 14436
imp 14437 89
imp 766 14438
imp 14439 89
imp 14440 89
all 14441
imp 14442 89
imp 14443 89
all 14444
imp 14445 89
all 14446
all 14447
spec 802 5 2494
spec 14448 1 14449
spec 800 386 14450
spec 14426 1993 14451
* 599 777
s 14453
+ 14454 1
= 14455 11638
imp 14456 89
all 14457
imp 14458 89
+ 11643 14453
= 17 14460
imp 14461 89
all 14462
imp 14463 89
imp 14464 89
imp 14459 14465
imp 14466 89
imp 14467 89
imp 13461 14468
imp 14469 89
imp 14470 89
imp 262 14471
imp 14472 89
imp 14473 89
all 14474
imp 14475 89
imp 14476 89
all 14477
imp 14478 89
imp 11688 1527
all 14480
all 14481
* 606 810
s 14483
+ 14484 1
= 14485 11694
imp 14486 89
all 14487
imp 14488 89
+ 11699 14483
= 17 14490
imp 14491 89
all 14492
imp 14493 89
imp 14494 89
imp 14489 14495
imp 14496 89
imp 14497 89
imp 14482 14498
imp 14499 89
imp 14500 89
imp 262 14501
imp 14502 89
imp 14503 89
all 14504
imp 14505 89
imp 14506 89
all 14507
imp 14508 89
= 127 255
imp 14510 89
all 14511
imp 14512 89
imp 14513 89
imp 253 14514
imp 14515 89
= 282 1257
imp 14517 89
all 14518
imp 14519 89
imp 14520 89
imp 1256 14521
imp 14522 89
imp 13639 14523
imp 11629 14524
all 14525
all 14526
= 127 14460
imp 14528 89
all 14529
imp 14530 89
imp 14531 89
imp 14459 14532
imp 14533 89
imp 14534 89
imp 14527 14535
imp 14536 89
imp 14537 89
imp 14516 14538
imp 14539 89
imp 14540 89
all 14541
imp 14542 89
spec 14507 5 2494
spec 14541 1 2494
= 247 14099
imp 14546 89
all 14547
imp 14548 89
+ 14104 51
= 142 14550
imp 14551 89
all 14552
imp 14553 89
imp 14554 89
imp 14549 14555
imp 14556 89
= 319 876
imp 14558 89
all 14559
imp 14560 89
= 319 1296
imp 14562 89
all 14563
imp 14564 89
* 51 142
s 14566
= 7 14567
imp 14568 89
all 14569
imp 14570 89
* 1 14567
+ 14572 5
= 282 14573
imp 14574 89
all 14575
imp 14576 89
imp 14577 89
imp 14571 14578
imp 14579 89
imp 14580 14095
imp 14565 14581
spec 14404 0 2494
spec 14582 51 14583
spec 323 282 2494
mp 14561 14584 14585
mp 14557 14586 2494
mp 262 2494 14587
= 5 606
imp 14589 89
* 286 282
s 14591
= 1102 14592
imp 14593 89
all 14594
imp 14595 89
* 1 14592
+ 14597 1100
= 599 14598
imp 14599 89
all 14600
imp 14601 89
imp 14602 89
imp 14596 14603
imp 14604 89
+ 286 1
= 14606 2527
imp 14607 89
all 14608
imp 14609 89
+ 13759 1
= 14611 2725
imp 14612 89
all 14613
imp 14614 89
* 13759 599
s 14616
= 7 14617
imp 14618 89
all 14619
imp 14620 89
* 1 14617
+ 14622 5
= 606 14623
imp 14624 89
all 14625
imp 14626 89
imp 14627 89
imp 14621 14628
imp 14629 89
* 13759 142
s 14631
= 7 14632
imp 14633 89
all 14634
imp 14635 89
* 1 14632
+ 14637 5
= 282 14638
imp 14639 89
all 14640
imp 14641 89
imp 14642 89
imp 14636 14643
imp 14644 89
imp 14630 14645
imp 14615 14646
imp 786 14401
imp 11688 14648
all 14649
spec 14650 6 2494
spec 14647 9425 14651
= 14611 6
imp 14653 89
all 14654
imp 14655 89
imp 7331 14656
spec 190 6 2494
spec 14657 606 14658
mp 1180 14659 2494
mp 14610 14652 14660
* 386 599
s 14662
= 7 14663
imp 14664 89
all 14665
imp 14666 89
* 1 14663
+ 14668 5
= 606 14669
imp 14670 89
all 14671
imp 14672 89
imp 14673 89
imp 14667 14674
imp 14675 89
= 1252 14617
imp 14677 89
all 14678
imp 14679 89
+ 14622 1250
= 606 14681
imp 14682 89
all 14683
imp 14684 89
imp 14685 89
imp 14680 14686
imp 14687 89
imp 14676 14688
imp 8052 14689
* 286 606
s 14691
= 1514 14692
imp 14693 89
all 14694
imp 14695 89
* 1 14692
+ 14697 1512
= 777 14698
imp 14699 89
all 14700
imp 14701 89
imp 14702 89
imp 14696 14703
imp 14704 89
imp 786 14705
imp 2506 14706
all 14707
spec 14708 5 2494
spec 14690 1 14709
mp 1180 14710 2494
all 14650
imp 11746 820
all 14713
all 14714
= 752 2725
imp 14716 89
all 14717
imp 14718 89
imp 711 14676
imp 14719 14720
imp 14715 14721
s 2104
= 184 14723
imp 14724 89
all 14725
imp 14726 89
* 183 810
s 14728
= 7 14729
imp 14730 89
all 14731
imp 14732 89
* 1 14729
+ 14734 5
= 1249 14735
imp 14736 89
all 14737
imp 14738 89
imp 14739 89
imp 14733 14740
imp 14741 89
imp 14742 786
imp 14727 14743
all 14744
all 14745
imp 14401 786
imp 11688 14747
imp 14746 14748
all 14749
* 183 1249
s 14751
= 7 14752
imp 14753 89
all 14754
imp 14755 89
* 1 14752
+ 14757 5
= 1511 14758
imp 14759 89
all 14760
imp 14761 89
imp 14762 89
imp 14756 14763
imp 14764 89
imp 14765 819
imp 598 14766
all 14767
all 14768
imp 615 819
imp 827 14770
imp 14769 14771
all 14772
all 14773
* 183 1511
s 14775
= 7 14776
imp 14777 89
all 14778
imp 14779 89
* 1 14776
+ 14781 5
= 2104 14782
imp 14783 89
all 14784
imp 14785 89
imp 14786 89
imp 14780 14787
imp 14788 89
= 1249 608
imp 14790 89
all 14791
imp 14792 89
imp 14793 89
imp 605 14794
imp 14795 89
imp 14789 14796
imp 598 14797
all 14798
all 14799
= 777 730
imp 14801 89
all 14802
imp 14803 89
imp 14804 89
imp 728 14805
imp 14806 89
imp 14807 14742
imp 827 14808
imp 14800 14809
all 14810
all 14811
all 14812
* 183 2104
s 14814
= 7 14815
imp 14816 89
all 14817
imp 14818 89
* 1 14815
+ 14820 5
= 2507 14821
imp 14822 89
all 14823
imp 14824 89
imp 14825 89
imp 14819 14826
imp 14827 89
imp 14828 615
imp 598 14829
all 14830
all 14831
imp 834 14765
imp 827 14833
imp 14832 14834
all 14835
all 14836
all 14837
all 14838
= 2705 812
imp 14840 89
all 14841
imp 14842 89
imp 14843 89
imp 809 14844
imp 14845 89
imp 14846 615
imp 598 14847
all 14848
all 14849
= 2104 608
imp 14851 89
all 14852
imp 14853 89
imp 14854 89
imp 605 14855
imp 14856 89
imp 834 14857
imp 827 14858
imp 14850 14859
all 14860
all 14861
all 14862
all 14863
all 14864
spec 843 282 2494
spec 14865 142 14866
spec 14839 127 14867
spec 14813 17 14868
spec 14774 1296 14869
spec 14750 5 14870
spec 14722 1 14871
mp 14712 14872 2494
mp 11584 14873 2494
mp 281 14874 2494
mp 14401 14711 14875
mp 14605 14661 14876
intro 14877
= 25 777
imp 14879 89
all 14880
imp 14881 89
imp 1886 7331
imp 136 14883
spec 225 5 2494
spec 14884 606 14885
= 752 6
imp 14887 89
all 14888
imp 14889 89
imp 14890 136
spec 355 5 2494
spec 14891 606 14892
mp 11584 14893 2494
mp 14882 14886 14894
mp 14590 14895 2494
mp 1180 14878 14896
mp 1114 2494 14897
intro 14898
* 17 1249
s 14900
+ 14901 1
s 6
* 14903 142
s 14904
= 14902 14905
imp 14906 89
all 14907
imp 14908 89
* 1 14905
+ 14910 14900
= 282 14911
imp 14912 89
all 14913
imp 14914 89
imp 14915 89
imp 14909 14916
imp 14917 89
subst 1622 5 606 2494 3522
* 11750 142
s 14920
= 1252 14921
imp 14922 89
all 14923
imp 14924 89
* 1 14921
+ 14926 1250
= 282 14927
imp 14928 89
all 14929
imp 14930 89
imp 14931 89
imp 14925 14932
imp 14933 89
* 2527 127
s 14935
= 7 14936
imp 14937 89
all 14938
imp 14939 89
* 1 14936
+ 14941 5
= 142 14942
imp 14943 89
all 14944
imp 14945 89
imp 14946 89
imp 14940 14947
imp 14948 89
= 8344 14936
imp 14950 89
all 14951
imp 14952 89
+ 14941 606
= 142 14954
imp 14955 89
all 14956
imp 14957 89
imp 14958 89
imp 14953 14959
imp 14960 89
+ 2527 1
* 2725 142
s 14963
= 14962 14964
imp 14965 89
all 14966
imp 14967 89
* 1 14964
+ 14969 777
= 282 14970
imp 14971 89
all 14972
imp 14973 89
imp 14974 89
imp 14968 14975
imp 14976 89
= 7 14964
imp 14978 89
all 14979
imp 14980 89
+ 14969 5
= 282 14982
imp 14983 89
all 14984
imp 14985 89
imp 14986 89
imp 14981 14987
imp 14988 89
imp 14989 8377
imp 14977 14990
* 5096 282
s 14992
= 184 14993
imp 14994 89
all 14995
imp 14996 89
* 1 14993
+ 14998 17
= 599 14999
imp 15000 89
all 15001
imp 15002 89
imp 15003 89
imp 14997 15004
imp 15005 89
= 7 14993
imp 15007 89
all 15008
imp 15009 89
+ 14998 5
= 599 15011
imp 15012 89
all 15013
imp 15014 89
imp 15015 89
imp 15010 15016
imp 15017 89
imp 15018 119
imp 15006 15019
all 15020
= 184 14663
imp 15022 89
all 15023
imp 15024 89
+ 14668 17
= 606 15026
imp 15027 89
all 15028
imp 15029 89
imp 15030 89
imp 15025 15031
imp 15032 89
imp 14676 119
imp 15033 15034
all 15035
all 15036
= 777 549
imp 15038 89
all 15039
imp 15040 89
imp 15041 89
imp 547 15042
imp 15043 89
= 777 704
imp 15045 89
all 15046
imp 15047 89
imp 15048 89
imp 703 15049
imp 15050 89
imp 15051 119
imp 15044 15052
all 15053
all 15054
all 15055
spec 717 127 2494
spec 15056 17 15057
spec 15037 606 15058
spec 15021 599 15059
spec 14991 1 15060
* 2527 282
s 15062
= 8344 15063
imp 15064 89
all 15065
imp 15066 89
* 1 15063
+ 15068 606
= 599 15069
imp 15070 89
all 15071
imp 15072 89
imp 15073 89
imp 15067 15074
imp 15075 89
= 14962 2527
imp 15077 89
all 15078
imp 15079 89
+ 2725 1
= 15081 2725
imp 15082 89
all 15083
imp 15084 89
* 2725 599
s 15086
= 7 15087
imp 15088 89
all 15089
imp 15090 89
* 1 15087
+ 15092 5
= 606 15093
imp 15094 89
all 15095
imp 15096 89
imp 15097 89
imp 15091 15098
imp 15099 89
imp 15100 14989
imp 15085 15101
spec 14650 606 2494
spec 15102 599 15103
spec 107 1296 2494
mp 15080 15104 15105
mp 15076 15106 2494
mp 14961 15061 15107
= 184 512
imp 15109 89
all 15110
imp 15111 89
* 1 512
+ 15113 17
= 282 15114
imp 15115 89
all 15116
imp 15117 89
imp 15118 89
imp 15112 15119
imp 15120 89
subst 15121 5 606 2494 2494
mp 14949 15108 15122
subst 14934 599 1 15123 2494
subst 14918 606 5 14919 15124
mp 1114 2494 15125
intro 15126
mp 14590 14899 15127
intro 15128
dne 15129
intro 15130
intro 15131
gen 15132
gen 15133
mp 13373 2494 15134
mp 14376 15135 2494
intro 15136
mp 14379 14588 15137
intro 15138
mp 14382 14545 15139
intro 15140
mp 14543 14544 15141
intro 15142
intro 15143
mp 14405 2494 2494
intro 15145
intro 15146
mp 14407 2494 15147
intro 15148
dne 15149
mp 14405 15144 15150
intro 15151
mp 14376 2494 2494
intro 15153
intro 15154
mp 14407 2494 15155
intro 15156
dne 15157
mp 14376 15152 15158
intro 15159
mp 14408 15160 2494
mp 14509 2494 15161
intro 15162
gen 15163
mp 14410 2494 15164
intro 15165
dne 15166
mp 14479 2494 15167
intro 15168
gen 15169
mp 14413 14452 15170
intro 15171
dne 15172
intro 15173
mp 766 2494 2494
intro 15175
intro 15176
mp 865 2494 15177
intro 15178
dne 15179
mp 766 15174 15180
intro 15181
mp 863 2494 2494
intro 15183
intro 15184
mp 865 2494 15185
intro 15186
dne 15187
mp 863 15182 15188
intro 15189
mp 866 2494 2494
intro 15191
intro 15192
mp 868 2494 15193
intro 15194
dne 15195
mp 866 15190 15196
intro 15197
mp 868 2494 14045
intro 15199
dne 15200
mp 262 15198 15201
intro 15202
mp 869 15203 2494
mp 14388 2494 15204
intro 15205
gen 15206
mp 871 2494 15207
intro 15208
dne 15209
mp 14362 2494 15210
intro 15211
gen 15212
mp 874 2494 15213
intro 15214
dne 15215
intro 15216
gen 15217
gen 15218
gen 15219
mp 918 14336 15220
intro 15221
* 386 606
s 15223
= 7 15224
imp 15225 89
all 15226
imp 15227 89
* 1 15224
+ 15229 5
= 777 15230
imp 15231 89
all 15232
imp 15233 89
imp 15234 89
imp 15228 15235
imp 15236 89
imp 15237 89
all 15238
imp 819 89
all 15240
imp 15241 89
= 1249 274
imp 15243 89
all 15244
imp 15245 89
imp 15246 89
imp 272 15247
imp 15248 89
imp 15249 89
all 15250
imp 15251 89
all 15252
spec 423 599 2494
spec 15253 282 15254
spec 15242 5 15255
= 184 15224
imp 15257 89
all 15258
imp 15259 89
+ 15229 17
= 777 15261
imp 15262 89
all 15263
imp 15264 89
imp 15265 89
imp 15260 15266
imp 15267 89
* 648 777
s 15269
= 7 15270
imp 15271 89
all 15272
imp 15273 89
* 1 15270
+ 15275 5
= 810 15276
imp 15277 89
all 15278
imp 15279 89
imp 15280 89
imp 15274 15281
imp 15282 89
* 648 599
s 15284
= 184 15285
imp 15286 89
all 15287
imp 15288 89
* 1 15285
+ 15290 17
= 606 15291
imp 15292 89
all 15293
imp 15294 89
imp 15295 89
imp 15289 15296
imp 15297 89
= 7 15285
imp 15299 89
all 15300
imp 15301 89
+ 15290 5
= 606 15303
imp 15304 89
all 15305
imp 15306 89
imp 15307 89
imp 15302 15308
imp 15309 89
imp 15310 119
imp 15298 15311
* 650 606
s 15313
= 184 15314
imp 15315 89
all 15316
imp 15317 89
* 1 15314
+ 15319 17
= 777 15320
imp 15321 89
all 15322
imp 15323 89
imp 15324 89
imp 15318 15325
imp 15326 89
= 7 15314
imp 15328 89
all 15329
imp 15330 89
+ 15319 5
= 777 15332
imp 15333 89
all 15334
imp 15335 89
imp 15336 89
imp 15331 15337
imp 15338 89
imp 15339 119
imp 15327 15340
all 15341
* 386 777
s 15343
= 184 15344
imp 15345 89
all 15346
imp 15347 89
* 1 15344
+ 15349 17
= 810 15350
imp 15351 89
all 15352
imp 15353 89
imp 15354 89
imp 15348 15355
imp 15356 89
= 7 15344
imp 15358 89
all 15359
imp 15360 89
+ 15349 5
= 810 15362
imp 15363 89
all 15364
imp 15365 89
imp 15366 89
imp 15361 15367
imp 15368 89
imp 15369 119
imp 15357 15370
all 15371
all 15372
= 1249 549
imp 15374 89
all 15375
imp 15376 89
imp 15377 89
imp 547 15378
imp 15379 89
= 1249 704
imp 15381 89
all 15382
imp 15383 89
imp 15384 89
imp 703 15385
imp 15386 89
imp 15387 119
imp 15380 15388
all 15389
all 15390
all 15391
spec 717 282 2494
spec 15392 142 15393
spec 15373 17 15394
spec 15342 1 15395
spec 15312 5 15396
= 752 142
imp 15398 89
all 15399
imp 15400 89
= 649 282
imp 15402 89
all 15403
imp 15404 89
imp 15283 15310
imp 15405 15406
imp 770 14743
all 15408
spec 15409 17 2494
spec 15407 1 15410
mp 15401 15411 2494
mp 15237 15412 2494
mp 13758 15397 15413
mp 13933 15414 2494
subst 15283 1 5 15415 2494
mp 15268 2494 15416
intro 15417
gen 15418
mp 15239 15256 15419
intro 15420
dne 15421
intro 15422
intro 15423
intro 15424
gen 15425
gen 15426
gen 15427
gen 15428
gen 15429
gen 15430
gen 15431
mp 844 15222 15432
intro 15433
imp 451 371
imp 332 15435
all 15436
+ 282 17
+ 15438 1
= 15439 5
imp 15440 89
all 15441
imp 15442 89
imp 15443 89
imp 15437 15444
imp 15445 89
imp 15446 89
imp 332 15447
imp 15448 89
imp 15449 89
all 15450
+ 599 127
+ 15452 1
= 15453 5
imp 15454 89
all 15455
imp 15456 89
imp 15457 89
imp 374 15458
imp 15459 89
imp 15460 89
imp 332 15461
imp 15462 89
imp 15463 89
all 15464
imp 15465 89
spec 384 128 2494
spec 15466 5 15467
imp 819 281
imp 1011 15469
all 15470
all 15471
imp 15472 89
imp 1081 15473
imp 15474 89
imp 15475 89
all 15476
imp 15477 89
imp 15478 89
all 15479
imp 15480 89
imp 786 737
imp 770 15482
all 15483
all 15484
imp 15485 89
all 15486
imp 10661 371
imp 332 15488
all 15489
imp 819 737
imp 1011 15491
all 15492
all 15493
imp 15494 89
all 15495
imp 15496 89
imp 8242 15497
imp 15490 15498
imp 332 15499
imp 14742 737
imp 598 15501
all 15502
all 15503
imp 15504 89
all 15505
imp 15506 89
imp 10776 15507
imp 374 15508
imp 332 15509
all 15510
= 1511 608
imp 15512 89
all 15513
imp 15514 89
imp 15515 89
imp 605 15516
imp 15517 89
imp 15518 737
imp 598 15519
all 15520
all 15521
imp 15522 89
all 15523
imp 15524 89
imp 13804 15525
imp 374 15526
imp 332 15527
all 15528
all 15529
spec 750 142 2494
spec 15530 127 15531
spec 15511 17 15532
spec 15500 1 15533
mp 332 15534 2494
mp 15437 15535 2494
= 1344 15438
imp 15537 89
all 15538
imp 15539 89
= 1503 15452
imp 15541 89
all 15542
imp 15543 89
imp 15457 8242
imp 15544 15545
imp 123 10776
imp 10740 15547
all 15548
spec 140 142 2494
spec 15549 9797 15550
spec 15546 1 15551
= 9797 9797
spec 15538 5 2494
refl 9797
law 15555
mp 15553 15554 15556
intro 15557
mp 15540 15552 15558
mp 15443 15559 2494
mp 4012 15536 15560
= 8278 1185
imp 15562 89
all 15563
imp 15564 89
+ 1190 282
= 17 15566
imp 15567 89
all 15568
imp 15569 89
imp 15570 89
imp 15565 15571
imp 15572 89
imp 14742 281
imp 1180 15574
all 15575
all 15576
imp 15577 89
imp 15573 15578
imp 15579 89
imp 15580 89
all 15581
imp 15582 89
imp 15583 89
all 15584
imp 15585 89
* 650 127
s 15587
= 649 15588
imp 15589 89
all 15590
imp 15591 89
* 1 15588
+ 15593 142
= 5 15594
imp 15595 89
all 15596
imp 15597 89
imp 15598 89
imp 15592 15599
imp 15600 89
= 142 14394
imp 15602 89
all 15603
imp 15604 89
imp 15605 89
imp 14392 15606
imp 15607 89
= 127 14394
imp 15609 89
all 15610
imp 15611 89
imp 15612 89
imp 14392 15613
imp 15614 89
imp 15608 15615
imp 1011 15616
all 15617
all 15618
imp 15619 89
imp 15601 15620
imp 15621 89
imp 15622 89
all 15623
imp 10661 503
imp 332 15625
all 15626
imp 8246 584
imp 332 15628
all 15629
* 876 142
s 15631
= 184 15632
imp 15633 89
all 15634
imp 15635 89
* 1 15632
+ 15637 17
= 5 15638
imp 15639 89
all 15640
imp 15641 89
imp 15642 89
imp 15636 15643
imp 15644 89
= 282 608
imp 15646 89
all 15647
imp 15648 89
imp 15649 89
imp 605 15650
imp 15651 89
imp 15652 622
imp 1180 15653
all 15654
all 15655
imp 15656 89
imp 15645 15657
imp 15658 89
imp 15659 89
all 15660
imp 15661 89
imp 367 15662
imp 15630 15663
imp 580 15664
imp 367 455
imp 332 15666
all 15667
= 5 13926
imp 15669 89
all 15670
imp 15671 89
imp 15672 89
imp 13925 15673
imp 15674 89
= 599 779
imp 15676 89
all 15677
imp 15678 89
imp 15679 89
imp 776 15680
imp 15681 89
= 127 779
imp 15683 89
all 15684
imp 15685 89
imp 15686 89
imp 776 15687
imp 15688 89
imp 15682 15689
imp 598 15690
all 15691
all 15692
imp 15693 89
imp 15675 15694
imp 15695 89
imp 15696 89
all 15697
imp 15698 89
imp 451 15699
imp 15668 15700
imp 447 15701
all 15702
spec 638 1 2494
spec 637 5 15704
spec 15703 127 15705
spec 15665 17 15706
mp 328 15707 2494
mp 15627 15708 2494
= 15453 17
imp 15710 89
all 15711
imp 15712 89
= 128 15452
imp 15714 89
all 15715
imp 15716 89
+ 606 142
= 143 15718
imp 15719 89
all 15720
imp 15721 89
+ 15718 1
= 15723 5
imp 15724 89
all 15725
imp 15726 89
imp 15727 722
imp 15722 15728
spec 4015 15438 4016
spec 15729 5 15730
+ 17 282
= 15732 15438
spec 15715 282 2494
spec 9452 282 9453
mp 15733 15734 15735
intro 15736
mp 15717 15731 15737
mp 15713 15738 2494
mp 132 15709 15739
= 8331 1298
imp 15741 89
all 15742
imp 15743 89
+ 1303 599
= 17 15745
imp 15746 89
all 15747
imp 15748 89
imp 15749 89
imp 15744 15750
imp 15751 89
imp 14765 281
imp 1292 15753
all 15754
all 15755
imp 15756 89
imp 15752 15757
imp 15758 89
imp 15759 89
all 15760
imp 15761 89
imp 15762 89
all 15763
imp 15764 89
spec 15763 1 2494
imp 819 15615
imp 1011 15767
all 15768
all 15769
imp 15770 89
imp 15601 15771
imp 15772 89
spec 15581 17 2494
mp 15601 2494 2494
= 282 14669
imp 15776 89
all 15777
imp 15778 89
imp 15779 89
imp 14667 15780
imp 15781 89
= 142 14669
imp 15783 89
all 15784
imp 15785 89
imp 15786 89
imp 14667 15787
imp 15788 89
imp 15782 15789
imp 8027 15790
= 282 779
imp 15792 89
all 15793
imp 15794 89
imp 15795 89
imp 776 15796
imp 15797 89
imp 15682 15798
imp 1292 15799
all 15800
spec 15801 5 2494
spec 15791 1 15802
mp 1011 15803 2494
* 386 810
s 15805
= 7 15806
imp 15807 89
all 15808
imp 15809 89
* 1 15806
+ 15811 5
= 1249 15812
imp 15813 89
all 15814
imp 15815 89
imp 15816 89
imp 15810 15817
imp 15818 89
imp 15819 15782
imp 8027 15820
imp 14765 15682
imp 1292 15822
all 15823
spec 15824 5 2494
spec 15821 1 15825
mp 1011 15826 2494
mp 819 15827 2494
mp 15608 15804 15828
intro 15829
intro 15830
gen 15831
gen 15832
mp 15770 15775 15833
intro 15834
mp 15773 15774 15835
intro 15836
mp 15583 15766 15837
intro 15838
intro 15839
mp 15619 2494 2494
intro 15841
intro 15842
mp 15621 2494 15843
intro 15844
dne 15845
mp 15619 15840 15846
intro 15847
intro 15775
intro 15849
mp 15621 2494 15850
intro 15851
dne 15852
mp 15601 15848 15853
intro 15854
mp 15622 15855 2494
mp 15765 2494 15856
intro 15857
gen 15858
mp 15624 15740 15859
intro 15860
dne 15861
mp 15586 2494 15862
intro 15863
gen 15864
mp 15487 15561 15865
intro 15866
dne 15867
intro 15868
mp 15443 2494 2494
intro 15870
intro 15871
mp 15445 2494 15872
intro 15873
dne 15874
mp 15443 15869 15875
intro 15876
mp 15437 2494 2494
intro 15878
intro 15879
mp 15445 2494 15880
intro 15881
dne 15882
mp 15437 15877 15883
intro 15884
mp 15446 2494 2494
intro 15886
intro 15887
mp 15448 2494 15888
intro 15889
dne 15890
mp 15446 15885 15891
intro 15892
mp 332 2494 2494
intro 15894
intro 15895
mp 15448 2494 15896
intro 15897
dne 15898
mp 332 15893 15899
intro 15900
mp 15449 15901 2494
mp 15481 2494 15902
intro 15903
gen 15904
mp 15451 15468 15905
intro 15906
dne 15907
gen 15908
gen 15909
gen 15910
gen 15911
mp 803 15434 15912
intro 15913
imp 786 15615
imp 1927 15915
all 15916
all 15917
imp 15918 89
all 15919
imp 15920 89
imp 367 15921
all 15922
spec 15922 5 2494
mp 7196 15924 7222
intro 15925
= 184 648
imp 15927 89
all 15928
imp 15929 89
imp 15930 15915
all 15931
all 15932
imp 15933 89
all 15934
imp 15935 89
imp 510 15936
imp 15922 15937
all 15938
= 2 17
imp 15940 89
all 15941
imp 15942 89
imp 266 738
all 15944
all 15945
imp 15946 89
all 15947
imp 15948 89
imp 15943 15949
ind 15922
= 0 274
imp 15952 89
all 15953
imp 15954 89
imp 15955 89
imp 272 15956
imp 15957 89
imp 14401 15958
imp 266 15959
all 15960
all 15961
spec 15947 0 2494
= 184 17
imp 15964 89
all 15965
imp 15966 89
spec 196 5 2494
= 752 0
imp 15969 89
all 15970
imp 15971 89
imp 112 7331
imp 15972 15973
spec 13813 0 13814
spec 15974 5 15975
mp 266 15976 2494
spec 112 5 2494
mp 15943 15977 15978
mp 15967 15968 15979
intro 15980
dne 15981
intro 15982
intro 15983
gen 15984
gen 15985
mp 15962 15963 15986
intro 15987
intro 15988
mp 15950 15951 15989
mp 367 2494 2494
= 184 650
imp 15992 89
all 15993
imp 15994 89
imp 819 622
imp 15995 15996
all 15997
all 15998
imp 15999 89
all 16000
imp 16001 89
imp 14676 89
all 16003
imp 786 89
all 16005
imp 16006 89
= 810 274
imp 16008 89
all 16009
imp 16010 89
imp 16011 89
imp 272 16012
imp 16013 89
imp 16014 89
all 16015
imp 16016 89
all 16017
spec 423 282 2494
spec 16018 142 16019
spec 16007 5 16020
imp 14742 15689
imp 880 16022
all 16023
all 16024
imp 16025 89
all 16026
imp 16027 89
* 648 282
s 16029
= 184 16030
imp 16031 89
all 16032
imp 16033 89
* 1 16030
+ 16035 17
= 5 16036
imp 16037 89
all 16038
imp 16039 89
imp 16040 89
imp 16034 16041
imp 16042 89
imp 15798 15689
imp 770 16044
all 16045
all 16046
imp 16047 89
imp 16043 16048
imp 16049 89
imp 16050 89
all 16051
imp 10661 1978
imp 332 16053
all 16054
* 650 599
s 16056
= 184 16057
imp 16058 89
all 16059
imp 16060 89
* 1 16057
+ 16062 17
= 5 16063
imp 16064 89
all 16065
imp 16066 89
imp 16067 89
imp 16061 16068
imp 16069 89
= 599 812
imp 16071 89
all 16072
imp 16073 89
imp 16074 89
imp 809 16075
imp 16076 89
= 127 812
imp 16078 89
all 16079
imp 16080 89
imp 16081 89
imp 809 16082
imp 16083 89
imp 16077 16084
imp 1011 16085
all 16086
all 16087
imp 16088 89
imp 16070 16089
imp 16090 89
imp 16091 89
all 16092
imp 16093 89
imp 10661 16094
imp 16055 16095
imp 7385 16096
imp 367 2369
imp 332 16098
all 16099
= 5 15261
imp 16101 89
all 16102
imp 16103 89
imp 16104 89
imp 15260 16105
imp 16106 89
= 606 14735
imp 16108 89
all 16109
imp 16110 89
imp 16111 89
imp 14733 16112
imp 16113 89
= 127 14735
imp 16115 89
all 16116
imp 16117 89
imp 16118 89
imp 14733 16119
imp 16120 89
imp 16114 16121
imp 598 16122
all 16123
all 16124
imp 16125 89
imp 16107 16126
imp 16127 89
imp 16128 89
all 16129
imp 16130 89
imp 8246 16131
imp 16100 16132
imp 7414 16133
all 16134
= 777 608
imp 16136 89
all 16137
imp 16138 89
imp 16139 89
imp 605 16140
imp 16141 89
imp 16142 622
imp 598 16143
all 16144
all 16145
imp 16146 89
imp 594 16147
imp 16148 89
imp 16149 89
all 16150
imp 16151 89
imp 367 16152
imp 587 16153
imp 580 16154
all 16155
all 16156
spec 638 5 2494
spec 16157 127 16158
spec 16135 17 16159
spec 16097 1 16160
mp 447 16161 2494
= 8 606
imp 16163 89
all 16164
imp 16165 89
imp 16166 1978
imp 332 16167
spec 16168 1 2494
mp 332 16169 2494
= 143 599
imp 16171 89
all 16172
imp 16173 89
imp 4012 123
imp 7302 16175
spec 140 1 2494
spec 139 127 16177
spec 16176 282 16178
mp 451 16179 2494
mp 16174 16180 2494
mp 8246 16170 16181
intro 16182
intro 16183
gen 16184
mp 458 16162 16185
= 2097 142
imp 16187 89
all 16188
imp 16189 89
imp 13804 123
imp 14882 16191
spec 139 599 16177
spec 16192 127 16193
* 648 606
s 16195
= 7 16196
imp 16197 89
all 16198
imp 16199 89
* 1 16196
+ 16201 5
= 777 16202
imp 16203 89
all 16204
imp 16205 89
imp 16206 89
imp 16200 16207
imp 16208 89
= 8 777
imp 16210 89
all 16211
imp 16212 89
imp 16209 16213
= 8 810
imp 16215 89
all 16216
imp 16217 89
imp 819 16218
all 16219
= 8 1249
imp 16221 89
all 16222
imp 16223 89
imp 15249 16224
all 16225
all 16226
spec 643 599 2494
spec 16227 282 16228
spec 16220 17 16229
spec 16214 1 16230
mp 14676 16231 2494
mp 16166 16194 16232
mp 16190 16233 2494
mp 451 16186 16234
imp 14765 16084
imp 12743 16236
all 16237
all 16238
imp 16239 89
all 16240
imp 16241 89
spec 16240 1 2494
= 5 282
imp 16244 89
= 752 606
imp 16246 89
all 16247
imp 16248 89
= 599 15362
imp 16250 89
all 16251
imp 16252 89
imp 16253 89
imp 15361 16254
imp 16255 89
= 142 15362
imp 16257 89
all 16258
imp 16259 89
imp 16260 89
imp 15361 16261
imp 16262 89
imp 16256 16263
imp 16249 16264
= 282 14735
imp 16266 89
all 16267
imp 16268 89
imp 16269 89
imp 14733 16270
imp 16271 89
imp 16114 16272
imp 1180 16273
all 16274
spec 16275 5 2494
spec 16265 1 16276
mp 770 16277 2494
* 386 1249
s 16279
= 7 16280
imp 16281 89
all 16282
imp 16283 89
* 1 16280
+ 16285 5
= 1511 16286
imp 16287 89
all 16288
imp 16289 89
imp 16290 89
imp 16284 16291
imp 16292 89
imp 16293 16256
imp 16249 16294
imp 14789 16114
imp 1180 16296
all 16297
spec 16298 5 2494
spec 16295 1 16299
mp 770 16300 2494
mp 14742 16301 2494
mp 15798 16278 16302
intro 16303
spec 14884 282 14885
spec 14891 282 14892
mp 880 16306 2494
mp 7307 16305 16307
mp 16245 16308 2494
mp 770 16304 16309
mp 15689 2494 16310
intro 16311
* 6 777
s 16313
= 184 16314
imp 16315 89
all 16316
imp 16317 89
* 1 16314
+ 16319 17
= 142 16320
imp 16321 89
all 16322
imp 16323 89
imp 16324 89
imp 16318 16325
imp 16326 89
subst 1622 5 282 2494 3522
* 876 810
s 16329
= 7 16330
imp 16331 89
all 16332
imp 16333 89
* 1 16330
+ 16335 5
= 1249 16336
imp 16337 89
all 16338
imp 16339 89
imp 16340 89
imp 16334 16341
imp 16342 89
* 1296 777
s 16344
= 7 16345
imp 16346 89
all 16347
imp 16348 89
* 1 16345
+ 16350 5
= 142 16351
imp 16352 89
all 16353
imp 16354 89
imp 16355 89
imp 16349 16356
imp 16357 89
= 649 16330
imp 16359 89
all 16360
imp 16361 89
+ 16335 142
= 1249 16363
imp 16364 89
all 16365
imp 16366 89
imp 16367 89
imp 16362 16368
imp 16369 89
* 1296 1249
s 16371
= 8278 16372
imp 16373 89
all 16374
imp 16375 89
* 1 16372
+ 16377 282
= 1511 16378
imp 16379 89
all 16380
imp 16381 89
imp 16382 89
imp 16376 16383
imp 16384 89
= 7 16372
imp 16386 89
all 16387
imp 16388 89
+ 16377 5
= 1511 16390
imp 16391 89
all 16392
imp 16393 89
imp 16394 89
imp 16389 16395
imp 16396 89
imp 16397 10030
imp 16385 16398
* 2527 1511
s 16400
= 184 16401
imp 16402 89
all 16403
imp 16404 89
* 1 16401
+ 16406 17
= 2104 16407
imp 16408 89
all 16409
imp 16410 89
imp 16411 89
imp 16405 16412
imp 16413 89
= 7 16401
imp 16415 89
all 16416
imp 16417 89
+ 16406 5
= 2104 16419
imp 16420 89
all 16421
imp 16422 89
imp 16423 89
imp 16418 16424
imp 16425 89
imp 16426 119
imp 16414 16427
all 16428
* 386 2104
s 16430
= 184 16431
imp 16432 89
all 16433
imp 16434 89
* 1 16431
+ 16436 17
= 2507 16437
imp 16438 89
all 16439
imp 16440 89
imp 16441 89
imp 16435 16442
imp 16443 89
= 7 16431
imp 16445 89
all 16446
imp 16447 89
+ 16436 5
= 2507 16449
imp 16450 89
all 16451
imp 16452 89
imp 16453 89
imp 16448 16454
imp 16455 89
imp 16456 119
imp 16444 16457
all 16458
all 16459
= 2705 549
imp 16461 89
all 16462
imp 16463 89
imp 16464 89
imp 547 16465
imp 16466 89
= 2705 704
imp 16468 89
all 16469
imp 16470 89
imp 16471 89
imp 703 16472
imp 16473 89
imp 16474 119
imp 16467 16475
all 16476
all 16477
all 16478
spec 717 810 2494
spec 16479 777 16480
spec 16460 282 16481
spec 16429 127 16482
spec 16399 1 16483
mp 16370 16484 2494
mp 16343 16485 2494
subst 16358 127 1 16486 2494
intro 16487
* 6 1249
s 16489
= 184 16490
imp 16491 89
all 16492
imp 16493 89
* 1 16490
+ 16495 17
= 1511 16496
imp 16497 89
all 16498
imp 16499 89
imp 16500 89
imp 16494 16501
imp 16502 89
refl 282
law 16504
subst 2370 282 5 16328 16505
subst 16503 5 282 16506 2494
mp 16343 16488 16507
subst 16327 282 5 16328 16508
mp 15689 2494 16509
intro 16510
mp 16245 16312 16511
intro 16512
dne 16513
intro 16514
intro 16515
gen 16516
gen 16517
mp 16025 16243 16518
intro 16519
intro 16520
mp 16047 2494 2494
intro 16522
intro 16523
mp 16049 2494 16524
intro 16525
dne 16526
mp 16047 16521 16527
intro 16528
mp 16043 2494 2494
intro 16530
intro 16531
mp 16049 2494 16532
intro 16533
dne 16534
mp 16043 16529 16535
intro 16536
mp 16050 16537 2494
mp 16242 2494 16538
intro 16539
gen 16540
mp 16052 16235 16541
intro 16542
dne 16543
mp 16028 2494 16544
intro 16545
gen 16546
mp 16004 16021 16547
intro 16548
dne 16549
mp 16002 2494 16550
intro 16551
gen 16552
mp 15920 15991 16553
intro 16554
dne 16555
intro 16556
= 25 183
imp 16558 89
all 16559
imp 16560 89
imp 201 123
imp 16561 16562
spec 139 208 16177
spec 16563 17 16564
spec 117 1 2494
mp 117 16565 16566
mp 510 16567 2494
mp 367 16557 16568
intro 16569
intro 16570
gen 16571
mp 15939 15990 16572
mp 15923 15926 16573
intro 16574
intro 16575
intro 16576
gen 16577
gen 16578
gen 16579
gen 16580
mp 751 15914 16581
intro 16582
+ 557 5
= 16584 282
imp 16585 89
all 16586
imp 16587 89
imp 16588 89
imp 703 16589
imp 16590 89
+ 557 17
= 16592 282
imp 16593 89
all 16594
imp 16595 89
imp 16596 89
imp 547 16597
imp 16598 89
= 752 16030
imp 16600 89
all 16601
imp 16602 89
* 16030 1
+ 16604 127
= 16605 599
imp 16606 89
all 16607
imp 16608 89
imp 16609 89
imp 16603 16610
imp 16611 89
= 7 16030
imp 16613 89
all 16614
imp 16615 89
+ 16604 5
= 16617 599
imp 16618 89
all 16619
imp 16620 89
imp 16621 89
imp 16616 16622
imp 16623 89
imp 16624 1885
imp 16612 16625
* 16057 1
+ 16627 17
= 16628 606
imp 16629 89
all 16630
imp 16631 89
imp 16632 89
imp 16061 16633
imp 16634 89
= 7 16057
imp 16636 89
all 16637
imp 16638 89
+ 16627 5
= 16640 606
imp 16641 89
all 16642
imp 16643 89
imp 16644 89
imp 16639 16645
imp 16646 89
imp 16647 119
imp 16635 16648
all 16649
= 674 777
imp 16651 89
all 16652
imp 16653 89
imp 16654 89
imp 673 16655
imp 16656 89
= 392 777
imp 16658 89
all 16659
imp 16660 89
imp 16661 89
imp 390 16662
imp 16663 89
imp 16664 119
imp 16657 16665
all 16666
all 16667
spec 693 142 2494
spec 16668 267 16669
spec 16650 5 16670
spec 16626 1 16671
+ 16035 5
= 599 16673
imp 16674 89
all 16675
imp 16676 89
imp 16677 89
imp 16616 16678
imp 16679 89
imp 16680 16624
* 601 1
+ 16682 5
= 16683 606
imp 16684 89
all 16685
imp 16686 89
imp 16687 89
imp 605 16688
imp 16689 89
imp 615 16690
all 16691
= 777 274
imp 16693 89
all 16694
imp 16695 89
imp 16696 89
imp 272 16697
imp 16698 89
= 406 777
imp 16700 89
all 16701
imp 16702 89
imp 16703 89
imp 272 16704
imp 16705 89
imp 16699 16706
all 16707
all 16708
spec 698 142 2494
spec 16709 127 16710
spec 16692 17 16711
spec 16681 5 16712
mp 556 16713 2494
mp 16599 16672 16714
spec 16681 1 16712
mp 711 16716 2494
mp 16591 16715 16717
intro 16718
intro 16719
gen 16720
gen 16721
gen 16722
gen 16723
gen 16724
mp 718 16583 16725
intro 16726
mp 272 2494 2494
intro 16728
intro 16729
mp 280 2494 16730
intro 16731
dne 16732
mp 272 2494 16733
mp 278 2494 2494
intro 16735
intro 16736
mp 280 2494 16737
intro 16738
dne 16739
spec 16594 1 2494
* 515 5
+ 16742 17
= 16743 1
subst 3730 142 274 2494 3732
= 16743 42
= 557 548
spec 66 268 2494
spec 16747 1 16748
refl 406
law 16750
subst 16746 405 273 16749 16751
subst 16744 274 142 16745 16752
mp 407 16741 16753
intro 16754
mp 16596 2494 16755
intro 16756
gen 16757
mp 277 16740 16758
intro 16759
dne 16760
mp 410 16734 16761
intro 16762
intro 16763
gen 16764
gen 16765
gen 16766
gen 16767
mp 699 16727 16768
intro 16769
imp 660 89
all 16771
+ 655 17
= 656 16773
= 8366 9451
= 142 127
imp 16775 16776
spec 8372 17 8373
spec 16777 655 16778
+ 13616 142
= 16780 1
= 599 1
* 650 1
+ 16783 127
+ 13616 127
= 16784 16785
= 752 650
imp 16787 89
all 16788
imp 16789 89
= 649 876
imp 16791 89
all 16792
imp 16793 89
+ 1031 127
= 16795 599
+ 16783 142
= 16797 599
imp 16798 219
imp 16796 16799
imp 16794 16800
= 8278 1296
imp 16802 89
all 16803
imp 16804 89
+ 1184 142
= 16806 606
* 876 1
+ 16808 282
= 16809 606
imp 16810 219
imp 16807 16811
imp 16805 16812
all 16813
= 8331 2527
imp 16815 89
all 16816
imp 16817 89
+ 1297 282
= 16819 777
* 1296 1
+ 16821 17
= 16822 777
imp 16823 219
imp 16820 16824
imp 16818 16825
all 16826
all 16827
= 649 2725
imp 16829 89
all 16830
imp 16831 89
+ 2528 127
= 16833 810
* 2527 1
+ 16835 17
= 16836 810
imp 16837 219
imp 16834 16838
imp 16832 16839
all 16840
all 16841
all 16842
all 8299
spec 668 282 2494
spec 16844 142 16845
spec 16843 17 16846
spec 16828 127 16847
spec 16814 1 16848
spec 16801 5 16849
mp 16790 16850 2494
mp 660 16851 2494
mp 657 16852 2494
mp 123 3917 16853
= 8278 876
imp 16855 89
all 16856
imp 16857 89
= 16780 599
= 16784 599
imp 16860 367
imp 16859 16861
imp 16858 16862
= 8331 1296
imp 16864 89
all 16865
imp 16866 89
+ 1184 282
= 16868 606
+ 16808 142
= 16870 606
imp 16871 219
imp 16869 16872
imp 16867 16873
all 16874
= 8344 2527
imp 16876 89
all 16877
imp 16878 89
+ 1297 599
= 16880 777
imp 16881 16824
imp 16879 16882
all 16883
all 16884
spec 16843 127 16846
spec 16885 17 16886
spec 16875 5 16887
spec 16863 1 16888
mp 654 16889 2494
mp 657 16890 2494
mp 660 16891 2494
mp 219 16854 16892
subst 1622 5 1 16893 3522
subst 3525 1 5 16894 3613
refl 16773
law 16896
subst 16786 5 1 16895 16897
= 1 16795
refl 659
law 16900
subst 16899 659 282 2494 16901
subst 16782 659 16773 16898 16902
subst 16781 282 16773 16903 2494
mp 16774 16779 16904
mp 13495 2494 16905
intro 16906
gen 16907
mp 16772 2494 16908
intro 16909
dne 16910
mp 37 2494 16911
intro 16912
gen 16913
mp 677 2494 16914
intro 16915
dne 16916
intro 16917
mp 685 2494 2494
intro 16919
intro 16920
mp 687 2494 16921
intro 16922
dne 16923
mp 685 16918 16924
intro 16925
mp 390 2494 2494
intro 16927
intro 16928
mp 687 2494 16929
intro 16930
dne 16931
mp 390 16926 16932
intro 16933
mp 688 16934 2494
intro 16935
mp 678 2494 2494
intro 16937
intro 16938
mp 680 2494 16939
intro 16940
dne 16941
mp 678 16936 16942
intro 16943
intro 10451
intro 16945
mp 680 2494 16946
intro 16947
dne 16948
mp 673 16944 16949
intro 16950
mp 681 16951 2494
intro 16952
intro 16953
gen 16954
gen 16955
gen 16956
gen 16957
mp 694 16770 16958
intro 16959
s 16780
+ 16961 1
= 16962 16780
imp 16963 89
all 16964
imp 16965 89
spec 196 656 2494
+ 16795 1
= 16968 16780
imp 16969 89
all 16970
imp 16971 89
= 16962 16795
imp 16973 89
all 16974
imp 16975 89
+ 13971 282
s 16977
+ 16978 1
* 876 17
+ 16980 142
= 16979 16981
imp 16982 89
all 16983
imp 16984 89
+ 16981 1
= 16986 5
imp 16987 89
all 16988
imp 16989 89
= 16979 5
imp 16991 89
all 16992
imp 16993 89
imp 16990 16994
imp 16985 16995
* 1296 142
+ 16997 599
s 16998
+ 16999 1
= 17000 17
imp 17001 89
all 17002
imp 17003 89
= 17000 5
imp 17005 89
all 17006
imp 17007 89
imp 123 17008
imp 17004 17009
all 17010
s 656
spec 140 17012 2494
spec 17011 659 17013
spec 16996 656 17014
+ 13616 650
+ 17016 1
= 17017 16795
imp 17018 89
all 17019
imp 17020 89
= 16962 17016
imp 17022 89
all 17023
imp 17024 89
+ 13971 876
= 16979 17026
imp 17027 89
all 17028
imp 17029 89
+ 17026 1
= 17031 5
imp 17032 89
all 17033
imp 17034 89
imp 17035 16994
imp 17030 17036
+ 655 648
spec 17011 17038 17013
spec 17037 659 17039
+ 13616 648
+ 17041 1
= 17042 17016
imp 17043 89
all 17044
imp 17045 89
= 16962 17041
imp 17047 89
all 17048
imp 17049 89
+ 13971 650
= 16979 17051
imp 17052 89
all 17053
imp 17054 89
+ 17051 1
= 17056 5
imp 17057 89
all 17058
imp 17059 89
imp 17060 16994
imp 17055 17061
+ 655 386
spec 17011 17063 17013
spec 17062 17038 17064
= 17012 17063
= 16961 1
imp 17067 16994
spec 125 17012 2494
spec 17068 17063 17069
= 1 17041
addS 655 127
law 17072
refl 17063
law 17074
subst 17071 17063 17012 17073 17075
mp 17066 17070 17076
mp 17050 17065 17077
+ 13616 1
= 17079 13616
imp 17080 89
all 17081
imp 17082 89
+ 13971 1
= 17084 13971
imp 17085 89
all 17086
imp 17087 89
+ 13971 5
= 17056 17089
imp 17090 89
all 17091
imp 17092 89
imp 8434 17093
imp 17088 17094
+ 16997 1
= 17096 16997
imp 17097 89
all 17098
imp 17099 89
+ 16997 17
+ 17101 1
+ 16997 5
= 17102 17103
imp 17104 89
all 17105
imp 17106 89
imp 123 17107
imp 17100 17108
all 17109
+ 15062 1
= 17111 127
imp 17112 89
all 17113
imp 17114 89
+ 15062 17
+ 17116 1
= 17117 150
imp 17118 89
all 17119
imp 17120 89
imp 123 17121
imp 17115 17122
all 17123
all 17124
spec 159 655 2494
spec 17125 655 17126
spec 17110 386 17127
spec 17095 648 17128
spec 107 655 2494
mp 17083 17129 17130
mp 654 17131 2494
mp 17046 17078 17132
mp 17025 17040 17133
+ 1031 1
= 17135 16795
imp 17136 89
all 17137
imp 17138 89
= 17017 1031
imp 17140 89
all 17141
imp 17142 89
= 17031 16980
imp 17144 89
all 17145
imp 17146 89
+ 16980 1
= 17148 5
imp 17149 89
all 17150
imp 17151 89
imp 17152 17035
imp 17147 17153
+ 16997 1296
+ 17155 1
= 17156 17
imp 17157 89
all 17158
imp 17159 89
= 17156 5
imp 17161 89
all 17162
imp 17163 89
imp 123 17164
imp 17160 17165
all 17166
spec 140 17038 2494
spec 17167 658 17168
spec 17154 659 17169
* 650 183
+ 17171 1
= 17172 1031
imp 17173 89
all 17174
imp 17175 89
= 17017 17171
imp 17177 89
all 17178
imp 17179 89
* 876 386
= 17031 17181
imp 17182 89
all 17183
imp 17184 89
+ 17181 1
= 17186 5
imp 17187 89
all 17188
imp 17189 89
imp 17190 17035
imp 17185 17191
* 648 6
spec 17167 17193 17168
spec 17192 658 17194
= 17038 17193
= 17016 1
imp 17197 17035
spec 125 17038 2494
spec 17198 17193 17199
= 1 17171
mulS 648 5
law 17202
refl 17193
law 17204
subst 17201 17193 17038 17203 17205
mp 17196 17200 17206
mp 17180 17195 17207
= 17186 1184
imp 17209 89
all 17210
imp 17211 89
imp 7331 17212
imp 13970 17213
= 8344 1296
imp 17215 89
all 17216
imp 17217 89
* 1296 17
+ 17219 1
= 17220 1297
imp 17221 89
all 17222
imp 17223 89
imp 123 17224
imp 17218 17225
all 17226
= 14962 127
imp 17228 89
all 17229
imp 17230 89
* 2527 17
+ 17232 1
= 17233 163
imp 17234 89
all 17235
imp 17236 89
imp 123 17237
imp 17231 17238
all 17239
all 17240
spec 172 648 2494
spec 17241 648 17242
spec 17227 6 17243
spec 17214 1 17244
mp 13966 17245 14004
mp 201 17246 2494
mp 17176 17208 17247
mp 17143 17170 17248
= 659 659
spec 17137 17 2494
mp 17250 17251 16901
intro 17252
mp 17139 17249 17253
mp 17021 17134 17254
mp 16976 17015 17255
= 659 656
= 16795 1
imp 17258 16990
spec 125 659 2494
spec 17259 656 17260
= 1 16780
refl 656
law 17263
subst 17262 656 282 2494 17264
subst 17258 282 656 17265 2494
mp 17257 17261 17266
mp 16972 17256 17267
mp 16966 16967 17268
intro 17269
imp 219 89
spec 646 1 2494
spec 645 5 17272
mp 17271 17273 2494
mp 201 17270 17274
intro 17275
dne 17276
intro 17277
intro 17278
intro 17279
gen 17280
gen 17281
gen 17282
gen 17283
gen 17284
gen 17285
mp 669 16960 17286
intro 17287
imp 3525 89
spec 225 1 2494
spec 224 5 17290
mp 219 17291 10160
imp 1885 136
spec 125 5 2494
spec 17293 1 17294
subst 3525 1 5 2494 3613
mp 119 17295 17296
mp 123 2494 17297
intro 17298
mp 17289 17292 17299
intro 17300
gen 17301
gen 17302
mp 647 17288 17303
intro 17304
+ 5 273
= 17306 142
spec 7300 273 2494
* 5 515
+ 17 17309
= 17310 1
spec 7848 273 7849
subst 17311 274 142 16745 17312
mp 17307 17308 17313
intro 17314
mp 7302 2494 17315
intro 17316
gen 17317
mp 277 16740 17318
intro 17319
dne 17320
intro 17321
gen 17322
gen 17323
gen 17324
gen 17325
mp 644 17305 17326
intro 17327
s 8323
* 17329 1
* 16030 17
s 17331
= 17330 17332
imp 17333 89
all 17334
imp 17335 89
imp 1838 17336
all 17337
imp 17338 89
all 17339
imp 219 455
imp 332 17341
all 17342
* 6 599
s 17344
* 17345 1
* 14663 17
s 17347
= 17346 17348
imp 17349 89
all 17350
imp 17351 89
imp 510 17352
all 17353
imp 17354 89
all 17355
imp 17356 89
imp 17343 17357
imp 447 17358
spec 529 17 2494
spec 17359 5 17360
mp 580 17361 2494
mp 587 17362 2494
+ 16035 127
= 5 17364
imp 17365 89
all 17366
imp 17367 89
imp 17368 89
imp 16603 17369
imp 17370 89
imp 786 15689
imp 770 17372
all 17373
all 17374
imp 17375 89
imp 17371 17376
imp 17377 89
imp 17378 89
all 17379
imp 17380 89
s 16742
* 514 282
+ 17383 17
* 17382 17384
+ 282 17385
= 17386 549
imp 17387 89
all 17388
imp 17389 89
imp 17390 89
imp 547 17391
imp 17392 89
* 16057 127
s 17394
* 16056 606
+ 17396 142
* 17395 17397
+ 606 17398
= 17399 608
imp 17400 89
all 17401
imp 17402 89
imp 17403 89
imp 605 17404
imp 17405 89
imp 615 17406
imp 598 17407
all 17408
all 17409
imp 17410 89
imp 17393 17411
imp 17412 89
s 405
* 267 142
+ 17415 5
* 17414 17416
+ 142 17417
spec 17379 17418 2494
= 25 514
imp 17420 89
all 17421
imp 17422 89
imp 136 14890
spec 190 5 2494
spec 17424 267 17425
= 143 514
imp 17427 89
all 17428
imp 17429 89
imp 4012 136
imp 8234 17431
imp 123 722
imp 1329 17433
all 17434
spec 140 5 2494
spec 17435 127 17436
spec 17432 267 17437
mp 7216 17438 2494
+ 14566 1
= 17440 514
imp 17441 89
all 17442
imp 17443 89
= 143 14566
imp 17445 89
all 17446
imp 17447 89
* 51 282
= 1344 17449
imp 17450 89
all 17451
imp 17452 89
+ 17449 1
= 17454 5
imp 17455 89
all 17456
imp 17457 89
imp 17458 4012
imp 17453 17459
imp 123 8242
imp 10708 17461
all 17462
spec 140 127 2494
spec 17463 14098 17464
spec 17460 267 17465
= 127 14098
spec 10031 14098 10032
= 1 14566
spec 56 127 2494
refl 14098
law 17471
subst 17469 14098 127 17470 17472
mp 17467 17468 17473
mp 17448 17466 17474
= 143 142
imp 17476 89
all 17477
imp 17478 89
= 17454 655
imp 17480 89
all 17481
imp 17482 89
imp 4012 17483
imp 8186 17484
= 319 650
imp 17486 89
all 17487
imp 17488 89
+ 4321 1
= 17490 1031
imp 17491 89
all 17492
imp 17493 89
imp 123 17494
imp 17489 17495
all 17496
= 17490 163
imp 17498 89
all 17499
imp 17500 89
imp 123 17501
imp 580 17502
all 17503
all 17504
spec 172 51 2494
spec 17505 183 17506
spec 17497 127 17507
spec 17485 127 17508
spec 323 17 2494
mp 8182 17509 17510
spec 107 127 2494
mp 17479 17511 17512
mp 17444 17475 17513
mp 17430 17439 17514
mp 17423 17426 17515
mp 547 2494 17516
* 1 17416
+ 17518 142
* 17519 268
+ 17520 5
= 17418 17521
spec 17388 17519 2494
s 557
* 17524 17384
+ 282 17525
* 1 17384
+ 17527 282
* 17528 515
+ 17529 17
= 17526 17530
s 16604
* 16029 599
+ 17533 5
* 17532 17534
+ 599 17535
* 1 17534
+ 17537 599
* 17538 16030
+ 17539 5
= 17536 17540
all 17541
s 16627
* 16056 17
+ 17544 5
* 17543 17545
+ 17 17546
* 1 17545
+ 17548 17
* 17549 16057
+ 17550 5
= 17547 17551
all 17552
all 17553
spec 542 267 2494
spec 17554 142 17555
spec 17542 5 17556
spec 17531 1 17557
mp 17522 17523 17558
intro 17559
mp 17390 17517 17560
intro 17561
mp 17393 2494 17562
= 16682 17398
imp 17564 89
all 17565
imp 17566 89
* 15224 1
= 17568 5
imp 17569 89
all 17570
imp 17571 89
+ 777 5
= 17573 15261
imp 17574 89
all 17575
imp 17576 89
imp 17577 89
imp 15260 17578
imp 17579 89
imp 17572 17580
imp 15268 17581
+ 17533 127
* 17332 17583
= 184 15270
imp 17585 89
all 17586
imp 17587 89
+ 15275 17
= 810 17589
imp 17590 89
all 17591
imp 17592 89
imp 17593 89
imp 17588 17594
imp 17595 89
* 15270 1
= 17597 5
imp 17598 89
all 17599
imp 17600 89
+ 810 5
= 17602 17589
imp 17603 89
all 17604
imp 17605 89
imp 17606 89
imp 17588 17607
imp 17608 89
imp 17601 17609
imp 17596 17610
all 17611
= 184 15806
imp 17613 89
all 17614
imp 17615 89
+ 15811 17
= 1249 17617
imp 17618 89
all 17619
imp 17620 89
imp 17621 89
imp 17616 17622
imp 17623 89
* 15806 1
= 17625 5
imp 17626 89
all 17627
imp 17628 89
+ 1249 5
= 17630 17617
imp 17631 89
all 17632
imp 17633 89
imp 17634 89
imp 17616 17635
imp 17636 89
imp 17629 17637
imp 17624 17638
all 17639
all 17640
= 1511 549
imp 17642 89
all 17643
imp 17644 89
imp 17645 89
imp 547 17646
imp 17647 89
+ 1511 5
= 17649 549
imp 17650 89
all 17651
imp 17652 89
imp 17653 89
imp 547 17654
imp 17655 89
imp 561 17656
imp 17648 17657
all 17658
all 17659
all 17660
spec 575 599 2494
spec 17661 282 17662
spec 17641 5 17663
spec 17612 1 17664
spec 17582 17584 17665
mp 615 17666 2494
= 16682 17395
imp 17668 89
all 17669
imp 17670 89
* 876 606
s 17672
* 17673 142
s 17674
= 17568 17675
imp 17676 89
all 17677
imp 17678 89
* 17675 5
= 17568 17680
imp 17681 89
all 17682
imp 17683 89
imp 17679 17684
= 17597 17
imp 17686 89
all 17687
imp 17688 89
= 17597 69
imp 17690 89
all 17691
imp 17692 89
imp 17689 17693
all 17694
spec 352 17329 2494
spec 17695 17332 17696
spec 17685 17583 17697
* 6 606
s 17699
* 17700 1
= 17701 17675
imp 17702 89
all 17703
imp 17704 89
imp 7777 17705
spec 17706 5 2494
mp 598 17707 2494
mp 17671 17698 17708
mp 17567 17667 17709
intro 17710
intro 17711
gen 17712
gen 17713
mp 17410 17563 17714
intro 17715
mp 17413 17419 17716
intro 17717
mp 17381 2494 17718
intro 17719
gen 17720
mp 17340 17363 17721
intro 17722
dne 17723
intro 17724
intro 17725
intro 17726
gen 17727
gen 17728
gen 17729
gen 17730
mp 639 17328 17731
intro 17732
mp 547 2494 2494
intro 17734
intro 17735
mp 555 2494 17736
intro 17737
dne 17738
mp 547 2494 17739
mp 553 2494 2494
intro 17741
intro 17742
mp 555 2494 17743
intro 17744
dne 17745
= 5163 17364
imp 17747 89
all 17748
imp 17749 89
= 16604 17
imp 17751 89
all 17752
+ 606 127
+ 16062 142
= 17754 17755
imp 17756 89
all 17757
imp 17758 89
* 8 16030
+ 17760 127
= 5163 17761
spec 17757 8 2494
* 18 16057
+ 17764 142
= 9451 17765
* 5 16030
+ 17767 127
refl 599
law 17769
subst 2088 599 17768 2494 17770
* 17 16057
+ 17772 142
+ 17773 1
= 17774 17765
* 16057 5
= 1 17776
refl 16604
law 17778
subst 17777 16604 17 2494 17779
subst 1659 17 16604 17780 8566
+ 17773 17776
= 17782 1
* 1 6917
* 5 6917
+ 283 127
+ 17785 17786
+ 5 17787
+ 8435 17788
+ 17784 17789
+ 1 17790
= 1 17765
= 17765 1
+ 17785 283
+ 5 17794
+ 8435 17795
+ 17784 17796
+ 1 17797
+ 17798 127
* 5 6979
* 17 6979
+ 17801 9032
+ 17 17802
+ 937 17803
+ 17800 17804
+ 5 17805
+ 17806 142
= 17807 1
+ 17797 127
+ 1 17809
+ 17805 142
+ 5 17811
= 17812 8
= 17811 1
+ 17796 127
+ 17784 17815
+ 17804 142
+ 17800 17817
+ 17800 1
= 17818 17819
= 17817 1
+ 17795 127
+ 8435 17822
+ 17803 142
+ 937 17824
+ 937 1
= 17825 17826
= 17824 1
+ 17794 127
+ 5 17829
+ 17802 142
+ 17 17831
= 17832 25
+ 17802 1
+ 9032 1
+ 17801 17835
= 17834 17836
* 599 606
* 127 17838
+ 17839 5
+ 17840 1
+ 17839 8
= 17841 17842
all 17843
spec 23 17785 2494
spec 17844 283 17845
spec 17837 127 17846
refl 17830
law 17848
subst 17833 17829 17787 17847 17849
+ 17803 1
+ 17 17834
= 17851 17852
+ 127 8
= 174 17854
all 17855
spec 23 5 2494
spec 17856 17794 17857
spec 17853 127 17858
subst 17828 17830 17788 17850 17859
refl 17823
law 17861
subst 17827 17822 17788 17860 17862
+ 17804 1
+ 937 17851
= 17864 17865
+ 9172 5
+ 17867 1
+ 9172 8
= 17868 17869
all 17870
spec 23 8435 2494
spec 17871 17795 17872
spec 17866 127 17873
subst 17821 17823 17789 17863 17874
refl 17816
law 17876
subst 17820 17815 17789 17875 17877
+ 17805 1
+ 17800 17864
= 17879 17880
* 17 17838
+ 17882 5
+ 17883 1
+ 17882 8
= 17884 17885
all 17886
spec 23 17784 2494
spec 17887 17796 17888
spec 17881 127 17889
subst 17814 17816 17790 17878 17890
refl 17810
law 17892
subst 17813 17809 17790 17891 17893
+ 17806 1
+ 5 17879
= 17895 17896
spec 23 1 2494
spec 22 17797 17898
spec 17897 127 17899
subst 17808 17810 17791 17894 17900
= 17765 8366
= 17764 1
+ 6917 282
+ 51 17904
* 13 17905
+ 6979 599
+ 51 17907
* 9865 17908
= 17909 1
+ 17784 8435
+ 1 17911
+ 17912 17795
+ 17800 937
+ 5 17914
+ 17915 17803
= 17916 1
+ 17911 17795
+ 1 17918
+ 17914 17803
+ 5 17920
= 17921 8
+ 17914 1
+ 17800 17826
= 17923 17924
spec 17887 8435 17888
spec 17925 17795 17926
refl 17919
law 17928
subst 17922 17918 17797 17927 17929
+ 17915 1
+ 5 17923
= 17931 17932
spec 22 17911 17898
spec 17933 17795 17934
subst 17917 17919 17798 17930 17935
* 1 17905
* 5 17905
+ 17937 17938
* 5 17908
* 17 17908
+ 17940 17941
= 17942 1
+ 17912 17938
+ 17915 17941
= 17945 17931
= 17941 1
* 5 51
* 5 17904
+ 17948 17949
* 17 17907
+ 6686 17951
= 17952 1
+ 5 17949
+ 17 17951
= 17955 25
+ 6979 1
* 17 17957
+ 17801 70
= 17958 17959
* 127 8
+ 163 341
= 17961 17962
all 17963
spec 74 5 2494
spec 17964 6917 17965
spec 17960 282 17966
refl 17954
law 17968
subst 17956 17949 17794 17967 17969
+ 1 17951
= 17952 17971
refl 17950
law 17973
subst 17972 17948 5 12690 17974
subst 17953 17954 17795 17970 17975
* 17 319
+ 6686 70
= 17977 17978
spec 17964 51 17965
spec 17979 17904 17980
subst 17947 17950 17795 17976 17981
refl 17944
law 17983
subst 17946 17938 17795 17982 17984
+ 1 17941
= 17942 17986
= 17940 1
* 1 17904
+ 52 17989
* 5 17907
+ 17948 17991
= 17992 1
+ 1 17989
+ 5 17991
= 17995 8
* 5 17957
+ 17800 59
= 17997 17998
spec 74 1 2494
spec 73 6917 18000
spec 17999 282 18001
refl 17994
law 18003
subst 17996 17989 17911 18002 18004
+ 1 17991
= 17992 18006
spec 53 1 2494
refl 17990
law 18009
subst 18007 52 1 18008 18010
subst 17993 17994 17912 18005 18011
* 5 319
+ 17948 59
= 18013 18014
spec 73 51 18000
spec 18015 17904 18016
subst 17988 17990 17912 18012 18017
refl 17939
law 18019
subst 17987 17937 17912 18018 18020
subst 17943 17944 17913 17985 18021
* 9865 1
+ 59 70
= 18023 18024
spec 80 1 2494
spec 79 5 18026
spec 18025 17905 18027
subst 17910 17939 17913 18022 18028
subst 17910 17913 17798 17936 18029
* 13 16030
* 9865 16057
= 18032 18023
= 16057 1
+ 17904 51
+ 17907 51
= 18036 1
+ 51 282
+ 6917 18038
+ 6979 319
+ 51 17957
= 18040 18041
+ 17838 8
+ 17838 1
+ 5 18044
= 18043 18045
all 18046
spec 34 6917 2494
spec 18047 51 18048
spec 18042 282 18049
+ 6917 13014
+ 599 51
+ 6979 18052
= 18053 17957
spec 9523 51 9524
refl 18051
law 18056
subst 18054 13014 18038 18055 18057
+ 17907 1
+ 6979 1503
= 18059 18060
+ 17838 5
+ 18062 1
= 18063 18043
all 18064
spec 23 6917 2494
spec 18065 282 18066
spec 18061 51 18067
subst 18037 18051 18039 18058 18068
subst 18037 18039 17905 18050 18069
s 17904
= 1 18036
+ 17904 0
s 18073
+ 17907 0
s 18075
= 18076 208
add0 17904
law 18078
refl 18074
law 18080
subst 18077 18073 17904 18079 18081
addS 17904 0
law 18083
subst 18037 18074 18071 18082 18084
refl 18035
law 18086
subst 18072 18035 18071 18085 18087
= 16057 208
= 16056 1
* 13000 282
* 18038 599
= 18092 1
+ 282 6917
spec 9523 6917 9524
+ 17449 6917
* 51 599
+ 18097 6979
+ 1 6979
= 18098 18099
spec 56 282 2494
refl 18096
law 18102
subst 18100 17449 282 18101 18103
* 18038 1
+ 55 1283
= 18105 18106
+ 51 5
* 18108 1
+ 55 59
= 18109 18110
all 18111
spec 80 51 2494
spec 18112 142 18113
spec 18107 282 18114
subst 18093 18096 18094 18104 18115
subst 18093 18094 17904 18095 18116
= 16056 9058
= 650 1
= 1 13014
= 13014 1
+ 142 0
s 18122
= 12616 208
add0 142
law 18125
refl 18123
law 18127
subst 18124 18122 142 18126 18128
addS 142 0
law 18130
subst 18121 18123 648 18129 18131
refl 13012
law 18133
subst 18120 13012 648 18132 18134
subst 18119 13012 13000 13017 18135
refl 16029
law 18137
subst 18118 648 13000 18136 18138
subst 18090 18091 17904 18117 18139
refl 16030
law 18141
subst 18089 16029 17904 18140 18142
subst 18034 18071 18035 18088 18143
subst 18034 18035 17905 18070 18144
refl 18031
law 18146
subst 18033 16030 17905 18145 18147
= 17764 16062
refl 17760
law 18150
subst 18149 8 13 9891 18151
subst 17903 18031 17906 18148 18152
subst 17903 17906 17798 18030 18153
refl 17761
law 18155
subst 17902 17760 17798 18154 18156
subst 17793 17799 17791 17901 18157
subst 17792 17761 17791 18158 18156
+ 17788 17912
+ 9032 142
+ 17801 18161
+ 17 18162
+ 18163 17915
= 18164 1
+ 8435 17787
+ 17784 18166
+ 1 18167
+ 5 18168
+ 937 18162
+ 17800 18170
+ 5 18171
+ 17 18172
= 18173 1
+ 5 18167
+ 1 18175
+ 17 18171
+ 5 18177
= 18178 8
= 18177 1
+ 5 18166
+ 17784 18181
+ 17 18170
+ 17800 18183
= 18184 17819
+ 17 17826
+ 937 25
= 18186 18187
+ 5 128
= 17854 18189
all 18190
spec 34 5 2494
spec 18191 8435 18192
spec 18188 17787 18193
refl 18182
law 18195
subst 18185 18181 17789 18194 18196
+ 17 17819
+ 17800 25
= 18198 18199
spec 18191 17784 18192
spec 18200 18166 18201
subst 18180 18182 17790 18197 18202
refl 18176
law 18204
subst 18179 18175 17790 18203 18205
spec 18191 1 18192
spec 32 18167 18207
subst 18174 18176 17791 18206 18208
+ 17787 17912
+ 5 18210
+ 18162 17915
+ 17 18212
= 18213 25
= 18212 1
+ 8435 17786
+ 17784 18216
+ 1 18217
+ 17785 18218
+ 937 18161
+ 17800 18220
+ 5 18221
+ 17801 18222
= 18223 1
+ 17785 18217
+ 1 18225
+ 17801 18221
+ 5 18227
= 18228 8
= 18227 1
+ 17785 18216
+ 17784 18231
+ 17801 18220
+ 17800 18233
= 18234 17819
+ 17801 17826
+ 17801 1
+ 937 18237
= 18236 18238
+ 17839 1
+ 5 18240
= 17842 18241
all 18242
spec 34 17785 2494
spec 18243 8435 18244
spec 18239 17786 18245
refl 18232
law 18247
subst 18235 18231 18166 18246 18248
+ 17801 17819
+ 17800 18237
= 18250 18251
spec 18243 17784 18244
spec 18252 18216 18253
subst 18230 18232 18167 18249 18254
refl 18226
law 18256
subst 18229 18225 18167 18255 18257
+ 17801 8
+ 5 18237
= 18259 18260
spec 18243 1 18244
spec 18261 18217 18262
subst 18224 18226 18168 18258 18263
+ 17786 17912
+ 17785 18265
+ 18161 17915
+ 17801 18267
= 18268 18237
= 18267 1
+ 8435 127
+ 17784 18271
+ 1 18272
+ 283 18273
+ 937 142
+ 17800 18275
+ 5 18276
+ 9032 18277
= 18278 1
+ 283 18272
+ 1 18280
+ 9032 18276
+ 5 18282
= 18283 8
= 18282 1
+ 283 18271
+ 17784 18286
+ 9032 18275
+ 17800 18288
= 18289 17819
+ 9032 17826
+ 937 17835
= 18291 18292
+ 9100 8
+ 9100 1
+ 5 18295
= 18294 18296
all 18297
spec 34 283 2494
spec 18298 8435 18299
spec 18293 127 18300
refl 18287
law 18302
subst 18290 18286 18216 18301 18303
+ 9032 17819
+ 17800 17835
= 18305 18306
spec 18298 17784 18299
spec 18307 18271 18308
subst 18285 18287 18217 18304 18309
refl 18281
law 18311
subst 18284 18280 18217 18310 18312
+ 9032 8
+ 5 17835
= 18314 18315
spec 18298 1 18299
spec 18316 18272 18317
subst 18279 18281 18218 18313 18318
+ 127 17912
+ 283 18320
+ 142 17915
+ 9032 18322
= 18323 17835
= 18322 1
+ 127 17911
+ 1 18326
+ 142 17914
+ 5 18328
= 18329 8
= 18328 1
+ 127 8435
+ 17784 18332
+ 142 937
+ 17800 18334
= 18335 17819
spec 9040 8435 9041
refl 18333
law 18338
subst 18336 18332 18271 18337 18339
+ 142 17819
+ 17800 143
= 18341 18342
+ 282 8
+ 5 1344
= 18344 18345
all 18346
spec 34 127 2494
spec 18347 17784 18348
spec 18343 8435 18349
subst 18331 18333 18272 18340 18350
refl 18327
law 18352
subst 18330 18326 18272 18351 18353
spec 18347 1 18348
spec 13007 17911 18355
subst 18325 18327 18273 18354 18356
refl 18321
law 18358
subst 18324 18320 18273 18357 18359
+ 18161 1
+ 9032 143
= 18361 18362
+ 9100 5
+ 18364 1
= 18365 18294
all 18366
spec 23 283 2494
spec 18367 127 18368
spec 18363 17912 18369
subst 18270 18321 18274 18360 18370
subst 18270 18274 18218 18319 18371
refl 18266
law 18373
subst 18269 18265 18218 18372 18374
+ 18162 1
+ 17801 18361
= 18376 18377
spec 17844 17786 17845
spec 18378 17912 18379
subst 18215 18266 18219 18375 18380
subst 18215 18219 18168 18264 18381
refl 18211
law 18383
subst 18214 18210 18168 18382 18384
+ 18163 1
+ 17 18376
= 18386 18387
spec 17856 17787 17857
spec 18388 17912 18389
subst 18165 18211 18169 18385 18390
subst 18165 18169 17791 18209 18391
+ 17788 16604
+ 18163 17776
= 18394 18386
= 17776 1
* 17905 1
* 17908 5
= 18398 1
* 17904 1
+ 55 18400
* 17907 5
+ 248 18402
= 18403 1
+ 1 18400
+ 5 18402
= 18406 8
= 18402 1
+ 12163 1283
* 6979 5
+ 18410 6993
= 18411 1
+ 17784 1283
+ 17800 6993
= 18414 17819
= 1554 9058
spec 66 282 2494
spec 18416 1 18417
refl 18413
law 18419
subst 18415 1283 8435 18418 18420
= 18411 10180
= 18410 1
* 142 8435
* 282 937
= 18425 1
* 3745 282
* 283 1
* 5 1283
= 18428 18429
spec 85 142 6127
spec 18430 282 18431
* 1428 282
* 1744 599
= 18434 9058
spec 12133 1 12134
refl 18433
law 18437
subst 18435 1428 3745 18436 18438
= 1 18434
spec 14219 1 14220
spec 6185 282 18441
subst 18440 18433 18424 18442 18438
subst 18426 18433 18427 18439 18443
subst 18426 18427 17784 18432 18444
* 282 6993
= 18446 1283
refl 12164
law 18448
subst 18447 1283 8435 18418 18449
* 6979 1
* 282 1554
= 18451 18452
spec 14219 282 14220
spec 18453 1 18454
subst 18423 12164 18424 18450 18455
subst 18423 18424 17784 18445 18456
refl 18409
law 18458
subst 18422 12163 17784 18457 18459
subst 18412 18413 17911 18421 18460
* 17907 1
+ 18451 1554
= 18462 18463
* 18062 1
* 17838 1
+ 18466 59
= 18465 18467
all 18468
spec 80 6917 2494
spec 18469 282 18470
spec 18464 1 18471
subst 18408 18409 17911 18461 18472
refl 18405
law 18474
subst 18407 18400 17911 18473 18475
+ 1 18402
= 18403 18477
spec 56 1 2494
refl 18401
law 18480
subst 18478 55 1 18479 18481
subst 18404 18405 17912 18476 18482
* 17908 1
+ 55 18462
= 18484 18485
spec 18112 17904 18113
spec 18486 1 18487
subst 18399 18401 17912 18483 18488
= 17776 64
subst 18490 16030 17905 18145 17779
subst 18396 18397 17912 18489 18491
refl 18393
law 18493
subst 18395 16604 17912 18492 18494
+ 1 17776
= 17782 18496
= 17773 1
= 17773 8366
= 17772 1
= 17772 70
refl 17767
law 18502
subst 18501 16030 17905 18145 18503
subst 18500 17938 17795 17982 18504
refl 17768
law 18506
subst 18499 17767 17795 18505 18507
subst 18498 17822 17788 17860 18508
+ 17768 16604
refl 18510
law 18511
subst 18497 17768 17788 18509 18512
subst 17783 18393 18160 18495 18513
subst 17783 18160 17791 18392 18514
subst 17783 17791 17761 18159 18515
subst 17775 16604 17 17781 18516
subst 17766 17768 599 17771 18517
mp 17762 17763 18518
intro 18519
mp 17759 2494 18520
intro 18521
gen 18522
mp 17753 2494 18523
intro 18524
dne 18525
mp 17750 2494 18526
intro 18527
gen 18528
mp 552 17746 18529
intro 18530
dne 18531
mp 566 17740 18532
intro 18533
intro 18534
intro 18535
gen 18536
gen 18537
gen 18538
gen 18539
gen 18540
mp 576 17733 18541
intro 18542
* 753 1871
+ 127 18544
= 18545 1
* 127 127
* 17 18547
* 1 18548
+ 17 1998
+ 5 18550
+ 18549 18551
+ 6116 18552
+ 6107 18553
+ 64 18554
* 5 1871
+ 18556 127
* 18557 648
+ 18558 17
= 1 18559
= 18559 1
+ 18549 18550
+ 6116 18562
+ 6107 18563
+ 64 18564
+ 18565 5
* 5 1993
* 142 142
* 127 18568
* 5 18569
+ 127 6118
+ 18570 18571
+ 6119 18572
+ 18567 18573
+ 6123 18574
+ 18575 17
= 18576 1
+ 18564 5
+ 64 18578
+ 18574 17
+ 6123 18580
+ 6123 1
= 18581 18582
= 18580 1
+ 18563 5
+ 6107 18585
+ 18573 17
+ 18567 18587
+ 18567 1
= 18588 18589
= 18587 1
+ 18562 5
+ 6116 18592
+ 18572 17
+ 6119 18594
+ 6119 1
= 18595 18596
= 18594 1
+ 18550 5
+ 18549 18599
+ 18571 17
+ 18570 18601
+ 18570 1
= 18602 18603
= 18601 1
+ 5 1998
+ 17 18606
+ 127 25
+ 17 128
= 18608 18609
spec 13008 5 13009
spec 18610 1998 18611
+ 1998 5
+ 17 18613
+ 6118 17
+ 127 18615
= 18616 128
+ 6118 1
+ 1 6118
= 18618 18619
spec 15 1998 2494
spec 18620 5 18621
refl 18614
law 18623
subst 18617 18613 18606 18622 18624
+ 18571 1
+ 127 18618
= 18626 18627
spec 13025 1998 13026
spec 18628 5 18629
subst 18605 18614 18607 18625 18630
subst 18605 18607 18551 18612 18631
refl 18600
law 18633
subst 18604 18599 18551 18632 18634
+ 18572 1
+ 18570 18626
= 18636 18637
* 282 282
* 142 18639
* 17 18640
+ 18641 5
+ 18642 1
+ 18641 8
= 18643 18644
all 18645
spec 23 18549 2494
spec 18646 18550 18647
spec 18638 5 18648
subst 18598 18600 18552 18635 18649
refl 18593
law 18651
subst 18597 18592 18552 18650 18652
+ 18573 1
+ 6119 18636
= 18654 18655
* 17 6917
+ 18657 5
+ 18658 1
+ 18657 8
= 18659 18660
all 18661
spec 23 6116 2494
spec 18662 18562 18663
spec 18656 5 18664
subst 18591 18593 18553 18653 18665
refl 18586
law 18667
subst 18590 18585 18553 18666 18668
+ 18574 1
+ 18567 18654
= 18670 18671
* 17 884
+ 18673 5
+ 18674 1
+ 18673 8
= 18675 18676
all 18677
spec 23 6107 2494
spec 18678 18563 18679
spec 18672 5 18680
subst 18584 18586 18554 18669 18681
refl 18579
law 18683
subst 18583 18578 18554 18682 18684
+ 18575 1
+ 6123 18670
= 18686 18687
+ 18613 1
+ 1998 8
= 18689 18690
all 18691
spec 23 64 2494
spec 18692 18564 18693
spec 18688 5 18694
subst 18577 18579 18555 18685 18695
= 18559 42
= 18558 1
+ 6116 17
+ 64 18699
* 18700 12955
+ 6119 127
+ 6123 18702
* 18703 13000
= 18704 1
+ 64 6107
+ 18706 18563
+ 6123 18567
+ 18708 1
+ 6123 18589
= 18709 18710
spec 18692 6107 18693
spec 18711 18563 18712
* 64 12955
* 18699 12955
+ 18714 18715
* 6123 13000
* 18702 13000
+ 18717 18718
= 18719 1
+ 18706 18715
+ 18708 18718
= 18722 18709
= 18718 1
+ 6116 18549
+ 18725 18550
+ 6119 18570
+ 18727 1
+ 6119 18603
= 18728 18729
spec 18662 18549 18663
spec 18730 18550 18731
* 6116 12955
* 17 12955
+ 18733 18734
* 6119 13000
* 127 13000
+ 18736 18737
= 18738 1
+ 18725 18734
+ 18727 18737
= 18741 18728
= 18737 1
+ 6686 1998
* 127 51
+ 18745 6118
= 18746 18619
refl 18744
law 18748
subst 18747 6686 17 6687 18749
* 127 319
+ 18745 341
= 18751 18752
* 142 8
+ 1776 1428
= 18754 18755
all 18756
spec 74 17 2494
spec 18757 51 18758
spec 18753 127 18759
subst 18743 18744 18550 18750 18760
refl 18740
law 18762
subst 18742 18734 18550 18761 18763
+ 1 18737
= 18738 18765
= 18736 1
* 6116 51
* 6116 127
+ 18768 18769
* 6119 51
* 6119 142
+ 18771 18772
= 18773 1
+ 6116 18769
+ 6119 18772
= 18776 18596
= 18772 1
* 1998 127
* 1 18779
* 6118 142
* 5 18781
= 18782 59
spec 7167 127 7168
refl 18780
law 18785
subst 18783 18779 18548 18784 18786
* 6119 1
* 5 7165
= 18788 18789
spec 85 1998 6127
spec 18790 127 18791
subst 18778 18780 18549 18787 18792
refl 18775
law 18794
subst 18777 18769 18549 18793 18795
+ 1 18772
= 18773 18797
spec 53 6116 2494
refl 18770
law 18800
subst 18798 18768 6116 18799 18801
subst 18774 18775 18725 18796 18802
* 6119 319
+ 18771 18788
= 18804 18805
* 18657 8
* 18657 5
* 18657 1
+ 18808 18809
= 18807 18810
all 18811
spec 74 6116 2494
spec 18812 51 18813
spec 18806 127 18814
subst 18767 18770 18725 18803 18815
refl 18735
law 18817
subst 18766 18733 18725 18816 18818
subst 18739 18740 18726 18764 18819
* 18702 1
+ 18788 341
= 18821 18822
* 18658 1
+ 18809 59
= 18824 18825
all 18826
spec 80 6116 2494
spec 18827 17 18828
spec 18823 12955 18829
subst 18724 18735 18726 18820 18830
subst 18724 18726 18563 18732 18831
refl 18721
law 18833
subst 18723 18715 18563 18832 18834
+ 1 18718
= 18719 18836
= 18717 1
* 64 51
* 64 127
+ 18839 18840
* 6123 51
* 6123 142
+ 18842 18843
= 18844 1
+ 64 18840
+ 6123 18843
= 18847 18582
spec 6126 127 6128
refl 18846
law 18850
subst 18848 18840 6107 18849 18851
+ 1 18843
= 18844 18853
spec 53 64 2494
refl 18841
law 18856
subst 18854 18839 64 18855 18857
subst 18845 18846 18706 18852 18858
* 6123 319
+ 18842 6124
= 18860 18861
* 1998 8
* 1998 5
+ 18864 7133
= 18863 18865
all 18866
spec 74 64 2494
spec 18867 51 18868
spec 18862 127 18869
subst 18838 18841 18706 18859 18870
refl 18716
law 18872
subst 18837 18714 18706 18871 18873
subst 18720 18721 18707 18835 18874
* 18703 1
+ 6124 18821
= 18876 18877
* 18613 1
+ 7133 59
= 18879 18880
all 18881
spec 80 64 2494
spec 18882 18699 18883
spec 18878 12955 18884
subst 18705 18716 18707 18875 18885
subst 18705 18707 18565 18713 18886
* 18700 386
* 18703 648
= 18889 18876
= 648 1
spec 9040 51 9041
= 1 13012
= 13012 1
= 18123 208
refl 12979
law 18896
subst 18895 7724 127 7726 18897
addS 127 0
law 18899
subst 18894 12979 386 18898 18900
refl 12975
law 18902
subst 18893 12975 386 18901 18903
subst 18891 12975 12955 18892 18904
refl 18888
law 18906
subst 18890 386 12955 18905 18907
* 1 648
= 18558 18909
= 18557 1
+ 64 6116
+ 18912 17
+ 6123 6119
+ 18914 1
+ 6123 18596
= 18915 18916
spec 18692 6116 18693
spec 18917 17 18918
= 18557 9451
= 18556 1
* 1 18606
* 5 25
+ 6123 59
= 18923 18924
spec 73 5 18000
spec 18925 1998 18926
= 18556 59
= 1871 1
= 1871 42
refl 532
law 18931
subst 18930 436 1998 6161 18932
subst 18929 18613 18606 18622 18933
refl 535
law 18935
subst 18928 532 18606 18934 18936
subst 18921 18922 18912 18927 18937
refl 536
law 18939
subst 18920 535 18912 18938 18940
subst 18911 18913 18700 18919 18941
refl 537
law 18943
subst 18910 536 18700 18942 18944
subst 18698 18888 18701 18908 18945
subst 18698 18701 18565 18887 18946
refl 538
law 18948
subst 18697 537 18565 18947 18949
subst 18561 18566 18555 18696 18950
subst 18560 538 18555 18951 18949
+ 18549 18606
+ 6116 18953
+ 6107 18954
+ 64 18955
+ 17 18956
+ 17 6118
+ 18570 18958
+ 6119 18959
+ 18567 18960
+ 6123 18961
+ 127 18962
= 18963 1
+ 17 18955
+ 64 18965
+ 127 18961
+ 6123 18967
= 18968 18582
= 18967 1
+ 17 18954
+ 6107 18971
+ 127 18960
+ 18567 18973
= 18974 18589
= 18973 1
+ 17 18953
+ 6116 18977
+ 127 18959
+ 6119 18979
= 18980 18596
= 18979 1
+ 18549 18607
+ 127 18958
+ 18570 18984
= 18985 18603
refl 18983
law 18987
subst 18986 18607 18551 18612 18988
+ 127 18603
+ 18570 128
= 18990 18991
spec 13008 18549 13009
spec 18992 18606 18993
subst 18982 18983 18552 18989 18994
refl 18978
law 18996
subst 18981 18977 18552 18995 18997
+ 127 18596
+ 6119 128
= 18999 19000
spec 13008 6116 13009
spec 19001 18953 19002
subst 18976 18978 18553 18998 19003
refl 18972
law 19005
subst 18975 18971 18553 19004 19006
+ 127 18589
+ 18567 128
= 19008 19009
spec 13008 6107 13009
spec 19010 18954 19011
subst 18970 18972 18554 19007 19012
refl 18966
law 19014
subst 18969 18965 18554 19013 19015
+ 127 18582
+ 6123 128
= 19017 19018
spec 13008 64 13009
spec 19019 18955 19020
subst 18964 18966 18555 19016 19021
= 18545 128
= 18544 1
+ 1 1058
+ 51 19025
* 19026 18606
+ 5 6166
+ 51 19028
* 19029 18958
= 19030 1
+ 6107 18725
+ 64 19032
+ 18606 19033
+ 18567 18727
+ 6123 19035
+ 18958 19036
= 19037 1
+ 18549 1998
+ 6116 19039
+ 6107 19040
+ 64 19041
+ 5 19042
+ 18570 6118
+ 6119 19044
+ 18567 19045
+ 6123 19046
+ 17 19047
= 19048 1
+ 5 19041
+ 64 19050
+ 17 19046
+ 6123 19052
= 19053 18582
= 19052 1
+ 5 19040
+ 6107 19056
+ 17 19045
+ 18567 19058
= 19059 18589
= 19058 1
+ 5 19039
+ 6116 19062
+ 17 19044
+ 6119 19064
= 19065 18596
+ 17 18603
+ 18570 25
= 19067 19068
spec 18191 18549 18192
spec 19069 1998 19070
refl 19063
law 19072
subst 19066 19062 18953 19071 19073
+ 17 18596
+ 6119 25
= 19075 19076
spec 18191 6116 18192
spec 19077 19039 19078
subst 19061 19063 18954 19074 19079
refl 19057
law 19081
subst 19060 19056 18954 19080 19082
+ 17 18589
+ 18567 25
= 19084 19085
spec 18191 6107 18192
spec 19086 19040 19087
subst 19055 19057 18955 19083 19088
refl 19051
law 19090
subst 19054 19050 18955 19089 19091
+ 17 18582
+ 6123 25
= 19093 19094
spec 18191 64 18192
spec 19095 19041 19096
subst 19049 19051 18956 19092 19097
+ 1998 19033
+ 5 19099
+ 6118 19036
+ 17 19101
= 19102 25
= 19101 1
+ 1998 19032
+ 64 19105
+ 6118 19035
+ 6123 19107
= 19108 18582
= 19107 1
+ 1998 18725
+ 6107 19111
+ 6118 18727
+ 18567 19113
= 19114 18589
= 19113 1
+ 1998 18549
+ 6116 19117
+ 6118 18570
+ 6119 19119
= 19120 18596
spec 18620 18549 18621
refl 19118
law 19123
subst 19121 19117 19039 19122 19124
+ 6118 18596
+ 6119 18618
= 19126 19127
+ 6917 8
+ 6917 1
+ 5 19130
= 19129 19131
all 19132
spec 34 1998 2494
spec 19133 6116 19134
spec 19128 18549 19135
subst 19116 19118 19040 19125 19136
refl 19112
law 19138
subst 19115 19111 19040 19137 19139
+ 6118 18589
+ 18567 18618
= 19141 19142
spec 19133 6107 19134
spec 19143 18725 19144
subst 19110 19112 19041 19140 19145
refl 19106
law 19147
subst 19109 19105 19041 19146 19148
+ 6118 18582
+ 6123 18618
= 19150 19151
spec 19133 64 19134
spec 19152 19032 19153
subst 19104 19106 19042 19149 19154
refl 19100
law 19156
subst 19103 19099 19042 19155 19157
+ 18958 1
+ 17 18618
= 19159 19160
spec 17856 1998 17857
spec 19161 19033 19162
subst 19038 19100 19043 19158 19163
subst 19038 19043 18956 19098 19164
* 51 18606
* 19025 18606
+ 19166 19167
* 51 18958
* 19028 18958
+ 19169 19170
= 19171 1
+ 18606 19167
+ 18958 19170
= 19174 19159
= 19170 1
+ 6107 18549
+ 18912 19177
+ 18567 18570
+ 18914 19179
= 19180 1
+ 6116 19177
+ 64 19182
+ 6119 19179
+ 6123 19184
= 19185 18582
+ 6119 18589
+ 18567 18596
= 19187 19188
+ 18657 1
+ 5 19190
= 18660 19191
all 19192
spec 34 6116 2494
spec 19193 6107 19194
spec 19189 18549 19195
refl 19183
law 19197
subst 19186 19182 19032 19196 19198
spec 18917 19177 18918
subst 19181 19183 19033 19199 19200
* 1058 18606
+ 18922 19202
* 5 18958
* 6166 18958
+ 19204 19205
= 19206 1
+ 18912 19202
+ 18914 19205
= 19209 18915
= 19205 1
* 1058 5
* 1058 1998
+ 19212 19213
* 6166 17
* 6166 6118
+ 19215 19216
= 19217 1
+ 6107 19213
+ 18567 19216
= 19220 18589
= 19216 1
* 127 1998
* 1 19223
* 142 6118
* 5 19225
= 19226 59
= 19225 1
* 436 127
* 1870 142
= 19230 3745
refl 19229
law 19232
subst 19231 436 1998 6161 19233
= 1 19230
* 142 341
= 7114 19236
spec 6186 17 6187
spec 19237 127 19238
subst 19235 19229 19223 19239 19233
subst 19228 19229 18779 19234 19240
subst 19228 18779 18548 18784 19241
refl 19224
law 19243
subst 19227 19223 18548 19242 19244
spec 6169 1998 6170
subst 19222 19224 18549 19245 19246
refl 19219
law 19248
subst 19221 19213 18549 19247 19249
+ 1 19216
= 19217 19251
= 19215 1
* 5 161
= 19254 59
refl 4923
law 19256
subst 19255 163 6097 12145 19257
spec 6169 5 6170
subst 19253 4923 6107 19258 19259
refl 19214
law 19261
subst 19252 19212 6107 19260 19262
subst 19218 19219 19177 19250 19263
* 6166 25
+ 19215 6167
= 19265 19266
* 1988 8
* 1988 5
* 1988 1
+ 19269 19270
= 19268 19271
all 19272
spec 74 1058 2494
spec 19273 5 19274
spec 19267 1998 19275
subst 19211 19214 19177 19264 19276
refl 19208
law 19278
subst 19210 19202 19177 19277 19279
+ 1 19205
= 19206 19281
refl 19203
law 19283
subst 19282 18922 18912 18927 19284
subst 19207 19208 19178 19280 19285
* 19028 1
+ 59 6167
= 19287 19288
spec 79 1058 18026
spec 19289 18606 19290
subst 19176 19203 19178 19286 19291
subst 19176 19178 19033 19201 19292
refl 19173
law 19294
subst 19175 19167 19033 19293 19295
+ 1 19170
= 19171 19297
= 19169 1
* 51 1998
+ 248 19300
* 51 6118
+ 4321 19302
= 19303 1
+ 5 19300
+ 17 19302
= 19306 25
spec 56 1998 2494
refl 19305
law 19309
subst 19307 19300 1998 19308 19310
+ 1 19302
= 19303 19312
spec 56 5 2494
refl 19301
law 19315
subst 19313 248 5 19314 19316
subst 19304 19305 18606 19311 19317
* 51 25
+ 4321 55
= 19319 19320
* 51 8
+ 248 55
= 19322 19323
all 19324
spec 74 51 2494
spec 19325 5 19326
spec 19321 1998 19327
subst 19299 19301 18606 19318 19328
refl 19168
law 19330
subst 19298 19166 18606 19329 19331
subst 19172 19173 19034 19296 19332
* 19029 1
+ 55 19287
= 19334 19335
spec 18112 19025 18113
spec 19336 18606 19337
subst 19031 19168 19034 19333 19338
subst 19031 19034 18956 19165 19339
* 19026 532
* 19029 1871
= 19342 19334
refl 19341
law 19344
subst 19343 532 18606 18934 19345
* 1 1871
= 18544 19347
= 753 1
+ 19025 51
+ 19028 51
= 19351 1
+ 51 1058
+ 1 19353
+ 5 319
+ 51 8
= 19355 19356
spec 34 1 2494
spec 33 51 19358
spec 19357 1058 19359
+ 1058 51
+ 1 19361
+ 6166 51
+ 5 19363
= 19364 8
+ 6166 1
+ 1 6166
= 19366 19367
spec 15 1058 2494
spec 19368 51 19369
refl 19362
law 19371
subst 19365 19361 19353 19370 19372
+ 19028 1
+ 5 19366
= 19374 19375
spec 22 1058 17898
spec 19376 51 19377
subst 19352 19362 19354 19373 19378
subst 19352 19354 19026 19360 19379
s 19025
= 1 19351
+ 19025 0
s 19383
+ 19028 0
s 19385
= 19386 208
add0 19025
law 19388
refl 19384
law 19390
subst 19387 19383 19025 19389 19391
addS 19025 0
law 19393
subst 19352 19384 19381 19392 19394
refl 19350
law 19396
subst 19382 19350 19381 19395 19397
= 753 208
= 655 1
* 12955 1
* 13000 5
= 19402 1
+ 55 341
+ 248 1776
= 19405 1
+ 1 341
+ 5 1776
= 19408 8
refl 19407
law 19410
subst 19409 341 1058 6175 19411
+ 1 1776
= 19405 19413
refl 19404
law 19415
subst 19414 55 1 18479 19416
subst 19406 19407 19025 19412 19417
* 13000 1
+ 55 1428
= 19419 19420
spec 18112 127 18113
spec 19421 1 19422
subst 19403 19404 19025 19418 19423
= 655 64
refl 391
law 19426
subst 19425 386 12955 18905 19427
subst 19400 19401 19025 19424 19428
refl 531
law 19430
subst 19399 391 19025 19429 19431
subst 19349 19381 19350 19398 19432
subst 19349 19350 19026 19380 19433
refl 533
law 19435
subst 19348 531 19026 19434 19436
subst 19024 19341 19027 19346 19437
subst 19024 19027 18956 19340 19438
refl 534
law 19440
subst 19023 533 18956 19439 19441
subst 18546 18957 18555 19022 19442
subst 18546 18555 538 18952 19443
gen 19444
gen 19445
gen 19446
gen 19447
mp 543 18543 19448
intro 19449
imp 510 17336
all 19451
imp 19452 89
all 19453
imp 19454 89
imp 219 19455
all 19456
spec 19456 1 2494
spec 107 1 2494
mp 107 19458 19459
intro 19460
imp 390 17336
all 19462
imp 19463 89
all 19464
imp 19465 89
imp 466 19466
imp 19456 19467
all 19468
= 7 0
imp 19470 89
all 19471
imp 19472 89
imp 19473 521
all 19474
imp 19475 89
all 19476
imp 19477 89
imp 112 19478
ind 19456
s 8256
* 19481 1
* 268 0
s 19483
= 19482 19484
imp 19485 89
all 19486
imp 19487 89
imp 19473 19488
all 19489
spec 19476 0 2494
spec 196 1 2494
imp 112 201
imp 266 19493
spec 7334 0 7335
spec 19494 1 19495
mp 19473 19496 2494
mp 112 19497 4032
mp 195 19492 19498
intro 19499
dne 19500
intro 19501
gen 19502
mp 19490 19491 19503
intro 19504
intro 19505
mp 19479 19480 19506
spec 16563 5 16564
mp 117 19508 16566
mp 466 19509 2494
mp 219 2494 19510
* 16057 17
s 19512
= 17346 19513
imp 19514 89
all 19515
imp 19516 89
imp 7315 19517
all 19518
imp 19519 89
all 19520
imp 19521 89
* 471 5
= 19523 17532
imp 19524 89
all 19525
imp 19526 89
imp 19527 89
all 19528
* 601 5
= 19530 17543
imp 19531 89
all 19532
imp 19533 89
imp 19534 89
all 19535
imp 19536 89
imp 1838 19537
imp 17479 19538
imp 16055 19539
imp 7385 19540
imp 8246 2369
imp 332 19542
all 19543
* 772 5
s 17568
= 19545 19546
imp 19547 89
all 19548
imp 19549 89
imp 19550 89
all 19551
imp 19552 89
imp 466 19553
imp 7302 19554
imp 19544 19555
imp 7414 19556
all 19557
imp 451 2087
imp 332 19559
all 19560
* 805 5
* 15344 1
s 19563
= 19562 19564
imp 19565 89
all 19566
imp 19567 89
imp 19568 89
all 19569
imp 19570 89
imp 466 19571
imp 462 19572
imp 19561 19573
imp 5804 19574
all 19575
all 19576
spec 487 127 2494
spec 19577 17 19578
spec 19558 17 19579
spec 19541 5 19580
mp 447 19581 2494
mp 458 19582 2494
spec 107 17 2494
mp 7200 19583 19584
mp 827 19585 2494
* 17673 17
s 19587
= 17701 19588
imp 19589 89
all 19590
imp 19591 89
imp 10435 19592
all 19593
imp 19594 89
all 19595
imp 19596 89
= 7 876
imp 19598 89
all 19599
imp 19600 89
* 16314 1
* 16345 17
s 19603
= 19602 19604
imp 19605 89
all 19606
imp 19607 89
imp 19601 19608
all 19609
imp 19610 89
all 19611
imp 19612 89
* 142 19588
+ 19614 17
* 17673 19615
s 19616
= 17701 19617
imp 19618 89
all 19619
imp 19620 89
imp 10435 19621
all 19622
* 17 17532
+ 19624 1
spec 19611 19625 2494
* 805 1
= 19627 5
imp 19628 89
all 19629
imp 19630 89
s 17776
* 17395 19632
* 127 19632
+ 19634 5
* 16057 19635
s 19636
= 1 19617
* 17673 1
s 19639
* 142 19640
+ 19641 1
* 17673 19642
s 19643
* 17675 19640
= 19644 19645
* 16345 1
s 19647
* 5 19648
+ 19649 1
* 16345 19650
s 19651
* 16345 5
s 19653
* 19654 19648
= 19652 19655
all 19656
spec 498 16057 2494
spec 19657 127 19658
spec 19646 5 19659
refl 19637
law 19661
subst 19638 19637 19633 19660 19662
imp 3512 89
* 17675 19588
= 17701 19665
imp 19666 89
all 19667
imp 19668 89
* 16345 282
s 19670
= 19627 19671
imp 19672 89
all 19673
imp 19674 89
* 19671 5
= 19627 19676
imp 19677 89
all 19678
imp 19679 89
imp 19675 19680
= 17625 17
imp 19682 89
all 19683
imp 19684 89
= 17625 69
imp 19686 89
all 19687
imp 19688 89
imp 19685 19689
all 19690
* 208 599
s 19692
spec 352 19693 2494
spec 19691 17395 19694
spec 19681 19632 19695
= 19602 19671
imp 19697 89
all 19698
imp 19699 89
imp 7777 19700
spec 19701 1 2494
spec 224 142 17290
spec 354 142 7316
mp 10435 19704 2494
mp 10661 19703 19705
mp 19664 19706 2494
mp 1879 19702 19707
mp 17705 19696 19708
mp 19669 2494 19709
intro 19710
* 16345 127
s 19712
* 19671 19713
= 19602 19714
imp 19715 89
all 19716
imp 19717 89
subst 3525 1 142 2494 3613
* 876 777
s 19720
* 19721 1
= 19722 5
imp 19723 89
all 19724
imp 19725 89
* 19632 17395
= 1 19665
* 17675 1
* 1 17675
= 19729 19730
spec 66 17395 2494
spec 19731 19632 19732
refl 19633
law 19734
subst 19728 19633 19727 19733 19735
* 15314 1
= 19737 19588
imp 19738 89
all 19739
imp 19740 89
= 19722 19713
imp 19742 89
all 19743
imp 19744 89
* 19713 5
= 19722 19746
imp 19747 89
all 19748
imp 19749 89
imp 19745 19750
* 1296 810
s 19752
* 19753 1
= 19754 17
imp 19755 89
all 19756
imp 19757 89
= 19754 69
imp 19759 89
all 19760
imp 19761 89
imp 19758 19762
all 19763
spec 352 15285 2494
spec 19764 19632 19765
spec 19751 17395 19766
* 15285 17
= 19768 19632
spec 19739 17 2494
mp 19769 19770 2494
intro 19771
mp 19741 19767 19772
subst 19726 19727 19633 19736 19773
subst 19718 142 1 19719 19774
mp 19669 2494 19775
intro 19776
mp 19664 19711 19777
intro 19778
dne 19779
subst 19631 19633 19637 19663 19780
intro 19781
gen 19782
mp 19623 19626 19783
intro 19784
mp 19613 2494 19785
intro 19786
gen 19787
mp 19526 2494 19788
intro 19789
dne 19790
mp 19597 2494 19791
intro 19792
gen 19793
mp 19529 19586 19794
intro 19795
dne 19796
mp 19522 2494 19797
intro 19798
gen 19799
mp 19454 19511 19800
intro 19801
dne 19802
intro 19803
intro 19804
gen 19805
mp 19469 19507 19806
mp 19457 19461 19807
intro 19808
intro 19809
gen 19810
gen 19811
mp 530 19450 19812
intro 19813
s 163
* 17 19815
+ 19816 5
* 127 19817
s 19818
= 19819 1
* 17 17
* 5 19821
* 1 19822
+ 1379 6123
+ 19823 19824
+ 51 19825
s 436
* 19827 19815
= 1 19828
= 19828 1
+ 51 6123
+ 51 1379
* 19831 19832
+ 51 1998
+ 51 6097
* 19834 19835
= 19836 1
+ 19823 6123
+ 19832 19838
* 5 18548
+ 19840 1998
+ 19835 19841
= 19842 1
+ 1379 19838
+ 51 19844
+ 6097 19841
+ 51 19846
= 19847 319
+ 19840 1
+ 6097 19849
+ 6097 1
+ 19840 19851
= 19850 19852
+ 1993 8
+ 1993 1
+ 5 19855
= 19854 19856
all 19857
spec 34 1379 2494
spec 19858 19823 19859
spec 19853 6123 19860
refl 19845
law 19862
subst 19848 19844 19825 19861 19863
+ 19835 1
+ 51 19851
= 19865 19866
+ 18108 1
= 19868 19356
all 19869
spec 23 51 2494
spec 19870 1379 19871
spec 19867 19838 19872
subst 19843 19845 19826 19864 19873
* 51 19832
* 6123 19832
+ 19875 19876
* 51 19835
* 1998 19835
+ 19878 19879
= 19880 1
+ 19832 19876
+ 19835 19879
= 19883 19865
= 19879 1
+ 6123 19823
+ 1998 1
+ 1 1998
= 19887 19888
spec 15 6123 2494
spec 19889 19823 19890
* 6123 1379
+ 18842 19892
* 1998 51
* 1998 6097
+ 19894 19895
= 19896 1
+ 6123 19892
+ 1998 19895
= 19899 19887
= 19895 1
* 1 19821
* 5 19902
* 5 18547
* 17 19904
= 19905 1
* 64 19821
spec 6126 19821 6128
* 59 19821
* 69 18547
* 1 18547
= 19910 19911
refl 19909
law 19913
subst 19912 59 64 6136 19914
= 1 19910
spec 84 19821 6146
subst 19916 19909 19903 19917 19914
subst 19906 19909 19907 19915 19918
subst 19906 19907 19823 19908 19919
* 17 1379
* 5 19921
* 127 6097
* 17 19923
= 19924 70
= 19923 1
* 1379 17
spec 7142 17 7143
* 70 17
* 163 127
= 19930 1058
refl 19929
law 19932
subst 19931 70 1379 6772 19933
= 1 19930
spec 6143 17 7154
subst 19935 19929 19921 19936 19933
subst 19926 19929 19927 19934 19937
subst 19926 19927 19902 19928 19938
refl 19922
law 19940
subst 19925 19921 19902 19939 19941
spec 9176 1379 9177
subst 19901 19922 19903 19942 19943
subst 19901 19903 19823 19920 19944
refl 19898
law 19946
subst 19900 19892 19823 19945 19947
+ 1 19895
= 19896 19949
spec 53 6123 2494
refl 19893
law 19952
subst 19950 18842 6123 19951 19953
subst 19897 19898 19886 19948 19954
* 1998 319
+ 19894 7133
= 19956 19957
* 6118 8
+ 7134 7165
= 19959 19960
all 19961
spec 74 6123 2494
spec 19962 51 19963
spec 19958 1379 19964
subst 19885 19893 19886 19955 19965
subst 19885 19886 19838 19891 19966
refl 19882
law 19968
subst 19884 19876 19838 19967 19969
+ 1 19879
= 19880 19971
= 19878 1
* 51 51
* 51 1379
+ 19974 19975
* 51 6097
+ 19974 19977
= 19978 1
+ 51 19975
+ 51 19977
= 19981 319
spec 56 1379 2494
refl 19980
law 19984
subst 19982 19975 1379 19983 19985
+ 1 19977
= 19978 19987
spec 56 51 2494
refl 19976
law 19990
subst 19988 19974 51 19989 19991
subst 19979 19980 19832 19986 19992
* 51 319
+ 19974 55
= 19994 19995
spec 19325 51 19326
spec 19996 1379 19997
subst 19973 19976 19832 19993 19998
refl 19877
law 20000
subst 19972 19875 19832 19999 20001
subst 19881 19882 19839 19970 20002
* 19834 1
+ 55 7133
= 20004 20005
spec 18112 6123 18113
spec 20006 19832 20007
subst 19837 19877 19839 20003 20008
subst 19837 19839 19826 19874 20009
* 19831 489
* 19834 19815
= 20012 20004
= 19815 1
+ 1379 51
+ 1 6097
= 19851 20016
spec 15 1379 2494
spec 20017 51 20018
s 1379
+ 6097 51
= 1 20021
= 20021 1
+ 1379 0
s 20024
+ 6097 0
s 20026
= 20027 208
add0 1379
law 20029
refl 20025
law 20031
subst 20028 20024 1379 20030 20032
addS 1379 0
law 20034
subst 20023 20025 20020 20033 20035
refl 20015
law 20037
subst 20022 20015 20020 20036 20038
= 19815 208
refl 489
law 20041
subst 20040 70 1379 6772 20042
subst 20014 20020 20015 20039 20043
subst 20014 20015 19832 20019 20044
refl 20011
law 20046
subst 20013 489 19832 20045 20047
* 1 19815
= 19828 20049
= 19827 1
+ 6123 51
spec 19889 51 19890
s 6123
+ 1998 51
= 1 20055
= 20055 1
+ 6123 0
s 20058
+ 1998 0
s 20060
= 20061 208
add0 6123
law 20063
refl 20059
law 20065
subst 20062 20058 6123 20064 20066
addS 6123 0
law 20068
subst 20057 20059 20054 20067 20069
refl 20052
law 20071
subst 20056 20052 20054 20070 20072
= 19827 208
refl 494
law 20075
subst 20074 69 6123 6654 20076
subst 20051 20054 20052 20073 20077
subst 20051 20052 19831 20053 20078
refl 495
law 20080
subst 20050 494 19831 20079 20081
subst 19830 20011 19833 20048 20082
subst 19830 19833 19826 20010 20083
subst 19829 495 19826 20084 20081
+ 19825 51
+ 6097 1998
+ 19840 20087
+ 20088 51
= 20089 1
+ 51 19824
+ 19823 20091
+ 19840 319
+ 51 19849
= 20093 20094
* 17 18569
+ 20096 8
+ 20096 1
+ 5 20098
= 20097 20099
all 20100
spec 34 19823 2494
spec 20101 51 20102
spec 20095 19824 20103
+ 19824 51
+ 19823 20105
+ 20087 51
+ 19840 20107
= 20108 19849
= 20107 1
+ 1379 19831
+ 6097 319
= 20112 19866
spec 19858 51 19859
spec 20113 6123 20114
+ 1379 20052
+ 6097 20055
= 20117 19851
refl 20116
law 20119
subst 20118 20052 19831 20053 20120
+ 20087 1
+ 6097 19887
= 20122 20123
+ 1993 5
+ 20125 1
= 20126 19854
all 20127
spec 23 1379 2494
spec 20128 6123 20129
spec 20124 51 20130
subst 20110 20116 20111 20121 20131
subst 20110 20111 20091 20115 20132
refl 20106
law 20134
subst 20109 20105 20091 20133 20135
+ 20088 1
+ 19840 20122
= 20137 20138
+ 20096 5
+ 20140 1
= 20141 20097
all 20142
spec 23 19823 2494
spec 20143 19824 20144
spec 20139 51 20145
subst 20090 20106 20092 20136 20146
subst 20090 20092 19826 20104 20147
s 19825
= 1 20089
+ 19825 0
s 20151
+ 20088 0
s 20153
= 20154 208
add0 19825
law 20156
refl 20152
law 20158
subst 20155 20151 19825 20157 20159
addS 19825 0
law 20161
subst 20090 20152 20149 20160 20162
refl 20086
law 20164
subst 20150 20086 20149 20163 20165
= 19819 208
= 19818 1
* 1 6123
+ 20169 5
+ 1 20170
* 17 20171
+ 6113 17
+ 5 20173
* 127 20174
= 20175 1
* 17 20170
+ 70 20177
* 127 20173
+ 163 20179
= 20180 1
+ 1379 20177
+ 6097 20179
= 20183 19851
= 20179 1
* 17 20169
+ 20186 69
* 127 6113
+ 20188 436
= 20189 1
+ 19823 69
+ 19840 436
= 20192 19849
refl 20191
law 20194
subst 20193 69 6123 6654 20195
+ 1 436
= 20189 20197
= 20188 1
* 17 6123
* 1 20200
* 5 19223
= 20202 59
= 19223 1
* 6123 17
spec 9176 17 9177
* 69 17
= 19229 1058
refl 20207
law 20209
subst 20208 69 6123 6654 20210
= 1 19229
spec 9186 17 9187
subst 20212 20207 20200 20213 20210
subst 20204 20207 20205 20211 20214
subst 20204 20205 19822 20206 20215
refl 20201
law 20217
subst 20203 20200 19822 20216 20218
* 1379 6123
spec 7142 6123 7143
* 70 6123
* 163 1998
= 20223 6116
refl 20222
law 20225
subst 20224 70 1379 6772 20226
= 1 20223
spec 6143 6123 7154
subst 20228 20222 20186 20229 20226
subst 20199 20222 20220 20227 20230
subst 20199 20220 20201 20221 20231
subst 20199 20201 19823 20219 20232
refl 20187
law 20234
subst 20198 20186 19823 20233 20235
subst 20190 20191 19838 20196 20236
+ 6113 1
* 127 20238
+ 20188 341
= 20239 20240
spec 18757 20169 18758
spec 20241 5 20242
subst 20185 20187 19838 20237 20243
refl 20182
law 20245
subst 20184 20177 19838 20244 20246
+ 1 20179
= 20180 20248
refl 20178
law 20250
subst 20249 70 1379 6772 20251
subst 20181 20182 19844 20247 20252
spec 18757 1 18758
spec 17963 20170 20254
subst 20176 20178 19844 20253 20255
subst 20176 19844 19825 19861 20256
= 19818 341
= 19817 1
+ 20170 1
+ 20173 5
= 20261 1
+ 20169 13
+ 6113 8
+ 5 20238
= 20264 20265
* 17 6118
+ 20267 8
+ 20267 1
+ 5 20269
= 20268 20270
all 20271
spec 34 20169 2494
spec 20272 1 20273
spec 20266 5 20274
+ 20169 8
+ 6113 18
= 20277 20238
refl 20276
law 20279
subst 20278 8 13 9891 20280
+ 20173 1
+ 6113 25
= 20282 20283
+ 20267 5
+ 20285 1
= 20286 20268
all 20287
spec 23 20169 2494
spec 20288 5 20289
spec 20284 1 20290
subst 20262 20276 20263 20281 20291
subst 20262 20263 20171 20275 20292
= 19817 13
= 19816 1
* 5 19832
* 17 19835
= 20297 1
+ 5 20169
spec 7848 20169 7849
* 5 1379
+ 17948 20301
* 17 6097
+ 6686 20303
= 20304 1
+ 5 20301
+ 17 20303
= 20307 25
= 20303 1
* 64 17
spec 6126 17 6128
* 59 17
* 69 127
= 20313 1058
refl 20312
law 20315
subst 20314 59 64 6136 20316
= 1 20313
spec 84 17 6146
subst 20318 20312 20301 20319 20316
subst 20309 20312 20310 20317 20320
subst 20309 20310 20169 20311 20321
refl 20306
law 20323
subst 20308 20301 20169 20322 20324
+ 1 20303
= 20304 20326
refl 20302
law 20328
subst 20327 17948 5 12690 20329
subst 20305 20306 20299 20325 20330
spec 17979 1379 17980
subst 20298 20302 20299 20331 20332
subst 20298 20299 20170 20300 20333
= 19816 70
refl 490
law 20336
subst 20335 489 19832 20045 20337
subst 20295 20296 20170 20334 20338
refl 491
law 20340
subst 20294 490 20170 20339 20341
subst 20259 20260 20171 20293 20342
refl 492
law 20344
subst 20258 491 20171 20343 20345
subst 20168 20172 19825 20257 20346
refl 493
law 20348
subst 20167 492 19825 20347 20349
subst 19820 20149 20086 20166 20350
subst 19820 20086 19826 20148 20351
subst 19820 19826 495 20085 20352
gen 20353
gen 20354
gen 20355
mp 499 19814 20356
intro 20357
* 14663 5
* 15285 1
s 20360
= 20359 20361
imp 20362 89
all 20363
imp 20364 89
imp 20365 89
all 20366
imp 20367 89
= 58 282
imp 20369 89
all 20370
spec 16054 208 2494
spec 323 1 2494
mp 323 20372 20373
= 128 142
imp 20375 89
all 20376
imp 20377 89
spec 7323 127 7336
+ 208 5
= 20380 17
spec 508 5 2494
+ 6 17
= 20383 1
+ 51 13
+ 183 5
= 1 20386
= 20386 1
+ 12953 5
= 20389 1
+ 51 18
= 20391 319
refl 19356
law 20393
subst 20392 8 13 9891 20394
+ 12953 1
+ 51 25
= 20396 20397
spec 19870 5 19871
spec 20398 1 20399
subst 20390 19356 20385 20395 20400
= 20386 13
= 183 1
+ 5 51
spec 7848 51 7849
= 1 12973
= 12973 1
s 8956
= 12978 208
refl 20408
law 20410
subst 20409 8956 5 8958 20411
addS 5 0
law 20413
subst 20407 20408 6 20412 20414
refl 20404
law 20416
subst 20406 20404 6 20415 20417
subst 20403 20404 18108 20405 20418
refl 7
law 20420
subst 20402 6 18108 20419 20421
subst 20388 19868 20385 20401 20422
subst 20387 7 20385 20423 20421
+ 319 5
spec 19870 1 19871
spec 19869 5 20426
= 20383 42
= 6 1
+ 1 51
spec 15 1 2494
spec 14 51 20431
= 1 20404
= 20404 1
+ 1 0
s 20435
= 20408 208
add0 1
law 20438
refl 20436
law 20440
subst 20437 20435 1 20439 20441
addS 1 0
law 20443
subst 20434 20436 208 20442 20444
refl 20430
law 20446
subst 20433 20430 208 20445 20447
subst 20429 20430 319 20432 20448
refl 20380
law 20450
subst 20428 208 319 20449 20451
subst 20384 20425 20385 20427 20452
subst 20384 20385 7 20424 20453
subst 20384 7 17 2494 20454
mp 20381 20382 20455
intro 20456
mp 510 20379 20457
mp 20378 20458 2494
mp 1838 20374 20459
* 16196 5
s 19737
= 20461 20462
imp 20463 89
all 20464
imp 20465 89
imp 20466 89
all 20467
imp 20468 89
* 14663 1
* 14662 14662
* 14662 20471
s 20472
= 20470 20473
imp 20474 89
all 20475
= 319 14662
imp 20477 89
all 20478
imp 20479 89
spec 434 467 2494
= 319 655
imp 20482 89
all 20483
imp 20484 89
imp 332 20485
imp 8186 20486
spec 339 183 2494
spec 20487 282 20488
mp 8182 20489 17510
mp 7414 20490 2494
mp 20480 20481 20491
* 650 777
s 20493
* 20494 5
s 19722
= 20495 20496
imp 20497 89
all 20498
imp 20499 89
imp 20500 89
all 20501
imp 20502 89
* 648 17
* 648 16195
* 20504 20505
+ 20506 5
* 16196 20507
= 20508 20462
imp 20509 89
all 20510
imp 20511 89
* 386 14662
* 8283 20513
+ 20514 1
spec 20501 20515 2494
* 14663 20515
* 15285 20514
s 20518
= 20517 20519
spec 20510 20514 2494
= 20508 1
* 14663 20514
+ 20523 20470
* 16196 20506
+ 20525 20461
= 20526 1
+ 20523 20473
* 16195 16195
* 16195 20529
s 20530
+ 20525 20531
= 20532 1
* 600 20514
s 20534
+ 20523 20535
* 15223 20506
s 20537
+ 20525 20538
= 20539 1
+ 14663 600
* 20541 20514
s 20542
+ 16196 15223
* 20544 20506
s 20545
* 1 20506
s 20547
= 20546 20548
= 1 15314
= 15314 1
+ 386 183
* 20552 599
s 20553
+ 648 386
* 20555 606
s 20556
= 20557 1
+ 14662 600
s 20559
= 1 20544
+ 16196 1
+ 16195 1
s 20563
= 20562 20564
spec 11 14662 2494
spec 20565 600 20566
refl 20541
law 20568
subst 20561 20541 20560 20567 20569
= 20557 208
* 20555 1
+ 658 391
= 20572 20573
+ 650 5
* 20575 1
+ 16783 59
= 20576 20577
all 20578
spec 80 386 2494
spec 20579 183 20580
spec 20574 599 20581
refl 20554
law 20583
subst 20571 20553 20559 20582 20584
subst 20558 20560 20541 20570 20585
s 9051
= 15314 20587
+ 386 17
s 20589
= 1 20555
addS 386 17
law 20592
refl 20552
law 20594
subst 20591 20552 20590 20593 20595
= 650 208
+ 648 127
= 1 20598
refl 20589
law 20600
subst 20599 20589 142 2494 20601
refl 648
law 20603
subst 20597 142 20589 20602 20604
subst 18119 20590 20552 20596 20605
refl 15285
law 20607
subst 20588 648 20552 20606 20608
subst 20551 20554 20541 20586 20609
subst 20550 15285 20541 20610 20608
refl 20543
law 20612
subst 20549 20541 15285 20611 20613
+ 20523 20534
s 20615
+ 20525 20537
s 20617
= 20618 208
= 1 20545
* 20544 1
* 16196 1
* 15223 1
+ 20622 20623
= 20621 20624
+ 20494 5
* 20626 1
* 20494 1
+ 20628 59
= 20627 20629
all 20630
spec 80 14663 2494
spec 20631 600 20632
spec 20625 20514 20633
refl 20542
law 20635
subst 20620 20542 20615 20634 20636
refl 20616
law 20638
subst 20619 20615 20542 20637 20639
addS 20523 20534
law 20641
subst 20540 20616 20543 20640 20642
subst 20540 20543 20519 20614 20643
+ 20525 208
= 20532 20645
= 1 20537
= 20537 1
* 183 8283
* 599 20513
* 20649 20650
* 606 20505
* 1 20652
= 20653 20530
* 386 20504
= 1 20655
= 20655 1
* 386 8268
* 386 17
* 648 20659
= 20660 658
refl 20658
law 20662
subst 20661 8268 599 2494 20663
+ 6113 6097
+ 6123 20665
+ 5 20666
= 1 20660
= 20660 1
+ 5 6123
* 12955 20670
* 13000 18550
= 20672 1
+ 20670 20665
+ 18550 1
+ 17 19887
= 20675 20676
spec 17856 6123 17857
spec 20677 20665 20678
* 51 20670
* 127 20670
+ 20680 20681
* 51 18550
* 142 18550
+ 20683 20684
= 20685 1
+ 20670 20681
+ 18550 20684
= 20688 20675
= 20684 1
+ 6097 6113
+ 1 1993
= 19855 20692
spec 15 6097 2494
spec 20693 6113 20694
* 127 6123
+ 163 20696
* 142 1998
+ 161 20698
= 20699 1
+ 6097 20696
+ 1993 20698
= 20702 19855
= 20698 1
* 5 436
* 17 1870
= 20706 70
refl 20705
law 20708
subst 20707 436 1998 6161 20709
* 6097 17
spec 6199 17 6200
* 163 17
* 161 127
= 20714 1058
refl 20713
law 20716
subst 20715 163 6097 12145 20717
= 1 20714
spec 12151 17 12152
subst 20719 20713 20696 20720 20717
subst 20704 20713 20711 20718 20721
subst 20704 20711 20705 20712 20722
subst 20704 20705 6113 20710 20723
refl 20701
law 20725
subst 20703 20696 6113 20724 20726
+ 1 20698
= 20699 20728
refl 20697
law 20730
subst 20729 163 6097 12145 20731
subst 20700 20701 20691 20727 20732
* 142 25
+ 161 1428
= 20734 20735
* 282 8
+ 1744 1283
= 20737 20738
all 20739
spec 74 127 2494
spec 20740 5 20741
spec 20736 6123 20742
subst 20690 20697 20691 20733 20743
subst 20690 20691 20665 20695 20744
refl 20687
law 20746
subst 20689 20681 20665 20745 20747
+ 1 20684
= 20685 20749
= 20683 1
* 51 6123
+ 248 20752
+ 4321 19300
= 20754 1
+ 5 20752
+ 17 19300
= 20757 25
spec 56 6123 2494
refl 20756
law 20760
subst 20758 20752 6123 20759 20761
+ 1 19300
= 20754 20763
refl 20753
law 20765
subst 20764 248 5 19314 20766
subst 20755 20756 20670 20762 20767
spec 19321 6123 19327
subst 20751 20753 20670 20768 20769
refl 20682
law 20771
subst 20750 20680 20670 20770 20772
subst 20686 20687 20674 20748 20773
spec 19421 20670 19422
subst 20673 20682 20674 20774 20775
subst 20673 20674 20667 20679 20776
* 12955 8268
* 13000 20659
= 20779 19419
= 20659 1
* 12953 5
* 12955 17
= 20783 1
+ 248 69
+ 4321 436
= 20786 1
+ 5 69
+ 17 436
= 20789 25
refl 20788
law 20791
subst 20790 69 6123 6654 20792
= 20786 20197
refl 20785
law 20795
subst 20794 248 5 19314 20796
subst 20787 20788 20670 20793 20797
= 19401 19404
spec 18112 17 18113
spec 20799 5 20800
subst 20784 20785 20670 20798 20801
= 20659 1379
refl 8268
law 20804
subst 20803 183 12953 12990 20805
subst 20781 20782 20670 20802 20806
refl 20778
law 20808
subst 20780 8268 20670 20807 20809
* 1 20659
= 20660 20811
subst 20812 386 12955 18905 20663
subst 20669 20778 20671 20810 20813
subst 20669 20671 20667 20777 20814
subst 20668 20658 20667 20815 20663
+ 5 6097
* 12953 20817
+ 17 1993
* 12955 20819
= 20820 1
+ 6123 6113
+ 20817 20822
+ 1998 20267
+ 20819 20824
= 20825 1
+ 6097 20822
+ 5 20827
+ 1993 20824
+ 17 20829
= 20830 25
= 20829 1
+ 6123 20691
+ 1993 20267
+ 1998 20834
= 20835 19887
refl 20833
law 20837
subst 20836 20691 20665 20695 20838
+ 1993 19887
+ 1998 19855
= 20840 20841
+ 884 8
+ 884 1
+ 5 20844
= 20843 20845
all 20846
spec 34 6097 2494
spec 20847 6123 20848
spec 20842 6113 20849
subst 20832 20833 20666 20839 20850
refl 20828
law 20852
subst 20831 20827 20666 20851 20853
+ 20819 1
+ 17 19855
= 20855 20856
spec 17856 6097 17857
spec 20857 20822 20858
subst 20826 20828 20667 20854 20859
* 51 20817
* 17 20817
+ 20861 20862
* 51 20819
* 127 20819
+ 20864 20865
= 20866 1
+ 20817 20862
+ 20819 20865
= 20869 20855
= 20865 1
+ 69 20303
* 127 1993
+ 436 20873
= 20874 1
+ 6123 20303
+ 1998 20873
= 20877 19887
= 20873 1
* 6123 127
spec 9176 127 9177
* 436 142
= 20882 3745
refl 20313
law 20884
subst 20883 69 6123 6654 20885
= 1 20882
spec 9186 127 9187
subst 20887 20313 20303 20888 20885
subst 20879 20313 20880 20886 20889
subst 20879 20880 6113 20881 20890
refl 20876
law 20892
subst 20878 20303 6113 20891 20893
+ 1 20873
= 20874 20895
refl 20872
law 20897
subst 20896 69 6123 6654 20898
subst 20875 20876 20822 20894 20899
* 127 25
+ 436 341
= 20901 20902
spec 18757 5 18758
spec 20903 6097 20904
subst 20871 20872 20822 20900 20905
refl 20868
law 20907
subst 20870 20862 20822 20906 20908
+ 1 20865
= 20866 20910
= 20864 1
+ 248 19977
* 51 1993
+ 4321 20914
= 20915 1
+ 5 19977
+ 17 20914
= 20918 25
spec 56 6097 2494
refl 20917
law 20921
subst 20919 19977 6097 20920 20922
+ 1 20914
= 20915 20924
refl 20913
law 20926
subst 20925 248 5 19314 20927
subst 20916 20917 20817 20923 20928
spec 19321 6097 19327
subst 20912 20913 20817 20929 20930
refl 20863
law 20932
subst 20911 20861 20817 20931 20933
subst 20867 20868 20823 20909 20934
spec 20799 20817 20800
subst 20821 20863 20823 20935 20936
subst 20821 20823 20667 20860 20937
* 12953 8283
* 12955 20504
= 20940 19401
= 20504 1
* 12955 5
* 13000 17
= 20944 1
+ 248 163
+ 4321 161
= 20947 1
+ 5 163
+ 17 161
= 20950 25
refl 20949
law 20952
subst 20951 163 6097 12145 20953
+ 1 161
= 20947 20955
refl 20946
law 20957
subst 20956 248 5 19314 20958
subst 20948 20949 20817 20954 20959
spec 19421 5 19422
subst 20945 20946 20817 20960 20961
= 20504 1379
refl 8283
law 20964
subst 20963 386 12955 18905 20965
subst 20942 20943 20817 20962 20966
refl 20939
law 20968
subst 20941 8283 20817 20967 20969
* 1 20504
= 20655 20971
refl 20649
law 20973
subst 20972 183 12953 12990 20974
subst 20657 20939 20818 20970 20975
subst 20657 20818 20667 20938 20976
subst 20657 20667 20658 20816 20977
subst 20657 20658 14662 20664 20978
subst 20656 20649 14662 20979 20974
* 16195 1
= 20981 20530
= 1 20652
= 20652 1
* 599 386
* 20985 14662
* 606 648
* 20987 16195
* 1 16195
= 20988 20989
spec 9052 386 9053
refl 20986
law 20992
subst 20990 20985 14662 20991 20993
= 1 20988
* 20987 1
* 606 658
= 20996 20997
spec 9079 386 9080
spec 20998 14662 20999
subst 20995 20986 20650 21000 20993
subst 20984 20986 20471 20994 21001
refl 20650
law 21003
subst 20983 20650 20471 21002 21004
refl 20472
law 21006
subst 20982 20471 20650 21005 21007
subst 20654 14662 20649 20980 21008
* 20504 1
* 15223 21010
* 20655 2142
= 21011 21012
* 15269 59
* 655 2568
= 21014 21015
all 21016
* 13616 59
* 1031 70
= 21018 21019
all 21020
all 21021
spec 442 183 2494
spec 21022 599 21023
spec 21017 8283 21024
spec 21013 20513 21025
subst 20648 20651 20472 21009 21026
refl 20534
law 21028
subst 20647 20534 20472 21027 21029
refl 20528
law 21031
subst 20646 20472 20534 21030 21032
subst 20533 20536 20519 20644 21033
+ 20525 1
= 20526 21035
refl 20524
law 21037
subst 21036 20470 20473 2494 21038
subst 20527 20528 20519 21034 21039
+ 20506 1
* 16196 21041
+ 20525 20622
= 21042 21043
* 20494 8
+ 20495 20628
= 21045 21046
all 21047
spec 74 14663 2494
spec 21048 20514 21049
spec 21044 1 21050
subst 20522 20524 20519 21040 21051
mp 20520 20521 21052
intro 21053
mp 20512 20516 21054
intro 21055
mp 20503 2494 21056
intro 21057
gen 21058
mp 20476 20492 21059
intro 21060
dne 21061
mp 20469 2494 21062
intro 21063
gen 21064
mp 20371 20460 21065
intro 21066
dne 21067
mp 20368 2494 21068
intro 21069
gen 21070
mp 465 2494 21071
intro 21072
dne 21073
intro 21074
intro 21075
intro 21076
intro 21077
gen 21078
gen 21079
gen 21080
gen 21081
mp 488 20358 21082
intro 21083
* 1870 69
= 21085 1
* 127 83
* 127 69
* 142 21088
= 21089 1
* 127 6125
* 161 163
= 1 21092
spec 12151 70 12152
refl 438
law 21095
subst 21093 438 21091 21094 21096
= 21089 1428
= 21088 1
* 17 163
= 1 21100
= 21100 1
= 21100 70
refl 6125
law 21104
subst 21103 70 1379 6772 21105
subst 21102 20301 20169 20322 21106
subst 21101 6125 20169 21107 21105
* 17 64
= 20696 1
= 20705 59
refl 2239
law 21112
subst 21111 69 6123 6654 21113
* 1379 5
spec 7142 5 7143
* 70 5
= 20713 1379
refl 21117
law 21119
subst 21118 70 1379 6772 21120
= 1 20713
spec 6143 5 7154
subst 21122 21117 21109 21123 21120
subst 21110 21117 21115 21121 21124
subst 21110 21115 2239 21116 21125
subst 21110 2239 20169 21114 21126
= 21088 341
refl 83
law 21129
subst 21128 59 64 6136 21130
subst 21099 21109 20169 21127 21131
subst 21099 20169 6125 21108 21132
refl 21087
law 21134
subst 21098 83 6125 21133 21135
subst 21090 21091 438 21097 21136
spec 19237 59 19238
subst 21086 21087 438 21137 21138
gen 21139
gen 21140
gen 21141
gen 21142
mp 443 21084 21143
intro 21144
* 17 19821
s 21146
= 8271 21147
imp 21148 89
all 21149
imp 21150 89
s 59
* 6 21152
= 21153 429
spec 21149 21152 2494
s 64
* 208 21156
* 1 1
* 1 21158
s 21159
= 21157 21160
* 6 5
s 21162
* 14903 21163
= 21164 1
+ 21158 21159
+ 21158 21166
+ 21158 21167
+ 1 21168
+ 1 21169
+ 1 21170
+ 51 21171
+ 51 21172
* 208 208
* 208 21174
s 21175
* 6 6
* 6 21177
s 21178
= 1 21179
= 21179 1
+ 21172 51
+ 427 428
+ 427 21183
+ 427 21184
+ 5 21185
+ 5 21186
+ 5 21187
+ 51 21188
+ 21189 51
= 21190 1
+ 21171 51
+ 51 21192
+ 21188 51
+ 51 21194
= 21195 319
= 21194 1
+ 51 21170
+ 1 21198
spec 19357 21170 19359
+ 21170 51
+ 1 21201
+ 21187 51
+ 5 21203
= 21204 8
= 21203 1
+ 51 21169
+ 1 21207
spec 19357 21169 19359
+ 21169 51
+ 1 21210
+ 21186 51
+ 5 21212
= 21213 8
= 21212 1
+ 51 21168
+ 1 21216
spec 19357 21168 19359
+ 21168 51
+ 1 21219
+ 21185 51
+ 5 21221
= 21222 8
= 21221 1
+ 51 21167
+ 21158 21225
+ 427 319
+ 427 1
+ 51 21228
= 21227 21229
+ 19821 8
+ 19821 1
+ 5 21232
= 21231 21233
all 21234
spec 34 21158 2494
spec 21235 51 21236
spec 21230 21167 21237
+ 21167 51
+ 21158 21239
+ 21184 51
+ 427 21241
= 21242 21228
= 21241 1
+ 51 21166
+ 21158 21245
spec 21230 21166 21237
+ 21166 51
+ 21158 21248
+ 21183 51
+ 427 21250
= 21251 21228
= 21250 1
+ 51 21159
+ 21158 21254
spec 21230 21159 21237
+ 21159 51
+ 21158 21257
+ 428 51
+ 427 21259
= 21260 21228
+ 428 1
+ 1 428
= 21262 21263
spec 15 21159 2494
spec 21264 51 21265
refl 21258
law 21267
subst 21261 21257 21254 21266 21268
+ 21183 1
+ 427 21262
= 21270 21271
+ 19821 5
+ 21273 1
= 21274 21231
all 21275
spec 23 21158 2494
spec 21276 21159 21277
spec 21272 51 21278
subst 21253 21258 21255 21269 21279
subst 21253 21255 21245 21256 21280
refl 21249
law 21282
subst 21252 21248 21245 21281 21283
+ 21184 1
+ 427 21270
= 21285 21286
spec 21276 21166 21277
spec 21287 51 21288
subst 21244 21249 21246 21284 21289
subst 21244 21246 21225 21247 21290
refl 21240
law 21292
subst 21243 21239 21225 21291 21293
+ 21185 1
+ 427 21285
= 21295 21296
spec 21276 21167 21277
spec 21297 51 21298
subst 21224 21240 21226 21294 21299
subst 21224 21226 21216 21238 21300
refl 21220
law 21302
subst 21223 21219 21216 21301 21303
+ 21186 1
+ 5 21295
= 21305 21306
spec 22 21168 17898
spec 21307 51 21308
subst 21215 21220 21217 21304 21309
subst 21215 21217 21207 21218 21310
refl 21211
law 21312
subst 21214 21210 21207 21311 21313
+ 21187 1
+ 5 21305
= 21315 21316
spec 22 21169 17898
spec 21317 51 21318
subst 21206 21211 21208 21314 21319
subst 21206 21208 21198 21209 21320
refl 21202
law 21322
subst 21205 21201 21198 21321 21323
+ 21188 1
+ 5 21315
= 21325 21326
spec 22 21170 17898
spec 21327 51 21328
subst 21197 21202 21199 21324 21329
subst 21197 21199 21172 21200 21330
refl 21193
law 21332
subst 21196 21192 21172 21331 21333
+ 21189 1
+ 51 21325
= 21335 21336
spec 19870 21171 19871
spec 21337 51 21338
subst 21191 21193 21173 21334 21339
s 21172
= 1 21190
+ 21172 0
s 21343
+ 21189 0
s 21345
= 21346 208
add0 21172
law 21348
refl 21344
law 21350
subst 21347 21343 21172 21349 21351
addS 21172 0
law 21353
subst 21191 21344 21341 21352 21354
refl 21182
law 21356
subst 21342 21182 21341 21355 21357
= 21179 208
= 21178 1
+ 1 21158
+ 1 21361
+ 51 21362
* 319 21363
+ 5 427
+ 5 21365
+ 51 21366
* 18108 21367
= 21368 1
+ 1 21167
+ 21363 21370
+ 5 21184
+ 21367 21372
= 21373 1
+ 21362 21370
+ 51 21375
+ 21366 21372
+ 51 21377
= 21378 319
= 21377 1
+ 21361 21370
+ 1 21381
+ 21365 21372
+ 5 21383
= 21384 8
= 21383 1
+ 21158 21370
+ 1 21387
+ 427 21372
+ 5 21389
= 21390 8
+ 427 8
+ 5 21228
= 21392 21393
spec 21235 1 21236
spec 21394 21167 21395
refl 21388
law 21397
subst 21391 21387 21169 21396 21398
+ 21365 1
= 21400 21393
spec 22 21158 17898
spec 21401 21370 21402
subst 21386 21388 21170 21399 21403
refl 21382
law 21405
subst 21385 21381 21170 21404 21406
+ 21366 1
+ 5 21400
= 21408 21409
spec 22 21361 17898
spec 21410 21370 21411
subst 21380 21382 21171 21407 21412
refl 21376
law 21414
subst 21379 21375 21171 21413 21415
+ 21367 1
+ 51 21408
= 21417 21418
spec 19870 21362 19871
spec 21419 21370 21420
subst 21374 21376 21172 21416 21421
* 51 21363
* 1 21363
+ 21423 21424
* 51 21367
* 5 21367
+ 21426 21427
= 21428 1
+ 21363 21424
+ 21367 21427
= 21431 21417
= 21427 1
* 1 21362
+ 52 21434
* 5 21366
+ 17948 21436
= 21437 1
+ 1 21434
+ 5 21436
= 21440 8
= 21436 1
* 1 21361
+ 21158 21443
* 5 21365
+ 427 21445
= 21446 21228
* 5 8
+ 427 59
= 21448 21449
spec 73 1 18000
spec 21450 21158 21451
refl 21444
law 21453
subst 21447 21443 21166 21452 21454
spec 21450 21361 21451
subst 21442 21444 21167 21455 21456
refl 21439
law 21458
subst 21441 21434 21167 21457 21459
+ 1 21436
= 21437 21461
refl 21435
law 21463
subst 21462 52 1 18008 21464
subst 21438 21439 21370 21460 21465
spec 18015 21362 18016
subst 21433 21435 21370 21466 21467
refl 21430
law 21469
subst 21432 21424 21370 21468 21470
+ 1 21427
= 21428 21472
= 21426 1
* 51 21362
+ 19974 21475
* 51 21366
+ 19974 21477
= 21478 1
+ 51 21475
+ 51 21477
= 21481 319
= 21477 1
* 51 21361
+ 55 21484
* 51 21365
+ 248 21486
= 21487 1
+ 1 21484
+ 5 21486
= 21490 8
= 21486 1
* 51 21158
+ 55 21493
* 51 427
+ 248 21495
= 21496 1
+ 1 21493
+ 5 21495
= 21499 8
spec 56 21158 2494
refl 21498
law 21502
subst 21500 21493 21158 21501 21503
+ 1 21495
= 21496 21505
refl 21494
law 21507
subst 21506 55 1 18479 21508
subst 21497 21498 21361 21504 21509
spec 19325 1 19326
spec 19324 21158 21511
subst 21492 21494 21361 21510 21512
refl 21489
law 21514
subst 21491 21484 21361 21513 21515
+ 1 21486
= 21487 21517
refl 21485
law 21519
subst 21518 55 1 18479 21520
subst 21488 21489 21362 21516 21521
spec 19324 21361 21511
subst 21483 21485 21362 21522 21523
refl 21480
law 21525
subst 21482 21475 21362 21524 21526
+ 1 21477
= 21478 21528
refl 21476
law 21530
subst 21529 19974 51 19989 21531
subst 21479 21480 21363 21527 21532
spec 19996 21362 19997
subst 21474 21476 21363 21533 21534
refl 21425
law 21536
subst 21473 21423 21363 21535 21537
subst 21429 21430 21371 21471 21538
spec 18112 1 18113
spec 18111 21363 21540
subst 21369 21425 21371 21539 21541
subst 21369 21371 21172 21422 21542
* 319 21174
* 18108 21177
= 21545 18109
= 21177 1
* 319 319
* 18108 18108
= 21549 1
+ 319 21361
spec 19869 21361 20426
* 1 319
+ 19994 21553
* 51 18108
* 5 18108
+ 21555 21556
= 21557 1
+ 319 21553
+ 18108 21556
= 21560 19868
= 21556 1
+ 52 21158
+ 17948 427
+ 1 427
= 21564 21565
refl 21563
law 21567
subst 21566 52 1 18008 21568
spec 18015 1 18016
subst 21562 21563 21361 21569 21570
refl 21559
law 21572
subst 21561 21553 21361 21571 21573
+ 1 21556
= 21557 21575
= 21555 1
+ 19974 248
= 21578 1
+ 51 55
+ 51 248
= 21581 319
refl 21580
law 21583
subst 21582 55 1 18479 21584
+ 1 248
= 21578 21586
refl 19995
law 21588
subst 21587 19974 51 19989 21589
subst 21579 21580 319 21585 21590
spec 19996 1 19997
subst 21577 19995 319 21591 21592
refl 21554
law 21594
subst 21576 19994 319 21593 21595
subst 21558 21559 21551 21574 21596
spec 18111 319 21540
subst 21550 21554 21551 21597 21598
subst 21550 21551 21363 21552 21599
* 319 208
* 18108 6
= 21602 18109
refl 21601
law 21604
subst 21603 208 319 20449 21605
* 1 6
= 21177 21607
refl 21174
law 21609
subst 21608 208 319 20449 21610
subst 21547 21601 21548 21606 21611
subst 21547 21548 21363 21600 21612
refl 21544
law 21614
subst 21546 21174 21363 21613 21615
* 1 21177
= 21178 21617
refl 21175
law 21619
subst 21618 208 319 20449 21620
subst 21360 21544 21364 21616 21621
subst 21360 21364 21172 21543 21622
refl 21176
law 21624
subst 21359 21175 21172 21623 21625
subst 21181 21341 21182 21358 21626
subst 21181 21182 21173 21340 21627
subst 21180 21176 21173 21628 21625
+ 51 319
+ 51 21361
* 21630 21631
+ 51 18108
+ 51 21365
* 21633 21634
= 21635 1
+ 1 21370
+ 51 21637
+ 21631 21638
+ 5 21372
+ 51 21640
+ 21634 21641
= 21642 1
+ 21361 21638
+ 51 21644
+ 21365 21641
+ 51 21646
= 21647 319
= 21646 1
+ 21158 21638
+ 1 21650
+ 427 21641
+ 5 21652
= 21653 8
= 21652 1
+ 21158 21637
+ 51 21656
+ 427 21640
+ 51 21658
= 21659 319
= 21658 1
spec 21394 21370 21395
subst 21661 21388 21170 21399 21662
refl 21657
law 21664
subst 21660 21656 21170 21663 21665
spec 21230 21637 21237
subst 21655 21657 21198 21666 21667
refl 21651
law 21669
subst 21654 21650 21198 21668 21670
spec 21401 21638 21402
subst 21649 21651 21199 21671 21672
subst 21649 21199 21172 21200 21673
refl 21645
law 21675
subst 21648 21644 21172 21674 21676
+ 21634 1
+ 51 21400
= 21678 21679
spec 19870 21361 19871
spec 21680 21638 21681
subst 21643 21645 21173 21677 21682
* 51 21631
* 319 21631
+ 21684 21685
* 51 21634
* 18108 21634
+ 21687 21688
= 21689 1
+ 21631 21685
+ 21634 21688
= 21692 21678
= 21688 1
+ 1 21166
+ 21631 21695
+ 5 21183
+ 21634 21697
= 21698 1
+ 21361 21695
+ 51 21700
+ 21365 21697
+ 51 21702
= 21703 319
= 21702 1
+ 21158 21695
+ 1 21706
+ 427 21697
+ 5 21708
= 21709 8
spec 21394 21166 21395
refl 21707
law 21712
subst 21710 21706 21370 21711 21713
spec 21401 21695 21402
subst 21705 21707 21637 21714 21715
refl 21701
law 21717
subst 21704 21700 21637 21716 21718
spec 21680 21695 21681
subst 21699 21701 21638 21719 21720
* 1 21631
+ 21684 21722
* 5 21634
+ 21687 21724
= 21725 1
+ 21631 21722
+ 21634 21724
= 21728 21678
= 21724 1
+ 52 21443
+ 17948 21445
= 21732 1
+ 1 21443
+ 5 21445
= 21735 8
refl 21734
law 21737
subst 21736 21443 21166 21452 21738
+ 1 21445
= 21732 21740
refl 21731
law 21742
subst 21741 52 1 18008 21743
subst 21733 21734 21695 21739 21744
spec 18015 21361 18016
subst 21730 21731 21695 21745 21746
refl 21727
law 21748
subst 21729 21722 21695 21747 21749
+ 1 21724
= 21725 21751
= 21687 1
+ 19974 21484
+ 19974 21486
= 21755 1
+ 51 21484
+ 51 21486
= 21758 319
refl 21757
law 21760
subst 21759 21484 21361 21513 21761
= 21755 21517
refl 21754
law 21764
subst 21763 19974 51 19989 21765
subst 21756 21757 21631 21762 21766
spec 19996 21361 19997
subst 21753 21754 21631 21767 21768
refl 21723
law 21770
subst 21752 21684 21631 21769 21771
subst 21726 21727 21696 21750 21772
spec 18111 21631 21540
subst 21694 21723 21696 21773 21774
subst 21694 21696 21638 21721 21775
refl 21691
law 21777
subst 21693 21685 21638 21776 21778
+ 1 21688
= 21689 21780
refl 21686
law 21782
subst 21781 21684 21631 21769 21783
subst 21690 21691 21639 21779 21784
* 21633 1
+ 55 18109
= 21786 21787
spec 18112 319 18113
spec 21788 21631 21789
subst 21636 21686 21639 21785 21790
subst 21636 21639 21173 21683 21791
* 208 1
s 21793
* 21630 21794
* 21633 21163
= 21796 21786
= 21163 1
+ 21361 51
+ 21365 51
= 21800 1
+ 51 21158
+ 1 21802
spec 19357 21158 19359
+ 21158 51
+ 1 21805
+ 427 51
+ 5 21807
= 21808 8
= 21228 21565
spec 15 21158 2494
spec 21810 51 21811
refl 21806
law 21813
subst 21809 21805 21802 21812 21814
spec 21401 51 21402
subst 21801 21806 21803 21815 21816
subst 21801 21803 21631 21804 21817
s 21361
= 1 21800
+ 21361 0
s 21821
+ 21365 0
s 21823
= 21824 208
add0 21361
law 21826
refl 21822
law 21828
subst 21825 21821 21361 21827 21829
addS 21361 0
law 21831
subst 21801 21822 21819 21830 21832
refl 21799
law 21834
subst 21820 21799 21819 21833 21835
= 21163 208
= 21162 1
* 319 1
* 18108 5
= 21840 1
+ 55 21158
+ 248 427
= 21843 21565
refl 21842
law 21845
subst 21844 55 1 18479 21846
spec 18111 1 21540
subst 21841 21842 21361 21847 21848
= 21162 64
refl 21793
law 21851
subst 21850 208 319 20449 21852
subst 21838 21839 21361 21849 21853
refl 21794
law 21855
subst 21837 21793 21361 21854 21856
subst 21798 21819 21799 21836 21857
subst 21798 21799 21631 21818 21858
refl 21795
law 21860
subst 21797 21794 21631 21859 21861
* 1 21163
= 21164 21863
s 208
= 14903 1
+ 319 51
+ 18108 51
= 21868 1
+ 51 20430
+ 51 20404
= 21871 319
refl 21870
law 21873
subst 21872 20430 319 20432 21874
spec 19869 51 20426
subst 21869 21870 21630 21875 21876
s 319
= 1 21868
+ 319 0
s 21880
+ 18108 0
s 21882
= 21883 208
add0 319
law 21885
refl 21881
law 21887
subst 21884 21880 319 21886 21888
addS 319 0
law 21890
subst 21869 21881 21878 21889 21891
refl 21867
law 21893
subst 21879 21867 21878 21892 21894
= 14903 208
refl 21865
law 21897
subst 21896 208 319 20449 21898
subst 21866 21878 21867 21895 21899
subst 21866 21867 21630 21877 21900
* 21865 21794
refl 21902
law 21903
subst 21864 21865 21630 21901 21904
subst 21165 21795 21632 21862 21905
subst 21165 21632 21173 21792 21906
subst 21165 21173 21176 21629 21907
subst 21161 208 5 10404 21908
mp 21154 21155 21909
intro 21910
mp 21151 2494 21911
intro 21912
gen 21913
mp 211 10397 21914
intro 21915
dne 21916
intro 21917
gen 21918
mp 435 21145 21919
intro 21920
spec 213 1 2494
mp 207 21922 8532
intro 21923
gen 21924
mp 426 21921 21925
intro 21926
imp 413 89
all 21928
= 16584 17
imp 21930 89
all 21931
imp 21932 89
imp 21933 89
imp 703 21934
imp 21935 89
imp 21936 89
all 21937
imp 21938 89
* 208 5
spec 403 21940 2494
spec 21939 17 21941
imp 711 89
all 21943
imp 21944 89
spec 21943 1 2494
imp 16591 711
* 468 1
+ 21948 5
= 21949 599
imp 21950 89
all 21951
imp 21952 89
imp 21953 89
imp 14392 21954
imp 21955 89
imp 21956 14401
all 21957
= 406 606
imp 21959 89
all 21960
imp 21961 89
imp 21962 89
imp 272 21963
imp 21964 89
= 606 274
imp 21966 89
all 21967
imp 21968 89
imp 21969 89
imp 272 21970
imp 21971 89
imp 21965 21972
all 21973
all 21974
spec 417 127 2494
spec 21975 17 21976
spec 21958 5 21977
spec 21947 1 21978
mp 413 21979 2494
mp 281 21946 21980
intro 21981
mp 21945 2494 21982
intro 21983
gen 21984
mp 21929 21942 21985
intro 21986
dne 21987
gen 21988
gen 21989
gen 21990
mp 424 21927 21991
intro 21992
mp 412 2494 16730
intro 21994
dne 21995
mp 272 2494 21996
mp 410 2494 2494
intro 21998
intro 21999
mp 412 2494 22000
intro 22001
dne 22002
spec 551 1 2494
= 1 16743
subst 22005 406 142 2494 16751
subst 8247 406 274 16752 22006
mp 275 22004 22007
intro 22008
mp 553 2494 22009
intro 22010
gen 22011
mp 409 22003 22012
intro 22013
dne 22014
mp 278 21997 22015
intro 22016
intro 22017
gen 22018
gen 22019
gen 22020
gen 22021
mp 418 21993 22022
intro 22023
= 392 183
imp 22025 89
all 22026
imp 22027 89
imp 22028 89
imp 390 22029
imp 22030 89
imp 22031 89
all 22032
imp 22033 89
imp 402 22034
all 22035
= 10409 0
imp 22037 89
all 22038
imp 22039 89
imp 22040 89
imp 10408 22041
imp 22042 89
imp 22043 89
all 22044
imp 22045 89
ind 402
+ 58 0
= 22048 0
imp 22049 89
all 22050
imp 22051 89
imp 22052 89
imp 323 22053
imp 22054 89
spec 22044 0 2494
mp 323 2494 20373
* 208 0
+ 22058 0
= 22059 0
spec 22050 0 2494
* 6 0
+ 22062 0
= 22063 1
mul0 208
law 22065
add0 22058
law 22067
subst 22064 22058 0 22066 22068
mp 22060 22061 22069
intro 22070
mp 22052 22057 22071
intro 22072
mp 22055 22056 22073
intro 22074
mp 22046 22047 22075
+ 658 5
= 22077 386
imp 22078 89
all 22079
imp 22080 89
imp 22081 89
imp 7315 22082
imp 22083 89
imp 22084 89
all 22085
imp 22086 89
mp 396 2494 2494
intro 22088
intro 22089
mp 398 2494 22090
intro 22091
dne 22092
+ 16783 5
= 22094 648
imp 22095 89
all 22096
imp 22097 89
imp 22098 89
imp 10435 22099
imp 22100 89
imp 22101 89
all 22102
imp 22103 89
= 6 386
imp 22105 89
= 14606 648
imp 22107 89
all 22108
imp 22109 89
+ 658 183
= 22111 386
imp 22112 89
all 22113
imp 22114 89
imp 22115 89
imp 22110 22116
imp 22117 89
spec 22102 6 2494
imp 20403 89
= 14611 5
imp 22121 89
all 22122
imp 22123 89
imp 22120 22124
imp 7331 22125
spec 225 6 2494
spec 22126 386 22127
mp 15930 22128 2494
mp 22106 22129 2494
mp 22110 2494 22130
+ 391 6
= 22132 183
spec 22113 1 2494
+ 655 183
= 22135 1
s 392
s 16773
= 22138 208
refl 22137
law 22140
subst 22139 392 17 2494 22141
addS 391 5
law 22143
subst 22136 22137 183 22142 22144
mp 22133 22134 22145
intro 22146
mp 22115 22131 22147
intro 22148
mp 22118 22119 22149
intro 22150
mp 22104 2494 22151
intro 22152
+ 658 0
= 22154 386
imp 22155 89
all 22156
imp 22157 89
imp 22158 89
imp 8186 22159
imp 22160 89
spec 22102 0 2494
spec 323 127 2494
mp 8186 2494 22163
* 386 208
+ 22165 0
= 22166 183
spec 22156 208 2494
+ 17193 0
= 22169 1
+ 391 386
= 17038 1
+ 64 1
+ 64 183
= 22173 22174
= 1 648
= 1 183
refl 6
law 22178
subst 22177 6 386 2494 22179
refl 386
law 22181
subst 22176 386 6 22180 22182
+ 58 6
refl 22184
law 22185
subst 22175 6 386 22183 22186
subst 22172 22132 183 22145 22187
mulS 386 1
law 22189
add0 22165
law 22191
subst 22170 22165 22171 22190 22192
subst 22170 22171 183 22188 22193
mp 22167 22168 22194
intro 22195
mp 22158 22164 22196
intro 22197
mp 22161 22162 22198
intro 22199
mp 22104 2494 22200
intro 22201
mp 22106 22153 22202
intro 22203
dne 22204
mp 22104 2494 22205
intro 22206
gen 22207
mp 395 22093 22208
intro 22209
dne 22210
intro 22211
mp 398 2494 16929
intro 22213
dne 22214
mp 390 22212 22215
mp 22087 2494 22216
intro 22217
gen 22218
mp 401 2494 22219
intro 22220
dne 22221
intro 22222
gen 22223
mp 22036 22076 22224
gen 22225
mp 404 22024 22226
intro 22227
= 8 386
imp 22229 89
all 22230
imp 22231 89
imp 22232 371
imp 332 22233
all 22234
imp 22235 375
imp 22236 89
imp 22237 89
imp 332 22238
imp 22239 89
imp 22240 89
all 22241
imp 22242 89
imp 383 22243
all 22244
imp 1632 371
imp 332 22246
all 22247
imp 22248 215
imp 22249 89
imp 22250 89
imp 332 22251
imp 22252 89
imp 22253 89
all 22254
imp 22255 89
ind 383
= 59 183
imp 22258 89
all 22259
imp 22260 89
imp 1632 22261
imp 332 22262
all 22263
imp 117 89
imp 22264 22265
imp 22266 89
imp 22267 89
imp 323 22268
imp 22269 89
spec 22254 208 2494
= 319 0
imp 22272 89
all 22273
imp 22274 89
spec 196 0 2494
spec 8195 1 8196
spec 8194 0 22277
mp 332 22278 2494
mp 1632 22279 2494
mp 22275 22276 22280
intro 22281
dne 22282
intro 22283
intro 22284
gen 22285
mp 22264 2494 22286
mp 117 22287 16566
intro 22288
mp 22267 22057 22289
intro 22290
mp 22270 22271 22291
intro 22292
mp 22256 22257 22293
= 8 648
imp 22295 89
all 22296
imp 22297 89
imp 22298 371
imp 332 22299
all 22300
imp 722 89
imp 22301 22302
imp 22303 89
imp 22304 89
imp 332 22305
imp 22306 89
imp 22307 89
all 22308
imp 22309 89
* 5 183
= 319 22311
imp 22312 89
all 22313
imp 22314 89
* 17 386
= 59 22316
imp 22317 89
all 22318
imp 22319 89
imp 22232 22320
imp 332 22321
all 22322
= 128 22311
imp 22324 89
all 22325
imp 22326 89
imp 22327 89
imp 22323 22328
imp 22329 89
imp 22330 89
imp 22315 22331
imp 22332 89
spec 22308 21607 2494
spec 339 1 2494
spec 338 6 22335
mp 332 22336 2494
spec 323 5 2494
mp 8552 22337 22338
mp 22315 2494 22339
imp 22177 89
spec 6671 183 6673
imp 451 503
imp 332 22343
spec 22344 1 2494
mp 332 22345 2494
spec 354 17 7316
spec 224 183 17290
mp 22232 22348 2494
mp 22341 22349 2494
mp 390 22347 22350
mp 367 22346 22351
mp 371 22342 22352
mp 22320 2494 22353
intro 22354
= 64 22311
spec 22318 5 2494
= 1379 22316
subst 3525 1 183 2494 3613
* 1 386
= 391 22360
spec 66 183 2494
spec 22361 5 22362
subst 22358 183 1 22359 22363
mp 22356 22357 22364
intro 22365
mp 22320 2494 22366
intro 22367
mp 22341 22355 22368
intro 22369
dne 22370
intro 22371
intro 22372
gen 22373
mp 22323 2494 22374
= 8 22311
imp 22376 89
all 22377
imp 22378 89
spec 4015 1 4016
spec 17434 21607 22380
mp 136 22381 2494
spec 362 1 2494
spec 361 6 22383
mp 8552 22384 22338
mp 22379 22382 22385
mp 22327 22375 22386
intro 22387
mp 22330 22340 22388
intro 22389
mp 22333 22334 22390
intro 22391
intro 22392
mp 136 2494 2494
intro 22394
intro 22395
mp 376 2494 22396
intro 22397
dne 22398
mp 136 22393 22399
intro 22400
mp 374 2494 2494
intro 22402
intro 22403
mp 376 2494 22404
intro 22405
dne 22406
mp 374 22401 22407
intro 22408
mp 377 2494 2494
intro 22410
intro 22411
mp 379 2494 22412
intro 22413
dne 22414
mp 377 22409 22415
intro 22416
mp 379 2494 15896
intro 22418
dne 22419
mp 332 22417 22420
intro 22421
mp 380 22422 2494
mp 22310 2494 22423
intro 22424
gen 22425
mp 382 2494 22426
intro 22427
dne 22428
intro 22429
gen 22430
mp 22245 22294 22431
gen 22432
mp 385 22228 22433
intro 22434
+ 6686 1
= 22436 69
imp 22437 89
all 22438
imp 22439 89
= 25 6686
imp 22441 89
all 22442
imp 22443 89
= 128 18745
imp 22445 89
all 22446
imp 22447 89
+ 18745 1
= 22449 5
imp 22450 89
all 22451
imp 22452 89
imp 22453 136
imp 22448 22454
spec 17435 17948 17436
spec 22455 59 22456
= 5 17948
spec 17293 17948 17294
= 1 6686
refl 17948
law 22461
subst 22460 17948 5 12690 22462
mp 22458 22459 22463
mp 22444 22457 22464
= 22449 163
imp 22466 89
all 22467
imp 22468 89
imp 332 22469
imp 7200 22470
= 162 1776
imp 22472 89
all 22473
imp 22474 89
imp 123 22475
imp 17479 22476
all 22477
= 7778 163
imp 22479 89
all 22480
imp 22481 89
imp 123 22482
imp 8238 22483
all 22484
all 22485
spec 172 5 2494
spec 22486 5 22487
spec 22478 51 22488
spec 22471 1 22489
mp 7196 22490 7222
mp 332 22491 2494
mp 22440 22465 22492
intro 22493
gen 22494
gen 22495
mp 363 22435 22496
intro 22497
+ 12973 1
= 22499 20404
imp 22500 89
all 22501
imp 22502 89
= 9927 18
imp 22504 89
all 22505
imp 22506 89
imp 22507 1329
all 22508
spec 181 5 2494
spec 22509 1 22510
spec 179 51 22511
= 184 20404
imp 22513 89
all 22514
imp 22515 89
= 22499 183
imp 22517 89
all 22518
imp 22519 89
+ 12975 1
= 22521 386
imp 22522 89
all 22523
imp 22524 89
= 22521 5
imp 22526 89
all 22527
imp 22528 89
imp 7331 22529
imp 22525 22530
+ 13012 1
= 22532 17
imp 22533 89
all 22534
imp 22535 89
= 22532 5
imp 22537 89
all 22538
imp 22539 89
imp 123 22540
imp 22536 22541
all 22542
spec 140 20404 2494
spec 22543 6 22544
spec 22531 20430 22545
= 20404 6
imp 20407 22529
spec 125 20404 2494
spec 22548 6 22549
subst 22177 6 18108 20419 22179
subst 20407 18108 6 22551 20405
mp 22547 22550 22552
mp 22520 22546 22553
= 7 20404
imp 22555 89
all 22556
imp 22557 89
imp 201 7331
imp 8255 22559
spec 13813 208 13814
spec 22560 20430 22561
mp 188 22562 2494
= 208 20430
imp 20429 201
spec 125 208 2494
spec 22565 20430 22566
subst 20433 20430 319 20432 20447
subst 20429 319 20430 22568 20449
mp 22564 22567 22569
mp 22558 22563 22570
mp 22516 22554 22571
mp 22503 22512 22572
intro 22573
gen 22574
gen 22575
mp 356 22498 22576
intro 22577
= 1428 436
imp 22579 89
all 22580
imp 22581 89
* 127 64
= 22583 69
spec 22580 64 2494
* 142 6123
= 22586 1
* 341 5
* 1776 17
= 22589 1379
refl 22588
law 22591
subst 22590 341 17 2494 22592
= 1 22589
spec 6182 5 6188
subst 22594 22588 22583 22595 22592
subst 22587 22588 69 22593 22596
mp 22584 22585 22597
intro 22598
mp 22582 2494 22599
intro 22600
gen 22601
mp 344 2494 22602
intro 22603
dne 22604
intro 22605
gen 22606
gen 22607
gen 22608
mp 353 22578 22609
intro 22610
+ 19974 1
= 22612 69
imp 22613 89
all 22614
imp 22615 89
= 319 19974
imp 22617 89
all 22618
imp 22619 89
= 22612 5
imp 22621 89
all 22622
imp 22623 89
imp 22624 332
imp 22620 22625
spec 8195 19974 8196
spec 22626 59 22627
= 51 19974
= 51 1
imp 22630 332
spec 125 51 2494
spec 22631 19974 22632
= 1 19974
refl 19974
law 22635
subst 22634 19974 51 19989 22636
mp 22629 22633 22637
mp 22620 22628 22638
= 22612 163
imp 22640 89
all 22641
imp 22642 89
imp 332 22643
imp 580 22644
= 17490 1776
imp 22646 89
all 22647
imp 22648 89
imp 123 22649
imp 447 22650
all 22651
spec 17505 5 17506
spec 22652 51 22653
spec 22645 1 22654
mp 328 22655 2494
mp 332 22656 2494
mp 22616 22639 22657
intro 22658
intro 22659
gen 22660
gen 22661
mp 340 22611 22662
intro 22663
gen 8558
mp 324 22664 22665
intro 22666
= 51 255
imp 22668 89
all 22669
imp 22670 89
imp 22671 89
imp 253 22672
imp 22673 89
= 51 274
imp 22675 89
all 22676
imp 22677 89
imp 22678 89
imp 272 22679
imp 22680 89
s 6166
+ 22682 1
= 22683 288
imp 22684 89
all 22685
imp 22686 89
+ 293 6166
= 51 22688
imp 22689 89
all 22690
imp 22691 89
imp 22692 89
imp 22687 22693
imp 22694 89
imp 22681 22695
imp 266 22696
all 22697
all 22698
imp 22674 89
imp 22699 22700
imp 22701 89
imp 22702 89
imp 22674 22703
imp 22704 89
imp 22705 89
all 22706
imp 22707 89
spec 315 51 2494
s 19974
= 247 22710
imp 22711 89
all 22712
imp 22713 89
* 1 22710
+ 22715 51
= 51 22716
imp 22717 89
all 22718
imp 22719 89
imp 22720 89
imp 22714 22721
imp 22722 89
* 183 51
s 22724
= 7 22725
imp 22726 89
all 22727
imp 22728 89
* 1 22725
+ 22730 5
= 51 22731
imp 22732 89
all 22733
imp 22734 89
imp 22735 89
imp 22729 22736
imp 22737 89
s 6097
+ 22739 1
* 286 51
s 22741
= 22740 22742
imp 22743 89
all 22744
imp 22745 89
* 1 22742
+ 22747 6097
= 51 22748
imp 22749 89
all 22750
imp 22751 89
imp 22752 89
imp 22746 22753
imp 22754 89
imp 22738 22755
imp 266 22756
all 22757
all 22758
imp 22723 89
imp 22759 22760
imp 22761 89
imp 22762 89
imp 22723 22763
imp 22764 89
spec 22706 51 2494
+ 246 0
= 22767 22710
spec 22712 0 2494
= 22767 1
+ 51 51
= 1 22710
= 22710 1
= 1 22771
= 22771 1
+ 51 0
s 22776
= 22777 208
add0 51
law 22779
refl 22777
law 22781
subst 22778 22776 51 22780 22782
addS 51 0
law 22784
subst 22775 22777 246 22783 22785
refl 22771
law 22787
subst 22774 22771 246 22786 22788
= 22710 208
refl 22710
law 22791
subst 22790 19974 51 19989 22792
subst 22773 246 22771 22789 22793
subst 22772 22710 22771 22794 22792
+ 22771 0
add0 22771
law 22797
= 22767 20435
refl 22767
law 22800
subst 22799 246 22771 22789 22801
subst 22770 22796 22771 22798 22802
subst 22770 22771 22710 22795 22803
mp 22768 22769 22804
intro 22805
mp 22714 2494 22806
* 0 22710
+ 22808 51
= 51 22809
spec 22718 0 2494
= 1 22809
= 22809 1
+ 0 51
spec 3 51 2494
= 22809 20430
= 22808 1
* 0 22771
spec 49 22771 2494
= 22808 48
refl 22808
law 22821
subst 22820 22710 22771 22794 22822
subst 22817 22818 0 22819 22823
refl 22809
law 22825
subst 22816 22808 0 22824 22826
subst 22813 22814 51 22815 22827
subst 22812 22809 51 22828 22826
mp 22810 22811 22829
intro 22830
mp 22720 22807 22831
intro 22832
mp 22723 2494 22833
mp 22759 2494 15986
mp 22723 22835 22833
intro 22836
mp 22762 22834 22837
intro 22838
mp 22765 22766 22839
intro 22840
mp 22708 22709 22841
intro 22842
gen 22843
mp 318 22667 22844
intro 22845
imp 132 89
= 236 235
= 235 12116
imp 22849 7380
imp 20378 22850
= 12116 236
imp 22852 1610
imp 1329 22853
all 22854
spec 241 5 2494
spec 22855 17 22856
spec 22851 1 22857
imp 22302 451
spec 221 17 2494
spec 22859 5 22860
mp 22847 22861 2494
mp 462 22858 22862
* 127 6
= 1 22864
refl 235
law 22866
subst 22865 235 236 2494 22867
mp 22848 22863 22868
subst 1622 5 17 22869 3522
mp 37 2494 22870
intro 22871
= 12116 235
imp 22873 13495
imp 147 22874
* 142 208
= 22876 236
imp 22877 4193
imp 4008 22878
all 22879
spec 241 17 2494
spec 22880 5 22881
spec 22875 1 22882
mp 132 22883 2494
mp 237 22884 2494
mp 37 2494 22885
intro 22886
mp 22847 22872 22887
intro 22888
dne 22889
intro 22890
gen 22891
gen 22892
gen 22893
mp 245 22846 22894
intro 22895
= 21607 0
= 142 143
= 1 18122
refl 7724
law 22900
subst 22899 7724 127 7726 22901
subst 22898 0 1 3951 22902
subst 10030 128 17 2494 22903
intro 22904
= 22173 0
= 18582 0
imp 22907 206
spec 233 64 2494
spec 22908 1 22909
+ 6123 5
= 22911 1
= 1 22311
mulS 1 5
law 22914
refl 21607
law 22916
subst 22913 21607 22173 22915 22917
subst 22912 21607 0 2494 22918
mp 22906 22910 22919
mp 206 22905 22920
intro 22921
+ 22864 21607
+ 22864 0
= 22923 22924
+ 1 22311
= 22926 20435
= 22311 0
imp 22927 22928
+ 1 22316
= 22930 13
= 22316 5
imp 22931 22932
all 22933
spec 46 21607 2494
spec 22934 0 22935
spec 22929 22864 22936
* 142 183
+ 22938 22311
= 22939 1
* 128 6
* 9797 183
= 22942 1
* 17 6
* 127 183
= 22945 1
+ 22938 0
= 1 22947
add0 22864
law 22949
refl 22924
law 22951
subst 22948 22924 22864 22950 22952
= 1 22938
refl 22864
law 22955
subst 22954 22864 22944 2494 22956
subst 22946 22864 22924 22953 22957
* 1 183
= 22942 22959
refl 22941
law 22961
subst 22960 128 17 2494 22962
subst 22943 22944 22924 22958 22963
+ 6097 127
+ 64 22965
+ 1 22966
= 1 22942
* 9451 18108
+ 5 142
* 22970 12953
= 22971 1
+ 1 64
+ 22973 22965
+ 20670 1
+ 5 18582
= 22975 22976
spec 22 64 17898
spec 22977 22965 22978
* 1 18108
* 127 18108
+ 22980 22981
* 5 12953
* 142 12953
+ 22983 22984
= 22985 1
+ 22973 22981
+ 20670 22984
= 22988 22975
= 22984 1
+ 127 6097
spec 9040 6097 9041
+ 18745 163
+ 6718 161
= 22994 1
+ 127 163
+ 142 161
= 22997 143
refl 22996
law 22999
subst 22998 163 6097 12145 23000
= 22994 20955
spec 53 127 2494
refl 22993
law 23004
subst 23002 18745 127 23003 23005
subst 22995 22996 22991 23001 23006
* 142 319
+ 6718 1428
= 23008 23009
spec 20740 51 20741
spec 23010 5 23011
subst 22990 22993 22991 23007 23012
subst 22990 22991 22965 22992 23013
refl 22987
law 23015
subst 22989 22981 22965 23014 23016
+ 1 22984
= 22985 23018
= 22983 1
+ 52 64
+ 17948 6123
+ 1 6123
= 23022 23023
refl 23021
law 23025
subst 23024 52 1 18008 23026
spec 18015 5 18016
subst 23020 23021 22973 23027 23028
refl 22982
law 23030
subst 23019 22980 22973 23029 23031
subst 22986 22987 22974 23017 23032
* 22970 1
+ 59 1428
= 23034 23035
spec 79 127 18026
spec 23036 18108 23037
subst 22972 22982 22974 23033 23038
subst 22972 22974 22967 22979 23039
* 9451 6
* 22970 183
= 23042 23034
refl 23041
law 23044
subst 23043 6 18108 20419 23045
spec 9040 1 9041
subst 22960 128 9451 23047 22962
subst 22943 23041 22969 23046 23048
subst 22943 22969 22967 23040 23049
subst 22968 22941 22967 23050 22962
+ 22965 22973
+ 1993 142
+ 23053 20670
= 23054 1
+ 64 127
+ 1 23056
+ 6097 23057
+ 6123 142
+ 5 23059
+ 1993 23060
= 23061 1
+ 6097 23056
+ 1 23063
+ 1993 23059
+ 5 23065
= 23066 8
+ 1993 18582
+ 6123 19855
= 23068 23069
spec 20847 64 20848
spec 23070 127 23071
refl 23064
law 23073
subst 23067 23063 22966 23072 23074
spec 20847 1 20848
spec 19857 23056 23076
subst 23062 23064 22967 23075 23077
+ 127 22973
+ 6097 23079
+ 142 20670
+ 1993 23081
= 23082 19855
= 23081 1
+ 127 64
+ 1 23085
+ 142 6123
+ 5 23087
= 23088 8
spec 9040 64 9041
refl 23086
law 23091
subst 23089 23085 23056 23090 23092
spec 13007 64 18355
subst 23084 23086 23057 23093 23094
refl 23080
law 23096
subst 23083 23079 23057 23095 23097
+ 23053 1
+ 1993 143
= 23099 23100
+ 884 5
+ 23102 1
= 23103 20843
all 23104
spec 23 6097 2494
spec 23105 127 23106
spec 23101 22973 23107
subst 23055 23080 23058 23098 23108
subst 23055 23058 22967 23078 23109
+ 22965 21607
+ 23053 22311
= 23112 23099
= 22311 1
= 22311 59
subst 23115 6 18108 20419 22917
subst 23114 22980 22973 23029 23116
refl 23111
law 23118
subst 23113 21607 22973 23117 23119
= 22939 22926
= 22938 1
= 22938 1428
subst 23123 6 18108 20419 22956
subst 23122 22981 22965 23014 23124
refl 22923
law 23126
subst 23121 22864 22965 23125 23127
subst 22940 23111 23052 23120 23128
subst 22940 23052 22967 23110 23129
subst 22940 22967 22941 23051 23130
subst 22940 22941 22924 22964 23131
mp 22925 22937 23132
mp 22897 22922 23133
mp 13495 2494 23134
intro 23135
gen 23136
mp 131 2494 23137
intro 23138
dne 23139
intro 23140
intro 23141
gen 23142
gen 23143
gen 23144
mp 242 22896 23145
intro 23146
+ 5 208
= 23148 0
= 208 0
imp 23149 23150
imp 232 23151
all 23152
= 20435 0
imp 23154 1468
ind 232
mp 23155 23156 4304
= 9 0
nz 8
law 23159
s 18
= 23161 1
+ 17 6
= 1 23163
addS 5 1
law 23165
refl 23148
law 23167
subst 23164 23148 9 23166 23168
subst 23162 23148 0 2494 23169
mp 23158 23160 23170
intro 23171
dne 23172
intro 23173
intro 23174
gen 23175
mp 23153 23157 23176
gen 23177
mp 234 23147 23178
intro 23179
spec 13813 1 13814
spec 7333 5 23181
spec 14884 1 14885
mp 123 23183 2494
mp 202 23184 2494
mp 201 23182 23185
mp 219 23186 2494
mp 15967 15968 23187
intro 23188
dne 23189
intro 23190
intro 23191
gen 23192
gen 23193
mp 230 23180 23194
intro 23195
mp 207 21922 2494
= 649 127
imp 23198 89
all 23199
imp 23200 89
spec 23199 1 2494
+ 648 5
= 23203 1
= 1 148
refl 150
law 23206
subst 23205 150 17 2494 23207
subst 1659 17 150 23208 8566
= 23203 143
+ 51 9451
+ 127 208
+ 142 6
= 1 23213
= 23213 1
+ 142 18108
= 23216 1
+ 51 9797
= 23218 319
refl 13003
law 23220
subst 23219 128 9451 23047 23221
+ 142 319
+ 51 143
= 23223 23224
spec 18347 51 18348
spec 23225 1 23226
subst 23217 13003 23211 23222 23227
= 23213 143
refl 23212
law 23230
subst 23229 208 319 20449 23231
subst 23215 13002 23211 23228 23232
subst 23214 23212 23211 23233 23231
+ 12955 1
+ 13000 5
= 23236 1
+ 13000 1
= 23238 23224
spec 19870 127 19871
spec 23239 1 23240
subst 23237 13003 23211 23222 23241
= 23203 13
refl 752
law 23244
subst 23243 386 12955 18905 23245
subst 23204 23235 23211 23242 23246
subst 23204 23211 23212 23234 23247
subst 23210 208 5 10404 23248
subst 23204 150 17 23209 23249
mp 7324 23202 23250
intro 23251
mp 23201 2494 23252
intro 23253
gen 23254
mp 211 23197 23255
intro 23256
dne 23257
mp 7327 2494 23258
intro 23259
= 127 128
subst 23261 0 1 3951 12728
subst 3423 25 5 2494 23262
mp 37 2494 23263
intro 23264
dne 23265
mp 7327 2494 23266
intro 23267
mp 207 23260 23268
intro 23269
dne 23270
mp 7327 2494 23271
intro 23272
gen 23273
mp 122 2494 23274
intro 23275
dne 23276
intro 23277
intro 23278
gen 23279
gen 23280
mp 226 23196 23281
intro 23282
imp 201 89
= 8 183
imp 23285 89
all 23286
imp 23287 89
imp 23284 23288
all 23289
imp 221 23290
all 23291
imp 112 89
imp 23293 1632
all 23294
ind 221
mp 112 2494 4032
intro 23297
dne 23298
intro 23299
gen 23300
mp 23295 23296 23301
spec 190 1 2494
spec 189 17 23303
spec 22859 1 2494
imp 722 8218
spec 190 17 2494
spec 23306 1 23307
mp 136 23308 2494
subst 8190 208 5 10404 23309
mp 7327 2494 23310
intro 23311
mp 375 23305 23312
mp 367 23304 23313
subst 22298 208 5 10404 23314
mp 7231 2494 23315
intro 23316
gen 23317
mp 211 23197 23318
intro 23319
dne 23320
mp 23288 2494 23321
intro 23322
spec 112 6 2494
subst 22232 0 1 3951 23324
mp 23288 2494 23325
intro 23326
mp 207 23323 23327
intro 23328
dne 23329
intro 23330
gen 23331
intro 23332
gen 23333
mp 23292 23302 23334
mp 222 23283 23335
intro 23336
imp 23150 89
= 6 208
imp 23339 89
all 23340
imp 23341 89
imp 23338 23342
imp 213 23343
all 23344
= 0 208
imp 23346 89
all 23347
imp 23348 89
imp 1481 23349
ind 213
dne 11133
intro 23352
mp 23350 23351 23353
= 208 208
spec 23340 1 2494
refl 208
law 23357
mp 23355 23356 23358
intro 23359
intro 23360
intro 23361
gen 23362
mp 23345 23354 23363
mp 214 23337 23364
intro 23365
mp 201 23182 2494
spec 124 5 3825
subst 1622 5 1 2494 3522
mp 3525 23368 23369
mp 219 23367 23370
mp 15967 15968 23371
intro 23372
intro 23373
gen 23374
gen 23375
mp 205 23366 23376
intro 23377
nz 1
law 23379
= 23148 8956
+ 1 6
= 23382 20435
= 6 0
imp 23383 23384
+ 1 183
= 23386 13
= 183 5
imp 23387 23388
all 23389
spec 46 208 2494
spec 23390 0 23391
spec 23385 5 23392
= 23163 1
= 1 12722
refl 8956
law 23396
subst 23395 8956 5 8958 23397
subst 20388 5 8956 23398 2494
+ 17 18108
= 23400 1
+ 17 319
= 23402 20397
spec 18191 51 18192
spec 23403 1 23404
subst 23401 19356 20385 20395 23405
= 23163 25
subst 23407 208 319 20449 23168
subst 23394 19355 20385 23406 23408
subst 23394 20385 7 20424 23409
subst 23394 7 8956 23399 23410
mp 23381 23393 23411
mp 23150 23380 23412
mp 89 2494 23413
intro 23414
gen 23415
mp 194 2494 23416
intro 23417
dne 23418
intro 23419
gen 23420
mp 197 23378 23421
intro 23422
spec 8253 1 2494
+ 386 5
= 23425 208
= 1 150
refl 25
law 23428
subst 23427 25 5 2494 23429
subst 1622 5 25 23430 3522
= 23425 1
+ 51 42
s 25
s 150
= 1 23435
= 23435 1
+ 42 51
+ 9416 51
= 23439 1
+ 1 12953
spec 19357 17 19359
+ 1 12973
+ 5 12975
= 23444 8
refl 23443
law 23446
subst 23445 12973 12953 12974 23447
+ 9416 1
= 23449 18189
spec 22 17 17898
spec 23450 51 23451
subst 23440 23443 23441 23448 23452
subst 23440 23441 23433 23442 23453
s 42
= 1 23439
+ 42 0
s 23457
+ 9416 0
s 23459
= 23460 208
add0 42
law 23462
refl 23458
law 23464
subst 23461 23457 42 23463 23465
addS 42 0
law 23467
subst 23440 23458 23455 23466 23468
refl 23438
law 23470
subst 23456 23438 23455 23469 23471
= 23435 208
refl 23434
law 23474
subst 23473 25 42 9454 23475
subst 23437 23455 23438 23472 23476
subst 23437 23438 23433 23454 23477
subst 23436 23434 23433 23478 23475
+ 12955 5
= 23480 1
+ 51 150
= 23482 319
refl 20397
law 23484
subst 23483 25 42 9454 23485
= 23235 13003
spec 19870 17 19871
spec 23487 1 23488
subst 23481 20397 23433 23486 23489
= 23425 13
refl 184
law 23492
subst 23491 183 12953 12990 23493
subst 23432 20396 23433 23490 23494
subst 23432 23433 23434 23479 23495
subst 23426 25 5 23431 23496
mp 185 23424 23497
intro 23498
mp 8255 2494 23499
intro 23500
gen 23501
mp 122 2494 23502
intro 23503
dne 23504
intro 23505
gen 23506
gen 23507
mp 191 23423 23508
intro 23509
spec 145 1 2494
+ 128 5
= 23512 18
= 9927 128
= 9797 127
imp 23514 23515
= 15439 8
= 15438 5
imp 23517 23518
all 23519
spec 40 128 2494
spec 23520 17 23521
spec 23516 5 23522
+ 9797 17
= 23524 1
+ 1 9416
+ 148 5
= 1 23527
= 23527 1
+ 9716 5
= 23530 1
+ 5 9451
spec 32 127 18207
+ 17 9797
= 23534 25
refl 18189
law 23536
subst 23535 128 9451 23047 23537
+ 9716 1
+ 17 143
= 23539 23540
spec 17856 127 17857
spec 23541 1 23542
subst 23531 18189 23532 23538 23543
subst 23531 23532 23526 23533 23544
= 23527 13
refl 174
law 23547
subst 23546 150 9416 9741 23548
subst 23529 23449 23526 23545 23549
subst 23528 174 23526 23550 23548
+ 9451 5
+ 22970 17
= 23553 1
+ 1 150
+ 5 148
= 23556 8
refl 23555
law 23558
subst 23557 150 9416 9741 23559
+ 22970 1
= 23561 13006
spec 22 127 17898
spec 23562 5 23563
subst 23554 23555 23526 23560 23564
= 23524 42
refl 23512
law 23567
subst 23566 128 9451 23047 23568
subst 23525 23552 23526 23565 23569
subst 23525 23526 174 23551 23570
subst 23525 174 18 2494 23571
mp 23513 23523 23572
mp 129 23511 23573
intro 23574
mp 147 2494 23575
intro 23576
gen 23577
mp 177 2494 23578
intro 23579
dne 23580
intro 23581
gen 23582
gen 23583
gen 23584
mp 182 23510 23585
intro 23586
+ 1138 1
= 23588 161
imp 23589 89
all 23590
imp 23591 89
+ 12818 1
= 23593 1138
imp 23594 89
all 23595
imp 23596 89
+ 6097 1428
+ 1138 23598
= 23599 161
spec 23595 23598 2494
+ 1993 64
+ 12818 23602
= 23603 1058
= 1 5163
refl 562
law 23606
subst 23605 562 142 2494 23607
subst 3730 142 562 23608 3732
* 5163 5
+ 1993 23610
+ 12818 23611
* 5163 1
= 23612 23613
= 1 9797
refl 128
law 23616
subst 23615 128 17 2494 23617
subst 1659 17 128 23618 8566
= 23612 1
+ 6097 884
+ 8435 23621
+ 64 23622
* 562 128
* 5163 9797
= 1 23625
= 23625 1
+ 5 282
* 23628 9451
+ 17 599
* 23630 22970
= 23631 1
+ 64 6097
+ 8435 884
+ 23633 23634
+ 6123 1993
+ 937 6844
+ 23636 23637
= 23638 1
+ 6097 23634
+ 64 23640
+ 1993 23637
+ 6123 23642
= 23643 18582
+ 1993 17826
+ 937 19855
= 23645 23646
spec 20847 8435 20848
spec 23647 884 23648
refl 23641
law 23650
subst 23644 23640 23622 23649 23651
+ 23636 1
= 23653 23069
spec 18692 6097 18693
spec 23654 23634 23655
subst 23639 23641 23623 23652 23656
* 5 9451
* 282 9451
+ 23658 23659
* 17 22970
* 599 22970
+ 23661 23662
= 23663 1
+ 23633 23659
+ 23636 23662
= 23666 23653
= 23662 1
+ 1283 1138
+ 6993 12818
= 23670 1
+ 8435 1138
+ 937 12818
= 23673 17826
spec 18416 127 18417
refl 23672
law 23676
subst 23674 1138 884 23675 23677
+ 1 12818
= 23670 23679
refl 23669
law 23681
subst 23680 1283 8435 18418 23682
subst 23671 23672 23634 23678 23683
* 599 8
+ 6993 1554
= 23685 23686
spec 10211 1 10212
spec 23687 127 23688
subst 23668 23669 23634 23684 23689
refl 23665
law 23691
subst 23667 23659 23634 23690 23692
+ 1 23662
= 23663 23694
= 23661 1
+ 59 6097
+ 69 1993
= 23698 20692
refl 23697
law 23700
subst 23699 59 64 6136 23701
spec 17964 1 17965
spec 72 127 23703
subst 23696 23697 23633 23702 23704
refl 23660
law 23706
subst 23695 23658 23633 23705 23707
subst 23664 23665 23635 23693 23708
* 23630 1
+ 70 1554
= 23710 23711
* 150 1
+ 341 59
= 23713 23714
all 23715
spec 80 5 2494
spec 23716 282 23717
spec 23712 9451 23718
subst 23632 23660 23635 23709 23719
subst 23632 23635 23623 23657 23720
* 23628 128
* 23630 9797
= 23723 23710
refl 23722
law 23725
subst 23724 128 9451 23047 23726
* 1 9797
= 23625 23728
spec 9523 5 9524
refl 23624
law 23731
subst 23729 562 23628 23730 23732
subst 23627 23722 23629 23727 23733
subst 23627 23629 23623 23721 23734
subst 23626 23624 23623 23735 23732
+ 8435 6097
+ 64 23737
+ 884 23738
+ 937 1993
+ 6123 23740
+ 6844 23741
= 23742 1
+ 884 23737
+ 64 23744
+ 6844 23740
+ 6123 23746
= 23747 18582
= 23746 1
+ 884 6097
+ 8435 23750
+ 6844 1993
+ 937 23752
= 23753 17826
+ 6844 1
+ 1 6844
= 23755 23756
spec 15 884 2494
spec 23757 6097 23758
refl 23751
law 23760
subst 23754 23750 23621 23759 23761
+ 6844 17826
+ 937 23755
= 23763 23764
+ 6942 8
+ 6942 1
+ 5 23767
= 23766 23768
all 23769
spec 34 884 2494
spec 23770 8435 23771
spec 23765 6097 23772
subst 23749 23751 23622 23762 23773
refl 23745
law 23775
subst 23748 23744 23622 23774 23776
+ 6844 18582
+ 6123 23755
= 23778 23779
spec 23770 64 23771
spec 23780 23737 23781
subst 23743 23745 23623 23777 23782
* 562 1
+ 6097 23784
+ 884 23785
+ 6844 23611
= 23787 23755
= 23611 1
+ 64 8435
+ 6097 23790
+ 6123 937
+ 1993 23792
= 23793 1
+ 6097 8435
+ 64 23795
+ 1993 937
+ 6123 23797
= 23798 18582
spec 20693 8435 20694
refl 23796
law 23801
subst 23799 23795 23737 23800 23802
spec 23070 8435 23071
subst 23794 23796 23738 23803 23804
= 23611 19855
= 23610 1
* 23628 1
* 23630 5
= 23809 1
+ 59 1283
+ 69 6993
= 23812 1
+ 64 1283
+ 6123 6993
= 23815 18582
refl 23814
law 23817
subst 23816 1283 8435 18418 23818
= 23812 10180
refl 23811
law 23821
subst 23820 59 64 6136 23822
subst 23813 23814 23790 23819 23823
spec 23712 1 23718
subst 23810 23811 23790 23824 23825
= 23610 64
refl 23784
law 23828
subst 23827 562 23628 23730 23829
subst 23807 23808 23790 23826 23830
refl 23785
law 23832
subst 23806 23784 23790 23831 23833
subst 23789 23791 23738 23805 23834
refl 23786
law 23836
subst 23788 23785 23738 23835 23837
+ 1 23611
= 23612 23839
+ 1138 23785
refl 23841
law 23842
subst 23840 1138 884 23675 23843
subst 23620 23786 23739 23838 23844
subst 23620 23739 23623 23783 23845
subst 23620 23623 23624 23736 23846
subst 23614 128 17 23619 23847
subst 23604 562 142 23609 23848
mp 23600 23601 23849
intro 23850
mp 23597 2494 23851
intro 23852
gen 23853
mp 131 2494 23854
intro 23855
dne 23856
mp 23592 2494 23857
intro 23858
gen 23859
mp 146 2494 23860
intro 23861
dne 23862
intro 23863
intro 23864
gen 23865
gen 23866
gen 23867
gen 23868
mp 173 23587 23869
intro 23870
+ 12946 1
= 23872 148
imp 23873 89
all 23874
imp 23875 89
+ 1141 1
= 23877 12946
imp 23878 89
all 23879
imp 23880 89
+ 12946 8
= 23882 148
spec 23879 8 2494
+ 1141 18
= 23885 9451
+ 5163 1
= 23885 23887
= 23885 1
+ 5 12997
+ 1 23890
+ 562 128
+ 5163 9797
= 1 23893
= 23893 1
+ 23628 9451
+ 23630 22970
= 23897 1
+ 1 12997
+ 5 23899
spec 32 12997 18207
+ 282 9451
+ 5 23902
+ 599 22970
+ 17 23904
= 23905 25
= 23904 1
+ 1 12946
+ 5 1141
= 23909 8
spec 9523 127 9524
refl 23908
law 23912
subst 23910 12946 12997 23911 23913
+ 606 8
+ 5 2097
= 23915 23916
all 23917
spec 34 282 2494
spec 23918 1 23919
spec 9407 127 23920
subst 23907 23908 23899 23914 23921
refl 23903
law 23923
subst 23906 23902 23899 23922 23924
+ 23630 1
+ 17 1503
= 23926 23927
spec 17856 282 17857
spec 23928 9451 23929
subst 23898 23903 23900 23925 23930
subst 23898 23900 23891 23901 23931
+ 23628 128
+ 23630 9797
= 23934 23926
refl 23933
law 23936
subst 23935 128 9451 23047 23937
+ 1 9797
= 23893 23939
refl 23892
law 23941
subst 23940 562 23628 23730 23942
subst 23895 23933 23896 23938 23943
subst 23895 23896 23891 23932 23944
subst 23894 23892 23891 23945 23942
+ 12997 13
+ 142 599
+ 23948 9865
= 23949 1
+ 1 23628
+ 127 23951
+ 5 23630
+ 142 23953
= 23954 1
+ 127 23628
+ 1 23956
+ 142 23630
+ 5 23958
= 23959 8
+ 142 25
= 23961 23540
spec 18347 5 18348
spec 23962 282 23963
refl 23957
law 23965
subst 23960 23956 23890 23964 23966
spec 13007 23628 18355
subst 23955 23957 23891 23967 23968
+ 282 13
+ 127 23970
+ 599 9865
+ 142 23972
= 23973 143
= 23972 1
+ 1 562
+ 5 5163
= 23977 8
refl 23976
law 23979
subst 23978 562 23628 23730 23980
spec 9407 5 23920
subst 23975 23976 23951 23981 23982
refl 23971
law 23984
subst 23974 23970 23951 23983 23985
+ 23948 1
+ 142 1503
= 23987 23988
= 9938 18344
all 23990
spec 23 127 2494
spec 23991 282 23992
spec 23989 13 23993
subst 23950 23971 23952 23986 23994
subst 23950 23952 23891 23969 23995
+ 12997 8
+ 23948 18
= 23998 23987
refl 23997
law 24000
subst 23999 8 13 9891 24001
+ 1 18
= 23885 24003
refl 23882
law 24005
subst 24004 12946 12997 23911 24006
subst 23889 23997 23947 24002 24007
subst 23889 23947 23891 23996 24008
subst 23889 23891 23892 23946 24009
subst 23888 128 17 23619 24010
subst 23886 562 142 23609 24011
mp 23883 23884 24012
intro 24013
mp 23881 2494 24014
intro 24015
gen 24016
mp 131 2494 24017
intro 24018
dne 24019
mp 23876 2494 24020
intro 24021
gen 24022
mp 146 2494 24023
intro 24024
dne 24025
intro 24026
intro 24027
gen 24028
gen 24029
gen 24030
gen 24031
mp 160 23871 24032
intro 24033
= 13005 17
spec 8236 8 2494
+ 282 18
= 24037 1
= 24037 13
= 1 15438
subst 24040 9797 127 2494 15556
subst 3512 127 9797 24041 3514
+ 1 22970
+ 15438 5
= 1 24044
= 24044 1
+ 15732 5
= 24047 1
+ 5 8366
spec 32 142 18207
+ 17 562
= 24051 25
spec 9163 1 9164
refl 13006
law 24054
subst 24052 143 8366 24053 24055
+ 15732 1
+ 17 1344
= 24057 24058
spec 17856 142 17857
spec 24059 1 24060
subst 24048 13006 24049 24056 24061
subst 24048 24049 24043 24050 24062
= 24044 13
spec 9163 5 9164
refl 9927
law 24066
subst 24064 9797 22970 24065 24067
subst 24046 23561 24043 24063 24068
subst 24045 9927 24043 24069 24067
+ 142 13
+ 282 9865
= 24072 1
+ 5 15438
= 24074 8
refl 23939
law 24076
subst 24075 9797 22970 24065 24077
spec 9408 1 9409
spec 18346 5 24079
subst 24073 23939 24043 24078 24080
= 24037 1344
refl 13005
law 24083
subst 24082 8 13 9891 24084
subst 24038 24071 24043 24081 24085
subst 24038 24043 9927 24070 24086
subst 24039 9797 127 24042 24087
subst 24038 128 17 23619 24088
mp 24035 24036 24089
intro 24090
mp 8238 2494 24091
intro 24092
gen 24093
mp 131 2494 24094
intro 24095
dne 24096
mp 1329 2494 24097
intro 24098
gen 24099
mp 131 2494 24100
intro 24101
dne 24102
intro 24103
intro 24104
gen 24105
gen 24106
gen 24107
mp 141 24034 24108
intro 24109
= 8956 1
spec 121 0 2494
= 12722 1
subst 24113 5 1 2494 8958
mp 24111 24112 24114
intro 24115
intro 24116
gen 24117
gen 24118
mp 126 24110 24119
intro 24120
= 20430 208
spec 115 51 2494
= 1 6
subst 24124 208 319 20449 23358
subst 20434 319 208 24125 20432
mp 24122 24123 24126
intro 24127
gen 24128
mp 118 24121 24129
intro 24130
spec 110 1 2494
mp 3 24132 7924
intro 24133
gen 24134
mp 113 24131 24135
intro 24136
= 20435 1
spec 105 0 2494
mp 24138 24139 20439
intro 24140
gen 24141
mp 108 24137 24142
intro 24143
* 1 0
= 24145 0
spec 100 0 2494
mul0 1
law 24148
mp 24146 24147 24149
intro 24150
gen 24151
mp 103 24144 24152
intro 24153
spec 95 1 2494
mp 56 24155 18479
intro 24156
gen 24157
mp 98 24154 24158
intro 24159
spec 90 51 2494
mp 53 24161 18008
intro 24162
gen 24163
mp 93 24160 24164
intro 24165
* 69 208
* 17 236
= 24167 24168
imp 84 24169
all 24170
* 59 0
* 5 24145
= 24172 24173
ind 84
* 69 0
= 24176 1
= 4049 70
= 1 8514
refl 24145
law 24180
subst 24179 24145 0 24149 24181
refl 8514
law 24183
subst 24178 0 24145 24182 24184
= 1 4049
mul0 5
law 24187
subst 24186 8514 0 24188 24184
subst 4026 8514 24173 24185 24189
mul0 59
law 24191
subst 24177 0 24173 24190 24192
mp 24174 24175 24193
* 436 6
= 24195 1
+ 82 69
* 436 5
+ 24198 436
= 24199 1
+ 83 69
+ 21088 436
= 24202 1
+ 59 5
* 17 24204
+ 69 17
* 127 24206
= 24207 341
= 1 22944
mulS 5 1
law 24210
refl 236
law 24212
subst 24209 236 24204 24211 24213
refl 24205
law 24215
subst 24208 24204 236 24214 24216
= 1 24207
* 127 1645
+ 21088 341
= 24219 24220
spec 18757 59 18758
spec 24221 5 24222
subst 24218 24205 24201 24223 24216
subst 24203 24205 24168 24217 24224
= 24199 20197
refl 24197
law 24227
subst 24226 82 83 2494 24228
subst 24200 24201 24168 24225 24229
mulS 69 1
law 24231
subst 24196 24197 24168 24230 24232
intro 24233
gen 24234
mp 24171 24194 24235
gen 24236
gen 24237
mp 87 24166 24238
intro 24239
* 2196 5
= 24241 1
* 1 18
* 5 2196
= 24244 1
+ 1379 64
+ 6097 6123
= 24247 1
+ 70 64
+ 163 6123
= 24250 3986
spec 66 1 2494
spec 65 5 24252
refl 24249
law 24254
subst 24251 64 59 24253 24255
= 24247 23023
spec 65 17 24252
refl 24246
law 24259
subst 24257 1379 70 24258 24260
subst 24248 24249 77 24256 24261
* 5 128
+ 6097 59
= 24263 24264
spec 73 17 18000
spec 24265 5 24266
subst 24245 24246 77 24262 24267
* 2196 1
* 1 2196
= 24269 24270
spec 66 18 2494
spec 24271 1 24272
subst 24242 24243 77 24268 24273
gen 24274
gen 24275
gen 24276
mp 81 24240 24277
intro 24278
* 17 23148
+ 69 235
= 24280 24281
imp 72 24282
all 24283
* 5 20435
+ 59 8514
= 24285 24286
ind 72
* 17 8956
= 24289 1
= 69 1
+ 59 0
+ 69 0
= 24293 1645
refl 24292
law 24295
subst 24294 0 8514 24189 24296
= 1 24293
add0 59
law 24299
subst 24298 24292 59 24300 24296
subst 24291 24292 24286 24297 24301
= 24289 70
refl 24285
law 24304
subst 24303 20435 1 20439 24305
subst 24290 59 24286 24302 24306
mp 24287 24288 24307
* 127 23163
= 24309 1
* 17 9
* 127 23161
= 24312 1
+ 68 17
* 127 18
+ 24315 127
= 24316 1
+ 71 17
+ 436 163
+ 24319 127
= 24320 1
+ 70 17
+ 69 24322
+ 163 127
+ 436 24324
= 24325 1839
mulS 17 1
law 24327
subst 22865 235 24322 24328 22867
refl 24323
law 24330
subst 24326 24322 235 24329 24331
+ 24319 1
+ 436 3986
= 24333 24334
+ 7976 1
+ 1870 8
= 24336 24337
all 24338
spec 23 69 2494
spec 24339 70 24340
spec 24335 17 24341
subst 24321 24323 24281 24332 24342
= 24316 9451
refl 24314
law 24345
subst 24344 68 71 2494 24346
subst 24317 24318 24281 24343 24347
mulS 17 8
law 24349
subst 24313 24314 24281 24348 24350
= 24309 341
refl 24280
law 24353
subst 24352 23148 9 23166 24354
subst 24310 24311 24281 24351 24355
intro 24356
gen 24357
mp 24284 24308 24358
gen 24359
gen 24360
mp 75 24279 24361
intro 24362
= 236 21940
imp 65 24364
all 24365
= 24145 48
ind 65
= 8514 1
subst 3971 48 0 3969 3973
subst 24369 0 48 24370 24149
mp 24367 24368 24371
= 22944 1
= 24206 1
+ 64 5
* 6 17
= 1 24376
spec 62 1 2494
spec 61 5 24378
refl 21940
law 24380
subst 24377 21940 24375 24379 24381
= 24206 42
refl 24204
law 24384
subst 24383 59 64 2494 24385
subst 24374 24375 21940 24382 24386
subst 24373 24204 21940 24387 24211
intro 24388
gen 24389
mp 24366 24372 24390
gen 24391
mp 67 24363 24392
intro 24393
* 6 208
+ 236 208
= 24395 24396
imp 61 24397
all 24398
+ 24145 0
= 22058 24400
ind 61
= 22062 1
+ 8514 0
= 1 24404
add0 24145
law 24406
refl 24400
law 24408
subst 24405 24400 24145 24407 24409
subst 4026 24145 24400 24410 24182
subst 24403 0 24400 24411 22066
mp 24401 24402 24412
* 183 6
= 24414 1
+ 8268 183
= 24416 1
+ 60 6
+ 69 5
+ 24419 183
= 24420 1
+ 60 5
s 24422
+ 24419 17
s 24424
= 24425 1
+ 24204 1
s 24427
+ 24206 5
s 24429
= 24430 1
+ 24204 208
+ 24206 6
= 24433 23382
refl 24432
law 24435
subst 24434 24204 236 24214 24436
= 1 24433
addS 24204 1
law 24439
subst 24438 24432 24428 24440 24436
subst 24431 24432 24396 24437 24441
= 24425 208
+ 24419 1
+ 1645 5
= 24444 24445
+ 532 1
+ 1839 5
= 24447 24448
all 24449
spec 29 59 2494
spec 24450 1 24451
spec 24446 5 24452
refl 24423
law 24454
subst 24443 24422 24427 24453 24455
subst 24426 24428 24396 24442 24456
addS 60 5
law 24458
subst 24421 24423 24396 24457 24459
= 24416 23386
subst 24461 58 60 2494 22186
subst 24417 24418 24396 24460 24462
mulS 6 1
law 24464
subst 24415 22184 24396 24463 24465
intro 24466
gen 24467
mp 24399 24413 24468
gen 24469
mp 63 24394 24470
intro 24471
* 51 208
= 24473 208
imp 56 24474
all 24475
* 51 0
= 24477 0
ind 56
mul0 51
law 24480
mp 24478 24479 24481
* 51 6
= 24483 1
+ 55 51
+ 248 51
= 24486 1
+ 55 0
s 24488
+ 248 0
s 24490
= 24491 1
s 55
= 249 208
refl 24493
law 24495
subst 24494 55 1 2494 24496
= 24491 208
add0 55
law 24499
refl 24489
law 24501
subst 24498 24488 55 24500 24502
subst 24492 24493 208 24497 24503
addS 55 0
law 24505
subst 24487 24489 208 24504 24506
mulS 51 1
law 24508
subst 24484 24485 208 24507 24509
intro 24510
gen 24511
mp 24476 24482 24512
mp 57 24472 24513
intro 24514
= 17948 1
+ 24145 1
+ 8514 5
= 24518 1
= 24518 13
refl 24517
law 24521
subst 24520 24145 0 24149 24522
subst 24519 2 1 7924 24523
mulS 1 0
law 24525
subst 24516 24517 1 24524 24526
gen 24527
mp 54 24515 24528
intro 24529
* 0 208
= 24531 0
imp 49 24532
all 24533
* 0 0
= 24535 0
ind 49
mul0 0
law 24538
mp 24536 24537 24539
* 0 6
= 24541 1
+ 48 0
+ 3970 0
= 24544 1
add0 48
law 24546
subst 24545 48 0 2494 24547
mulS 0 1
law 24549
subst 24542 24543 0 24548 24550
intro 24551
gen 24552
mp 24534 24540 24553
mp 50 24530 24554
intro 24555
= 128 25
imp 24557 13495
= 143 8
imp 24559 4193
all 24560
spec 40 17 2494
spec 24561 5 24562
spec 24558 1 24563
= 150 1
= 9416 1
spec 14 5 20431
subst 24566 13 8 24567 2494
subst 24565 42 8 24568 9454
mp 36 24564 24569
intro 24570
gen 24571
gen 24572
gen 24573
mp 47 24556 24574
intro 24575
+ 17 208
= 24577 23148
imp 24578 37
imp 38 24579
all 24580
= 8956 20435
imp 24582 119
ind 38
subst 24113 20435 1 20439 2494
subst 1885 8956 1 24585 23398
intro 24586
mp 24583 24584 24587
= 23434 9
inj 25 8
law 24590
+ 127 6
= 24592 1
subst 24593 23148 9 23166 2494
= 1 24592
addS 17 1
law 24596
refl 24577
law 24598
subst 24595 24577 23434 24597 24599
subst 23437 24577 9 24594 24600
mp 24589 24591 24601
mp 36 2494 24602
intro 24603
intro 24604
gen 24605
mp 24581 24588 24606
gen 24607
gen 24608
mp 41 24576 24609
intro 24610
+ 127 18
= 24612 1
+ 2196 5
= 24614 1
+ 9865 1
+ 9987 1
= 24617 18609
spec 17856 17 17857
spec 24618 1 24619
= 24614 13
spec 9452 5 9453
refl 19
law 24623
subst 24621 18 9865 24622 24624
subst 24615 24616 31 24620 24625
= 1 24614
+ 2196 1
= 24628 18608
spec 13025 5 13026
spec 24629 1 24630
subst 24627 19 20 24631 24624
subst 24613 19 31 24626 24632
gen 24633
gen 24634
gen 24635
mp 35 24611 24636
intro 24637
+ 17 13
+ 150 17
= 1 24640
spec 13025 1 13026
spec 17855 5 24642
refl 26
law 24644
subst 24641 26 24639 24643 24645
= 24612 128
refl 20
law 24648
subst 24647 8 13 9891 24649
subst 24613 24639 26 24646 24650
subst 24615 20 26 24651 24631
gen 24652
gen 24653
gen 24654
mp 30 24638 24655
intro 24656
+ 18 208
+ 17 23148
= 24658 24659
imp 21 24660
all 24661
+ 8 0
+ 5 20435
= 24663 24664
ind 21
+ 18 0
= 24667 1
= 18 25
= 1 8956
refl 20435
law 24671
subst 24670 20435 1 20439 24672
subst 24669 1 20435 24673 3620
add0 8
law 24675
subst 24668 8 24664 24674 24676
mp 24665 24666 24677
+ 2196 6
= 24679 1
s 19
s 24614
= 24682 1
s 20
s 24612
= 24685 1
+ 17 9
+ 127 23161
= 24688 128
refl 24687
law 24690
subst 24689 9 23148 23169 24691
= 1 24688
addS 17 8
law 24694
subst 24693 24687 24684 24695 24691
subst 24686 24687 24659 24692 24696
= 24682 208
refl 24681
law 24699
subst 24698 19 20 2494 24700
subst 24683 24684 24659 24697 24701
addS 18 1
law 24703
subst 24680 24681 24659 24702 24704
intro 24705
gen 24706
mp 24662 24678 24707
gen 24708
gen 24709
mp 24 24657 24710
intro 24711
= 23148 20380
imp 14 24713
all 24714
= 20435 2
ind 14
= 1 9928
refl 2
law 24719
subst 24718 2 1 7924 24720
subst 24111 1 2 24721 20439
mp 24716 24717 24722
s 13
= 1 20383
spec 11 1 2494
spec 10 5 24726
subst 24725 20380 24724 24727 20451
= 23161 208
refl 9
law 24730
subst 24729 8 13 2494 24731
subst 23162 24724 20380 24728 24732
subst 23394 9 20380 24733 23166
intro 24734
gen 24735
mp 24715 24723 24736
gen 24737
mp 16 24712 24738
intro 24739
+ 6 208
s 23148
= 24741 24742
imp 10 24743
all 24744
+ 208 0
= 24746 20436
ind 10
+ 6 0
= 24749 1
subst 23339 1 20435 24673 23358
add0 208
law 24752
subst 24750 208 20436 24751 24753
mp 24747 24748 24754
+ 183 6
= 24756 1
s 7
s 20386
= 24759 1
s 9
s 23161
= 24762 208
refl 24761
law 24764
subst 24763 9 23148 23169 24765
= 24759 208
refl 24758
law 24768
subst 24767 7 9 2494 24769
subst 24760 24761 24742 24766 24770
addS 6 1
law 24772
subst 24757 24758 24742 24771 24773
intro 24774
gen 24775
mp 24745 24755 24776
gen 24777
mp 12 24740 24778
intro 24779
+ 0 208
= 24781 208
imp 3 24782
all 24783
+ 0 0
= 24785 0
ind 3
mp 24786 24787 3616
+ 0 6
= 24789 1
s 2
s 9928
= 24792 208
refl 24791
law 24794
subst 24793 2 1 2494 24795
addS 0 1
law 24797
subst 24790 24791 208 24796 24798
intro 24799
gen 24800
mp 24784 24788 24801
mp 4 24780 24802"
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
noncomputable def part11 := take Peanis.Theory.pa part10.rest 11
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 6
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 9
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 7
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 12
theorem result15 : part15.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part15.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part10.rest 11 result11
    (link Peanis.Theory.pa target part11.rest 6 result12
    (link Peanis.Theory.pa target part12.rest 9 result13
    (link Peanis.Theory.pa target part13.rest 7 result14
    (link Peanis.Theory.pa target part14.rest 12 result15 bodyOk))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0)))) → False)) → False) → ((∀ n6 : Nat, ((((((∀ n7 : Nat, (((n0 + n7) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → ((((((n1 * n2) = 0) → (n3 = 0)) → (((((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n3) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n3) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n3) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n7 * n6) = (n1 * n2)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n0) → False)) → False) → ((((n1 * n2) = 0) → False) → (((∀ n7 : Nat, (((n0 * n7) = n6) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0)))) → False)) → False) → False) → (n3 = 0)) → False)) → False) → ((((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0)))) → False)) → False) → ((∀ n6 : Nat, ((((((∀ n7 : Nat, (((n0 + n7) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → (((((n1 = 0) → (n4 = 0)) → (((((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n7 * n6) = n1) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n7 : Nat, (((n0 * n7) = n6) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0)))) → False)) → False) → False) → (n4 = 0)) → False)) → False) → ((((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0)))) → False)) → False) → ((∀ n6 : Nat, ((((((∀ n7 : Nat, (((n0 + n7) = (Nat.succ 0)) → False)) → False) → (n5 = 0)) → (((((n2 = 0) → (n5 = 0)) → (((((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n5) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n5) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n5) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n7 * n6) = n2) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n0) → False)) → False) → (((n2 = 0) → False) → (((∀ n7 : Nat, (((n0 * n7) = n6) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0)))) → False)) → False) → False) → (n5 = 0)) → False)) → False) → (n3 = (n4 + n5)))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → ((∃ n4 : Nat, ((n3 * n4) = n2)) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0))))) → (∃ n6 : Nat, (((∃ n7 : Nat, ((n0 + n7) = (Nat.succ 0))) → (n3 = 0)) ∧ ((((n1 * n2) = 0) → (n3 = 0)) ∧ ((∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n3)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n3) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n3) * n9))) + n7)))))))) ∧ ((n7 * n6) = (n1 * n2)))) ∧ ((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n0)) → ((((n1 * n2) = 0) → False) → ((∃ n7 : Nat, ((n0 * n7) = n6)) → False)))))))) ∧ ((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0))))) → False) → (n3 = 0))) → (((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0))))) → (∃ n6 : Nat, (((∃ n7 : Nat, ((n0 + n7) = (Nat.succ 0))) → (n4 = 0)) ∧ (((n1 = 0) → (n4 = 0)) ∧ ((∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ ((n7 * n6) = n1))) ∧ ((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n0)) → (((n1 = 0) → False) → ((∃ n7 : Nat, ((n0 * n7) = n6)) → False)))))))) ∧ ((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0))))) → False) → (n4 = 0))) → (((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0))))) → (∃ n6 : Nat, (((∃ n7 : Nat, ((n0 + n7) = (Nat.succ 0))) → (n5 = 0)) ∧ (((n2 = 0) → (n5 = 0)) ∧ ((∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n5)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n5) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n5) * n9))) + n7)))))))) ∧ ((n7 * n6) = n2))) ∧ ((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n0)) → (((n2 = 0) → False) → ((∃ n7 : Nat, ((n0 * n7) = n6)) → False)))))))) ∧ ((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0))))) → False) → (n5 = 0))) → (n3 = (n4 + n5)))))))))))) :=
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
